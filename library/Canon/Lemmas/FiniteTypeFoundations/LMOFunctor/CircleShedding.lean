import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ClosedRotation
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegralGlue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence

/-!
# A diagram sheds a circle, and so do stacks with it

A diagram with a circle sheds it for a second diagram without it if some series with the closed
value of the first integrates along the circle to `U±` times a series with the closed value of the
second. Stacking one further diagram onto both, above or below, keeps this, and so does a further
`ν` on the other components.

## Main definitions and results

* `FiniteTypeFoundations.ShedsCircle`: the relation of the two diagrams.
* `FiniteTypeFoundations.ShedsCircle.stack_above`, `stack_below`: stacks keep it.
* `FiniteTypeFoundations.ShedsCircle.addNu`: further powers of `ν` on the kept components.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue IsComulSquare)

section Series

variable {C C' S W ι ι' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  [Fintype S] [DecidableEq S] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {L : Matrix S S ℚ} {Y : CompletedChordAlgebra ℚ (C ⊕ S)}
  {u : JacobiSeries ℚ Empty} {y : CompletedChordAlgebra ℚ C}

/-- **A series beside, then the kept pieces joined**, keeps integrals. -/
theorem IntegratesTo.join (h : IntegratesTo L Y u y) (b : CompletedChordAlgebra ℚ W)
    (e : (C ⊕ S) ⊕ W ≃ ι) (e' : C ⊕ W ≃ ι') {p : ι → (C' ⊕ S) × ℕ} (hp : Function.Injective p)
    {p' : ι' → C' × ℕ} (hp' : Function.Injective p') (hsurj : ∀ x, ∃ a, (p' a).1 = x)
    (hl : ∀ c, p (e (.inl (.inl c))) = (.inl (p' (e' (.inl c))).1, (p' (e' (.inl c))).2))
    (hs : ∀ s, p (e (.inl (.inr s))) = (.inr s, 0))
    (hr : ∀ w, p (e (.inr w)) = (.inl (p' (e' (.inr w))).1, (p' (e' (.inr w))).2)) :
    IntegratesTo L
      (CompletedChordAlgebra.glue ℚ p (fun _ => false) (CompletedChordAlgebra.pull ℚ (fun z => (e.symm z).getLeft?) Y *
        CompletedChordAlgebra.pull ℚ (fun z => (e.symm z).getRight?) b)) u
      (CompletedChordAlgebra.glue ℚ p' (fun _ => false) (CompletedChordAlgebra.pull ℚ (fun z => (e'.symm z).getLeft?) y *
        CompletedChordAlgebra.pull ℚ (fun z => (e'.symm z).getRight?) b)) := by
  let g : ι' ⊕ S → ι := Sum.elim
    (fun a => Sum.elim (fun c => e (.inl (.inl c))) (fun w => e (.inr w)) (e'.symm a))
    fun s => e (.inl (.inr s))
  let e'' : (C ⊕ S) ⊕ W ≃ ι' ⊕ S :=
    ((Equiv.sumAssoc C S W).trans ((Equiv.sumCongr (Equiv.refl C) (Equiv.sumComm S W)).trans
      (Equiv.sumAssoc C W S).symm)).trans (Equiv.sumCongr e' (Equiv.refl S))
  have hg : ∀ z, g z = e (e''.symm z) := by
    intro z
    obtain ⟨t, rfl⟩ := e''.surjective z
    rw [e''.symm_apply_apply]
    rcases t with (c | s) | w <;> simp [g, e'']
  have hgp : ∀ z, p (g z) =
      Sum.elim (fun a => (Sum.inl (p' a).1, (p' a).2)) (fun s => (Sum.inr s, 0)) z := by
    rintro (a | s)
    · obtain ⟨t, rfl⟩ := e'.surjective a
      rcases t with c | w <;> simp [g, hl, hr]
    · exact hs s
  have hglued := (h.beside b e' e'' (fun c => rfl) (fun s => rfl) (fun w => rfl)).glue p' hp' hsurj
  refine (congrArg (fun v => IntegratesTo L v u _) ?_).mp hglued
  have hinv : ∀ k i, (fun z : ι => some (e'' (e.symm z))) k = some i ↔ g i = k := fun k i => by
    rw [Option.some.injEq, hg]
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  rw [show (CompletedChordAlgebra.pull ℚ (fun z => (e.symm z).getLeft?) Y * CompletedChordAlgebra.pull ℚ (fun z => (e.symm z).getRight?) b) =
      CompletedChordAlgebra.pull ℚ (fun z : ι => some (e'' (e.symm z)))
        (CompletedChordAlgebra.pull ℚ (fun z => (e''.symm z).getLeft?) Y * CompletedChordAlgebra.pull ℚ (fun z => (e''.symm z).getRight?) b) by
      rw [map_mul, CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull]
      exact congrArg₂ (fun f f' => CompletedChordAlgebra.pull ℚ f Y * CompletedChordAlgebra.pull ℚ f' b)
        (funext fun z => by simp) (funext fun z => by simp),
    CompletedChordAlgebra.glue_pull_of_injective hinv hp]
  exact congrArg (fun q => CompletedChordAlgebra.glue ℚ q (fun _ => false) _) (funext hgp).symm

/-- **A product with a series on the kept strands** keeps integrals. -/
theorem IntegratesTo.mul_kept (h : IntegratesTo L Y u y) (b : CompletedChordAlgebra ℚ C) :
    IntegratesTo L (CompletedChordAlgebra.pull ℚ Sum.getLeft? b * Y) u (b * y) := by
  let p : (C ⊕ S) ⊕ C → (C ⊕ S) × ℕ := Sum.elim (fun z => (z, 0)) fun c => (Sum.inl c, 1)
  have hp : Function.Injective p := by
    rintro (a | a) (b | b) e <;> simp_all [p]
  have hj := h.join b (Equiv.refl _) (Equiv.sumComm C C) hp
    (p' := stackPieces) stackPieces_injective (fun x => ⟨.inl x, rfl⟩)
    (fun c => rfl) (fun s => rfl) (fun c => rfl)
  rw [show (CompletedChordAlgebra.pull ℚ (fun z => ((Equiv.sumComm C C).symm z).getLeft?) y *
      CompletedChordAlgebra.pull ℚ (fun z => ((Equiv.sumComm C C).symm z).getRight?) b) =
      CompletedChordAlgebra.pull ℚ Sum.getLeft? b * CompletedChordAlgebra.pull ℚ Sum.getRight? y by
    refine (CompletedChordAlgebra.commute_pull_pull_of_disjoint ℚ _ _ (fun z => ?_) y b).eq.trans
      (congrArg₂ (fun f f' => CompletedChordAlgebra.pull ℚ f b * CompletedChordAlgebra.pull ℚ f' y) (funext fun z => ?_) (funext fun z => ?_))
      <;> rcases z with z | z <;> simp,
    glue_stackPieces_mul] at hj
  refine (congrArg (fun v => IntegratesTo L v u _) ?_).mp hj
  have hswap : CompletedChordAlgebra.pull ℚ (fun z => ((Equiv.refl ((C ⊕ S) ⊕ C)).symm z).getLeft?) Y *
        CompletedChordAlgebra.pull ℚ (fun z => ((Equiv.refl ((C ⊕ S) ⊕ C)).symm z).getRight?) b =
      CompletedChordAlgebra.pull ℚ (fun z : (C ⊕ S) ⊕ C => (z.getRight?.map Sum.inl : Option (C ⊕ S)))
          (CompletedChordAlgebra.pull ℚ Sum.getLeft? b) *
        CompletedChordAlgebra.pull ℚ (fun z => z.getLeft?) Y := by
    rw [CompletedChordAlgebra.pull_pull]
    refine (CompletedChordAlgebra.commute_pull_pull_of_disjoint ℚ _ _ (fun z => ?_) Y b).eq.trans
      (congrArg₂ (fun f f' => CompletedChordAlgebra.pull ℚ f b * CompletedChordAlgebra.pull ℚ f' Y) (funext fun z => ?_) (funext fun z => ?_))
      <;> rcases z with z | z <;> simp
  rw [hswap, glue_mul_of_below hp _ (S := Set.range Sum.inr) (T := Set.range Sum.inl)
    (by rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ -; exact Nat.zero_lt_one)
    ((CompletedChordAlgebra.supportedOn_pull _ _).mono ?_)
    ((CompletedChordAlgebra.supportedOn_pull _ _).mono ?_)]
  · refine congrArg₂ (· * ·) ?_ (glue_pull_eq_self ℚ hp _ (e := Sum.inl)
      (by rintro (a | a) k <;> simp [eq_comm]) (fun _ => rfl) (fun _ => rfl) Y)
    rw [CompletedChordAlgebra.pull_pull,
      CompletedChordAlgebra.glue_pull_of_injective (e := Sum.inr) (fun k i => by
        rcases k with k | k <;> simp [eq_comm]) hp]
    rw [show CompletedChordAlgebra.pull ℚ (Sum.getLeft? : C ⊕ S → Option C) b =
      CompletedChordAlgebra.pull ℚ (Sum.getLeft? : C ⊕ S → Option C) (CompletedChordAlgebra.glue ℚ (fun c => (c, 1)) (fun _ => false) b) by
      rw [CompletedChordAlgebra.glue_self],
      CompletedChordAlgebra.pull_glue_of_injective (e := Sum.inl) (fun k i => by
        rcases k with k | k <;> simp [eq_comm]) (fun _ _ e => (Prod.mk.inj e).1)]
    rfl
  · rintro (a | a) ha
    exacts [absurd rfl ha, ⟨a, rfl⟩]
  · rintro (a | a) ha
    exacts [⟨a, rfl⟩, absurd rfl ha]

end Series

namespace QTangleDecomposition

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c : X → List (Y ⊕ Z)} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- Series with the closed values of the parts, side by side and glued along the pieces, have the
closed value of the stack. -/
theorem IsStack.completedChordsToJacobi_glue_eq (h : D.IsStack A B c) {p : Y ⊕ Z → X × ℕ}
    (hp : Function.Injective p) (hsite : ∀ x, ∀ t ∈ c x, (p t).1 = x)
    (hord : ∀ x, (c x).Pairwise fun a b => (p a).2 < (p b).2) (nA : Y → ℕ) (nB : Z → ℕ)
    (nD : X → ℕ) (hnD : ∀ x, nD x = ((c x).map (Sum.elim nA nB)).sum)
    {uA : CompletedChordAlgebra ℚ Y} {uB : CompletedChordAlgebra ℚ Z}
    (hA : completedChordsToJacobi ℚ A.closed uA =
      completedChordsToJacobi ℚ A.closed (A.withNu Φ nA))
    (hB : completedChordsToJacobi ℚ B.closed uB =
      completedChordsToJacobi ℚ B.closed (B.withNu Φ nB)) :
    completedChordsToJacobi ℚ D.closed (glue ℚ p (fun _ => false)
        (pull ℚ (Sum.elim some fun _ => none) uA * pull ℚ (Sum.elim (fun _ => none) some) uB)) =
      completedChordsToJacobi ℚ D.closed (D.withNu Φ nD) := by
  refine Subtype.ext (funext fun d => ?_)
  rw [completedChordsToJacobi_glue hp h.isJoining hsite
      (fun x => ⟨c x, SiteKind.SameLegs.refl _ _, hord x⟩),
    h.completedChordsToJacobi_withNu Φ nA nB nD hnD, h.joinSpace_besideClosed,
    h.joinSpace_besideClosed, hA, hB]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] in
/-- The sites and heights of the pieces of a stack. -/
theorem IsStack.exists_sites (h : D.IsStack A B c) :
    ∃ p : Y ⊕ Z → X × ℕ, Function.Injective p ∧ (∀ x, ∀ t ∈ c x, (p t).1 = x) ∧
      (∀ x, (c x).Pairwise fun a b => (p a).2 < (p b).2) ∧ ∀ x, ∃ t, (p t).1 = x := by
  choose site hsite using fun t => h.joining.toIsCutting.cover t
  have huniq : ∀ x, ∀ t ∈ c x, site t = x := fun x t ht => by
    by_contra hne
    exact h.joining.toIsCutting.disjoint _ _ hne (hsite t) ht
  let : BEq (Y ⊕ Z) := instBEqOfDecidableEq
  refine ⟨fun t => (site t, (c (site t)).idxOf t), fun a b e => ?_, fun x t ht => huniq x t ht,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1] at e2
    exact (List.idxOf_inj (hsite a)).mp e2
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [huniq x _ (List.getElem_mem hi), huniq x _ (List.getElem_mem hj),
      (h.joining.toIsCutting.nodup x).idxOf_getElem]
    exact hij
  · rcases hc : c x with _ | ⟨t, l⟩
    · have := (h.walk x).perm
      rw [hc, List.flatMap_nil, List.perm_nil] at this
      exact absurd this (D.walk_ne_nil x)
    · exact ⟨t, huniq x t (hc ▸ List.mem_cons_self)⟩

end QTangleDecomposition

variable {X X' W : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype W]
  [DecidableEq W] {Φ : CompletedChordAlgebra ℚ (Fin 3)} {ε : ℤ}

/-- The diagram `D` **sheds its last component**, a circle, for `D'`: a series with the value of
`D`, one more `ν` on the circle, integrates along it to `U±` times a series with the value of
`D'`, further powers `n` of `ν` on the components counted in. -/
structure ShedsCircle (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) (n : X → ℕ)
    (D : QTangleDecomposition (X ⊕ Fin 1)) (D' : QTangleDecomposition X) : Prop where
  /-- The other components are closed alike. -/
  closed : D.closed = Sum.elim D'.closed fun _ => true
  /-- The two series. -/
  exists_series : ∃ Y y, IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ)) Y
      (unknotFactor Φ ε) y ∧ IsComulSquare ℚ Y ∧
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (X ⊕ Fin 1)) 0 Y = 1 ∧
    IsComulSquare ℚ y ∧ GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 0 y = 1 ∧
    completedChordsToJacobi ℚ D.closed Y = completedChordsToJacobi ℚ D.closed
      (D.withNu Φ fun x => D.numMinima x + Sum.elim n (fun _ => 1) x) ∧
    completedChordsToJacobi ℚ D'.closed y = completedChordsToJacobi ℚ D'.closed
      (D'.withNu Φ fun x => D'.numMinima x + n x)

open QTangleDecomposition

/-- **Further powers of `ν` on the kept components.** -/
theorem ShedsCircle.addNu {D : QTangleDecomposition (X ⊕ Fin 1)} {D' : QTangleDecomposition X}
    (h : ShedsCircle Φ ε 0 D D') (hG : IsGroupLike Φ) (n : X → ℕ) :
    ShedsCircle Φ ε n D D' := by
  obtain ⟨hc, Y, y, hY, hYc, hY0, hyc, hy0, eY, ey⟩ := h
  set b : CompletedChordAlgebra ℚ X := singles fun x => nu Φ ^ n x with hb
  have hbc : IsComulSquare ℚ b := IsComulSquare.list_prod fun w hw => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
    refine IsComulSquare.pull ?_ _
    dsimp only
    rw [← List.prod_replicate]
    exact IsComulSquare.list_prod fun v hv => by
      rw [List.eq_of_mem_replicate hv]
      exact isComulSquare_nu hG.component_zero hG.isComulSquare
  have hb0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 0 b = 1 := by
    refine List.prod_induction
      (fun v => GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 0 v = 1)
      (fun v w hv hw => by rw [GradedCompletion.component_zero_mul, hv, hw, one_mul])
      GradedCompletion.component_zero_one fun v hv => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
    dsimp only
    rw [CompletedChordAlgebra.component_pull, ← List.prod_replicate]
    rw [List.prod_induction (fun v : CompletedChordAlgebra ℚ (Fin 1) =>
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0 v = 1)
      (fun v w hv hw => by rw [GradedCompletion.component_zero_mul, hv, hw, one_mul])
      GradedCompletion.component_zero_one fun v hv => by
        rw [List.eq_of_mem_replicate hv, component_zero_nu Φ hG.component_zero], map_one]
  have hbl : pull ℚ (Sum.getLeft? : X ⊕ Fin 1 → Option X) b =
      singles (Sum.elim (fun x => nu Φ ^ n x) fun _ => (1 : CompletedChordAlgebra ℚ (Fin 1))) := by
    have hperm : ((Finset.univ (α := X)).toList.map Sum.inl ++
        (Finset.univ (α := Fin 1)).toList.map Sum.inr).Perm
        (Finset.univ (α := X ⊕ Fin 1)).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
        ⟨(Finset.nodup_toList _).map Sum.inl_injective,
          (Finset.nodup_toList _).map Sum.inr_injective, by simp⟩)
        (Finset.nodup_toList _)).mpr fun z => by rcases z with z | z <;> simp [Fin.fin_one_eq_zero]
    simp only [b, singles, map_list_prod, List.map_map]
    rw [← (hperm.map _).prod_eq' (List.pairwise_of_forall_mem_list fun v hv _ _ => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
        exact commute_completed_pull_single _ _ _),
      List.map_append, List.prod_append, List.map_map, List.map_map,
      List.prod_eq_one (l := (Finset.univ (α := Fin 1)).toList.map _) fun w hw => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hw
        exact map_one _, mul_one]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp_apply, CompletedChordAlgebra.pull_pull, Sum.elim_inl]
    refine congrArg (fun f => pull ℚ f _) (funext fun z => ?_)
    rcases z with z | z <;> simp [singleStrand]
  have hn : ∀ x, D.numMinima x + Sum.elim n (fun _ => 1) x =
      (D.numMinima x + Sum.elim (0 : X → ℕ) (fun _ => 1) x) + Sum.elim n (fun _ => 0) x := by
    rintro (x | x) <;> simp
  refine ⟨hc, _, _, hY.mul_kept b, ((hbc.pull _)).mul hYc, ?_, hbc.mul hyc, ?_, ?_, ?_⟩
  · rw [GradedCompletion.component_zero_mul, CompletedChordAlgebra.component_pull, hb0, map_one,
      hY0, one_mul]
  · rw [GradedCompletion.component_zero_mul, hb0, hy0, one_mul]
  · rw [funext hn, withNu_add, hbl,
      show (fun x => nu Φ ^ Sum.elim n (fun _ : Fin 1 => 0) x) =
        Sum.elim (fun x => nu Φ ^ n x) fun _ => 1 from funext fun x => by
          rcases x with x | x <;> simp]
    exact completedChordsToJacobi_singles_congr _ id _ eY
  · simp only [Pi.zero_apply, add_zero] at ey
    rw [withNu_add, hb]
    exact completedChordsToJacobi_singles_congr _ id _ ey

variable {T : QTangleDecomposition (X' ⊕ Fin 1)} {T' : QTangleDecomposition X'}
  {A : QTangleDecomposition (X ⊕ Fin 1)} {A' : QTangleDecomposition X} {U : QTangleDecomposition W}

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The pieces `ι` of `T` are those `ι'` of `T'` and the circle. Gluing the series of `A` and of
`U` along them gives the shedding of the stacks. -/
theorem ShedsCircle.of_sites (h : ShedsCircle Φ ε 0 A A') (hG : IsGroupLike Φ)
    (hclT : T.closed = Sum.elim T'.closed fun _ => true)
    (e : (X ⊕ Fin 1) ⊕ W ≃ ι) (e' : X ⊕ W ≃ ι') (c' : X' → List ι')
    {p' : ι' → X' × ℕ} (hp' : Function.Injective p') (hsite' : ∀ x, ∀ t ∈ c' x, (p' t).1 = x)
    (hord' : ∀ x, (c' x).Pairwise fun a b => (p' a).2 < (p' b).2)
    (hsurj : ∀ x, ∃ t, (p' t).1 = x)
    (hT : ∀ (p : ι → (X' ⊕ Fin 1) × ℕ) (c : X' ⊕ Fin 1 → List ι),
      (∀ x, c (.inl x) = (c' x).map fun t => e (Sum.map Sum.inl id (e'.symm t))) →
      (∀ i, c (.inr i) = [e (.inl (.inr i))]) → Function.Injective p →
      (∀ x, ∀ t ∈ c x, (p t).1 = x) → (∀ x, (c x).Pairwise fun a b => (p a).2 < (p b).2) → ∀ Y,
      completedChordsToJacobi ℚ A.closed Y = completedChordsToJacobi ℚ A.closed
        (A.withNu Φ fun z => A.numMinima z + Sum.elim (0 : X → ℕ) (fun _ => 1) z) →
      completedChordsToJacobi ℚ T.closed (glue ℚ p (fun _ => false)
        (pull ℚ (fun z => (e.symm z).getLeft?) Y *
          pull ℚ (fun z => (e.symm z).getRight?) (U.withNu Φ U.numMinima))) =
      completedChordsToJacobi ℚ T.closed
        (T.withNu Φ fun z => T.numMinima z + Sum.elim (0 : X' → ℕ) (fun _ => 1) z))
    (hT' : ∀ y, completedChordsToJacobi ℚ A'.closed y =
        completedChordsToJacobi ℚ A'.closed (A'.withNu Φ A'.numMinima) →
      completedChordsToJacobi ℚ T'.closed (glue ℚ p' (fun _ => false)
        (pull ℚ (fun z => (e'.symm z).getLeft?) y *
          pull ℚ (fun z => (e'.symm z).getRight?) (U.withNu Φ U.numMinima))) =
      completedChordsToJacobi ℚ T'.closed (T'.withNu Φ T'.numMinima)) :
    ShedsCircle Φ ε 0 T T' := by
  obtain ⟨hc, Y, y, hY, hYc, hY0, hyc, hy0, eY, ey⟩ := h
  let lab : (X ⊕ Fin 1) ⊕ W → (X' ⊕ Fin 1) × ℕ := Sum.elim
    (Sum.elim (fun x => (.inl (p' (e' (.inl x))).1, (p' (e' (.inl x))).2)) fun i => (.inr i, 0))
    fun w => (.inl (p' (e' (.inr w))).1, (p' (e' (.inr w))).2)
  let p : ι → (X' ⊕ Fin 1) × ℕ := fun t => lab (e.symm t)
  have hinc : ∀ t, lab (Sum.map Sum.inl id (e'.symm t)) = (.inl (p' t).1, (p' t).2) := fun t => by
    obtain ⟨u, rfl⟩ := e'.surjective t
    rw [e'.symm_apply_apply]
    rcases u with x | w <;> rfl
  have hlab : Function.Injective lab := by
    rintro ((a | a) | a) ((b | b) | b) he <;> simp [lab] at he ⊢ <;>
      first
      | exact he
      | (have := e'.injective (hp' (Prod.ext he.1 he.2)); simp at this; exact this)
      | (have := e'.injective (hp' (Prod.ext he.1 he.2)); simp at this)
  have hp : Function.Injective p := hlab.comp e.symm.injective
  have hpm : ∀ t, p (e (Sum.map Sum.inl id (e'.symm t))) = (.inl (p' t).1, (p' t).2) := fun t => by
    simp only [p, e.symm_apply_apply, hinc]
  set b := U.withNu Φ U.numMinima
  have hb0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ W) 0 b = 1 :=
    LMOExamples.component_zero_withNu U Φ hG.component_zero _
  have hbc : IsComulSquare ℚ b := U.isComulSquare_withNu hG.component_zero hG.isComulSquare _
  have hj := hY.join b e e' hp hp' hsurj (fun _ => by simp [p, lab]) (fun _ => by simp [p, lab])
    fun _ => by simp [p, lab]
  refine ⟨hclT, _, _, hj, ((hYc.pull _).mul (hbc.pull _)).glue _ _, ?_,
    ((hyc.pull _).mul (hbc.pull _)).glue _ _, ?_,
    hT p (Sum.elim (fun x => (c' x).map fun t => e (Sum.map Sum.inl id (e'.symm t)))
      fun i => [e (.inl (.inr i))]) (fun _ => rfl) (fun _ => rfl) hp ?_ ?_ Y eY, ?_⟩
  · rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_zero_mul,
      CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull, hY0, hb0,
      map_one, map_one, one_mul, ChordAlgebra.glue_one hp]
  · rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_zero_mul,
      CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull, hy0, hb0,
      map_one, map_one, one_mul, ChordAlgebra.glue_one hp']
  · rintro (x | i) t ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      rw [hpm]
      exact congrArg Sum.inl (hsite' x s hs)
    · cases List.mem_singleton.mp ht
      simp [p, lab]
  · rintro (x | i)
    · refine List.pairwise_map.mpr ((hord' x).imp fun {a b} hab => ?_)
      rw [hpm, hpm]
      exact hab
    · exact List.pairwise_singleton _ _
  · simpa only [Pi.zero_apply, add_zero] using hT' y (by simpa only [Pi.zero_apply, add_zero] using ey)

/-- **A diagram above keeps the shedding.** -/
theorem ShedsCircle.stack_above (h : ShedsCircle Φ ε 0 A A') (hG : IsGroupLike Φ)
    (hclT : T.closed = Sum.elim T'.closed fun _ => true)
    {c' : X' → List (W ⊕ X)} (hs' : T'.IsStack U A' c')
    (hs : T.IsStack U A (Sum.elim (fun x => (c' x).map (Sum.map id Sum.inl))
      fun i => [.inr (.inr i)])) :
    ShedsCircle Φ ε 0 T T' := by
  obtain ⟨p', hp', hsite', hord', hsurj⟩ := hs'.exists_sites
  refine h.of_sites (U := U) hG hclT (Equiv.sumComm _ W) (Equiv.sumComm X W) c' hp' hsite' hord' hsurj
    (fun p c hcl hcr hp hsite hord Y eY => ?_) fun y ey => ?_
  · have hc : c = Sum.elim (fun x => (c' x).map (Sum.map id Sum.inl)) fun i => [.inr (.inr i)] := by
      funext z
      rcases z with x | i
      · rw [hcl]
        exact List.map_congr_left fun t _ => by rcases t with w | y <;> rfl
      · exact hcr i
    subst hc
    rw [← hs.completedChordsToJacobi_glue_eq hp hsite hord U.numMinima _ _ ?_ rfl eY]
    · exact congrArg (fun v => completedChordsToJacobi ℚ T.closed (glue ℚ p (fun _ => false) v))
        ((CompletedChordAlgebra.commute_pull_pull_of_disjoint ℚ _ _
          (fun z => by rcases z with z | z <;> simp) Y _).eq.trans
          (congrArg₂ (fun f f' => pull ℚ f _ * pull ℚ f' Y)
            (funext fun z => by rcases z with z | z <;> simp)
            (funext fun z => by rcases z with z | z <;> simp)))
    · rintro (x | i)
      · simp [hs.numMinima_eq, List.map_map, Function.comp_def]
        refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
        rcases t with w | y <;> simp
      · simp [hs.numMinima_eq]
  · rw [← hs'.completedChordsToJacobi_glue_eq hp' hsite' hord' U.numMinima _ _
      hs'.numMinima_eq rfl ey]
    exact congrArg (fun v => completedChordsToJacobi ℚ T'.closed (glue ℚ p' (fun _ => false) v))
      ((CompletedChordAlgebra.commute_pull_pull_of_disjoint ℚ _ _
        (fun z => by rcases z with z | z <;> simp) y _).eq.trans
        (congrArg₂ (fun f f' => pull ℚ f _ * pull ℚ f' y)
          (funext fun z => by rcases z with z | z <;> simp)
          (funext fun z => by rcases z with z | z <;> simp)))

/-- **A diagram below keeps the shedding.** -/
theorem ShedsCircle.stack_below (h : ShedsCircle Φ ε 0 A A') (hG : IsGroupLike Φ)
    (hclT : T.closed = Sum.elim T'.closed fun _ => true)
    {c' : X' → List (X ⊕ W)} (hs' : T'.IsStack A' U c')
    (hs : T.IsStack A U (Sum.elim (fun x => (c' x).map (Sum.map Sum.inl id))
      fun i => [.inl (.inr i)])) :
    ShedsCircle Φ ε 0 T T' := by
  obtain ⟨p', hp', hsite', hord', hsurj⟩ := hs'.exists_sites
  refine h.of_sites (U := U) hG hclT (Equiv.refl _) (Equiv.refl _) c' hp' hsite' hord' hsurj
    (fun p c hcl hcr hp hsite hord Y eY => ?_) fun y ey => ?_
  · have hc : c = Sum.elim (fun x => (c' x).map (Sum.map Sum.inl id)) fun i => [.inl (.inr i)] := by
      funext z
      rcases z with x | i
      · exact hcl x
      · exact hcr i
    subst hc
    rw [← hs.completedChordsToJacobi_glue_eq hp hsite hord _ U.numMinima _ ?_ eY rfl]
    · exact congrArg (fun v => completedChordsToJacobi ℚ T.closed (glue ℚ p (fun _ => false) v))
        (congrArg₂ (fun f f' => pull ℚ f Y * pull ℚ f' _)
          (funext fun z => by rcases z with z | z <;> simp)
          (funext fun z => by rcases z with z | z <;> simp))
    · rintro (x | i)
      · simp [hs.numMinima_eq, List.map_map, Function.comp_def]
        refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
        rcases t with y | w <;> simp
      · simp [hs.numMinima_eq]
  · rw [← hs'.completedChordsToJacobi_glue_eq hp' hsite' hord' _ U.numMinima _
      hs'.numMinima_eq ey rfl]
    exact congrArg (fun v => completedChordsToJacobi ℚ T'.closed (glue ℚ p' (fun _ => false) v))
      (congrArg₂ (fun f f' => pull ℚ f y * pull ℚ f' _)
        (funext fun z => by rcases z with z | z <;> simp)
        (funext fun z => by rcases z with z | z <;> simp))

end FiniteTypeFoundations

end
