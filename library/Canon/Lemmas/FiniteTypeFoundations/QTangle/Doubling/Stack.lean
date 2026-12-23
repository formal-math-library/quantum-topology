/-
Doubles of diagrams one above the other.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Basic
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.Jacobi.StrandResolution.Bijective
import Canon.Lemmas.StrandChord.FibreSlide

/-!
# Doubles of stacked diagrams

The double of one diagram above the double of another is a double of the stacked diagram.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsStack.exists_withNu_eq`: the value of a stack
  without circles, as a series of chord diagrams.
* `FiniteTypeFoundations.QTangleDecomposition.IsDouble.stack`: doubles of stacks.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue fibreTwist IsCabledGluing pushExponent)

variable {X Y Z X' Y' Z' : Type}

/-- Series with the same Jacobi diagrams on intervals are equal. -/
theorem completedChordsToJacobi_injective {R : Type*} [CommRing R] [Fintype X] [DecidableEq X] :
    Function.Injective (completedChordsToJacobi R fun _ : X => false) := fun a b h => by
  refine GradedCompletion.ext fun d => StrandResolution.chordsToJacobi_injective R ?_
  exact congrFun (congrArg Subtype.val h) d

/-- A sum of differences along a chain in which each term cancels the one before. -/
theorem sum_sub_of_isChain {α : Type*} {r : α → α → Prop} {l : List α} (hl : l ≠ [])
    (hc : l.IsChain r) (u v : α → ℤ) (h : ∀ a b, r a b → v a = u b) :
    (l.map fun a => u a - v a).sum = u (l.head hl) - v (l.getLast hl) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp
    · obtain ⟨h₁, hc⟩ := List.isChain_cons_cons.mp hc
      rw [List.map_cons, List.sum_cons, ih (List.cons_ne_nil _ _) hc, h a b h₁,
        List.getLast_cons (List.cons_ne_nil _ _)]
      simp

namespace QTangleDecomposition

variable {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c : X → List (Y ⊕ Z)} {R : Type*} [CommRing R] [Algebra ℚ R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The value of a stack without circles** is that of its parts, with the pieces glued. -/
theorem IsStack.exists_withNu_eq (h : D.IsStack A B c) (hD : ∀ x, D.closed x = false) :
    ∃ p : Y ⊕ Z → X × ℕ, Function.Injective p ∧ (∀ x t, t ∈ c x ↔ (p t).1 = x) ∧
      (∀ x i (hi : i < (c x).length), (p (c x)[i]).2 = i) ∧
      D.withNu Φ D.numMinima = glue R p (fun _ => false)
        (pull R (Sum.elim some fun _ => none) (A.withNu Φ A.numMinima) *
          pull R (Sum.elim (fun _ => none) some) (B.withNu Φ B.numMinima)) := by
  let : BEq (Y ⊕ Z) := instBEqOfDecidableEq
  choose site hsite using h.joining.toIsCutting.cover
  have hsite' : ∀ {x t}, t ∈ c x → site t = x := fun {x t} ht => by
    by_contra hne
    exact h.joining.toIsCutting.disjoint _ _ hne (hsite t) ht
  let p : Y ⊕ Z → X × ℕ := fun t => (site t, (c (site t)).idxOf t)
  have hp : Function.Injective p := by
    intro s t hst
    simp only [p, Prod.mk.injEq] at hst
    rw [← hst.1] at hst
    exact (List.idxOf_inj (hsite s)).mp hst.2
  have hidx : ∀ x i (hi : i < (c x).length), (p (c x)[i]).2 = i := fun x i hi => by
    simp only [p, hsite' (List.getElem_mem hi), (h.joining.toIsCutting.nodup x).idxOf_getElem]
  refine ⟨p, hp, fun x t => ⟨hsite', fun e => e ▸ hsite t⟩, hidx, ?_⟩
  have hcl : D.closed = fun _ => false := funext hD
  refine completedChordsToJacobi_injective (Subtype.ext (funext fun d => ?_))
  have hj : IsJoining (skeletonKinds fun _ : Y ⊕ Z => false) (skeletonKinds fun _ : X => false) c :=
    hcl ▸ h.isJoining
  rw [completedChordsToJacobi_glue hp hj (fun x t => hsite') fun x =>
    ⟨c x, SiteKind.SameLegs.refl _ _, List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      rwa [hidx, hidx]⟩]
  have gen : ∀ (cl : X → Bool) (_ : cl = fun _ => false)
      (hj' : IsJoining (skeletonKinds fun _ : Y ⊕ Z => false) (skeletonKinds cl) c) u v,
      (completedChordsToJacobi R cl u).1 d = joinSpace R hj' v →
        (completedChordsToJacobi R (fun _ => false) u).1 d = joinSpace R hj v := by
    rintro _ rfl hj' u v e
    exact e
  exact gen _ hcl h.isJoining _ _ (h.completedChordsToJacobi_withNu Φ A.numMinima B.numMinima
    D.numMinima h.numMinima_eq d)

omit [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
/-- A chain of linked pieces from an outer line to an outer line is determined by its first
piece. -/
theorem eq_of_isChain_link_of_outside {l l' : List (Y ⊕ Z)} (hl : l ≠ []) (hl' : l' ≠ [])
    (hc : l.IsChain (Link A B)) (hc' : l'.IsChain (Link A B)) (hh : l.head hl = l'.head hl')
    (he : EndsOutside A B (l.getLast hl)) (he' : EndsOutside A B (l'.getLast hl')) : l = l' := by
  induction l generalizing l' with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rcases l' with _ | ⟨a', l'⟩
    · exact absurd rfl hl'
    obtain rfl : a = a' := hh
    rcases l with _ | ⟨b, l⟩ <;> rcases l' with _ | ⟨b', l'⟩
    · rfl
    · exact absurd he (List.isChain_cons_cons.mp hc').1.not_endsOutside
    · exact absurd he' (List.isChain_cons_cons.mp hc).1.not_endsOutside
    · obtain ⟨h₁, hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨h₂, hc'⟩ := List.isChain_cons_cons.mp hc'
      exact congrArg (a :: ·) (ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hc hc'
        (h₁.right_unique h₂) (by simpa using he) (by simpa using he'))

omit [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
/-- The half turns along linked pieces: what remains are the two ends. -/
theorem sum_halfTurns_of_isChain {l : List (Y ⊕ Z)} (hl : l ≠ []) (hc : l.IsChain (Link A B)) :
    (l.map (Sum.elim A.halfTurns B.halfTurns)).sum =
      (if (Sum.elim A.entryPlace B.entryPlace (l.head hl)).1 then (0 : ℤ) else 1) -
        if (Sum.elim A.exitPlace B.exitPlace (l.getLast hl)).1 then 1 else 0 := by
  refine Eq.trans (congrArg (fun f => (l.map f).sum) (funext ?_)) (sum_sub_of_isChain hl hc
    (fun t => if (Sum.elim A.entryPlace B.entryPlace t).1 then (0 : ℤ) else 1)
    (fun t => if (Sum.elim A.exitPlace B.exitPlace t).1 then (1 : ℤ) else 0) ?_)
  · rintro (y | z) <;> rfl
  · rintro (y | z) (y' | z') h
    · exact h.elim
    · obtain ⟨-, -, i, hi, hi'⟩ := h
      simp [hi, hi']
    · obtain ⟨-, -, i, hi, hi'⟩ := h
      simp [hi, hi']
    · exact h.elim

variable {D' : QTangleDecomposition X'} {A' : QTangleDecomposition Y'}
  {B' : QTangleDecomposition Z'} {c' : X' → List (Y' ⊕ Z')} [Fintype X'] [DecidableEq X']
  [Fintype Y'] [DecidableEq Y'] [Fintype Z'] [DecidableEq Z']
  {χ : (CompletedChordAlgebra R (Fin 2))ˣ} {t m b : NonAssocWord (Bool × Bool)}

/-- **Doubles one above the other.** -/
theorem IsDouble.stack (hχ : pullU R ![some 1, some 0] χ = χ) (h : D.IsLinkedStack A B c)
    (h' : D'.IsLinkedStack A' B' c') (hD : ∀ x, D.closed x = false) (hA : A.IsDouble Φ χ t m A')
    (hB : B.IsDouble Φ χ m b B') : D.IsDouble Φ χ t b D' := by
  obtain ⟨fA, eA, xA, vA⟩ := hA.exists_over
  obtain ⟨fB, eB, xB, vB⟩ := hB.exists_over
  set F : Y' ⊕ Z' → Y ⊕ Z := Sum.map fA fB with hF
  have hlink : ∀ u u', Link A' B' u u' → Link A B (F u) (F u') := by
    rintro (y | z) (y' | z') hl
    · exact hl.elim
    · obtain ⟨-, -, i, hi, hi'⟩ := hl
      exact ⟨hA.arc _, hB.arc _, _, by rw [xA, hi]; rfl, by rw [eB, hi']; rfl⟩
    · obtain ⟨-, -, i, hi, hi'⟩ := hl
      exact ⟨hA.arc _, hB.arc _, _, by rw [xB, hi]; rfl, by rw [eA, hi']; rfl⟩
    · exact hl.elim
  have hD' : ∀ x, D'.closed x = false := fun x' => by
    by_contra hx'
    rcases h'.linkage.circle x' (Bool.eq_true_of_not_eq_false hx') with ⟨y | z, -, hu⟩ | hl
    · exact Bool.false_ne_true ((hA.arc' y).symm.trans hu)
    · exact Bool.false_ne_true ((hB.arc' z).symm.trans hu)
    have hpos := List.length_pos_iff.2 (h'.linkage.ne_nil x')
    obtain ⟨x, hx⟩ := h.joining.toIsCutting.cover
      (F ((c' x')[0 % (c' x').length]'(Nat.mod_lt _ hpos)))
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    have key : ∀ k, ∃ hk : i + k < (c x).length,
        (c x)[i + k] = F ((c' x')[k % (c' x').length]'(Nat.mod_lt _ hpos)) := by
      intro k
      induction k with
      | zero => exact ⟨hi, e⟩
      | succ k ih =>
        obtain ⟨hk, ek⟩ := ih
        have hl := hlink _ _ (link_mod hl (h'.linkage.chain x') k)
        rw [← ek] at hl
        have hk' : i + (k + 1) < (c x).length := by
          by_contra hlt
          refine hl.not_endsOutside ?_
          have := (h.linkage.arc x (hD x)).2
          rw [List.getLast_eq_getElem] at this
          convert this using 2
          omega
        exact ⟨hk', (List.isChain_iff_getElem.1 (h.linkage.chain x) (i + k) hk').right_unique hl⟩
    obtain ⟨hk, -⟩ := key (c x).length
    omega
  have hstart : ∀ u, StartsOutside A' B' u → StartsOutside A B (F u) := by
    rintro (y | z) ⟨-, e⟩
    · exact ⟨hA.arc _, by rw [eA]; exact e⟩
    · exact ⟨hB.arc _, by rw [eB]; exact e⟩
  have hend : ∀ u, EndsOutside A' B' u → EndsOutside A B (F u) := by
    rintro (y | z) ⟨-, e⟩
    · exact ⟨hA.arc _, by rw [xA]; exact e⟩
    · exact ⟨hB.arc _, by rw [xB]; exact e⟩
  obtain ⟨p, hp, hpc, hpi, hv⟩ := h.toIsStack.exists_withNu_eq (Φ := Φ) hD
  obtain ⟨p', hp', hpc', hpi', hv'⟩ := h'.toIsStack.exists_withNu_eq (Φ := Φ) hD'
  have hne' := h'.linkage.ne_nil
  let f : X' → X := fun x' => (p (F ((c' x').head (hne' x')))).1
  have hcf : ∀ x', c (f x') = (c' x').map F := fun x' => by
    have hmem : F ((c' x').head (hne' x')) ∈ c (f x') := (hpc _ _).mpr rfl
    have harc := h'.linkage.arc x' (hD' x')
    refine eq_of_isChain_link_of_outside (h.linkage.ne_nil _) (by simp [hne' x'])
      (h.linkage.chain _)
      ((List.isChain_map _).mpr ((h'.linkage.chain x').imp fun _ _ => hlink _ _)) ?_
      (h.linkage.arc _ (hD _)).2 ?_
    · rw [List.head_map]
      exact (h.linkage.eq_head_of_startsOutside hmem (hstart _ harc.1)).2
    · rw [List.getLast_map]
      exact hend _ harc.2
  have hglue : IsCabledGluing p p' F f := by
    refine ⟨hp, hp', fun u => ?_, fun u => ?_, fun s k hk => ?_⟩
    · refine ((hpc _ _).mp ?_).symm
      rw [hcf]
      exact List.mem_map_of_mem ((hpc' _ u).mpr rfl)
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((hpc' _ u).mpr rfl)
      have hi' : i < (c (f (p' u).1)).length := by rwa [hcf, List.length_map]
      have e' : (c (f (p' u).1))[i] = F u := by simp [hcf, e]
      have h1 := hpi' _ i hi
      have h2 := hpi _ i hi'
      rw [e] at h1
      rw [e'] at h2
      rw [h1, h2]
    · have hs : s ∈ c (f k) := (hpc _ _).mpr hk.symm
      rw [hcf] at hs
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      exact ⟨u, rfl, (hpc' _ _).mp hu⟩
  refine ⟨h.top.trans hA.top, h.bottom.trans hB.bottom, h'.top.trans hA.top',
    h'.bottom.trans hB.bottom', hD, hD', f, fun x' => ?_, fun x' => ?_, ?_⟩
  · rw [h.entry _ (hD _), h'.entry _ (hD' _)]
    simp only [hcf, List.head_map]
    have harc := (h'.linkage.arc x' (hD' x')).1
    generalize (c' x').head _ = u at harc
    rcases u with y | z
    · exact (eA y).trans (by simp [sourcePlace, harc.2])
    · exact (eB z).trans (by simp [sourcePlace, harc.2])
  · rw [h.exit _ (hD _), h'.exit _ (hD' _)]
    simp only [hcf, List.getLast_map]
    have harc := (h'.linkage.arc x' (hD' x')).2
    generalize (c' x').getLast _ = u at harc
    rcases u with y | z
    · exact (xA y).trans (by simp [sourcePlace, harc.2])
    · exact (xB z).trans (by simp [sourcePlace, harc.2])
  · have hturn : pushExponent p (Sum.elim A.halfTurns B.halfTurns) = D.halfTurns := by
      funext x
      have hx := sum_halfTurns_of_isChain (h.linkage.ne_nil x) (h.linkage.chain x)
      rw [← h.entry _ (hD x), ← h.exit _ (hD x)] at hx
      rw [← List.sum_toFinset _ (h.joining.toIsCutting.nodup x)] at hx
      refine Eq.trans (Finset.sum_congr (Finset.ext fun s => ?_) fun _ _ => rfl) hx
      rw [Finset.mem_filter, List.mem_toFinset, hpc]
      exact and_iff_right (Finset.mem_univ s)
    rw [hv', vA, vB, CompletedChordAlgebra.fibreTwist_sum_mul_pull hχ,
      hglue.glue_fibreTwist_mul_pull hχ, hturn, ← hv]

end QTangleDecomposition

end FiniteTypeFoundations

end
