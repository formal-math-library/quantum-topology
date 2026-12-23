import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeKernel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.StackLift
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StandardEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing

/-!
# A stack of presented tangles is drawn by the stack of their diagrams

Let diagrams present the upper tangle, a row of clasps and the lower tangle, all with standard
end points. A framed tangle that is, up to sliding the ends, the three tangles stacked is then
presented by a diagram that is the stack of the three diagrams, and its circles are those of the
upper and lower tangles and the arcs closed through the clasps.

## Main results

* `FiniteTypeFoundations.exists_stackedDiagram`: the diagram of the stack.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi TangleB CompositeKernel

namespace QTangleDecomposition

variable {X Y Z : Type} {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c c' : X → List (Y ⊕ Z)}

/-- The pieces of a circle of a stack may begin at any of them. -/
theorem IsStack.of_sameLegs (h : D.IsStack A B c)
    (hc : ∀ x, (skeletonKinds D.closed x).SameLegs (c x) (c' x)) : D.IsStack A B c' := by
  have hp : ∀ x, (c x).Perm (c' x) := fun x => (hc x).perm
  refine ⟨h.levels, h.top, h.middle, h.bottom, ⟨⟨fun x => (hp x).nodup_iff.1
    (h.joining.toIsCutting.nodup x), fun x y hne u hu hu' => h.joining.toIsCutting.disjoint x y hne
      ((hp x).mem_iff.2 hu) ((hp y).mem_iff.2 hu'), fun u => ?_⟩, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := h.joining.toIsCutting.cover u
    exact ⟨x, (hp x).mem_iff.1 hx⟩
  · rcases h.joining.kind x with ⟨u, hu, hu'⟩ | ⟨hu, hκ⟩
    · exact Or.inl ⟨u, List.perm_singleton.1 (hu ▸ (hp x).symm), hu'⟩
    · exact Or.inr ⟨fun u h' => hu u ((hp x).mem_iff.2 h'), hκ⟩
  · refine (h.walk x).trans ?_
    have := hc x
    cases hx : D.closed x <;> simp only [skeletonKinds, hx, cond] at this ⊢
    · exact SiteKind.SameLegs.of_eq _ (congrArg _ (this : c x = c' x))
    · obtain ⟨n, hn⟩ := (this : (c x).IsRotated (c' x))
      rw [← hn, List.rotate_eq_drop_append_take_mod, List.flatMap_append]
      conv_lhs => rw [← List.take_append_drop (n % (c x).length) (c x), List.flatMap_append]
      exact List.isRotated_append

/-- A linked stack has the pieces of any linked lists, up to naming its components. -/
theorem IsLinkedStack.exists_pieces {W : Type} {closed : W → Bool} {c₀ : W → List (Y ⊕ Z)}
    (h : D.IsLinkedStack A B c) (hc₀ : Linkage A B closed c₀) :
    ∃ π : W ≃ X, D.IsStack A B (fun x => c₀ (π.symm x)) ∧ ∀ w, D.closed (π w) = closed w ∧
      (closed w = false →
        D.entryPlace (π w) = Sum.elim A.entryPlace B.entryPlace ((c₀ w).head (hc₀.ne_nil w)) ∧
        D.exitPlace (π w) =
          Sum.elim A.exitPlace B.exitPlace ((c₀ w).getLast (hc₀.ne_nil w))) := by
  obtain ⟨π, hπ⟩ := h.linkage.exists_equiv hc₀
  refine ⟨π, h.toIsStack.of_sameLegs fun x => ?_, fun w => ⟨(hπ w).1, fun hw => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := π.surjective x
    rw [π.symm_apply_apply, show skeletonKinds D.closed (π w) = skeletonKinds closed w by
      simp only [skeletonKinds, (hπ w).1]]
    exact (hπ w).2
  · have hcl : D.closed (π w) = false := (hπ w).1.trans hw
    have he : c (π w) = c₀ w := by
      have := (hπ w).2
      simpa only [skeletonKinds, hw, cond, SiteKind.SameLegs] using this
    rw [h.entry _ hcl, h.exit _ hcl]
    simp only [he, and_self]

end QTangleDecomposition

open QTangleDecomposition

variable {g f h k l : ℕ}

/-- The arcs of a diagram of a presentation are intervals. -/
private theorem closed_presented {S : FramedTangleB (g + f) k}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hD : D.Presents (presentationComponents g f k) S) :
    (∀ a, D.closed (Sum.inl a) = false) ∧ ∀ b, D.closed (Sum.inr b) = true := by
  simp [closed_of_presents hD]

/-- The components of the stack of a row of clasps on a lower diagram. -/
private def middleLists :
    (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k)) :=
  Sum.elim
    (Sum.elim (fun i => [.inl (.inl i)]) fun i => [.inr (.inl (.inl i)), .inl (.inr i)])
    (Sum.elim (fun j => [.inr (.inl (.inr j))]) fun a => [.inr (.inr a)])

/-- The component of a piece of the stack of a row of clasps on a lower diagram. -/
private def middleOwner :
    ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k) → (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) :=
  Sum.elim Sum.inl
    (Sum.elim (Sum.elim (fun i => .inl (.inr i)) fun j => .inr (.inl j)) fun a => .inr (.inr a))

private theorem isCutting_middleLists : IsCutting (middleLists (g := g) (f := f) (k := k)) := by
  have hown : ∀ w, ∀ u ∈ middleLists (g := g) (f := f) (k := k) w, middleOwner u = w := by
    rintro ((i | i) | (j | a)) <;> simp [middleLists, middleOwner]
  refine ⟨?_, fun w w' hne u hu hu' => hne ((hown w u hu).symm.trans (hown w' u hu')),
    fun u => ⟨middleOwner u, ?_⟩⟩
  · rintro ((i | i) | (j | a)) <;> simp [middleLists]
  · rcases u with (i | i) | ((i | j) | a) <;> simp [middleLists, middleOwner]

/-- **The stack of a row of clasps on a lower diagram.** -/
private theorem exists_middleStack {SC : FramedTangleB (g + g) 0} {SM : FramedTangleB (g + f) k}
    {DT : QTangleDecomposition (ArcIndex g g)} {DM : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hDT : DT.Presents (finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm) SC)
    (hSC : HasStandardEnds SC) (hDM : DM.Presents (presentationComponents g f k) SM)
    (hSM : HasStandardEnds SM) (hm : DT.bottom = DM.top) :
    ∃ (m : ℕ) (D₂ : QTangleDecomposition (Fin m))
      (c₂ : Fin m → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k)))
      (π : (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) ≃ Fin m),
      D₂.IsStack DT DM c₂ ∧ D₂.slabWord = DM.slabWord ++ DT.slabWord ∧
      (∀ w, c₂ (π w) = middleLists w) ∧
      (∀ w, D₂.closed (π w) = Sum.elim (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim (fun _ => false) fun _ => true) w) ∧
      (∀ i, D₂.entryPlace (π (.inl (.inl i))) = endPlace (g := g) (f := g) (.inl i) false ∧
        D₂.exitPlace (π (.inl (.inl i))) = endPlace (g := g) (f := g) (.inl i) true) ∧
      ∀ j, D₂.entryPlace (π (.inr (.inl j))) = endPlace (g := g) (f := f) (.inr j) false ∧
        D₂.exitPlace (π (.inr (.inl j))) = endPlace (g := g) (f := f) (.inr j) true := by
  obtain ⟨m, E, c, hE, hword, -, -⟩ := exists_stack DT DM hm
  have hTc : ∀ a, DT.closed a = false := fun a => by
    obtain ⟨T, -, -, ⟨hc, -⟩, -⟩ := hDT
    simpa using hc a
  obtain ⟨hMc, hMc'⟩ := closed_presented hDM
  have hTi : ∀ a, DT.entryPlace a = endPlace a false := fun a =>
    hSC.entryPlace_eq hDT (a := a) rfl
  have hTo : ∀ a, DT.exitPlace a = endPlace a true := fun a => hSC.exitPlace_eq hDT (a := a) rfl
  have hMi : ∀ a, DM.entryPlace (.inl a) = endPlace a false := fun a =>
    hSM.entryPlace_eq hDM (a := a) rfl
  have hMo : ∀ a, DM.exitPlace (.inl a) = endPlace a true := fun a =>
    hSM.exitPlace_eq hDM (a := a) rfl
  set closed : (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) → Bool :=
    Sum.elim (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun _ => false) fun _ => true)
  have hL : Linkage DT DM closed middleLists := by
    refine ⟨⟨isCutting_middleLists, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro ((i | i) | (j | a)) <;> simp [middleLists, skeletonKinds, closed, hTc, hMc, hMc']
    · rintro ((i | i) | (j | a)) <;> simp [middleLists]
    · rintro ((i | i) | (j | a)) <;> simp [middleLists, Link, hTc, hMc, hTi, hMo, endPlace]
    · rintro ((i | i) | (j | a)) hw <;> simp [closed] at hw <;>
        simp [middleLists, StartsOutside, EndsOutside, hTc, hMc, hTi, hTo, hMi, hMo, endPlace]
    · rintro ((i | i) | (j | a)) hw <;> simp [closed] at hw
      · exact Or.inr (by simp [middleLists, Link, hTc, hMc, hTo, hMi, endPlace])
      · exact Or.inl ⟨_, rfl, hMc' a⟩
  obtain ⟨π, hπ, hπ'⟩ := hE.exists_pieces hL
  refine ⟨m, E, _, π, hπ, hword, fun w => by simp, fun w => (hπ' w).1, fun i => ?_, fun j => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (hπ' (.inl (.inl i))).2 rfl
    exact ⟨h₁.trans (by simp [middleLists, hTi]), h₂.trans (by simp [middleLists, hTo])⟩
  · obtain ⟨h₁, h₂⟩ := (hπ' (.inr (.inl j))).2 rfl
    exact ⟨h₁.trans (by simp [middleLists, hMi]), h₂.trans (by simp [middleLists, hMo])⟩

/-- The components of the stack of an upper diagram on the stack below it. -/
private def outerLists {m : ℕ} (π : (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) ≃ Fin m) :
    Components g f h (Fin k) (Fin l) → List ((ArcIndex h g ⊕ Fin l) ⊕ Fin m) :=
  Sum.elim (Sum.elim (fun i => [.inl (.inl (.inl i))]) fun j => [.inr (π (.inr (.inl j)))])
    (Sum.elim
      (fun p => if p.1 = 0 then [.inl (.inl (.inr p.2)), .inr (π (.inl (.inl p.2)))]
        else [.inr (π (.inl (.inr p.2)))])
      (Sum.elim (fun a => [.inr (π (.inr (.inr a)))]) fun b => [.inl (.inr b)]))

/-- The component of a piece of the stack of the upper diagram on the stack below it. -/
private def outerOwner {m : ℕ} (π : (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) ≃ Fin m) :
    (ArcIndex h g ⊕ Fin l) ⊕ Fin m → Components g f h (Fin k) (Fin l) :=
  Sum.elim
    (Sum.elim (Sum.elim (fun i => .inl (.inl i)) fun i => .inr (.inl (0, i)))
      fun b => .inr (.inr (.inr b)))
    fun v => Sum.elim (Sum.elim (fun i => .inr (.inl (0, i))) fun i => .inr (.inl (1, i)))
      (Sum.elim (fun j => .inl (.inr j)) fun a => .inr (.inr (.inl a))) (π.symm v)

private theorem isCutting_outerLists {m : ℕ}
    (π : (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) ≃ Fin m) :
    IsCutting (outerLists (h := h) (l := l) π) := by
  have hown : ∀ w, ∀ u ∈ outerLists (h := h) (l := l) π w, outerOwner π u = w := by
    rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
      simp [outerLists, outerOwner]
  refine ⟨?_, fun w w' hne u hu hu' => hne ((hown w u hu).symm.trans (hown w' u hu')),
    fun u => ⟨outerOwner π u, ?_⟩⟩
  · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
      simp [outerLists]
  · rcases u with ((i | i) | b) | v
    · simp [outerLists, outerOwner]
    · simp [outerLists, outerOwner]
    · simp [outerLists, outerOwner]
    · obtain ⟨((i | i) | (j | a)), rfl⟩ := π.surjective v <;> simp [outerLists, outerOwner]

/-- The diagram of the stack has the pieces of a composite. -/
private theorem exists_pieces_of_stack {n m : ℕ} {DN : QTangleDecomposition (ArcIndex h g ⊕ Fin l)}
    {D₂ : QTangleDecomposition (Fin m)} {D : QTangleDecomposition (ArcIndex h f ⊕ Fin n)}
    {cD : ArcIndex h f ⊕ Fin n → List ((ArcIndex h g ⊕ Fin l) ⊕ Fin m)}
    (hcD : D.IsLinkedStack DN D₂ cD)
    {c₂ : Fin m → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k))}
    (π : (Fin g ⊕ Fin g) ⊕ (Fin f ⊕ Fin k) ≃ Fin m) (hc₂ : ∀ w, c₂ (π w) = middleLists w)
    (hcl₂ : ∀ w, D₂.closed (π w) = Sum.elim (Sum.elim (fun _ => false) fun _ => true)
      (Sum.elim (fun _ => false) fun _ => true) w)
    (hπT : ∀ i, D₂.entryPlace (π (.inl (.inl i))) = endPlace (g := g) (f := g) (.inl i) false ∧
      D₂.exitPlace (π (.inl (.inl i))) = endPlace (g := g) (f := g) (.inl i) true)
    (hπM : ∀ j, D₂.entryPlace (π (.inr (.inl j))) = endPlace (g := g) (f := f) (.inr j) false ∧
      D₂.exitPlace (π (.inr (.inl j))) = endPlace (g := g) (f := f) (.inr j) true)
    {SN : FramedTangleB (h + g) l} (hDN : DN.Presents (presentationComponents h g l) SN)
    (hSN : HasStandardEnds SN) {S : FramedTangleB (h + f) n}
    (hD : D.Presents (presentationComponents h f n) S) (hSe : HasStandardEnds S) :
    ∃ (c : ArcIndex h f ⊕ Fin n → List ((ArcIndex h g ⊕ Fin l) ⊕ Fin m))
      (e : Fin n ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l)), D.IsStack DN D₂ c ∧
      ∀ y, composePieces c (keepLeftPieces (ArcIndex h g ⊕ Fin l) c₂)
        (Sum.map id e.symm y) = pieces y := by
  obtain ⟨hNc, hNc'⟩ := closed_presented hDN
  obtain ⟨hDc, hDc'⟩ := closed_presented hD
  have hNi : ∀ a, DN.entryPlace (.inl a) = endPlace a false := fun a =>
    hSN.entryPlace_eq hDN (a := a) rfl
  have hNo : ∀ a, DN.exitPlace (.inl a) = endPlace a true := fun a =>
    hSN.exitPlace_eq hDN (a := a) rfl
  let closed : Components g f h (Fin k) (Fin l) → Bool := Sum.isRight
  have hL : Linkage DN D₂ closed (outerLists π) := by
    refine ⟨⟨isCutting_outerLists π, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
        simp [outerLists, skeletonKinds, closed, hNc, hNc', hcl₂]
    · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
        simp [outerLists]
    · rintro ((i | j) | (⟨p, i⟩ | (a | b))) <;> [skip; skip; fin_cases p; skip; skip] <;>
        simp [outerLists, Link, hNc, hcl₂, hNo, hπT, endPlace]
    · rintro ((i | j) | x) hw <;> simp [closed] at hw <;>
        simp [outerLists, StartsOutside, EndsOutside, hNc, hcl₂, hNi, hNo, hπM, endPlace]
    · rintro (x | (⟨p, i⟩ | (a | b))) hw <;> simp [closed] at hw
      · fin_cases p
        · exact Or.inr (by simp [outerLists, Link, hNc, hcl₂, hNi, hπT, endPlace])
        · exact Or.inl ⟨_, rfl, hcl₂ _⟩
      · exact Or.inl ⟨_, rfl, hcl₂ _⟩
      · exact Or.inl ⟨_, rfl, hNc' b⟩
  obtain ⟨ρ, hρ, hρ'⟩ := hcD.exists_pieces hL
  have harc : ∀ a, ρ (.inl a) = .inl a := fun a => by
    obtain ⟨h1, h2⟩ := hρ' (.inl a)
    refine D.eq_of_entryPlace_eq h1 (hDc a) ?_
    rw [(h2 rfl).1, hSe.entryPlace_eq hD (a := a) rfl]
    rcases a with i | j <;> simp [outerLists, hNi, hπM, endPlace]
  have hcirc : ∀ z, ∃ i, ρ (.inr z) = .inr i := fun z => by
    obtain ⟨h1, -⟩ := hρ' (.inr z)
    rcases hx : ρ (.inr z) with a | i
    · rw [hx, hDc a] at h1
      simp [closed] at h1
    · exact ⟨i, rfl⟩
  choose eInv heInv using hcirc
  have hbij : Function.Bijective eInv := by
    refine ⟨fun z z' hz => ?_, fun i => ?_⟩
    · exact Sum.inr_injective (ρ.injective ((heInv z).trans (hz ▸ (heInv z').symm)))
    · obtain ⟨z | z, hz⟩ := ρ.surjective (.inr i)
      · simp [harc] at hz
      · exact ⟨z, Sum.inr_injective ((heInv z).symm.trans hz)⟩
  refine ⟨fun x => outerLists π (ρ.symm x), (Equiv.ofBijective eInv hbij).symm, hρ,
    fun y => ?_⟩
  have hy : Sum.map id (Equiv.ofBijective eInv hbij).symm.symm y = ρ y := by
    rcases y with a | z
    · simp [harc]
    · simp [heInv]
  rw [composePieces, hy]
  simp only [Equiv.symm_apply_apply]
  rcases y with (i | j) | (⟨p, i⟩ | (a | b)) <;> [skip; skip; fin_cases p; skip; skip] <;>
    simp [outerLists, pieces, keptPiece, middlePiece, outerEnd, claspEnd, keepLeftPieces, hc₂,
      middleLists]


/-- **A stack of presented tangles is presented by the stack of their diagrams.** -/
theorem exists_stackedDiagram {n n₂ a₂ : ℕ} {SN : FramedTangleB (h + g) l}
    {SC : FramedTangleB (g + g) 0} {SM : FramedTangleB (g + f) k}
    {DN : QTangleDecomposition (ArcIndex h g ⊕ Fin l)} {DT : QTangleDecomposition (ArcIndex g g)}
    {DM : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {SN' : FramedTangleB (h + g) l}
    {SC' : FramedTangleB (g + g) 0} {SM' : FramedTangleB (g + f) k}
    {U : FramedTangleB a₂ n₂} {S : FramedTangleB (h + f) n}
    (hDN : DN.Presents (presentationComponents h g l) SN) (hSN : HasStandardEnds SN)
    (hDT : DT.Presents (finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm) SC)
    (hSC : HasStandardEnds SC)
    (hDM : DM.Presents (presentationComponents g f k) SM) (hSM : HasStandardEnds SM)
    (hNT : DN.bottom = DT.top) (hTM : DT.bottom = DM.top)
    (hN : SN'.FreeEndIsotopic SN) (hC : SC'.FreeEndIsotopic SC) (hM : SM'.FreeEndIsotopic SM)
    (hU : SC'.IsProduct SM' U) (hS : SN'.IsProduct U S) (hSe : HasStandardEnds S) :
    ∃ (D : QTangleDecomposition (ArcIndex h f ⊕ Fin n)) (m : ℕ) (D₂ : QTangleDecomposition (Fin m))
      (c : ArcIndex h f ⊕ Fin n → List ((ArcIndex h g ⊕ Fin l) ⊕ Fin m))
      (c₂ : Fin m → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k)))
      (e : Fin n ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l)),
      D.Presents (presentationComponents h f n) S ∧ D.IsStack DN D₂ c ∧ D₂.IsStack DT DM c₂ ∧
      ∀ y, composePieces c (keepLeftPieces (ArcIndex h g ⊕ Fin l) c₂)
        (Sum.map id e.symm y) = pieces y := by
  obtain ⟨m, D₂, c₂, π, hs₂, hword, hc₂, hcl₂, hπT, hπM⟩ :=
    exists_middleStack hDT hSC hDM hSM hTM
  -- the class of the stacked tangle
  have cast : ∀ {W : List (Autonomous.WordCat.Slab RibbonCat.sig)} {u v u' v' : List Bool}
      {a c : ℕ} {T : FramedTangleB a c} (hp : Autonomous.WordCat.IsPath u W v), u = u' → v = v' →
      (FramedHom.stacking.wordClass W hp).IsClassOf T →
      ∃ hp' : Autonomous.WordCat.IsPath u' W v',
        (FramedHom.stacking.wordClass W hp').IsClassOf T := by
    rintro W u v _ _ a c T hp rfl rfl hT
    exact ⟨hp, hT⟩
  have hN' := hDN.isClassOf_slabWord.of_freeEndIsotopic hN.symm
  have hC' := hDT.isClassOf_slabWord.of_freeEndIsotopic hC.symm
  have hM' := hDM.isClassOf_slabWord.of_freeEndIsotopic hM.symm
  obtain ⟨hp₁, hC''⟩ := cast _ (congrArg boundarySigns hTM) rfl hC'
  have hU' := FramedHom.stacking.isClassOf_wordClass_append hM' hC'' hU
  obtain ⟨hp₂, hN''⟩ := cast _ (congrArg boundarySigns hNT) rfl hN'
  have hS' := FramedHom.stacking.isClassOf_wordClass_append hU' hN'' hS
  obtain ⟨m', E, cE, hE, hEw, hEt, hEb⟩ := exists_stack DN D₂ (hNT.trans hs₂.top.symm)
  obtain ⟨D, hl, ht, hb, hD⟩ := exists_presents_of_isClassOf E (presentationComponents h f n)
    (hEw.trans (congrArg (· ++ DN.slabWord) hword))
    (congrArg boundarySigns (hEb.trans hs₂.bottom)) (congrArg boundarySigns hEt) hS'
  obtain ⟨cD, hcD⟩ := exists_isLinkedStack (D := D) (A := DN) (B := D₂) (hl.trans hE.levels)
    (ht.trans hEt) (hNT.trans hs₂.top.symm) (hb.trans hEb)
  obtain ⟨c, e, hc, hpieces⟩ :=
    exists_pieces_of_stack hcD π hc₂ hcl₂ hπT hπM hDN hSN hD hSe
  exact ⟨D, m, D₂, c, c₂, e, hD, hc, hs₂, hpieces⟩

end FiniteTypeFoundations

end
