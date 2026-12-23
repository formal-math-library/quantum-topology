import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.CompSearch
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarMapLabel

/-!
# Cobordisms given by labels, and the identities of the second Reidemeister move

Tools for the local proofs of invariance of the Khovanov bracket, which compare explicit
cobordisms between explicit smoothings:

* cobordisms given by a labelling `BarNatan.portLabel` of their ports keep their description
  when the loops of their ends are renamed
  (`BarNatan.Cobordism.transport_ofLabel_portLabel`), and two smoothings with the same arcs and
  the same number of loops differ by such a renaming (`BarNatan.Smoothing.Iso.ofCard`);
* `BarNatan.SquareIds` collects the identities between composites of cobordisms that Bar-Natan
  uses for the second Reidemeister move (*Khovanov's homology for tangles and cobordisms*,
  Section 4.3, Figure 6), around a smoothing with a circle; they are decidable, and they give
  the corresponding identities between morphisms of `Cob3l` (`BarNatan.SquareIds.hom`), by the
  relations `S` and `4Tu`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The components of a cobordism given by labels are the sets of ports with the same label. -/
theorem Cobordism.ofLabel_rel {O O' : Smoothing k} {L : Type} [DecidableEq L]
    (f : Port O O' → L) (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i))) (x y : Port O O') :
    (Cobordism.ofLabel f h h').rel.r x y ↔ f x = f y :=
  Iff.rfl

/-- A labelling of the ports by labels of the boundary points and one label for the loops of
each end does not see a renaming of the loops. -/
theorem portLabel_portEquiv_symm {O₁ O₁' O₂ O₂' : Smoothing k} (a : O₁.Iso O₁')
    (b : O₂.Iso O₂') (t : Fin k → ℕ) (lb lt : ℕ) (x : Port O₁' O₂') :
    portLabel (O := O₁) (O' := O₂) t lb lt ((portEquiv a b).symm x) = portLabel t lb lt x := by
  rcases x with i | l | l <;> rfl

/-- Renaming the loops of the ends of a cobordism given by labels of the boundary points and
one label for the loops of each end gives the cobordism with the same labels. -/
theorem Cobordism.transport_ofLabel_portLabel {O₁ O₁' O₂ O₂' : Smoothing k} (a : O₁.Iso O₁')
    (b : O₂.Iso O₂') (t : Fin k → ℕ) (lb lt : ℕ)
    (h : ∀ i, portLabel (O := O₁) (O' := O₂) t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl (O₁.pair i)))
    (h' : ∀ i, portLabel (O := O₁) (O' := O₂) t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl (O₂.pair i)))
    (h₂ : ∀ i, portLabel (O := O₁') (O' := O₂') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl (O₁'.pair i)))
    (h₂' : ∀ i, portLabel (O := O₁') (O' := O₂') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl (O₂'.pair i))) :
    (Cobordism.ofLabel (portLabel t lb lt) h h').transport a b =
      Cobordism.ofLabel (portLabel t lb lt) h₂ h₂' := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
  · rw [Cobordism.transport_rel, Cobordism.ofLabel_rel, Cobordism.ofLabel_rel,
      portLabel_portEquiv_symm, portLabel_portEquiv_symm]
  · rfl
  · rfl

/-- Two smoothings with the same arcs and the same number of loops differ by a renaming of
their loops. -/
noncomputable def Smoothing.Iso.ofCard {O O' : Smoothing k} (hp : ∀ q, O.pair q = O'.pair q)
    (hc : Fintype.card O.Loop = Fintype.card O'.Loop) : O.Iso O' :=
  ⟨hp, Fintype.equivOfCardEq hc⟩

/-- A labelling of the ports of a cobordism whose bottom has four further loops: `a q` for the
vertical line over the boundary point `q`, `lb` for the loops of the bottom and `lt` for the
loops of the top; the four further loops carry the labels `lb`, `lt`, `x` and `y`. -/
def puncturedLabel {O O' : Smoothing k} (a : Fin k → ℕ) (lb lt x y : ℕ) :
    Port (O.addLoops 4) O' → ℕ :=
  Sum.elim a (Sum.elim (Sum.elim (fun _ => lb) ![lb, lt, x, y]) fun _ => lt)

/-- **The identities behind the second Reidemeister move**, between composites of cobordisms.
Four smoothings `A₀`, `Cc`, `P`, `A₁` form a square with the edges `aC : A₀ ⟶ Cc`,
`aP : A₀ ⟶ P`, `dC : Cc ⟶ A₁` and `dP : P ⟶ A₁`; in the application `Cc` has a circle, which
`δ : Cc ⟶ A₀` caps off and `β : A₁ ⟶ Cc` creates.  The identities say that `F` is `dP` followed
by `β`, that `G` is `δ` followed by `aP`, that `aC` followed by `δ` and `β` followed by `dC`
are product cobordisms, that `β` followed by `δ` has a closed sphere, and that the four
cobordisms obtained from `D` by joining two of its four further bottom loops by a tube and
capping the other two are the product cobordism (loops `0`, `1`), `G` followed by `F` (loops
`2`, `3`), `dC` followed by `β` (loops `0`, `2`) and `δ` followed by `aC` (loops `1`, `3`). -/
def SquareIds {A₀ Cc P A₁ : Smoothing k} (aC : Cobordism A₀ Cc) (aP : Cobordism A₀ P)
    (dC : Cobordism Cc A₁) (dP : Cobordism P A₁) (δ : Cobordism Cc A₀) (β : Cobordism A₁ Cc)
    (F : Cobordism P Cc) (G : Cobordism Cc P) (D : Cobordism (Cc.addLoops 4) Cc) : Prop :=
  dP.comp β = F ∧ δ.comp aP = G ∧ aC.comp δ = Cobordism.id A₀ ∧ β.comp dC = Cobordism.id A₁ ∧
    0 ∈ (β.comp δ).closed ∧ (Cobordism.tube Cc 0 1).comp D = Cobordism.id Cc ∧
    (Cobordism.tube Cc 2 3).comp D = G.comp F ∧ (Cobordism.tube Cc 0 2).comp D = dC.comp β ∧
    (Cobordism.tube Cc 1 3).comp D = δ.comp aC

instance SquareIds.instDecidable {A₀ Cc P A₁ : Smoothing k} (aC : Cobordism A₀ Cc)
    (aP : Cobordism A₀ P) (dC : Cobordism Cc A₁) (dP : Cobordism P A₁) (δ : Cobordism Cc A₀)
    (β : Cobordism A₁ Cc) (F : Cobordism P Cc) (G : Cobordism Cc P)
    (D : Cobordism (Cc.addLoops 4) Cc) : Decidable (SquareIds aC aP dC dP δ β F G D) :=
  decidable_of_iff (dP.compSearch β = F ∧ δ.compSearch aP = G ∧
      aC.compSearch δ = Cobordism.id A₀ ∧ β.compSearch dC = Cobordism.id A₁ ∧
      0 ∈ (β.compSearch δ).closed ∧ (Cobordism.tube Cc 0 1).compSearch D = Cobordism.id Cc ∧
      (Cobordism.tube Cc 2 3).compSearch D = G.compSearch F ∧
      (Cobordism.tube Cc 0 2).compSearch D = dC.compSearch β ∧
      (Cobordism.tube Cc 1 3).compSearch D = δ.compSearch aC) (by
    unfold SquareIds
    simp only [Cobordism.comp_eq_compSearch])

/-- **The identities behind the second Reidemeister move, in `Cob3l`.**  Under the identities
`BarNatan.SquareIds` between cobordisms, the morphisms of `Cob3l` satisfy `dP ≫ β = F`,
`δ ≫ aP = G`, `aC ≫ δ = 1`, `β ≫ dC = 1`, `β ≫ δ = 0` (relation `S`) and
`dC ≫ β + δ ≫ aC - G ≫ F = 1` (relation `4Tu`). -/
theorem SquareIds.hom {A₀ Cc P A₁ : Smoothing k} {aC : Cobordism A₀ Cc} {aP : Cobordism A₀ P}
    {dC : Cobordism Cc A₁} {dP : Cobordism P A₁} {δ : Cobordism Cc A₀} {β : Cobordism A₁ Cc}
    {F : Cobordism P Cc} {G : Cobordism Cc P} {D : Cobordism (Cc.addLoops 4) Cc}
    (h : SquareIds aC aP dC dP δ β F G D) :
    Cob3l.homMk dP ≫ Cob3l.homMk β = Cob3l.homMk F ∧
    Cob3l.homMk δ ≫ Cob3l.homMk aP = Cob3l.homMk G ∧
    Cob3l.homMk aC ≫ Cob3l.homMk δ = 𝟙 _ ∧ Cob3l.homMk β ≫ Cob3l.homMk dC = 𝟙 _ ∧
    Cob3l.homMk β ≫ Cob3l.homMk δ = 0 ∧
    Cob3l.homMk dC ≫ Cob3l.homMk β + Cob3l.homMk δ ≫ Cob3l.homMk aC -
      Cob3l.homMk G ≫ Cob3l.homMk F = 𝟙 _ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Cob3l.homMk_comp, h1]
  · rw [Cob3l.homMk_comp, h2]
  · rw [Cob3l.homMk_comp, h3, Cob3l.homMk_id]
  · rw [Cob3l.homMk_comp, h4, Cob3l.homMk_id]
  · rw [Cob3l.homMk_comp]
    exact Cob3l.homMk_eq_zero_of_sphere _ h5
  · have key := Cob3l.homMk_fourTu D
    rw [h6, h7, h8, h9, Cob3l.homMk_id] at key
    rw [Cob3l.homMk_comp, Cob3l.homMk_comp, Cob3l.homMk_comp, ← key]
    abel

end BarNatan
