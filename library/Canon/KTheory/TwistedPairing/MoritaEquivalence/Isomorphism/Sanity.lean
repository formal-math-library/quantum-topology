/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence.Isomorphism
import Canon.KTheory.TwistedPairing.MoritaEquivalence.Sanity
import Canon.Lemmas.KTheory.FHT.FibreProduct
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.KTheory.PushForward.Morita

/-!
# Tests for `Canon.KTheory.TwistedPairing.MoritaEquivalence.Isomorphism`

A class and its image have the same product with every class of the algebra of the representation, so
the chosen representation of dimension one does not matter.  An isomorphism of bundles is a Morita
equivalence, and its isomorphism of twisted groups is the map that it induces.  The exchanged
equivalence has the inverse isomorphism.  Over a point of a simply connected group the class of a
representation goes to that of the same representation; so the representation ring is the twisted
group of the compact operators of every Hilbert space.
-/

noncomputable section

open Topology

namespace KTheory.MoritaIsomorphismTests

open CompactOperatorBundle

variable {G X H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

section unit

variable {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]
  {ν : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H P}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Products with complex numbers associate with every product. -/
theorem isAssociated_unitPairing (μ : Pairing σ ν τ EquivariantMap.fst) :
    Pairing.IsAssociated μ τ.unitPairing ν.unitPairing μ where
  frame_eq _ _ _ := rfl
  left_eq _ := rfl
  middle_eq _ := rfl
  right_eq T := (μ.right.commutes (scalarOf T)).symm

/-- Over a point every class is the product of that of a representation of dimension one with a class
of the complex numbers. -/
theorem exists_isProduct_unitPairing {p : P} {χ : ν.FrameExtension p →* Matrix (Fin 1) (Fin 1) ℂ}
    {u : ν.twistedK} (hu : ν.IsRepresentationClass p χ u) (v : ν.twistedK) :
    ∃ c : (trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ).twistedK,
      ν.unitPairing.IsProduct u.1 c.1 v.1 := by
  obtain ⟨c, hc, -⟩ := existsUnique_isProduct_character
    (ν.unitPairing.exchange (f' := EquivariantMap.fst) fun _ _ => Subsingleton.elim _ _) hu v
  exact ⟨c, hc.comm (fun _ _ => rfl) rfl rfl⟩

end unit

/-- **A class and its image have the same product** with every class of the algebra of the
representation. -/
theorem exists_isProduct_equiv (e : MoritaEquivalence σ τ) (x : σ.twistedK)
    (u : e.left.point.twistedK) : ∃ z : e.stable.twistedK,
      e.left.pairing.IsProduct x.1 u.1 z.1 ∧ e.pairing.IsProduct (e.equiv x).1 u.1 z.1 := by
  have hx : e.left.pairing.IsProduct x.1 e.left.unit.1 (e.left.equiv x).1 :=
    (e.left.equiv_eq_iff x _).1 rfl
  have hy : e.pairing.IsProduct (e.equiv x).1 e.left.unit.1 (e.left.equiv x).1 :=
    (e.right.equiv_eq_iff (e.equiv x) (e.left.equiv x)).1 (AddEquiv.apply_symm_apply _ _)
  obtain ⟨c, hc⟩ := exists_isProduct_unitPairing e.left.isRepresentationClass_unit u
  let w := e.stable.unitPairing.exteriorProduct isHomeomorph_fst_punit (e.left.equiv x) c
  have hw : e.stable.unitPairing.IsProduct (e.left.equiv x).1 c.1 w.1 :=
    (e.stable.unitPairing.exteriorProduct_eq_iff isHomeomorph_fst_punit (e.left.equiv x) c w).1 rfl
  have h₁ := Pairing.IsProduct.assoc (isAssociated_unitPairing e.left.pairing)
    isHomeomorph_fst_punit hx hc hw
  have h₂ := Pairing.IsProduct.assoc (isAssociated_unitPairing e.pairing)
    isHomeomorph_fst_punit hy hc hw
  exact ⟨w, h₁, h₂⟩

/-- Only the image has the same product with the class of a representation of dimension one. -/
theorem equiv_eq_of_isProduct (e : MoritaEquivalence σ τ) {p : e.left.Frames}
    {χ : e.left.point.FrameExtension p →* Matrix (Fin 1) (Fin 1) ℂ} {u : e.left.point.twistedK}
    (hu : e.left.point.IsRepresentationClass p χ u) {x : σ.twistedK} {y : τ.twistedK}
    {z : e.stable.twistedK} (hx : e.left.pairing.IsProduct x.1 u.1 z.1)
    (hy : e.pairing.IsProduct y.1 u.1 z.1) : e.equiv x = y := by
  obtain ⟨w, hw, hw'⟩ := exists_isProduct_equiv e x u
  have h : w = z := Subtype.ext (hw.unique hx)
  exact (existsUnique_isProduct_character e.pairing hu z).unique (h ▸ hw') hy

/-- **An isomorphism of bundles** is a Morita equivalence, and its isomorphism of twisted groups is the
map that it induces. -/
theorem exists_equiv_eq_push [T2Space X] {ρ : CompactOperatorBundle G X H₂ P₁} {F : P₁ → P₂}
    (hF : IsBundleMap ρ τ id F) :
    ∃ e : MoritaEquivalence ρ τ, ∀ x, (e.equiv x).1 = hF.push .id x.1 :=
  ⟨.ofIsBundleMap hF, fun x => congrArg Subtype.val (MoritaEquivalence.equiv_ofIsBundleMap hF x)⟩

/-- The exchanged equivalence has the inverse isomorphism. -/
theorem exists_equiv_eq_symm (e : MoritaEquivalence σ τ) :
    ∃ e' : MoritaEquivalence τ σ, e'.equiv = e.equiv.symm :=
  ⟨e.symm, e.equiv_symm⟩

section representation

variable [Unique X] {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}

/-- Over a point the isomorphism of a stabilisation takes a class of a representation to one of the
same representation. -/
theorem isSplitRepresentationClass_stabilization_equiv (s : Stabilization σ τ) {x : σ.twistedK}
    (hx : σ.IsSplitRepresentationClass V x.1) :
    τ.IsSplitRepresentationClass V (s.equiv x).1 := by
  obtain ⟨z, hz, p, π, e, T, hπ, hp, he, hc, hT, hr, hV⟩ :=
    s.pairing.exists_isProduct_isSplitRepresentationClass isHomeomorph_fst_punit
      (U := CommutingMaps.prodRep V 1) (fun _ => rfl) hx
      s.isRepresentationClass_unit.isSplitRepresentationClass_one
  let ε : Fin k ≃ Fin (k * 1) := (Equiv.prodUnique (Fin k) (Fin 1)).symm.trans finProdFinEquiv
  have hε : ∀ g, CommutingMaps.prodRep V 1 g = (V g).submatrix ε.symm ε.symm := fun g => by
    ext i j
    obtain ⟨i, rfl⟩ := ε.surjective i
    obtain ⟨j, rfl⟩ := ε.surjective j
    simp [CommutingMaps.prodRep, ε]
  rw [((s.equiv_eq_iff x _).1 rfl).unique hz]
  refine ⟨p, π, e, T ∘ₗ LinearMap.funLeft ℂ ℂ ε.symm, hπ, hp, he, hc,
    hT.comp (LinearMap.funLeft_injective_of_surjective ℂ ℂ _ ε.symm.surjective), ?_,
    fun g w i => ?_⟩
  · rw [← hr, LinearMap.coe_comp, Set.range_comp,
      (LinearMap.funLeft_surjective_of_injective ℂ ℂ _ ε.symm.injective).range_eq, Set.image_univ]
  · have h : (LinearMap.funLeft ℂ ℂ ε.symm w) ∘ ε.symm.symm = w := funext fun j =>
      congrArg w (ε.symm_apply_apply j)
    refine Eq.trans ?_ (hV g (LinearMap.funLeft ℂ ℂ ε.symm w) i)
    rw [hε, Matrix.submatrix_mulVec_equiv, h]
    rfl

variable [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

/-- **Over a point the isomorphism keeps representations**: the class of a representation of a
simply connected group goes to the class of the same representation. -/
theorem isSplitRepresentationClass_equiv (e : MoritaEquivalence σ τ) (hV : Continuous V)
    {x : σ.twistedK} (hx : σ.IsSplitRepresentationClass V x.1) :
    τ.IsSplitRepresentationClass V (e.equiv x).1 := by
  obtain ⟨c, hc, -⟩ := existsUnique_isSplitRepresentationClass τ V hV
  let y : τ.twistedK := ⟨c, hc.augmentation_eq_zero⟩
  have h : e.right.equiv y = e.left.equiv x := Subtype.ext <|
    (isSplitRepresentationClass_stabilization_equiv e.right hc).unique
      (fun _ hχ => monoidHom_circle_eq_one hχ)
      (isSplitRepresentationClass_stabilization_equiv e.left hx)
  rw [show e.equiv x = y from (AddEquiv.symm_apply_eq _).2 h.symm]
  exact hc

/-- **Example.**  The representation ring of a simply connected compact group is the twisted group of
the compact operators of every Hilbert space, and a representation goes to its class. -/
theorem exists_equiv_trivialTwisting (G H : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
    [LocallyPathConnectedSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] :
    ∃ e : MoritaEquivalence (trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ)
      (trivialTwisting G (WithTrivialAction G PUnit.{1}) H),
      ∀ {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (_ : Continuous V) (x),
        (trivialTwisting G _ ℂ).IsSplitRepresentationClass V x.1 →
        (trivialTwisting G _ H).IsSplitRepresentationClass V (e.equiv x).1 := by
  obtain ⟨e⟩ := MoritaEquivalenceTests.nonempty_moritaEquivalence_trivialTwisting G
    (WithTrivialAction G PUnit.{1}) H
  exact ⟨e, fun V hV x hx => isSplitRepresentationClass_equiv e hV hx⟩

end representation

end KTheory.MoritaIsomorphismTests

namespace Supplements.MoritaIsomorphismSanity

open KTheory KTheory.CompactOperatorBundle

variable {G X H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- The image of a class is the one class that has the same product with the class of the
representation. -/
theorem equiv_eq_iff (e : MoritaEquivalence σ τ) (x : σ.twistedK) (y : τ.twistedK) :
    e.equiv x = y ↔ ∃ z : e.stable.twistedK, e.left.pairing.IsProduct x.1 e.left.unit.1 z.1 ∧
      e.pairing.IsProduct y.1 e.left.unit.1 z.1 :=
  ⟨by rintro rfl; exact MoritaIsomorphismTests.exists_isProduct_equiv e x e.left.unit,
    fun ⟨_, hx, hy⟩ =>
      MoritaIsomorphismTests.equiv_eq_of_isProduct e e.left.isRepresentationClass_unit hx hy⟩

end Supplements.MoritaIsomorphismSanity

end
