import Canon.AlgebraicTopology.TQFT.ModularFunctor.Heegaard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

open CategoryTheory MonoidalCategory HQFT ModularFunctor CategoryTheory.RibbonCategory Complex
open scoped DirectSum TensorProduct

noncomputable section

universe u' v u

namespace ModularFunctor.CutPattern

/-- Every cut is an incoming circle `α` of some piece.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem exists_mem_inc (P : CutPattern) (e : P.cut) : ∃ k, e ∈ P.inc k := by
  by_contra h
  have := P.count_inc e
  rw [Finset.sum_eq_zero fun k _ => List.count_eq_zero.mpr fun hk => h ⟨k, hk⟩] at this
  exact zero_ne_one this

/-- Every cut is an outgoing circle `β` of some piece.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem exists_mem_out (P : CutPattern) (e : P.cut) : ∃ k, e ∈ P.out k := by
  by_contra h
  have := P.count_out e
  rw [Finset.sum_eq_zero fun k _ => List.count_eq_zero.mpr fun hk => h ⟨k, hk⟩] at this
  exact zero_ne_one this

/-- On the torus cut along one A-cycle, the point `3 + i` of the `β`-circle is glued to the point
`0 + ī = -i` of the `α`-circle (an orientation reversing identification).
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem aCycle_one_glue :
    (Quot.mk _ ⟨(), ⟨((3 + I : ℂ) : OnePoint ℂ), fun j z hz => by
        obtain rfl := OnePoint.coe_injective hz
        exact le_trans (by simp) (abs_im_le_norm _)⟩⟩ : (aCycle 1).GluedSurface) =
      Quot.mk _ ⟨(), ⟨((-I : ℂ) : OnePoint ℂ), fun j z hz => by
        obtain rfl := OnePoint.coe_injective hz
        exact le_trans (by simp) (abs_im_le_norm _)⟩⟩ :=
  Quot.sound ⟨⟨0, by simp [aCycle]⟩, ⟨0, by simp [aCycle]⟩, I, by simp, rfl,
    by simp [aCycle], by simp⟩

/-- The uncut sphere: every point of `(aCycle 0).GluedSurface` comes from a point of `ℂ ∪ ∞`.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem aCycle_zero_surjective (x : (aCycle 0).GluedSurface) :
    ∃ p : OnePoint ℂ, x = Quot.mk _ ⟨(), ⟨p, fun j => absurd j.2 (by simp [aCycle])⟩⟩ := by
  induction x using Quot.ind with
  | mk a =>
    obtain ⟨⟨⟩, p, hp⟩ := a
    exact ⟨p, rfl⟩

/-- Every cut of the A-cycle cutting of the sphere is absent: genus `0` has no cuts.
Catalogue: qt-con-the-vector-b-for-a-handlebody-via-a-cycle-cutting. -/
theorem isEmpty_aCycle_zero_cut : IsEmpty (aCycle 0).cut :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- The empty surface: no pieces, no cuts.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
def empty : CutPattern where
  piece := Empty
  cut := Empty
  inc := Empty.elim
  out := Empty.elim
  count_inc e := e.elim
  count_out e := e.elim

/-- The pants decomposition of the closed genus `2` surface: two spheres with three holes
(piece `0` with incoming circles `γ₀, γ₁, γ₂`, piece `1` with the same three as outgoing
circles), glued along the three cuts (the theta-graph cutting of `Σ₂`, EGNO §8.27.9).
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
def genusTwoPants : CutPattern where
  piece := Fin 2
  cut := Fin 3
  inc k := if k = 0 then List.finRange 3 else []
  out k := if k = 0 then [] else List.finRange 3
  count_inc e := by
    simp [Fin.sum_univ_two, List.count_eq_one_of_mem (List.nodup_finRange 3) (List.mem_finRange e)]
  count_out e := by
    simp [Fin.sum_univ_two, List.count_eq_one_of_mem (List.nodup_finRange 3) (List.mem_finRange e)]

/-- The genus `2` pants decomposition has two pieces, each a sphere with three holes.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem genusTwoPants_length (k : genusTwoPants.piece) :
    (genusTwoPants.inc k).length + (genusTwoPants.out k).length = 3 := by
  fin_cases k <;> simp [genusTwoPants]

end ModularFunctor.CutPattern

namespace CategoryTheory.RibbonCategory

section Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- The empty surface: `τ(∅) = ℂ` (the empty tensor product of the empty labelling).
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem finrank_cutStateSpace_empty : Module.finrank ℂ (cutStateSpace C CutPattern.empty) = 1 := by
  have : IsEmpty CutPattern.empty.cut := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty CutPattern.empty.piece := inferInstanceAs (IsEmpty Empty)
  have e := (DirectSum.linearEquivFunOnFintype ℂ (CutPattern.empty.cut → SimpleClass C)
    fun L => ⨂[ℂ] k : CutPattern.empty.piece, genusZeroSpace C ((CutPattern.empty.inc k).map L)
      ((CutPattern.empty.out k).map L)).trans ((LinearEquiv.piUnique ℂ _).trans
        (PiTensorProduct.isEmptyEquiv CutPattern.empty.piece))
  exact e.finrank_eq.trans (Module.finrank_self ℂ)

variable [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The labelling of every cut by the class of `𝟙`.
Catalogue: qt-con-the-vector-b-for-a-handlebody-via-a-cycle-cutting. -/
abbrev unitLabelling (P : CutPattern) : P.cut → SimpleClass C := fun _ =>
  ⟨_root_.Quotient.mk (isIsomorphicSetoid C) (𝟙_ C),
    Simple.of_iso (Classical.choice (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)))⟩

/-- The handlebody vector lies in the summand of the trivial labelling `X_1 = ⋯ = X_g = 𝟙`.
Catalogue: qt-con-the-vector-b-for-a-handlebody-via-a-cycle-cutting. -/
theorem handlebodyVector_apply_of_ne (g : ℕ) (L : (CutPattern.aCycle g).cut → SimpleClass C)
    (hL : L ≠ unitLabelling (CutPattern.aCycle g)) : handlebodyVector C g L = 0 := by
  classical
  rw [handlebodyVector]
  convert DirectSum.of_eq_of_ne _ _ _ hL

/-- The vector of the solid torus is nonzero: its trivial component is `id_𝟙 ≠ 0`.
Catalogue: qt-con-the-vector-b-for-a-handlebody-via-a-cycle-cutting. -/
theorem handlebodyVector_one_ne_zero : handlebodyVector C 1 ≠ 0 := by
  classical
  have : Subsingleton (CutPattern.aCycle 1).piece := inferInstanceAs (Subsingleton Unit)
  have : Simple (_root_.Quotient.mk (isIsomorphicSetoid C) (𝟙_ C)).out :=
    Simple.of_iso (Classical.choice (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)))
  intro h
  refine id_nonzero (_root_.Quotient.mk (isIsomorphicSetoid C) (𝟙_ C)).out ?_
  have h2 := DirectSum.of_injective (unitLabelling (C := C) (CutPattern.aCycle 1))
    (h.trans (map_zero _).symm)
  have h3 := congrArg (fun v => PiTensorProduct.subsingletonEquiv
    (ι := (CutPattern.aCycle 1).piece) () v) h2
  beta_reduce at h3
  have h4 := PiTensorProduct.subsingletonEquiv_apply_tprod (R := ℂ)
    (ι := (CutPattern.aCycle 1).piece) () fun _ =>
      𝟙 (_root_.Quotient.mk (isIsomorphicSetoid C) (𝟙_ C)).out
  exact h4.symm.trans (h3.trans (map_zero _))

end Labels

section StateSpace

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The sphere with no holes: `τ(S²) = Hom_C(𝟙, 𝟙) = ℂ`.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem finrank_genusZeroSpace_nil (hC : IsModular C) :
    Module.finrank ℂ (genusZeroSpace C [] []) = 1 :=
  hC.1.finrank_end_tensorUnit

/-- The annulus with both circles labelled `X`: `τ = End_C(X)` is a line (Schur).
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem finrank_genusZeroSpace_annulus (hC : IsModular C) (i : SimpleClass C) :
    Module.finrank ℂ (genusZeroSpace C [i] [i]) = 1 := by
  have : Simple i.1.out := i.2
  have : FiniteDimensional ℂ (i.1.out ⟶ i.1.out) := hC.1.finiteDimensional_hom _ _
  show Module.finrank ℂ (i.1.out ⟶ i.1.out) = 1
  exact finrank_endomorphism_simple_eq_one ℂ i.1.out

/-- The disc with boundary labelled by a simple `X ≇ 𝟙`: `τ = Hom_C(X, 𝟙) = 0`.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem finrank_genusZeroSpace_disc (_hC : IsModular C) (i : SimpleClass C)
    (hi : IsEmpty (i.1.out ≅ 𝟙_ C)) : Module.finrank ℂ (genusZeroSpace C [i] []) = 0 := by
  have : Simple i.1.out := i.2
  show Module.finrank ℂ (i.1.out ⟶ 𝟙_ C) = 0
  exact finrank_hom_simple_simple_eq_zero_of_not_iso ℂ fun e => hi.false e

/-- The uncut sphere: `τ(S²) = ℂ` through the cut description.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem finrank_cutStateSpace_sphere (hC : IsModular C) :
    Module.finrank ℂ (cutStateSpace C (CutPattern.aCycle 0)) = 1 := by
  have : IsEmpty (CutPattern.aCycle 0).cut := CutPattern.isEmpty_aCycle_zero_cut
  have : Subsingleton (CutPattern.aCycle 0).piece := inferInstanceAs (Subsingleton Unit)
  have e := (DirectSum.linearEquivFunOnFintype ℂ ((CutPattern.aCycle 0).cut → SimpleClass C)
    fun L => ⨂[ℂ] k : (CutPattern.aCycle 0).piece,
      genusZeroSpace C (((CutPattern.aCycle 0).inc k).map L)
        (((CutPattern.aCycle 0).out k).map L)).trans ((LinearEquiv.piUnique ℂ _).trans
          (PiTensorProduct.subsingletonEquiv (ι := (CutPattern.aCycle 0).piece) ()))
  exact e.finrank_eq.trans (finrank_genusZeroSpace_nil hC)

/-- The torus: `dim τ(T²) = |O(C)|`, the number of simple objects.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
theorem finrank_cutStateSpace_torus (hC : IsModular C) [Fintype (SimpleClass C)] :
    Module.finrank ℂ (cutStateSpace C (CutPattern.aCycle 1)) = Fintype.card (SimpleClass C) := by
  have : Unique (CutPattern.aCycle 1).cut := inferInstanceAs (Unique (Fin 1))
  have : Fintype (CutPattern.aCycle 1).cut := Unique.fintype
  have : Subsingleton (CutPattern.aCycle 1).piece := inferInstanceAs (Subsingleton Unit)
  have : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := hC.1.finiteDimensional_hom
  have h (L : (CutPattern.aCycle 1).cut → SimpleClass C) : Module.finrank ℂ
      (⨂[ℂ] k : (CutPattern.aCycle 1).piece, genusZeroSpace C (((CutPattern.aCycle 1).inc k).map L)
        (((CutPattern.aCycle 1).out k).map L)) = 1 :=
    (PiTensorProduct.subsingletonEquiv (R := ℂ) (ι := (CutPattern.aCycle 1).piece)
      ()).finrank_eq.trans (finrank_genusZeroSpace_annulus hC _)
  rw [Module.finrank_directSum]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_unique, pow_one,
    smul_eq_mul, mul_one]

end StateSpace

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

namespace ModularFunctorTQFT

/-- A surface with an oriented marking by the uncut sphere has `τ(S) = ℂ`.
Catalogue: qt-con-modular-functor. -/
theorem finrank_space_sphere (Z : ModularFunctorTQFT.{u'} C)
    (S : XManifold.{u'} PUnit.{1} PUnit.unit 2) (e : S.M ≃ₜ (CutPattern.aCycle 0).GluedSurface)
    (he : (CutPattern.aCycle 0).IsOrientedMarking S e) :
    Module.finrank ℂ (Z.space S) = 1 := by
  rw [(Z.cutIso S _ e he).finrank_eq]
  exact finrank_cutStateSpace_sphere Z.isModular

/-- A torus `S ≅ T²` (oriented marking) has `dim τ(S) = |O(C)|`.
Catalogue: qt-con-modular-functor. -/
theorem finrank_space_torus (Z : ModularFunctorTQFT.{u'} C) [Fintype (SimpleClass C)]
    (S : XManifold.{u'} PUnit.{1} PUnit.unit 2) (e : S.M ≃ₜ (CutPattern.aCycle 1).GluedSurface)
    (he : (CutPattern.aCycle 1).IsOrientedMarking S e) :
    Module.finrank ℂ (Z.space S) = Fintype.card (SimpleClass C) := by
  rw [(Z.cutIso S _ e he).finrank_eq]
  exact finrank_cutStateSpace_torus Z.isModular

/-- For `M = B ∪_g B*` closed, `τ(M)(1) = ⟨τ(B*), τ(g) τ(B)⟩` (under the identifications of the
bases of `M` with those of `B`, `B*`), by the gluing axiom.
Catalogue: qt-con-heegaard-splitting-computation-of-the-modular-functor. -/
theorem heegaardPairing_gluing (Z : ModularFunctorTQFT.{u'} C)
    {B B' W : XCobordism.{u'} PUnit.{1} PUnit.unit 2} (hB : IsEmpty B.xBase₀.M)
    (hB' : IsEmpty B'.xBase₁.M) (g : B.xBase₁.XHomeomorph B'.xBase₀)
    (G : XCobordism.Gluing B B' W g) :
    Z.τ W (Z.act G.base₀ ((Z.unitIso _ hB).symm 1)) =
      Z.act G.base₁ ((Z.unitIso _ hB').symm (Z.heegaardPairing hB hB' g)) := by
  have h := LinearMap.congr_fun (Z.τ_gluing g G) ((Z.unitIso _ hB).symm 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h
  rw [h, heegaardPairing, LinearEquiv.symm_apply_apply]

/-- The Heegaard pairing depends on the gluing map only up to isotopy.
Catalogue: qt-con-heegaard-splitting-computation-of-the-modular-functor. -/
theorem heegaardPairing_isotopic (Z : ModularFunctorTQFT.{u'} C)
    {B B' : XCobordism.{u'} PUnit.{1} PUnit.unit 2} (hB : IsEmpty B.xBase₀.M)
    (hB' : IsEmpty B'.xBase₁.M) (g g' : B.xBase₁.XHomeomorph B'.xBase₀) (h : g.Isotopic g') :
    Z.heegaardPairing hB hB' g = Z.heegaardPairing hB hB' g' := by
  rw [heegaardPairing, heegaardPairing, Z.act_isotopic g g' h]

end ModularFunctorTQFT

end CategoryTheory.RibbonCategory

