/-
The product of two modular categories, with its simple objects, twists and S-matrix.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.BraidedProduct
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.Conformed
import Canon.TensorCat.LinearRibbonCat

/-!
# Products of modular categories, on simple objects

Two modular categories over an algebraically closed field have a product, a modular category whose
simple objects are the pairs of simple objects of the factors; twists, dimensions and entries of the
S-matrix multiply.

* `ChernSimons.exists_isModular_prod`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple MonoidalCategory TensorCat

universe w v u₁ u₂ u

namespace ChernSimons

/-- **The product of two modular categories** over an algebraically closed field: a modular category
whose simple objects are labelled by the pairs of simple objects of the factors, with twists,
dimensions and entries of the S-matrix the products of those of the factors. -/
theorem exists_isModular_prod {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (hD : IsModular k θ') :
    ∃ (E : LinearRibbonCat.{u, v} k) (e : SimpleClass C × SimpleClass D ≃ SimpleClass E.Obj),
      IsModular k E.twist ∧
      (∀ p, twistScalar k E.twist (e p).out =
        twistScalar k θ p.1.out * twistScalar k θ' p.2.out) ∧
      (∀ p, ribbonScalarDim k E.twist (e p).out =
        ribbonScalarDim k θ p.1.out * ribbonScalarDim k θ' p.2.out) ∧
      ∀ p q, sMatrix k E.twist (e p) (e q) = sMatrix k θ p.1 q.1 * sMatrix k θ' p.2 q.2 := by
  have hCf : IsFusion k C := hC.1.1
  have hDf : IsFusion k D := hD.1.1
  obtain ⟨E, _, _, _, _, _, hE, T, _, hT, hb⟩ :=
    FurtherProofs.EmergentFermions.exists_isDeligneProduct.{w, v, u₁, u₂, u} k C D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  obtain ⟨θE, hθ⟩ := hT.exists_isProdTwist θ θ'
  have hM : IsModular k θE := isModular_of_isDeligneProduct hC hD hT hb hθ
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.out) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.out) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hne : ∀ p, 𝟙 (S p) ≠ 0 := fun p => hT.id_ne_zero (id_nonzero _) (id_nonzero _)
  have hS : ∀ p, Simple (S p) := fun p => hT.simple_obj inferInstance inferInstance
  have hinj : ∀ p q, Nonempty (S p ≅ S q) → p = q := by
    rintro p q ⟨e⟩
    by_contra hpq
    exact (isEmpty_iso_of_homOrthogonal o hpq (hne p)).false e
  have hbij : Function.Bijective fun p => SimpleClass.mk (h := hS p) (S p) := by
    refine ⟨fun p q hpq => hinj p q ?_, fun a => ?_⟩
    · have := hS p
      have := hS q
      exact (SimpleClass.mk_eq_mk_iff (S p) (S q)).1 hpq
    · obtain ⟨X, Y, hX, hY, ⟨i⟩⟩ := (hT.simple_iff_exists_iso_obj a.out).1 inferInstance
      obtain ⟨iX⟩ := SimpleClass.nonempty_out_mk_iso X
      obtain ⟨iY⟩ := SimpleClass.nonempty_out_mk_iso Y
      have := hS (SimpleClass.mk X, SimpleClass.mk Y)
      refine ⟨(SimpleClass.mk X, SimpleClass.mk Y), ?_⟩
      refine ((SimpleClass.mk_eq_mk_iff _ a.out).2 ⟨?_⟩).trans (SimpleClass.mk_out a)
      exact T.mapIso (iX.prod iY) ≪≫ i.symm
  have hout (p : SimpleClass C × SimpleClass D) :
      Nonempty ((SimpleClass.mk (h := hS p) (S p)).out ≅ S p) :=
    have := hS p
    SimpleClass.nonempty_out_mk_iso (S p)
  have hR : IsRibbon θE := hM.1.2
  refine ⟨{ Obj := E, twist := θE, isRibbon := hR }, Equiv.ofBijective _ hbij, hM,
    fun p => ?_, fun p => ?_, fun p q => ?_⟩
  · exact (twistScalar_eq_of_iso k θE (hout p).some).trans (twistScalar_map_prod hT hθ
      (IsLocallyFinite.bijective_algebraMap_end k p.1.out)
      (IsLocallyFinite.bijective_algebraMap_end k p.2.out))
  · exact (ribbonScalarDim_eq_of_iso k θE (hout p).some).trans
      (ribbonScalarDim_map_prod hT hb hθ IsTensor.unit_end IsTensor.unit_end p.1.out p.2.out)
  · have := hS p
    have := hS q
    change sMatrix k θE (SimpleClass.mk (S p)) (SimpleClass.mk (S q)) = _
    rw [sMatrix_mk_mk]
    exact endScalar_sPairing_map_prod hT hb hθ IsTensor.unit_end IsTensor.unit_end _ _ _ _

end ChernSimons
