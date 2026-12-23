import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# A morphism with zero differential is constant in characteristic zero

Let `k` be algebraically closed of characteristic zero, `X` an integral and `Y` a separated
`k`-scheme. A `k`-morphism `X ⟶ Y` is constant as soon as, on one affine open `V` meeting its
image of the generic point, every function pulls back to an element of the function field of `X`
with zero differential.

## Main results

* `AlgebraicGeometry.exists_section_comp_eq_of_D_eq_zero`: the morphism factors through a
  rational point.
-/

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The inclusion of the constants in the function field of an irreducible scheme over a field. -/
def constantsToFunctionField [IrreducibleSpace X] (σ : X ⟶ Spec (.of k)) :
    k →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ σ.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- The generic point followed by the structure map is given by the constants. -/
theorem fromSpecStalk_genericPoint_comp [IrreducibleSpace X] (σ : X ⟶ Spec (.of k)) :
    X.fromSpecStalk (genericPoint X) ≫ σ =
      Spec.map (CommRingCat.ofHom (constantsToFunctionField σ)) := by
  rw [← cancel_mono (Spec (.of k)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  simp [constantsToFunctionField]

/-- The generic point of an irreducible scheme is dominant. -/
instance isDominant_fromSpecStalk_genericPoint [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) :=
  ⟨(dense_iff_closure_eq.2 (genericPoint_spec X)).mono <| Set.singleton_subset_iff.2
    ⟨_, Scheme.fromSpecStalk_closedPoint⟩⟩

variable [IsAlgClosed k] [CharZero k] [IsIntegral X] {Y : Scheme.{u}} (σX : X ⟶ Spec (.of k))
  (σY : Y ⟶ Spec (.of k)) [IsSeparated σY] (f : X ⟶ Y)

/-- A morphism to a separated scheme under which every function on an affine neighbourhood of
the image of the generic point has zero differential factors through a rational point. -/
theorem exists_section_comp_eq_of_D_eq_zero (hf : f ≫ σY = σX) {V : Y.Opens}
    (hV : IsAffineOpen V) (hη : f (genericPoint X) ∈ V)
    (h : letI := (constantsToFunctionField σX).toAlgebra
      ∀ s : Γ(Y, V), KaehlerDifferential.D k X.functionField
        ((Y.presheaf.germ V _ hη ≫ f.stalkMap (genericPoint X)) s) = 0) :
    ∃ y : Spec (.of k) ⟶ Y, y ≫ σY = 𝟙 _ ∧ f = σX ≫ y := by
  let φ : Γ(Y, V) ⟶ X.functionField := Y.presheaf.germ V _ hη ≫ f.stalkMap (genericPoint X)
  let i : CommRingCat.of k ⟶ X.functionField := CommRingCat.ofHom (constantsToFunctionField σX)
  have hi : Function.Injective i := RingHom.injective (constantsToFunctionField σX)
  have hr : ∀ s, φ.hom s ∈ i.hom.range := fun s => by
    let := (constantsToFunctionField σX).toAlgebra
    exact KaehlerDifferential.exists_algebraMap_eq_of_D_eq_zero (h s)
  let e : k ≃+* i.hom.range := RingEquiv.ofBijective i.hom.rangeRestrict
    ⟨fun a b hab => hi (congrArg Subtype.val hab), i.hom.rangeRestrict_surjective⟩
  let c : Γ(Y, V) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (e.symm.toRingHom.comp (φ.hom.codRestrict i.hom.range hr))
  have hc : c ≫ i = φ := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply ⟨φ.hom s, hr s⟩)
  have hfη : X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map i ≫ Spec.map c ≫ hV.fromSpec := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← hV.fromSpecStalk_eq_fromSpecStalk hη,
      IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hc]
  have hsec : (Spec.map c ≫ hV.fromSpec) ≫ σY = 𝟙 _ := by
    obtain ⟨g, hg⟩ := Spec.map_surjective ((Spec.map c ≫ hV.fromSpec) ≫ σY)
    have hgi : g ≫ i = i := Spec.map_injective (by
      rw [Spec.map_comp, hg]
      have h0 := hfη =≫ σY
      simp only [Category.assoc] at h0 ⊢
      rw [← h0, hf]
      exact fromSpecStalk_genericPoint_comp σX)
    have hg' : g = 𝟙 _ := by
      ext a
      exact hi (congr($hgi a))
    rw [← hg, hg', Spec.map_id]
  refine ⟨Spec.map c ≫ hV.fromSpec, hsec, ?_⟩
  refine ext_of_isDominant_of_isSeparated σY (by rw [hf, Category.assoc, hsec, Category.comp_id])
    (X.fromSpecStalk (genericPoint X)) ?_
  rw [hfη, reassoc_of% fromSpecStalk_genericPoint_comp σX]
  rfl

end AlgebraicGeometry

end
