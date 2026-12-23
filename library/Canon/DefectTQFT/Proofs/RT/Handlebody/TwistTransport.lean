/-
Twist operators carried along diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.QuantumRepresentation
import Canon.Surface.DehnTwist

/-!
# Twist operators on another surface

Let the twists about a curve of a surface act on a space of invariants identified with the state
space by a given inverse operator.  A diffeomorphism carries this to the quantum representation of
the other surface: the class of the twist about the image of the curve goes to the class of that
inverse operator.

## Main definitions

* `DefectTQFT.HasTwistOperator`: the twists about a curve act by the inverse of an operator.

## Main results

* `DefectTQFT.isDehnTwist_modCongr`: the twist about the image of a curve.
* `DefectTQFT.exists_conj_operator`: the operator of a conjugate diffeomorphism.
* `DefectTQFT.HasTwistOperator.exists_implementer`: the class on the other surface.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set Function DefectTQFT.MappingCylinder

noncomputable section

universe v u

namespace DefectTQFT

/-- A diffeomorphism carries the twist about a curve to the twist about its image. -/
theorem isDehnTwist_modCongr {S T : ClosedOrientedManifold 2}
    (D : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier) (hD : S.orientation.Preserves T.orientation D)
    {c : Set S.carrier} {t : Surface.Mod S.orientation (∅ : Set S.carrier)}
    (ht : Surface.IsDehnTwist S.orientation ∅ c t) :
    Surface.IsDehnTwist T.orientation ∅ (D '' c) (Surface.modCongr D hD t) := by
  obtain ⟨e, f, he, hs, ho, -, hc, hfe, hfix, rfl⟩ := ht
  refine ⟨D ∘ e, Surface.diffeoGroupCongr D hD f, D.toHomeomorph.isEmbedding.comp he,
    D.contMDiff.comp hs, fun p => Manifold.Orientation.PreservesAt.comp (hD (e p)) (ho p)
      (D.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp)), disjoint_empty _,
    by rw [image_comp, hc], fun p => ?_, fun x hx => ?_, rfl⟩
  · rw [Surface.diffeoGroupCongr_apply, comp_apply, D.symm_apply_apply, hfe]
    rfl
  · rw [Surface.diffeoGroupCongr_apply, hfix, D.apply_symm_apply]
    rintro ⟨p, hp⟩
    exact hx ⟨p, by rw [comp_apply, hp, D.apply_symm_apply]⟩

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

variable (map) in
/-- The twists about `c` act on the space identified with the invariants of `W` by `K⁻¹`, up to a
non-zero scalar. -/
def HasTwistOperator [Preadditive C] [Linear k C] {W : C} {S : DecoratedSurface C}
    (L₀ : (𝟙_ C ⟶ W) ≃ₗ[k] obj S) (c : Set S.surface.carrier) (K : Aut W) : Prop :=
  ∀ t : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier),
    Surface.IsDehnTwist S.surface.orientation ∅ c t →
    ∃ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
      (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (A : obj S ⟶ obj S) (a : k),
      QuotientGroup.mk f = t ∧ f'.toHomeomorph = (f : S.surface.carrier ≃ₜ S.surface.carrier) ∧
        IsCylinderOperator map f' A ∧ a ≠ 0 ∧ ∀ v, A.hom (L₀ v) = a • L₀ (v ≫ K.inv)

variable (hZ : IsGraphFunctor obj map μ ε) {S T : DecoratedSurface C}

include hZ

/-- **The operator of a conjugate diffeomorphism** is the conjugate, up to a scalar. -/
theorem exists_conj_operator (hS : S.marks = ∅) (hT : T.marks = ∅)
    {D : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hD : S.surface.orientation.Preserves T.surface.orientation D)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hg : T.surface.orientation.Preserves T.surface.orientation g)
    (h : ∀ x, g (D x) = D (f x)) {B : obj S ⟶ obj T} (hB : IsCylinderOperator map D B)
    {A : obj S ⟶ obj S} (hA : IsCylinderOperator map f A) {A' : obj T ⟶ obj T}
    (hA' : IsCylinderOperator map g A') :
    ∃ a : k, a ≠ 0 ∧ B ≫ A' = a • (A ≫ B) := by
  obtain ⟨MB, hMB, rfl⟩ := hB
  obtain ⟨MA, hMA, rfl⟩ := hA
  obtain ⟨MA', hMA', rfl⟩ := hA'
  have hm : ∀ {X Y : DecoratedSurface C}, X.marks = ∅ → Y.marks = ∅ →
      ∀ e : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier,
        MarkedPoint.map e '' X.marks = Y.marks :=
    fun hX hY e => by rw [hX, hY, image_empty]
  obtain ⟨Y, hY⟩ := exists_cylinder (f.trans D) (hf.diffeomorph_trans hD) (hm hS hT _)
  obtain ⟨a, ha⟩ := exists_smul_eq_comp hZ hf hD (hm hS hS _) (hm hS hT _) hMA hMB hY
  obtain ⟨b, hb⟩ := exists_smul_eq_comp hZ hD hg (hm hS hT _) (hm hT hT _) hMB hMA'
    (Y := Y) (by
      convert hY using 1
      exact Diffeomorph.ext h)
  refine ⟨(b : k) * ((a⁻¹ : kˣ) : k), mul_ne_zero b.ne_zero (Units.ne_zero _), ?_⟩
  rw [hb, ha, smul_smul, mul_assoc, Units.inv_mul, mul_one]

variable [Preadditive C] [Linear k C] {W : C} {L₀ : (𝟙_ C ⟶ W) ≃ₗ[k] obj S}

/-- **The class of the twist about the image of the curve** in a quantum representation. -/
theorem HasTwistOperator.exists_implementer (hS : S.marks = ∅)
    {D : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hD : S.surface.orientation.Preserves T.surface.orientation D) {B : obj S ≅ obj T}
    (hB : IsCylinderOperator map D B.hom)
    {r : Surface.Mod T.surface.orientation (∅ : Set T.surface.carrier) →*
      (obj T ≃ₗ[k] obj T) ⧸ Subgroup.center (obj T ≃ₗ[k] obj T)}
    {hT : T.marks = ∅} (hr : IsQuantumRepresentation map T hT r) {c : Set S.surface.carrier}
    {K : Aut W}
    (hc : HasTwistOperator map L₀ c K)
    {t₀ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier)}
    (ht₀ : Surface.IsDehnTwist S.surface.orientation ∅ c t₀) :
    ∃ (h : obj T ≃ₗ[k] obj T) (a : k), a ≠ 0 ∧
      (r (Surface.modCongr D hD t₀))⁻¹ = QuotientGroup.mk h ∧
        ∀ v, h (B.hom.hom (L₀ v)) = a • B.hom.hom (L₀ (v ≫ K.hom)) := by
  obtain ⟨f, f', A, a, rfl, hf', hA, ha, hv⟩ := hc t₀ ht₀
  rw [Surface.modCongr_mk]
  obtain ⟨G, hG⟩ : ∃ G, G = Surface.diffeoGroupCongr D hD f := ⟨_, rfl⟩
  rw [← hG]
  let G' : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier :=
    { toEquiv := G.1.toEquiv, contMDiff_toFun := G.2.1.1.1, contMDiff_invFun := G.2.1.1.2.1 }
  have hmem : G'.toHomeomorph ∈
      Surface.diffeoGroup T.surface.orientation (∅ : Set T.surface.carrier) := by
    rw [show G'.toHomeomorph = G.1 from Homeomorph.ext fun x => rfl]
    exact G.2
  obtain ⟨A', hA', hrA'⟩ := hr G' hmem
  rw [show (⟨G'.toHomeomorph, hmem⟩ : Surface.diffeoGroup T.surface.orientation
      (∅ : Set T.surface.carrier)) = G from Subtype.ext (Homeomorph.ext fun x => rfl)] at hrA'
  have hf'v : ∀ x, f' x = f.1 x := fun x => congrFun (congrArg DFunLike.coe hf') x
  have hfp : S.surface.orientation.Preserves S.surface.orientation f' := by
    rw [show (f' : S.surface.carrier → S.surface.carrier) = f.1 from funext hf'v]
    exact f.2.1.1.2.2
  obtain ⟨b, hb, hBA⟩ := exists_conj_operator hZ hS hT hD hfp (g := G') G.2.1.1.2.2
    (fun x => by
      show G.1 (D x) = D (f' x)
      rw [hG, Surface.diffeoGroupCongr_apply, Diffeomorph.symm_apply_apply, hf'v]) hB hA hA'
  refine ⟨A'.symm, (b * a)⁻¹, inv_ne_zero (mul_ne_zero hb ha),
    (congrArg (·⁻¹) hrA').trans (QuotientGroup.mk_inv _ _).symm, fun v => ?_⟩
  have key := congrArg (fun m => m.hom (L₀ (v ≫ K.hom))) hBA
  change A' (B.hom.hom (L₀ (v ≫ K.hom))) = b • B.hom.hom (A.hom (L₀ (v ≫ K.hom))) at key
  erw [hv, Category.assoc, Iso.hom_inv_id, Category.comp_id] at key
  rw [map_smul, smul_smul] at key
  refine A'.injective ?_
  rw [LinearEquiv.apply_symm_apply, map_smul, key, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hb ha), one_smul]

end DefectTQFT

end
