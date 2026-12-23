/-
Pullback of equivariant sections along maps of torsors for two groups.
-/
import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedProductSections

/-!
# Sections of associated bundles along induced torsors

Let `G = Spec H` act on `P → Y` and `G' = Spec H'` on `P₁ → Y₁`, and let `q : P₁ → P` lie over
`g : Y₁ → Y`. Suppose that a scheme `Spec C` maps to both groups, dominantly to `G'`
(`μ : H' → C` is injective) and by `ν : H → C` to `G`, so that `q (p μ(c)) = q (p) ν(c)`, and that
a linear map `e` between representations `V` of `G` and `V'` of `G'` commutes with the action of
`c`. Then `s ↦ e ∘ s ∘ q` takes equivariant sections to equivariant sections.

With `C = H'` this is a map along a homomorphism of groups; with `C` the functions on `T × N` it
is a map to a `T`-torsor that is invariant under a normal subgroup `N`.

## Main definitions

* `ClassicalLanglands.inducedPullback`: the map of associated bundles.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H H' C : Type u} [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H'] [CommRing C] [Algebra k C]
variable {Y Y₁ P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of k))
  (π : P ⟶ Y) (π₁ : P₁ ⟶ Y₁)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H'))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (μ : H' →ₐ[k] C) (ν : H →ₐ[k] C)

/-- The map `P₁ × Spec C ⟶ P × G` given by `q` and `ν`. -/
def inducedProductMap : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k C))) ⟶
    pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  pullback.map _ _ _ _ q (Spec.map (CommRingCat.ofHom ν.toRingHom)) (𝟙 _)
    (by rw [Category.comp_id, ← Category.assoc, hq, Category.assoc, hg])
    (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext ν.comp_algebraMap.symm)

@[reassoc (attr := simp)]
lemma inducedProductMap_fst :
    inducedProductMap f f₁ π π₁ g hg q hq ν ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma inducedProductMap_snd :
    inducedProductMap f f₁ π π₁ g hg q hq ν ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ν.toRingHom) :=
  pullback.lift_snd _ _ _

/-- The functions on `P₁ × Spec C` over the preimage of an open of `Y₁`. -/
abbrev factorSections (C : Type u) [CommRing C] [Algebra k C] (U : Y₁.Opens) : CommAlgCat.{u} k :=
  overSections (pullback.fst (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k C))) ≫ π₁ ≫ f₁)
    (pullback.fst (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k C))) ⁻¹ᵁ (π₁ ⁻¹ᵁ U))

/-- Pullback of functions along `P₁ × Spec C ⟶ P × G`. -/
def inducedProductPullback (U : Y.Opens) :
    productSections (H := H) f π U →ₐ[k] factorSections f₁ π₁ C (g ⁻¹ᵁ U) :=
  overMap (inducedProductMap f f₁ π π₁ g hg q hq ν)
    (by rw [inducedProductMap_fst_assoc, ← Category.assoc q, hq, Category.assoc, hg])
    (by
      rw [← Scheme.Hom.comp_preimage (inducedProductMap f f₁ π π₁ g hg q hq ν),
        inducedProductMap_fst, Scheme.Hom.comp_preimage]
      exact fun x hx => preimage_le π π₁ g q hq U hx)

/-- Pullback of functions along `P₁ × Spec C ⟶ P₁ × G'`. -/
abbrev factorPullback (U : Y.Opens) :
    productSections (H := H') f₁ π₁ (g ⁻¹ᵁ U) →ₐ[k] factorSections f₁ π₁ C (g ⁻¹ᵁ U) :=
  changeFactorMap (π₁ ≫ f₁) μ (π₁ ⁻¹ᵁ (g ⁻¹ᵁ U))

lemma factorPullback_projMap (U : Y.Opens) (a : totalSections f π U) :
    factorPullback f₁ π₁ g μ U
        (projMap f₁ π₁ (g ⁻¹ᵁ U) (totalPullback f f₁ π π₁ g hg q hq U a)) =
      inducedProductPullback f f₁ π π₁ g hg q hq ν U (projMap f π U a) := by
  simp only [factorPullback, changeFactorMap, projMap, totalPullback, inducedProductPullback,
    overMap_comp]
  exact overMap_congr (by simp) _ _ _ _ a

lemma factorPullback_groupMap (U : Y.Opens) (b : H') :
    factorPullback f₁ π₁ g μ U (groupMap f₁ π₁ (g ⁻¹ᵁ U) b) =
      overMap (pullback.snd _ _) (pullback.condition.symm) le_top (toSpecSections C (μ b)) := by
  rw [← toSpecSections_map μ (by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext μ.comp_algebraMap)) b]
  exact overMap_square
    (z'' := pullback.fst (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k C))) ≫ π₁ ≫ f₁)
    (pullback.snd (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H'))))
    pullback.condition.symm (changeFactor (π₁ ≫ f₁) μ) (changeFactor_fst_assoc _ μ _)
    (Spec.map (CommRingCat.ofHom μ.toRingHom)) _
    (pullback.snd (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k C))))
    pullback.condition.symm (changeFactor_snd _ μ) (W := ⊤) (W₂ := ⊤) le_top _ le_rfl le_top
    (toSpecSections H' b)

lemma inducedProductPullback_groupMap (U : Y.Opens) (b : H) :
    inducedProductPullback f f₁ π π₁ g hg q hq ν U (groupMap f π U b) =
      overMap (pullback.snd _ _) (pullback.condition.symm) le_top (toSpecSections C (ν b)) := by
  rw [← toSpecSections_map ν (by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext ν.comp_algebraMap)) b]
  exact overMap_square
    (z'' := pullback.fst (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k C))) ≫ π₁ ≫ f₁)
    (pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))))
    pullback.condition.symm (inducedProductMap f f₁ π π₁ g hg q hq ν) _
    (Spec.map (CommRingCat.ofHom ν.toRingHom)) _
    (pullback.snd (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k C))))
    pullback.condition.symm (inducedProductMap_snd f f₁ π π₁ g hg q hq ν) (W := ⊤) (W₂ := ⊤)
    le_top _ le_rfl le_top (toSpecSections H b)

variable (hequiv : changeFactor (π₁ ≫ f₁) μ ≫ α₁ ≫ q =
  inducedProductMap f f₁ π π₁ g hg q hq ν ≫ α)

include hequiv in
lemma factorPullback_actMap (U : Y.Opens) (a : totalSections f π U) :
    factorPullback f₁ π₁ g μ U
        (actMap f₁ π₁ α₁ hα₁ (g ⁻¹ᵁ U) (totalPullback f f₁ π π₁ g hg q hq U a)) =
      inducedProductPullback f f₁ π π₁ g hg q hq ν U (actMap f π α hα U a) := by
  simp only [factorPullback, changeFactorMap, actMap, totalPullback, inducedProductPullback,
    overMap_comp]
  exact overMap_congr ((Category.assoc _ _ _).trans hequiv) _ _ _ _ a

variable {V : FDComod.{u, u} k H} {V' : FDComod.{u, u} k H'} (e : V →ₗ[k] V')
  (he : ∀ v, μ.toLinearMap.lTensor V' (V'.coact (e v)) =
    e.rTensor C (ν.toLinearMap.lTensor V (V.coact v)))

include he in
lemma factorPullback_evalCoact (U : Y.Opens) (v : V) :
    (factorPullback f₁ π₁ g μ U).toLinearMap.rTensor V' (evalCoact f₁ π₁ V' (g ⁻¹ᵁ U) (e v)) =
      TensorProduct.map (inducedProductPullback f f₁ π π₁ g hg q hq ν U).toLinearMap e
        (evalCoact f π V U v) := by
  let η : C →ₗ[k] factorSections f₁ π₁ C (g ⁻¹ᵁ U) :=
    ((overMap (pullback.snd (π₁ ≫ f₁) _) pullback.condition.symm le_top).comp
      (toSpecSections C)).toLinearMap
  have h₁ : ∀ z : V' ⊗[k] H', (factorPullback f₁ π₁ g μ U).toLinearMap.rTensor V'
      (TensorProduct.comm k V' _ ((groupMap f₁ π₁ (g ⁻¹ᵁ U)).toLinearMap.lTensor V' z)) =
        TensorProduct.comm k V' _ (η.lTensor V' (μ.toLinearMap.lTensor V' z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w b => simp [η, factorPullback_groupMap f₁ π₁ g μ U b]
  have h₂ : ∀ z : V ⊗[k] H,
      TensorProduct.map (inducedProductPullback f f₁ π π₁ g hg q hq ν U).toLinearMap e
        (TensorProduct.comm k V _ ((groupMap f π U).toLinearMap.lTensor V z)) =
        TensorProduct.comm k V' _ (η.lTensor V'
          (e.rTensor C (ν.toLinearMap.lTensor V z))) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w b => simp [η, inducedProductPullback_groupMap f f₁ π π₁ g hg q hq ν U b]
  simp only [evalCoact, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h₁, he, ← h₂]

include hequiv he in
lemma twist_inducedPullback (U : Y.Opens) (s : totalSections f π U ⊗[k] V) :
    (factorPullback f₁ π₁ g μ U).toLinearMap.rTensor V'
        (constTwist f₁ π₁ V' (g ⁻¹ᵁ U)
          (TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e s)) =
      TensorProduct.map (inducedProductPullback f f₁ π π₁ g hg q hq ν U).toLinearMap e
        (constTwist f π V U s) ∧
    (factorPullback f₁ π₁ g μ U).toLinearMap.rTensor V'
        (actTwist f₁ π₁ α₁ hα₁ V' (g ⁻¹ᵁ U)
          (TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e s)) =
      TensorProduct.map (inducedProductPullback f f₁ π π₁ g hg q hq ν U).toLinearMap e
        (actTwist f π α hα V U s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    refine ⟨by simp [constTwist, factorPullback_projMap f f₁ π π₁ g hg q hq μ ν U a], ?_⟩
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, actTwist_tmul]
    have hφ : ∀ (c : productSections (H := H') f₁ π₁ (g ⁻¹ᵁ U))
        (z : productSections (H := H') f₁ π₁ (g ⁻¹ᵁ U) ⊗[k] V'),
        (factorPullback f₁ π₁ g μ U).toLinearMap.rTensor V' (c • z) =
          factorPullback f₁ π₁ g μ U c •
            (factorPullback f₁ π₁ g μ U).toLinearMap.rTensor V' z := fun c z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b w => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp [smul_add, map_add, hx, hy]
    have hψ : ∀ (c : productSections (H := H) f π U) (z : productSections (H := H) f π U ⊗[k] V),
        TensorProduct.map (inducedProductPullback f f₁ π π₁ g hg q hq ν U).toLinearMap e (c • z) =
          inducedProductPullback f f₁ π π₁ g hg q hq ν U c •
            TensorProduct.map (inducedProductPullback f f₁ π π₁ g hg q hq ν U).toLinearMap e z :=
      fun c z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b w => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp [smul_add, map_add, hx, hy]
    rw [hφ, hψ, factorPullback_actMap f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv,
      factorPullback_evalCoact f f₁ π π₁ g hg q hq μ ν e he]
  | add x y hx hy => simp [map_add, hx, hy]

omit [CommRing C] [Algebra k C] in
lemma map_totalPullback_smul (U : Y.Opens) (a : totalSections f π U)
    (s : totalSections f π U ⊗[k] V) :
    TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e (a • s) =
      totalPullback f f₁ π π₁ g hg q hq U a •
        TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

omit [CommRing C] [Algebra k C] in
lemma map_totalPullback_res {U U' : Y.Opens} (h : U' ≤ U)
    (s : totalSections f π U ⊗[k] V) :
    TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U').toLinearMap e
        ((totalRes f π h).toLinearMap.rTensor V s) =
      (totalRes f₁ π₁ (U := g ⁻¹ᵁ U) (U' := g ⁻¹ᵁ U') fun _ hx => h hx).toLinearMap.rTensor V'
        (TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    have e' := overMap_square (z'' := π₁ ≫ f₁) (z := π ≫ f) (z₁ := π ≫ f) (z₂ := π₁ ≫ f₁)
      (𝟙 P) (Category.id_comp _) q (by rw [← Category.assoc, hq, Category.assoc, hg])
      q (by rw [← Category.assoc, hq, Category.assoc, hg]) (𝟙 P₁) (Category.id_comp _)
      (by rw [Category.comp_id, Category.id_comp]) (W := π ⁻¹ᵁ U) (W₁ := π ⁻¹ᵁ U')
      (W₂ := π₁ ⁻¹ᵁ (g ⁻¹ᵁ U)) (W'' := π₁ ⁻¹ᵁ (g ⁻¹ᵁ U')) (fun _ hx => h hx)
      (preimage_le π π₁ g q hq U') (preimage_le π π₁ g q hq U) (fun _ hx => h hx) a
    exact congrArg (fun t : totalSections f₁ π₁ (g ⁻¹ᵁ U') => t ⊗ₜ[k] e v) e'
  | add x y hx hy => simp only [map_add, hx, hy]

variable (hμ : Function.Injective μ)

/-- The pullback `s ↦ e ∘ s ∘ q` of equivariant sections. -/
def inducedSections (U : Y.Opens) :
    equivariantSections f π α hα V U →+ equivariantSections f₁ π₁ α₁ hα₁ V' (g ⁻¹ᵁ U) where
  toFun s := ⟨TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e s.1, by
    refine Module.Flat.rTensor_preserves_injective_linearMap (R := k) (M := V'.carrier)
      (N := productSections (H := H') f₁ π₁ (g ⁻¹ᵁ U))
      (P := factorSections f₁ π₁ C (g ⁻¹ᵁ U))
      (factorPullback f₁ π₁ g μ U).toLinearMap
      (injective_overMap_changeFactor (π₁ ≫ f₁) μ hμ _) ?_
    rw [(twist_inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he U s.1).1,
      (twist_inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he U s.1).2, s.2]⟩
  map_zero' := Subtype.ext
    (map_zero (TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e))
  map_add' a b := Subtype.ext
    (map_add (TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e) a.1 b.1)

/-- The map of associated bundles along `q` and `e`. -/
def inducedPullback :
    associatedBundle f π α hα V ⟶
      (Scheme.Modules.pushforward g).obj (associatedBundle f₁ π₁ α₁ hα₁ V') :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (inducedSections f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ U.unop)
      naturality := fun U U' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => Subtype.ext
        (map_totalPullback_res f f₁ π π₁ g hg q hq e i.unop.le s.1)) }
    fun U r s => Subtype.ext ((map_totalPullback_smul f f₁ π π₁ g hg q hq e U.unop _ s.1).trans
      (congrArg (· • _) (totalPullback_app f f₁ π π₁ g hg q hq _ r)))⟩

lemma inducedPullback_app (U : Y.Opens) (s : equivariantSections f π α hα V U) :
    Subtype.val (p := fun x => x ∈ equivariantSections f₁ π₁ α₁ hα₁ V' (g ⁻¹ᵁ U))
      ((inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ).app U s) =
      TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap e s.1 :=
  rfl

variable {W : FDComod.{u, u} k H} {W' : FDComod.{u, u} k H'} (e' : W →ₗ[k] W')
  (he' : ∀ v, μ.toLinearMap.lTensor W' (W'.coact (e' v)) =
    e'.rTensor C (ν.toLinearMap.lTensor W (W.coact v)))

/-- The maps of associated bundles are natural in the representations. -/
lemma inducedPullback_natural (φ : V ⟶ W) (φ' : V' ⟶ W')
    (hφ : e' ∘ₗ FDComod.Hom.toLinearMap φ = FDComod.Hom.toLinearMap φ' ∘ₗ e) :
    (associatedBundleFunctor f π α hα).map φ ≫
        inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e' he' hμ =
      inducedPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq μ ν hequiv e he hμ ≫
        (Scheme.Modules.pushforward g).map ((associatedBundleFunctor f₁ π₁ α₁ hα₁).map φ') := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext ?_)
  change TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U.unop).toLinearMap e'
      ((FDComod.Hom.toLinearMap φ).lTensor _ s.1) =
    (FDComod.Hom.toLinearMap φ').lTensor _
      (TensorProduct.map (totalPullback f f₁ π π₁ g hg q hq U.unop).toLinearMap e s.1)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.map_comp_lTensor, hφ,
    LinearMap.lTensor_comp_map]

end ClassicalLanglands
