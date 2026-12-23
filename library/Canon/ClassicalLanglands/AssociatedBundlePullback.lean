/-
Pullback of equivariant sections along an equivariant map.
-/
import Canon.ClassicalLanglands.AssociatedBundle

/-!
# Pullback of associated bundles

An equivariant map `q : P₁ ⟶ P` over `g : Y₁ ⟶ Y` pulls equivariant sections of `P × V` back to
those of `P₁ × V`.

## Main definitions

* `ClassicalLanglands.associatedBundleComparison`: the natural map from the bundle of `V` on `Y`
  to the pushforward of the bundle of `V` on `Y₁`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y Y₁ P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of k))
  (π : P ⟶ Y) (π₁ : P₁ ⟶ Y₁)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)

/-- The map `P₁ × G ⟶ P × G`. -/
def productMap : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶
    pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  pullback.map _ _ _ _ q (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Category.assoc, hq, Category.assoc, hg]) (by simp)

@[reassoc (attr := simp)]
lemma productMap_fst :
    productMap (H := H) f f₁ π π₁ g hg q hq ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma productMap_snd :
    productMap (H := H) f f₁ π π₁ g hg q hq ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

include hq in
lemma preimage_le (U : Y.Opens) : π₁ ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ q ⁻¹ᵁ (π ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hq]

/-- Pullback of functions along `q`. -/
def totalPullback (U : Y.Opens) : totalSections f π U →ₐ[k] totalSections f₁ π₁ (g ⁻¹ᵁ U) :=
  overMap q (by rw [← Category.assoc, hq, Category.assoc, hg]) (preimage_le π π₁ g q hq U)

/-- Pullback of functions along `P₁ × G ⟶ P × G`. -/
def productPullback (U : Y.Opens) :
    productSections (H := H) f π U →ₐ[k] productSections (H := H) f₁ π₁ (g ⁻¹ᵁ U) :=
  overMap (productMap f f₁ π π₁ g hg q hq)
    (by rw [productMap_fst_assoc, ← Category.assoc q, hq, Category.assoc, hg])
    (by
      rw [← Scheme.Hom.comp_preimage (productMap f f₁ π π₁ g hg q hq), productMap_fst,
        Scheme.Hom.comp_preimage]
      exact fun x hx => preimage_le π π₁ g q hq U hx)

lemma projMap_totalPullback (U : Y.Opens) (a : totalSections f π U) :
    projMap (H := H) f₁ π₁ (g ⁻¹ᵁ U) (totalPullback f f₁ π π₁ g hg q hq U a) =
      productPullback f f₁ π π₁ g hg q hq U (projMap f π U a) :=
  overMap_square (z'' := pullback.fst _ _ ≫ π₁ ≫ f₁) _ _ _ _ _ _ _ _ (by simp) _ _ _ _ a

variable (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)

include hequiv in
lemma actMap_totalPullback (U : Y.Opens) (a : totalSections f π U) :
    actMap f₁ π₁ α₁ hα₁ (g ⁻¹ᵁ U) (totalPullback f f₁ π π₁ g hg q hq U a) =
      productPullback f f₁ π π₁ g hg q hq U (actMap f π α hα U a) :=
  overMap_square (z'' := pullback.fst _ _ ≫ π₁ ≫ f₁) _ _ _ _ _ _ _ _ hequiv _ _ _ _ a

lemma groupMap_productPullback (U : Y.Opens) (b : H) :
    groupMap f₁ π₁ (g ⁻¹ᵁ U) b = productPullback f f₁ π π₁ g hg q hq U (groupMap f π U b) := by
  refine (Eq.trans (overMap_comp (pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom
    (algebraMap k H)))) pullback.condition.symm (productMap f f₁ π π₁ g hg q hq)
    (by rw [productMap_fst_assoc, ← Category.assoc q, hq, Category.assoc, hg])
    le_top ?_ (toSpecSections H b)) ?_).symm
  exact overMap_congr (productMap_snd f f₁ π π₁ g hg q hq) _ pullback.condition.symm _ _ _

variable (V : FDComod.{u, u} k H)

lemma evalCoact_productPullback (U : Y.Opens) (v : V) :
    evalCoact f₁ π₁ V (g ⁻¹ᵁ U) v =
      (productPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V (evalCoact f π V U v) := by
  simp only [evalCoact, LinearMap.comp_apply]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul w b => simp [groupMap_productPullback f f₁ π π₁ g hg q hq U b]
  | add x y hx hy => simp only [map_add, hx, hy]

include hequiv in
lemma twist_totalPullback (U : Y.Opens) (s : totalSections f π U ⊗[k] V) :
    constTwist (H := H) f₁ π₁ V (g ⁻¹ᵁ U)
        ((totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V s) =
      (productPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V (constTwist f π V U s) ∧
    actTwist f₁ π₁ α₁ hα₁ V (g ⁻¹ᵁ U)
        ((totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V s) =
      (productPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V
        (actTwist f π α hα V U s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    refine ⟨by simp [constTwist, projMap_totalPullback f f₁ π π₁ g hg q hq U a], ?_⟩
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, actTwist_tmul,
      actMap_totalPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv U a,
      evalCoact_productPullback f f₁ π π₁ g hg q hq V U v]
    induction evalCoact f π V U v using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Pullback of equivariant sections. -/
def equivariantPullback (U : Y.Opens) :
    equivariantSections f π α hα V U →+ equivariantSections f₁ π₁ α₁ hα₁ V (g ⁻¹ᵁ U) where
  toFun s := ⟨(totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V s.1, by
    change constTwist f₁ π₁ V _ _ = actTwist f₁ π₁ α₁ hα₁ V _ _
    rw [(twist_totalPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V U s.1).1,
      (twist_totalPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V U s.1).2, s.2]⟩
  map_zero' := Subtype.ext (map_zero ((totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V))
  map_add' a b := Subtype.ext
    (map_add ((totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V) a.1 b.1)

lemma totalPullback_app (U : Y.Opens) (r : Γ(Y, U)) :
    totalPullback f f₁ π π₁ g hg q hq U ((π.app U).hom r) =
      (π₁.app (g ⁻¹ᵁ U)).hom ((g.app U).hom r) := by
  change (π.app U ≫ q.appLE (π ⁻¹ᵁ U) (π₁ ⁻¹ᵁ (g ⁻¹ᵁ U)) (preimage_le π π₁ g q hq U)).hom r =
    (g.app U ≫ π₁.app (g ⁻¹ᵁ U)).hom r
  have e : π.app U ≫ q.appLE (π ⁻¹ᵁ U) (π₁ ⁻¹ᵁ (g ⁻¹ᵁ U)) (preimage_le π π₁ g q hq U) =
      g.app U ≫ π₁.app (g ⁻¹ᵁ U) := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, hq]
  rw [e]

lemma totalPullback_smul (U : Y.Opens) (a : totalSections f π U)
    (s : totalSections f π U ⊗[k] V) :
    (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V (a • s) =
      totalPullback f f₁ π π₁ g hg q hq U a •
        (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

lemma totalPullback_res {U U' : Y.Opens} (h : U' ≤ U) (s : totalSections f π U ⊗[k] V) :
    (totalPullback f f₁ π π₁ g hg q hq U').toLinearMap.rTensor V
        ((totalRes f π h).toLinearMap.rTensor V s) =
      (totalRes f₁ π₁ (U := g ⁻¹ᵁ U) (U' := g ⁻¹ᵁ U') fun _ hx => h hx).toLinearMap.rTensor V
        ((totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    have e := overMap_square (z'' := π₁ ≫ f₁) (z := π ≫ f) (z₁ := π ≫ f) (z₂ := π₁ ≫ f₁)
      (𝟙 P) (Category.id_comp _) q (by rw [← Category.assoc, hq, Category.assoc, hg])
      q (by rw [← Category.assoc, hq, Category.assoc, hg]) (𝟙 P₁) (Category.id_comp _)
      (by rw [Category.comp_id, Category.id_comp]) (W := π ⁻¹ᵁ U) (W₁ := π ⁻¹ᵁ U')
      (W₂ := π₁ ⁻¹ᵁ (g ⁻¹ᵁ U)) (W'' := π₁ ⁻¹ᵁ (g ⁻¹ᵁ U')) (fun _ hx => h hx)
      (preimage_le π π₁ g q hq U') (preimage_le π π₁ g q hq U) (fun _ hx => h hx) a
    exact congrArg (fun t : totalSections f₁ π₁ (g ⁻¹ᵁ U') => t ⊗ₜ[k] v) e
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The map on associated bundles of one representation. -/
def associatedBundlePullback :
    associatedBundle f π α hα V ⟶
      (Scheme.Modules.pushforward g).obj (associatedBundle f₁ π₁ α₁ hα₁ V) :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (equivariantPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V U.unop)
      naturality := fun U U' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => Subtype.ext
        (totalPullback_res f f₁ π π₁ g hg q hq V i.unop.le s.1)) }
    fun U r s => Subtype.ext ((totalPullback_smul f f₁ π π₁ g hg q hq V U.unop _ s.1).trans
      (congrArg (· • _) (totalPullback_app f f₁ π π₁ g hg q hq _ r)))⟩

/-- The **comparison map of associated bundles** along an equivariant map `q : P₁ ⟶ P` over
`g : Y₁ ⟶ Y`: a section `s` over `U` goes to `s ∘ q` over `g⁻¹ U`, naturally in the
representation.

See more: standard textbooks
Convention: it is given as a map to the pushforward; for a cartesian square of torsors its adjoint identifies the pullback of the bundle with the bundle of the pullback. -/
def associatedBundleComparison :
    associatedBundleFunctor f π α hα ⟶
      associatedBundleFunctor f₁ π₁ α₁ hα₁ ⋙ Scheme.Modules.pushforward g where
  app V := associatedBundlePullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V
  naturality V W φ := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext ?_)
    change (totalPullback f f₁ π π₁ g hg q hq U.unop).toLinearMap.rTensor W
        ((FDComod.Hom.toLinearMap φ).lTensor _ s.1) =
      (FDComod.Hom.toLinearMap φ).lTensor _
        ((totalPullback f f₁ π π₁ g hg q hq U.unop).toLinearMap.rTensor V s.1)
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]

end ClassicalLanglands
