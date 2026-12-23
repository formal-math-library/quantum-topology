import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame

/-!
# Associated bundles along a section of the torsor

A section `σ` of a torsor identifies the sections of an associated bundle over `U` with the
functions on `U` with values in the representation, by `s ↦ s ∘ σ`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.bijective_alongSection`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace TensorProduct
  Opposite AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 Y)

include hσ in
theorem le_preimage_section (U : Y.left.Opens) : U ≤ σ.left ⁻¹ᵁ (P.proj.left ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, hσ]
  exact le_rfl

/-- Pullback of the functions on the preimage of `U` along a section of the torsor. -/
def alongSection (U : Y.left.Opens) :
    totalSections Y.hom P.proj.left U →ₐ[k] overSections Y.hom U :=
  overMap σ.left (by rw [Over.w P.proj, Over.w σ]) (le_preimage_section hσ U)

/-- Restriction of functions on the base. -/
def baseRes {U U' : Y.left.Opens} (h : U' ≤ U) : overSections Y.hom U →ₐ[k] overSections Y.hom U' :=
  overMap (𝟙 Y.left) (Category.id_comp _) h

theorem alongSection_totalRes {U U' : Y.left.Opens} (h : U' ≤ U)
    (a : totalSections Y.hom P.proj.left U) :
    alongSection hσ U' (totalRes Y.hom P.proj.left h a) = baseRes h (alongSection hσ U a) :=
  overMap_square (z'' := Y.hom) _ _ _ _ _ _ _ _ (by simp) _ _ _ _ a

theorem alongSection_app (U : Y.left.Opens) (r : Γ(Y.left, U)) :
    alongSection hσ U ((P.proj.left.app U).hom r) = r := by
  have h : P.proj.left.app U ≫ σ.left.appLE (P.proj.left ⁻¹ᵁ U) U (le_preimage_section hσ U) =
      𝟙 _ := by
    have e : σ.left ≫ P.proj.left = 𝟙 Y.left := by rw [← Over.comp_left, hσ]; rfl
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [e]
    exact (Category.id_comp _).trans (Y.left.presheaf.map_id _)
  exact congrArg (fun φ => φ.hom r) h

variable (V : FDComod.{u, u} k H)

/-- The values along a section of the torsor of a section of an associated bundle. -/
def valuesAlong (U : Y.left.Opens) (s : Γ(P.associatedBundle V, U)) : overSections Y.hom U ⊗[k] V :=
  (alongSection hσ U).toLinearMap.rTensor V
    (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from s).1

variable {V}

theorem valuesAlong_sum_smul {U : Y.left.Opens} {ι : Type} [Fintype ι] (c : ι → Γ(Y.left, U))
    (e : ι → equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U) :
    valuesAlong hσ V U (∑ i, c i • e i) =
      ∑ i, (show overSections Y.hom U from c i) • valuesAlong hσ V U (e i) := by
  have hsmul : ∀ (a : totalSections Y.hom P.proj.left U)
      (z : totalSections Y.hom P.proj.left U ⊗[k] V),
      (alongSection hσ U).toLinearMap.rTensor V (a • z) =
        alongSection hσ U a • (alongSection hσ U).toLinearMap.rTensor V z := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [TensorProduct.smul_tmul']
    | add z z' hz hz' => simp [smul_add, hz, hz']
  refine (congrArg ((alongSection hσ U).toLinearMap.rTensor V)
    (SquareRoot.coe_sum_smul Y.hom P.proj.left P.schemeAct P.schemeAct_proj U c e)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => (hsmul _ _).trans ?_
  exact congrArg (· • valuesAlong hσ V U (e i)) (alongSection_app hσ U (c i))

/-- Where there are spanning sections the values along a section determine a section, and every
function with values in the representation occurs. -/
theorem IsSpanning.bijective_valuesAlong {U : Y.left.Opens}
    {e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)} (he : P.IsSpanning V e) :
    Function.Bijective (valuesAlong hσ V U) := by
  obtain ⟨b, hb⟩ := SquareRoot.exists_basis_of_frame Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj P.isTorsorAction.existsUnique_toTotal he
  have hspan := SquareRoot.span_rTensor_eq_top (alongSection hσ U) he
  let b' := Module.Basis.mk (SquareRoot.linearIndependent_of_span_eq_top hspan) hspan.ge
  have h := b'.equivFun.symm.bijective.comp b.equivFun.bijective
  convert! h using 1
  funext s
  refine (congrArg (valuesAlong hσ V U) (b.sum_equivFun s).symm).trans ?_
  refine (valuesAlong_sum_smul hσ _ _).trans ?_
  refine Eq.trans ?_ (b'.equivFun_symm_apply (b.equivFun s)).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.mk_apply, hb]
  rfl

variable (V) in
/-- The values along a section commute with restriction. -/
theorem valuesAlong_res {U U' : Y.left.Opens} (h : U' ≤ U)
    (s : equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U) :
    valuesAlong hσ V U' (equivariantRes Y.hom P.proj.left P.schemeAct P.schemeAct_proj V h s) =
      (baseRes h).toLinearMap.rTensor V (valuesAlong hσ V U s) := by
  change (alongSection hσ U').toLinearMap.rTensor V
    ((totalRes Y.hom P.proj.left h).toLinearMap.rTensor V s.1) =
      (baseRes h).toLinearMap.rTensor V ((alongSection hσ U).toLinearMap.rTensor V s.1)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_comp]
  exact LinearMap.congr_fun (congrArg (LinearMap.rTensor V)
    (LinearMap.ext fun a => alongSection_totalRes hσ h a)) s.1

/-- Functions with values in the representation that agree on a cover are equal. -/
theorem base_eq_of_locally_eq {ι : Type*} {U : ι → Y.left.Opens} {U' : Y.left.Opens}
    (hU : ∀ i, U i ≤ U') (hcover : U' ≤ iSup U) {x y : overSections Y.hom U' ⊗[k] V}
    (h : ∀ i, (baseRes (hU i)).toLinearMap.rTensor V x =
      (baseRes (hU i)).toLinearMap.rTensor V y) : x = y := by
  classical
  let b := Module.finBasis k V
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext j
  refine Y.left.sheaf.eq_of_locally_eq' U U' (fun i => homOfLE (hU i)) hcover _ _ fun i => ?_
  have := congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z j) (h i)
  rw [coords_rTensor, coords_rTensor] at this
  exact (overMap_res (hU i) _).symm.trans (this.trans (overMap_res (hU i) _))

theorem baseRes_baseRes {U U' U'' : Y.left.Opens} (h : U' ≤ U) (h' : U'' ≤ U')
    (x : overSections Y.hom U ⊗[k] V) :
    (baseRes h').toLinearMap.rTensor V ((baseRes h).toLinearMap.rTensor V x) =
      (baseRes (h'.trans h)).toLinearMap.rTensor V x := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  exact LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext fun a =>
    (overMap_comp _ (Category.id_comp _) _ (Category.id_comp _) h h' a).trans
      (overMap_congr (Category.id_comp _) _ (Category.id_comp _) _ _ a))) x

variable (V) in
/-- **A section `σ` of a torsor trivialises its associated bundles**: `s ↦ s ∘ σ` is a bijection
of the sections over `U` with the functions on `U` with values in the representation. -/
theorem bijective_valuesAlong (U : Y.left.Opens) : Function.Bijective (valuesAlong hσ V U) := by
  let F : TopCat.Sheaf Ab.{u} Y.left.toTopCat :=
    ⟨equivariantPresheaf Y.hom P.proj.left P.schemeAct P.schemeAct_proj V,
      equivariantPresheaf_isSheaf Y.hom P.proj.left P.schemeAct P.schemeAct_proj V⟩
  choose W e hW he using P.exists_spanning V
  let W' (y : U) : Y.left.Opens := W y ⊓ U
  have hcover : U ≤ iSup W' := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hW y, hy⟩
  have hle : ∀ y, W' y ≤ U := fun y => inf_le_right
  have hloc : ∀ y (U' : Y.left.Opens), U' ≤ W' y → Function.Bijective (valuesAlong hσ V U') :=
    fun y U' h => ((he y).res (h.trans inf_le_left)).bijective_valuesAlong hσ
  have hinj : Function.Injective (valuesAlong hσ V U) := fun s t hst =>
    F.eq_of_locally_eq' W' U (fun y => homOfLE (hle y)) hcover s t fun y =>
      (hloc y _ le_rfl).1 ((valuesAlong_res hσ V (hle y) s).trans
        ((congrArg _ hst).trans (valuesAlong_res hσ V (hle y) t).symm))
  refine ⟨hinj, fun x => ?_⟩
  choose s hs using fun y => (hloc y _ le_rfl).2 ((baseRes (hle y)).toLinearMap.rTensor V x)
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' W' U (fun y => homOfLE (hle y)) hcover s
    fun y y' => (hloc y (W' y ⊓ W' y') inf_le_left).1 <|
      ((valuesAlong_res hσ V inf_le_left (s y)).trans
        ((congrArg _ (hs y)).trans (baseRes_baseRes (hle y) inf_le_left x))).trans
      ((valuesAlong_res hσ V inf_le_right (s y')).trans
        ((congrArg _ (hs y')).trans (baseRes_baseRes (hle y') inf_le_right x))).symm
  refine ⟨t, base_eq_of_locally_eq hle hcover fun y => ?_⟩
  exact (valuesAlong_res hσ V (hle y) t).symm.trans ((congrArg _ (ht y)).trans (hs y))

end AlgebraicGeometry.SchemeTorsor
