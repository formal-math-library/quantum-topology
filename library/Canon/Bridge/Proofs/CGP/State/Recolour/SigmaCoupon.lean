import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Bridge.Proofs.CGP.SlicedValue
import Canon.Bridge.Proofs.CGP.State.Recolour.Sigma
import Canon.CGP.Pants
import Canon.Other.Proofs.TQFT.NonSemisimple.LineFusion

/-!
# The coupon of the pants after recolouring

A coupon joining two lines of one-dimensional modules, recoloured, joins the same lines of the
images of the modules `σ^k` by the product of the coordinates. So does the image of the coupon of
the pants.

## Main definitions

* `CGP.imageLabel`: two lines of images of `σ^k` joined by the product of the coordinates.

## Main results

* `CGP.mapLabel_lineFusionLabel`: recoloured coupons of lines are of this kind.
* `CGP.boxLabel_pantsCoupon`: so is the image of the coupon of the pants.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2
open scoped TensorProduct
open Canon (TangleEnd CouponLabel CouponColour endsObject endObject)
open Canon.UnrolledWeightModule (lineModule lineEnds lineEndsIso lineFusionLabel lineModuleZeroIso
  lineModuleTensorIso linearMap hom_ext_linearMap)

namespace CGP

variable {r : ℕ} [r.AtLeastTwo]

attribute [local instance] Bridge.weightRibbon

variable (r) in
/-- A line of upward ends coloured by the images of modules `σ^k`. -/
def imageLine (s : List ℤ) : List (TangleEnd (Canon.UnrolledWeightModule r)) :=
  s.map fun k ↦ (Bridge.toOtherObj (sigmaModule r k), true)

variable (r) in
/-- The indices of such a line. -/
def lineIndices (s : List ℤ) : List ℤ := s.map (Bridge.sigmaIndex r)

/-- The product of the coordinates of a line of images. -/
def imageLineIso : ∀ s : List ℤ,
    endsObject id (imageLine r s) ≅ lineModule r (lineIndices r s).sum
  | [] => lineModuleZeroIso.symm
  | k :: s => (Bridge.sigmaLineIso k ⊗ᵢ imageLineIso s) ≪≫
      lineModuleTensorIso (Bridge.sigmaIndex r k) (lineIndices r s).sum ≪≫
      eqToIso (congrArg (lineModule r) List.sum_cons.symm)

variable (r) in
/-- Two lines of images with the same sum, joined by the products of the coordinates. -/
def imageLabel (s t : List ℤ) (h : (lineIndices r s).sum = (lineIndices r t).sum) :
    CouponLabel (Canon.UnrolledWeightModule r) (CouponColour (Canon.UnrolledWeightModule r)) :=
  ⟨imageLine r s, imageLine r t,
    (imageLineIso s).hom ≫ eqToHom (congrArg (lineModule r) h) ≫ (imageLineIso t).inv⟩

/-- A recoloured line of indices is the line of images. -/
theorem map_lineEnds (s : List ℤ) :
    (lineEnds r (lineIndices r s)).map (Prod.map (sigmaRecolouring r).colour id) =
      imageLine r s := by
  simp only [lineEnds, lineIndices, imageLine, List.map_map]
  exact List.map_congr_left fun k _ ↦ Prod.ext (sigmaRecolouring_colour_lineModule k) rfl

private theorem cons_square {C : Type*} [Category C] [MonoidalCategory C]
    {A A' A'' B B' B'' W Z : C} (u : A ⟶ A') (v : B ⟶ B') (hA : A' = A'') (hB : B' = B'')
    (h : A' ⊗ B' = A'' ⊗ B'') (p : A'' ⟶ A) (q : B'' ⟶ W) (w : B ⟶ W) (m : A ⊗ W ⟶ Z)
    (hu : u ≫ eqToHom hA ≫ p = 𝟙 A) (hv : v ≫ eqToHom hB ≫ q = w) :
    (u ⊗ₘ v) ≫ eqToHom h ≫ (p ⊗ₘ q) ≫ m = A ◁ w ≫ m := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp] at hu hv ⊢
  rw [tensorHom_comp_tensorHom_assoc, hu, hv, id_tensorHom]

/-- Through the recolouring the products of the coordinates correspond. -/
theorem endsIso_hom_imageLineIso : ∀ s : List ℤ,
    ((sigmaRecolouring r).endsIso (lineEnds r (lineIndices r s))).hom ≫
        eqToHom (congrArg (endsObject id) (map_lineEnds s)) ≫ (imageLineIso s).hom =
      (lineEndsIso r (lineIndices r s)).hom := by
  intro s
  induction s with
  | nil =>
    refine (Category.id_comp _).trans ?_
    exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)
  | cons k s ih =>
    refine cons_square (A := lineModule r (Bridge.sigmaIndex r k))
      ((sigmaRecolouring r).iso (lineModule r (Bridge.sigmaIndex r k))).hom
      ((sigmaRecolouring r).endsIso (lineEnds r (lineIndices r s))).hom
      (sigmaRecolouring_colour_lineModule k) (congrArg (endsObject id) (map_lineEnds s)) _
      (Bridge.sigmaLineIso k).hom (imageLineIso s).hom _ _ ?_ ih
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) (sigmaRecolouring_iso_periodicity k)).trans (Iso.inv_hom_id _)

private theorem label_congr {s t s' t' : List (TangleEnd (Canon.UnrolledWeightModule r))}
    (hs : s = s') (ht : t = t') {f : CouponColour (Canon.UnrolledWeightModule r) s t}
    {f' : CouponColour (Canon.UnrolledWeightModule r) s' t'}
    (hf : f ≫ eqToHom (congrArg (endsObject id) ht) =
      eqToHom (congrArg (endsObject id) hs) ≫ f') :
    (⟨s, t, f⟩ : CouponLabel (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r))) = ⟨s', t', f'⟩ := by
  subst hs ht
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  rw [hf]

/-- **A recoloured coupon of lines joins the lines of images by the products of the
coordinates.** -/
theorem mapLabel_lineFusionLabel (s t : List ℤ)
    (h : (lineIndices r s).sum = (lineIndices r t).sum) :
    (lineFusionLabel r (lineIndices r s) (lineIndices r t) h).mapLabel
        (Coupon' := CouponColour (Canon.UnrolledWeightModule r)) (sigmaRecolouring r).colour
        ((sigmaRecolouring r).coupon
          (lineFusionLabel r (lineIndices r s) (lineIndices r t) h).box) =
      imageLabel r s t h := by
  refine label_congr (map_lineEnds s) (map_lineEnds t) ?_
  show (((sigmaRecolouring r).endsIso (lineEnds r (lineIndices r s))).inv ≫
      ((lineEndsIso r (lineIndices r s)).hom ≫ eqToHom _ ≫ (lineEndsIso r (lineIndices r t)).inv) ≫
        ((sigmaRecolouring r).endsIso (lineEnds r (lineIndices r t))).hom) ≫ _ =
    eqToHom _ ≫ (imageLineIso s).hom ≫ eqToHom _ ≫ (imageLineIso t).inv
  rw [← endsIso_hom_imageLineIso s]
  rw [← cancel_mono (imageLineIso t).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
    endsIso_hom_imageLineIso t]

variable (r) in
/-- A line of upward ends coloured by modules `σ^k`. -/
def sigmaLine (s : List ℤ) : List (TangleEnd (WeightModuleB r)) :=
  s.map fun k ↦ (sigmaModule r k, true)

omit [r.AtLeastTwo] in
/-- The indices of the lines of the pants have the same sum. -/
theorem sum_lineIndices_pants (k l j : ℤ) (h : j = k + l) :
    (lineIndices r ([k, l].filter (· ≠ 0))).sum = (lineIndices r ([j].filter (· ≠ 0))).sum := by
  subst h
  have hf : ∀ s : List ℤ, (lineIndices r (s.filter (· ≠ 0))).sum = (lineIndices r s).sum := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      by_cases ha : a = 0
      · simp_all [lineIndices, Bridge.sigmaIndex_zero]
      · simp_all [lineIndices]
  rw [hf, hf]
  simp [lineIndices, Bridge.sigmaIndex_add]

private theorem mk_conj {s t : List ℤ} (h : (lineIndices r s).sum = (lineIndices r t).sum)
    {f : endsObject id (imageLine r s) ⟶ endsObject id (imageLine r t)}
    (hf : f ≫ (imageLineIso t).hom =
      (imageLineIso s).hom ≫ eqToHom (congrArg (lineModule r) h)) :
    (⟨imageLine r s, imageLine r t, f⟩ : CouponLabel (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r))) = imageLabel r s t h := by
  rw [← Iso.eq_comp_inv, Category.assoc] at hf
  subst hf
  rfl

/-- The ends of a line of images. -/
private theorem map_sigmaLine (s : List ℤ) :
    (sigmaLine r s).map (Prod.map (Bridge.toOtherModule r).obj id) = imageLine r s :=
  List.map_map.trans rfl

private theorem tensor_ext₂ {M N P Q : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [AddCommMonoid Q] [Module ℂ M] [Module ℂ N] [Module ℂ P] [Module ℂ Q]
    {f g : M ⊗[ℂ] (N ⊗[ℂ] P) →ₗ[ℂ] Q}
    (h : ∀ v w c, f (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c)) = g (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c))) : f = g :=
  TensorProduct.ext' fun v z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb]
    | tmul w c => exact h v w c

private theorem line_ext {k l : ℤ} {Z : Canon.UnrolledWeightModule r}
    {f g : endsObject id (imageLine r [k, l]) ⟶ Z}
    (h : ∀ (v : Fin 1 → ℂ) (w : Fin 1 → ℂ) (c : ℂ),
      linearMap f (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c)) = linearMap g (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c))) : f = g :=
  hom_ext_linearMap (tensor_ext₂ h)

private theorem comp_cast_apply {A : Canon.UnrolledWeightModule r} {a b : ℤ}
    (g : A ⟶ lineModule r a) (h : a = b) (x : A.obj) :
    (linearMap (g ≫ eqToHom (congrArg (lineModule r) h)) x : ℂ) = linearMap g x := by
  subst h
  exact congrArg (fun u ↦ linearMap u x) (Category.comp_id g)

private theorem scalar_eq (v w : Fin 1 → ℂ) (c : ℂ) :
    ((c • w) 0 • v) 0 = v 0 * (w 0 * c) := by
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem pair_value (k l : ℤ) (v w : Fin 1 → ℂ) (c : ℂ) :
    (linearMap (imageLineIso (r := r) [k, l]).hom (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c)) : ℂ) = v 0 * (w 0 * c) :=
  rfl

private theorem fused_value (k l j : ℤ) (h : j = k + l) (v w : Fin 1 → ℂ) (c : ℂ) :
    (linearMap ((Bridge.transfer r).translateCoupon
        ((RibbonGraphB.endsTensorIso (sigmaLine r [k, l])).inv ≫ eqToHom rfl ≫
          (WeightModuleB.sigmaTensorIso k l j h).hom ≫ eqToHom rfl ≫
            (RibbonGraphB.endsTensorIso (sigmaLine r [j])).hom) ≫ (imageLineIso [j]).hom)
      (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c)) : ℂ) = ((c • w) 0 • v) 0 * 1 := rfl

private theorem killed_value (k l j : ℤ) (h : j = k + l) (hj : j = 0) (v w : Fin 1 → ℂ) (c : ℂ) :
    (linearMap ((Bridge.transfer r).translateCoupon
        ((RibbonGraphB.endsTensorIso (sigmaLine r [k, l])).inv ≫ eqToHom rfl ≫
          ((WeightModuleB.sigmaTensorIso k l j h).hom ≫ (WeightModuleB.sigmaUnitIso j hj).inv) ≫
            eqToHom rfl ≫ (RibbonGraphB.endsTensorIso (sigmaLine r [])).hom) ≫
        (imageLineIso []).hom)
      (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c)) : ℂ) = ((c • w) 0 • v) 0 := rfl

private theorem fused_square (k l j : ℤ) (h : j = k + l)
    (hs : (lineIndices r [k, l]).sum = (lineIndices r [j]).sum) :
    (Bridge.transfer r).translateCoupon
        ((RibbonGraphB.endsTensorIso (sigmaLine r [k, l])).inv ≫ eqToHom rfl ≫
          (WeightModuleB.sigmaTensorIso k l j h).hom ≫ eqToHom rfl ≫
            (RibbonGraphB.endsTensorIso (sigmaLine r [j])).hom) ≫ (imageLineIso [j]).hom =
      (imageLineIso [k, l]).hom ≫ eqToHom (congrArg (lineModule r) hs) := by
  refine line_ext fun v w c ↦ ?_
  have e1 := fused_value (r := r) k l j h v w c
  have e2 := comp_cast_apply (imageLineIso (r := r) [k, l]).hom hs (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c))
  have e3 := pair_value (r := r) k l v w c
  exact (e1.trans ((mul_one _).trans (scalar_eq v w c))).trans (e2.trans e3).symm

private theorem killed_square (k l j : ℤ) (h : j = k + l) (hj : j = 0)
    (hs : (lineIndices r [k, l]).sum = (lineIndices r []).sum) :
    (Bridge.transfer r).translateCoupon
        ((RibbonGraphB.endsTensorIso (sigmaLine r [k, l])).inv ≫ eqToHom rfl ≫
          ((WeightModuleB.sigmaTensorIso k l j h).hom ≫ (WeightModuleB.sigmaUnitIso j hj).inv) ≫
            eqToHom rfl ≫ (RibbonGraphB.endsTensorIso (sigmaLine r [])).hom) ≫
        (imageLineIso []).hom =
      (imageLineIso [k, l]).hom ≫ eqToHom (congrArg (lineModule r) hs) := by
  refine line_ext fun v w c ↦ ?_
  have e1 := killed_value (r := r) k l j h hj v w c
  have e2 := comp_cast_apply (imageLineIso (r := r) [k, l]).hom hs (v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] c))
  have e3 := pair_value (r := r) k l v w c
  exact (e1.trans (scalar_eq v w c)).trans (e2.trans e3).symm

private theorem label_identity (s : List ℤ) :
    (Bridge.transfer r).boxLabel (sigmaLine r s) (sigmaLine r s) rfl rfl (𝟙 _) =
      imageLabel r s s rfl := by
  refine label_congr (map_sigmaLine s) (map_sigmaLine s) ?_
  simp [Bridge.RibbonTransfer.translateCoupon, Bridge.RibbonTransfer.mapCoupon]

private theorem label_fused (k l j : ℤ) (h : j = k + l)
    (hs : (lineIndices r [k, l]).sum = (lineIndices r [j]).sum) :
    (Bridge.transfer r).boxLabel (sigmaLine r [k, l]) (sigmaLine r [j]) rfl rfl
        (WeightModuleB.sigmaTensorIso k l j h).hom = imageLabel r [k, l] [j] hs :=
  mk_conj (s := [k, l]) (t := [j]) hs (fused_square k l j h hs)

private theorem label_killed (k l j : ℤ) (h : j = k + l) (hj : j = 0)
    (hs : (lineIndices r [k, l]).sum = (lineIndices r []).sum) :
    (Bridge.transfer r).boxLabel (sigmaLine r [k, l]) (sigmaLine r []) rfl rfl
        ((WeightModuleB.sigmaTensorIso k l j h).hom ≫ (WeightModuleB.sigmaUnitIso j hj).inv) =
      imageLabel r [k, l] [] hs :=
  mk_conj (s := [k, l]) (t := []) hs (killed_square k l j h hj hs)

/-- **The image of the coupon of the pants joins the lines of images by the products of the
coordinates.** -/
theorem boxLabel_pantsCoupon (k l j : ℤ) (h : j = k + l) {X Y : WeightModuleB r} {f : X ⟶ Y}
    (hX : X = RibbonGraphB.tensorList
      ((sigmaLine r ([k, l].filter (· ≠ 0))).map (endObject id)))
    (hY : Y = RibbonGraphB.tensorList ((sigmaLine r ([j].filter (· ≠ 0))).map (endObject id)))
    (hf : Arrow.mk f = pantsCoupon k l j h) :
    (Bridge.transfer r).boxLabel (sigmaLine r ([k, l].filter (· ≠ 0)))
        (sigmaLine r ([j].filter (· ≠ 0))) hX hY f =
      imageLabel r ([k, l].filter (· ≠ 0)) ([j].filter (· ≠ 0))
        (sum_lineIndices_pants k l j h) := by
  have key : ∀ (s t : List ℤ) (hs : (lineIndices r s).sum = (lineIndices r t).sum)
      (f' : RibbonGraphB.tensorList ((sigmaLine r s).map (endObject id)) ⟶
        RibbonGraphB.tensorList ((sigmaLine r t).map (endObject id))),
      [k, l].filter (· ≠ 0) = s → [j].filter (· ≠ 0) = t →
      Arrow.mk f' = pantsCoupon k l j h →
      (Bridge.transfer r).boxLabel (sigmaLine r s) (sigmaLine r t) rfl rfl f' =
        imageLabel r s t hs →
      (Bridge.transfer r).boxLabel (sigmaLine r ([k, l].filter (· ≠ 0)))
          (sigmaLine r ([j].filter (· ≠ 0))) hX hY f =
        imageLabel r ([k, l].filter (· ≠ 0)) ([j].filter (· ≠ 0))
          (sum_lineIndices_pants k l j h) := by
    rintro s t hs f' rfl rfl hf' e
    exact (Bridge.RibbonTransfer.boxLabel_eq _ rfl rfl (hf.trans hf'.symm)).trans e
  by_cases hk : k = 0
  · obtain rfl : j = l := h.trans (by rw [hk, zero_add])
    by_cases hl : j = 0
    · refine key [] [] rfl (𝟙 _) (by simp [hk, hl]) (by simp [hl])
        (by simp [pantsCoupon, hk, hl]; rfl) (label_identity [])
    · refine key [j] [j] rfl (𝟙 _) (by simp [hk, hl]) (by simp [hl])
        (by simp [pantsCoupon, hk, hl]; rfl) (label_identity [j])
  by_cases hl : l = 0
  · obtain rfl : j = k := h.trans (by rw [hl, add_zero])
    refine key [j] [j] rfl (𝟙 _) (by simp [hk, hl]) (by simp [hk])
      (by simp [pantsCoupon, hk, hl]; rfl) (label_identity [j])
  by_cases hj : j = 0
  · have hs : (lineIndices r [k, l]).sum = (lineIndices r []).sum := by
      simp [lineIndices, ← Bridge.sigmaIndex_add, ← h, hj, Bridge.sigmaIndex_zero]
    refine key [k, l] [] hs ((WeightModuleB.sigmaTensorIso k l j h).hom ≫
      (WeightModuleB.sigmaUnitIso j hj).inv) (by simp [hk, hl]) (by simp [hj])
      (by simp [pantsCoupon, hk, hl, hj]; rfl) (label_killed k l j h hj hs)
  have hs : (lineIndices r [k, l]).sum = (lineIndices r [j]).sum := by
    simp [lineIndices, h, Bridge.sigmaIndex_add]
  refine key [k, l] [j] hs (WeightModuleB.sigmaTensorIso k l j h).hom (by simp [hk, hl])
    (by simp [hj]) (by simp [pantsCoupon, hk, hl, hj]; rfl) (label_fused k l j h hs)

end CGP

end
