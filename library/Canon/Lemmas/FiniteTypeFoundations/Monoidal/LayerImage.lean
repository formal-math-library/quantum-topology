import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.Tangle.Components
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.XShear

/-!
# Images of framed tangles under maps that keep horizontal planes

A map `(x, y, z) ↦ (χ (x, z), y, k z)` that increases in `x` and in `z` carries a framed tangle
into another box, the framing going along by the differential. Changes of parametrisation that
keep the numbers of the components and smooth families are respected.

## Main definitions and results

* `FiniteTypeFoundations.layerMap`: the map.
* `FiniteTypeFoundations.IsLayerEmbedding`: the conditions on `χ` and `k`.
* `FiniteTypeFoundations.IsLayerEmbedding.image`: the image of a framed tangle.
* `FiniteTypeFoundations.IsLayerEmbedding.isSmoothFamily_image`: smooth families go along.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set
open scoped ContDiff

variable {a c : ℕ}

/-- The map `(x, y, z) ↦ (χ (x, z), y, k z)`. -/
def layerMap (χ : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((TangleB.xShearMap χ p).1, p.2.1, k p.2.2)

/-- The differential of `layerMap χ k` at `p`, applied to `v`. -/
def layerVec (χ : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (p v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((TangleB.xShearVec χ p v).1, v.2.1, deriv k p.2.2 * v.2.2)

theorem layerVec_smul (χ : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (p v : ℝ × ℝ × ℝ) (r : ℝ) :
    layerVec χ k p (r • v) = r • layerVec χ k p v := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact (congrArg Prod.fst (TangleB.xShearVec_smul χ p v r) :)
  · show deriv k p.2.2 * (r * v.2.2) = r * (deriv k p.2.2 * v.2.2)
    ring

theorem layerVec_sub (χ : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (p v v' : ℝ × ℝ × ℝ) :
    layerVec χ k p (v - v') = layerVec χ k p v - layerVec χ k p v' := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact (congrArg Prod.fst (TangleB.xShearVec_sub χ p v v') :)
  · show deriv k p.2.2 * (v.2.2 - v'.2.2) = deriv k p.2.2 * v.2.2 - deriv k p.2.2 * v'.2.2
    ring

/-- The differential keeps the framing vector at the ends. -/
theorem layerVec_end (χ : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    layerVec χ k p (0, -1, 0) = (0, -1, 0) := by
  refine Prod.ext ?_ (Prod.ext rfl (mul_zero _))
  exact (congrArg Prod.fst (TangleB.xShearVec_zero_neg_one_zero χ p) :)

/-- A curve composed with the map. -/
theorem hasDerivAt_layerMap {χ : ℝ × ℝ → ℝ} {k : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hk : ContDiff ℝ ∞ k) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    HasDerivAt (fun s => layerMap χ k (γ s)) (layerVec χ k (γ t) (deriv γ t)) t := by
  have h := TangleB.hasDerivAt_xShearMap hχ ((hγ.differentiable (by simp)) t).hasDerivAt
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h22 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h21 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  exact h1.prodMk (h21.prodMk
    (((hk.differentiable (by simp)) _).hasDerivAt.comp t h22))

theorem deriv_layerMap {χ : ℝ × ℝ → ℝ} {k : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hk : ContDiff ℝ ∞ k)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun s => layerMap χ k (γ s)) t = layerVec χ k (γ t) (deriv γ t) :=
  (hasDerivAt_layerMap hχ hk hγ t).deriv

/-- Families of maps and of smooth curves. -/
theorem contDiff_layerMap_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → ℝ × ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2)
    (hK : ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 q.2) {ρ : E → ℝ} {γ : E → ℝ × ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun q => layerMap (X (ρ q)) (K (ρ q)) (γ q) :=
  (hX.comp (hρ.prodMk (hγ.fst.prodMk hγ.snd.snd))).prodMk
    (hγ.snd.fst.prodMk (hK.comp (hρ.prodMk hγ.snd.snd)))

/-- Families of differentials and of smooth fields. -/
theorem contDiff_layerVec_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → ℝ × ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2)
    (hK : ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 q.2) {ρ : E → ℝ} {γ ν : E → ℝ × ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ fun q => layerVec (X (ρ q)) (K (ρ q)) (γ q) (ν q) := by
  have e : ∀ s z, deriv (K s) z = fderiv ℝ (fun q : ℝ × ℝ => K q.1 q.2) (s, z) (0, 1) := by
    intro s z
    have h1 : HasDerivAt (fun z : ℝ => (s, z)) ((0 : ℝ), (1 : ℝ)) z :=
      (hasDerivAt_const z s).prodMk (hasDerivAt_id z)
    exact (((hK.differentiable (by simp)) (s, z)).hasFDerivAt.comp_hasDerivAt z h1).deriv
  have h3 : ContDiff ℝ ∞ fun q => deriv (K (ρ q)) (γ q).2.2 * (ν q).2.2 := by
    simp only [e]
    exact (((hK.fderiv_right (by simp)).comp (hρ.prodMk hγ.snd.snd)).clm_apply
      contDiff_const).mul hν.snd.snd
  exact (TangleB.contDiff_xShearVec_family hX hρ hγ hν).fst.prodMk (hν.snd.fst.prodMk h3)

/-- The conditions under which `layerMap χ k` carries a tangle into the box of width `w` and
height `h`. -/
structure IsLayerEmbedding (T : TangleB a c) (χ : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (w h : ℝ) : Prop where
  /-- The new box has positive width. -/
  width_pos : 0 < w
  /-- Smoothness. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The map increases along each level of the old box. -/
  deriv_pos : ∀ x, ∀ z ∈ Icc 0 T.height, 0 < deriv (fun t => χ (t, z)) x
  /-- The heights are moved by an increasing diffeomorphism. -/
  diffeo : TangleB.IsIncrDiffeo k
  /-- The bottom stays. -/
  map_zero : k 0 = 0
  /-- The top goes to the top. -/
  map_height : k T.height = h
  /-- The points of the tangle land inside the new box. -/
  mem : ∀ p ∈ T.carrier, χ (p.1, p.2.2) ∈ Ioo 0 w

namespace IsLayerEmbedding

variable {T U : FramedTangleB a c} {χ : ℝ × ℝ → ℝ} {k : ℝ → ℝ} {w h : ℝ}
  (H : IsLayerEmbedding T.toTangleB χ k w h)
include H

theorem height_pos : 0 < h := by
  rw [← H.map_height, ← H.map_zero]
  exact H.diffeo.strictMono T.height_pos

theorem snd_snd_mem {z : ℝ} (hz : z ∈ Ioo 0 T.height) : k z ∈ Ioo 0 h := by
  constructor
  · rw [← H.map_zero]; exact H.diffeo.strictMono hz.1
  · rw [← H.map_height]; exact H.diffeo.strictMono hz.2

theorem eq_of_layerMap_eq {p q : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc 0 T.height)
    (e : layerMap χ k p = layerMap χ k q) : p = q := by
  have e1 : χ (p.1, p.2.2) = χ (q.1, q.2.2) := congrArg Prod.fst e
  have e2 : p.2.1 = q.2.1 := (congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) e :)
  have e3 : p.2.2 = q.2.2 :=
    H.diffeo.strictMono.injective (congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) e)
  rw [← e3] at e1
  exact Prod.ext
    ((strictMono_of_deriv_pos fun x => H.deriv_pos x _ hp).injective e1) (Prod.ext e2 e3)

theorem eq_zero_of_layerVec_eq_zero {p v : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc 0 T.height)
    (e : layerVec χ k p v = 0) : v = 0 := by
  have e1 : fderiv ℝ χ (p.1, p.2.2) (v.1, v.2.2) = 0 := congrArg Prod.fst e
  have e2 : v.2.1 = 0 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) e
  have e3 : deriv k p.2.2 * v.2.2 = 0 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) e
  have e4 : v.2.2 = 0 := (mul_eq_zero.1 e3).resolve_left (H.diffeo.deriv_pos _).ne'
  rw [e4, TangleB.fderiv_apply_fst_zero H.contDiff, mul_eq_zero] at e1
  exact Prod.ext (e1.resolve_right (H.deriv_pos _ _ hp).ne') (Prod.ext e2 e4)

theorem contDiff_comp {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => layerMap χ k (γ t) :=
  contDiff_layerMap_family (X := fun _ => χ) (K := fun _ => k) (H.contDiff.comp contDiff_snd)
    (H.diffeo.contDiff.comp contDiff_snd) (contDiff_const (c := (0 : ℝ))) hγ

theorem contDiff_comp_vec {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ fun t => layerVec χ k (γ t) (ν t) :=
  contDiff_layerVec_family (X := fun _ => χ) (K := fun _ => k) (H.contDiff.comp contDiff_snd)
    (H.diffeo.contDiff.comp contDiff_snd) (contDiff_const (c := (0 : ℝ))) hγ hν

theorem deriv_ne_zero {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (ht : (γ t).2.2 ∈ Icc 0 T.height) (hd : deriv γ t ≠ 0) :
    deriv (fun s => layerMap χ k (γ s)) t ≠ 0 := by
  rw [deriv_layerMap H.contDiff H.diffeo.contDiff hγ]
  exact fun e => hd (H.eq_zero_of_layerVec_eq_zero ht e)

theorem not_tangent {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (ht : (γ t).2.2 ∈ Icc 0 T.height) (hn : ∀ r : ℝ, ν t ≠ r • deriv γ t) (r : ℝ) :
    layerVec χ k (γ t) (ν t) ≠ r • deriv (fun s => layerMap χ k (γ s)) t := by
  intro e
  rw [deriv_layerMap H.contDiff H.diffeo.contDiff hγ, ← layerVec_smul] at e
  refine hn r (sub_eq_zero.1 (H.eq_zero_of_layerVec_eq_zero ht ?_))
  rw [layerVec_sub, e, sub_self]

theorem mem_openBox {p : ℝ × ℝ × ℝ} (hc : p ∈ T.carrier)
    (hp : p ∈ TangleB.openBox T.width T.height) : layerMap χ k p ∈ TangleB.openBox w h := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hp
  exact ⟨(H.mem p hc).1, (H.mem p hc).2, h3, h4, (H.snd_snd_mem ⟨h5, h6⟩).1,
    (H.snd_snd_mem ⟨h5, h6⟩).2⟩

theorem mem_endLines {p : ℝ × ℝ × ℝ} (hc : p ∈ T.carrier)
    (hp : p ∈ TangleB.endLines T.width T.height) : layerMap χ k p ∈ TangleB.endLines w h := by
  obtain ⟨-, -, h3, h4⟩ := hp
  exact ⟨(H.mem p hc).1, (H.mem p hc).2, h3,
    h4.imp (fun e => show k p.2.2 = 0 by rw [e, H.map_zero])
      fun e => show k p.2.2 = h by rw [e, H.map_height]⟩

/-- The image of the framed tangle. -/
def image : FramedTangleB a c where
  width := w
  height := h
  width_pos := H.width_pos
  height_pos := H.height_pos
  arc i t := layerMap χ k (T.arc i t)
  circle j t := layerMap χ k (T.circle j t)
  arc_contDiff i := H.contDiff_comp (T.arc_contDiff i)
  circle_contDiff j := H.contDiff_comp (T.circle_contDiff j)
  circle_periodic j t := congrArg (layerMap χ k) (T.circle_periodic j t)
  arc_deriv_ne_zero i t ht := H.deriv_ne_zero (T.arc_contDiff i) (T.arc_snd_snd_mem_Icc i ht)
    (T.arc_deriv_ne_zero i t ht)
  circle_deriv_ne_zero j t := H.deriv_ne_zero (T.circle_contDiff j)
    (T.snd_snd_mem_Icc_of_mem_carrier (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)))
    (T.circle_deriv_ne_zero j t)
  arc_injective i i' t ht t' ht' e :=
    T.arc_injective i i' t ht t' ht' (H.eq_of_layerMap_eq (T.arc_snd_snd_mem_Icc i ht) e)
  circle_injective j j' t ht t' ht' e := T.circle_injective j j' t ht t' ht'
    (H.eq_of_layerMap_eq (T.snd_snd_mem_Icc_of_mem_carrier (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))) e)
  arc_ne_circle i j t ht t' e :=
    T.arc_ne_circle i j t ht t' (H.eq_of_layerMap_eq (T.arc_snd_snd_mem_Icc i ht) e)
  arc_mem_openBox i t ht :=
    H.mem_openBox (Or.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩))
      (T.arc_mem_openBox i t ht)
  circle_mem_openBox j t :=
    H.mem_openBox (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)) (T.circle_mem_openBox j t)
  arc_zero_mem i := H.mem_endLines
    (Or.inl (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩)) (T.arc_zero_mem i)
  arc_one_mem i := H.mem_endLines
    (Or.inl (mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩)) (T.arc_one_mem i)
  arcFrame i t := layerVec χ k (T.arc i t) (T.arcFrame i t)
  circleFrame j t := layerVec χ k (T.circle j t) (T.circleFrame j t)
  arcFrame_not_tangent i t ht r := H.not_tangent (T.arc_contDiff i) (T.arc_snd_snd_mem_Icc i ht)
    (T.arcFrame_not_tangent i t ht) r
  arcFrame_zero i := by rw [T.arcFrame_zero, layerVec_end]
  arcFrame_one i := by rw [T.arcFrame_one, layerVec_end]
  arcFrame_contDiff i := H.contDiff_comp_vec (T.arc_contDiff i) (T.arcFrame_contDiff i)
  circleFrame_not_tangent j t r := H.not_tangent (T.circle_contDiff j)
    (T.snd_snd_mem_Icc_of_mem_carrier (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)))
    (T.circleFrame_not_tangent j t) r
  circleFrame_periodic j t := congrArg₂ (layerVec χ k) (T.circle_periodic j t)
    (T.circleFrame_periodic j t)
  circleFrame_contDiff j := H.contDiff_comp_vec (T.circle_contDiff j) (T.circleFrame_contDiff j)

/-- The image of a blackboard framing is one. -/
theorem isBlackboard_image (hT : T.IsBlackboard) : H.image.IsBlackboard :=
  ⟨fun i t ht => by
      show layerVec χ k (T.arc i t) (T.arcFrame i t) = _
      rw [hT.1 i t ht, layerVec_end],
    fun j t => by
      show layerVec χ k (T.circle j t) (T.circleFrame j t) = _
      rw [hT.2 j t, layerVec_end]⟩

/-- The image respects changes of parametrisation that keep the numbers. -/
theorem isNumberedReparam_image {H' : IsLayerEmbedding U.toTangleB χ k w h}
    (hTU : IsNumberedReparam T U) : IsNumberedReparam H.image H'.image := by
  obtain ⟨φ, ψ, ⟨-, -, hφ, hψ⟩, hA, hC⟩ := hTU
  refine ⟨φ, ψ, ⟨rfl, rfl, fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1, fun t ht => ?_⟩,
    fun j => ⟨(hψ j).1, (hψ j).2.1, fun t => ?_⟩⟩, fun i t ht => ?_, fun j t => ?_⟩
  · exact congrArg (layerMap χ k) ((hφ i).2.2.2 t ht)
  · exact congrArg (layerMap χ k) ((hψ j).2.2 t)
  · exact congrArg₂ (layerVec χ k) ((hφ i).2.2.2 t ht) (hA i t ht)
  · exact congrArg₂ (layerVec χ k) ((hψ j).2.2 t) (hC j t)

end IsLayerEmbedding

/-- Smooth families go along smooth families of maps. -/
theorem IsLayerEmbedding.isSmoothFamily_image {F : ℝ → FramedTangleB a c} {X : ℝ → ℝ × ℝ → ℝ}
    {K : ℝ → ℝ → ℝ} {w h : ℝ} (hF : FramedTangleB.IsSmoothFamily F)
    (hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => X q.1 q.2)
    (hK : ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 q.2)
    (H : ∀ s, IsLayerEmbedding (F s).toTangleB (X s) (K s) w h) :
    FramedTangleB.IsSmoothFamily fun s => (H s).image :=
  ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
      (fun i => contDiff_layerMap_family hX hK contDiff_fst (hF.1.contDiff_arc i))
      fun j => contDiff_layerMap_family hX hK contDiff_fst (hF.1.contDiff_circle j),
    fun i => contDiff_layerVec_family hX hK contDiff_fst (hF.1.contDiff_arc i) (hF.2.1 i),
    fun j => contDiff_layerVec_family hX hK contDiff_fst (hF.1.contDiff_circle j) (hF.2.2 j)⟩

end FiniteTypeFoundations
