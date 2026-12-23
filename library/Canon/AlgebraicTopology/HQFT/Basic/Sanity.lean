import Canon.AlgebraicTopology.HQFT.Basic
import Canon.Lemmas.FurtherTheory.HQFT.MappingCylinder
import Canon.Lemmas.HQFT.AsphericalCylinder
import Canon.Lemmas.HQFT.CirclePush
import Canon.Lemmas.HQFT.ClosedHomotopy
import Canon.Lemmas.HQFT.Cover.Deck
import Canon.Lemmas.HQFT.Loop.Independence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for disjoint unions, cylinders, isotopies, morphisms and pullbacks of HQFTs

The models are the circle `ℝ/ℤ` and the annulus `ℝ/ℤ × [0, 1]` of `Canon.Lemmas.HQFT.CircleModels`,
with maps to the line `(ℝ, 0)` and to the unit circle `(S¹, 1)`, the scalar HQFTs `S(c)`, all
of whose modules are the ground ring, and, for the underlying TQFT, the theory of the double cover
of the circle of `Canon.Lemmas.HQFT.Cover.Double`, whose modules depend on the characteristic map,
with its endomorphism given by the deck transformation (`Canon.Lemmas.HQFT.Cover.Deck`).
-/

noncomputable section

namespace HQFT.BasicSanity

universe u v w

open scoped Manifold ContDiff TensorProduct
open Set CategoryTheory HQFT.Model Canon.Models.Annulus Bordism.HQFTBridge

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-! ### Isotopies of X-homeomorphisms -/

/-- A smooth function of a real variable that maps `[0, 1]` into itself gives a smooth change of
the parameter of an isotopy. -/
theorem contMDiff_reparam {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun t : Icc (0 : ℝ) 1 => (⟨φ t, h t t.2⟩ : Icc (0 : ℝ) 1) :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨(hφ.continuous.comp continuous_subtype_val).subtype_mk _,
      hφ.contMDiff.comp contMDiff_subtypeVal_Icc⟩

/-- A smooth isotopy through X-homeomorphisms is an isotopy. -/
theorem isotopic_of_contMDiff {M N : XManifold.{u} X x n} {f g : M.XHomeomorph N}
    (F : M.M × Icc (0 : ℝ) 1 → N.M) (hs : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) ∞ F)
    (h0 : ∀ m, F (m, 0) = f.toDiffeomorph m) (h1 : ∀ m, F (m, 1) = g.toDiffeomorph m)
    (hF : ∀ t, ∃ h : M.XHomeomorph N, ∀ m, h.toDiffeomorph m = F (m, t)) : f.Isotopic g :=
  ⟨F, hs.continuous, h0, h1, hF⟩

/-- Every X-homeomorphism is isotopic to itself, by the constant isotopy. -/
theorem isotopic_refl {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) : f.Isotopic f :=
  ⟨fun p => f.toDiffeomorph p.1, f.toDiffeomorph.continuous.comp continuous_fst,
    fun _ => rfl, fun _ => rfl, fun _ => ⟨f, fun _ => rfl⟩⟩

/-- Isotopy is symmetric: run the isotopy backwards. -/
theorem isotopic_symm {M N : XManifold.{u} X x n} {f g : M.XHomeomorph N} (h : f.Isotopic g) :
    g.Isotopic f := by
  obtain ⟨F, hs, h0, h1, hF⟩ := h
  refine ⟨fun p => F (p.1, unitInterval.symm p.2),
    hs.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)),
    fun m => ?_, fun m => ?_,
    fun t => (hF (unitInterval.symm t)).imp fun _ hk m => hk m⟩
  · show F (m, unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact h1 m
  · show F (m, unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    exact h0 m

/-- Isotopy is transitive: run the first isotopy on `[0, 1/3]` and the second on `[2/3, 1]`,
each with a smooth change of parameter that is constant near the ends. -/
theorem isotopic_trans {M N : XManifold.{u} X x n} {f g h : M.XHomeomorph N} (hfg : f.Isotopic g)
    (hgh : g.Isotopic h) : f.Isotopic h := by
  obtain ⟨F, hFs, hF0, hF1, hF⟩ := hfg
  obtain ⟨G, hGs, hG0, hG1, hG⟩ := hgh
  have hmem : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let a : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => ⟨Real.smoothTransition (3 * t), hmem _⟩
  let b : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => ⟨Real.smoothTransition (3 * t - 2), hmem _⟩
  have ha : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ a := contMDiff_reparam
    (φ := fun t : ℝ => Real.smoothTransition (3 * t))
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)) fun t _ => hmem _
  have hb : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ b := contMDiff_reparam
    (φ := fun t : ℝ => Real.smoothTransition (3 * t - 2))
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    fun t _ => hmem _
  have ha1 : ∀ t : Icc (0 : ℝ) 1, 1 / 3 ≤ (t : ℝ) → a t = 1 := fun t ht =>
    Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
  have hb0 : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ 2 / 3 → b t = 0 := fun t ht =>
    Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
  refine ⟨fun p => if (p.2 : ℝ) ≤ 1 / 2 then F (p.1, a p.2) else G (p.1, b p.2),
    continuous_iff_continuousAt.2 fun p => ?_,
    fun m => ?_, fun m => ?_, fun t => ?_⟩
  · have hc : Continuous fun q : M.M × Icc (0 : ℝ) 1 => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    rcases lt_or_ge (p.2 : ℝ) (2 / 3) with hp | hp
    · refine (hFs.comp (continuous_fst.prodMk (ha.continuous.comp continuous_snd))).continuousAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage hc).mem_nhds hp] with q (hq : (q.2 : ℝ) < 2 / 3)
      show (if (q.2 : ℝ) ≤ 1 / 2 then _ else _) = F (q.1, a q.2)
      split_ifs with hq'
      · rfl
      · rw [hb0 _ hq.le, ha1 _ (by linarith), hG0, hF1]
    · refine (hGs.comp (continuous_fst.prodMk (hb.continuous.comp continuous_snd))).continuousAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds
        (show (1 / 3 : ℝ) < p.2 by linarith)] with q (hq : (1 / 3 : ℝ) < q.2)
      show (if (q.2 : ℝ) ≤ 1 / 2 then _ else _) = G (q.1, b q.2)
      split_ifs with hq'
      · rw [hb0 _ (by linarith), ha1 _ hq.le, hG0, hF1]
      · rfl
  · show (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then F (m, a 0) else G (m, b 0)) = _
    rw [if_pos (by norm_num), show a 0 = 0 from
      Subtype.ext (Real.smoothTransition.zero_of_nonpos (by simp))]
    exact hF0 m
  · show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then F (m, a 1) else G (m, b 1)) = _
    rw [if_neg (by norm_num), show b 1 = 1 from
      Subtype.ext (Real.smoothTransition.one_of_one_le (by norm_num))]
    exact hG1 m
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact (hF (a t)).imp fun k hk m => (hk m).trans (if_pos ht).symm
    · exact (hG (b t)).imp fun k hk m => (hk m).trans (if_neg ht).symm

/-- Isotopic X-homeomorphisms agree at the base points: the base point of a component cannot
move during an isotopy through X-homeomorphisms. -/
theorem isotopic_apply_basepoint {M N : XManifold.{u} X x n} {f g : M.XHomeomorph N}
    (h : f.Isotopic g) {p : M.M} (hp : p ∈ M.basepoints) :
    f.toDiffeomorph p = g.toDiffeomorph p := by
  obtain ⟨F, hs, h0, h1, hF⟩ := h
  have hγ : Continuous fun t : unitInterval => F (p, t) :=
    hs.comp (continuous_const.prodMk continuous_id)
  have hb : ∀ t, F (p, t) ∈ N.basepoints := fun t => by
    obtain ⟨k, hk⟩ := hF t
    rw [← hk p, ← k.image_basepoints]
    exact mem_image_of_mem _ hp
  have hc : ∀ t, F (p, t) ∈ connectedComponent (F (p, 0)) := fun t =>
    (isPreconnected_range hγ).subset_connectedComponent (mem_range_self 0) (mem_range_self t)
  rw [← h0 p, ← h1 p]
  exact (N.existsUnique_basepoint (F (p, 0))).unique ⟨hb 0, mem_connectedComponent⟩ ⟨hb 1, hc 1⟩

/-- The exchange of two circles is not isotopic to the identity: it moves the base points. -/
theorem not_isotopic_idX_swapX :
    ¬ (idX (twoCirclesX zeroMap zeroMap (zeroMap_apply 0) (zeroMap_apply 0))).Isotopic
      (swapX zeroMap zeroMap (zeroMap_apply 0) (zeroMap_apply 0)) :=
  fun h =>
    Sum.inl_ne_inr (isotopic_apply_basepoint h (p := Sum.inl 0) (Or.inl rfl))

/-- Two different X-homeomorphisms of the circle are isotopic: the identity and the map
`θ ↦ θ + sin(2πθ)/(4π)`, which fixes the base point and moves the point `1/4`, through the maps
`θ ↦ θ + t sin(2πθ)/(4π)`. -/
theorem isotopic_idX_pushX :
    (idX (circleX zeroMap (zeroMap_apply 0))).Isotopic
        (pushX 1 zeroMap (zeroMap_apply 0) fun _ => rfl) ∧
      (idX (circleX zeroMap (zeroMap_apply 0))).toDiffeomorph ((1 / 4 : ℝ) : Circ) ≠
        (pushX 1 zeroMap (zeroMap_apply 0) fun _ => rfl).toDiffeomorph ((1 / 4 : ℝ) : Circ) :=
  ⟨⟨fun p => pushCirc p.2 p.1, contMDiff_pushCirc.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun m => pushCirc_zero_left m, fun _ => rfl,
    fun t => ⟨pushX t zeroMap (zeroMap_apply 0) fun _ => rfl, fun _ => rfl⟩⟩,
    fun h => pushCirc_one_quarter_ne h.symm⟩

/-- Every map `θ ↦ θ + t sin(2πθ)/(4π)` with `t` in `[0, 1]` is isotopic to the identity, through
the maps with parameter `ts`. -/
theorem isotopic_idX_pushX_stage (t : unitInterval) :
    (idX (circleX zeroMap (zeroMap_apply 0))).Isotopic
      (pushX t zeroMap (zeroMap_apply 0) fun _ => rfl) :=
  ⟨fun p => pushCirc (t * p.2 : unitInterval) p.1, contMDiff_pushCirc.continuous.comp
      (continuous_fst.prodMk ((continuous_const.mul continuous_id).comp
        (continuous_subtype_val.comp continuous_snd))),
    fun m : Circ => by
      show pushCirc ((t * 0 : unitInterval) : ℝ) m = m
      rw [mul_zero, Set.Icc.coe_zero, pushCirc_zero_left],
    fun m : Circ => by
      show pushCirc ((t * 1 : unitInterval) : ℝ) m = pushCirc t m
      rw [mul_one],
    fun s => ⟨pushX (t * s) zeroMap (zeroMap_apply 0) fun _ => rfl, fun _ => rfl⟩⟩

/-- The two point indiscrete space, a path connected target for which the characteristic map of a
circle can be the indicator of any set. -/
def TwoPoint : Type := Bool

instance : TopologicalSpace TwoPoint := ⊤

/-- The base point of the two point space. -/
def TwoPoint.base : TwoPoint := (false : Bool)

/-- The point of the two point space other than the base point. -/
def TwoPoint.other : TwoPoint := (true : Bool)

open scoped Classical in
/-- The indicator of a set of the circle, as a map to the two point indiscrete space. -/
def indicatorMap (S : Set Circ) : C(Circ, TwoPoint) :=
  ⟨fun θ => if θ ∈ S then TwoPoint.other else TwoPoint.base, continuous_top⟩

/-- The indicator of a set takes the other value exactly on the set. -/
theorem indicatorMap_eq_other {S : Set Circ} {θ : Circ} :
    indicatorMap S θ = TwoPoint.other ↔ θ ∈ S := by
  by_cases h : θ ∈ S
  · exact iff_of_true (if_pos h) h
  · exact iff_of_false (fun e => Bool.false_ne_true ((if_neg h).symm.trans e)) h

/-- The indicator of a set that does not contain the base point is the base point there. -/
theorem indicatorMap_zero {S : Set Circ} (h : (0 : Circ) ∉ S) :
    indicatorMap S 0 = TwoPoint.base :=
  if_neg h

/-- A map of the circle that preserves a set preserves its indicator. -/
theorem indicatorMap_apply_of_mem_iff {S : Set Circ} {f : Circ → Circ}
    (h : ∀ θ, f θ ∈ S ↔ θ ∈ S) (θ : Circ) : indicatorMap S (f θ) = indicatorMap S θ :=
  open scoped Classical in if_congr (h θ) rfl rfl

/-- Every map `pushCirc t` fixes the point `1/2` of the circle. -/
theorem pushCirc_half (t : ℝ) : pushCirc t ((1 / 2 : ℝ) : Circ) = ((1 / 2 : ℝ) : Circ) := by
  rw [pushCirc_coe, pushLift, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi,
    zero_div, mul_zero, add_zero]

/-- The base point is not the point `1/2`. -/
theorem zero_not_mem_singleton_half : (0 : Circ) ∉ ({((1 / 2 : ℝ) : Circ)} : Set Circ) := fun h => by
  have h' : ((1 / 2 : ℝ) : Circ) = 0 := h.symm
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by norm_num, by norm_num⟩] at h'
  norm_num at h'

/-- The maps `pushCirc t` preserve the indicator of the point `1/2`. -/
theorem indicatorMap_half_pushCirc (t : unitInterval) (θ : Circ) :
    indicatorMap {((1 / 2 : ℝ) : Circ)} (pushCirc t θ) =
      indicatorMap {((1 / 2 : ℝ) : Circ)} θ :=
  indicatorMap_apply_of_mem_iff (S := {((1 / 2 : ℝ) : Circ)}) (f := pushCirc t)
    (fun θ => ⟨fun h => (pushDiffeo t).injective (h.trans (pushCirc_half t).symm),
      fun h => (congrArg (pushCirc t) h).trans (pushCirc_half t)⟩) θ

/-- An isotopy with a non-constant characteristic map: the maps `θ ↦ θ + t sin(2πθ)/(4π)` preserve
the indicator of the point `1/2`, so they are stages of an isotopy of the X-circle that it
defines. -/
theorem isotopic_pushX_indicator_half :
    (idX (circleX (indicatorMap {((1 / 2 : ℝ) : Circ)})
        (indicatorMap_zero zero_not_mem_singleton_half))).Isotopic
      (pushX 1 _ (indicatorMap_zero zero_not_mem_singleton_half) (indicatorMap_half_pushCirc 1)) ∧
    ¬ ∀ θ, indicatorMap {((1 / 2 : ℝ) : Circ)} θ = TwoPoint.base :=
  ⟨⟨fun p => pushCirc p.2 p.1, contMDiff_pushCirc.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun m => pushCirc_zero_left m, fun _ => rfl,
    fun t => ⟨pushX t _ (indicatorMap_zero zero_not_mem_singleton_half)
      (indicatorMap_half_pushCirc t), fun _ => rfl⟩⟩,
    fun h => Bool.false_ne_true ((h _).symm.trans (indicatorMap_eq_other.2 rfl))⟩

/-- The orbit of the point `1/4` under the diffeomorphism `θ ↦ θ + sin(2πθ)/(4π)`. -/
def quarterOrbit : Set Circ :=
  Set.range fun k : ℤ => ((pushDiffeo 1).toEquiv ^ k) ((1 / 4 : ℝ) : Circ)

/-- The diffeomorphism maps the orbit onto itself. -/
theorem mem_quarterOrbit_iff (θ : Circ) : pushCirc 1 θ ∈ quarterOrbit ↔ θ ∈ quarterOrbit := by
  constructor <;> rintro ⟨k, hk⟩
  · refine ⟨k - 1, (pushDiffeo 1).injective ?_⟩
    show (pushDiffeo 1).toEquiv (((pushDiffeo 1).toEquiv ^ (k - 1)) _) = pushCirc 1 θ
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
    exact hk
  · refine ⟨k + 1, ?_⟩
    show ((pushDiffeo 1).toEquiv ^ (k + 1)) _ = pushCirc 1 θ
    rw [add_comm k 1, zpow_one_add, Equiv.Perm.mul_apply, ← hk]
    rfl

/-- The base point, being fixed, is not in the orbit. -/
theorem zero_not_mem_quarterOrbit : (0 : Circ) ∉ quarterOrbit := fun ⟨k, hk⟩ => by
  have h0 : ((pushDiffeo 1).toEquiv ^ k) 0 = 0 :=
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pushCirc_zero_right _) k
  have h : ((1 / 4 : ℝ) : Circ) = 0 := (Equiv.injective _) (hk.trans h0.symm)
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by norm_num, by norm_num⟩] at h
  norm_num at h

/-- An isotopy has to preserve the characteristic map at every stage: with the indicator of the
orbit of `1/4` as characteristic map, `θ ↦ θ + sin(2πθ)/(4π)` is an X-homeomorphism and is
isotopic to the identity through orientation preserving diffeomorphisms that fix the base point,
but not through X-homeomorphisms, as the point `1/4` would have to move inside the countable
orbit. -/
theorem not_isotopic_idX_pushX_indicator_orbit :
    ¬ (idX (circleX (indicatorMap quarterOrbit)
        (indicatorMap_zero zero_not_mem_quarterOrbit))).Isotopic
      (pushX 1 _ (indicatorMap_zero zero_not_mem_quarterOrbit)
        (indicatorMap_apply_of_mem_iff mem_quarterOrbit_iff)) := by
  rintro ⟨F, hs, h0, h1, hF⟩
  have hc : Continuous fun t : unitInterval => F (((1 / 4 : ℝ) : Circ), t) :=
    hs.comp (continuous_const.prodMk continuous_id)
  have hmem : ∀ t, (F (((1 / 4 : ℝ) : Circ), t) : Circ) ∈ quarterOrbit := fun t => by
    obtain ⟨k, hk⟩ := hF t
    exact hk _ ▸ indicatorMap_eq_other.1
      ((k.charMap_comp _).trans (indicatorMap_eq_other.2 ⟨0, rfl⟩))
  have hsub := (Set.countable_range _ : quarterOrbit.Countable).isTotallyDisconnected _
    (Set.range_subset_iff.2 hmem) (isPreconnected_range hc)
  exact pushCirc_one_quarter_ne
    (((h1 _).symm.trans (hsub (mem_range_self 1) (mem_range_self 0))).trans (h0 _))

/-- Isotopy through X-homeomorphisms is finer than isotopy through orientation preserving
diffeomorphisms that respect the base points: for some characteristic map of the circle,
`θ ↦ θ + sin(2πθ)/(4π)` is an X-homeomorphism that is not isotopic to the identity, though it is
joined to it by the maps `θ ↦ θ + t sin(2πθ)/(4π)`. -/
theorem exists_not_isotopic_idX_pushX :
    ∃ (X : Type) (_ : TopologicalSpace X) (x : X) (g : C(Circ, X)) (hg : g 0 = x)
      (h : ∀ θ, g (pushCirc (1 : unitInterval) θ) = g θ),
      ¬ (idX (circleX g hg)).Isotopic (pushX 1 g hg h) :=
  ⟨TwoPoint, inferInstance, TwoPoint.base, indicatorMap quarterOrbit,
    indicatorMap_zero zero_not_mem_quarterOrbit,
    indicatorMap_apply_of_mem_iff mem_quarterOrbit_iff, not_isotopic_idX_pushX_indicator_orbit⟩

/-! ### Disjoint unions of X-manifolds -/

/-- Two circles with characteristic map `G` are the disjoint union of the first circle and the
second, each with the restriction of `G`. -/
def circlesDisjointUnion (g₁ g₂ : C(Circ, X)) (G : C(Circ ⊕ Circ, X))
    (h₁ : ∀ p ∈ oddRowCircle.basepoints, g₁ p = x) (h₂ : ∀ p ∈ oddRowCircle.basepoints, g₂ p = x)
    (hG : ∀ p ∈ twoCircles.basepoints, G p = x) (k₁ : ∀ θ, G (Sum.inl θ) = g₁ θ)
    (k₂ : ∀ θ, G (Sum.inr θ) = g₂ θ) :
    XManifold.DisjointUnion (⟨oddRowCircle, g₁, h₁⟩ : XManifold.{0} X x 1)
      ⟨oddRowCircle, g₂, h₂⟩ ⟨twoCircles, G, hG⟩ where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := oddRowCircOrientation.isPreserving_inl _
  isPreserving_j := oddRowCircOrientation.isPreserving_inr _
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := twoCircles_basepoints
  charMap_i := k₁
  charMap_j := k₂

/-- The circle with map `g₁` and the circle with map `g₂` make up two circles with maps `g₁` and
`g₂`. -/
def circleDisjointUnionCircle (g₁ g₂ : C(Circ, X)) (h₁ : g₁ 0 = x) (h₂ : g₂ 0 = x) :
    (circleX g₁ h₁).DisjointUnion (circleX g₂ h₂) (twoCirclesX g₁ g₂ h₁ h₂) :=
  circlesDisjointUnion g₁ g₂ _ _ _ _ (fun _ => rfl) fun _ => rfl

/-- Every X-manifold is the disjoint union of itself and the empty X-manifold. -/
def disjointUnionEmpty (M : XManifold.{0} X x n) : M.DisjointUnion (emptyX X x n) M where
  i := id
  j := fun p => isEmptyElim p
  isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡 n) M.M ∞).isLocalDiffeomorph
  isLocalDiffeomorph_j := fun p => isEmptyElim p
  injective_i := Function.injective_id
  injective_j := fun p => isEmptyElim p
  isPreserving_i := M.orientation.isPreserving_id
  isPreserving_j := fun p => isEmptyElim p
  isCompl_range := by
    rw [range_id, range_eq_empty]
    exact isCompl_top_bot
  basepoints := by
    rw [image_id, show (emptyX X x n).basepoints = ∅ from rfl, image_empty, union_empty]
  charMap_i := fun _ => rfl
  charMap_j := fun p => isEmptyElim p

/-- The two pieces of a disjoint union can be exchanged. -/
def disjointUnionSymm {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    N.DisjointUnion M L where
  i := D.j
  j := D.i
  isLocalDiffeomorph_i := D.isLocalDiffeomorph_j
  isLocalDiffeomorph_j := D.isLocalDiffeomorph_i
  injective_i := D.injective_j
  injective_j := D.injective_i
  isPreserving_i := D.isPreserving_j
  isPreserving_j := D.isPreserving_i
  isCompl_range := D.isCompl_range.symm
  basepoints := by rw [D.basepoints, union_comm]
  charMap_i := D.charMap_j
  charMap_j := D.charMap_i

/-- When the second piece of a disjoint union is empty, the inclusion of the first piece is an
X-homeomorphism onto the union. -/
def xHomeomorphOfIsEmpty {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) [IsEmpty N.M] :
    M.XHomeomorph L where
  toDiffeomorph := D.isLocalDiffeomorph_i.diffeomorphOfBijective ⟨D.injective_i, fun l => by
    have hl : l ∈ range D.i ⊔ range D.j := by
      rw [D.isCompl_range.sup_eq_top]
      exact mem_univ l
    rcases hl with hl | ⟨m, -⟩
    · exact hl
    · exact isEmptyElim m⟩
  isPreserving := D.isPreserving_i
  image_basepoints := by
    rw [D.basepoints, Set.eq_empty_of_isEmpty N.basepoints, image_empty, union_empty]
    rfl
  charMap_comp := D.charMap_i

/-- The X-homeomorphism of a disjoint union with an empty second piece is the inclusion of the
first piece. -/
theorem xHomeomorphOfIsEmpty_apply {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    [IsEmpty N.M] (m : M.M) : (xHomeomorphOfIsEmpty D).toDiffeomorph m = D.i m :=
  rfl

/-- **Adding the empty X-manifold changes nothing**, not even the base points. -/
theorem nonempty_xHomeomorph_of_isEmpty {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    [IsEmpty N.M] : Nonempty (M.XHomeomorph L) := ⟨xHomeomorphOfIsEmpty D⟩

/-- The two inclusions of a disjoint union identify the points of `L` with those of `M` and those
of `N`. -/
theorem bijective_sumElim {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    Function.Bijective (Sum.elim D.i D.j) := by
  refine ⟨D.injective_i.sumElim D.injective_j fun a b h => ?_, fun l => ?_⟩
  · exact Set.disjoint_left.1 D.isCompl_range.disjoint ⟨a, rfl⟩ ⟨b, h.symm⟩
  · have hl : l ∈ range D.i ⊔ range D.j := by
      rw [D.isCompl_range.sup_eq_top]
      exact mem_univ l
    rcases hl with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨Sum.inl m, rfl⟩
    · exact ⟨Sum.inr m, rfl⟩

/-- A disjoint union of X-manifolds is determined by its two inclusions. -/
theorem disjointUnion_eq_of_inclusions_eq {M N L : XManifold.{u} X x n} {D D' : M.DisjointUnion N L}
    (hi : D.i = D'.i) (hj : D.j = D'.j) : D = D' := by
  cases D
  cases D'
  simp_all only

/-- The characteristic map of a disjoint union takes the values of the characteristic maps of the
two pieces, and no other. -/
theorem range_charMap {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    range L.charMap = range M.charMap ∪ range N.charMap := by
  ext y
  constructor
  · rintro ⟨l, rfl⟩
    obtain ⟨m | m, rfl⟩ := (bijective_sumElim D).2 l
    · exact Or.inl ⟨m, (D.charMap_i m).symm⟩
    · exact Or.inr ⟨m, (D.charMap_j m).symm⟩
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨D.i m, D.charMap_i m⟩
    · exact ⟨D.j m, D.charMap_j m⟩

/-- Two circles with constant maps to the line do not make up two circles one of which carries the
distance to its base point: that map takes the value `1 / 2`. -/
theorem isEmpty_disjointUnion_zeroMap_normMap :
    IsEmpty ((circleX zeroMap (zeroMap_apply 0)).DisjointUnion (circleX zeroMap (zeroMap_apply 0))
      (twoCirclesX zeroMap normMap (zeroMap_apply 0) normMap_zero)) := ⟨fun D => by
  rcases (range_charMap D).subset ⟨Sum.inr _, normMap_half⟩ with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : (0 : ℝ) = 1 / 2 := hm
    norm_num at h0
  · have h0 : (0 : ℝ) = 1 / 2 := hm
    norm_num at h0⟩

/-- A circle and two circles do not make up two circles: the three base points of the pieces would
be three different base points of the union, which has two. -/
theorem isEmpty_disjointUnion_circle_twoCircles :
    IsEmpty ((circleX zeroMap (zeroMap_apply 0)).DisjointUnion
      (twoCirclesX zeroMap zeroMap (zeroMap_apply 0) (zeroMap_apply 0))
      (twoCirclesX zeroMap zeroMap (zeroMap_apply 0) (zeroMap_apply 0))) := ⟨fun D => by
  have hmem : ∀ q : Circ ⊕ Circ, q ∈ D.i '' {(0 : Circ)} ∪
      D.j '' {Sum.inl (0 : Circ), Sum.inr (0 : Circ)} → q = Sum.inl 0 ∨ q = Sum.inr 0 :=
    fun q hq => by
      have h : q ∈
          (twoCirclesX zeroMap zeroMap (zeroMap_apply 0) (zeroMap_apply 0)).basepoints := by
        rw [D.basepoints]
        exact hq
      exact h
  have ha := hmem (D.i (0 : Circ)) (Or.inl ⟨(0 : Circ), rfl, rfl⟩)
  have hb := hmem (D.j (Sum.inl (0 : Circ))) (Or.inr ⟨_, Or.inl rfl, rfl⟩)
  have hc := hmem (D.j (Sum.inr (0 : Circ))) (Or.inr ⟨_, Or.inr rfl, rfl⟩)
  have hab : D.i (0 : Circ) ≠ D.j (Sum.inl (0 : Circ)) := fun h =>
    Set.disjoint_left.1 D.isCompl_range.disjoint ⟨_, rfl⟩ ⟨_, h.symm⟩
  have hac : D.i (0 : Circ) ≠ D.j (Sum.inr (0 : Circ)) := fun h =>
    Set.disjoint_left.1 D.isCompl_range.disjoint ⟨_, rfl⟩ ⟨_, h.symm⟩
  have hbc : D.j (Sum.inl (0 : Circ)) ≠ D.j (Sum.inr (0 : Circ)) := fun h =>
    Sum.inl_ne_inr (D.injective_j h)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    first
    | exact hab (ha.trans hb.symm)
    | exact hac (ha.trans hc.symm)
    | exact hbc (hb.trans hc.symm)⟩

/-- The circle with constant map to the unit circle and the circle with the reversed orientation
and the standard map to the unit circle do not make up two circles with these maps and their
standard orientations: the second inclusion would be the inclusion of the second circle, which
does not preserve the orientations. -/
theorem isEmpty_disjointUnion_circleBarX :
    IsEmpty ((circleX oneMap (oneMap_apply 0)).DisjointUnion (circleBarX windMap windMap_zero)
      (twoCirclesX oneMap windMap (oneMap_apply 0) windMap_zero)) := ⟨fun D => by
  have hcont : @Continuous Circ (Circ ⊕ Circ) _ _ D.j :=
    D.isLocalDiffeomorph_j.contMDiff.continuous
  have : PreconnectedSpace Circ := ⟨isPreconnected_univ_circ⟩
  have hhalf : (D.j ((((1 / 2 : ℝ) : ℝ) : Circ)) : Circ ⊕ Circ).isLeft = false := by
    have e := D.charMap_j ((((1 / 2 : ℝ) : ℝ) : Circ))
    generalize D.j ((((1 / 2 : ℝ) : ℝ) : Circ)) = q at e
    rcases q with θ | θ
    · exact absurd (windMap_injective (windMap_zero.trans e)).symm half_ne_zero
    · rfl
  have hj : ∀ θ : Circ, D.j θ = Sum.inr θ := fun θ => by
    have hl : (D.j θ : Circ ⊕ Circ).isLeft = false :=
      (isLeft_eq_of_continuous hcont θ _).trans hhalf
    have e := D.charMap_j θ
    generalize D.j θ = q at e hl
    rcases q with θ' | θ'
    · exact absurd hl (by simp)
    · exact congrArg Sum.inr (windMap_injective e)
  have h := D.isPreserving_j
  rw [show D.j = Sum.inr from funext hj] at h
  exact oddRowCircOrientation.not_isPreserving_reverse _
    (oddRowCircOrientation.isPreserving_inr oddRowCircOrientation) 0 h⟩

/-! ### Disjoint unions of X-cobordisms -/

/-- The annulus with map `F₁` and the annulus with map `F₂` make up two annuli with characteristic
map `G`, when `G` restricts to `F₁` and to `F₂`. -/
def annuliDisjointUnion (F₁ F₂ : C(Ann, X)) (G : C(Ann ⊕ Ann, X))
    (h₁ : ∀ p ∈ oddRowCircle.basepoints, F₁ (incl (endpt false) p) = x)
    (h₁' : ∀ p ∈ oddRowCircle.basepoints, F₁ (incl (endpt true) p) = x)
    (h₂ : ∀ p ∈ oddRowCircle.basepoints, F₂ (incl (endpt false) p) = x)
    (h₂' : ∀ p ∈ oddRowCircle.basepoints, F₂ (incl (endpt true) p) = x)
    (hG : ∀ p ∈ twoCircles.basepoints, G (incl2 false p) = x)
    (hG' : ∀ p ∈ twoCircles.basepoints, G (incl2 true p) = x)
    (k₁ : ∀ p, G (Sum.inl p) = F₁ p) (k₂ : ∀ p, G (Sum.inr p) = F₂ p) :
    XCobordism.DisjointUnion (⟨oddRowAnnulus, F₁, h₁, h₁'⟩ : XCobordism.{0} X x 1)
      ⟨oddRowAnnulus, F₂, h₂, h₂'⟩ ⟨twoAnnuli, G, hG, hG'⟩ where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i :=
    (isLocalDiffeomorph_inl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Sum.inl : Ann → Ann ⊕ Ann))
  isLocalDiffeomorph_j :=
    (isLocalDiffeomorph_inr : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Sum.inr : Ann → Ann ⊕ Ann))
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := oddRowAnnOrientation.isPreserving_inl _
  isPreserving_j := oddRowAnnOrientation.isPreserving_inr _
  isCompl_range := isCompl_range_inl_range_inr
  charMap_i := k₁
  charMap_j := k₂
  base₀ := circlesDisjointUnion _ _ _ _ _ _ (fun θ => k₁ (θ, 0)) fun θ => k₂ (θ, 0)
  base₁ := circlesDisjointUnion _ _ _ _ _ _ (fun θ => k₁ (θ, 1)) fun θ => k₂ (θ, 1)
  incl₀_i := fun _ => rfl
  incl₀_j := fun _ => rfl
  incl₁_i := fun _ => rfl
  incl₁_j := fun _ => rfl

/-- The annulus with map `F₁` and the annulus with map `F₂` make up two annuli with maps `F₁` and
`F₂`. -/
def annulusDisjointUnionAnnulus (F₁ F₂ : C(Ann, X)) (h₁ : F₁ (0, 0) = x) (h₁' : F₁ (0, 1) = x)
    (h₂ : F₂ (0, 0) = x) (h₂' : F₂ (0, 1) = x) :
    (annulusX F₁ h₁ h₁').DisjointUnion (annulusX F₂ h₂ h₂') (twoAnnuliX F₁ F₂ h₁ h₁' h₂ h₂') :=
  annuliDisjointUnion F₁ F₂ _ _ _ _ _ _ _ (fun _ => rfl) fun _ => rfl

/-- The two inclusions of a disjoint union of X-cobordisms identify the points of `W` with those
of `W₁` and those of `W₂`. -/
theorem bijective_sumElim_cobordism {W₁ W₂ W : XCobordism.{u} X x n} (D : W₁.DisjointUnion W₂ W) :
    Function.Bijective (Sum.elim D.i D.j) := by
  refine ⟨D.injective_i.sumElim D.injective_j fun a b h => ?_, fun l => ?_⟩
  · exact Set.disjoint_left.1 D.isCompl_range.disjoint ⟨a, rfl⟩ ⟨b, h.symm⟩
  · have hl : l ∈ range D.i ⊔ range D.j := by
      rw [D.isCompl_range.sup_eq_top]
      exact mem_univ l
    rcases hl with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨Sum.inl m, rfl⟩
    · exact ⟨Sum.inr m, rfl⟩

/-- A disjoint union of X-cobordisms is determined by its two inclusions: they restrict to the
inclusions of the incoming and of the outgoing bases. -/
theorem disjointUnion_cobordism_eq_of_inclusions_eq {W₁ W₂ W : XCobordism.{u} X x n}
    {D D' : W₁.DisjointUnion W₂ W} (hi : D.i = D'.i) (hj : D.j = D'.j) : D = D' := by
  have h₀ : D.base₀ = D'.base₀ := disjointUnion_eq_of_inclusions_eq
    (funext fun m => W.isClosedEmbedding₀.injective <|
      (D.incl₀_i m).symm.trans ((congrFun hi _).trans (D'.incl₀_i m)))
    (funext fun m => W.isClosedEmbedding₀.injective <|
      (D.incl₀_j m).symm.trans ((congrFun hj _).trans (D'.incl₀_j m)))
  have h₁ : D.base₁ = D'.base₁ := disjointUnion_eq_of_inclusions_eq
    (funext fun m => W.isClosedEmbedding₁.injective <|
      (D.incl₁_i m).symm.trans ((congrFun hi _).trans (D'.incl₁_i m)))
    (funext fun m => W.isClosedEmbedding₁.injective <|
      (D.incl₁_j m).symm.trans ((congrFun hj _).trans (D'.incl₁_j m)))
  cases D
  cases D'
  simp_all only

/-- The characteristic map of a disjoint union of X-cobordisms takes the values of the
characteristic maps of the two pieces, and no other. -/
theorem range_charMap_cobordism {W₁ W₂ W : XCobordism.{u} X x n} (D : W₁.DisjointUnion W₂ W) :
    range W.charMap = range W₁.charMap ∪ range W₂.charMap := by
  ext y
  constructor
  · rintro ⟨l, rfl⟩
    obtain ⟨m | m, rfl⟩ := (bijective_sumElim_cobordism D).2 l
    · exact Or.inl ⟨m, (D.charMap_i m).symm⟩
    · exact Or.inr ⟨m, (D.charMap_j m).symm⟩
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨D.i m, D.charMap_i m⟩
    · exact ⟨D.j m, D.charMap_j m⟩

/-- When the first piece of a disjoint union of X-cobordisms is empty, the union is the second piece
with its orientation and its characteristic map. -/
theorem exists_diffeomorph_of_isEmpty_left {W₁ W₂ W : XCobordism.{u} X x n}
    (D : W₁.DisjointUnion W₂ W) [IsEmpty W₁.W] :
    ∃ h : W₂.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W.W,
      W₂.orientation.IsPreserving W.orientation h ∧ ∀ w, W.charMap (h w) = W₂.charMap w :=
  ⟨D.isLocalDiffeomorph_j.diffeomorphOfBijective ⟨D.injective_j, fun w => by
    obtain ⟨v | v, h⟩ := (bijective_sumElim_cobordism D).2 w
    exacts [isEmptyElim v, ⟨v, h⟩]⟩, D.isPreserving_j, D.charMap_j⟩

/-- When the second piece of a disjoint union of X-cobordisms is empty, the union is the first piece
with its orientation and its characteristic map. -/
theorem exists_diffeomorph_of_isEmpty_right {W₁ W₂ W : XCobordism.{u} X x n}
    (D : W₁.DisjointUnion W₂ W) [IsEmpty W₂.W] :
    ∃ h : W₁.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W.W,
      W₁.orientation.IsPreserving W.orientation h ∧ ∀ w, W.charMap (h w) = W₁.charMap w :=
  ⟨D.isLocalDiffeomorph_i.diffeomorphOfBijective ⟨D.injective_i, fun w => by
    obtain ⟨v | v, h⟩ := (bijective_sumElim_cobordism D).2 w
    exacts [⟨v, h⟩, isEmptyElim v]⟩, D.isPreserving_i, D.charMap_i⟩

/-- Two annuli with constant maps to the line do not make up two annuli the second of which
carries a map that is not constant inside, although the maps agree on all the boundary circles. -/
theorem isEmpty_disjointUnion_zeroMapAnn_bumpMap :
    IsEmpty ((annulusX zeroMapAnn (zeroMapAnn_apply (0, 0)) (zeroMapAnn_apply (0, 1))).DisjointUnion
      (annulusX zeroMapAnn (zeroMapAnn_apply (0, 0)) (zeroMapAnn_apply (0, 1)))
      (twoAnnuliX zeroMapAnn bumpMap (zeroMapAnn_apply (0, 0)) (zeroMapAnn_apply (0, 1))
        (bumpMap_bot 0) (bumpMap_top 0))) := ⟨fun D => by
  rcases (range_charMap_cobordism D).subset ⟨Sum.inr _, bumpMap_mid 0⟩ with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : (0 : ℝ) = 1 / 4 := hm
    norm_num at h0
  · have h0 : (0 : ℝ) = 1 / 4 := hm
    norm_num at h0⟩

/-- The same with the first annulus: neither piece of a disjoint union may change its map. -/
theorem isEmpty_disjointUnion_bumpMap_zeroMapAnn :
    IsEmpty ((annulusX zeroMapAnn (zeroMapAnn_apply (0, 0)) (zeroMapAnn_apply (0, 1))).DisjointUnion
      (annulusX zeroMapAnn (zeroMapAnn_apply (0, 0)) (zeroMapAnn_apply (0, 1)))
      (twoAnnuliX bumpMap zeroMapAnn (bumpMap_bot 0) (bumpMap_top 0) (zeroMapAnn_apply (0, 0))
        (zeroMapAnn_apply (0, 1)))) := ⟨fun D => by
  rcases (range_charMap_cobordism D).subset ⟨Sum.inl _, bumpMap_mid 0⟩ with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : (0 : ℝ) = 1 / 4 := hm
    norm_num at h0
  · have h0 : (0 : ℝ) = 1 / 4 := hm
    norm_num at h0⟩

/-! ### Cylinders -/

/-- The annulus with map `F` is a cylinder over the circle with map `g`, when `F` is `g` on the two
boundary circles and is constant on the segment over the base point. -/
def annulusCylinder {g : C(Circ, X)} {hg : g 0 = x} {F : C(Ann, X)} {h₀ : F (0, 0) = x}
    {h₁ : F (0, 1) = x} (k₀ : ∀ θ, F (θ, 0) = g θ) (k₁ : ∀ θ, F (θ, 1) = g θ)
    (kb : ∀ t, F (0, t) = x) : (circleX g hg).Cylinder (annulusX F h₀ h₁) where
  toDiffeomorph := prdDiffeo
  base₀ := circleToBase₀ k₀
  base₁ := circleToBase₁ k₁
  zero := fun _ => rfl
  one := fun _ => rfl
  charMap_basepoint := fun p hp t => by
    rw [show p = (0 : Circ) from hp]
    exact kb t

/-- Two annuli with the maps `(θ, t) ↦ g₁ θ` and `(θ, t) ↦ g₂ θ` are a cylinder over two circles
with the maps `g₁` and `g₂`. -/
def twoAnnuliCylinder (g₁ g₂ : C(Circ, X)) (h₁ : g₁ 0 = x) (h₂ : g₂ 0 = x) :
    (twoCirclesX g₁ g₂ h₁ h₂).Cylinder (twoAnnuliX (prodMap g₁) (prodMap g₂) h₁ h₁ h₂ h₂) where
  toDiffeomorph := straightDiffeo
  base₀ := twoCirclesToBase₀ (fun _ => rfl) fun _ => rfl
  base₁ := twoCirclesToBase₁ (fun _ => rfl) fun _ => rfl
  zero := by rintro (θ | θ) <;> rfl
  one := by rintro (θ | θ) <;> rfl
  charMap_basepoint := by
    rintro p (rfl | rfl) t
    · exact h₁
    · exact h₂

/-- On the bottom of a cylinder over `M` the characteristic map is that of `M`. -/
theorem cylinder_charMap_zero {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n}
    (C : M.Cylinder W) (m : M.M) :
    W.charMap (C.toDiffeomorph (m, ⟨0, le_rfl, zero_le_one⟩)) = M.charMap m := by
  rw [C.zero]
  exact C.base₀.charMap_comp m

/-- On the top of a cylinder over `M` the characteristic map is that of `M`. -/
theorem cylinder_charMap_one {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n}
    (C : M.Cylinder W) (m : M.M) :
    W.charMap (C.toDiffeomorph (m, ⟨1, zero_le_one, le_rfl⟩)) = M.charMap m := by
  rw [C.one]
  exact C.base₁.charMap_comp m

/-- The characteristic map of a cylinder need not be constant: the annulus with the map
`(θ, t) ↦ ‖θ‖` is a cylinder over the circle with the map `θ ↦ ‖θ‖`. -/
theorem nonempty_cylinder_normMap :
    Nonempty ((circleX normMap normMap_zero).Cylinder
      (annulusX (prodMap normMap) normMap_zero normMap_zero)) :=
  ⟨annulusCylinder (fun _ => rfl) (fun _ => rfl) fun _ => normMap_zero⟩

/-- The annulus with the map `(θ, t) ↦ exp (2πit)` to the unit circle is not a cylinder over the
circle with constant map, although its map is constant on both boundary circles: the map would be
constant on the segment over the base point, which joins the two boundary circles. -/
theorem isEmpty_cylinder_annMap :
    IsEmpty ((circleX oneMap (oneMap_apply 0)).Cylinder
      (annulusX (annMap 0 1) (annMap_zero_one_bot 0) (annMap_zero_one_top 0))) := ⟨fun C => by
  have hγ : Continuous fun t : Icc (0 : ℝ) 1 =>
      (((C.toDiffeomorph ((0 : Circ), t) : Ann).2 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp
      (C.toDiffeomorph.continuous.comp (continuous_const.prodMk continuous_id)))
  have h01 : ∀ t : Icc (0 : ℝ) 1,
      (((C.toDiffeomorph ((0 : Circ), t) : Ann).2 : unitInterval) : ℝ) = 0 ∨
        (((C.toDiffeomorph ((0 : Circ), t) : Ann).2 : unitInterval) : ℝ) = 1 := fun t =>
    (annMap_zero_one_eq_one_iff _).1 (C.charMap_basepoint (0 : Circ) rfl t)
  have h0 : (((C.toDiffeomorph ((0 : Circ), ⟨0, le_rfl, zero_le_one⟩) : Ann).2 : unitInterval) : ℝ)
      = 0 :=
    (congrArg (fun p : Ann => ((p.2 : unitInterval) : ℝ)) (C.zero (0 : Circ))).trans rfl
  have h1 : (((C.toDiffeomorph ((0 : Circ), ⟨1, zero_le_one, le_rfl⟩) : Ann).2 : unitInterval) : ℝ)
      = 1 :=
    (congrArg (fun p : Ann => ((p.2 : unitInterval) : ℝ)) (C.one (0 : Circ))).trans rfl
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨t, ht⟩ := intermediate_value_univ (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
    ⟨1, zero_le_one, le_rfl⟩ hγ (show (1 / 2 : ℝ) ∈ Icc _ _ by rw [h0, h1]; norm_num)
  have ht' : (((C.toDiffeomorph ((0 : Circ), t) : Ann).2 : unitInterval) : ℝ) = 1 / 2 := ht
  rcases h01 t with h | h
  · rw [ht'] at h
    norm_num at h
  · rw [ht'] at h
    norm_num at h⟩

/-- Two annuli, the first with the map `(θ, t) ↦ t ‖θ‖` and the second with `(θ, t) ↦ (1 - t) ‖θ‖`,
are not a cylinder over two circles with the maps `0` and `‖θ‖`, although each base is
X-homeomorphic to these two circles: the bottom by the identity, the top by the exchange of the
two circles, and no product structure joins a circle to a circle of the other annulus. -/
theorem isEmpty_cylinder_rampMap :
    IsEmpty ((twoCirclesX zeroMap normMap (zeroMap_apply 0) normMap_zero).Cylinder
      (twoAnnuliX rampMap rampMap' (rampMap_left 0) (rampMap_left 1) (rampMap'_left 0)
        (rampMap'_left 1))) := ⟨fun C => by
  have hγ : Continuous fun t : Icc (0 : ℝ) 1 =>
      (C.toDiffeomorph (Sum.inr (((1 / 2 : ℝ) : ℝ) : Circ), t) : Ann ⊕ Ann) :=
    C.toDiffeomorph.continuous.comp (continuous_const.prodMk continuous_id)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have key := ((congrArg Sum.isLeft (C.zero (Sum.inr (((1 / 2 : ℝ) : ℝ) : Circ)))).symm.trans
    (isLeft_eq_of_continuous hγ ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩)).trans
      (congrArg Sum.isLeft (C.one (Sum.inr (((1 / 2 : ℝ) : ℝ) : Circ))))
  have e₀ := C.base₀.charMap_comp (Sum.inr (((1 / 2 : ℝ) : ℝ) : Circ))
  have e₁ := C.base₁.charMap_comp (Sum.inr (((1 / 2 : ℝ) : ℝ) : Circ))
  generalize C.base₀.toDiffeomorph (Sum.inr (((1 / 2 : ℝ) : ℝ) : Circ)) = q₀ at e₀ key
  generalize C.base₁.toDiffeomorph (Sum.inr (((1 / 2 : ℝ) : ℝ) : Circ)) = q₁ at e₁ key
  rcases q₀ with θ | θ
  · have h' : rampMap (θ, 0) = normMap (((1 / 2 : ℝ) : ℝ) : Circ) := e₀
    rw [rampMap_bot, normMap_half] at h'
    norm_num at h'
  · rcases q₁ with θ' | θ'
    · exact Bool.false_ne_true key
    · have h' : rampMap' (θ', 1) = normMap (((1 / 2 : ℝ) : ℝ) : Circ) := e₁
      rw [rampMap'_top, normMap_half] at h'
      norm_num at h'⟩

/-- Over a space of type `K(G, 1)` the map of a cylinder is determined by the X-manifold: it is
homotopic, relative to the boundary, to the projection `p` to `M` followed by the map of `M`. Such
spaces are the targets of the primitive cohomological theories; over them the axiom for cylinders
with any map follows from that for these maps and from homotopy invariance. -/
theorem cylinder_charMap_homotopicRel {G : Type w} [Group G] (hX : IsEilenbergMacLaneOneB G X)
    {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n} (C : M.Cylinder W) (p : C(W.W, M.M))
    (hp : ∀ m t, p (C.toDiffeomorph (m, t)) = m) :
    W.charMap.HomotopicRel (M.charMap.comp p) ((𝓡∂ (n + 1)).boundary W.W) := by
  convert FurtherTheory.GraphHQFT.homotopicRel_boundary_of_cylinder hX C using 2
  ext w
  obtain ⟨q, rfl⟩ := C.toDiffeomorph.surjective w
  exact (hp q.1 q.2).trans (congrArg Prod.fst (C.toDiffeomorph.symm_apply_apply q)).symm

/-! ### Morphisms of HQFTs -/

variable (X x n) in
/-- The scalar HQFT `S(c)` of a unit `c` of `K`: every module is `K`, every `f_#` and every `τ(W)`
is the identity, `A_∅ ≅ K` is the multiplication by `c` and `A_{M ⊔ N} ≅ A_M ⊗ A_N` is the
standard `K ≅ K ⊗ K` divided by `c`. -/
def scalarHQFT (K : Type w) [CommRing K] (c : Kˣ) : HQFT.{0} X x n K where
  space _ := ModuleCat.of K K
  act _ := LinearEquiv.refl K K
  τ _ := LinearMap.id
  projective _ := inferInstanceAs (Module.Projective K K)
  finite _ := inferInstanceAs (Module.Finite K K)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso _ := (LinearEquiv.smulOfUnit c⁻¹).trans (TensorProduct.lid K K).symm
  tensorIso_natural _ _ _ _ _ _ _ := by
    ext
    simp only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, TensorProduct.map_id,
      LinearMap.id_comp]
  tensorIso_swap _ _ _ _ := by
    ext
    apply (TensorProduct.lid K K).injective
    simp [LinearEquiv.smulOfUnit, Units.smul_def]
  tensorIso_assoc _ _ _ _ _ _ _ := by
    ext
    apply ((TensorProduct.lid K (K ⊗[K] K)).trans (TensorProduct.lid K K)).injective
    simp [LinearEquiv.smulOfUnit, Units.smul_def]
  unitIso _ _ := LinearEquiv.smulOfUnit c
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, TensorProduct.map_tmul,
      LinearMap.id_coe, id_eq, TensorProduct.rid_tmul, smul_eq_mul, mul_one, LinearEquiv.refl_symm,
      LinearEquiv.refl_toLinearMap]
    show c • (c⁻¹ • (1 : K)) = 1
    rw [smul_smul, mul_inv_cancel, one_smul]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, TensorProduct.map_tmul,
      LinearMap.id_coe, id_eq, TensorProduct.lid_tmul, smul_eq_mul, LinearEquiv.refl_symm,
      LinearEquiv.refl_toLinearMap]
    show c • (1 : K) * c⁻¹ • (1 : K) = 1
    rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Units.mul_inv]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_comp]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy _ _ _ _ _ _ _ _ _ := rfl

/-- The theory is symmetric monoidal: an X-homeomorphism that exchanges the two pieces of
`L = M ⊔ M` acts on `A_M ⊗ A_M` by the flip. -/
theorem tensorIso_act_exchange {K : Type w} [CommRing K] (H : HQFT.{u} X x n K)
    {M L : XManifold.{u} X x n} (D : M.DisjointUnion M L) (h : L.XHomeomorph L)
    (hi : ∀ m, h.toDiffeomorph (D.i m) = D.j m) (hj : ∀ m, h.toDiffeomorph (D.j m) = D.i m)
    (e : M.XHomeomorph M) (he : ∀ m, e.toDiffeomorph m = m) (v : H.space L) :
    H.tensorIso D (H.act h v) = TensorProduct.comm K (H.space M) (H.space M) (H.tensorIso D v) := by
  have hnat : H.tensorIso (disjointUnionSymm D) (H.act h v) =
      TensorProduct.map (H.act e).toLinearMap (H.act e).toLinearMap (H.tensorIso D v) :=
    LinearMap.congr_fun (H.tensorIso_natural D (disjointUnionSymm D) e e h
      (fun m => (hi m).trans (congrArg D.j (he m).symm))
      fun m => (hj m).trans (congrArg D.i (he m).symm)) v
  have hswap : H.tensorIso (disjointUnionSymm D) (H.act h v) =
      TensorProduct.comm K (H.space M) (H.space M) (H.tensorIso D (H.act h v)) :=
    LinearMap.congr_fun (H.tensorIso_swap D (disjointUnionSymm D) (fun _ => rfl) fun _ => rfl)
      (H.act h v)
  have hid : H.act e = LinearEquiv.refl K (H.space M) := by
    have h2 := H.act_comp e e e fun m => by rw [he, he]
    exact LinearEquiv.ext fun w => (H.act e).injective (LinearEquiv.congr_fun h2 w).symm
  rw [hid, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply] at hnat
  rw [← hnat, hswap, ← LinearEquiv.symm_apply_eq, TensorProduct.comm_symm]

/-- Multiplication by `a / b` on every module is a morphism `S(a) → S(b)` of scalar HQFTs. -/
def scalarHom (K : Type w) [CommRing K] (a b : Kˣ) :
    Hom (scalarHQFT X x n K a) (scalarHQFT X x n K b) where
  app _ := ((a * b⁻¹ : Kˣ) : K) • (LinearMap.id : K →ₗ[K] K)
  app_act _ := rfl
  app_tensor _ := by
    refine LinearMap.ext_ring ((TensorProduct.lid K K).injective ?_)
    show (1 : K) • (b⁻¹ • (((a * b⁻¹ : Kˣ) : K) • (1 : K))) =
      (((a * b⁻¹ : Kˣ) : K) • (1 : K)) • (((a * b⁻¹ : Kˣ) : K) • (a⁻¹ • (1 : K)))
    simp only [Units.smul_def, smul_eq_mul, mul_one, one_mul, Units.val_mul]
    linear_combination (-(↑a * ↑b⁻¹ * ↑b⁻¹ : K)) * Units.mul_inv a
  app_unit _ _ := by
    refine LinearMap.ext_ring ?_
    show b • (((a * b⁻¹ : Kˣ) : K) • (1 : K)) = a • (1 : K)
    simp only [Units.smul_def, smul_eq_mul, mul_one, Units.val_mul]
    linear_combination (↑a : K) * Units.mul_inv b
  app_τ _ := rfl

/-- In every theory the identifications of `A_∅` with `K` and of `A_{∅ ⊔ ∅}` with `A_∅ ⊗ A_∅`
together give the multiplication `K ⊗ K ≅ K`: the vector of the empty manifold is idempotent
under disjoint union. -/
theorem lid_map_unitIso_tensorIso_emptyX {K : Type w} [CommRing K] (H : HQFT.{0} X x n K)
    (D : (emptyX X x n).DisjointUnion (emptyX X x n) (emptyX X x n))
    (v : H.space (emptyX X x n)) :
    TensorProduct.lid K K (TensorProduct.map (H.unitIso (emptyX X x n) inferInstance).toLinearMap
        (H.unitIso (emptyX X x n) inferInstance).toLinearMap
        (H.tensorIso D v)) =
      H.unitIso (emptyX X x n) inferInstance v := by
  set u := H.unitIso (emptyX X x n) inferInstance with hu
  have hid : H.act (idX (emptyX X x n)) = LinearEquiv.refl K _ := by
    refine LinearEquiv.ext fun w => ?_
    have h := LinearEquiv.congr_fun (H.act_comp (idX (emptyX X x n)) (idX (emptyX X x n))
      (idX (emptyX X x n)) fun _ => rfl) w
    exact (H.act (idX (emptyX X x n))).injective (by simpa using h.symm)
  have h := LinearMap.congr_fun (H.tensorIso_unit_right D
    inferInstance (idX (emptyX X x n)) fun m => isEmptyElim m) v
  rw [hid] at h
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply] at h
  conv_rhs => rw [← h]
  rw [← hu]
  generalize H.tensorIso D v = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a b => simp [mul_comm]

/-- The sum of two copies of the data of the scalar theory `S(1)` over `ℚ`, taken on every
X-manifold, is no HQFT: it gives the empty X-manifold a module of rank two. -/
theorem toData_ne_directSum_scalarHQFT (H : HQFT.{0} X x n ℚ) :
    H.toData ≠ Data.directSum (scalarHQFT X x n ℚ 1).toData (scalarHQFT X x n ℚ 1).toData := by
  intro h
  have h₁ : Module.finrank ℚ (H.space (emptyX X x n)) = 1 :=
    (H.unitIso (emptyX X x n) inferInstance).finrank_eq.trans (Module.finrank_self ℚ)
  have h₂ : Module.finrank ℚ (H.space (emptyX X x n)) = 2 := by
    rw [show H.space (emptyX X x n) = (Data.directSum (scalarHQFT X x n ℚ 1).toData
      (scalarHQFT X x n ℚ 1).toData).space (emptyX X x n) from
        congrFun (congrArg Data.space h) _]
    show Module.finrank ℚ (ℚ × ℚ) = 2
    simp
  omega

/-- In every theory the homomorphism of an annulus over a circle with constant map is bijective:
the annulus is a cylinder. In particular it is not zero when the module of the circle is not. -/
theorem bijective_τ_annulusX {K : Type w} [CommRing K] (H : HQFT.{0} ℝ 0 1 K) :
    Function.Bijective (H.τ (annulusX zeroMapAnn (zeroMapAnn_apply _) (zeroMapAnn_apply _))) := by
  let C : (circleX zeroMap (zeroMap_apply 0)).Cylinder
      (annulusX zeroMapAnn (zeroMapAnn_apply _) (zeroMapAnn_apply _)) :=
    annulusCylinder (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have h := H.τ_cylinder C
  have e : ⇑(H.τ (annulusX zeroMapAnn (zeroMapAnn_apply _) (zeroMapAnn_apply _))) =
      ⇑((H.act C.base₀).symm.trans (H.act C.base₁)) := funext fun v => by
    conv_lhs => rw [← (H.act C.base₀).apply_symm_apply v]
    exact LinearMap.congr_fun h ((H.act C.base₀).symm v)
  rw [e]
  exact LinearEquiv.bijective _

/-- Gluing: an annulus whose characteristic map is constant over the base point, a homotopy between
the loops of its two boundary circles, acts bijectively, though it need not be a cylinder: glued to
the annulus of the reversed homotopy it becomes one. -/
theorem bijective_τ_annulusX_of_homotopy {K : Type w} [CommRing K] (H : HQFT.{0} X x 1 K)
    (F : C(Ann, X)) (kb : ∀ t, F (0, t) = x) :
    Function.Bijective (H.τ (annulusX F (kb 0) (kb 1))) := by
  let F' : C(Ann, X) := F.comp ⟨fun p => (p.1, unitInterval.symm p.2), by fun_prop⟩
  have h₀ : ∀ θ, F' (θ, 0) = F (θ, 1) := fun θ => by simp [F']
  have h₁ : ∀ θ, F' (θ, 1) = F (θ, 0) := fun θ => by simp [F']
  let g₀ : C(Circ, X) := F.comp ⟨fun θ => (θ, 0), by fun_prop⟩
  let g₁ : C(Circ, X) := F.comp ⟨fun θ => (θ, 1), by fun_prop⟩
  exact ⟨(injective_surjective_τ_annulusX H (g₀ := g₀) (g₁ := g₁) (kb 0) F F' (fun _ => rfl)
      (fun _ => rfl) kb h₀ h₁ fun _ => kb _).1,
    (injective_surjective_τ_annulusX H (g₀ := g₁) (g₁ := g₀) (kb 1) F' F h₀ h₁ (fun _ => kb _)
      (fun _ => rfl) (fun _ => rfl) kb).2⟩

/-- The map `(θ, t) ↦ t` of the annulus to the circle `ℝ/ℤ`: both boundary circles go to `0`, and the
segment over the base point goes once around the target. -/
def heightAnn : C(Ann, Circ) := ⟨fun q => ((q.2 : ℝ) : Circ), by fun_prop⟩

/-- The bottom circle of the annulus goes to `0`. -/
theorem heightAnn_bot (θ : Circ) : heightAnn (θ, 0) = 0 :=
  AddCircle.coe_zero 1

/-- The top circle of the annulus goes to `0`. -/
theorem heightAnn_top (θ : Circ) : heightAnn (θ, 1) = 0 :=
  AddCircle.coe_period 1

/-- The homotopies of (1.2.8) are relative to the boundary: the annulus with the map `(θ, t) ↦ t` need
not act as the identity of the circle with constant map, though this map is homotopic to the constant
map, through maps that move the top circle. In the theory of the double cover it exchanges the two
lifts. -/
theorem exists_τ_heightAnn_ne :
    ∃ H : HQFT.{0} Circ 0 1 ℚ,
      H.τ (annulusX heightAnn (heightAnn_bot 0) (heightAnn_top 0)) ∘ₗ
          (H.act (circleToBase₀ (g := ContinuousMap.const Circ (0 : Circ)) (hg := rfl)
            heightAnn_bot)).toLinearMap ≠
        (H.act (circleToBase₁ (g := ContinuousMap.const Circ (0 : Circ)) (hg := rfl)
          heightAnn_top)).toLinearMap :=
  ⟨dblHQFT ℚ, τ_dblHQFT_heightMap_ne ℚ⟩

/-- The scalar of a closed X-cobordism in a theory: its homomorphism is an endomorphism of
`A_∅ = K`. -/
def closedScalar {K : Type w} [CommRing K] (H : HQFT.{0} X x n K) (W : XCobordism.{0} X x n)
    (h₀ : IsEmpty W.base₀.M) (h₁ : IsEmpty W.base₁.M) : K :=
  H.unitIso W.xBase₁ h₁ (H.τ W ((H.unitIso W.xBase₀ h₀).symm 1))

/-- The scalar of a closed X-cobordism depends only on the homotopy class of its characteristic
map. -/
theorem closedScalar_eq_of_homotopic {K : Type w} [CommRing K] (H : HQFT.{0} X x n K)
    {W : Cobordism.{0} n} (h₀ : IsEmpty W.base₀.M) (h₁ : IsEmpty W.base₁.M) {g g' : C(W.W, X)}
    (h : g.Homotopic g') :
    closedScalar H ⟨W, g, fun p => h₀.elim p, fun p => h₁.elim p⟩ h₀ h₁ =
      closedScalar H ⟨W, g', fun p => h₀.elim p, fun p => h₁.elim p⟩ h₀ h₁ :=
  unitIso_τ_eq_of_homotopic H h₀ h₁ h 1

/-- The morphisms `S(a) → S(b)` and `S(b) → S(a)` compose to the identity of `S(a)`. -/
theorem scalarHom_comp_scalarHom (K : Type w) [CommRing K] (a b : Kˣ) :
    CategoryStruct.comp (obj := HQFT.{0} X x n K) (scalarHom K a b) (scalarHom K b a) =
      𝟙 (scalarHQFT X x n K a) := by
  refine Hom.ext (funext fun M => LinearMap.ext_ring ?_)
  show ((b * a⁻¹ : Kˣ) : K) • (((a * b⁻¹ : Kˣ) : K) • (1 : K)) = 1
  rw [smul_eq_mul, smul_eq_mul, mul_one, ← Units.val_mul, mul_assoc, inv_mul_cancel_left,
    mul_inv_cancel, Units.val_one]

/-- The identity morphism of an HQFT is the identity on every module. -/
theorem id_app {K : Type w} [CommRing K] (H : HQFT.{u} X x n K) (M : XManifold.{u} X x n) :
    Hom.app (𝟙 H) M = LinearMap.id :=
  rfl

/-- Morphisms of HQFTs are composed module by module. -/
theorem comp_app {K : Type w} [CommRing K] {H H' H'' : HQFT.{u} X x n K} (ρ : H ⟶ H')
    (σ : H' ⟶ H'') (M : XManifold.{u} X x n) :
    Hom.app (ρ ≫ σ) M = Hom.app σ M ∘ₗ Hom.app ρ M :=
  rfl

/-- The scalar by which a morphism of scalar HQFTs acts on the module of `M`. -/
def homScalar {K : Type w} [CommRing K] {a b : Kˣ}
    (ρ : Hom (scalarHQFT X x n K a) (scalarHQFT X x n K b)) (M : XManifold.{0} X x n) : K :=
  ρ.app M (1 : K)

/-- The morphism `S(a) → S(b)` acts by `a / b` on every module. -/
theorem homScalar_scalarHom (K : Type w) [CommRing K] (a b : Kˣ) (M : XManifold.{0} X x n) :
    homScalar (scalarHom K a b) M = a * b⁻¹ := by
  show ((a * b⁻¹ : Kˣ) : K) • (1 : K) = a * b⁻¹
  rw [smul_eq_mul, mul_one, Units.val_mul]

/-- A morphism from `S(1)` to `S(2)` over the rationals is the multiplication by `1 / 2` on the
module of the empty X-manifold: it matches the two identifications `A_∅ ≅ K`, which differ by the
factor `2`. -/
theorem homScalar_emptyX
    (ρ : Hom (scalarHQFT ℝ 0 1 ℚ 1) (scalarHQFT ℝ 0 1 ℚ (Units.mk0 2 two_ne_zero))) :
    homScalar ρ (emptyX ℝ 0 1) = 1 / 2 := by
  have h : (2 : ℚ) * homScalar ρ (emptyX ℝ 0 1) = (1 : ℚ) * 1 :=
    LinearMap.congr_fun (ρ.app_unit (emptyX ℝ 0 1) inferInstance) (1 : ℚ)
  linarith

/-- The identity maps are not a morphism from `S(1)` to `S(2)`, although the two theories have the
same modules, the same `f_#` and the same `τ`. -/
theorem homScalar_emptyX_ne_one
    (ρ : Hom (scalarHQFT ℝ 0 1 ℚ 1) (scalarHQFT ℝ 0 1 ℚ (Units.mk0 2 two_ne_zero))) :
    homScalar ρ (emptyX ℝ 0 1) ≠ 1 := by
  rw [homScalar_emptyX ρ]
  norm_num

/-- An endomorphism of `S(1)` over the rationals acts by the same scalar on the two ends of the
annulus with the map `(θ, t) ↦ t ‖θ‖`, a circle with constant map and a circle with the map
`θ ↦ ‖θ‖`: it commutes with `τ` of the annulus, which is the identity. -/
theorem homScalar_rampMap (ρ : Hom (scalarHQFT ℝ 0 1 ℚ 1) (scalarHQFT ℝ 0 1 ℚ 1)) :
    homScalar ρ (annulusX rampMap (rampMap_left 0) (rampMap_left 1)).xBase₁ =
      homScalar ρ (annulusX rampMap (rampMap_left 0) (rampMap_left 1)).xBase₀ :=
  LinearMap.congr_fun (ρ.app_τ (annulusX rampMap (rampMap_left 0) (rampMap_left 1))) (1 : ℚ)

/-- An endomorphism of the scalar theory `S(1)` is multiplicative: on a disjoint union it acts by
the product of the scalars by which it acts on the two pieces. -/
theorem homScalar_disjointUnion {K : Type w} [CommRing K]
    (ρ : Hom (scalarHQFT X x n K 1) (scalarHQFT X x n K 1)) {M N L : XManifold.{0} X x n}
    (D : M.DisjointUnion N L) : homScalar ρ L = homScalar ρ M * homScalar ρ N := by
  have h := congrArg (TensorProduct.lid K K) (LinearMap.congr_fun (ρ.app_tensor D) (1 : K))
  change (1 : K) • ((1 : Kˣ)⁻¹ • homScalar ρ L) =
    homScalar ρ M • (show K from ρ.app N ((1 : Kˣ)⁻¹ • (1 : K))) at h
  rwa [inv_one, one_smul, one_smul, one_smul, smul_eq_mul] at h

/-- Two morphisms that agree on `M` agree on every X-manifold that is X-homeomorphic to `M`. -/
theorem app_eq_of_xHomeomorph {K : Type w} [CommRing K] {H H' : HQFT.{u} X x n K} (ρ σ : H ⟶ H')
    {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) (h : Hom.app ρ M = Hom.app σ M) :
    Hom.app ρ N = Hom.app σ N := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (H.act f).surjective v
  exact (LinearMap.congr_fun (Hom.app_act ρ f) w).trans
    ((congrArg (H'.act f) (LinearMap.congr_fun h w)).trans
      (LinearMap.congr_fun (Hom.app_act σ f) w).symm)

/-- An X-homeomorphism that moves no point acts as the identity. -/
theorem act_eq_refl {K : Type w} [CommRing K] (H : HQFT.{u} X x n K) {M : XManifold.{u} X x n}
    (e : M.XHomeomorph M) (he : ∀ m, e.toDiffeomorph m = m) : H.act e = LinearEquiv.refl K _ :=
  LinearEquiv.ext fun v => (H.act e).injective
    (LinearEquiv.congr_fun (H.act_comp e e e fun m => by rw [he, he]) v).symm

/-- Maps on the modules of X-surfaces that commute with every `τ(W)` commute with every `f_#` as
well: `f_#` is `τ` of the mapping cylinder of `f`. So the law of a morphism on X-homeomorphisms
follows from the one on X-cobordisms. -/
theorem comp_act_of_comp_τ {K : Type w} [CommRing K] {H H' : HQFT.{0} X x 2 K}
    (ρ : ∀ M, H.space M →ₗ[K] H'.space M)
    (hρ : ∀ W, ρ W.xBase₁ ∘ₗ H.τ W = H'.τ W ∘ₗ ρ W.xBase₀) {M N : XManifold.{0} X x 2}
    (f : M.XHomeomorph N) :
    ρ N ∘ₗ (H.act f).toLinearMap = (H'.act f).toLinearMap ∘ₗ ρ M := by
  let C := FurtherTheory.mappingCylinderData f
  let e := FurtherTheory.mappingCylinderEnd f
  have hτ : ∀ J : HQFT.{0} X x 2 K,
      J.τ (FurtherTheory.mappingCylinder f) = (J.act C.base₁).toLinearMap := fun J => by
    have h := J.τ_cylinder C
    rwa [show J.act C.base₀ = LinearEquiv.refl K _ from
      act_eq_refl J (M := M) C.base₀ fun _ => rfl] at h
  have hf : ∀ J : HQFT.{0} X x 2 K, J.act f = (J.act C.base₁).trans (J.act e) := fun J =>
    J.act_comp C.base₁ e f fun _ => rfl
  have he : ∀ (P : PointedClosedManifold.{0} 2) (g g' : C(P.M, X))
      (hg : ∀ p ∈ P.basepoints, g p = x) (hg' : ∀ p ∈ P.basepoints, g' p = x)
      (e : (⟨P, g', hg'⟩ : XManifold.{0} X x 2).XHomeomorph ⟨P, g, hg⟩),
      (∀ m, e.toDiffeomorph m = m) →
        ρ ⟨P, g, hg⟩ ∘ₗ (H.act e).toLinearMap = (H'.act e).toLinearMap ∘ₗ ρ ⟨P, g', hg'⟩ := by
    intro P g g' hg hg' e he
    obtain rfl : g' = g := ContinuousMap.ext fun m =>
      (e.charMap_comp m).symm.trans (congrArg g (he m))
    rw [act_eq_refl H e he, act_eq_refl H' e he]
    rfl
  have hN : ρ N ∘ₗ (H.act e).toLinearMap =
      (H'.act e).toLinearMap ∘ₗ ρ (FurtherTheory.mappingCylinder f).xBase₁ :=
    he N.toPointedClosedManifold N.charMap _ N.charMap_basepoint _ e fun _ => rfl
  have h := hρ (FurtherTheory.mappingCylinder f)
  rw [hτ H, hτ H'] at h
  rw [hf H, hf H', LinearEquiv.coe_trans, LinearEquiv.coe_trans, ← LinearMap.comp_assoc, hN,
    LinearMap.comp_assoc, LinearMap.comp_assoc]
  exact congrArg ((H'.act e).toLinearMap ∘ₗ ·) h

/-! ### The underlying TQFT -/

/-- A morphism that is not a scalar, between theories whose modules are not the ground ring: the
shift by half a turn of the double cover of the circle `ℝ/ℤ`, its deck transformation, gives an
endomorphism of the theory of the double cover. On the module `ℚ²` of the circle with the constant
map it exchanges the two lifts, so it is no multiple of the identity there, and its square is the
identity morphism. -/
theorem dblDeckHom_ne_smul_id :
    (∀ c : ℚ, Hom.app (dblDeckHom ℚ) (circleX (ContinuousMap.const Circ (0 : Circ)) rfl) ≠
        c • LinearMap.id) ∧
      CategoryStruct.comp (obj := HQFT.{0} Circ 0 1 ℚ) (dblDeckHom ℚ) (dblDeckHom ℚ) =
        𝟙 (dblHQFT ℚ) :=
  ⟨dblDeckHom_app_ne_smul_id ℚ, dblDeckHom_comp_self ℚ⟩

/-- An HQFT sees which components an X-homeomorphism exchanges: in the theory of the double cover
of the circle the exchange of two circles with constant map and their identity act differently, as
the exchange moves the pair of constant lifts `(0, 1/2)` to `(1/2, 0)`. -/
theorem exists_act_swapX_ne :
    ∃ H : HQFT.{0} Circ 0 1 ℚ,
      H.act (swapX (ContinuousMap.const Circ (0 : Circ)) (ContinuousMap.const Circ (0 : Circ))
          rfl rfl) ≠
        H.act (idX (twoCirclesX (ContinuousMap.const Circ (0 : Circ))
          (ContinuousMap.const Circ (0 : Circ)) rfl rfl)) := by
  refine ⟨dblHQFT ℚ, fun h => ?_⟩
  let M : XManifold.{0} Circ (0 : Circ) 1 :=
    twoCirclesX (ContinuousMap.const Circ (0 : Circ)) (ContinuousMap.const Circ (0 : Circ)) rfl rfl
  have hd : (2 : ℤ) • ((1 / 2 : ℝ) : Circ) = 0 := by
    rw [← AddCircle.coe_zsmul]
    convert AddCircle.coe_period (1 : ℝ) using 2
    norm_num
  let a : Lifts (windCirc 2) M.charMap :=
    ⟨⟨Sum.elim (fun _ => (0 : Circ)) fun _ => ((1 / 2 : ℝ) : Circ),
      continuous_const.sumElim continuous_const⟩, by
      rintro (θ | θ)
      · exact smul_zero _
      · exact hd⟩
  have h' : coverAct (windCirc 2) ℚ (swapX (ContinuousMap.const Circ (0 : Circ))
      (ContinuousMap.const Circ (0 : Circ)) rfl rfl) (Finsupp.single a 1) =
      coverAct (windCirc 2) ℚ (idX M) (Finsupp.single a 1) :=
    LinearEquiv.congr_fun h (Finsupp.single a 1)
  have h'' := (coverAct_single (swapX (ContinuousMap.const Circ (0 : Circ))
    (ContinuousMap.const Circ (0 : Circ)) rfl rfl) a (1 : ℚ)).symm.trans
      (h'.trans (coverAct_single (idX M) a 1))
  have h0 : (0 : Circ) = ((1 / 2 : ℝ) : Circ) :=
    (congrArg (fun b : Lifts (windCirc 2) M.charMap => b.1 (Sum.inl (0 : Circ)))
      (Finsupp.single_left_injective (one_ne_zero (α := ℚ)) h'')).symm
  exact half_ne_zero h0.symm

section UnderlyingTQFT

universe v' v''

variable {K : Type w} [CommRing K]

/-- The module that the underlying TQFT gives to a pointed closed manifold is the module that the
theory gives to the same manifold with the constant map to the base point of the target. -/
theorem underlyingTQFT_space (H : HQFT.{u} X x n K) (M : XManifold.{u} PUnit PUnit.unit n) :
    (underlyingTQFT H).space M =
      H.space ⟨M.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩ :=
  rfl

/-- The homomorphism that the underlying TQFT gives to a cobordism is the one that the theory
gives to the same cobordism with the constant map to the base point of the target. -/
theorem underlyingTQFT_τ (H : HQFT.{u} X x n K) (W : XCobordism.{u} PUnit PUnit.unit n) :
    (underlyingTQFT H).τ W =
      H.τ ⟨W.toCobordism, ContinuousMap.const _ x, fun _ _ => rfl, fun _ _ => rfl⟩ :=
  rfl

/-- The isomorphism that the underlying TQFT gives to a homeomorphism of pointed closed manifolds
is the one that the theory gives to it as an X-homeomorphism of the two manifolds with the
constant maps to the base point. -/
theorem underlyingTQFT_act (H : HQFT.{u} X x n K) {M N : XManifold.{u} PUnit PUnit.unit n}
    (f : M.XHomeomorph N) :
    (underlyingTQFT H).act f =
      H.act (M := ⟨M.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩)
        (N := ⟨N.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩)
        ⟨f.toDiffeomorph, f.isPreserving, f.image_basepoints, fun _ => rfl⟩ :=
  rfl

/-- The identification `A_∅ ≅ K` of the underlying TQFT is that of the theory on the empty
manifold with the constant map. -/
theorem underlyingTQFT_unitIso (H : HQFT.{u} X x n K) (M : XManifold.{u} PUnit PUnit.unit n)
    (hM : IsEmpty M.M) :
    (underlyingTQFT H).unitIso M hM =
      H.unitIso ⟨M.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩ hM :=
  rfl

/-- The identification `A_{M ⊔ N} ≅ A_M ⊗ A_N` of the underlying TQFT is that of the theory on the
same disjoint union, all three manifolds carrying the constant maps to the base point. -/
theorem underlyingTQFT_tensorIso (H : HQFT.{u} X x n K)
    {M N L : XManifold.{u} PUnit PUnit.unit n} (D : M.DisjointUnion N L) :
    (underlyingTQFT H).tensorIso D =
      H.tensorIso (M := ⟨M.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩)
        (N := ⟨N.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩)
        (L := ⟨L.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩)
        { D with
          charMap_i := fun _ => rfl
          charMap_j := fun _ => rfl } :=
  rfl

/-- A TQFT is its own underlying TQFT: over the one point space nothing is forgotten. -/
theorem underlyingTQFT_eq_self (H : TQFT.{u} n K) : underlyingTQFT H = H :=
  rfl

/-- The underlying TQFT of the scalar HQFT `S(c)`, whatever its target, is the scalar TQFT
`S(c)`. -/
theorem underlyingTQFT_scalarHQFT (c : Kˣ) :
    underlyingTQFT (scalarHQFT X x n K c) = scalarHQFT PUnit PUnit.unit n K c :=
  rfl

/-- The underlying TQFT keeps the identification `A_∅ ≅ K`: over the rationals the scalar HQFTs
`S(1)` and `S(2)`, whose identifications differ by the factor `2`, have different underlying
TQFTs. -/
theorem underlyingTQFT_scalarHQFT_one_ne :
    underlyingTQFT (scalarHQFT X x n ℚ 1) ≠
      underlyingTQFT (scalarHQFT X x n ℚ (Units.mk0 2 two_ne_zero)) := by
  intro h
  have key : ∀ T T' : TQFT.{0} n ℚ, T = T' →
      HEq (T.unitIso (emptyX PUnit PUnit.unit n) inferInstance)
        (T'.unitIso (emptyX PUnit PUnit.unit n) inferInstance) := by
    rintro T _ rfl
    rfl
  have h' : (LinearEquiv.smulOfUnit (1 : ℚˣ) : ℚ ≃ₗ[ℚ] ℚ) =
      LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) two_ne_zero) :=
    eq_of_heq (key (underlyingTQFT (scalarHQFT X x n ℚ 1))
      (underlyingTQFT (scalarHQFT X x n ℚ (Units.mk0 2 two_ne_zero))) h)
  have h'' : (1 : ℚˣ) • (1 : ℚ) = Units.mk0 (2 : ℚ) two_ne_zero • (1 : ℚ) :=
    LinearEquiv.congr_fun h' (1 : ℚ)
  rw [Units.smul_def, Units.smul_def, Units.val_one, Units.val_mk0] at h''
  norm_num at h''

/-- The underlying TQFT of the pullback of an HQFT along a pointed map of targets is the
underlying TQFT of the HQFT itself: the map carries the base point to the base point. -/
theorem underlyingTQFT_pullback {X' : Type v'} [TopologicalSpace X'] {x' : X'} (φ : C(X', X))
    (hφ : φ x' = x) (H : HQFT.{u} X x n K) :
    underlyingTQFT (pullback φ hφ H) = underlyingTQFT H := by
  subst hφ
  rfl

/-- The underlying TQFT of a tensor product of HQFTs is the tensor product of the underlying
TQFTs. -/
theorem underlyingTQFT_tensorProd (H H' : HQFT.{u} X x n K) :
    underlyingTQFT (H.tensorProd H') = (underlyingTQFT H).tensorProd (underlyingTQFT H') :=
  rfl

/-- The pullback of an HQFT along the identity of its target is the HQFT. -/
theorem pullback_id (H : HQFT.{u} X x n K) : pullback (ContinuousMap.id X) rfl H = H :=
  rfl

/-- Pulling back along `φ` and then along `ψ` is pulling back along the composite `φ ∘ ψ`. -/
theorem pullback_pullback {X' : Type v'} [TopologicalSpace X'] {x' : X'} {X'' : Type v''}
    [TopologicalSpace X''] {x'' : X''} (φ : C(X', X)) (hφ : φ x' = x) (ψ : C(X'', X'))
    (hψ : ψ x'' = x') (H : HQFT.{u} X x n K) :
    pullback ψ hψ (pullback φ hφ H) =
      pullback (φ.comp ψ) ((congrArg φ hψ).trans hφ) H :=
  rfl

/-- The module that the pullback along `φ` gives to the circle with the map `g` is the module that
the theory gives to the circle with the map `φ ∘ g`. -/
theorem pullback_space_circleX {X' : Type v'} [TopologicalSpace X'] {x' : X'} (φ : C(X', X))
    (hφ : φ x' = x) (H : HQFT.{0} X x 1 K) (g : C(Circ, X')) (hg : g 0 = x') :
    (pullback φ hφ H).space (circleX g hg) =
      H.space (circleX (φ.comp g) ((congrArg φ hg).trans hφ)) :=
  rfl

/-- The homomorphism that the pullback along `φ` gives to the annulus with the map `F` is the one
that the theory gives to the annulus with the map `φ ∘ F`. -/
theorem pullback_τ_annulusX {X' : Type v'} [TopologicalSpace X'] {x' : X'} (φ : C(X', X))
    (hφ : φ x' = x) (H : HQFT.{0} X x 1 K) (F : C(Ann, X')) (h₀ : F (0, 0) = x')
    (h₁ : F (0, 1) = x') :
    (pullback φ hφ H).τ (annulusX F h₀ h₁) =
      H.τ (annulusX (φ.comp F) ((congrArg φ h₀).trans hφ) ((congrArg φ h₁).trans hφ)) :=
  rfl

/-- The pullback of the scalar HQFT `S(c)` along any pointed map is the scalar HQFT `S(c)`. -/
theorem pullback_scalarHQFT {X' : Type v'} [TopologicalSpace X'] {x' : X'} (φ : C(X', X))
    (hφ : φ x' = x) (c : Kˣ) :
    pullback φ hφ (scalarHQFT X x n K c) = scalarHQFT X' x' n K c :=
  rfl

/-- A morphism of HQFTs restricts to a morphism of the underlying TQFTs, whose component at a
pointed closed manifold is the component at that manifold with the constant map to the base
point. -/
theorem exists_hom_underlyingTQFT {H H' : HQFT.{u} X x n K} (ρ : H ⟶ H') :
    ∃ σ : underlyingTQFT H ⟶ underlyingTQFT H', ∀ M : XManifold.{u} PUnit PUnit.unit n,
      Hom.app σ M =
        Hom.app ρ ⟨M.toPointedClosedManifold, ContinuousMap.const _ x, fun _ _ => rfl⟩ :=
  ⟨(pullbackFunctor (ContinuousMap.const PUnit x) rfl).map ρ, fun _ => rfl⟩

/-- The underlying TQFT of the theory of the double cover of the circle `ℝ/ℤ` gives the circle the
module `ℚ²`, free on the two lifts of the constant loop; the theory itself gives the zero module
to the circle wound once around the target, a module that the underlying TQFT does not keep. -/
theorem underlyingTQFT_dblHQFT :
    Nonempty ((underlyingTQFT (dblHQFT ℚ)).space
        (circleX (ContinuousMap.const Circ PUnit.unit) rfl) ≃ₗ[ℚ] (Fin 2 → ℚ)) ∧
      Subsingleton ((dblHQFT ℚ).space (circleX (windCirc 1) (windCirc_zero 1))) := by
  have key : ∀ (g : C(Circ, Circ)) (hg : g 0 = 0), g = windCirc 0 →
      Nonempty ((dblHQFT ℚ).space (circleX g hg) ≃ₗ[ℚ] (Fin 2 → ℚ)) := by
    rintro g hg rfl
    exact nonempty_linearEquiv_space_dblHQFT ℚ ⟨0, rfl⟩
  exact ⟨key (ContinuousMap.const Circ 0) rfl (ContinuousMap.ext fun θ => (zero_smul ℤ θ).symm),
    subsingleton_space_dblHQFT ℚ odd_one⟩

end UnderlyingTQFT


/-! ### The assignments without their laws -/

section Assignments

variable {K : Type w} [CommRing K]

/-- Data gives back Turaev's notion: it underlies a theory exactly when its modules are finitely
generated projective and it has identifications `A_{M ⊔ N} ≅ A_M ⊗ A_N` and `A_∅ ≅ K` with which
the axioms (1.2.1)–(1.2.8) hold. -/
theorem exists_toData_eq_iff (D : Data.{u} X x n K) :
    (∃ H : HQFT.{u} X x n K, H.toData = D) ↔
      (∀ M, Module.Projective K (D.space M)) ∧ (∀ M, Module.Finite K (D.space M)) ∧
      (∀ {M N L : XManifold.{u} X x n} (f : M.XHomeomorph N) (g : N.XHomeomorph L)
        (h : M.XHomeomorph L),
        (∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) →
          D.act h = (D.act f).trans (D.act g)) ∧
      (∀ {M N : XManifold.{u} X x n} (f g : M.XHomeomorph N), f.Isotopic g → D.act f = D.act g) ∧
      ∃ (t : ∀ {M N L : XManifold.{u} X x n}, M.DisjointUnion N L →
          (D.space L ≃ₗ[K] D.space M ⊗[K] D.space N))
        (e : ∀ M : XManifold.{u} X x n, IsEmpty M.M → (D.space M ≃ₗ[K] K)),
        (∀ {M N L M' N' L' : XManifold.{u} X x n} (P : M.DisjointUnion N L)
          (P' : M'.DisjointUnion N' L') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
          (h : L.XHomeomorph L'),
          (∀ m, h.toDiffeomorph (P.i m) = P'.i (f.toDiffeomorph m)) →
          (∀ m, h.toDiffeomorph (P.j m) = P'.j (g.toDiffeomorph m)) →
            (t P').toLinearMap ∘ₗ (D.act h).toLinearMap =
              TensorProduct.map (D.act f).toLinearMap (D.act g).toLinearMap ∘ₗ
                (t P).toLinearMap) ∧
        (∀ {M N L : XManifold.{u} X x n} (P : M.DisjointUnion N L) (P' : N.DisjointUnion M L),
          (∀ m, P'.i m = P.j m) → (∀ m, P'.j m = P.i m) →
            (t P').toLinearMap = (TensorProduct.comm K (D.space M) (D.space N)).toLinearMap ∘ₗ
              (t P).toLinearMap) ∧
        (∀ {M N L MN NL Z : XManifold.{u} X x n} (P₁ : M.DisjointUnion N MN)
          (P₂ : MN.DisjointUnion L Z) (Q₁ : N.DisjointUnion L NL) (Q₂ : M.DisjointUnion NL Z),
          (∀ m, P₂.i (P₁.i m) = Q₂.i m) → (∀ m, P₂.i (P₁.j m) = Q₂.j (Q₁.i m)) →
          (∀ m, P₂.j m = Q₂.j (Q₁.j m)) →
            (TensorProduct.assoc K (D.space M) (D.space N) (D.space L)).toLinearMap ∘ₗ
                TensorProduct.map (t P₁).toLinearMap LinearMap.id ∘ₗ (t P₂).toLinearMap =
              TensorProduct.map LinearMap.id (t Q₁).toLinearMap ∘ₗ (t Q₂).toLinearMap) ∧
        (∀ {M N L : XManifold.{u} X x n} (P : M.DisjointUnion N L) (hN : IsEmpty N.M)
          (i : M.XHomeomorph L), (∀ m, i.toDiffeomorph m = P.i m) →
            (TensorProduct.rid K (D.space M)).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (e N hN).toLinearMap ∘ₗ (t P).toLinearMap =
              (D.act i).symm.toLinearMap) ∧
        (∀ {M N L : XManifold.{u} X x n} (P : M.DisjointUnion N L) (hM : IsEmpty M.M)
          (j : N.XHomeomorph L), (∀ m, j.toDiffeomorph m = P.j m) →
            (TensorProduct.lid K (D.space N)).toLinearMap ∘ₗ
                TensorProduct.map (e M hM).toLinearMap LinearMap.id ∘ₗ (t P).toLinearMap =
              (D.act j).symm.toLinearMap) ∧
        (∀ {W W' : XCobordism.{u} X x n} (F : W.XHomeomorph W'),
          D.τ W' ∘ₗ (D.act F.base₀).toLinearMap = (D.act F.base₁).toLinearMap ∘ₗ D.τ W) ∧
        (∀ {W₁ W₂ W : XCobordism.{u} X x n} (P : W₁.DisjointUnion W₂ W),
          (t P.base₁).toLinearMap ∘ₗ D.τ W =
            TensorProduct.map (D.τ W₁) (D.τ W₂) ∘ₗ (t P.base₀).toLinearMap) ∧
        (∀ {W₀ W₁ W : XCobordism.{u} X x n} (f : W₀.xBase₁.XHomeomorph W₁.xBase₀)
          (G : XCobordism.Gluing W₀ W₁ W f), D.τ W ∘ₗ (D.act G.base₀).toLinearMap =
            (D.act G.base₁).toLinearMap ∘ₗ D.τ W₁ ∘ₗ (D.act f).toLinearMap ∘ₗ D.τ W₀) ∧
        (∀ {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n} (C : M.Cylinder W),
          D.τ W ∘ₗ (D.act C.base₀).toLinearMap = (D.act C.base₁).toLinearMap) ∧
        (∀ (W : XCobordism.{u} X x n) (g : C(W.W, X))
          (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
          (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x),
          W.charMap.HomotopicRel g ((𝓡∂ (n + 1)).boundary W.W) →
          ∀ (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
            (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁),
          (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
          D.τ (XCobordism.mk W.toCobordism g h₀ h₁) ∘ₗ (D.act e₀).toLinearMap =
            (D.act e₁).toLinearMap ∘ₗ D.τ W) := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H.projective, H.finite, H.act_comp, H.act_isotopic, H.tensorIso, H.unitIso,
      H.tensorIso_natural, H.tensorIso_swap, H.tensorIso_assoc, H.tensorIso_unit_right, H.tensorIso_unit_left, H.τ_natural,
      H.τ_disjointUnion, H.τ_gluing, H.τ_cylinder, H.τ_homotopy⟩
  · rintro ⟨hp, hfin, hc, hi, t, e, hn, hs, ha, hr, hl, hτ, hu, hg, hcyl, hh⟩
    exact ⟨{ space := D.space, act := D.act, τ := D.τ, projective := hp, finite := hfin,
             act_comp := hc, act_isotopic := hi, tensorIso := t, tensorIso_natural := hn,
             tensorIso_swap := hs, tensorIso_assoc := ha,
             unitIso := e, tensorIso_unit_right := hr, tensorIso_unit_left := hl,
             τ_natural := hτ, τ_disjointUnion := hu, τ_gluing := hg, τ_cylinder := hcyl,
             τ_homotopy := hh }, rfl⟩

/-- Data is wider than theories: there is data whose modules are not finitely generated, and it
underlies no theory. -/
theorem exists_data_not_finite :
    ∃ D : Data.{0} X x n ℚ, ¬ Module.Finite ℚ (D.space (emptyX X x n)) ∧
      ∀ H : HQFT.{0} X x n ℚ, H.toData ≠ D := by
  have hbig : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := fun h => by
    have hli : LinearIndependent ℚ fun i : ℕ => Finsupp.single i (1 : ℚ) :=
      Finsupp.linearIndependent_single_one ℚ ℕ
    have := hli.finite
    exact _root_.not_finite ℕ
  refine ⟨⟨fun _ => ModuleCat.of ℚ (ℕ →₀ ℚ), fun _ => LinearEquiv.refl ℚ _,
    fun _ => LinearMap.id⟩, hbig, fun H h => hbig ?_⟩
  have h' := H.finite (emptyX X x n)
  rw [show H.space (emptyX X x n) = ModuleCat.of ℚ (ℕ →₀ ℚ) from
    congrFun (congrArg Data.space h) _] at h'
  exact h'

/-- The scalar theory `S(c)` has as data the module `K` on every X-manifold and the identity as
every `τ(W)`. -/
theorem toData_scalarHQFT (c : Kˣ) (M : XManifold.{0} X x n) (W : XCobordism.{0} X x n) :
    (scalarHQFT X x n K c).toData.space M = ModuleCat.of K K ∧
      Function.Bijective ((scalarHQFT X x n K c).toData.τ W) :=
  ⟨rfl, Function.bijective_id⟩

/-- In data X-homeomorphic X-manifolds, equal or not, have isomorphic modules. -/
theorem nonempty_linearEquiv_of_xHomeomorph (D : Data.{u} X x n K) {M N : XManifold.{u} X x n}
    (f : M.XHomeomorph N) : Nonempty (D.space M ≃ₗ[K] D.space N) :=
  ⟨D.act f⟩

/-- In data the rank assigned to two labelled circles does not depend on their order: the exchange
of the circles relates two X-manifolds with different characteristic maps. -/
theorem finrank_twoCirclesX_comm {Y : Type v} [TopologicalSpace Y] {y : Y}
    (D : Data.{0} Y y 1 K) (g₁ g₂ : C(Circ, Y)) (h₁ : g₁ 0 = y) (h₂ : g₂ 0 = y) :
    Module.finrank K (D.space (twoCirclesX g₁ g₂ h₁ h₂)) =
      Module.finrank K (D.space (twoCirclesX g₂ g₁ h₂ h₁)) :=
  (D.act (swapX g₁ g₂ h₁ h₂)).finrank_eq

end Assignments

end HQFT.BasicSanity

end
