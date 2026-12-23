/-
The winding of the self-incidence of a Whitney disc through the pushes of its two ends.
-/
import Canon.Lemmas.FloerAnalysis.IND.PointWinding
import Canon.Lemmas.FloerAnalysis.IND.Push
import Canon.Lemmas.FloerAnalysis.IND.Split

/-!
# The winding of the self-incidence

Let `Φ` push a surface along a field `V` transverse to two families of curves, and `u` be a
Whitney disc for them.  The resultant of `u z` with the push by `t` of `u z` is `t ^ d` times a
function that is continuous also at `t = 0`, where it is the self-incidence of `u z` along `V`.
For small `s ≠ 0` the resultant of `u z` with the push by `s` of `u z'` has no zero for `z`, `z'`
on one of the two arcs, so on the diagonal it winds as much as on `z' = -i` and on `z = i`
together: these are the windings of the disc about the pushes by `s` of the points of `x` and,
sliding the push over to the other factor, about the pushes by `-s` of the points of `y`.

## Main results

* `FloerAnalysis.IND.pushIncidence_mul_pow`, `FloerAnalysis.IND.continuousOn_pushIncidence`: the
  incidence of a tuple with its push.
* `FloerAnalysis.IND.hasWinding_pushed_left`, `FloerAnalysis.IND.hasWinding_pushed_right`,
  `FloerAnalysis.IND.hasWinding_selfIncidence_of_diag`: the windings on the two lines and on the
  diagonal of the function of two points, for any map of the disc.
* `FloerAnalysis.IND.exists_hasWinding_selfIncidence`: the winding of the self-incidence.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace TransverseField
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Maps that depend continuously on a parameter induce such maps of the unordered tuples. -/
theorem continuous_map_param {T : Type*} [TopologicalSpace T] {Φ : T → S → S}
    (hΦ : Continuous fun x : T × S => Φ x.1 x.2) :
    Continuous fun x : T × SymmetricProductSpace S d => map (Φ x.1) x.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk (S := S) (d := d))).continuous_comp_iff]
  exact (mk.continuous.comp (continuous_pi fun k => hΦ.comp
    (continuous_fst.prodMk ((continuous_apply k).comp continuous_snd)))).congr
      fun x => (map_mk (Φ x.1) x.2).symm

/-- The unordered tuples whose points, with the parameter, lie in an open set form an open set. -/
theorem isOpen_setOf_forall_mem_param {T : Type*} [TopologicalSpace T] {W : Set (T × S)}
    (hW : IsOpen W) :
    IsOpen {x : T × SymmetricProductSpace S d | ∀ p ∈ points x.2, (x.1, p) ∈ W} := by
  rw [← (IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_mk (S := S) (d := d))).isQuotientMap.isOpen_preimage]
  have h : Prod.map id mk ⁻¹' {x : T × SymmetricProductSpace S d | ∀ p ∈ points x.2, (x.1, p) ∈ W}
      = ⋂ k, (fun x : T × (Fin d → S) => (x.1, x.2 k)) ⁻¹' W := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq, mem_iInter,
      mem_points_mk]
    exact ⟨fun h k => h _ ⟨k, rfl⟩, fun h p ⟨k, hk⟩ => hk ▸ h k⟩
  rw [h]
  exact isOpen_iInter_of_finite fun k =>
    hW.preimage (continuous_fst.prodMk ((continuous_apply k).comp continuous_snd))

variable [ChartedSpace ℂ S]

/-- The difference quotient of a push in a chart, completed at time zero by the field. -/
def pushQuotient (Φ : ℝ → S → S) (V : S → ℂ) (φ : OpenPartialHomeomorph S ℂ) (t : ℝ) (p : S) :
    ℂ :=
  if t = 0 then component V φ p else (φ (Φ t p) - φ p) / t

/-- The incidence in a chart of a tuple with its push, divided by the power of the time that the
diagonal contributes. -/
def pushIncidence (Φ : ℝ → S → S) (V : S → ℂ) (φ : OpenPartialHomeomorph S ℂ) (t : ℝ)
    (A : SymmetricProductSpace S d) : ℂ :=
  offDiagProd (fun a b => φ (Φ t b) - φ a) A * pointsProd (pushQuotient Φ V φ t) A

variable {Φ : ℝ → S → S} {V : S → ℂ} {φ : OpenPartialHomeomorph S ℂ}

/-- At time zero the incidence with the push is the self-incidence. -/
theorem pushIncidence_zero (hΦ : IsPush Φ V) (A : SymmetricProductSpace S d) :
    pushIncidence Φ V φ 0 A = selfIncidence V φ A := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  simp only [pushIncidence, selfIncidence, discr, fieldProd, pushQuotient, offDiagProd_mk,
    pointsProd_mk, hΦ.apply_zero, if_pos]

/-- The incidence times the power of the time is the resultant with the push. -/
theorem pushIncidence_mul_pow (hΦ : IsPush Φ V) (t : ℝ) (A : SymmetricProductSpace S d) :
    (t : ℂ) ^ d * pushIncidence Φ V φ t A = resultant φ A (map (Φ t) A) := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  have hq : ∀ k, (t : ℂ) * pushQuotient Φ V φ t (p k) = φ (Φ t (p k)) - φ (p k) := fun k => by
    unfold pushQuotient
    split_ifs with h
    · subst h
      simp [hΦ.apply_zero]
    · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h)]
  have hres : resultant φ (mk p) (map (Φ t) (mk p)) =
      pairProd (fun a b => φ (Φ t b) - φ a) (mk p) (mk p) := by
    simp only [resultant, map_mk, pairProd_mk, Function.comp_apply]
  rw [hres, pairProd_self, pushIncidence, pointsProd_mk, pointsProd_mk, mul_left_comm]
  congr 1
  simp only [← hq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The quotient is continuous where the chart sees the point and its push. -/
theorem continuousOn_pushQuotient (hΦ : IsPush Φ V)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (fun x : ℝ × S => pushQuotient Φ V φ x.1 x.2)
      {x | x.2 ∈ φ.source ∧ Φ x.1 x.2 ∈ φ.source} := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : x.1 = 0
  · obtain ⟨W, H, hW, h0, hsrc, hH, he, hv⟩ := hΦ.exists_quotient φ hφ
    have hxW : x ∈ W := (show x = (0, x.2) from Prod.ext h rfl) ▸ h0 _ hx.1
    refine (hH.continuousAt (hW.mem_nhds hxW)).congr ?_
    filter_upwards [hW.mem_nhds hxW] with y hy
    unfold pushQuotient
    split_ifs with hy0
    · rw [show y = (0, y.2) from Prod.ext hy0 rfl]
      exact hv _ (hsrc y hy).1
    · rw [he y hy, Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hy0)]
  · have h1 : ContinuousAt (fun y : ℝ × S => (φ (Φ y.1 y.2) - φ y.2) / (y.1 : ℂ)) x :=
      (((φ.continuousAt hx.2).comp_of_eq hΦ.continuous.continuousAt rfl).sub
        ((φ.continuousAt hx.1).comp_of_eq continuous_snd.continuousAt rfl)).div
          (Complex.continuous_ofReal.comp continuous_fst).continuousAt
          (Complex.ofReal_ne_zero.2 h)
    refine h1.congr ?_
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds h] with y hy
    exact (if_neg hy).symm

/-- The incidence with the push is continuous where the chart sees the points and their pushes,
down to time zero. -/
theorem continuousOn_pushIncidence (hΦ : IsPush Φ V)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (fun x : ℝ × SymmetricProductSpace S d => pushIncidence Φ V φ x.1 x.2)
      {x | ∀ p ∈ points x.2, p ∈ φ.source ∧ Φ x.1 p ∈ φ.source} := by
  have hW : IsOpen {x : ℝ × S | x.2 ∈ φ.source ∧ Φ x.1 x.2 ∈ φ.source} :=
    (φ.open_source.preimage continuous_snd).inter (φ.open_source.preimage hΦ.continuous)
  rw [(IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk (S := S) (d := d))
    ).isQuotientMap.continuousOn_isOpen_iff (s := {x : ℝ × SymmetricProductSpace S d |
      ∀ p ∈ points x.2, p ∈ φ.source ∧ Φ x.1 p ∈ φ.source}) (isOpen_setOf_forall_mem_param hW)]
  set U := Prod.map id mk ⁻¹' {x : ℝ × SymmetricProductSpace S d |
    ∀ p ∈ points x.2, p ∈ φ.source ∧ Φ x.1 p ∈ φ.source}
  have hU : ∀ x ∈ U, ∀ k, x.2 k ∈ φ.source ∧ Φ x.1 (x.2 k) ∈ φ.source := fun x hx k =>
    hx _ (mem_points_mk.2 ⟨k, rfl⟩)
  have hsnd : ∀ k, Continuous fun x : ℝ × (Fin d → S) => x.2 k := fun k =>
    (continuous_apply k).comp continuous_snd
  refine ((continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ => ?_).mul
    (continuousOn_finsetProd _ fun i _ => ?_)).congr (f := fun x : ℝ × (Fin d → S) =>
      (∏ i, ∏ j ∈ Finset.univ.erase i, (φ (Φ x.1 (x.2 j)) - φ (x.2 i))) *
        ∏ i, pushQuotient Φ V φ x.1 (x.2 i)) fun x _ => ?_
  · exact (φ.continuousOn.comp
      (hΦ.continuous.comp (continuous_fst.prodMk (hsnd j))).continuousOn
        fun x hx => (hU x hx j).2).sub
      (φ.continuousOn.comp (hsnd i).continuousOn fun x hx => (hU x hx i).1)
  · exact (continuousOn_pushQuotient hΦ hφ).comp
      (f := fun x : ℝ × (Fin d → S) => (x.1, x.2 i))
      (continuous_fst.prodMk (hsnd i)).continuousOn fun x hx => hU x hx i
  · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, pushIncidence,
      offDiagProd_mk, pointsProd_mk]

variable [RiemannSurface S]

/-- The incidence with the push changes as the resultant. -/
theorem pushIncidence_change (hΦ : IsPush Φ V) (φ ψ : Chart S) (t : ℝ)
    {A : SymmetricProductSpace S d} (hi : ∀ p ∈ points A, p ∈ φ.1.source ∧ Φ t p ∈ φ.1.source)
    (hj : ∀ p ∈ points A, p ∈ ψ.1.source) :
    pushIncidence Φ V ψ.1 t A =
      pairProd (chartSlope φ.1 ψ.1) A (map (Φ t) A) * pushIncidence Φ V φ.1 t A := by
  rcases eq_or_ne t 0 with rfl | h
  · rw [pushIncidence_zero hΦ, pushIncidence_zero hΦ, funext hΦ.apply_zero, map_id',
      selfIncidence_change V φ ψ (fun x hx => (hi x hx).1) hj]
  · refine mul_left_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.2 h)) ?_
    rw [mul_left_comm, pushIncidence_mul_pow hΦ, pushIncidence_mul_pow hΦ]
    refine resultant_change (fun x hx => (hi x hx).1) fun x hx => ?_
    rw [points_map, Multiset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hi p hp).2

variable [Nonempty S] {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- On the unit circle the points of a Whitney disc lie on one of the two families. -/
theorem exists_family_of_norm_eq_one
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (0 ≤ z.re → ∀ p ∈ points (diskExtension u z), ∃ k t, a k t = p) ∧
      (z.re ≤ 0 → ∀ p ∈ points (diskExtension u z), ∃ k t, b k t = p) := by
  have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hval : diskExtension u z = u ⟨z, hzK⟩ := by rw [diskExtension, dif_pos hzK]
  have key : ∀ {c : Fin d → Circle → S}, u ⟨z, hzK⟩ ∈ torus (fun k => range (c k)) →
      ∀ p ∈ points (diskExtension u z), ∃ k t, c k t = p := by
    rintro c ⟨r, hr, hru⟩ p hp
    rw [hval, ← hru, mem_points_mk] at hp
    obtain ⟨k, rfl⟩ := hp
    exact ⟨k, hr k⟩
  exact ⟨fun h => key (hu.2.2.1 ⟨z, hzK⟩ hz h), fun h => key (hu.2.2.2 ⟨z, hzK⟩ hz h)⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The ends of a Whitney disc lie on both families. -/
theorem mem_families_of_end
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u) {z : ℂ}
    (hz : ‖z‖ = 1) (hre : z.re = 0) {p : Fin d → S} (hp : mk p = diskExtension u z) (k : Fin d) :
    (∃ l t, a l t = p k) ∧ ∃ l t, b l t = p k :=
  have hk : p k ∈ points (diskExtension u z) := hp ▸ mem_points_mk.2 ⟨k, rfl⟩
  ⟨(exists_family_of_norm_eq_one hu hz).1 hre.ge _ hk,
    (exists_family_of_norm_eq_one hu hz).2 hre.le _ hk⟩

omit [Nonempty S] in
/-- On the unit circle the self-incidence along a field without zeros on the curves does not
vanish. -/
theorem selfIncidence_ne_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hVa : ∀ k t, V (a k t) ≠ 0) (hVb : ∀ k t, V (b k t) ≠ 0)
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u) {z : ℂ}
    (hz : ‖z‖ = 1) (φ : Chart S) (hφ : ∀ p ∈ points (diskExtension u z), p ∈ φ.1.source) :
    selfIncidence V φ.1 (diskExtension u z) ≠ 0 := by
  have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hval : diskExtension u z = u ⟨z, hzK⟩ := by rw [diskExtension, dif_pos hzK]
  suffices h : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → (∀ k t, V (c k t) ≠ 0) →
      u ⟨z, hzK⟩ ∈ torus (fun k => range (c k)) →
        selfIncidence V φ.1 (diskExtension u z) ≠ 0 by
    rcases le_total 0 z.re with hre | hre
    · exact h ha hVa (hu.2.2.1 ⟨z, hzK⟩ hz hre)
    · exact h hb hVb (hu.2.2.2 ⟨z, hzK⟩ hz hre)
  rintro c hc hVc ⟨p, hp, hpu⟩
  rw [hval, ← hpu] at hφ ⊢
  have hsrc : ∀ k, p k ∈ φ.1.source := fun k => hφ _ (mem_points_mk.2 ⟨k, rfl⟩)
  simp only [selfIncidence, discr, fieldProd, offDiagProd_mk, pointsProd_mk, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine ⟨fun i _ j hj => sub_ne_zero.2 fun h => ?_, fun k _ => ?_⟩
  · exact Set.disjoint_left.1 (hc.disjoint (Finset.ne_of_mem_erase hj)) (hp j)
      (show p j ∈ range (c i) from (φ.1.injOn (hsrc j) (hsrc i) h).symm ▸ hp i)
  · obtain ⟨t, ht⟩ := hp k
    exact mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) φ.2
      (mem_chart_source ℂ _) (hsrc k)) (ht ▸ hVc k t)

/-- A function glued from the resultants with a fixed tuple winds as often as the disc about its
entries together. -/
theorem hasWinding_of_isGlued_mk {r : Fin d → S} {n : Fin d → ℤ} {F : ℂ → ℂ}
    (hF : IsGlued (closedBall 0 1) (diskExtension u) (fun _ => mk r)
      (fun φ z => resultant φ.1 (diskExtension u z) (mk r)) F)
    (hn : ∀ k, HasWindingAt (r k) u (n k)) : HasWinding F (∑ k, n k) := by
  have hray : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ closedBall (0 : ℂ) 1 :=
    fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht
  have hf := MultiplicityUnique.continuousOn_diskExtension u
  choose G hGc hG using fun k => exists_isGlued_resultant (isCompact_closedBall (0 : ℂ) 1) hray hf
    (g := fun _ => mk fun _ : Fin 1 => r k) continuousOn_const
  refine (IsGlued.hasWinding_iff hf continuousOn_const (IsGlued.prod_resultant r hG) hF).1 ?_
  exact Index.hasWinding_prod _ fun k _ => (hasWindingAt_iff_of_isGlued (hG k)).1 (hn k)

omit [Nonempty S] [RiemannSurface S] in
/-- Tuples in the domain of a chart without common points have a resultant that is not zero. -/
theorem resultant_ne_zero_of_apart {e e' : ℕ} {A : SymmetricProductSpace S e}
    {B : SymmetricProductSpace S e'} (φ : Chart S) (hA : ∀ p ∈ points A, p ∈ φ.1.source)
    (hB : ∀ p ∈ points B, p ∈ φ.1.source) (hne : ∀ p ∈ points A, ∀ p' ∈ points B, p ≠ p') :
    resultant φ.1 A B ≠ 0 := fun h => by
  obtain ⟨p, hp, hp'⟩ := (resultant_eq_zero_iff hA hB).1 h
  exact hne p hp p hp' rfl

/-- A function glued from the resultants of the points with their pushes winds, along the fixed
second parameter `z₀`, as often as the map about the pushes of the points at `z₀`. -/
theorem hasWinding_pushed_left {s : ℝ} {G : ℂ × ℂ → ℂ}
    (hG : IsGlued (closedBall 0 1 ×ˢ closedBall 0 1) (fun a : ℂ × ℂ => diskExtension u a.1)
      (fun a => map (Φ s) (diskExtension u a.2))
      (fun φ a => resultant φ.1 (diskExtension u a.1) (map (Φ s) (diskExtension u a.2))) G)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {p : Fin d → S} (hp : mk p = diskExtension u z₀) {n : Fin d → ℤ}
    (hn : ∀ k, HasWindingAt (Φ s (p k)) u (n k)) :
    HasWinding (fun z => G (z, z₀)) (∑ k, n k) := by
  have hzK : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₀.le
  have h := hG.comp (h := fun z : ℂ => (z, z₀))
    (continuous_id.prodMk continuous_const).continuousOn fun z hz => mk_mem_prod hz hzK
  have hgx : ∀ z : ℂ, mk (Φ s ∘ p) = map (Φ s) (diskExtension u (z, z₀).2) := fun z => by
    rw [← hp, map_mk]
  refine hasWinding_of_isGlued_mk
    (h.congr (fun _ _ => rfl) (fun z _ => hgx z) (fun φ z _ _ => ?_) fun _ _ => rfl) hn
  show resultant φ.1 (diskExtension u z) (mk (Φ s ∘ p)) = _
  rw [hgx z]
  rfl

/-- A function glued from the resultants of the points with their pushes winds, along the fixed
first parameter `z₀`, as often as the map about the pushes to the other side of the points at
`z₀`, when pushes of the points to opposite sides of those at `z₀` are apart. -/
theorem hasWinding_pushed_right (hΦ : IsPush Φ V) {s : ℝ} (hs0 : s ≠ 0) {G : ℂ × ℂ → ℂ}
    (hG : IsGlued (closedBall 0 1 ×ˢ closedBall 0 1) (fun a : ℂ × ℂ => diskExtension u a.1)
      (fun a => map (Φ s) (diskExtension u a.2))
      (fun φ a => resultant φ.1 (diskExtension u a.1) (map (Φ s) (diskExtension u a.2))) G)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {p : Fin d → S} (hp : mk p = diskExtension u z₀)
    (hsep : ∀ z : ℂ, ‖z‖ = 1 → ∀ t t' : ℝ, |t| ≤ |s| → |t'| ≤ |s| → t * t' ≤ 0 →
      ¬ (t = 0 ∧ t' = 0) → ∀ w ∈ points (diskExtension u z), ∀ k, Φ t w ≠ Φ t' (p k))
    {n : Fin d → ℤ} (hn : ∀ k, HasWindingAt (Φ (-s) (p k)) u (n k)) :
    HasWinding (fun z => G (z₀, z)) (∑ k, n k) := by
  set f := diskExtension u
  have hf : ContinuousOn f (closedBall (0 : ℂ) 1) := MultiplicityUnique.continuousOn_diskExtension u
  have hconv := convex_closedBall (0 : ℂ) 1
  have hzK : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₀.le
  have hmap := continuous_map_param (d := d) hΦ.continuous
  -- the push slid over to the fixed tuple
  set K₃ := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK₃ : IsCompact K₃ := (isCompact_closedBall 0 1).prod isCompact_Icc
  have hray₃ : ∀ z ∈ K₃, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K₃ := fun z hz t ht =>
    (hconv.prod (convex_Icc (0 : ℝ) 1)).smul_mem_of_zero_mem
      (mk_mem_prod (mem_closedBall_self zero_le_one) (left_mem_Icc.2 zero_le_one)) hz ht
  have hfst : ContinuousOn (fun a : ℂ × ℝ => f a.1) K₃ :=
    hf.comp continuous_fst.continuousOn fun _ h => h.1
  have hf₃ : ContinuousOn (fun a : ℂ × ℝ => map (Φ (a.2 * s)) (f a.1)) K₃ :=
    hmap.comp_continuousOn ((by fun_prop : Continuous fun a : ℂ × ℝ => a.2 * s).continuousOn.prodMk
      hfst)
  have hg₃ : ContinuousOn (fun a : ℂ × ℝ => map (Φ (-((1 - a.2) * s))) (mk p)) K₃ :=
    hmap.comp_continuousOn ((by fun_prop : Continuous fun a : ℂ × ℝ =>
      -((1 - a.2) * s)).continuousOn.prodMk continuousOn_const)
  obtain ⟨G₃, hG₃c, hG₃⟩ := exists_isGlued_resultant hK₃ hray₃ hf₃ hg₃
  have hat : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z : ℂ => (z, r)) (closedBall 0 1) ∧
      MapsTo (fun z : ℂ => (z, r)) (closedBall 0 1) K₃ := fun r hr =>
    ⟨(continuous_id.prodMk continuous_const).continuousOn, fun z hz => mk_mem_prod hz hr⟩
  have hΦ0 : Φ 0 = fun q => q := funext hΦ.apply_zero
  have h30 : HasWinding (fun z => G₃ (z, 0)) (∑ k, n k) := by
    have h := hG₃.comp (hat 0 (left_mem_Icc.2 zero_le_one)).1 (hat 0 (left_mem_Icc.2 zero_le_one)).2
    have e1 : ∀ z : ℂ, f z = map (Φ ((z, (0 : ℝ)).2 * s)) (f (z, (0 : ℝ)).1) := fun z => by
      rw [zero_mul, hΦ0, map_id']
    have e2 : ∀ z : ℂ, mk (Φ (-s) ∘ p) = map (Φ (-((1 - (z, (0 : ℝ)).2) * s))) (mk p) :=
      fun z => by rw [sub_zero, one_mul, map_mk]
    refine hasWinding_of_isGlued_mk
      (h.congr (fun z _ => e1 z) (fun z _ => e2 z) (fun φ z _ _ => ?_) fun _ _ => rfl) hn
    show resultant φ.1 (f z) (mk (Φ (-s) ∘ p)) = _
    rw [e1 z, e2 z]
    rfl
  have h31 : HasWinding (fun z => G₃ (z, 1)) (∑ k, n k) := by
    refine MultiplicityUnique.hasWinding_of_homotopy (F := fun r z => G₃ (z, r))
      (hG₃c.comp (continuous_snd.prodMk continuous_fst).continuousOn fun a ha =>
        mk_mem_prod (sphere_subset_closedBall ha.2) ha.1) (fun r hr z hz h0 => ?_) h30
    obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (map (Φ (r * s)) (f z))
      (map (Φ (-((1 - r) * s))) (mk p))
    refine resultant_ne_zero_of_apart ⟨φ, hφ⟩ h₁ h₂ (fun w hw q hq => ?_)
      ((hG₃.eq_zero_iff (φ := ⟨φ, hφ⟩) (a := (z, r))
        (mk_mem_prod (mem_closedBall_zero_iff.2 hz.le) hr) ⟨h₁, h₂⟩).1 h0)
    rw [points_map, Multiset.mem_map] at hw hq
    obtain ⟨w, hw, rfl⟩ := hw
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    refine hsep z hz _ _ ?_ ?_ ?_ ?_ w hw k
    · rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (abs_nonneg s) hr.2
    · rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact mul_le_of_le_one_left (abs_nonneg s) (by linarith [hr.1])
    · nlinarith [mul_nonneg hr.1 (sub_nonneg.2 hr.2), mul_self_nonneg s]
    · rintro ⟨h, h'⟩
      exact hs0 (by linarith)
  have h := hG.comp (h := fun z : ℂ => (z₀, z))
    (continuous_const.prodMk continuous_id).continuousOn fun z hz => mk_mem_prod hzK hz
  have h' := (h.congr (f' := fun _ => mk p) (g' := fun z => map (Φ s) (f z))
    (loc' := fun φ z => resultant φ.1 (mk p) (map (Φ s) (f z))) (fun _ _ => hp)
    (fun _ _ => rfl) (fun φ z _ _ => by simp only [Function.comp_apply, hp])
    (fun _ _ => rfl)).swap_resultant
  have h₃ := hG₃.comp (hat 1 (right_mem_Icc.2 zero_le_one)).1
    (hat 1 (right_mem_Icc.2 zero_le_one)).2
  refine (IsGlued.hasWinding_iff ((hmap.comp (continuous_const.prodMk
    continuous_id)).comp_continuousOn hf) continuousOn_const (h₃.congr (fun z _ => ?_)
      (fun z _ => ?_) (fun φ z _ _ => ?_) fun _ _ => rfl) h').1 h31
  · simp
  · simp [hΦ0, map_id']
  · simp [hΦ0, map_id']

/-- When on the circle the points are apart from their own pushes, the self-incidence winds as
often as a function glued from the resultants with the pushes does along the diagonal. -/
theorem hasWinding_selfIncidence_of_diag (hΦ : IsPush Φ V) {s : ℝ} (hs0 : s ≠ 0) {G : ℂ × ℂ → ℂ}
    (hG : IsGlued (closedBall 0 1 ×ˢ closedBall 0 1) (fun a : ℂ × ℂ => diskExtension u a.1)
      (fun a => map (Φ s) (diskExtension u a.2))
      (fun φ a => resultant φ.1 (diskExtension u a.1) (map (Φ s) (diskExtension u a.2))) G)
    (hne : ∀ z : ℂ, ‖z‖ = 1 → ∀ φ : Chart S, (∀ p ∈ points (diskExtension u z), p ∈ φ.1.source) →
      selfIncidence V φ.1 (diskExtension u z) ≠ 0)
    (hapart : ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, t ≠ 0 → |t| ≤ |s| →
      ∀ p ∈ points (diskExtension u z), ∀ p' ∈ points (diskExtension u z), p ≠ Φ t p')
    {N : ℤ} (hdiag : HasWinding (fun z => G (z, z)) N) {FR : ℂ → ℂ}
    (hFR : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR) :
    HasWinding FR N := by
  set f := diskExtension u
  have hf : ContinuousOn f (closedBall (0 : ℂ) 1) := MultiplicityUnique.continuousOn_diskExtension u
  have hconv := convex_closedBall (0 : ℂ) 1
  have hmap := continuous_map_param (d := d) hΦ.continuous
  set K₃ := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK₃ : IsCompact K₃ := (isCompact_closedBall 0 1).prod isCompact_Icc
  have hray₃ : ∀ z ∈ K₃, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K₃ := fun z hz t ht =>
    (hconv.prod (convex_Icc (0 : ℝ) 1)).smul_mem_of_zero_mem
      (mk_mem_prod (mem_closedBall_self zero_le_one) (left_mem_Icc.2 zero_le_one)) hz ht
  have hfst : ContinuousOn (fun a : ℂ × ℝ => f a.1) K₃ :=
    hf.comp continuous_fst.continuousOn fun _ h => h.1
  have hg₂ : ContinuousOn (fun a : ℂ × ℝ => map (Φ (a.2 * s)) (f a.1)) K₃ :=
    hmap.comp_continuousOn ((by fun_prop : Continuous fun a : ℂ × ℝ => a.2 * s).continuousOn.prodMk
      hfst)
  have hat : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z : ℂ => (z, r)) (closedBall 0 1) ∧
      MapsTo (fun z : ℂ => (z, r)) (closedBall 0 1) K₃ := fun r hr =>
    ⟨(continuous_id.prodMk continuous_const).continuousOn, fun z hz => mk_mem_prod hz hr⟩
  have hΦ0 : Φ 0 = fun q => q := funext hΦ.apply_zero
  -- the time to zero
  obtain ⟨G₂, hG₂c, hG₂⟩ := exists_isGlued hK₃ hray₃ hfst hg₂
    (loc := fun φ a => pushIncidence Φ V φ.1 (a.2 * s) (f a.1))
    (fun φ a ha hdom => by
      have hmem : ∀ p ∈ points (f a.1), p ∈ φ.1.source ∧ Φ (a.2 * s) p ∈ φ.1.source :=
        fun p hp => ⟨hdom.1 p hp, hdom.2 _ (by
          rw [points_map]; exact Multiset.mem_map_of_mem _ hp)⟩
      have hW : IsOpen {x : ℝ × S | x.2 ∈ φ.1.source ∧ Φ x.1 x.2 ∈ φ.1.source} :=
        (φ.1.open_source.preimage continuous_snd).inter (φ.1.open_source.preimage hΦ.continuous)
      exact ((continuousOn_pushIncidence hΦ φ.2).continuousAt
        ((isOpen_setOf_forall_mem_param hW).mem_nhds (x := (a.2 * s, f a.1)) hmem)
        ).comp_continuousWithinAt (f := fun a : ℂ × ℝ => (a.2 * s, f a.1))
          ((by fun_prop : Continuous fun a : ℂ × ℝ => a.2 * s).continuousWithinAt.prodMk
            (hfst a ha)))
    (fun φ ψ a _ hi hj => pushIncidence_change hΦ φ ψ _
      (fun p hp => ⟨hi.1 p hp, hi.2 _ (by rw [points_map]; exact Multiset.mem_map_of_mem _ hp)⟩)
      hj.1)
  have hs' : (s : ℂ) ^ d ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.2 hs0)
  have e21 : HasWinding (fun z => G₂ (z, 1))
      N := by
    have h := hG.comp (h := fun z : ℂ => (z, z))
      (continuous_id.prodMk continuous_id).continuousOn fun z hz => mk_mem_prod hz hz
    have h₂ := hG₂.comp (hat 1 (right_mem_Icc.2 zero_le_one)).1
      (hat 1 (right_mem_Icc.2 zero_le_one)).2
    have h₂' := (h₂.congr (f' := f) (g' := fun z => map (Φ s) (f z))
      (loc' := fun φ z => pushIncidence Φ V φ.1 s (f z)) (fun _ _ => rfl) (fun z _ => by simp)
      (fun φ z _ _ => by simp) fun _ _ => rfl).smul_loc (u := fun _ => ((s : ℂ) ^ d)⁻¹)
        (loc' := fun φ z => resultant φ.1 (f z) (map (Φ s) (f z))) continuousOn_const
        (fun _ _ => inv_ne_zero hs') fun φ z _ _ => by
          rw [← pushIncidence_mul_pow hΦ, inv_mul_cancel_left₀ hs']
    exact (IsGlued.hasWinding_iff hf ((hmap.comp (continuous_const.prodMk
      continuous_id)).comp_continuousOn hf) h₂' h).2 hdiag
  have e20 : HasWinding (fun z => G₂ (z, 0))
      N := by
    have := MultiplicityUnique.hasWinding_of_homotopy (F := fun r z => G₂ (z, 1 - r))
      (hG₂c.comp ((continuous_snd.prodMk (continuous_const.sub continuous_fst)).continuousOn)
        fun a ha => mk_mem_prod (sphere_subset_closedBall ha.2)
          ⟨sub_nonneg.2 ha.1.2, by linarith [ha.1.1]⟩)
      (fun r hr z hz h0 => ?_) (e21.congr fun z _ => by rw [sub_zero])
    · exact this.congr fun z _ => by rw [sub_self]
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (f z) (map (Φ ((1 - r) * s)) (f z))
    have hloc := (hG₂.eq_zero_iff (φ := ⟨φ, hφ⟩) (a := (z, 1 - r))
      (mk_mem_prod hzK ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩) ⟨h₁, h₂⟩).1 h0
    rcases eq_or_ne ((1 - r) * s) 0 with h | h
    · simp only [h, pushIncidence_zero hΦ] at hloc
      exact hne z hz ⟨φ, hφ⟩ h₁ hloc
    · refine resultant_ne_zero_of_apart ⟨φ, hφ⟩ h₁ h₂ (fun p hp q hq => ?_) ?_
      · rw [points_map, Multiset.mem_map] at hq
        obtain ⟨p', hp', rfl⟩ := hq
        refine hapart z hz _ h ?_ p hp p' hp'
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2)]
        exact mul_le_of_le_one_left (abs_nonneg s) (by linarith [hr.1])
      · rw [← pushIncidence_mul_pow hΦ, mul_eq_zero]
        exact Or.inr hloc
  have h₀ := hG₂.comp (hat 0 (left_mem_Icc.2 zero_le_one)).1 (hat 0 (left_mem_Icc.2 zero_le_one)).2
  refine (IsGlued.hasWinding_iff hf hf (h₀.congr (fun z _ => rfl) (fun z _ => ?_)
    (fun φ z _ _ => ?_) fun _ _ => rfl) hFR).1 e20
  · simp [hΦ0, map_id']
  · simp [pushIncidence_zero hΦ]

/-- **The winding of the self-incidence.**  For every small time `s ≠ 0` of either sign the
self-incidence along a Whitney disc winds as often as the disc about the pushes by `s` of the
points of `x` and those by `-s` of the points of `y` together. -/
theorem exists_hasWinding_selfIncidence (hΦ : IsPush Φ V) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {sa sb : Fin d → ℝ} (hVa : PointsTo a sa V) (hVb : PointsTo b sb V)
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u)
    {px py : Fin d → S} (hpx : mk px = x) (hpy : mk py = y) {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → HasWindingAt w u (n w)) {FR : ℂ → ℂ}
    (hFR : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR) :
    ∃ ε > 0, ∀ s : ℝ, s ≠ 0 → |s| < ε →
      HasWinding FR (∑ k, n (Φ s (px k)) + ∑ k, n (Φ (-s) (py k))) := by
  obtain ⟨εa, hεa, hsepa⟩ := hΦ.exists_separation ha hVa
  obtain ⟨εb, hεb, hsepb⟩ := hΦ.exists_separation hb hVb
  refine ⟨min εa εb, lt_min hεa hεb, fun s hs0 hs => ?_⟩
  set f := diskExtension u
  have hf : ContinuousOn f (closedBall (0 : ℂ) 1) := MultiplicityUnique.continuousOn_diskExtension u
  have hD : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hconv := convex_closedBall (0 : ℂ) 1
  have h0D : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hI : ‖(-Complex.I)‖ = 1 ∧ ‖Complex.I‖ = 1 := by simp
  have hmI : -Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hI.1.le
  have hpI : Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hI.2.le
  have hfx : mk px = f (-Complex.I) := by
    simp only [f, diskExtension, dif_pos hmI, hu.1 ⟨_, hmI⟩ rfl, hpx]
  have hfy : mk py = f Complex.I := by
    simp only [f, diskExtension, dif_pos hpI, hu.2.1 ⟨_, hpI⟩ rfl, hpy]
  -- the pushes of the points of the disc to opposite sides are apart
  have hsep : ∀ {z z' : ℂ}, ‖z‖ = 1 → ‖z'‖ = 1 →
      ((0 ≤ z.re ∧ 0 ≤ z'.re) ∨ (z.re ≤ 0 ∧ z'.re ≤ 0)) → ∀ t t' : ℝ, |t| ≤ |s| → |t'| ≤ |s| →
      t * t' ≤ 0 → ¬ (t = 0 ∧ t' = 0) →
      ∀ p ∈ points (f z), ∀ p' ∈ points (f z'), Φ t p ≠ Φ t' p' := by
    intro z z' hz hz' hzz t t' ht ht' htt ht0 p hp p' hp'
    rcases hzz with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨k, σ, rfl⟩ := (exists_family_of_norm_eq_one hu hz).1 h p hp
      obtain ⟨l, τ, rfl⟩ := (exists_family_of_norm_eq_one hu hz').1 h' p' hp'
      exact hsepa t t' ((ht.trans_lt hs).trans_le (min_le_left _ _))
        ((ht'.trans_lt hs).trans_le (min_le_left _ _)) htt ht0 k l σ τ
    · obtain ⟨k, σ, rfl⟩ := (exists_family_of_norm_eq_one hu hz).2 h p hp
      obtain ⟨l, τ, rfl⟩ := (exists_family_of_norm_eq_one hu hz').2 h' p' hp'
      exact hsepb t t' ((ht.trans_lt hs).trans_le (min_le_right _ _))
        ((ht'.trans_lt hs).trans_le (min_le_right _ _)) htt ht0 k l σ τ
  have hapart : ∀ {z z' : ℂ}, ‖z‖ = 1 → ‖z'‖ = 1 →
      ((0 ≤ z.re ∧ 0 ≤ z'.re) ∨ (z.re ≤ 0 ∧ z'.re ≤ 0)) → ∀ t : ℝ, t ≠ 0 → |t| ≤ |s| →
      ∀ p ∈ points (f z), ∀ p' ∈ points (f z'), p ≠ Φ t p' := fun {z z'} hz hz' hzz t ht0 ht p hp
      p' hp' h => hsep hz hz' hzz 0 t (by simp) ht (by simp) (fun h' => ht0 h'.2) p hp p' hp'
        (by rw [hΦ.apply_zero]; exact h)
  -- the ends
  have hoff : ∀ {z : ℂ}, ‖z‖ = 1 → z.re = 0 → ∀ {p : Fin d → S}, mk p = f z → ∀ t : ℝ, t ≠ 0 →
      |t| ≤ |s| → ∀ k, HasWindingAt (Φ t (p k)) u (n (Φ t (p k))) := by
    intro z hz hre p hp t ht0 ht k
    obtain ⟨⟨l, σ, hl⟩, ⟨l', σ', hl'⟩⟩ := mem_families_of_end hu hz hre hp k
    refine hn _ (fun j τ h => ?_) fun j τ h => ?_
    · exact hsepa 0 t (by simpa using hεa) ((ht.trans_lt hs).trans_le (min_le_left _ _))
        (by simp) (fun h' => ht0 h'.2) j l τ σ (by rw [hΦ.apply_zero, hl, h])
    · exact hsepb 0 t (by simpa using hεb) ((ht.trans_lt hs).trans_le (min_le_right _ _))
        (by simp) (fun h' => ht0 h'.2) j l' τ σ' (by rw [hΦ.apply_zero, hl', h])
  -- the function of two points
  have hg₁ : ContinuousOn (fun a : ℂ × ℂ => map (Φ s) (f a.2))
      (closedBall 0 1 ×ˢ closedBall 0 1) :=
    ((continuous_map_param (d := d) hΦ.continuous).comp
      (continuous_const.prodMk continuous_id)).comp_continuousOn
      (hf.comp continuous_snd.continuousOn fun _ h => h.2)
  have hf₁ : ContinuousOn (fun a : ℂ × ℂ => f a.1) (closedBall 0 1 ×ˢ closedBall 0 1) :=
    hf.comp continuous_fst.continuousOn fun _ h => h.1
  obtain ⟨G, hGc, hG⟩ := exists_isGlued_resultant (hD.prod hD)
    (fun z hz t ht => (hconv.prod hconv).smul_mem_of_zero_mem (mk_mem_prod h0D h0D) hz ht) hf₁ hg₁
  have hG0 : ∀ {z z' : ℂ}, ‖z‖ = 1 → ‖z'‖ = 1 →
      ((0 ≤ z.re ∧ 0 ≤ z'.re) ∨ (z.re ≤ 0 ∧ z'.re ≤ 0)) → G (z, z') ≠ 0 := by
    intro z z' hz hz' hzz h0
    obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (f z) (map (Φ s) (f z'))
    refine resultant_ne_zero_of_apart ⟨φ, hφ⟩ h₁ h₂ (fun p hp q hq => ?_) ((hG.eq_zero_iff
      (φ := ⟨φ, hφ⟩) (a := (z, z'))
      ⟨mem_closedBall_zero_iff.2 hz.le, mem_closedBall_zero_iff.2 hz'.le⟩ ⟨h₁, h₂⟩).1 h0)
    rw [points_map, Multiset.mem_map] at hq
    obtain ⟨p', hp', rfl⟩ := hq
    exact hapart hz hz' hzz s hs0 le_rfl p hp p' hp'
  have hside : ∀ z w : ℂ, w.re = 0 → (0 ≤ z.re ∧ 0 ≤ w.re) ∨ (z.re ≤ 0 ∧ w.re ≤ 0) :=
    fun z w hw => (le_total 0 z.re).imp (fun h => ⟨h, hw.ge⟩) fun h => ⟨h, hw.le⟩
  have h1 : HasWinding (fun z => G (z, -Complex.I)) (∑ k, n (Φ s (px k))) :=
    hasWinding_pushed_left hG hI.1 hfx (hoff hI.1 (by simp) hfx s hs0 le_rfl)
  have h2 : HasWinding (fun z => G (Complex.I, z)) (∑ k, n (Φ (-s) (py k))) :=
    hasWinding_pushed_right hΦ hs0 hG hI.2 hfy (fun z hz t t' ht ht' htt ht0 w hw k =>
      hsep hz hI.2 (hside z _ (by simp)) t t' ht ht' htt ht0 w hw _
        (hfy ▸ mem_points_mk.2 ⟨k, rfl⟩)) (hoff hI.2 (by simp) hfy (-s) (neg_ne_zero.2 hs0)
          (abs_neg s).le)
  exact hasWinding_selfIncidence_of_diag hΦ hs0 hG
    (fun z hz φ hφ => selfIncidence_ne_zero ha hb hVa.ne_zero hVb.ne_zero hu hz φ hφ)
    (fun z hz t ht0 ht => hapart hz hz ((le_total 0 z.re).imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩)
      t ht0 ht)
    (Index.hasWinding_diag hGc (fun z z' hz hz' h h' => hG0 hz hz' (Or.inl ⟨h, h'⟩))
      (fun z z' hz hz' h h' => hG0 hz hz' (Or.inr ⟨h, h'⟩)) h1 h2) hFR

end IND

end FloerAnalysis
