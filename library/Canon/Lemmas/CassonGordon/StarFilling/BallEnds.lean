/-
The periods at the ends of a gadget with a ball centre.
-/
import Canon.Lemmas.CassonGordon.StarFilling.BallCover
import Canon.Lemmas.CassonGordon.StarFilling.SphereLoops
import Canon.Lemmas.CassonGordon.Gadget.End.Tube

/-!
# The periods at the ends of a gadget with a ball centre

The end beyond a level consists of the distant points of the centre and of the points of the legs
with long second coordinate or close to the origin.  It is read by the circles round the second
coordinates, which become the circles round the three centres of the discs on a large sphere, and
by the circles of the centre over them; on a leg the second period is `b / m` times the first.

## Main definitions

* `CassonGordon.BallCoords.endPart`: the end.

## Main results

* `CassonGordon.BallCoords.periods_endPart`: its periods.
-/

open Set Function Topology Manifold AlgebraicTopology
open Knot.CassonGordon.SquareSurface (pairEquiv)
open Knot.PretzelCover (disc sphereTwo)
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]
  {K : Centre L C} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction G W]
  {X : Type} [TopologicalSpace X] (Γ : Gadget K W) (j : C(W, X))

namespace BallCoords

variable {σ : ℝ} {m : Fin 3 → ℕ} (D : BallCoords K σ m)

/-- **The end** beyond the level `R` and within `ε` of the corners. -/
def endPart (R ε : ℝ) : Set X :=
  D.centreMap Γ j '' {p | R < ballRadius (p.1 : ℂ × ℝ)} ∪
    ⋃ i, Γ.legIn j i '' ((L i).inner ε ∪ (L i).outer R)

/-- The end is open. -/
theorem isOpen_endPart (hj : IsOpenEmbedding j) (R ε : ℝ) : IsOpen (D.endPart Γ j R ε) := by
  refine ((D.isOpenEmbedding_centreMap Γ j hj).isOpenMap _ ?_).union
    (isOpen_iUnion fun i => (Γ.isLocalHomeomorph_legIn j hj i).isOpenMap _ (.union ?_ ?_))
  · exact isOpen_lt continuous_const
      (continuous_ballRadius.comp (continuous_subtype_val.comp continuous_fst))
  · exact isOpen_lt continuous_subtype_val.norm continuous_const
  · exact isOpen_lt continuous_const (Leg.contDiff_snd.continuous.comp continuous_subtype_val).norm

variable {R ε : ℝ}

/-- **The end on a leg.** -/
theorem endPart_inter_legSet (hj : IsOpenEmbedding j) (hR : D.level ≤ R)
    (hsurj : ∀ i, Surjective (L i).char) (i : Fin 3) :
    D.endPart Γ j R ε ∩ Γ.legSet j i = Γ.legIn j i '' ((L i).inner ε ∪ (L i).outer R) := by
  refine subset_antisymm ?_ (subset_inter ((subset_iUnion (fun k => Γ.legIn j k '' ((L k).inner ε ∪ (L k).outer R)) i).trans
    subset_union_right)
    ((image_subset_range _ _).trans (Γ.range_legIn j (hsurj i)).subset))
  rintro y ⟨hy, hyi⟩
  rcases hy with ⟨p, hp, rfl⟩ | hy
  · obtain ⟨v, e⟩ := (Γ.range_legIn j (hsurj i)).symm.subset hyi
    obtain ⟨hv, rfl⟩ := D.mem_region_of_legIn_eq Γ j hj i e
    refine ⟨v, Or.inr ?_, e⟩
    have h : R < ballRadius ((D.coords (K.arm i v)).1 : ℂ × ℝ) := hp
    rw [D.coords_arm i hv, D.lt_ballRadius_regionPos i R hR] at h
    exact h.trans_eq ((L i).norm_coord_snd hv)
  · obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.1 hy
    rcases eq_or_ne k i with rfl | hki
    · exact mem_image_of_mem _ hv
    · exact absurd hyi (disjoint_left.1 (disjoint_image_of_injective hj.injective
        (Γ.disjoint_leg k i hki)) ((Γ.range_legIn j (hsurj k)).subset (mem_range_self v)))

/-- A closed cochain on the end of a leg whose loop has value zero is exact. -/
theorem mem_coboundariesOn_endPart_inter (hj : IsOpenEmbedding j) (hR : D.level ≤ R)
    (hsurj : ∀ i, Surjective (L i).char) (hε : 0 < ε) (hεR : ε ≤ R) {R' : ℝ} (hR' : R < R')
    {i : Fin 3} (hN : (L i).order ≠ 1) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn (D.endPart Γ j R ε ∩ Γ.legSet j i) 1)
    (h0 : loopValue ((Γ.legIn j i).comp ((L i).planeLoop 0 continuous_const (R' : ℂ)
      (Complex.ofReal_ne_zero.2 ((hε.trans_le hεR).trans hR').ne') 1)) η = 0) :
    η ∈ coboundariesOn (D.endPart Γ j R ε ∩ Γ.legSet j i) 1 := by
  rw [D.endPart_inter_legSet Γ j hj hR hsurj i, image_union] at hη ⊢
  have hP := Γ.isLocalHomeomorph_legIn j hj i
  have hfib := Γ.legIn_eq_iff j hj i
  obtain ⟨a, ha⟩ := mem_coboundariesOn_succ.1
    (Leg.cocyclesOn_image_inner_le _ hP hfib hN hε (cocyclesOn_anti subset_union_left 1 hη))
  obtain ⟨b, hb⟩ := mem_coboundariesOn_succ.1 (Leg.mem_coboundariesOn_image_outer _ hP hfib
    (hε.le.trans hεR) hR' (cocyclesOn_anti subset_union_right 1 hη) h0)
  obtain ⟨c, hc, -, -⟩ := exists_primitive_union
    (hP.isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const))
    (hP.isOpenMap _ (isOpen_lt continuous_const
      (Leg.contDiff_snd.continuous.comp continuous_subtype_val).norm))
    hη ha hb fun τ hτ => by
      exfalso
      obtain ⟨⟨v, hv, e⟩, h2⟩ := hτ (stdSimplex.vertex 0)
      rw [← e] at h2
      have h3 : v ∈ (L i).outer R :=
        (Leg.preimage_image_eq _ hfib (Leg.smul_mem_outer R)).subset h2
      have h4 : R < ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ := h3
      have h5 : ‖(v : EuclideanSpace ℝ (Fin 4))‖ < ε := hv
      linarith [Leg.norm_snd_le (v : EuclideanSpace ℝ (Fin 4))]
  exact mem_coboundariesOn_succ.2 ⟨c, hc⟩

variable {R' : ℝ}

/-- A point of a leg with `|z₁| = 2` in the centre. -/
theorem legIn_pairEquiv (i : Fin 3) {u : Circle} {b : ℂ}
    (hv : pairEquiv ((2 : ℂ) * u, b) ∈ (L i).points)
    (h : ((1 : ℝ), b * (u : ℂ) ^ (-(L i).weight)) ∈ regionDomain) :
    Γ.legIn j i ⟨pairEquiv ((2 : ℂ) * u, b), hv⟩ = D.regionMap Γ j i (⟨_, h⟩, u ^ m i) := by
  have hf : ‖Leg.fst (pairEquiv ((2 : ℂ) * u, b))‖ = 2 := by rw [Leg.fst_pairEquiv]; simp [Circle.norm_coe]
  have hr : pairEquiv ((2 : ℂ) * u, b) ∈ Leg.region := by rw [Leg.mem_region, hf]; norm_num
  have hu : Leg.unit (pairEquiv ((2 : ℂ) * u, b)) = (u : ℂ) := by
    rw [Leg.unit, hf, Leg.fst_pairEquiv]
    push_cast
    exact mul_div_cancel_left₀ _ two_ne_zero
  have hp : (L i).regionPoint hr = ⟨_, h⟩ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show ‖((L i).coord _).1‖ = 1
      rw [(L i).norm_coord_fst hr, hf]
      norm_num
    · show Leg.snd _ * Leg.unit _ ^ (-(L i).weight) = b * (u : ℂ) ^ (-(L i).weight)
      rw [hu, Leg.snd_pairEquiv]
  refine (D.legIn_eq_centreMap Γ j i (v := ⟨_, hv⟩) hr).trans
    (congrArg (D.centreMap Γ j) ((D.coords_arm i hr).trans
      (Prod.ext (show D.regionPos i ((L i).regionPoint hr) = D.regionPos i _ from
        congrArg (D.regionPos i) hp) (Subtype.ext ?_))))
  show ((D.coords (K.arm i _)).2 : ℂ) = ((u ^ m i : Circle) : ℂ)
  rw [D.angle_arm i _ hr, hu, Circle.coe_pow]

/-- A circle of a leg over `|z₁| = 2` at a constant invariant second coordinate. -/
theorem legIn_planeLoop_turn (hc : (R' : ℂ) ≠ 0) (i : Fin 3) (z : Circle)
    (h : ((1 : ℝ), (R' : ℂ) * ((1 : Circle) : ℂ)) ∈ regionDomain) :
    Γ.legIn j i ((L i).planeLoop (fun w => (2 : ℂ) * w) (by fun_prop) (R' : ℂ) hc (L i).weight z) =
      D.regionMap Γ j i (⟨_, h⟩, z ^ m i) := by
  refine (D.legIn_pairEquiv Γ j i (b := (R' : ℂ) * (z : ℂ) ^ (L i).weight) _
    ⟨(one_pos : (0 : ℝ) < 1), mem_univ _⟩).trans
    (congrArg (D.regionMap Γ j i) (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl))
  show (R' : ℂ) * (z : ℂ) ^ (L i).weight * (z : ℂ) ^ (-(L i).weight) = (R' : ℂ) * ((1 : Circle) : ℂ)
  rw [mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero z), add_neg_cancel, zpow_zero, Circle.coe_one]

/-- A circle of a leg round the second coordinate at `|z₁| = 2`. -/
theorem legIn_planeLoop_meridian (hc : (R' : ℂ) ≠ 0) (i : Fin 3) (z : Circle)
    (h : ((1 : ℝ), (R' : ℂ) * (z : ℂ)) ∈ regionDomain) :
    Γ.legIn j i ((L i).planeLoop (fun _ => (2 : ℂ)) continuous_const (R' : ℂ) hc 1 z) =
      D.regionMap Γ j i (⟨_, h⟩, 1) := by
  have e : (L i).planeLoop (fun _ => (2 : ℂ)) continuous_const (R' : ℂ) hc 1 z =
      ⟨pairEquiv ((2 : ℂ) * ((1 : Circle) : ℂ), (R' : ℂ) * (z : ℂ)), Or.inl
        (Leg.ne_zero_of_snd_ne_zero (by
          rw [Leg.snd_pairEquiv]
          exact mul_ne_zero hc (Circle.coe_ne_zero z)))⟩ :=
    Subtype.ext (congrArg pairEquiv (Prod.ext (by simp) (by simp)))
  rw [e]
  refine (D.legIn_pairEquiv Γ j i (u := 1) (b := (R' : ℂ) * (z : ℂ)) _
    ⟨(one_pos : (0 : ℝ) < 1), mem_univ _⟩).trans
    (congrArg (D.regionMap Γ j i) (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (one_pow (m i))))
  show (R' : ℂ) * (z : ℂ) * ((1 : Circle) : ℂ) ^ (-(L i).weight) = (R' : ℂ) * (z : ℂ)
  rw [Circle.coe_one, one_zpow, mul_one]

/-- **The periods at the end.** -/
theorem periods_endPart (hσ : 0 < σ) (hσ1 : σ < 1) (hj : IsOpenEmbedding j)
    (hR : D.level ≤ R) (hε : 0 < ε) (hεR : ε ≤ R) (hm : ∀ i, 0 < m i)
    (hN : ∀ i, (L i).order ≠ 1) (hsurj : ∀ i, Surjective (L i).char) :
    ∃ γ t' : Fin 3 → singularCochain X ℚ 1 →ₗ[ℚ] ℚ,
      (∀ η ∈ cocyclesOn (D.endPart Γ j R ε ∩ Γ.centreSet j) 1,
          ∑ i, γ i η = 0 ∧ ∀ i k, t' i η = t' k η) ∧
        (∀ i, ∀ η ∈ cocyclesOn (D.endPart Γ j R ε ∩ Γ.legSet j i) 1,
          t' i η = (((L i).weight : ℚ) / m i) * γ i η ∧
            (γ i η = 0 → η ∈ coboundariesOn (D.endPart Γ j R ε ∩ Γ.legSet j i) 1)) ∧
          ∀ i, ∀ η ∈ cocyclesOn (Γ.centreSet j ∩ Γ.legSet j i) 1,
            γ i η = 0 ∧ t' i η = D.period Γ j i η := by
  set R' := R + 1 with hR'def
  have hR0 : 0 < R := hε.trans_le hεR
  have hRR' : R < R' := lt_add_one R
  have hlev : D.level ≤ R' := hR.trans hRR'.le
  have hc : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hR0.trans hRR').ne'
  let pt : Circle → regionDomain := fun z =>
    ⟨((1 : ℝ), (R' : ℂ) * (z : ℂ)), (one_pos : (0 : ℝ) < 1), mem_univ _⟩
  let P := Γ.legIn j
  let mer := fun i => (P i).comp ((L i).planeLoop (fun _ => (2 : ℂ)) continuous_const (R' : ℂ) hc 1)
  let tur := fun i => circleLoop (D.regionMap Γ j i) (pt 1)
  -- the large sphere
  let big : C(TripleSphere σ × Circle, X) := (D.centreMap Γ j).comp
    ⟨fun p => (⟨R' • p.1.1, D.smul_mem R' hlev _ p.1.2.1 p.1.2.2⟩, p.2), by fun_prop⟩
  have hbig : ∀ p, big p ∈ D.endPart Γ j R ε ∩ Γ.centreSet j := fun p => by
    refine ⟨Or.inl (mem_image_of_mem _ ?_), (D.range_centreMap Γ j).subset (mem_range_self _)⟩
    show R < ballRadius (R' • p.1.1)
    rw [ballRadius_smul (hR0.trans hRR').le p.1.2.1]
    exact hRR'
  let G₁ : C(TripleSphere σ, X) := big.comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  let dl := discLoop hσ hσ1 D.radius_pos D.radius_lt_one
  have hmer : ∀ i, mer i = G₁.comp (dl i) := fun i => ContinuousMap.ext fun z =>
    (D.legIn_planeLoop_meridian Γ j hc i z (pt z).2).trans
      (congrArg (D.centreMap Γ j) (Prod.ext (Subtype.ext
        (D.regionPos_circle i R' hlev z (pt z).2)) rfl))
  have htur : ∀ i, tur i = big.comp
      ((ContinuousMap.const Circle (dl i 1)).prodMk (ContinuousMap.id Circle)) := fun i =>
    ContinuousMap.ext fun z => congrArg (D.centreMap Γ j) (Prod.ext (Subtype.ext
      (D.regionPos_circle i R' hlev 1 (pt 1).2)) rfl)
  have hend := D.endPart_inter_legSet Γ j (ε := ε) hj hR hsurj
  have hreg := fun i => D.range_regionMap Γ j hj hm (hsurj i)
  refine ⟨fun i => loopValue (mer i), fun i => loopValue (tur i), fun η hη => ⟨?_, fun i k => ?_⟩,
    fun i η hη => ?_, fun i η hη => ?_⟩
  · simp only [hmer]
    exact sum_loopValue_discLoop_eq_zero hσ hσ1 D.radius_pos D.radius_lt_one G₁
      (fun q => hbig _) hη
  · simp only [htur]
    obtain ⟨γp⟩ : Joined (dl i 1) (dl k 1) := by
      have h := joined_discLoop hσ hσ1 D.radius_pos D.radius_lt_one i k
      rwa [Circle.exp_zero] at h
    refine loopValue_eq_of_homotopic (fun z => hbig _) (fun z => hbig _) ⟨{
      toFun := fun p => ⟨big (γp p.1, p.2), hbig _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (by simp [mapInto])
      map_one_left := fun z => Subtype.ext (by simp [mapInto]) }⟩ hη
  · rw [hend i] at hη
    have hηo : η ∈ cocyclesOn (P i '' (L i).outer R) 1 :=
      cocyclesOn_anti (image_mono subset_union_right) 1 hη
    have hout : ∀ (a : ℂ → ℂ) (ha : Continuous a) (n : ℤ) (z : Circle),
        (L i).planeLoop a ha (R' : ℂ) hc n z ∈ (L i).outer R := fun a ha n z => by
      show R < ‖Leg.snd (pairEquiv (_, _))‖
      rw [Leg.snd_pairEquiv, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (hR0.trans hRR').le]
      exact hRR'
    have hsnd : ∀ (a a' : ℂ → ℂ) (ha : Continuous a) (ha' : Continuous a') (n : ℤ),
        loopValue ((P i).comp ((L i).planeLoop a ha (R' : ℂ) hc n)) η =
          loopValue ((P i).comp ((L i).planeLoop a' ha' (R' : ℂ) hc n)) η := fun a a' ha ha' n => by
      refine Leg.loopValue_eq_of_snd_eq (P i) hR0.le (hout a ha n) (hout a' ha' n) (fun z => ?_) hηo
      show Leg.snd (pairEquiv (_, _)) / (‖Leg.snd (pairEquiv (_, _))‖ : ℂ) =
        Leg.snd (pairEquiv (_, _)) / (‖Leg.snd (pairEquiv (_, _))‖ : ℂ)
      rw [Leg.snd_pairEquiv, Leg.snd_pairEquiv]
    -- the turn taken `m` times is the meridian taken `b` times
    have hpow : (P i).comp
        ((L i).planeLoop (fun w => (2 : ℂ) * w) (by fun_prop) (R' : ℂ) hc (L i).weight) =
          (tur i).comp (Circle.zpowMap (m i)) := ContinuousMap.ext fun z =>
      (D.legIn_planeLoop_turn Γ j hc i z (pt 1).2).trans
        (congrArg (D.regionMap Γ j i) (Prod.ext rfl (zpow_natCast z (m i)).symm))
    have hb : (P i).comp ((L i).planeLoop 0 continuous_const (R' : ℂ) hc (L i).weight) =
        ((P i).comp ((L i).planeLoop 0 continuous_const (R' : ℂ) hc 1)).comp
          (Circle.zpowMap (L i).weight) := ContinuousMap.ext fun z => congrArg (P i) (Subtype.ext (by
      show pairEquiv ((0 : ℂ → ℂ) z, _) = pairEquiv ((0 : ℂ → ℂ) ((z ^ (L i).weight : Circle) : ℂ),
        (R' : ℂ) * ((z ^ (L i).weight : Circle) : ℂ) ^ (1 : ℤ))
      rw [zpow_one, Circle.coe_zpow]
      rfl))
    have hkey : (m i : ℚ) * loopValue (tur i) η = ((L i).weight : ℚ) * loopValue (mer i) η := by
      have htmem : ∀ z, tur i z ∈ P i '' ((L i).inner ε ∪ (L i).outer R) := fun z => by
        rw [← hend i, htur i]
        refine ⟨(hbig _).1, ?_⟩
        have h := ((hreg i).subset (circleLoop_mem (D.regionMap Γ j i) (pt 1) z)).2
        rwa [show circleLoop (D.regionMap Γ j i) (pt 1) z = tur i z from rfl, htur i] at h
      calc (m i : ℚ) * loopValue (tur i) η
          = loopValue ((tur i).comp (Circle.zpowMap (m i))) η := by
            rw [loopValue_zpow (tur i) htmem (m i) hη]
            simp
        _ = loopValue ((P i).comp ((L i).planeLoop 0 continuous_const (R' : ℂ) hc (L i).weight))
              η := by
            rw [← hpow]
            exact hsnd _ _ _ _ _
        _ = ((L i).weight : ℚ) * loopValue ((P i).comp
              ((L i).planeLoop 0 continuous_const (R' : ℂ) hc 1)) η := by
            rw [hb]
            exact loopValue_zpow (S := P i '' (L i).outer R) _
              (fun z => mem_image_of_mem _ (hout 0 continuous_const 1 z)) _ hηo
        _ = _ := by
            rw [hsnd 0 (fun _ => (2 : ℂ)) continuous_const continuous_const 1]
    have hm0 : (m i : ℚ) ≠ 0 := by exact_mod_cast (hm i).ne'
    refine ⟨?_, fun h0 => ?_⟩
    · rw [div_mul_eq_mul_div, ← hkey, mul_div_cancel_left₀ _ hm0]
    · refine D.mem_coboundariesOn_endPart_inter Γ j hj hR hsurj hε hεR hRR' (hN i)
        (by rw [hend i]; exact hη) ?_
      exact (hsnd 0 (fun _ => (2 : ℂ)) continuous_const continuous_const 1).trans h0
  · rw [← hreg i] at hη
    refine ⟨?_, D.loopValue_regionMap_eq Γ j i (pt 1) hη⟩
    show loopValue (mer i) η = 0
    rw [show mer i = (D.regionMap Γ j i).comp
        ((⟨pt, by fun_prop⟩ : C(Circle, regionDomain)).prodMk (ContinuousMap.const Circle 1)) from
      ContinuousMap.ext fun z => D.legIn_planeLoop_meridian Γ j hc i z (pt z).2]
    exact loopValue_const_height _ (q := regionBase) (starConvex_regionDomain _) _ 1 hη

end BallCoords

end CassonGordon
