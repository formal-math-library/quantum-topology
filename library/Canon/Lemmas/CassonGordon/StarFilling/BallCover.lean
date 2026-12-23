/-
A gadget with a ball centre as a star.
-/
import Canon.Lemmas.CassonGordon.StarFilling.BallCoords
import Canon.Lemmas.CassonGordon.StarFilling.Connecting

/-!
# A gadget with a ball centre as a star

In a space containing a gadget with a ball centre, the centre and the legs form a star: the centre
has the cohomology of the circle, which is that of every region, and the legs have none in degrees
one and two.  The group keeps the parts and the periods of the regions.

## Main definitions

* `CassonGordon.BallCoords.period`: the period of a region along the circle.

## Main results

* `CassonGordon.BallCoords.exists_isStarCover`.
* `CassonGordon.BallCoords.period_smul`, `mapsTo_smul_centreSet`, `Gadget.mapsTo_smul_legSet`.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]
  {K : Centre L C} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction G W]
  {X : Type} [TopologicalSpace X] (Γ : Gadget K W) (j : C(W, X))

/-- An element of the group maps each leg to itself. -/
theorem Gadget.mapsTo_smul_legSet [MulAction G X] (hg : ∀ (g : G) w, j (g • w) = g • j w) (g : G)
    (i : Fin 3) : MapsTo (g • ·) (Γ.legSet j i) (Γ.legSet j i) := by
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  show g • j (Γ.leg i q) ∈ _
  rw [← hg, ← Γ.leg_smul]
  exact mem_image_of_mem _ (mem_range_self _)

namespace BallCoords

variable {σ : ℝ} {m : Fin 3 → ℕ} (D : BallCoords K σ m)

/-- The middle point of the coordinates of a region. -/
def regionBase : regionDomain := ⟨((1 : ℝ), 0), (one_pos : (0 : ℝ) < 1), mem_univ _⟩

/-- **The period of a region** along the circle. -/
def period (i : Fin 3) : singularCochain X ℚ 1 →ₗ[ℚ] ℚ :=
  loopValue (circleLoop (D.regionMap Γ j i) regionBase)

/-- The circles of a region have one period. -/
theorem loopValue_regionMap_eq (i : Fin 3) (p : regionDomain) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn (range (D.regionMap Γ j i)) 1) :
    loopValue (circleLoop (D.regionMap Γ j i) p) η = D.period Γ j i η := by
  refine loopValue_circleLoop_eq _ ⟨{
    toFun := fun s => starSegment (starConvex_regionDomain p) (s, regionBase)
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp [starSegment])
    target' := Subtype.ext (by simp [starSegment]) }⟩ hη

/-- The circles of the centre over two positions have the same values. -/
theorem loopValue_centreMap_eq (q q' : D.domain) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn (range (D.centreMap Γ j)) 1) :
    loopValue (circleLoop (D.centreMap Γ j) q) η = loopValue (circleLoop (D.centreMap Γ j) q') η := by
  have hz : ∀ x : D.domain, Joined (⟨0, D.zero_mem⟩ : D.domain) x := fun x => ⟨{
    toFun := fun s => starSegment D.starConvex (s, x)
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp [starSegment])
    target' := Subtype.ext (by simp [starSegment]) }⟩
  exact loopValue_circleLoop_eq _ ((hz q).symm.trans (hz q')) hη

/-- **A gadget with a ball centre is a star.** -/
theorem exists_isStarCover (hj : IsOpenEmbedding j) (hm : ∀ i, 0 < m i)
    (hN : ∀ i, (L i).order ≠ 1) (hsurj : ∀ i, Surjective (L i).char) :
    ∃ Θ : singularCochain X ℚ 1,
      IsStarCover (Γ.centreSet j) (Γ.legSet j) Θ (D.period Γ j) := by
  have hΦ := D.isOpenEmbedding_centreMap Γ j hj
  have hA := D.range_centreMap Γ j
  have hT : StarConvex ℝ (((⟨0, D.zero_mem⟩ : D.domain)) : ℂ × ℝ) D.domain := D.starConvex
  have hreg := fun i => D.range_regionMap Γ j hj hm (hsurj i)
  -- the angle class
  obtain ⟨θ₀, hθ⟩ := singularCohomologyB.exists_mk_eq
    ((singularCohomologyOneCircle ℚ ℚ).symm 1)
  have hθ1 : loopValue (ContinuousMap.id Circle) (θ₀ : singularCochain Circle ℚ 1) = 1 := by
    have h := congrArg (singularCohomologyOneCircle ℚ ℚ) hθ
    rw [LinearEquiv.apply_symm_apply, singularCohomologyOneCircle_mk] at h
    rw [loopValue_apply, singularCochainMap_id]
    exact h
  let e := hΦ.isEmbedding.toHomeomorph
  let r : C(range (D.centreMap Γ j), Circle) := ⟨fun y => (e.symm y).2, by fun_prop⟩
  set Θ := extendByZero (range (D.centreMap Γ j))
    (singularCochainMap ℚ ℚ 1 r (θ₀ : singularCochain Circle ℚ 1)) with hΘ
  have hres : singularCochainMap ℚ ℚ 1 (subsetInclusion (range (D.centreMap Γ j))) Θ =
      singularCochainMap ℚ ℚ 1 r (θ₀ : singularCochain Circle ℚ 1) :=
    singularCochainMap_subsetInclusion_extendByZero _
  have hΘc : Θ ∈ cocyclesOn (Γ.centreSet j) 1 := by
    rw [← hA, mem_cocyclesOn, isVanishingOn_iff_restriction_eq_zero (R := ℚ),
      singularCochainMap_singularCoboundary, hres, ← singularCochainMap_singularCoboundary,
      mem_singularCocycles_iff.1 θ₀.2, map_zero]
  have hΘ1 : ∀ q, loopValue (circleLoop (D.centreMap Γ j) q) Θ = 1 := fun q => by
    rw [show circleLoop (D.centreMap Γ j) q = (subsetInclusion (range (D.centreMap Γ j))).comp
      (mapInto (circleLoop (D.centreMap Γ j) q) (circleLoop_mem _ q)) from rfl,
      ← loopValue_singularCochainMap, hres, loopValue_singularCochainMap]
    rw [show r.comp (mapInto (circleLoop (D.centreMap Γ j) q) (circleLoop_mem _ q)) =
      ContinuousMap.id Circle from ContinuousMap.ext fun z =>
        congrArg Prod.snd (e.symm_apply_apply (q, z)), hθ1]
  have hregΘ : ∀ i p, loopValue (circleLoop (D.regionMap Γ j i) p) Θ = 1 := fun i p => by
    rw [← hΘ1 (D.regionPos i p)]
    rfl
  refine ⟨Θ, ⟨hj.isOpenMap _ Γ.isOpenEmbedding_centre.isOpen_range,
    fun i => hj.isOpenMap _ (Γ.isOpenEmbedding_leg i).isOpen_range,
    fun i k hik => disjoint_image_of_injective hj.injective (Γ.disjoint_leg i k hik),
    ?_, fun i => ?_, hΘc, fun i => ?_, fun η hη i k => ?_, fun i η hη => ?_,
    fun i η hη => ?_⟩⟩
  · rw [← hA]
    exact cocyclesOn_range_circle_le hΦ hT
  · rw [← Γ.range_legIn j (hsurj i)]
    exact Leg.cocyclesOn_range_le _ (Γ.isLocalHomeomorph_legIn j hj i)
      (Γ.legIn_eq_iff j hj i) (hN i) (Or.inr rfl)
  · exact hregΘ i regionBase
  · rw [← hA] at hη
    exact D.loopValue_centreMap_eq Γ j (D.regionPos i regionBase) (D.regionPos k regionBase) hη
  · refine loopValue_eq_zero (S := Γ.legSet j i) (fun z => ?_) ?_
    · exact ((hreg i).subset (circleLoop_mem _ regionBase z)).2
    · rw [← Γ.range_legIn j (hsurj i)] at hη ⊢
      exact Leg.cocyclesOn_range_le _ (Γ.isLocalHomeomorph_legIn j hj i)
        (Γ.legIn_eq_iff j hj i) (hN i) (Or.inl rfl) hη
  · rw [← hreg i] at hη ⊢
    refine mem_coboundariesOn_of_circleLoop (D.regionMap Γ j i) (D.isEmbedding_regionMap Γ j hj i)
      (q := regionBase) (starConvex_regionDomain _) (Submodule.sub_mem _ hη
        (Submodule.smul_mem _ _ (cocyclesOn_anti ((hreg i).subset.trans inter_subset_left) 1 hΘc))) ?_
    show loopValue _ (η - D.period Γ j i η • Θ) = 0
    rw [map_sub, map_smul, hregΘ i regionBase, smul_eq_mul, mul_one]
    exact sub_self _

variable [MulAction G X] [ContinuousConstSMul G X]

omit [ContinuousConstSMul G X] in
include D in
/-- An element of the group maps the centre to itself. -/
theorem mapsTo_smul_centreSet (hg : ∀ (g : G) w, j (g • w) = g • j w) (g : G) :
    MapsTo (g • ·) (Γ.centreSet j) (Γ.centreSet j) := by
  rintro y hy
  obtain ⟨p, rfl⟩ := (D.range_centreMap Γ j).symm.subset hy
  show g • D.centreMap Γ j p ∈ _
  rw [D.smul_centreMap Γ j hg]
  exact (D.range_centreMap Γ j).subset (mem_range_self _)

/-- **The group keeps the periods of the regions.** -/
theorem period_smul (hj : IsOpenEmbedding j) (hm : ∀ i, 0 < m i)
    (hsurj : ∀ i, Surjective (L i).char) (hg : ∀ (g : G) w, j (g • w) = g • j w) (g : G)
    (i : Fin 3) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn (Γ.centreSet j ∩ Γ.legSet j i) 1) :
    D.period Γ j i
        (singularCochainMap ℚ ℚ 1 ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) η) =
      D.period Γ j i η := by
  rw [← D.range_regionMap Γ j hj hm (hsurj i)] at hη
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (D.twist g)
  rw [period, loopValue_singularCochainMap]
  have hmem : ∀ z, ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)).comp
      (circleLoop (D.regionMap Γ j i) regionBase) z =
        D.regionMap Γ j i (regionBase, D.twist g * z) := fun z =>
    D.smul_centreMap Γ j hg g _
  refine loopValue_eq_of_homotopic (fun z => (hmem z).symm ▸ mem_range_self _)
    (circleLoop_mem _ _) ⟨{
    toFun := fun p => ⟨D.regionMap Γ j i (regionBase, Circle.exp ((1 - (p.1 : ℝ)) * θ) * p.2),
      mem_range_self _⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext ?_
    map_one_left := fun z => Subtype.ext ?_ }⟩ hη
  · show _ = (((Homeomorph.smul g : X ≃ₜ X) : C(X, X)).comp _) z
    rw [hmem, ← hθ]
    simp
  · show _ = circleLoop (D.regionMap Γ j i) regionBase z
    simp [circleLoop]

end BallCoords

end CassonGordon
