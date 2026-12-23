/-
A three-sphere with a second copy of a torus attached as boundary: a compact space charted like a
three-manifold with torus boundary that is not Hausdorff.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusSphere

/-!
# A torus attached to the three-sphere

The solid torus lies in the three-sphere.  Gluing the two along the open solid torus keeps the
boundary torus apart from its image in the sphere.  The result is compact, connected and charted
like a three-manifold whose boundary is that torus and whose interior is the sphere, so it is
orientable; it is not Hausdorff.
-/

open Set Topology Metric AlgebraicTopology
open scoped Manifold EuclideanSpace

namespace BorderedFloer.SolidTorus

noncomputable section

/-- The north pole. -/
def north : Sphere3 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- A linear identification of `ℂ × ℝ` with Euclidean space. -/
def toEuclidean : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The solid torus in the three-sphere. -/
def inSphere (x : Space) : Sphere3 :=
  (stereographic' 3 north).symm (toEuclidean (inThreeSpace x))

/-- The solid torus is embedded continuously in the sphere. -/
theorem continuous_inSphere : Continuous inSphere :=
  (stereographic' 3 north).continuousOn_symm.comp_continuous
    (toEuclidean.continuous.comp isEmbedding_inThreeSpace.continuous) fun x => by simp

/-- The map to the sphere is injective. -/
theorem inSphere_injective : Function.Injective inSphere := fun x y h =>
  isEmbedding_inThreeSpace.injective (toEuclidean.injective
    ((stereographic' 3 north).symm.injOn (by simp) (by simp) h))

/-- Off the boundary torus it is open. -/
theorem isOpen_image_inSphere {U : Set Space} (hU : IsOpen U) :
    IsOpen (inSphere '' (U ∩ {x | ‖(x.1 : ℂ)‖ < 2})) := by
  have h1 := (toEuclidean.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_inThreeSpace).isOpenMap
    _ (hU.preimage continuous_subtype_val)
  have h2 := (stereographic' 3 north).isOpen_image_symm_of_subset_target h1 (by simp)
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨_, ⟨⟨x, hx'⟩, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, hx'⟩, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨hx, hx'⟩, rfl⟩

/-- The point of the sphere, or of the torus kept apart from it. -/
def doubledKey : Space ⊕ Sphere3 → edge ⊕ Sphere3 :=
  Sum.elim (fun x => if h : ‖(x.1 : ℂ)‖ = 2 then Sum.inl ⟨x, h⟩ else Sum.inr (inSphere x)) Sum.inr

/-- The sphere with the torus attached. -/
def Doubled : Type := Quotient (Setoid.ker doubledKey)

instance : TopologicalSpace Doubled :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker doubledKey)))

/-- The class of a point. -/
def doubledMk (x : Space ⊕ Sphere3) : Doubled := Quotient.mk (Setoid.ker doubledKey) x

/-- The projection is a quotient map. -/
theorem isQuotientMap_doubledMk : IsQuotientMap doubledMk := isQuotientMap_quotient_mk'

/-- Two points have one class exactly when they have one key. -/
theorem doubledMk_eq_iff {x y : Space ⊕ Sphere3} :
    doubledMk x = doubledMk y ↔ doubledKey x = doubledKey y :=
  Quotient.eq

/-- The key of a point off the boundary torus. -/
theorem doubledKey_inl {x : Space} (h : ‖(x.1 : ℂ)‖ < 2) :
    doubledKey (Sum.inl x) = Sum.inr (inSphere x) :=
  dif_neg h.ne

/-- The copy of the solid torus is open. -/
theorem isOpenEmbedding_doubled_inl : IsOpenEmbedding fun x => doubledMk (Sum.inl x) := by
  have hinj : Function.Injective fun x => doubledKey (Sum.inl x) := fun x y h => by
    simp only [doubledKey, Sum.elim_inl] at h
    split_ifs at h with hx hy
    · exact congrArg Subtype.val (Sum.inl.inj h)
    · exact inSphere_injective (Sum.inr.inj h)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (isQuotientMap_doubledMk.continuous.comp continuous_inl)
    (fun x y h => hinj (doubledMk_eq_iff.1 h)) fun U hU => ?_
  rw [← isQuotientMap_doubledMk.isOpen_preimage]
  have e : doubledMk ⁻¹' ((fun x => doubledMk (Sum.inl x)) '' U) =
      Sum.inl '' U ∪ Sum.inr '' (inSphere '' (U ∩ {x | ‖(x.1 : ℂ)‖ < 2})) := by
    ext (x | y)
    · simp only [mem_preimage, mem_image, doubledMk_eq_iff]
      constructor
      · rintro ⟨z, hz, h⟩
        exact Or.inl ⟨x, hinj h ▸ hz, rfl⟩
      · rintro (⟨z, hz, h⟩ | ⟨z, -, h⟩)
        · exact ⟨z, hz, by rw [h]⟩
        · exact absurd h (by simp)
    · simp only [mem_preimage, mem_image, doubledMk_eq_iff]
      constructor
      · rintro ⟨z, hz, h⟩
        simp only [doubledKey, Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h with hz'
        exact Or.inr ⟨y, ⟨z, ⟨hz, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.1.2) hz'⟩,
          Sum.inr.inj h⟩, rfl⟩
      · rintro (⟨z, -, h⟩ | ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, h⟩)
        · exact absurd h (by simp)
        · cases h
          exact ⟨z, hz, doubledKey_inl hz'⟩
  rw [e]
  exact (isOpenMap_inl _ hU).union (isOpenMap_inr _ (isOpen_image_inSphere hU))

/-- The copy of the sphere is open. -/
theorem isOpenEmbedding_doubled_inr : IsOpenEmbedding fun y => doubledMk (Sum.inr y) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (isQuotientMap_doubledMk.continuous.comp continuous_inr)
    (fun x y h => Sum.inr.inj (doubledMk_eq_iff.1 h)) fun U hU => ?_
  rw [← isQuotientMap_doubledMk.isOpen_preimage]
  have e : doubledMk ⁻¹' ((fun y => doubledMk (Sum.inr y)) '' U) =
      Sum.inl '' (inSphere ⁻¹' U ∩ {x | ‖(x.1 : ℂ)‖ < 2}) ∪ Sum.inr '' U := by
    ext (x | y)
    · simp only [mem_preimage, mem_image, doubledMk_eq_iff]
      constructor
      · rintro ⟨z, hz, h⟩
        simp only [doubledKey, Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h with hx
        exact Or.inl ⟨x, ⟨show inSphere x ∈ U from Sum.inr.inj h ▸ hz,
          lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2) hx⟩,
          rfl⟩
      · rintro (⟨z, ⟨hz, hz'⟩, h⟩ | ⟨z, -, h⟩)
        · cases h
          exact ⟨inSphere x, hz, (doubledKey_inl hz').symm⟩
        · exact absurd h (by simp)
    · simp only [mem_preimage, mem_image, doubledMk_eq_iff]
      constructor
      · rintro ⟨z, hz, h⟩
        exact Or.inr ⟨y, Sum.inr.inj h ▸ hz, rfl⟩
      · rintro (⟨z, -, h⟩ | ⟨z, hz, h⟩)
        · exact absurd h (by simp)
        · exact ⟨z, hz, by rw [h]⟩
  rw [e]
  exact (isOpenMap_inl _ ((hU.preimage continuous_inSphere).inter
    (isOpen_lt (by fun_prop) continuous_const))).union (isOpenMap_inr _ hU)

/-- The space is compact. -/
theorem compactSpace_doubled : CompactSpace Doubled :=
  Quotient.compactSpace

/-- The space is connected. -/
theorem connectedSpace_doubled : ConnectedSpace Doubled := by
  have := connectedSpace_space
  have : ConnectedSpace Sphere3 := isConnected_iff_connectedSpace.1
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  let x₀ : Space := (⟨0, mem_closedBall_self zero_le_two⟩, 1)
  have e : doubledMk (Sum.inl x₀) = doubledMk (Sum.inr (inSphere x₀)) :=
    doubledMk_eq_iff.2 (doubledKey_inl (by simp [x₀]))
  refine connectedSpace_iff_univ.2 ?_
  have hne : (range (fun x => doubledMk (Sum.inl x)) ∩
      range fun y => doubledMk (Sum.inr y)).Nonempty :=
    ⟨doubledMk (Sum.inl x₀), ⟨x₀, rfl⟩, ⟨inSphere x₀, e.symm⟩⟩
  have h := (isConnected_range isOpenEmbedding_doubled_inl.continuous).union hne
    (isConnected_range isOpenEmbedding_doubled_inr.continuous)
  convert h
  refine (eq_univ_of_forall fun p => ?_).symm
  obtain ⟨x | y, rfl⟩ := isQuotientMap_doubledMk.surjective p
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-- The boundary is the attached torus. -/
theorem boundary_doubled :
    TopManifold.boundary 3 Doubled = (fun x => doubledMk (Sum.inl x)) '' edge := by
  ext p
  obtain ⟨x | y, rfl⟩ := isQuotientMap_doubledMk.surjective p
  · rw [isOpenEmbedding_doubled_inl.injective.mem_set_image, ← boundary_space]
    exact TopManifold.mem_boundary_iff_of_isOpenEmbedding isOpenEmbedding_doubled_inl x
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding isOpenEmbedding_doubled_inr y,
      TopManifold.boundary_eq_empty_of_chartedSpace]
    simp only [mem_empty_iff_false, mem_image, false_iff, not_exists, not_and, doubledMk_eq_iff]
    intro x hx h
    simp [doubledKey, show ‖(x.1 : ℂ)‖ = 2 from hx] at h

/-- The interior is the sphere, so the space is orientable. -/
theorem nonempty_orientation_doubled : Nonempty (TopManifold.Orientation 3 Doubled) := by
  obtain ⟨β⟩ := nonempty_rOrientation_sphere
  let j : Sphere3 → Doubled := fun y => doubledMk (Sum.inr y)
  have hint : TopManifold.manifoldInterior 3 Doubled = range j := by
    ext p
    constructor
    · intro hp
      obtain ⟨x | y, rfl⟩ := isQuotientMap_doubledMk.surjective p
      · have hx : x ∉ edge := fun h => hp (boundary_doubled ▸ mem_image_of_mem _ h)
        exact ⟨inSphere x, (doubledMk_eq_iff.2
          (doubledKey_inl (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2) hx))).symm⟩
      · exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩ _ hb
      rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding isOpenEmbedding_doubled_inr y,
        TopManifold.boundary_eq_empty_of_chartedSpace] at hb
      exact hb
  let e : ↥(TopManifold.manifoldInterior 3 Doubled) ≃ₜ Sphere3 :=
    (Homeomorph.setCongr hint).trans isOpenEmbedding_doubled_inr.isEmbedding.toHomeomorph.symm
  have : T3Space ↥(TopManifold.manifoldInterior 3 Doubled) := e.isEmbedding.t3Space
  obtain ⟨ρ, -⟩ := TopManifold.ROrientation.exists_map_eq e e.isOpenEmbedding β
  refine ⟨⟨fun x => ρ.toFun x, fun x => ?_⟩⟩
  obtain ⟨e', hx, het⟩ := exists_chart_target_eq_univ
    (e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (e x))) (x := x)
    (by simp)
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun y => (ρ.toFun y).span_eq_top) e' hx
  exact ⟨e', hx, het, r, hr, μB, hB, hμB⟩

/-- The space is not Hausdorff. -/
theorem not_t2Space_doubled : ¬ T2Space Doubled := fun _ => by
  let x : ℕ → Space := fun n => (⟨((2 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ), by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]⟩, 1)
  let z : Space := (⟨2, by simp⟩, 1)
  have hx : Filter.Tendsto x Filter.atTop (nhds z) := by
    refine Filter.Tendsto.prodMk_nhds (tendsto_subtype_rng.2 ?_) tendsto_const_nhds
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
  have hlt : ∀ n, ‖((x n).1 : ℂ)‖ < 2 := fun n => by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [x, Complex.norm_real, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 - 1 / ((n : ℝ) + 1) by
      linarith)]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have h1 := (isOpenEmbedding_doubled_inl.continuous.tendsto z).comp hx
  have h2 := ((isOpenEmbedding_doubled_inr.continuous.comp continuous_inSphere).tendsto z).comp hx
  have e : doubledMk (Sum.inl z) = doubledMk (Sum.inr (inSphere z)) :=
    tendsto_nhds_unique (h1.congr fun n => doubledMk_eq_iff.2 (doubledKey_inl (hlt n))) h2
  have := doubledMk_eq_iff.1 e
  simp [doubledKey, z] at this

end

end BorderedFloer.SolidTorus
