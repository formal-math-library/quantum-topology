/-
Lifts of tetrahedra without corners to the cusp compactification extend to the corners.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Separation
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.HighPoint
import Canon.Lemmas.Topology.SimplexVertices
import Canon.Lemmas.Triangulation.OrderedGluingSpace

/-!
# Lifts of closed tetrahedra

Let a tetrahedron without its corners be mapped to hyperbolic space. If its image in the cusp
compactification extends continuously to a corner, then the map extends to the corner, with a value
in hyperbolic space or at a parabolic fixed point: near the corner the map stays in one translate of
a small ball or of a horoball. So an idealization of a map that is continuous on the whole glued
space has lifts of the closed tetrahedra.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_tendsto_ofPoint`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_closedLift`
-/

noncomputable section

open Filter Topology Set
open scoped MatrixGroups OnePoint

/-- A connected set that is mapped into a union of disjoint open sets is mapped into one of them. -/
theorem IsPreconnected.exists_mapsTo_of_iUnion {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {N : Set α} (hN : IsPreconnected N) (hne : N.Nonempty) {f : α → β}
    (hf : ContinuousOn f N) {V : ι → Set β} (hV : ∀ i, IsOpen (V i))
    (hd : ∀ i j x, x ∈ V i → x ∈ V j → i = j) (h : MapsTo f N (⋃ i, V i)) :
    ∃ i, MapsTo f N (V i) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx₀)
  refine ⟨i, mapsTo_iff_image_subset.2 ((hN.image f hf).subset_left_of_subset_union (hV i)
    (isOpen_iUnion fun j => isOpen_iUnion fun _ : j ≠ i => hV j) ?_ ?_ ⟨f x₀, ⟨x₀, hx₀, rfl⟩, hi⟩)⟩
  · simp only [Set.disjoint_iUnion_right]
    exact fun j hj => Set.disjoint_left.2 fun x hx hx' => hj (hd j i x hx' hx)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
    by_cases hji : j = i
    · exact .inl (hji ▸ hj)
    · exact .inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)

namespace Hyperbolic

/-- Points of hyperbolic space that tend to a parabolic fixed point in the horoball topology tend to
it as a point at infinity. -/
theorem CuspidalHalfSpace.tendsto_idealNhds {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}} {α : Type*} {l : Filter α}
    {s : α → UpperHalfSpace} (h : Tendsto (fun a => ofPoint (Γ := Γ) (s a)) l (𝓝 (ofCusp p))) :
    Tendsto s l (idealNhds p.1) := by
  obtain ⟨A, hA⟩ := exists_moebiusAtInfinity_infty_eq p.1
  have ht : Tendsto (fun a => (A⁻¹ • s a).t) l atTop := by
    refine tendsto_atTop.2 fun c => ?_
    have hc : 0 < max c 1 := zero_lt_one.trans_le (le_max_right c 1)
    have hU := isOpen_insert_horoball (A * dilationMatrix (max c 1) hc) p
      ((moebiusAtInfinity_mul_dilationMatrix A _ hc).trans hA)
    filter_upwards [h (hU.mem_nhds (mem_insert _ _))] with a ha
    rcases ha with ha | ⟨q, hq, e⟩
    · exact (Sum.inl_ne_inr ha).elim
    · obtain rfl : q = s a := Sum.inl_injective e
      rw [horoball_mul_dilationMatrix] at hq
      obtain ⟨r, hr, e⟩ := hq
      rw [← e]
      show c ≤ (A⁻¹ • A • r).t
      rw [inv_smul_smul]
      exact (le_max_left c 1).trans (le_of_lt hr)
  have h1 := SurfaceSubgroups.NearlyFuchsian.tendsto_smul_idealNhds_infty (h := fun _ => 1)
    tendsto_const_nhds ht
  simp only [one_smul] at h1
  have h2 := (tendsto_smul_idealNhds A ∞).comp h1
  rw [← hA]
  refine h2.congr fun a => ?_
  exact smul_inv_smul A (s a)

/-- Translations compose. -/
theorem CuspidalHalfSpace.translate_translate {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (g h : SL(2, ℂ)) (hg : moebius g ∈ Γ) (hh : moebius h ∈ Γ) (x : CuspidalHalfSpace Γ) :
    translate g hg (translate h hh x) =
      translate (g * h) (by rw [map_mul]; exact Γ.mul_mem hg hh) x := by
  rcases x with x | p
  · exact congrArg Sum.inl (DFunLike.congr_fun (map_mul moebius g h).symm x)
  · exact congrArg Sum.inr (Subtype.ext (moebiusAtInfinity_mul g h p.1).symm)

namespace IdealizationData

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : OrderedGluing}
  {φ : K.Space → CuspCompactification Γ} (D : IdealizationData Γ K φ)
  {L : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ)}

/-- The gluing elements carry the closed lifts of paired triangles to each other. -/
theorem exists_translate_eq (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      L t x = CuspidalHalfSpace.ofPoint (D.lift t x)) (f : Fin K.numTet × Fin 4) :
    ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ),
      (∀ x : stdSimplex ℝ (Fin 3), CuspidalHalfSpace.translate g hg
        (L f.1 (stdSimplex.map f.2.succAbove x)) =
          L (K.partner f).1 (stdSimplex.map (K.partner f).2.succAbove x)) ∧
      ∀ j, moebiusAtInfinity g (D.point f.1 (f.2.succAbove j)) =
        D.point (K.partner f).1 ((K.partner f).2.succAbove j) := by
  obtain ⟨g, hg, hgl, hgp⟩ := D.exists_glue f
  refine ⟨g, hg, fun x => ?_, hgp⟩
  refine congrFun (Continuous.ext_on
    CompleteStructure.isPreconnected_and_dense_interior_stdSimplex.2
    ((CuspidalHalfSpace.translate g hg).continuous.comp
      ((L f.1).continuous.comp (stdSimplex.continuous_map _)))
    ((L (K.partner f).1).continuous.comp (stdSimplex.continuous_map _)) fun x hx => ?_) x
  have hx' : ∀ j, x ≠ stdSimplex.vertex j :=
    stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 3) ≠ 1 by decide) (hx 0).ne' (hx 1).ne'
  have hm (i : Fin 4) := stdSimplex.map_ne_vertex (Fin.succAbove_right_injective (p := i)) hx'
  show CuspidalHalfSpace.translate g hg (L f.1 _) = L (K.partner f).1 _
  rw [hL _ _ (hm _), hL _ _ (hm _), CuspidalHalfSpace.translate_ofPoint, hgl x hx']

/-- An element of the group carries the corners of closed lifts over one vertex to each other, with
their points at infinity. -/
theorem exists_translate_vertex_eq (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      L t x = CuspidalHalfSpace.ofPoint (D.lift t x)) {t t' : Fin K.numTet} {i i' : Fin 4}
    (h : K.toSpace t (stdSimplex.vertex i) = K.toSpace t' (stdSimplex.vertex i')) :
    ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ), CuspidalHalfSpace.translate g hg
        (L t (stdSimplex.vertex i)) = L t' (stdSimplex.vertex i') ∧
      moebiusAtInfinity g (D.point t i) = D.point t' i' := by
  suffices key : ∀ b, Relation.ReflTransGen K.GlueStep (t, stdSimplex.vertex i) b →
      ∀ j, b.2 = stdSimplex.vertex j → ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ),
        CuspidalHalfSpace.translate g hg (L t (stdSimplex.vertex i)) =
          L b.1 (stdSimplex.vertex j) ∧ moebiusAtInfinity g (D.point t i) = D.point b.1 j from
    key _ (OrderedGluing.toSpace_eq_toSpace_iff.1 h) i' rfl
  intro b hb
  induction hb with
  | refl =>
    intro j hj
    obtain rfl := stdSimplex.vertex_injective hj
    exact ⟨1, by simp, CuspidalHalfSpace.translate_eq_self _ (map_one _) _,
      moebiusAtInfinity_one _⟩
  | @tail b c _ hstep ih =>
    intro j hj
    obtain ⟨s, x⟩ := b
    obtain ⟨s', y⟩ := c
    obtain ⟨f, hf, rfl, hy⟩ := hstep
    obtain rfl : y = stdSimplex.vertex j := hj
    rcases Fin.eq_self_or_eq_succAbove (K.partner (s, f)).2 j with rfl | ⟨n, rfl⟩
    · have h0 (n : Fin 3) : x (f.succAbove n) = 0 := (hy n).symm.trans (by simp)
      have h1 := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_succAbove _ f, show x f = 0 from hf] at h1
      simp [h0] at h1
    · obtain rfl : x = stdSimplex.vertex (f.succAbove n) :=
        stdSimplex.eq_vertex_iff.2 ((hy n).symm.trans (by simp))
      obtain ⟨g₀, hg₀, h₀, h₀'⟩ := ih _ rfl
      obtain ⟨g₁, hg₁, h₁, h₁'⟩ := D.exists_translate_eq hL (s, f)
      have h₂ := h₁ (stdSimplex.vertex n)
      rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at h₂
      refine ⟨g₁ * g₀, by rw [map_mul]; exact Γ.mul_mem hg₁ hg₀, ?_, ?_⟩
      · rw [← CuspidalHalfSpace.translate_translate g₁ g₀ hg₁ hg₀, h₀]
        exact h₂
      · rw [moebiusAtInfinity_mul, h₀']
        exact h₁' n

end IdealizationData

namespace CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **A map that extends to a corner after projection extends to it.** -/
theorem exists_tendsto_ofPoint (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {L : stdSimplex ℝ (Fin 4) → UpperHalfSpace}
    (hL : ContinuousOn L {x | ∀ i, x ≠ stdSimplex.vertex i}) {i : Fin 4}
    {y : CuspidalHalfSpace S.Γ}
    (hy : Tendsto (fun x => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) (L x)))
      (𝓝[≠] stdSimplex.vertex i) (𝓝 (CuspCompactification.mk y))) :
    ∃ z : CuspidalHalfSpace S.Γ, CuspCompactification.mk z = CuspCompactification.mk y ∧
      Tendsto (fun x => CuspidalHalfSpace.ofPoint (L x)) (𝓝[≠] stdSimplex.vertex i) (𝓝 z) := by
  let _ := cuspAction hΓ
  have hcor := stdSimplex.eventually_ne_vertex i
  -- the lift stays in one of the disjoint sets which cover its points
  have hone {ι : Type} {V : ι → Set UpperHalfSpace} (hV : ∀ j, IsOpen (V j))
      (hd : ∀ i j x, x ∈ V i → x ∈ V j → i = j)
      (hs : ∀ᶠ x in 𝓝[≠] (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)), L x ∈ ⋃ j, V j) :
      ∃ j, ∀ᶠ x in 𝓝[≠] (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)), L x ∈ V j := by
    obtain ⟨N, hN, hNs, hNc⟩ := stdSimplex.exists_isPreconnected_subset (hs.and hcor)
    obtain ⟨j, hj⟩ := hNc.exists_mapsTo_of_iUnion (nonempty_of_mem hN)
      (hL.mono fun x hx => (hNs hx).2) hV hd fun x hx => (hNs hx).1
    exact ⟨j, mem_of_superset hN hj⟩
  have hpt (U : Set (CuspidalHalfSpace S.Γ)) (hU : IsOpen U) (hyU : y ∈ U) :
      ∀ᶠ x in 𝓝[≠] (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)), ∃ (q : UpperHalfSpace) (γ : S.Γ),
        CuspidalHalfSpace.ofPoint q ∈ U ∧ γ • q = L x := by
    filter_upwards [hy ((CuspCompactification.isOpenMap_mk hΓ U hU).mem_nhds ⟨y, hyU, rfl⟩)]
      with x ⟨u, hu, e⟩
    rcases u with q | p
    · obtain ⟨γ, hγ, e'⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff q (L x)).1 e
      exact ⟨q, ⟨γ, hγ⟩, hu, e'⟩
    · exact (CuspCompactification.mk_ofCusp_ne_mk_ofPoint _ p e).elim
  rcases y with q | p
  · obtain ⟨U, hU, hdisj⟩ := S.proj_isQuotientCoveringMap.disjoint q
    have hsheet (V : Set UpperHalfSpace) (hV : IsOpen V) (hqV : q ∈ V) (hVU : V ⊆ U) : ∃ γ : S.Γ,
        ∀ᶠ x in 𝓝[≠] (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)), L x ∈ (γ • ·) '' V := by
      refine hone (fun γ => γ.1.toHomeomorph.isOpenMap _ hV) (fun γ δ x => ?_) ?_
      · rintro ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
        exact (inv_mul_eq_one.1 (hdisj (δ⁻¹ * γ) ⟨v, ⟨u, hVU hu, by
          show (δ⁻¹ * γ) • u = v
          rw [mul_smul, inv_smul_eq_iff]
          exact e.symm⟩, hVU hv⟩)).symm
      · filter_upwards [hpt _ (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap _ hV)
          ⟨q, hqV, rfl⟩] with x ⟨r, γ, ⟨r', hr', e⟩, e'⟩
        exact mem_iUnion.2 ⟨γ, r, Sum.inl_injective e ▸ hr', e'⟩
    obtain ⟨γ, hγ⟩ := hsheet _ isOpen_interior (mem_interior_iff_mem_nhds.2 hU) interior_subset
    refine ⟨CuspidalHalfSpace.ofPoint (γ • q), ?_, ?_⟩
    · exact (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨γ⁻¹, S.Γ.inv_mem γ.2,
        inv_smul_smul γ q⟩
    · refine (CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.tendsto _).comp
        (tendsto_nhds.2 fun W hW hqW => ?_)
      obtain ⟨δ, hδ⟩ := hsheet (interior U ∩ (γ • ·) ⁻¹' W)
        (isOpen_interior.inter (hW.preimage γ.1.continuous))
        ⟨mem_interior_iff_mem_nhds.2 hU, hqW⟩ (inter_subset_left.trans interior_subset)
      obtain ⟨x, ⟨u, hu, hux⟩, v, hv, hvx⟩ := (hγ.and hδ).exists
      obtain rfl : γ = δ := (inv_mul_eq_one.1 (hdisj (δ⁻¹ * γ) ⟨v, ⟨u, interior_subset hu, by
        show (δ⁻¹ * γ) • u = v
        rw [mul_smul, inv_smul_eq_iff]
        exact hux.trans hvx.symm⟩, interior_subset hv.1⟩)).symm
      filter_upwards [hδ] with x ⟨v, hv, hvx⟩
      show L x ∈ W
      rw [← hvx]
      exact hv.2
  · have hptT (T : ℝ) (hT : 1 ≤ T) :
        ∀ᶠ x in 𝓝[≠] (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)),
          ∃ γ : S.Γ, L x ∈ h.above hΓ T (γ • p) := by
      have hT0 : 0 < T := one_pos.trans_le hT
      filter_upwards [hpt _ (CuspidalHalfSpace.isOpen_insert_horoball
        (h.coord hΓ p * dilationMatrix T hT0) p
        ((moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ p)))
        (mem_insert _ _)] with x ⟨q, γ, hq, e⟩
      rcases hq with hq | ⟨q', hq', e'⟩
      · exact (Sum.inl_ne_inr hq).elim
      · rw [horoball_mul_dilationMatrix] at hq'
        exact ⟨γ, e ▸ (h.smul_mem_above hΓ T γ p q).2 (Sum.inl_injective e' ▸ hq')⟩
    have hsheet (T : ℝ) (hT : 1 ≤ T) : ∃ r : S.Cusp,
        ∀ᶠ x in 𝓝[≠] (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)), L x ∈ h.above hΓ T r := by
      refine hone (h.isOpen_above hΓ T) (fun r r' x => h.eq_of_mem_above hΓ hT hT) ?_
      filter_upwards [hptT T hT] with x ⟨γ, hγ⟩ using mem_iUnion.2 ⟨_, hγ⟩
    obtain ⟨r, hr⟩ := hsheet 1 le_rfl
    obtain ⟨x, ⟨γ, hγ⟩, hx⟩ := ((hptT 1 le_rfl).and hr).exists
    obtain rfl := h.eq_of_mem_above hΓ le_rfl le_rfl hγ hx
    refine ⟨CuspidalHalfSpace.ofCusp (γ • p), CuspidalHalfSpace.mk_translate _
      (moebius_lift_mem hΓ γ) (Sum.inr p), tendsto_nhds.2 fun W hW hpW => ?_⟩
    obtain ⟨R, hR⟩ := CuspidalHalfSpace.exists_height_subset (h.coord_infty hΓ (γ • p)) hW hpW
    obtain ⟨r, hr'⟩ := hsheet (max R 1) (le_max_right R 1)
    obtain ⟨x, hx, hx'⟩ := (hr.and hr').exists
    obtain rfl := h.eq_of_mem_above hΓ le_rfl (le_max_right R 1) hx hx'
    filter_upwards [hr'] with x ⟨q, hq, e⟩
    show CuspidalHalfSpace.ofPoint (L x) ∈ W
    rw [← e]
    exact hR q ((le_max_left R 1).trans_lt hq)

/-- **Lifts of closed tetrahedra.** If the map of an idealization is continuous on the whole glued
space, then its lifts extend to the corners, and the point of a corner over a cusp is the parabolic
fixed point to which the lift goes. -/
theorem exists_closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ} (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) :
    ∃ L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ),
      (∀ x, CuspCompactification.mk (L x) = φ (K.toSpace t x)) ∧
      (∀ x, (∀ i, x ≠ stdSimplex.vertex i) → L x = CuspidalHalfSpace.ofPoint (D.lift t x)) ∧
      ∀ i p, L (stdSimplex.vertex i) = CuspidalHalfSpace.ofCusp p → D.point t i = p.1 := by
  classical
  have hc : Continuous fun x => φ (K.toSpace t x) :=
    hφ.comp (continuous_quot_mk.comp (Continuous.prodMk_right t))
  have hz (i : Fin 4) : ∃ z : CuspidalHalfSpace S.Γ,
      CuspCompactification.mk z = φ (K.toSpace t (stdSimplex.vertex i)) ∧
      Tendsto (fun x => CuspidalHalfSpace.ofPoint (D.lift t x)) (𝓝[≠] stdSimplex.vertex i)
        (𝓝 z) := by
    obtain ⟨y, hy⟩ := CuspCompactification.surjective_mk
      (φ (K.toSpace t (stdSimplex.vertex i)))
    rw [← hy]
    refine h.exists_tendsto_ofPoint hΓ (D.continuousOn_lift t) ?_
    rw [hy]
    refine (hc.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx using (D.lift_spec t x hx).symm
  choose z hz hzl using hz
  let L (x : stdSimplex ℝ (Fin 4)) : CuspidalHalfSpace S.Γ :=
    if hx : ∃ i, x = stdSimplex.vertex i then z hx.choose
      else CuspidalHalfSpace.ofPoint (D.lift t x)
  have hLv (i : Fin 4) : L (stdSimplex.vertex i) = z i := by
    have hx : ∃ j, (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) = stdSimplex.vertex j := ⟨i, rfl⟩
    rw [show L (stdSimplex.vertex i) = _ from dif_pos hx,
      stdSimplex.vertex_injective hx.choose_spec.symm]
  have hLx (x) (hx : ∀ i, x ≠ stdSimplex.vertex i) :
      L x = CuspidalHalfSpace.ofPoint (D.lift t x) := dif_neg (by simpa using hx)
  refine ⟨⟨L, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_, hLx, fun i p hp => ?_⟩
  · by_cases hx : ∃ i, x = stdSimplex.vertex i
    · obtain ⟨i, rfl⟩ := hx
      refine continuousAt_iff_punctured_nhds.2 ?_
      rw [hLv]
      refine (hzl i).congr' ?_
      filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx using (hLx x hx).symm
    · have hx' : ∀ i, x ≠ stdSimplex.vertex i := by simpa using hx
      have ho := stdSimplex.isOpen_ne_vertex.mem_nhds hx'
      refine ((CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.continuousAt).comp
        ((D.continuousOn_lift t).continuousAt ho)).congr ?_
      filter_upwards [ho] with x hx using (hLx x hx).symm
  · by_cases hx : ∃ i, x = stdSimplex.vertex i
    · obtain ⟨i, rfl⟩ := hx
      exact (congrArg CuspCompactification.mk (hLv i)).trans (hz i)
    · exact (congrArg CuspCompactification.mk (hLx x (by simpa using hx))).trans
        (D.lift_spec t x (by simpa using hx))
  · have hp' : Tendsto (fun x => CuspidalHalfSpace.ofPoint (D.lift t x))
        (𝓝[≠] stdSimplex.vertex i) (𝓝 (CuspidalHalfSpace.ofCusp p)) := by
      rw [← show L (stdSimplex.vertex i) = _ from hp, hLv]
      exact hzl i
    rcases D.tendsto_lift t i with ht | ⟨q, hq⟩
    · exact eq_of_tendsto_idealNhds ht (CuspidalHalfSpace.tendsto_idealNhds hp')
    · have e : CuspidalHalfSpace.ofPoint q = CuspidalHalfSpace.ofCusp p := tendsto_nhds_unique
        ((CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.tendsto _).comp hq) hp'
      exact (Sum.inl_ne_inr e).elim

variable {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ}

/-- The lifts of the closed tetrahedra of an idealization of a continuous map. -/
def closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) :
    C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ) :=
  (h.exists_closedLift hΓ hφ D t).choose

/-- They are lifts. -/
theorem mk_closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)) :
    CuspCompactification.mk (h.closedLift hΓ hφ D t x) = φ (K.toSpace t x) :=
  (h.exists_closedLift hΓ hφ D t).choose_spec.1 x

/-- They extend the lifts of the idealization. -/
theorem closedLift_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4))
    (hx : ∀ i, x ≠ stdSimplex.vertex i) :
    h.closedLift hΓ hφ D t x = CuspidalHalfSpace.ofPoint (D.lift t x) :=
  (h.exists_closedLift hΓ hφ D t).choose_spec.2.1 x hx

/-- They are the only continuous extensions. -/
theorem eq_closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet)
    {L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ)}
    (hL : ∀ x, (∀ i, x ≠ stdSimplex.vertex i) → L x = CuspidalHalfSpace.ofPoint (D.lift t x)) :
    L = h.closedLift hΓ hφ D t :=
  ContinuousMap.coe_injective (Continuous.ext_on isPreconnected_and_dense_interior_stdSimplex.2
    L.continuous (h.closedLift hΓ hφ D t).continuous fun x hx => by
      have hx' := stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 4) ≠ 1 by decide) (hx 0).ne'
        (hx 1).ne'
      rw [hL x hx', h.closedLift_eq hΓ hφ D t x hx'])

/-- A corner that goes to a parabolic fixed point has it as its point at infinity. -/
theorem point_eq_of_closedLift_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hφ : Continuous φ) (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) (i : Fin 4)
    (p : S.Cusp) (hp : h.closedLift hΓ hφ D t (stdSimplex.vertex i) = CuspidalHalfSpace.ofCusp p) :
    D.point t i = p.1 :=
  (h.exists_closedLift hΓ hφ D t).choose_spec.2.2 i p hp

end CompleteStructure.IsCuspCoordinates

end Hyperbolic

end
