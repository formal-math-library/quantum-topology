/-
The class of a capped Seifert surface on the exterior of a knot.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.SurfaceClass
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedArcs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCappingFibre

/-!
# The class of a capped Seifert surface on the exterior of a knot

A knot in an oriented 3-manifold bounds a surface, which is capped off inside a closure of the
exterior.  On the exterior the map to the circle dual to the capped surface has the class of every
map of the complement of the knot with the Seifert surface as fibre that turns once, positively,
round the meridians.

## Main results

* `PreferredClosure.sameClassOn_inclM`: the two maps have one class.
-/

open Filter Set Topology
open scoped ContDiff Manifold
open Knot FurtherProofs.InstantonKnot Sutured Sutured.SuturedManifold

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

section Complement

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [T2Space Z]
  {K : Link (𝓡 3) Z 1} {T : Tube K} {F : Set Z}

/-- A surface that meets a tube in radii is kept by the retraction to the exterior. -/
theorem exteriorRetraction_mem_iff (hR : MeetsTubeInRadii T F) (x : K.complement) :
    (T.exteriorRetraction x : Z) ∈ F ↔ (x : Z) ∈ F := by
  obtain ⟨σ, -, -, hσ⟩ := hR
  by_cases hx : (x : Z) ∈ T.exterior
  · exact iff_of_eq (congrArg (· ∈ F) (T.shrink_of_mem_exterior le_rfl hx))
  obtain ⟨i, ⟨t, w⟩, hw, hxw⟩ : ∃ i, ∃ p ∈ (univ ×ˢ Metric.ball (0 : ℂ) 1 : Set (ℝ × ℂ)),
      T i p = x := by
    simpa [Tube.exterior, Tube.openTube] using hx
  obtain rfl := Fin.eq_zero i
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact x.2 (mem_iUnion.2 ⟨0, t, (T.core 0 t).symm.trans hxw⟩)
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
  have h1 : (T.exteriorRetraction x : Z) = T 0 (t, w / ‖w‖) := by
    show T.shrink 1 x = _
    rw [← hxw, T.shrink_apply, Tube.radial, max_eq_right hw1.le, Complex.real_smul]
    congr 2
    push_cast
    ring
  have h2 : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)]
  rw [h1, ← hxw, hσ t _ h2.le, hσ t w hw1.le, h2, Complex.ofReal_one, one_mul, div_eq_iff hn,
    mul_comm]

/-- **Maps to the circle with a Seifert surface as fibre** on the complement of a knot have one
class if they turn once, positively, round the meridian of a tube. -/
theorem sameClassOn_complement (hF : IsSeifertSurface K F) (hR : MeetsTubeInRadii T F)
    {f f' : C(K.complement, Circle)} (hf : ∀ x, f x = 1 ↔ (x : Z) ∈ F)
    (hf' : ∀ x, f' x = 1 ↔ (x : Z) ∈ F)
    {c : C(Circle, K.complement)} (hc : ∀ z : Circle, (c z : Z) = T 0 (0, z))
    (h1 : Circle.degree (f.comp c) = 1) (h1' : Circle.degree (f'.comp c) = 1) :
    SameClassOn univ (fun x => (f x : ℂ)) fun x => (f' x : ℂ) := by
  obtain ⟨σ, -, -, hσ⟩ := hR
  have hz (z : Circle) : (c z : Z) ∈ F ↔ z = σ 0 := by
    rw [hc, hσ 0 z z.norm_coe.le, z.norm_coe, Complex.ofReal_one, one_mul, Circle.coe_inj]
  have hlim : Tendsto (fun s : ℝ => c (σ 0 * Circle.exp s)) (𝓝 0) (𝓝 (c (σ 0))) := by
    have : Continuous fun s : ℝ => c (σ 0 * Circle.exp s) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨h2, h3⟩ := eventually_im_of_degree_eq_one h1 fun z => (hf (c z)).trans (hz z)
  obtain ⟨h2', h3'⟩ := eventually_im_of_degree_eq_one h1' fun z => (hf' (c z)).trans (hz z)
  refine sameClassOn_of_isSurfaceAt (F := Subtype.val ⁻¹' F) (p := c (σ 0))
    (fun p hp => (hF.2.1 p ⟨hp, p.2⟩).restrict) ?_ (by fun_prop) (fun x => (f x).norm_coe)
    (by fun_prop) (fun x => (f' x).norm_coe) (fun x => Circle.coe_eq_one.trans (hf x))
    (fun x => Circle.coe_eq_one.trans (hf' x)) ((hz _).2 rfl)
    ((hlim.mono_left nhdsWithin_le_nhds).frequently (h2.and h2').frequently)
    ((hlim.mono_left nhdsWithin_le_nhds).frequently (h3.and h3').frequently)
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  refine (congrArg IsPreconnected (Set.ext fun x => ?_)).mpr hF.isPreconnected_diff
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨hy, y.2⟩, fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩⟩

end Complement

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {Z : Type} [TopologicalSpace Z]
  [T2Space Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Link (𝓡 3) Z 1} {T : Tube K} {j : M → Z} {F : Set Z}
  {a : C(unitInterval, C.T)} {θ : Y → ℂ}

/-- The capped Seifert surface meets the exterior in the Seifert surface. -/
theorem inclM_eq_one_iff (h : IsCappedFibre C T j F a θ) (hγ : γ.tori = ∅) (x : M) :
    θ (C.inclM x) = 1 ↔ j x ∈ F := by
  refine ⟨fun hx => ?_, fun hx => (h.eq_one_iff _).2 ⟨.inl x, hx, rfl⟩⟩
  obtain ⟨x', hx', he⟩ := (h.eq_one_iff _).1 hx
  obtain ⟨f, u, hh, -⟩ := exists_isHeight_eq hγ
  obtain ⟨x', hx', hs, he⟩ : ∃ x' ∈ cappedPieces C j F a,
      piecesHeight f u x' = piecesHeight f u (.inl x) ∧ pieces C (.refl C.T) x' = C.inclM x := by
    rcases (isFolding_pieces hh C (.refl C.T)).height x' (.inl x) he with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x', hx', h1, he⟩
    · obtain ⟨x'', h3, h4, h5⟩ := h.exists_height_eq hh hx' (.inl h1) (.inr rfl)
      exact ⟨x'', h3, h4.trans h2.symm, h5.trans he⟩
    · obtain ⟨x'', h3, h4, h5⟩ := h.exists_height_eq hh hx' (.inr h1) (.inl rfl)
      exact ⟨x'', h3, h4.trans h2.symm, h5.trans he⟩
  have hg := (pieces_eq_iff hh C _ hs).1 he
  rcases x' with x' | p
  · obtain rfl : x' = x := hg
    exact hx'
  · obtain ⟨i, z, hp, rfl⟩ := hg
    exact h.collar_mem (abs_le.2 p.1.2) (hp ▸ hx')

/-- **The class of a capped Seifert surface** on the exterior of a knot is that of any map to the
circle with the Seifert surface as fibre that turns once, positively, round the meridians. -/
theorem sameClassOn_inclM (h : C.IsSeifertCapping K j F θ oZ) {η : Z → ℂ}
    (hη : ContinuousOn η K.carrierᶜ) (hη1 : ∀ y ∉ K.carrier, ‖η y‖ = 1)
    (hηF : ∀ y ∉ K.carrier, η y = 1 ↔ y ∈ F) {T' : Tube K} (hT' : T'.PreservesOrientation oZ)
    (hηT : TurnsPositively T' (Subtype.val : T'.exterior → Z) fun x => η x) :
    SameClassOn univ (θ ∘ C.inclM) (η ∘ j) := by
  obtain ⟨T, a, -, -, -, -, ha, hT, hg, -, -, -⟩ := exists_isCappedFibre_of_isSeifertCapping h
  obtain ⟨-, hj, -, -, -, -, hγ, -⟩ := isKnotExterior_of_isSeifertCapping h
  have hR : MeetsTubeInRadii T F := ha.exists_radius
  obtain ⟨f, hf⟩ := exists_extension_complement hj ha.range_incl
    (ha.isCircleMap.1.continuous.comp C.inclM.continuous) fun _ => ha.isCircleMap.2 _
  let r : C(K.complement, K.complement) := T.exteriorInclusion.comp T.exteriorRetraction
  have hfr (x : K.complement) (y : M) (hxy : x.1 = j y) : f.comp r x = θ (C.inclM y) := by
    refine hf _ y (Eq.trans ?_ hxy)
    exact T.shrink_of_mem_exterior le_rfl (hxy ▸ ha.range_incl.le ⟨y, rfl⟩)
  have hfF (x : K.complement) : f.comp r x = 1 ↔ (x : Z) ∈ F := by
    obtain ⟨y, hy⟩ := ha.range_incl.ge (T.exteriorRetraction x).2
    rw [← exteriorRetraction_mem_iff hR, ← hy, ← inclM_eq_one_iff ha hγ, ← Circle.coe_eq_one]
    exact iff_of_eq (congrArg (· = 1) (hf (r x) y hy.symm))
  let f' : C(K.complement, Circle) := ⟨fun x => ⟨η x, mem_sphere_zero_iff_norm.2 (hη1 x x.2)⟩,
    (continuousOn_iff_continuous_domRestrict.1 hη).subtype_mk _⟩
  let c (T : Tube K) : C(Circle, K.complement) :=
    ⟨fun z => ⟨T 0 (0, z), T.mem_complement 0 _ z.coe_ne_zero⟩,
      ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have h1 := degree_eq_one_of_turnsPositively ha.range_incl hfr hg (c := c T) fun _ => rfl
  have h1' : Circle.degree (f'.comp (c T)) = 1 :=
    (degree_meridian_eq hT hT' (fun _ => rfl) (fun _ => rfl) f').trans
      (degree_eq_one_of_turnsPositively Subtype.range_val (fun x y hxy => congrArg η hxy) hηT
        (c := c T') fun _ => rfl)
  have hm (x : M) : j x ∈ K.complement :=
    T.exterior_subset_coe_complement (ha.range_incl ▸ mem_range_self x)
  exact ((sameClassOn_complement ha.isSeifertSurface hR hfF
    (fun x => Circle.coe_eq_one.symm.trans (hηF x x.2)) (c := c T) (fun _ => rfl) h1 h1').comp
      (hj.continuous.subtype_mk hm).continuousOn (mapsTo_univ _ _)).congr
        (fun x _ => hfr _ x rfl) fun _ _ => rfl

/-- The class does not change under a map of the manifold that is the identity off a tube. -/
theorem sameClassOn_inclM_of_eqOn (h : C.IsSeifertCapping K j F θ oZ) {η : Z → ℂ}
    (hη : ContinuousOn η K.carrierᶜ) (hη1 : ∀ y ∉ K.carrier, ‖η y‖ = 1)
    (hηF : ∀ y ∉ K.carrier, η y = 1 ↔ y ∈ F) {T' : Tube K} (hT' : T'.PreservesOrientation oZ)
    (hηT : TurnsPositively T' (Subtype.val : T'.exterior → Z) fun x => η x) {Ξ : Z → Z}
    (hΞ : Continuous Ξ) (hK : ∀ y ∉ K.carrier, Ξ y ∉ K.carrier) {S : Tube K}
    (hS : ∀ y ∈ S.exterior, Ξ y = y) :
    SameClassOn univ (θ ∘ C.inclM) fun x => η (Ξ (j x)) := by
  obtain ⟨T, _, -, -, -, -, ha, -⟩ := exists_isCappedFibre_of_isSeifertCapping h
  have hm (x : M) : j x ∈ K.complement :=
    T.exterior_subset_coe_complement (ha.range_incl ▸ mem_range_self x)
  let s (t : unitInterval) (x : M) : K.complement := S.shrinkHomotopy (t, ⟨j x, hm x⟩)
  have hs : Continuous fun p : unitInterval × M => s p.1 p.2 :=
    S.shrinkHomotopy.continuous.comp (continuous_fst.prodMk
      ((ha.isEmbedding_incl.continuous.comp continuous_snd).subtype_mk _))
  -- pushing the exterior off the tube does not change the classes
  have key {ζ : K.complement → ℂ} (hζ : Continuous ζ) (h1 : ∀ y, ‖ζ y‖ = 1) :
      SameClassOn univ (fun x => ζ ⟨j x, hm x⟩) fun x => ζ (s 1 x) :=
    (SameClassOn.of_continuous (F := fun (t : unitInterval) x => ζ (s t x)) (hζ.comp hs)
      (fun _ _ => h1 _) 0 1).congr
        (fun x _ => congrArg ζ (Subtype.ext (S.shrink_zero _))) fun _ _ => rfl
  have hη' := continuousOn_iff_continuous_domRestrict.1 hη
  refine (sameClassOn_inclM h hη hη1 hηF hT' hηT).trans
    ((key hη' fun y => hη1 y y.2).trans ?_)
  refine ((key (ζ := fun y => η (Ξ y)) (hη.comp_continuous (hΞ.comp continuous_subtype_val)
    fun y => hK y y.2) fun y => hη1 _ (hK y y.2)).congr (fun _ _ => rfl) fun x _ => ?_).symm
  exact congrArg η (hS _ (S.shrink_one_mem_exterior (hm x)))

end ComplementaryLemmas.PreferredClosure
