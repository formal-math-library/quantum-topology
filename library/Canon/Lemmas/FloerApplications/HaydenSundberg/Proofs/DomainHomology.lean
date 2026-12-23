/-
A simply connected domain of four-space with a connected acyclic outside is bounded by a homology
sphere.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SlicedDomain
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.SingularHomology.KnotComplement

/-!
# Homology of regular domains in four-space

Let `0 ≤ f` be a compact regular domain of `E4` that is simply connected, and let `f < 0` be
connected without first homology.  By the tube of the level and Mayer-Vietoris the level is
connected without first homology, and the domain has no second homology.

## Main results

* `FarFloer.HaydenSundberg.exists_levelTube`: the product neighbourhood of the level.
* `FarFloer.HaydenSundberg.nonempty_homotopyEquiv_push`: pushing along the tube.
* `FarFloer.HaydenSundberg.domain_homology`.
-/

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Metric Function Filter
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FarFloer.HaydenSundberg

open SimplyConnectedFour.Forms (H₂)
open SingularHomology

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {f : E4 → ℝ}

/-- **The tube of a regular compact level**: near it the space is the level times an interval,
the function being the height. -/
theorem exists_levelTube (hf : ContDiff ℝ ∞ f) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    {η : ℝ} (hη : 0 < η) (hcpt : IsCompact {x | |f x| ≤ η}) :
    ∃ (δ : ℝ) (T : ℝ × {x | f x = 0} → E4) (π : {x | |f x| < δ} → {x | f x = 0}),
      0 < δ ∧ δ ≤ η ∧ Continuous T ∧ Continuous π ∧
      (∀ z, T (0, z) = z.1) ∧ (∀ q, |q.1| < δ → f (T q) = q.1) ∧
      ∀ x : {x | |f x| < δ}, T (f x, π x) = x := by
  let F : Fin 1 → E4 → ℝ := fun _ => f
  have hZ : Manifold.IsRegularZeroSet (𝓡 4) 3 F := by
    refine ⟨fun _ => hf.contMDiff, fun x _ => BoundarylessManifold.isInteriorPoint,
      by simp, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero (f := (fderiv ℝ f x).toLinearMap)
      (fun h => hreg x (hx 0) (ContinuousLinearMap.coe_injective h)) (w 0)
    refine ⟨v, fun l => ?_⟩
    rw [mfderiv_eq_fderiv, Subsingleton.elim l 0]
    exact hv
  let _ := hZ.chartedSpace
  have hset : ∀ d : ℝ, {x : E4 | ∀ l : Fin 1, |F l x| ≤ d} = {x | |f x| ≤ d} := fun d =>
    Set.ext fun x => ⟨fun h => h 0, fun h _ => h⟩
  obtain ⟨δ, T, hδ, hδη, hT, hT0, hTloc, hTinj, hTim, hTf⟩ := hZ.exists_tube hη
    (by rw [hset]; exact hcpt) fun x _ => BoundarylessManifold.isInteriorPoint
  let D : Set ((Fin 1 → ℝ) × Manifold.zeroSet F) := {q | ∀ l, |q.1 l| < δ}
  let T' : D → {x | |f x| < δ} := fun q => ⟨T q.1, by
    show |F 0 (T q.1)| < δ
    rw [hTf q.1 q.2 0]
    exact q.2 0⟩
  have hbij : Bijective T' := by
    refine ⟨fun a b h => Subtype.ext (hTinj a.2 b.2 (congrArg Subtype.val h)), fun x => ?_⟩
    have hx : x.1 ∈ {x | ∀ l, |F l x| < δ} := fun _ => x.2
    rw [← hTim] at hx
    obtain ⟨q, hq, hqx⟩ := hx
    exact ⟨⟨q, hq⟩, Subtype.ext hqx⟩
  have hopen : IsOpenMap T' := by
    refine IsOpenMap.of_nhds_le fun q => ?_
    obtain ⟨e, hqe, he⟩ := hTloc q.1 q.2
    have h1 : Filter.map T (𝓝 q.1) = 𝓝 (T q.1) := by
      rw [Filter.map_congr (he.eventuallyEq_of_mem (e.open_source.mem_nhds hqe)), he hqe]
      exact e.toOpenPartialHomeomorph.map_nhds_eq hqe
    have hD : D ∈ 𝓝 q.1 := (show IsOpen D by
      have : D = Prod.fst ⁻¹' ⋂ l : Fin 1, {w : Fin 1 → ℝ | |w l| < δ} := by
        ext
        simp [D]
      rw [this]
      exact (isOpen_iInter_of_finite fun l => isOpen_lt (by fun_prop) continuous_const).preimage
        continuous_fst).mem_nhds q.2
    rw [nhds_subtype, nhds_subtype, ← h1]
    intro s hs
    rw [Filter.mem_map, Filter.mem_comap] at hs
    obtain ⟨u, hu, hsub⟩ := hs
    rw [Filter.mem_comap]
    refine ⟨T '' (u ∩ D), Filter.image_mem_map (Filter.inter_mem hu hD), ?_⟩
    rintro y ⟨p, ⟨hpu, hpD⟩, hpy⟩
    have hp : T' ⟨p, hpD⟩ = y := Subtype.ext hpy
    exact hp ▸ hsub (show (⟨p, hpD⟩ : D).1 ∈ u from hpu)
  let e : D ≃ₜ {x | |f x| < δ} := (Equiv.ofBijective T' hbij).toHomeomorphOfContinuousOpen
    ((hT.continuous.comp continuous_subtype_val).subtype_mk _) hopen
  let toZ : Manifold.zeroSet F → {x | f x = 0} := fun z => ⟨z.1, z.2 0⟩
  let ofZ : {x | f x = 0} → Manifold.zeroSet F := fun z => ⟨z.1, fun _ => z.2⟩
  refine ⟨δ, fun q => T (fun _ => q.1, ofZ q.2), fun x => toZ (e.symm x).1.2, hδ, hδη.le,
    hT.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop)), ?_,
    fun z => hT0 (ofZ z), fun q hq => hTf (fun _ => q.1, ofZ q.2) (fun _ => hq) 0, fun x => ?_⟩
  · exact Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp e.symm.continuous))) _
  · have hq := (e.symm x).2
    have h2 : T (e.symm x).1 = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    have h3 := hTf (e.symm x).1 hq 0
    rw [h2] at h3
    have h4 : ((fun _ => f x.1, ofZ (toZ (e.symm x).1.2)) : (Fin 1 → ℝ) × Manifold.zeroSet F) =
        (e.symm x).1 :=
      Prod.ext (funext fun l => by rw [Subsingleton.elim l 0]; exact h3) rfl
    show T _ = _
    rw [h4, h2]

variable {δ : ℝ} {T : ℝ × {x | f x = 0} → E4} {π : {x | |f x| < δ} → {x | f x = 0}}

/-- **Pushing along the tube.**  Sets cut out by values of the function are homotopy equivalent
when a map of the values carries the larger interval into the smaller one and is the identity on
an open set of values that holds all values beyond the tube. -/
theorem nonempty_homotopyEquiv_push (hf : Continuous f) (hT : Continuous T) (hπ : Continuous π)
    (hTf : ∀ q, |q.1| < δ → f (T q) = q.1) (hTπ : ∀ x : {x | |f x| < δ}, T (f x, π x) = x)
    {Iw Is P : Set ℝ} [hw : Iw.OrdConnected] [hs : Is.OrdConnected] (hsw : Is ⊆ Iw) (hP : IsOpen P)
    (hout : ∀ t ∈ Iw, δ ≤ |t| → t ∈ Is ∧ t ∈ P) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hid : ∀ t ∈ Iw ∩ P, φ t = t) (hmap : ∀ t ∈ Iw, |t| < δ → φ t ∈ Is ∧ |φ t| < δ) :
    Nonempty (ContinuousMap.HomotopyEquiv {x // f x ∈ Is} {x // f x ∈ Iw}) := by
  classical
  let G : ℝ × {x // f x ∈ Iw} → E4 := fun p => if h : |f p.2.1| < δ
    then T ((1 - p.1) * f p.2.1 + p.1 * φ (f p.2.1), π ⟨p.2.1, h⟩) else p.2.1
  have hG : Continuous G := by
    let O : Set (ℝ × {x // f x ∈ Iw}) := {p | |f p.2.1| < δ}
    let Q : Set (ℝ × {x // f x ∈ Iw}) := {p | f p.2.1 ∈ P}
    have hcf : Continuous fun p : ℝ × {x // f x ∈ Iw} => f p.2.1 := by fun_prop
    have hO : IsOpen O := isOpen_lt hcf.abs continuous_const
    have hQ : IsOpen Q := hP.preimage hcf
    have hGO : ContinuousOn G O := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : O.domRestrict G = fun p => T ((1 - p.1.1) * f p.1.2.1 + p.1.1 * φ (f p.1.2.1),
          π ⟨p.1.2.1, p.2⟩) := funext fun p => dif_pos p.2
      rw [he]
      exact hT.comp (Continuous.prodMk (by fun_prop) (hπ.comp (by fun_prop)))
    have hGQ : ContinuousOn G Q := by
      refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => ?_
      show G p = p.2.1
      simp only [G]
      split_ifs with h
      · rw [hid _ ⟨p.2.2, hp⟩, show (1 - p.1) * f p.2.1 + p.1 * f p.2.1 = f p.2.1 by ring]
        exact hTπ ⟨p.2.1, h⟩
      · rfl
    refine continuousOn_univ.1 ((hGO.union_of_isOpen hGQ hO hQ).mono fun p _ => ?_)
    by_cases h : |f p.2.1| < δ
    · exact Or.inl h
    · exact Or.inr (hout _ p.2.2 (not_lt.1 h)).2
  have hG0 : ∀ x, G (0, x) = x.1 := fun x => by
    simp only [G]
    split_ifs with h
    · rw [show (1 - (0 : ℝ)) * f x.1 + 0 * φ (f x.1) = f x.1 by ring]
      exact hTπ ⟨x.1, h⟩
    · rfl
  have hseg : ∀ (J : Set ℝ) [J.OrdConnected] (t u : ℝ) (s : I), t ∈ J → u ∈ J →
      (1 - (s : ℝ)) * t + s * u ∈ J := fun J hJ t u s ht hu => by
    have : (1 - (s : ℝ)) * t + s * u ∈ segment ℝ t u :=
      ⟨1 - s, s, by linarith [s.2.2], s.2.1, by ring, by simp⟩
    exact hJ.uIcc_subset ht hu (by rwa [← segment_eq_uIcc])
  have hmem : ∀ (s : I) x, f (G (s, x)) ∈ Iw ∧ (f x.1 ∈ Is → f (G (s, x)) ∈ Is) ∧
      ((s : ℝ) = 1 → f (G (s, x)) ∈ Is) := fun s x => by
    simp only [G]
    split_ifs with h
    · obtain ⟨hm, hm'⟩ := hmap _ x.2 h
      rw [hTf]
      · exact ⟨hseg Iw _ _ s x.2 (hsw hm), fun hx => hseg Is _ _ s hx hm,
          fun hs1 => by rw [hs1]; simpa using hm⟩
      · exact abs_lt.2 (hseg (Ioo (-δ) δ) _ _ s (abs_lt.1 h) (abs_lt.1 hm'))
    · exact ⟨x.2, id, fun _ => (hout _ x.2 (not_lt.1 h)).1⟩
  let i : C({x // f x ∈ Is}, {x // f x ∈ Iw}) :=
    ⟨fun x => ⟨x.1, hsw x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C({x // f x ∈ Iw}, {x // f x ∈ Is}) :=
    ⟨fun x => ⟨G (1, x), (hmem 1 x).2.2 rfl⟩, (hG.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨i, r, ⟨ContinuousMap.Homotopy.symm ?_⟩, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  · exact
      { toFun := fun p => ⟨G (p.1, i p.2), (hmem p.1 _).2.1 p.2.2⟩
        continuous_toFun := (hG.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun x => Subtype.ext (by simpa [i] using hG0 (i x))
        map_one_left := fun x => Subtype.ext (by simp [r]) }
  · exact
      { toFun := fun p => ⟨G (p.1, p.2), (hmem p.1 _).1⟩
        continuous_toFun := (hG.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun x => Subtype.ext (by simpa using hG0 x)
        map_one_left := fun x => Subtype.ext (by simp [i, r]) }

/-- **A simply connected compact regular domain of four-space whose outside is connected without
first homology is bounded by a connected level without first homology and has no second
homology.** -/
theorem domain_homology (hf : ContDiff ℝ ∞ f) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    {η : ℝ} (hη : 0 < η) (hout : ∀ x : E4, 1 ≤ ‖x‖ → f x < -η)
    [SimplyConnectedSpace {x | 0 ≤ f x}] [PathConnectedSpace {x | f x < 0}]
    (hV : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {x | f x < 0}))) :
    ConnectedSpace {x | f x = 0} ∧
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {x | f x = 0})) ∧
    Subsingleton (H₂ {x | 0 ≤ f x}) := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hcpt : IsCompact {x | |f x| ≤ η} := (isCompact_closedBall (0 : E4) 1).of_isClosed_subset
    (isClosed_le hf.continuous.abs continuous_const) fun x hx => mem_closedBall_zero_iff.2
      (le_of_not_gt fun h => by linarith [hout x h.le, (abs_le.1 (show |f x| ≤ η from hx)).1])
  obtain ⟨δ, T, π, hδ, -, hT, hπ, -, hTf, hTπ⟩ := exists_levelTube hf hreg hη hcpt
  let U : Set E4 := {x | f x ∈ Ioi (-δ)}
  let V : Set E4 := {x | f x ∈ Iio δ}
  have hU : IsOpen U := isOpen_Ioi.preimage hf.continuous
  have hV' : IsOpen V := isOpen_Iio.preimage hf.continuous
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x =>
    (lt_or_ge (-δ) (f x)).imp id fun h => show f x < δ by linarith
  -- the pieces
  obtain ⟨eU⟩ : Nonempty (ContinuousMap.HomotopyEquiv {x | 0 ≤ f x} U) :=
    nonempty_homotopyEquiv_push hf.continuous hT hπ hTf hTπ (Is := Ici 0) (Iw := Ioi (-δ))
      (P := Ioi 0) (fun t (ht : 0 ≤ t) => show -δ < t by linarith) isOpen_Ioi
      (fun t ht h => by
        rcases abs_cases t with h' | h' <;>
          exact ⟨show 0 ≤ t by linarith [mem_Ioi.1 ht], show 0 < t by linarith [mem_Ioi.1 ht]⟩)
      (φ := fun t => max t 0) (continuous_id.max continuous_const)
      (fun t ht => max_eq_left ht.2.le)
      fun t ht h => ⟨mem_Ici.2 (le_max_right _ _), abs_lt.2 ⟨lt_max_of_lt_left (abs_lt.1 h).1,
        max_lt (abs_lt.1 h).2 hδ⟩⟩
  obtain ⟨eV⟩ : Nonempty (ContinuousMap.HomotopyEquiv {x | f x < 0} V) :=
    nonempty_homotopyEquiv_push hf.continuous hT hπ hTf hTπ (Is := Iio 0) (Iw := Iio δ)
      (P := Iio (-δ / 2)) (fun t (ht : t < 0) => show t < δ by linarith) isOpen_Iio
      (fun t ht h => by
        rcases abs_cases t with h' | h' <;>
          exact ⟨show t < 0 by linarith [mem_Iio.1 ht],
            show t < -δ / 2 by linarith [mem_Iio.1 ht]⟩)
      (φ := fun t => min t (-δ / 2)) (continuous_id.min continuous_const)
      (fun t ht => min_eq_left ht.2.le)
      fun t ht h => ⟨mem_Iio.2 (min_lt_of_right_lt (by linarith)), abs_lt.2 ⟨lt_min (abs_lt.1 h).1
        (by linarith), min_lt_of_left_lt (abs_lt.1 h).2⟩⟩
  obtain ⟨eN⟩ : Nonempty (ContinuousMap.HomotopyEquiv {x | f x = 0} ↥(U ∩ V)) := by
    obtain ⟨e⟩ := nonempty_homotopyEquiv_push hf.continuous hT hπ hTf hTπ (Is := {(0 : ℝ)})
      (Iw := Ioo (-δ) δ) (P := ∅) (fun t ht => by rw [ht]; exact ⟨by linarith, hδ⟩) isOpen_empty
      (fun t ht h => absurd (abs_lt.2 ht) (not_lt.2 h)) (φ := fun _ => 0) continuous_const
      (fun t ht => ht.2.elim) fun t ht h => ⟨rfl, by simpa using hδ⟩
    exact ⟨e⟩
  -- connectedness
  have hUp : PathConnectedSpace U := eU.symm.pathConnectedSpace
  have hVp : PathConnectedSpace V := eV.symm.pathConnectedSpace
  have h1 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj (TopCat.of E4)) :=
    @ModuleCat.isZero_of_subsingleton ℤ _ _
      (subsingleton_singularHomology_of_contractibleSpace R one_ne_zero E4)
  have h2 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj (TopCat.of E4)) :=
    @ModuleCat.isZero_of_subsingleton ℤ _ _
      (subsingleton_singularHomology_of_contractibleSpace R two_ne_zero E4)
  have h3 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj R).obj (TopCat.of E4)) :=
    @ModuleCat.isZero_of_subsingleton ℤ _ _
      (subsingleton_singularHomology_of_contractibleSpace R (by norm_num) E4)
  have hR : ¬ IsZero R := fun h => by
    have := ModuleCat.subsingleton_of_isZero h
    exact absurd (Subsingleton.elim (ULift.up (1 : ℤ)) (ULift.up 0)) (by simp)
  have hNp : PathConnectedSpace ↥(U ∩ V) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_inter_of_union_eq_univ R hR hU hV' hUV
      (isPathConnected_iff_pathConnectedSpace.2 hUp)
      (isPathConnected_iff_pathConnectedSpace.2 hVp) h1)
  have hMp : PathConnectedSpace {x | f x = 0} := eN.pathConnectedSpace
  -- first homology
  have hU1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
      (TopCat.of U)) := by
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
        (TopCat.of {x | 0 ≤ f x})) :=
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
    exact (singularHomologyLinearEquivOfHomotopyEquiv R 1 eU).symm.injective.subsingleton
  have hV1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
      (TopCat.of V)) :=
    (singularHomologyLinearEquivOfHomotopyEquiv R 1 eV).symm.injective.subsingleton
  have hN1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
      (TopCat.of ↥(U ∩ V))) := by
    have hiso := isIso_lift_map_subspaceInclusion_of_union_eq_univ R hU hV' hUV 1 h1 h2
    exact ModuleCat.subsingleton_of_isZero (IsZero.of_iso ((biprod_isZero_iff _ _).2
      ⟨@ModuleCat.isZero_of_subsingleton ℤ _ _ hU1, @ModuleCat.isZero_of_subsingleton ℤ _ _ hV1⟩)
      (@asIso _ _ _ _ _ hiso))
  have hM1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
      (TopCat.of {x | f x = 0})) :=
    (singularHomologyLinearEquivOfHomotopyEquiv R 1 eN).injective.subsingleton
  -- the level is an oriented homology sphere
  obtain ⟨_, _, hvX, hbX, hdX, -⟩ := Manifold.exists_manifold_superlevel (m := 3) (H := f)
    (K := {x | 0 ≤ f x}) hf.contMDiff (fun _ => Iff.rfl) fun x hx => by
      rw [mfderiv_eq_fderiv]
      exact LinearMap.surjective_of_ne_zero (f := (fderiv ℝ f x).toLinearMap)
        fun h => hreg x hx (ContinuousLinearMap.coe_injective h)
  obtain ⟨cX, hrX, _⟩ := Manifold.BoundaryChart.boundaryManifold 4 ↥{x | 0 ≤ f x}
  have : IsManifold (𝓡∂ 4) 1 ↥{x | 0 ≤ f x} := IsManifold.of_le (n := ∞) (by simp)
  have : CompactSpace {x | 0 ≤ f x} := isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0 : E4) 1).of_isClosed_subset
      (isClosed_le continuous_const hf.continuous) fun x (hx : 0 ≤ f x) =>
        mem_closedBall_zero_iff.2 (le_of_not_gt fun h => by linarith [hout x h.le]))
  obtain ⟨oM, -⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 3) hrX
    ((Manifold.Orientation.euclidean 4).comap Subtype.val (hvX.of_le (by simp)) hbX)
  have hmX : ∀ z : (𝓡∂ 4).boundary ↥{x | 0 ≤ f x}, f z.1.1 = 0 := fun z => hdX.subset z.2
  let eM : {x | f x = 0} ≃ₜ (𝓡∂ 4).boundary ↥{x | 0 ≤ f x} :=
    { toFun := fun x => ⟨⟨x.1, x.2.ge⟩, hdX.symm.subset x.2⟩
      invFun := fun z => ⟨z.1.1, hmX z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := eM.surjective.connectedSpace eM.continuous
  have hM : Manifold3.IsIntegralHomologySphere (𝓡 3) ((𝓡∂ 4).boundary ↥{x | 0 ≤ f x}) :=
    ⟨finrank_euclideanSpace_fin, inferInstance, isCompact_iff_compactSpace.1
      ((𝓡∂ 4).isClosed_boundary (M := ↥{x | 0 ≤ f x}) (n := ∞)
        (by simp)).isCompact, inferInstance, inferInstance,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj _).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eM)).toLinearEquiv.symm.injective
          |>.subsingleton⟩
  have hM2 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj
      (TopCat.of {x | f x = 0})) := by
    have := SimplyConnectedFour.Forms.subsingleton_H₂_of_homologySphere hM oM
    exact (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eM)).toLinearEquiv.injective
        |>.subsingleton
  refine ⟨inferInstance, hM1, ?_⟩
  -- second homology
  have hN2 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj
      (TopCat.of ↥(U ∩ V))) :=
    @ModuleCat.isZero_of_subsingleton ℤ _ _
      (singularHomologyLinearEquivOfHomotopyEquiv R 2 eN).symm.injective.subsingleton
  have hiso := isIso_lift_map_subspaceInclusion_of_union_eq_univ R hU hV' hUV 2 h2 h3
  have hU2 := ModuleCat.subsingleton_of_isZero
    ((biprod_isZero_iff _ _).1 (IsZero.of_iso hN2 (@asIso _ _ _ _ _ hiso).symm)).1
  exact (singularHomologyLinearEquivOfHomotopyEquiv R 2 eU).injective.subsingleton

end FarFloer.HaydenSundberg

end
