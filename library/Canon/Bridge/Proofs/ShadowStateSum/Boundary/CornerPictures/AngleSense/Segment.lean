/-
The sense of the angle along the segment of a band in one simplex.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.AngleSense.Section
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.AngleSense.Wall
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Segments
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Layout
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.AdjacentVolumes

/-!
# The sense of the angle in a simplex

A picture in a corner that preserves orientation takes the wall over a segment of a band to the rim
of a tube, with the corner outside the tube.  So, the place growing along the path toward the
second side, the angle of the base grows in a positively listed simplex toward its last vertex.

## Main results

* `Canon.ShadowRow.IsBandSegment.strictMonoOn_lift`: the sense.
-/

open Set Metric Filter Topology Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines Canon.CraneYetter
open Geometry.SimplicialComplex.Orientation (simplexPoint)
open scoped Real Manifold

noncomputable section

namespace Canon.ShadowRow

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E}

omit [DecidableEq E] in
/-- Two opposite transpositions list the segment of the fibre backwards. -/
theorem sectionFibre_swap (k : Fin 5 → E) (c : ℝ) :
    sectionFibre (k ∘ (Equiv.swap 1 2 * Equiv.swap 3 4 : Equiv.Perm (Fin 5))) c =
      sectionFibre k (1 / 2 - c) := by
  simp [sectionFibre, sectionPoint_eq, Fin.sum_univ_five, sectionWeight, Equiv.swap_apply_def]
  module

variable [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation}
  {F : (restrict K X).GermFrame} {A : E → Bool → Set E}
  {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2} {reg : RowBlock ε F → Set E}
  {face : RowJoint ε F → Set E} {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  {v a c : E} {ξ : RowBlock ε F} {j : BlockBand ε F ξ} {x₀ x₁ : ℝ} {place turn : ℝ → ℝ}
  {base : E → Circle}

/-- Only one block of the vertex is at a point of a rim strictly between the faces. -/
theorem IsCornerPictures.notMem_reg_of_place
    (hP : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    {θ : RowBlock ε F} (hθ : θ ≠ ξ) (hv : blockVertex ε F θ = blockVertex ε F ξ) {y : E}
    (hy : y ∈ rim ξ j) {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hpic : (P ξ).picture y =
      toSphereThree (ribbonTube ((blockPattern ε F ξ).arcs.arc j) (s, (angle ξ j y : ℂ)))) :
    y ∉ reg θ := fun hyθ => by
  have hj := (mem_blockArcSet ε F ξ).2 j.2
  have hyξ := hP.rim_subset ξ j hj hy
  obtain ⟨e, hye, -, ⟨k, hk, rfl⟩⟩ := hP.meet θ ξ hθ hv y ⟨hyθ, hyξ⟩
  obtain ⟨up, m, -, -, he⟩ := (P ξ).exists_slot_place hk hj hyξ hy hye hpic
  cases up <;> norm_num [he, uprightParam] at hs

/-- **The sense in one simplex**, the simplex read with either order of the two sides. -/
theorem IsCornerPictures.strictAntiOn_iff_strictMonoOn
    (hP : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hT : IsSpineComplex (restrict K X))
    (h : IsBandSegment P A v a c ξ j x₀ x₁ place turn base) (hv : blockVertex ε F ξ = v)
    (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3)
    {W : SimplicialComplex ℝ E} {oW : W.Orientation 4}
    {Y : ClosedOrientedManifold 3} {Φ : levelSet K X ≃ₜ Y.carrier}
    (hflat : ∀ σ ∈ K.faces, ∀ (q : Fin 5 → E) (c : ℝ), (∀ i, q i ∈ convexHull ℝ (σ : Set E)) →
        oW.HasSignedVolume q c → 0 < c → (∀ i : Fin 4, q i.succ ∈ levelSet K X) →
        1 / 2 < weightIn K X (q 0) → ∀ f : R3 → Y.carrier,
          (∀ v ∈ openCoords, ∀ z : levelSet K X,
            (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = Φ z) →
          ∀ v ∈ openCoords,
            IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation f v)
    (hpos : ∀ y ∈ interior ((fun y => (Φ.symm y : E)) ⁻¹' reg ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        ((P ξ).picture ∘ fun y => (Φ.symm y : E)) y)
    {k : Fin 5 → E} (hk : Injective k) (hσ : Finset.univ.image k ∈ K.faces)
    (hX : ∀ i, k i ∈ X ↔ (i : ℕ) < 3) (hk0 : k 0 = v)
    (hkt : ({k 0, k 1, k 2} : Finset E) = {v, a, c}) {c₀ : ℝ} (hvol : oW.HasSignedVolume k c₀)
    (hc₀ : 0 < c₀) {p q : ℝ} (hpq : p < q) (hp : 0 ≤ p) (hq : q ≤ 1 / 2) {X₀ : ℝ → ℝ}
    (hX₀ : Continuous X₀) (hX₀i : Injective X₀) (hX₀m : MapsTo X₀ (Ioo p q) (uIcc x₀ x₁))
    (hplace : ∀ u ∈ Ioo p q, place (X₀ u) ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hpi : InjOn place (uIcc x₀ x₁))
    (hpath : ∀ u : R3, (∀ i, 0 ≤ sectionWeight u i) → u 1 = 0 →
      pathPlace K {v, a, c} {v, a} {v, c} (sectionPoint k u) = X₀ (u 0))
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ioo 0 (1 / 2)))
    (hexp : ∀ c ∈ Ioo (0 : ℝ) (1 / 2), Circle.exp (θ c) = base (sectionFibre k c)) :
    StrictAntiOn (fun u => place (X₀ u)) (Ioo p q) ↔ StrictMonoOn θ (Ioo 0 (1 / 2)) := by
  classical
  have hcard := hT.card_le
  have : Finite (RowBlock ε F) := finite_rowBlock ε F hT
  have hkt' : ({k 0, k 1, k 2} : Finset E) ∈ (restrict K X).faces := hkt ▸ ht.1
  have hjmem : (j : Fin 10) ∈ blockArcSet ε F ξ := (mem_blockArcSet ε F ξ).2 j.2
  have hfib : ∀ d ∈ Ioo (0 : ℝ) (1 / 2), sectionFibre k d ∈ levelFibre K X {v, a, c} :=
    fun d hd => hkt ▸ sectionFibre_mem hk hσ hX (Ioo_subset_Icc_self hd)
  have hθi : InjOn (fun d => Circle.exp (θ d)) (Ioo 0 (1 / 2)) := fun d hd d' hd' e => by
    simp only [hexp d hd, hexp d' hd'] at e
    exact injOn_sectionFibre hk hσ (Ioo_subset_Icc_self hd) (Ioo_subset_Icc_self hd')
      (h.injOn_base (hfib d hd) (hfib d' hd') e)
  -- the point of the rim and a box about it off the other blocks
  set a₀ : ℝ := (p + q) / 2
  have ha₀ : a₀ ∈ Ioo p q := ⟨by simp only [a₀]; linarith, by simp only [a₀]; linarith⟩
  set u₀ : R3 := !₂[a₀, 0, 1 / 4]
  have hu₀ : u₀ ∈ sectionDomain := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [u₀, a₀] <;> norm_num <;> linarith
  have hw₀ := fun i => (sectionWeight_pos hu₀ i).le
  have hpiece : ∀ u ∈ sectionDomain, u 1 = 0 → sectionPoint k u ∈ levelPiece K X {v, a, c} := by
    intro u hu h1
    rw [← hkt]
    refine sectionPoint_mem_levelPiece hk hσ hX (fun i => (sectionWeight_pos hu i).le)
      fun i hi => ?_
    obtain ⟨⟨h0, h0'⟩, -, -, -⟩ := hu
    fin_cases i <;> simp at hi <;> simp [sectionWeight, h1] <;> linarith
  have hrim : ∀ u ∈ sectionDomain, u 0 ∈ Ioo p q → u 1 = 0 → sectionPoint k u ∈ rim ξ j :=
    fun u hu hu0 h1 => (h.mem_rim_iff _).2
      ⟨⟨hk0 ▸ sectionPoint_mem_cornerPiece hk hσ hX hkt' hu h1.le, hpiece u hu h1⟩,
        (hpath u (fun i => (sectionWeight_pos hu i).le) h1).symm ▸ hX₀m hu0⟩
  set others : Set E := ⋃ ζ : {ζ // ζ ≠ ξ ∧ blockVertex ε F ζ = v}, reg ζ.1
  have hclosed : IsClosed others := isClosed_iUnion_of_finite fun ζ => (hP.isCompact_reg _).isClosed
  have hu₀0 : u₀ 0 = a₀ := by simp [u₀]
  have hu₀1 : u₀ 1 = 0 := by simp [u₀]
  have hout : sectionPoint k u₀ ∉ others := fun hmem => by
    obtain ⟨⟨ζ, hζ, hζv⟩, hy⟩ := mem_iUnion.1 hmem
    have hr := hrim u₀ hu₀ (hu₀0.symm ▸ ha₀) hu₀1
    refine hP.notMem_reg_of_place hζ (hζv.trans hv.symm) hr (hplace a₀ ha₀) ?_ hy
    rw [h.picture_eq _ hr, hpath u₀ hw₀ hu₀1, hu₀0]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (isOpen_sectionDomain.inter (hclosed.isOpen_compl.preimage (continuous_sectionPoint k)))
    u₀ ⟨hu₀, hout⟩
  set η : ℝ := min (δ / 4) (min ((q - p) / 4) (1 / 8))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hηδ : η ≤ δ / 4 := min_le_left _ _
  have hηpq : η ≤ (q - p) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη8 : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set U := wallBox (Ioo (a₀ - η) (a₀ + η)) (Ioo (1 / 4 - η) (1 / 4 + η)) η
  have hUsub : ∀ u ∈ U, u ∈ sectionDomain ∧ sectionPoint k u ∉ others ∧ u 0 ∈ Ioo p q ∧
      u 2 ∈ Ioo (0 : ℝ) (1 / 2) := fun u hu => by
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hu
    have hmem : u ∈ ball u₀ δ := by
      rw [mem_ball_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        Real.sqrt_lt' hδ]
      simp only [u₀, Real.norm_eq_abs, sq_abs]
      simp
      nlinarith
    refine ⟨(hball hmem).1, (hball hmem).2, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [a₀] at a1 a2 <;>
      linarith
  -- the coordinates in the manifold
  let ψ : R3 → Y.carrier := fun u =>
    if hu : u ∈ sectionDomain then
      Φ ⟨sectionPoint k u, sectionPoint_mem_levelSet hk hσ hX fun i => (sectionWeight_pos hu i).le⟩
    else Φ ⟨sectionPoint k u₀, sectionPoint_mem_levelSet hk hσ hX hw₀⟩
  have hψeq : ∀ u ∈ sectionDomain, ∀ z : levelSet K X, (z : E) = sectionPoint k u → ψ u = Φ z :=
    fun u hu z hz => by
      simp only [ψ, dif_pos hu]
      exact congrArg Φ (Subtype.ext hz.symm)
  have hψE : ∀ u ∈ sectionDomain, (Φ.symm (ψ u) : E) = sectionPoint k u := fun u hu => by
    simp only [ψ, dif_pos hu, Homeomorph.symm_apply_apply]
  have hψc : ContinuousOn ψ sectionDomain := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h' : Continuous fun y : sectionDomain => (⟨sectionPoint k y,
        sectionPoint_mem_levelSet hk hσ hX fun i => (sectionWeight_pos y.2 i).le⟩ : levelSet K X) :=
      Continuous.subtype_mk ((continuous_sectionPoint k).comp continuous_subtype_val) _
    exact (Φ.continuous.comp h').congr fun y => (hψeq y y.2 _ rfl).symm
  have hψi : InjOn ψ sectionDomain := fun u hu u' hu' e =>
    injOn_sectionPoint hk hσ (fun i => (sectionWeight_pos hu i).le)
      (fun i => (sectionWeight_pos hu' i).le) (by rw [← hψE u hu, ← hψE u' hu', e])
  have hYc : Continuous fun y : Y.carrier => (Φ.symm y : E) :=
    continuous_subtype_val.comp Φ.symm.continuous
  have hUI : ∀ u ∈ Ioo (a₀ - η) (a₀ + η), u ∈ Ioo p q := fun u hu => by
    simp only [a₀] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hUJ : ∀ d ∈ Ioo (1 / 4 - η) (1 / 4 + η), d ∈ Ioo (0 : ℝ) (1 / 2) := fun d hd =>
    ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hψR : ∀ u ∈ U, ψ u ∈ (fun y => (Φ.symm y : E)) ⁻¹' reg ξ ↔ u 1 ≤ 0 := fun u hu => by
    obtain ⟨hd, hno, -, -⟩ := hUsub u hu
    show (Φ.symm (ψ u) : E) ∈ reg ξ ↔ _
    rw [hψE u hd]
    refine ⟨fun hy => not_lt.1 fun h1 => ?_, fun h1 => ?_⟩
    · exact sectionPoint_notMem_cornerPiece hk hσ hX hd h1
        (hk0.symm ▸ hv ▸ hP.reg_subset ξ hy)
    · obtain ⟨ζ, hζv, hζ⟩ := hP.cover v ((restrict K X).down_closed ht.1
        (Finset.singleton_subset_iff.2 ht.2.1) (Finset.singleton_nonempty v)) _
        (hk0 ▸ sectionPoint_mem_cornerPiece hk hσ hX hkt' hd h1)
      by_contra hy
      exact hno (mem_iUnion.2 ⟨⟨ζ, fun e => hy (e ▸ hζ), hζv⟩, hζ⟩)
  have hwall : ∀ u ∈ U, u 1 = 0 → (P ξ).picture (Φ.symm (ψ u) : E) = toSphereThree
      (ribbonTube ((blockPattern ε F ξ).arcs.arc j)
        (place (X₀ (u 0)), (Circle.exp (θ (u 2) + 2 * π * turn (X₀ (u 0))) : ℂ))) :=
    fun u hu h1 => by
      obtain ⟨hd, -, hu0, hu2⟩ := hUsub u hu
      have hr := hrim u hd hu0 h1
      have hw := fun i => (sectionWeight_pos hd i).le
      have hf : fibrePoint K {v, a, c} (sectionPoint k u) = sectionFibre k (u 2) :=
        hkt ▸ (pathPlace_sectionPoint hk hσ hw).2
      rw [hψE u hd, h.picture_eq _ hr, h.angle_eq _ hr, hpath u hw h1, hf, ← hexp _ hu2,
        ← Circle.exp_add, add_comm]
  have hsense := strictAntiOn_iff_strictMonoOn_of_tube (j := (j : Fin 10))
    (B := (blockPattern ε F ξ).arcs) (R := (fun y => (Φ.symm y : E)) ⁻¹' reg ξ)
    (F := (P ξ).picture ∘ fun y => (Φ.symm y : E)) (ψ := ψ) (s := fun u => place (X₀ u))
    (θ := θ) (β := fun u => 2 * π * turn (X₀ u)) (η := η) (a := a₀ - η) (a' := a₀ + η)
    (c := 1 / 4 - η) (c' := 1 / 4 + η)
    ((P ξ).continuousOn_picture.comp hYc.continuousOn fun _ hy => hy)
    ((P ξ).injOn_picture.comp ((Subtype.val_injective.comp Φ.symm.injective).injOn) fun _ hy => hy)
    hpos (by linarith) (by linarith) hη (by linarith)
    (hψc.mono fun u hu => (hUsub u hu).1) (hψi.mono fun u hu => (hUsub u hu).1)
    (fun u hu => preservingAt_sectionPoint hk hσ hX hflat hvol hc₀ hψeq (hUsub u hu).1)
    hψR (h.continuousOn.comp hX₀.continuousOn fun u hu => hX₀m (hUI u hu))
    (fun u hu u' hu' e => hX₀i (hpi (hX₀m (hUI u hu)) (hX₀m (hUI u' hu')) e))
    (fun u hu => ⟨by linarith [(hplace u (hUI u hu)).1], by linarith [(hplace u (hUI u hu)).2]⟩)
    (hθ.mono hUJ) (hθi.mono hUJ)
    (((continuous_const.mul (h.continuous_turn.comp hX₀)) : Continuous _).continuousOn)
    hwall fun y hy x hx z hz e => by
      have hmem : (P ξ).picture (Φ.symm y : E) ∈ (P ξ).picture '' reg ξ := mem_image_of_mem _ hy
      rw [(P ξ).image_picture] at hmem
      exact hmem ⟨_, .inr ⟨(ribbonTube_apply_one_le _ _ hx hz.le).trans (by norm_num),
        j, hjmem, (x, z), hz, rfl⟩, e.symm⟩
  -- from the box to the whole segment
  have hsI : ContinuousOn (fun u => place (X₀ u)) (Ioo p q) :=
    h.continuousOn.comp hX₀.continuousOn hX₀m
  have hsi : InjOn (fun u => place (X₀ u)) (Ioo p q) := fun u hu u' hu' e =>
    hX₀i (hpi (hX₀m hu) (hX₀m hu') e)
  have hθi' : InjOn θ (Ioo 0 (1 / 2)) := fun d hd d' hd' e =>
    hθi hd hd' (congrArg (fun r : ℝ => Circle.exp r) e)
  have hm₀ : a₀ ∈ Ioo (a₀ - η) (a₀ + η) := ⟨by linarith, by linarith⟩
  have hm₁ : a₀ + η / 2 ∈ Ioo (a₀ - η) (a₀ + η) := ⟨by linarith, by linarith⟩
  have hn₀ : (1 / 4 : ℝ) ∈ Ioo (1 / 4 - η) (1 / 4 + η) := ⟨by linarith, by linarith⟩
  have hn₁ : 1 / 4 + η / 2 ∈ Ioo (1 / 4 - η) (1 / 4 + η) := ⟨by linarith, by linarith⟩
  constructor
  · intro hs
    rcases hθ.strictMonoOn_of_injOn_Ioo (by norm_num) hθi' with hm | hm
    · exact hm
    · have h1 := (hsense.1 (hs.mono hUI)) hn₀ hn₁ (by linarith)
      exact absurd h1 (not_lt.2 (hm (hUJ _ hn₀) (hUJ _ hn₁) (by linarith)).le)
  · intro hm
    rcases hsI.strictMonoOn_of_injOn_Ioo hpq hsi with hs | hs
    · have h1 := (hsense.2 (hm.mono hUJ)) hm₀ hm₁ (by linarith)
      exact absurd h1 (not_lt.2 (hs (hUI _ hm₀) (hUI _ hm₁) (by linarith)).le)
    · exact hs

/-- **The sense of the angle.**  In a simplex listed positively as `v a c d e` the angle of the
base of a segment that runs from the side `v a` to the side `v c` grows toward `e`. -/
theorem IsBandSegment.strictMonoOn_lift
    (h : IsBandSegment P A v a c ξ j x₀ x₁ place turn base) (hlt : x₀ < x₁)
    (hP : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hT : IsSpineComplex (restrict K X)) (hv : blockVertex ε F ξ = v)
    (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3)
    {W : SimplicialComplex ℝ E} {oW : W.Orientation 4}
    {Y : ClosedOrientedManifold 3} {Φ : levelSet K X ≃ₜ Y.carrier}
    (hflat : ∀ σ ∈ K.faces, ∀ (q : Fin 5 → E) (c : ℝ), (∀ i, q i ∈ convexHull ℝ (σ : Set E)) →
        oW.HasSignedVolume q c → 0 < c → (∀ i : Fin 4, q i.succ ∈ levelSet K X) →
        1 / 2 < weightIn K X (q 0) → ∀ f : R3 → Y.carrier,
          (∀ v ∈ openCoords, ∀ z : levelSet K X,
            (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = Φ z) →
          ∀ v ∈ openCoords,
            IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation f v)
    (hpos : ∀ y ∈ interior ((fun y => (Φ.symm y : E)) ⁻¹' reg ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        ((P ξ).picture ∘ fun y => (Φ.symm y : E)) y)
    {φ : Circle → E} (hφ : Continuous φ) (hφ' : BijOn φ univ (levelFibre K X {v, a, c}))
    {k : Fin 5 → E} (hk : Injective k) (hσ : Finset.univ.image k ∈ K.faces)
    (hX : ∀ i, k i ∈ X ↔ (i : ℕ) < 3) (hk0 : k 0 = v) (hk1 : k 1 = a) (hk2 : k 2 = c) {c₀ : ℝ}
    (hvol : oW.HasSignedVolume k c₀) (hc₀ : 0 < c₀) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Ioo 0 (1 / 2)))
    (hexp : ∀ c ∈ Ioo (0 : ℝ) (1 / 2), Circle.exp (θ c) = base (sectionFibre k c)) :
    StrictMonoOn θ (Ioo 0 (1 / 2)) := by
  classical
  have hpi := h.injOn_place hT.card_le ht (hP.rim_subset ξ j ((mem_blockArcSet ε F ξ).2 j.2)) hφ hφ'
  have hI : uIcc x₀ x₁ = Icc x₀ x₁ := uIcc_of_le hlt.le
  have hmono : StrictMonoOn place (Icc x₀ x₁) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc hlt.le (by linarith [h.le₀, h.le₁])
      (hI ▸ h.continuousOn) (hI ▸ hpi)
  obtain ⟨p, hp, hpe⟩ := intermediate_value_Icc hlt.le (hI ▸ h.continuousOn)
    (show (3 / 8 : ℝ) ∈ Icc (place x₀) (place x₁) from
      ⟨by linarith [h.le₀], by linarith [h.le₁]⟩)
  obtain ⟨q, hq, hqe⟩ := intermediate_value_Icc hlt.le (hI ▸ h.continuousOn)
    (show (5 / 8 : ℝ) ∈ Icc (place x₀) (place x₁) from
      ⟨by linarith [h.le₀], by linarith [h.le₁]⟩)
  have hpq : p < q := (hmono.lt_iff_lt hp hq).1 (by linarith)
  have hin : ∀ x ∈ Ioo p q, x ∈ uIcc x₀ x₁ ∧ place x ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun x hx => by
    have hx' : x ∈ Icc x₀ x₁ := ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩
    exact ⟨hI.symm ▸ hx', by linarith [hmono hp hx' hx.1], by linarith [hmono hx' hq hx.2]⟩
  have hI01 : Icc x₀ x₁ ⊆ Icc 0 1 := Icc_subset_Icc h.mem₀.1 h.mem₁.2
  rcases lt_or_ge p (1 / 2) with hp2 | hp2
  · have hm : p < min q (1 / 2) := lt_min hpq hp2
    refine (hP.strictAntiOn_iff_strictMonoOn hT h hv ht hflat hpos hk hσ hX hk0
      (by rw [hk0, hk1, hk2]) hvol hc₀ (p := 1 / 2 - min q (1 / 2)) (q := 1 / 2 - p)
      (by linarith) (by linarith [min_le_right q (1 / 2)]) (by linarith [(hI01 hp).1])
      (X₀ := fun u => 1 / 2 - u) (by fun_prop) (fun u u' e => by simpa using e)
      (fun u hu => (hin _ ⟨by linarith [hu.2], by linarith [hu.1, min_le_left q (1 / 2)]⟩).1)
      (fun u hu => (hin _ ⟨by linarith [hu.2], by linarith [hu.1, min_le_left q (1 / 2)]⟩).2)
      hpi (fun u hw h1 => ?_) hθ hexp).1 fun u hu u' hu' huu => ?_
    · have := (pathPlace_sectionPoint hk hσ hw).1
      rw [hk0, hk1, hk2] at this
      rw [this, h1, add_zero]
    · refine hmono ?_ ?_ (by linarith) <;> rw [← hI] <;> refine (hin _ ⟨?_, ?_⟩).1 <;>
        linarith [hu.1, hu.2, hu'.1, hu'.2, min_le_left q (1 / 2)]
  · -- in the other half the sides are exchanged
    set π₁ : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
    set k' := k ∘ π₁
    have e0 : k' 0 = v := by simp [k', π₁, Equiv.swap_apply_def, hk0]
    have e1 : k' 1 = c := by simp [k', π₁, Equiv.swap_apply_def, hk2]
    have e2 : k' 2 = a := by simp [k', π₁, Equiv.swap_apply_def, hk1]
    have hset : ({v, c, a} : Finset E) = {v, a, c} := by rw [Finset.pair_comm c a]
    have hk' : Injective k' := hk.comp π₁.injective
    have hσ' : Finset.univ.image k' ∈ K.faces := by
      rwa [show k' = k ∘ π₁ from rfl, ← Finset.image_image, Finset.image_univ_equiv]
    have hX' : ∀ i, k' i ∈ X ↔ (i : ℕ) < 3 := fun i => by
      rw [show k' i = k (π₁ i) from rfl, hX]
      revert i
      decide
    have hvol' : oW.HasSignedVolume k' c₀ := by
      have := HandleCalculus.hasSignedVolume_comp_perm hvol π₁
      rwa [show Equiv.Perm.sign π₁ = 1 by decide, Units.val_one, Int.cast_one, one_mul] at this
    have key := hP.strictAntiOn_iff_strictMonoOn hT h hv ht hflat hpos hk' hσ' hX' e0
      (by rw [e0, e1, e2, hset]) hvol' hc₀ (p := p - 1 / 2) (q := q - 1 / 2)
      (by linarith) (by linarith) (by linarith [(hI01 hq).2])
      (X₀ := fun u => 1 / 2 + u) (by fun_prop) (fun u u' e => by simpa using e)
      (fun u hu => (hin _ ⟨by linarith [hu.1], by linarith [hu.2]⟩).1)
      (fun u hu => (hin _ ⟨by linarith [hu.1], by linarith [hu.2]⟩).2) hpi
      (fun u hw h1 => by
        have := (pathPlace_sectionPoint hk' hσ' hw).1
        rw [e0, e1, e2, hset, pathPlace_swap, h1] at this
        linarith)
      (θ := fun d => θ (1 / 2 - d))
      (hθ.comp (by fun_prop) fun d hd => ⟨by linarith [hd.2], by linarith [hd.1]⟩)
      (fun d hd => by
        rw [hexp _ ⟨by linarith [hd.2], by linarith [hd.1]⟩, ← sectionFibre_swap])
    have hθi : InjOn θ (Ioo 0 (1 / 2)) := fun d hd d' hd' e => by
      have hm : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), sectionFibre k x ∈ levelFibre K X {v, a, c} :=
        fun x hx => by
          have := sectionFibre_mem hk hσ hX (Ioo_subset_Icc_self hx)
          rwa [hk0, hk1, hk2] at this
      refine injOn_sectionFibre hk hσ (Ioo_subset_Icc_self hd) (Ioo_subset_Icc_self hd')
        (h.injOn_base (hm d hd) (hm d' hd') ?_)
      rw [← hexp d hd, ← hexp d' hd', e]
    refine (hθ.strictMonoOn_of_injOn_Ioo (by norm_num) hθi).resolve_right fun hanti => ?_
    have hs := key.2 fun d hd d' hd' hdd =>
      hanti ⟨by linarith [hd'.2], by linarith [hd'.1]⟩ ⟨by linarith [hd.2], by linarith [hd.1]⟩
        (by linarith)
    obtain ⟨u, hu⟩ : ∃ u, u ∈ Ioo (p - 1 / 2) (q - 1 / 2) := nonempty_Ioo.2 (by linarith)
    obtain ⟨u', hu'⟩ : ∃ u', u' ∈ Ioo u (q - 1 / 2) := nonempty_Ioo.2 hu.2
    have hmem : ∀ x ∈ Ioo (p - 1 / 2) (q - 1 / 2), 1 / 2 + x ∈ Icc x₀ x₁ := fun x hx =>
      hI ▸ (hin _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    have hu'' : u' ∈ Ioo (p - 1 / 2) (q - 1 / 2) := ⟨hu.1.trans hu'.1, hu'.2⟩
    exact lt_asymm (hs hu hu'' hu'.1)
      (hmono (hmem u hu) (hmem u' hu'') (by linarith [hu'.1]))

end Canon.ShadowRow

end
