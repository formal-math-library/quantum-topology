/-
The sign that orientation gives to the angles of the pictures in the corners.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.AngleSense.Direction
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.AngleSense.Segment
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CircleFamily
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# The sense of the angle of a band

When the picture in a corner preserves orientation, the base of a band of a triangle turns once
round the fibre the way the normal coordinate turns in a frame at any corner of the triangle, the
band running from the side `v a` to the side `v c` of a triangle listed positively as `v a c`.  So
the base is the direction of the normal coordinate times the exponential of an angle.

## Main results

* `Canon.ShadowRow.IsBandSegment.exists_eq_direction_mul`: the angle.
-/

open Set Metric Filter Topology Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines Canon.CraneYetter HandleCalculus
open Geometry.SimplicialComplex.Orientation (simplexPoint)
open scoped Real Manifold

noncomputable section

namespace Canon.ShadowRow

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}

/-- A triangle of the shadow is the whole of the shadow in a pentatope listed positively with it
first. -/
theorem IsSetting.exists_positiveListing (h : IsSetting oW X T K g)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {v a c : E}
    (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3) :
    ∃ (k : Fin 5 → E) (c₀ : ℝ), Injective k ∧ Finset.univ.image k ∈ K.faces ∧
      (∀ i, k i ∈ X ↔ (i : ℕ) < 3) ∧ k 0 = v ∧ k 1 = a ∧ k 2 = c ∧
      oW.HasSignedVolume k c₀ ∧ 0 < c₀ := by
  classical
  obtain ⟨σ, hσ, hts, hσc⟩ := exists_topFace (m := 3) h.isManifold ht.1.1
  obtain ⟨d, e, hde, hrest⟩ := Finset.card_eq_two.1
    (show (σ \ {v, a, c}).card = 2 by rw [Finset.card_sdiff_of_subset hts, hσc, ht.2.2])
  set k : Fin 5 → E := ![v, a, c, d, e]
  have hkσ : Finset.univ.image k = σ := by
    rw [← Finset.union_sdiff_of_subset hts, hrest]
    ext z
    simp [k, Fin.exists_fin_succ, eq_comm]
    tauto
  have hk : Injective k := injOn_univ.1 (by
    rw [← Finset.coe_univ]
    exact Finset.card_image_iff.1 (by rw [hkσ, hσc]; rfl))
  have hfilter : σ.filter (· ∈ X) = {v, a, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_filter.2
      ⟨hts hu, ht.1.2 hu⟩) ?_).symm
    rw [ht.2.2]
    exact h.card_le _ ⟨K.down_closed hσ (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2
      ⟨hts ht.2.1, ht.1.2 ht.2.1⟩⟩, fun u hu => (Finset.mem_filter.1 hu).2⟩
  have hX : ∀ i, k i ∈ X ↔ (i : ℕ) < 3 := by
    have hv : k 0 ∈ X ∧ k 1 ∈ X ∧ k 2 ∈ X :=
      ⟨ht.1.2 (by simp [k]), ht.1.2 (by simp [k]), ht.1.2 (by simp [k])⟩
    have hd : ∀ z ∈ ({d, e} : Finset E), z ∉ X := fun z hz hzX => by
      have hz' := hrest ▸ hz
      rw [Finset.mem_sdiff] at hz'
      exact hz'.2 (hfilter ▸ Finset.mem_filter.2 ⟨hz'.1, hzX⟩)
    intro i
    fin_cases i
    exacts [iff_of_true hv.1 (by decide), iff_of_true hv.2.1 (by decide),
      iff_of_true hv.2.2 (by decide), iff_of_false (hd d (by simp)) (by decide),
      iff_of_false (hd e (by simp)) (by decide)]
  obtain ⟨w', hw', hσw'⟩ := h.isSubdivision.exists_face σ hσ
  obtain ⟨w, hw, hw'w, hwc⟩ := exists_topFace (m := 3) hW hw'
  obtain ⟨c₁, hc₁⟩ := exists_hasSignedVolume oW hw hwc (p := k) fun i =>
    convexHull_mono (Finset.coe_subset.2 hw'w) (convexHull_min hσw' (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp [← hkσ])))
  have hind : AffineIndependent ℝ k := by
    have := (K.indep hσ).comp_embedding (⟨fun i => ⟨k i, by simp [← hkσ]⟩,
      fun i i' e => hk (congrArg Subtype.val e)⟩ : Fin 5 ↪ σ)
    exact this
  rcases (hc₁.ne_zero_iff.2 hind).lt_or_gt with hneg | hp
  · set π₁ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    refine ⟨k ∘ π₁, -c₁, hk.comp π₁.injective, ?_, fun i => ?_, ?_, ?_, ?_, ?_, neg_pos.2 hneg⟩
    · rw [← Finset.image_image, Finset.image_univ_equiv, hkσ]
      exact hσ
    · rw [comp_apply, hX]
      revert i
      decide
    · simp [k, π₁, Equiv.swap_apply_def]
    · simp [k, π₁, Equiv.swap_apply_def]
    · simp [k, π₁, Equiv.swap_apply_def]
    · simpa [π₁, Equiv.Perm.sign_swap (show (3 : Fin 5) ≠ 4 by decide)] using
        hasSignedVolume_comp_perm hc₁ π₁
  · exact ⟨k, c₁, hk, hkσ ▸ hσ, hX, rfl, rfl, rfl, hc₁, hp⟩

variable [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation}
  {F : (restrict K X).GermFrame} {A : E → Bool → Set E}
  {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2} {reg : RowBlock ε F → Set E}
  {face : RowJoint ε F → Set E} {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  {v a c u : E} {ξ : RowBlock ε F} {j : BlockBand ε F ξ} {x₀ x₁ : ℝ} {place turn : ℝ → ℝ}
  {base : E → Circle}

/-- **The sense of the angle of a band.**  With positive pictures the base of a segment that runs
forwards in a positively listed triangle is the direction of the normal coordinate in a frame at
any of its corners, turned by a continuous angle. -/
theorem IsBandSegment.exists_eq_direction_mul
    (hs : IsBandSegment P A v a c ξ j x₀ x₁ place turn base) (hlt : x₀ < x₁)
    (hP : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hT : IsSpineComplex (restrict K X)) (hv : blockVertex ε F ξ = v)
    (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3) (hε : ε.toFun ![v, a, c] = 1)
    (h : IsSetting oW X T K g) (hW : W.IsCombinatorialManifoldWithBoundary 4)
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
    {κ : Fin 3} {L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {p : Fin 3 → E}
    (hA : IsCornerFrame X (g u) κ L p) (hu : u ∈ range p)
    (hp : Finset.univ.image p = {v, a, c}) (hεp : ε.toFun p = 1) :
    ∃ f : E → ℝ, ContinuousOn f (levelFibre K X {v, a, c}) ∧
      ∀ z ∈ levelFibre K X {v, a, c},
        base z = cornerDirection L (g u) z * Circle.exp (f z) := by
  classical
  set t : Finset E := {v, a, c}
  have hpo : (restrict K X).IsOrderedFace p :=
    by_contra fun hn => by simp [ε.toFun_eq_zero _ hn] at hεp
  set ν : E → Circle := cornerDirection L (g u)
  have hνc : ContinuousOn ν (levelFibre K X t) := hp ▸ h.continuousOn_cornerDirection hA hpo hu
  have hνb : BijOn ν (levelFibre K X t) univ := hp ▸ h.bijOn_cornerDirection hA hpo hu
  -- the fibre as a circle
  set φ : Circle → E := invFunOn ν (levelFibre K X t)
  have hφm : ∀ w, φ w ∈ levelFibre K X t := fun w => hνb.surjOn.mapsTo_invFunOn (mem_univ w)
  have hνφ : ∀ w, ν (φ w) = w := fun w => hνb.surjOn.rightInvOn_invFunOn (mem_univ w)
  have hφν : ∀ z ∈ levelFibre K X t, φ (ν z) = z := fun z hz =>
    hνb.injOn.leftInvOn_invFunOn hz
  have hφc : Continuous φ := by
    rw [← continuousOn_univ, ← hνb.image_eq]
    exact Canon.continuousOn_invFunOn
      (isCompact_levelFibre h.isManifold.1 ht.1.2 ⟨v, ht.2.1⟩ h.card_le) hνc hνb.injOn
  have hφb : BijOn φ univ (levelFibre K X t) :=
    ⟨fun w _ => hφm w, fun w _ w' _ e => by rw [← hνφ w, e, hνφ],
      fun z hz => ⟨ν z, trivial, hφν z hz⟩⟩
  -- the degree of the base
  have hbc : Continuous fun w => base (φ w) := hs.continuousOn_base.comp_continuous hφc hφm
  have hbi : Injective fun w => base (φ w) := fun w w' e => by
    rw [← hνφ w, hs.injOn_base (hφm w) (hφm w') e, hνφ]
  obtain ⟨d, l, hl, hle, hld⟩ :=
    exists_circleTurning (f := fun s => base (φ (Circle.exp (2 * π * s))))
      (hbc.comp (by fun_prop)) fun s => by simp [mul_add, Circle.exp_add, Circle.exp_two_pi]
  obtain ⟨hsq, hlm⟩ := strictMono_mul_turns hbi hl hle hld
  -- the segment of the fibre in one positive simplex
  obtain ⟨k, c₀, hk, hσ, hX, hk0, hk1, hk2, hvol, hc₀⟩ := h.exists_positiveListing hW ht
  have hkt : ({k 0, k 1, k 2} : Finset E) = t := by rw [hk0, hk1, hk2]
  let clamp : ℝ → ℝ := fun s => max 0 (min s (1 / 2))
  have hcl : ∀ s, clamp s ∈ Icc (0 : ℝ) (1 / 2) := fun s =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcl' : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), clamp s = s := fun s hs => by
    simp only [clamp, min_eq_left hs.2.le, max_eq_right hs.1.le]
  have hmem : ∀ s, sectionFibre k (clamp s) ∈ levelFibre K X t := fun s =>
    hkt ▸ sectionFibre_mem hk hσ hX (hcl s)
  have hsc : Continuous (sectionFibre k) :=
    (continuous_sectionPoint k).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))
  obtain ⟨ψ, hψ, hψe⟩ := exists_turns (f := fun s => ν (sectionFibre k (clamp s)))
    (hνc.comp_continuous (hsc.comp (by fun_prop)) hmem)
  have hturn : 0 < sheetTurn (LineField.planeCoord (cornerCoord L (g u) (k 0)))
      (LineField.planeCoord (cornerCoord L (g u) (k 1)))
      (LineField.planeCoord (cornerCoord L (g u) (k 2))) := by
    obtain ⟨σ, hσp⟩ := exists_perm_of_image_eq (q := ![v, a, c]) hpo.1
      (by rw [hp, image_univ_triple])
    have hsign : (Equiv.Perm.sign σ : ℤ) = 1 := by
      have := ε.toFun_comp_perm ![v, a, c] σ
      rw [← hσp, hεp, hε, mul_one] at this
      exact this.symm
    have h1 := hA.turn_pos
    have h2 := sheetTurn_comp_perm
      (fun i => LineField.planeCoord (cornerCoord L (g u) (![v, a, c] i))) σ
    rw [hσp] at h1
    simp only [comp_apply] at h1
    rw [h2, hsign] at h1
    simpa [hk0, hk1, hk2] using h1
  have hνmono : StrictMonoOn (fun s => 2 * π * ψ s) (Ioo 0 (1 / 2)) :=
    (h.strictMonoOn_direction_iff hA hpo hu hk hσ hX (hp.trans hkt.symm) hvol hc₀
      (by fun_prop) fun s hs => by rw [hψe, hcl' s hs]).2 hturn
  have hbase : StrictMonoOn (fun s => 2 * π * l (ψ s)) (Ioo 0 (1 / 2)) :=
    hs.strictMonoOn_lift hlt hP hT hv ht hflat hpos hφc hφb hk hσ hX hk0 hk1 hk2 hvol hc₀
      (by fun_prop) fun s hs => by
        rw [hle, hψe, hφν _ (hmem s), hcl' s hs]
  have hd : d = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (show d * d = 1 by exact_mod_cast hsq)
      with hd | hd
    · exact hd
    · exfalso
      have h14 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
      have h38 : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
      have e1 : ψ (1 / 8) < ψ (3 / 8) :=
        lt_of_mul_lt_mul_left (hνmono h14 h38 (by norm_num)) (by positivity)
      have e2 : l (ψ (1 / 8)) < l (ψ (3 / 8)) :=
        lt_of_mul_lt_mul_left (hbase h14 h38 (by norm_num)) (by positivity)
      have e3 := hlm e1
      simp [hd] at e3
      linarith
  subst hd
  -- the angle between the two
  let off : ℝ → ℝ := fun s => 2 * π * (l s - s)
  have hoff : ∀ (n : ℤ) s, off (s + n) = off s := fun n s => by
    have hper : Periodic (fun s => l s - s) 1 := fun s => by simp [hld]
    have := hper.int_mul n s
    simp only [mul_one] at this
    simp only [off, this]
  let F₀ : Circle → ℝ := fun w => off (Complex.arg w / (2 * π))
  have hF₀ : ∀ s, F₀ (Circle.exp (2 * π * s)) = off s := fun s => by
    obtain ⟨n, hn⟩ := exists_int_of_exp_turns_eq
      (x := Complex.arg (Circle.exp (2 * π * s) : ℂ) / (2 * π)) (y := s)
      (by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg])
    simp only [F₀, hn, hoff]
  have hF₀c : Continuous F₀ := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap
      fun w => ⟨_, Circle.exp_arg w⟩).continuous_iff]
    refine (show Continuous fun r : ℝ => off (r / (2 * π)) by fun_prop).congr fun r => ?_
    rw [comp_apply, ← hF₀ (r / (2 * π)), mul_div_cancel₀ _ (by positivity)]
  refine ⟨fun z => F₀ (ν z), hF₀c.comp_continuousOn hνc, fun z hz => ?_⟩
  obtain ⟨s, hse⟩ := exists_exp_turns (ν z)
  show base z = ν z * Circle.exp (F₀ (ν z))
  rw [← hse, hF₀, ← Circle.exp_add, show 2 * π * s + off s = 2 * π * l s by simp only [off]; ring,
    hle, hse, hφν z hz]

end Canon.ShadowRow

end
