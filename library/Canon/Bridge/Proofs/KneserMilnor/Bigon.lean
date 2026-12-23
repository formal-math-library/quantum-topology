/-
Pushing a returning arc of a sphere system across its side lowers the crossing number.
-/
import Canon.Bridge.Proofs.KneserMilnor.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BigonPush

/-!
# The bigon push for a sphere system

A sphere system whose zeros lie inside a mesh and are transverse to it is given, and one of its
traces on a triangle returns to a side.  A diffeomorphism of the manifold then gives a system with
fewer crossings, still inside the mesh and transverse to it, and keeps finitely many given good
pieces inside the mesh.

The triangle is straightened so that the arc is a semicircle on the side, the side is bent to
just outside it, and a small diffeomorphism restores general position.

* `KneserMilnor.exists_crossingNumber_lt_of_not_hasNormalTrace`
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ}

/-- A point of a face on none of its facets is in another face only when that contains the first
face. -/
private theorem face_subset_of_mem {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {z : E}
    (hz : z ∈ convexHull ℝ (s : Set E)) (hzt : z ∈ convexHull ℝ (t : Set E))
    (hmin : ∀ v ∈ s, z ∉ convexHull ℝ ((s : Set E) \ {v})) : s ⊆ t := fun v hv =>
  by_contra fun hvt => hmin v hv <|
    convexHull_mono (show (s : Set E) ∩ t ⊆ (s : Set E) \ {v} from
      fun _ hw => ⟨hw.1, fun e => hvt (Set.mem_singleton_iff.1 e ▸ hw.2)⟩)
      (K.inter_subset_convexHull hs ht ⟨hz, hzt⟩)

/-- If the image of one point of an open face is interior to the image of the space, so are those
of all. -/
private theorem mem_interior_of_mem_face [T2Space N] (hK : IsMesh K φ) {s : Finset E}
    (hs : s ∈ K.faces) {x z : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hxmin : ∀ v ∈ s, x ∉ convexHull ℝ ((s : Set E) \ {v}))
    (hxi : φ x ∈ interior (φ '' K.space)) (hz : z ∈ convexHull ℝ (s : Set E))
    (hzmin : ∀ v ∈ s, z ∉ convexHull ℝ ((s : Set E) \ {v})) :
    φ z ∈ interior (φ '' K.space) := by
  classical
  obtain ⟨a, ha0, ha1, haz⟩ := Finset.mem_convexHull'.1 hz
  obtain ⟨b, hb0, hb1, hbx⟩ := Finset.mem_convexHull'.1 hx
  have hne : s.Nonempty := K.nonempty_of_mem_faces hs
  have hapos : ∀ v ∈ s, 0 < a v := fun v hv => (ha0 v hv).lt_of_ne fun e => hzmin v hv <| by
    rw [← Finset.coe_erase, Finset.mem_convexHull']
    refine ⟨a, fun w hw => ha0 w (Finset.mem_of_mem_erase hw), ?_, ?_⟩
    · rw [Finset.sum_erase _ e.symm, ha1]
    · rw [Finset.sum_erase _ (by rw [← e, zero_smul]), haz]
  obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image s a hne
  set ε := a v₀
  have hε : 0 < ε := hapos v₀ hv₀
  have hy : z + ε • (z - x) ∈ convexHull ℝ (s : Set E) := by
    refine Finset.mem_convexHull'.2 ⟨fun v => a v + ε * (a v - b v), fun v hv => ?_, ?_, ?_⟩
    · have : b v ≤ 1 := hb1 ▸ Finset.single_le_sum hb0 hv
      nlinarith [hmin v hv, hapos v hv]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha1, hb1]
      ring
    · simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        Finset.sum_sub_distrib, haz, hbx]
  have key := mem_interior_image_of_homothety (n := 3) hK.finite hK.isSmoothComplex.continuousOn
    hK.injOn hs hxi hx (fun t ht hxt => ?_) hy (μ := ε / (1 + ε)) (by positivity)
    ((div_le_one₀ (by linarith)).2 (by linarith))
  · convert key using 2
    match_scalars <;> field_simp <;> ring
  · obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset ht
    exact hxmin v hv
      (convexHull_mono (show (t : Set E) ⊆ (s : Set E) \ {v} from
        fun w hw => ⟨ht.subset hw, fun e => hvt (Set.mem_singleton_iff.1 e ▸ hw)⟩) hxt)

/-- In coordinates of a triangle, a point of its open base side or of its inside, with the side or
the triangle as the case may be, is on none of the facets. -/
private theorem exists_open_face [DecidableEq E] {p q r : E} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hs : ({p, q, r} : Finset E) ∈ K.faces) {z : ℂ} (hz : 0 ≤ z.im)
    (hzW : 0 < z.re ∧ z.re + z.im < 1) :
    (z.im = 0 → planeMap p q r z ∈ convexHull ℝ (({p, q} : Finset E) : Set E) ∧
      ∀ v ∈ ({p, q} : Finset E),
        planeMap p q r z ∉ convexHull ℝ ((({p, q} : Finset E) : Set E) \ {v})) ∧
    (0 < z.im → planeMap p q r z ∈ convexHull ℝ (({p, q, r} : Finset E) : Set E) ∧
      ∀ v ∈ ({p, q, r} : Finset E),
        planeMap p q r z ∉ convexHull ℝ ((({p, q, r} : Finset E) : Set E) \ {v})) := by
  have hinj := triangleMap_injective hpq hpr hqr (K.indep hs)
  have hcor : (z.re, z.im) ∈ stdCorner := ⟨hzW.1.le, hz, hzW.2.le⟩
  have hq' : planeMap p q r z ∉ segment ℝ q r := fun hm =>
    hzW.2.ne ((triangleMap_mem_side_sum hinj hcor).1 hm)
  have hp' : planeMap p q r z ∉ segment ℝ p r := fun hm =>
    hzW.1.ne' ((triangleMap_mem_side_fst hinj hcor).1 hm)
  refine ⟨fun h0 => ⟨?_, fun v hv hm => ?_⟩, fun h0 => ⟨?_, fun v hv hm => ?_⟩⟩
  · rw [Finset.coe_pair, convexHull_pair]
    exact (triangleMap_mem_side_snd hinj hcor).2 h0
  · rcases (show v = p ∨ v = q by simpa using hv) with rfl | rfl
    · exact hq' (convexHull_min (fun w hw => by
        rcases (show w = v ∨ w = q by simpa using hw.1) with rfl | rfl
        exacts [absurd rfl hw.2, left_mem_segment ℝ _ _]) (convex_segment _ _) hm)
    · exact hp' (convexHull_min (fun w hw => by
        rcases (show w = p ∨ w = v by simpa using hw.1) with rfl | rfl
        exacts [left_mem_segment ℝ _ _, absurd rfl hw.2]) (convex_segment _ _) hm)
  · have := image_planeMap (p := p) (q := q) (r := r) ▸
      mem_image_of_mem (planeMap p q r) (show z ∈ planeCorner from hcor)
    simpa using this
  · have hside : ∀ a b : E, (∀ w ∈ ({p, q, r} : Finset E), w ≠ v → w = a ∨ w = b) →
        planeMap p q r z ∈ segment ℝ a b := fun a b hab => by
      rw [← convexHull_pair]
      exact convexHull_mono (fun w hw => hab w hw.1 hw.2) hm
    rcases (show v = p ∨ v = q ∨ v = r by simpa using hv) with rfl | rfl | rfl
    · exact hq' (hside _ _ fun w hw hne => by simpa [hne] using hw)
    · exact hp' (hside _ _ fun w hw hne => by simpa [hne] using hw)
    · exact h0.ne' ((triangleMap_mem_side_snd hinj hcor).1
        (hside _ _ fun w hw hne => by simpa [hne] using hw))

/-- After an arc with ends on the real interval `(0, 1)` is straightened to the semicircle on
them, the points of the upper half plane outside the open region between the other two sides are
outside the semicircle. -/
private theorem lt_norm_of_outside {u : ℝ → ℂ} (hu : PlaneCurves.IsHalfPlaneArc u)
    (huW : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (u t).re ∧ (u t).re + (u t).im < 1) {F : ℂ → ℂ}
    (hF : Continuous F) (hinj : Function.Injective F) (hFax : ∀ z : ℂ, z.im = 0 → F z = z)
    (hFim : ∀ z : ℂ, 0 ≤ (F z).im ↔ 0 ≤ z.im) {m c : ℝ}
    (hm : m = ((u 0).re + (u 1).re) / 2) (hc : c = |(u 0).re - (u 1).re| / 2)
    (hFu : F '' (u '' Icc 0 1) = PlaneCurves.semicircle m c) {z : ℂ} (hz : 0 ≤ z.im)
    (hzW : ¬(0 < z.re ∧ z.re + z.im < 1)) : c < ‖F z - m‖ := by
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), 0 < (u t).re ∧ (u t).re < 1 := by
    rintro t (rfl | rfl)
    · simpa [hu.im_zero] using huW 0 (left_mem_Icc.2 zero_le_one)
    · simpa [hu.im_one] using huW 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨h1, h2⟩ := h01 0 (by simp)
  obtain ⟨h3, h4⟩ := h01 1 (by simp)
  -- a path to a real number outside the interval that misses the region between the sides
  obtain ⟨a, ha, hpath⟩ : ∃ a : ℝ, c < |a - m| ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ¬(0 < ((a : ℂ) + τ • (z - a)).re ∧
        ((a : ℂ) + τ • (z - a)).re + ((a : ℂ) + τ • (z - a)).im < 1) := by
    rw [not_and_or, not_lt, not_lt] at hzW
    rcases hzW with hle | hle
    · refine ⟨z.re, ?_, fun τ _ hin => ?_⟩
      · rw [hc, hm, lt_abs]
        right
        rcases abs_cases ((u 0).re - (u 1).re) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
      · simp at hin
        linarith [hin.1]
    · refine ⟨z.re + z.im, ?_, fun τ _ hin => ?_⟩
      · rw [hc, hm, lt_abs]
        left
        rcases abs_cases ((u 0).re - (u 1).re) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
      · simp at hin
        nlinarith [hin.2]
  by_contra! hle
  set g : ℝ → ℝ := fun τ => ‖F ((a : ℂ) + τ • (z - a)) - m‖
  have hg : Continuous g := by fun_prop
  have hg0 : c ≤ g 0 := by
    simp [g, hFax _ (Complex.ofReal_im a), ← Complex.ofReal_sub, ha.le]
  obtain ⟨τ, hτ, hτc⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
    (show c ∈ Icc (g 1) (g 0) from ⟨by simpa [g] using hle, hg0⟩)
  have him : 0 ≤ ((a : ℂ) + τ • (z - a)).im := by simpa using mul_nonneg hτ.1 hz
  obtain ⟨w, ⟨t, ht, rfl⟩, hwv⟩ : F ((a : ℂ) + τ • (z - a)) ∈ F '' (u '' Icc 0 1) :=
    hFu ▸ ⟨(hFim _).2 him, hτc⟩
  exact hpath τ hτ (hinj hwv ▸ huW t ht)

/-- A closed set of the plane outside a closed disc misses a slightly larger one. -/
private theorem exists_larger_disc {S : Set ℂ} (hS : IsClosed S) {m : ℂ} {c : ℝ}
    (hc : ∀ w ∈ S, c < ‖w - m‖) : ∃ δ > 0, ∀ w ∈ S, c + δ < ‖w - m‖ := by
  obtain ⟨a, hca, ha⟩ := ((isCompact_closedBall m (c + 1)).inter_left hS).exists_forall_le'
    (f := fun w => ‖w - m‖) (by fun_prop) fun w hw => hc w hw.1
  refine ⟨min ((a - c) / 2) 1, lt_min (by linarith) one_pos, fun w hw => ?_⟩
  by_cases hb : w ∈ closedBall m (c + 1)
  · linarith [ha w ⟨hw, hb⟩, min_le_left ((a - c) / 2) 1]
  · rw [mem_closedBall, dist_eq_norm, not_le] at hb
    linarith [min_le_right ((a - c) / 2) 1]

/-- The zeros of a transverse smooth function on the edges of a mesh are finitely many. -/
private theorem finite_crossings [FiniteDimensional ℝ E] (hK : IsMesh K φ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (htr : IsTransverseTo K (h ∘ φ)) :
    {x | h (φ x) = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.Finite := by
  classical
  have hE : {s : Finset E | s ∈ K.faces ∧ s.card = 2}.Finite := hK.finite.subset fun s hs => hs.1
  refine (hE.biUnion fun s hs => htr.finite_edge (hK.isSmoothNear hh) hs.1 hs.2).subset ?_
  rintro x ⟨h0, s, hs, h2, hx⟩
  exact mem_biUnion (show s ∈ {s : Finset E | s ∈ K.faces ∧ s.card = 2} from ⟨hs, h2⟩) ⟨h0, hx⟩

variable [FiniteDimensional ℝ E] [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The first half of the bigon push: a diffeomorphism supported inside the mesh after which
there are fewer crossings, all of them crossings before it and still transverse to their edges. -/
private theorem exists_push (hK : IsMesh K φ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hz : {x | h x = 0} ⊆ interior (φ '' K.space)) (htr : IsTransverseTo K (h ∘ φ))
    {p q r : E} [DecidableEq E] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : ({p, q, r} : Finset E) ∈ K.faces) {x y : E} (hx : x ∈ segment ℝ p q)
    (hy : y ∈ segment ℝ p q) (hne : x ≠ y) (h0 : h (φ x) = 0)
    (hxy : y ∈ connectedComponentIn
      ({w | h (φ w) = 0} ∩ convexHull ℝ (({p, q, r} : Finset E) : Set E)) x) :
    ∃ Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, (∀ Y ∉ interior (φ '' K.space), Φ Y = Y) ∧
      crossingNumber K (h ∘ Φ ∘ φ) < crossingNumber K (h ∘ φ) ∧
      ∀ f ∈ K.faces, f.card ≤ 2 → ∀ X ∈ convexHull ℝ (f : Set E), h (Φ (φ X)) = 0 →
        ∃ v ∈ vectorSpan ℝ (f : Set E), fderiv ℝ (h ∘ Φ ∘ φ) X v ≠ 0 := by
  obtain ⟨U, hU, hKU, hφU⟩ := hK.contMDiffOn
  have hφc := hφU.continuousOn
  obtain ⟨u, hu, huW, huZ, hu0, hu1, huR⟩ :=
    htr.exists_returningArc (hK.isSmoothNear hh) hpq hpr hqr hs hx hy hne h0 hxy
  obtain ⟨F, G, hF, hG, hGF, hFG, hFax, hFim, hFu⟩ := hu.exists_straightening
  set P := planeMap p q r with hP
  have hPinj : Function.Injective P := planeMap_injective hpq hpr hqr hs
  set m : ℝ := ((u 0).re + (u 1).re) / 2 with hmdef
  set c : ℝ := |(u 0).re - (u 1).re| / 2 with hcdef
  have hre0 : ((u 0).re : ℂ) = u 0 := Complex.ext (by simp) (by simp [hu.im_zero])
  have hre1 : ((u 1).re : ℂ) = u 1 := Complex.ext (by simp) (by simp [hu.im_one])
  have hc0 : 0 < c := half_pos (abs_pos.2 (sub_ne_zero.2 fun e => zero_ne_one
    (hu.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (by rw [← hre0, ← hre1, e]))))
  set W : Set ℂ := {z | 0 < z.re ∧ z.re + z.im < 1}
  have hWo : IsOpen W := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const)
  have hcor : ∀ z : ℂ, 0 ≤ z.im → z ∈ W → z ∈ planeCorner :=
    fun z hz hzW => ⟨hzW.1.le, hz, hzW.2.le⟩
  have hPK : ∀ z ∈ planeCorner, P z ∈ K.space := fun z hz => K.convexHull_subset_space hs (by
    simpa using (image_planeMap (p := p) (q := q) (r := r) ▸ mem_image_of_mem _ hz :
      planeMap p q r z ∈ convexHull ℝ ({p, q, r} : Set E)))
  have hopen : ∀ z : ℂ, 0 ≤ z.im → z ∈ W → _ := fun z hz hzW =>
    exists_open_face hpq hpr hqr hs hz hzW
  have hedge : ({p, q} : Finset E) ∈ K.faces :=
    K.down_closed hs (by simp [Finset.insert_subset_iff]) (by simp)
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, φ (P (u t)) ∈ interior (φ '' K.space) :=
    fun t ht => hz (huZ t ht)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu12 := hopen _ (hu.im_pos _ hhalf).le (huW _ (Ioo_subset_Icc_self hhalf))
  have hint : ∀ z : ℂ, 0 ≤ z.im → z ∈ W → φ (P z) ∈ interior (φ '' K.space) := fun z hz hzW => by
    rcases hz.eq_or_lt with hz0 | hz0
    · have h00 := (hopen (u 0) hu.im_zero.ge (huW 0 (left_mem_Icc.2 zero_le_one))).1 hu.im_zero
      exact mem_interior_of_mem_face hK hedge h00.1 h00.2 (hsub 0 (left_mem_Icc.2 zero_le_one))
        ((hopen z hz hzW).1 hz0.symm).1 ((hopen z hz hzW).1 hz0.symm).2
    · exact mem_interior_of_mem_face hK hs (hu12.2 (hu.im_pos _ hhalf)).1
        (hu12.2 (hu.im_pos _ hhalf)).2 (hsub _ (Ioo_subset_Icc_self hhalf))
        ((hopen z hz hzW).2 hz0).1 ((hopen z hz hzW).2 hz0).2
  -- the zeros off the arc are away from the straightened half disc
  set A : Set ℂ := u '' Icc 0 1
  set R : Set ℂ := {z | z ∈ planeCorner ∧ h (φ (P z)) = 0} \ A with hRdef
  have hR : IsClosed R := huR
  have hon : ∀ z : ℂ, z ∈ A → ‖F z - m‖ = c := fun z hz =>
    ((hFu ▸ mem_image_of_mem F hz : F z ∈ PlaneCurves.semicircle m c)).2
  have hon' : ∀ z : ℂ, 0 ≤ z.im → ‖F z - m‖ = c → z ∈ A := fun z hz he => by
    obtain ⟨w, hw, hwz⟩ : F z ∈ F '' A := hFu ▸ ⟨(hFim z).2 hz, he⟩
    exact hGF.injective hwz ▸ hw
  obtain ⟨δ, hδ, hδR, hδW⟩ : ∃ δ > 0,
      (∀ z ∈ R, c ≤ ‖F z - m‖ → c + δ < ‖F z - m‖) ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖F z - m‖ ≤ c + δ → z ∈ W ∧ φ (P z) ∈ interior (φ '' K.space) := by
    set Wi := W ∩ P ⁻¹' (U ∩ φ ⁻¹' interior (φ '' K.space))
    have hWi : IsOpen Wi := hWo.inter
      ((hφc.isOpen_inter_preimage hU isOpen_interior).preimage contDiff_planeMap.continuous)
    have hN : IsClosed ((G ⁻¹' R ∩ {w : ℂ | c ≤ ‖w - m‖}) ∪
        ({w : ℂ | 0 ≤ w.im} ∩ (G ⁻¹' Wi)ᶜ)) :=
      ((hR.preimage hG.continuous).inter (isClosed_le continuous_const
        ((continuous_id.sub continuous_const).norm))).union
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (hWi.preimage hG.continuous).isClosed_compl)
    obtain ⟨δ, hδ, hδN⟩ := exists_larger_disc hN (m := (m : ℂ)) (c := c) fun w hw => by
      rcases hw with ⟨hwR, hwc⟩ | ⟨hw0, hwW⟩
      · exact hwc.lt_of_ne fun he => hwR.2 (hon' (G w) hwR.1.1.2.1 (by rw [hFG w]; exact he.symm))
      · have hGw : 0 ≤ (G w).im := by rw [← hFim, hFG w]; exact hw0
        have hWmem : G w ∉ W := fun h' => hwW ⟨h', hKU (hPK _ (hcor _ hGw h')), hint _ hGw h'⟩
        simpa [hFG w] using lt_norm_of_outside hu huW hF.continuous hGF.injective hFax hFim
          hmdef hcdef hFu hGw hWmem
    refine ⟨δ, hδ, fun z hz hcz => hδN (F z) (.inl ⟨?_, hcz⟩), fun z hz hle => ?_⟩
    · show G (F z) ∈ R
      rwa [hGF z]
    by_contra hn
    refine (hδN (F z) (.inr ⟨(hFim z).2 hz, fun hW => hn ?_⟩)).not_ge hle
    have hzWi : z ∈ Wi := by rwa [mem_preimage, hGF z] at hW
    exact ⟨hzWi.1, hzWi.2.2⟩
  -- the triangle is a slice of a parametrisation
  obtain ⟨t₀, ht₀, h4, w, hw, hwz⟩ :=
    hK.isSmoothComplex.exists_mem_tetrahedron (hsub _ (Ioo_subset_Icc_self hhalf))
  obtain rfl : w = P (u (1 / 2)) := hK.injOn (K.convexHull_subset_space ht₀ hw)
    (K.convexHull_subset_space hs (hu12.2 (hu.im_pos _ hhalf)).1) hwz
  have hst := face_subset_of_mem hs ht₀ (hu12.2 (hu.im_pos _ hhalf)).1 hw
    (hu12.2 (hu.im_pos _ hhalf)).2
  obtain ⟨ψ, hψ⟩ := hK.exists_triangleChart ht₀ h4 (hst (by simp)) (hst (by simp)) (hst (by simp))
    hpq hpr hqr
  have hψP : ∀ z ∈ planeCorner, slicePoint z ∈ ψ.source ∧ ψ (slicePoint z) = φ (P z) := fun z hz =>
    hψ (slicePoint z) rfl hz.1 hz.2.1 hz.2.2
  -- the push keeps the other edges and the far part of the side
  set B : Set E := (⋃ t ∈ {t ∈ K.faces | t.card ≤ 2 ∧ t ≠ {p, q}},
    convexHull ℝ (t : Set E)) ∪ (fun t : ℝ => P t) '' (Icc 0 1 ∩ {t | c + δ ≤ |t - m|})
  have hB : IsCompact B := ((hK.finite.subset fun t ht => ht.1).isCompact_biUnion
    fun t _ => t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).union
      ((isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image
        (contDiff_planeMap.continuous.comp Complex.continuous_ofReal))
  have hBK : B ⊆ K.space := union_subset
    (iUnion₂_subset fun t ht => K.convexHull_subset_space ht.1)
    (image_subset_iff.2 fun t ht => hPK _ ⟨by simpa using ht.1.1, by simp, by simpa using ht.1.2⟩)
  set Xo : Set N := φ '' B
  have hXo : IsClosed Xo := (hB.image_of_continuousOn (hφc.mono (hBK.trans hKU))).isClosed
  have habs : ∀ t : ℝ, ‖F (t : ℂ) - m‖ = |t - m| := fun t => by
    rw [hFax _ (Complex.ofReal_im t), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmemU : ∀ z : ℂ, 0 ≤ z.im → ‖F z - m‖ ≤ c + δ / 2 →
      slicePoint z ∈ ψ.source ∧ ψ (slicePoint z) ∈ interior (φ '' K.space) \ Xo := by
    intro z hzim hle
    obtain ⟨hzW, hzint⟩ := hδW z hzim (by linarith)
    have hzc := hcor z hzim hzW
    rw [(hψP z hzc).2]
    refine ⟨(hψP z hzc).1, hzint, ?_⟩
    rintro ⟨w, hwB, hwz⟩
    obtain rfl : w = P z := hK.injOn (hBK hwB) (hPK z hzc) hwz
    rcases hwB with hmem | ⟨b, ⟨-, hb⟩, hbz⟩
    · obtain ⟨f, ⟨hf, hf2, hfpq⟩, hzf⟩ := mem_iUnion₂.1 hmem
      rcases hzim.eq_or_lt with hz0 | hz0
      · obtain ⟨h1, h2⟩ := (hopen z hzim hzW).1 hz0.symm
        exact hfpq (Finset.eq_of_subset_of_card_le (face_subset_of_mem hedge hf h1 hzf h2)
          (by rwa [Finset.card_pair hpq])).symm
      · obtain ⟨h1, h2⟩ := (hopen z hzim hzW).2 hz0
        have := (Finset.card_le_card (face_subset_of_mem hs hf h1 hzf h2)).trans hf2
        rw [Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩] at this
        omega
    · obtain rfl : (b : ℂ) = z := hPinj hbz
      rw [habs] at hle
      linarith [show c + δ ≤ |b - m| from hb]
  obtain ⟨Φ, T, hΦ, hΦ', hTc, hTU, hfixT, hΦaxis⟩ := exists_pushed_side ψ hF hG hGF
    hFG hFax hFim hc0 hδ (isOpen_interior.sdiff hXo) hmemU
  -- on the side the zeros that are left are far from the half disc
  have hfar : ∀ t ∈ Icc (0 : ℝ) 1, h (Φ (φ (P t))) = 0 → c + δ ≤ |t - m| := by
    intro t ht hzero
    have hR' : ∀ z : ℂ, z ∈ planeCorner → h (φ (P z)) = 0 → c < ‖F z - m‖ →
        c + δ < ‖F z - m‖ := fun z hz hz0 hcz =>
      hδR z ⟨⟨hz, hz0⟩, fun hA => hcz.ne' (hon z hA)⟩ hcz.le
    have htc : (t : ℂ) ∈ planeCorner := ⟨by simpa using ht.1, by simp, by simpa using ht.2⟩
    rw [← (hψP t htc).2] at hzero
    rcases lt_or_ge |t - m| (c + δ / 4) with htm | htm
    · exfalso
      obtain ⟨z, hzim, hgt, hle, hΦz⟩ := (hΦaxis t).1 htm
      obtain ⟨hzW, -⟩ := hδW z hzim (by linarith)
      rw [hΦz, (hψP z (hcor z hzim hzW)).2] at hzero
      linarith [hR' z (hcor z hzim hzW) hzero hgt]
    · rw [(hΦaxis t).2 htm (hψP t htc).1, (hψP t htc).2] at hzero
      have := hR' t htc hzero (by rw [habs]; linarith)
      rw [habs] at this
      exact this.le
  have hleft : ∀ f ∈ K.faces, f.card ≤ 2 → ∀ X ∈ convexHull ℝ (f : Set E),
      h (Φ (φ X)) = 0 → φ X ∉ T ∧ h (φ X) = 0 := by
    intro f hf hf2 X hX hzero
    suffices hXT : φ X ∉ T from ⟨hXT, by rwa [hfixT _ hXT] at hzero⟩
    by_cases hfpq : f = {p, q}
    swap
    · exact fun hXT => (hTU hXT).2 ⟨X, .inl (mem_biUnion ⟨hf, hf2, hfpq⟩ hX), rfl⟩
    subst hfpq
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hX
    obtain ⟨t, ht, hXt⟩ := hX
    have hXP : P (t : ℂ) = X := by simpa [P, planeMap_eq] using hXt
    subst hXP
    exact fun hXT => (hTU hXT).2 ⟨_, .inr ⟨t, ⟨ht, hfar t ht hzero⟩, rfl⟩, rfl⟩
  refine ⟨⟨Φ, hΦ, hΦ'⟩, fun Y hY => hfixT Y fun hYT => hY (hTU hYT).1, ?_,
    fun f hf hf2 X hX hzero => ?_⟩
  · refine ncard_lt_ncard ⟨?_, fun hsup => ?_⟩ (finite_crossings (φ := φ) (h := h) hK hh htr)
    · rintro X ⟨hzero, f, hf, hf2, hX⟩
      exact ⟨(hleft f hf hf2.le X hX hzero).2, f, hf, hf2, hX⟩
    have hxz := (hsup (a := x)
      ⟨h0, _, hedge, Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩).1
    have hxP : P ((u 0).re : ℂ) = x := by rw [hre0]; exact hu0
    obtain ⟨hx0, hx1⟩ := huW 0 (left_mem_Icc.2 zero_le_one)
    rw [hu.im_zero, add_zero] at hx1
    have := hfar (u 0).re ⟨hx0.le, hx1.le⟩ (by rw [hxP]; exact hxz)
    rw [hmdef, hcdef, show (u 0).re - ((u 0).re + (u 1).re) / 2 =
      ((u 0).re - (u 1).re) / 2 by ring, abs_div, abs_two] at this
    linarith
  · obtain ⟨hXT, hzero'⟩ := hleft f hf hf2 X hX hzero
    obtain ⟨v, hv, hne'⟩ := htr f hf X hX hzero'
    refine ⟨v, hv, ?_⟩
    have heq : h ∘ Φ ∘ φ =ᶠ[𝓝 X] h ∘ φ := by
      filter_upwards [(hφc.continuousAt (hU.mem_nhds (hKU (K.convexHull_subset_space hf hX))))
        |>.eventually (hTc.isOpen_compl.mem_nhds hXT)] with Y hY
      simp [hfixT _ hY]
    show fderiv ℝ (h ∘ Φ ∘ φ) X v ≠ 0
    rwa [heq.fderiv_eq]

/-- **The bigon push for sphere systems.**  If a sphere system with zeros inside a mesh and
transverse to it has a trace that returns to a side, a diffeomorphism gives such a system with
fewer crossings, and keeps finitely many given good pieces inside the mesh. -/
theorem exists_crossingNumber_lt_of_not_hasNormalTrace (hK : IsMesh K φ)
    (hh : IsSphereSystem h) (hz : {x | h x = 0} ⊆ interior (φ '' K.space))
    (htr : IsTransverseTo K (h ∘ φ)) (hret : ¬HasNormalTrace K (h ∘ φ)) {F : Set (Set N)}
    (hF : F ⊆ goodPieces K φ h) (hFfin : F.Finite) :
    ∃ Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, {x | h (Φ x) = 0} ⊆ interior (φ '' K.space) ∧
      IsTransverseTo K ((h ∘ Φ) ∘ φ) ∧
      crossingNumber K ((h ∘ Φ) ∘ φ) < crossingNumber K (h ∘ φ) ∧
      ∀ P ∈ F, Φ ⁻¹' P ⊆ interior (φ '' K.space) := by
  classical
  simp only [HasNormalTrace, HasNormalTraces, Finset.Icc_self, Finset.mem_singleton,
    forall_eq, not_forall, exists_prop] at hret
  obtain ⟨s, hs, hs3, p, hp, q, hq, hpq, x, ⟨h0, hx⟩, y, hy, hxy, hne⟩ := hret
  obtain ⟨r, hpr, hqr, rfl⟩ : ∃ r, p ≠ r ∧ q ≠ r ∧ s = {p, q, r} := by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show ((s.erase p).erase q).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hq⟩),
        Finset.card_erase_of_mem hp, hs3])
    have hr' := hr.symm ▸ Finset.mem_singleton_self r
    simp only [Finset.mem_erase] at hr'
    exact ⟨r, hr'.2.1.symm, hr'.1.symm, (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hp, hq, hr'.2.2])
      (by simp [hs3, hpq, hr'.2.1.symm, hr'.1.symm])).symm⟩
  obtain ⟨Φ₁, hfix, hlt, hedges⟩ :=
    exists_push hK hh.contMDiff hz htr hpq hpr hqr hs hx hy (Ne.symm hne) h0 hxy
  set M : Set N := interior (φ '' K.space)
  have hM : ∀ Y, Φ₁ Y ∈ M → Y ∈ M := fun Y hY => by
    by_contra h'
    exact h' (hfix Y h' ▸ hY)
  have h₁ := hh.comp Φ₁
  obtain ⟨U, hU, hKU, hφU⟩ := hK.contMDiffOn
  have hKc : IsCompact (φ '' K.space) :=
    (hK.finite.isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hφU.continuousOn.mono hKU)
  have hPM : ∀ P ∈ F, P ⊆ M := fun P hP => (hF hP).2.1
  have hC : IsCompact (Φ₁ ⁻¹' ({x | h x = 0} ∪ ⋃₀ F)) :=
    Φ₁.toHomeomorph.isCompact_preimage.2 <| hh.isCompact_zeros.union <| by
      rw [sUnion_eq_biUnion]
      exact hFfin.isCompact_biUnion fun P hP => hKc.of_isClosed_subset
        (isClosed_of_mem_goodPieces hh.contMDiff.continuous (hF hP))
        ((hPM P hP).trans interior_subset)
  obtain ⟨Φ₂, -, hkeep, hΦ₂⟩ := exists_diffeomorph_transverse hK.finite hU hKU hφU isOpen_univ
    (subset_univ _) (ι := Unit) (h := fun _ => h ∘ Φ₁) (fun _ => h₁.contMDiff)
    (fun _ => h₁.regular) hC isOpen_interior
    (fun Y hY => hM Y (hY.elim (fun e => hz e) fun ⟨P, hP, hYP⟩ => hPM P hP hYP))
  exact ⟨Φ₂.trans Φ₁, fun Y hY => hkeep Y (.inl hY), (hΦ₂ ()).1,
    ((hΦ₂ ()).2 hedges).trans_lt hlt, fun P hP Y hY => hkeep Y (.inr ⟨P, hP, hY⟩)⟩

end KneserMilnor
