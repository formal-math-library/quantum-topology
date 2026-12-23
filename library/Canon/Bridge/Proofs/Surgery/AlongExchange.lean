/-
Surgery along the solid tori of a tube in the 3-sphere as an exchange of circle factors.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surgery.PeriodOne
import Canon.Bridge.Proofs.Surgery.SolidTorusExtension
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes
import Canon.WRT.LinkTrace

/-!
# Surgery along tubes as an exchange

`WRT.IsSurgeryAlong T o g` knows the map `g` only topologically near the solid tori. Here such a
surgery is an exchange `Canon.IsSurgeryExchange` along the tubes of `T` of period one, by a map
equal to `g` off all of these tubes, so in particular on every further solid torus disjoint from
them: the exchange that the tubes always have gives a manifold homeomorphic to the given one, and
the homeomorphism is smoothed over the new solid tori.

## Main result

* `WRT.IsSurgeryAlong.exists_isSurgeryExchange`: surgery along a tube is an exchange.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric

variable {n : ℕ}

namespace WRT

open Canon

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube K} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- Surgery along the solid tori of a tube in the 3-sphere is an exchange along its tubes of
period one, by a map which agrees with the given one off all of these tubes. -/
theorem IsSurgeryAlong.exists_isSurgeryExchange (h : IsSurgeryAlong T o g) :
    ∃ (σ : Fin n → ℝ × ℂ → M) (ψ : SphereThree → M),
      IsSurgeryExchange (ManifoldOrientation.sphere 3) o.toOther T.periodOne σ ψ ∧
        ∀ x, (∀ i p, T i p ≠ x) → ψ x = g x := by
  have hsys := T.isTubeSystem_periodOne
  obtain ⟨N, σ₀, ψ₀, g₀⟩ := hsys.exists_isSurgeryExchange (ManifoldOrientation.sphere 3)
  obtain ⟨hM, hg, hsm, hor⟩ := h
  -- the homeomorphism and its agreement with `g` on the exterior
  obtain ⟨e', he'⟩ := Kirby.Trace.exists_homeomorph_boundary_tube T g₀.isDehnSurgeryVia
  set e : N.carrier ≃ₜ M := e'.trans hM.symm with hedef
  have he : ∀ x ∈ T.exterior, e (ψ₀ x) = g x := fun x hx => by
    exact (Homeomorph.symm_apply_eq hM).2 (Subtype.ext ((he' ⟨x, hx⟩).trans (hg x hx).symm))
  have hclosed : IsOpen T.closedTubeᶜ := T.isCompact_closedTube.isClosed.isOpen_compl
  have hext : ∀ x, x ∉ T.closedTube → x ∈ T.exterior := fun x hx => by
    rw [T.closedTube_eq] at hx
    exact fun h' => hx (.inl h')
  have hnc : ∀ x, x ∈ T.exterior → x ∉ tubeCores T.periodOne := fun x hx h' =>
    hx (T.tubeCores_periodOne_subset h')
  have hgp : ∀ x, x ∉ T.closedTube →
      PreservesOrientationAt (ManifoldOrientation.sphere 3) o.toOther g x := fun x hx => by
    rw [← Manifold.toOther_sphereOrientation]
    exact (Manifold.Orientation.preservesAt_iff_other _ _ g x).1 (hor x hx)
  have hev : ∀ x, x ∉ T.closedTube → e ∘ ψ₀ =ᶠ[𝓝 x] g := fun x hx =>
    eventually_of_mem (hclosed.mem_nhds hx) fun z hz => he z (hext z hz)
  have hgd : ∀ x, x ∉ T.closedTube → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx => by
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨x⟩
    refine Canon.isLocalDiffeomorphAt_of_injOn hclosed hsm (fun a ha b hb hab => ?_)
      (fun y hy => (hgp y hy).bijective) hx
    refine g₀.injOn (hnc a (hext a ha)) (hnc b (hext b hb)) (e.injective ?_)
    rw [he a (hext a ha), he b (hext b hb), hab]
  have hed : ∀ x, x ∉ T.closedTube → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e (ψ₀ x) := fun x hx =>
    (g₀.isLocalDiffeomorphAt x (hnc x (hext x hx))).of_comp_right
      ((hgd x hx).congr_of_eventuallyEq (hev x hx))
  -- the new solid tori of radius four
  have hσs : IsTubeSystem fun i => σ₀ i ∘ tubeScale 4 := g₀.target_tubes.scale (by norm_num)
  set f : Fin n → Circle × ℂ → N.carrier := fun i => Link.onSolidTorus (σ₀ i ∘ tubeScale 4)
  have hfl := fun i => hσs.isLocalDiffeomorph_onSolidTorus i
  have hfi := fun i => hσs.injective_onSolidTorus i
  have hf4 : ∀ i (a : Circle) (w : ℂ),
      f i (a, w) = Link.onSolidTorus (σ₀ i) (a, (4 : ℝ) • w) := fun i a w => rfl
  have hfo : ∀ i (p : Circle × ℂ), 1 / 2 < ‖p.2‖ →
      ∃ x, x ∉ T.closedTube ∧ ψ₀ x = f i p := by
    rintro i ⟨a, w⟩ hw
    obtain ⟨r, b, hr, rfl⟩ := Canon.Link.IsSurgeryGluing.exists_polar (z := w)
      (norm_ne_zero_iff.1 (ne_of_gt (lt_trans (by norm_num) hw)))
    have hr2 : 1 / 2 < r := by simpa [abs_of_pos hr, Circle.norm_coe] using hw
    refine ⟨T i (Complex.arg b, ((4 * r : ℝ) : ℂ) * a), ?_, ?_⟩
    · rw [T.apply_mem_closedTube_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity), not_le]
      linarith
    · rw [hf4, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        g₀.onSolidTorus_eq i a b (by positivity : 0 < 4 * r)]
  set V : Fin n → Set N.carrier := fun i => f i '' (univ ×ˢ closedBall 0 1) with hV
  have hVd : ∀ i j y, y ∈ V i → y ∈ V j → i = j := by
    rintro i j _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact (hσs.eq_imp j i _ _ hq).1.symm
  have hcore : ∀ i t, σ₀ i (t, 0) ∈ V i := fun i t =>
    ⟨Canon.Link.tubeCover (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, by
      show Link.onSolidTorus _ _ = _
      rw [Link.onSolidTorus_tubeCover (hσs.periodic i)]
      simp⟩
  choose Ψ hΨ1 hΨ2 hΨ3 hΨ4 hΨ5 using fun i =>
    exists_extension_of_solidTorus N.orientation o.toOther e (hfi i) (hfl i) fun p hp => by
      obtain ⟨x, hx, hxe⟩ := hfo i p hp
      rw [← show ψ₀ x = Link.onSolidTorus (σ₀ i ∘ tubeScale 4) p from hxe]
      exact hed x hx
  have hVc : ∀ i, IsClosed (V i) := fun i =>
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (hfl i).contMDiff.continuous).isClosed
  have hUc : IsClosed (⋃ i, V i) := isClosed_iUnion_of_finite hVc
  -- the smoothed map
  classical
  set Φ : N.carrier → M := fun y => if hy : ∃ i, y ∈ V i then Ψ hy.choose y else e y with hΦ
  have hΦV : ∀ i y, y ∈ V i → Φ y = Ψ i y := fun i y hy => by
    rw [hΦ]
    simp only [dif_pos (show ∃ i, y ∈ V i from ⟨i, hy⟩)]
    rw [hVd _ i y (Exists.choose_spec (⟨i, hy⟩ : ∃ i, y ∈ V i)) hy]
  have hΦe : ∀ y, y ∉ ⋃ i, V i → Φ y = e y := fun y hy =>
    dif_neg fun h' => hy (mem_iUnion.2 h')
  have hΦev : ∀ y, y ∉ ⋃ i, V i → Φ =ᶠ[𝓝 y] e := fun y hy =>
    eventually_of_mem (hUc.isOpen_compl.mem_nhds hy) hΦe
  have hout : ∀ y, y ∉ ⋃ i, V i → ∃ x, x ∉ T.closedTube ∧ ψ₀ x = y := by
    intro y hy
    have hyc : y ∈ (tubeCores σ₀)ᶜ := fun hm => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
      exact hy (mem_iUnion.2 ⟨i, hcore i t⟩)
    obtain ⟨x, hx, rfl⟩ := g₀.image_compl.ge hyc
    refine ⟨x, fun hxT => ?_, rfl⟩
    obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
    rw [mem_closedBall_zero_iff] at hw
    have hw0 : w ≠ 0 := fun h0 => hx (mem_iUnion.2 ⟨i, s / (2 * π), by
      simp [mul_div_cancel₀ _ (two_mul π ▸ ne_of_gt (by positivity) : 2 * π ≠ 0), h0]⟩)
    obtain ⟨r, a, hr, rfl⟩ := Canon.Link.IsSurgeryGluing.exists_polar hw0
    have hr1 : r ≤ 1 := by simpa [abs_of_pos hr, Circle.norm_coe] using hw
    refine hy (mem_iUnion.2 ⟨i, (a, ((r / 4 : ℝ) : ℂ) * Circle.exp s), ⟨mem_univ _, ?_⟩, ?_⟩)
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · rw [hf4, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ r (by norm_num : (4 : ℝ) ≠ 0),
        g₀.onSolidTorus_eq i a _ hr, T.apply_arg_exp]
  have hΨd : ∀ i y, y ∈ (Ψ i).source → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Ψ i) y :=
    fun i y hy => ⟨{ toPartialEquiv := (Ψ i).toPartialEquiv
                     open_source := (Ψ i).open_source
                     open_target := (Ψ i).open_target
                     contMDiffOn_toFun := hΨ1 i
                     contMDiffOn_invFun := hΨ2 i }, hy, fun _ _ => rfl⟩
  have hΦl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ := by
    intro y
    by_cases hy : y ∈ ⋃ i, V i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      refine (hΨd i y (hΨ3 i hi)).congr_of_eventuallyEq ?_
      obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hi
      rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with hp' | hp'
      · filter_upwards [(hfl i).isLocalHomeomorph.isOpenMap.image_mem_nhds
          ((isOpen_univ.prod isOpen_ball).mem_nhds
            (show p ∈ univ ×ˢ ball (0 : ℂ) 1 from ⟨mem_univ _, mem_ball_zero_iff.2 hp'⟩))] with z hz
        exact hΦV i z (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hz)
      · have hb : ∀ᶠ z in 𝓝 (f i p), Ψ i z = e z :=
          (hΨ5 i).filter_mono (nhds_le_nhdsSet
            (mem_image_of_mem (f i)
              (⟨mem_univ _, mem_sphere_zero_iff_norm.2 hp'⟩ : p ∈ univ ×ˢ sphere (0 : ℂ) 1)))
        have hj : ∀ᶠ z in 𝓝 (f i p), ∀ j, j ≠ i → z ∉ V j := by
          refine eventually_all.2 fun j => ?_
          by_cases hji : j = i
          · exact Eventually.of_forall fun z h' => absurd hji h'
          · exact eventually_of_mem ((hVc j).isOpen_compl.mem_nhds fun hm =>
              hji (hVd j i _ hm ⟨p, ⟨mem_univ _, hp⟩, rfl⟩)) fun z hz _ => hz
        filter_upwards [hb, hj] with z hzb hzj
        by_cases hzi : z ∈ V i
        · exact hΦV i z hzi
        · rw [hΦe z fun hz => by
            obtain ⟨j, hj'⟩ := mem_iUnion.1 hz
            by_cases hji : j = i
            · exact hzi (hji ▸ hj')
            · exact hzj j hji hj', hzb]
    · obtain ⟨x, hx, rfl⟩ := hout y hy
      exact (hed x hx).congr_of_eventuallyEq (hΦev _ hy)
  have hΦim : ∀ i y, y ∈ V i → Φ y ∈ e '' V i := fun i y hy => by
    rw [hΦV i y hy, ← hΨ4 i]
    exact mem_image_of_mem _ hy
  have hΦinj : Injective Φ := by
    intro a b hab
    by_cases ha : a ∈ ⋃ i, V i <;> by_cases hb : b ∈ ⋃ i, V i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      obtain ⟨j, hj⟩ := mem_iUnion.1 hb
      obtain rfl : i = j := by
        obtain ⟨u, hu, hue⟩ := hΦim i a hi
        obtain ⟨v, hv, hve⟩ := hΦim j b hj
        exact hVd i j u hu (e.injective ((hue.trans hab).trans hve.symm) ▸ hv)
      rw [hΦV i a hi, hΦV i b hj] at hab
      exact (Ψ i).injOn (hΨ3 i hi) (hΨ3 i hj) hab
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      obtain ⟨u, hu, hue⟩ := hΦim i a hi
      rw [hab, hΦe b hb] at hue
      exact absurd (mem_iUnion.2 ⟨i, e.injective hue ▸ hu⟩) hb
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hb
      obtain ⟨u, hu, hue⟩ := hΦim i b hi
      rw [← hab, hΦe a ha] at hue
      exact absurd (mem_iUnion.2 ⟨i, e.injective hue ▸ hu⟩) ha
    · rw [hΦe a ha, hΦe b hb] at hab
      exact e.injective hab
  have hΦsurj : Surjective Φ := by
    intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    by_cases hy : y ∈ ⋃ i, V i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨w, hw, hwe⟩ := (hΨ4 i).ge ⟨y, hi, rfl⟩
      exact ⟨w, (hΦV i w hw).trans hwe⟩
    · exact ⟨y, hΦe y hy⟩
  -- orientation
  have : ConnectedSpace N.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∉ ⋃ i, V i := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Classical.arbitrary _, by simp⟩
    · refine ⟨f ⟨0, hn⟩ (1, 2), fun hm => ?_⟩
      obtain ⟨i, p, ⟨-, hp⟩, e'⟩ := mem_iUnion.1 hm
      obtain ⟨rfl, h2, -⟩ := hσs.eq_imp _ _ _ _ e'
      have h3 : p.2 = 2 := h2
      rw [h3, mem_closedBall_zero_iff] at hp
      norm_num at hp
  have hΦor : ∀ y, PreservesOrientationAt N.orientation o.toOther Φ y := fun y => by
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => ((hΦl z).contMDiffAt).of_le (by simp))
      (fun z _ => bijective_differential (hΦl z) (by simp)) (mem_univ y₀) ?_ (mem_univ y)
    obtain ⟨x, hx, rfl⟩ := hout y₀ hy₀
    have hloc := g₀.isLocalDiffeomorphAt x (hnc x (hext x hx))
    refine PreservesOrientationAt.of_comp_right (g := Φ)
      (g₀.preservesOrientation x (hnc x (hext x hx))) ?_
      ((hΦl _).mdifferentiableAt (by simp)) (hloc.mdifferentiableAt (by simp))
    refine PreservesOrientationAt.congr (f := g) (hgp x hx) (EventuallyEq.symm ?_)
    filter_upwards [hloc.contMDiffAt.continuousAt.eventually (hΦev _ hy₀), hev x hx] with z h1 h2
    exact (h1.trans h2).symm
  refine ⟨fun i => Φ ∘ σ₀ i, Φ ∘ ψ₀, ⟨hsys,
    ⟨fun i p => (g₀.target_tubes.isLocalDiffeomorph i p).comp _ _ (hΦl _),
      fun i t z => congrArg Φ (g₀.target_tubes.periodic i t z),
      fun i j p q he => g₀.target_tubes.eq_imp i j p q (hΦinj he)⟩,
    fun x hx => (g₀.isLocalDiffeomorphAt x hx).comp _ _ (hΦl _),
    fun a ha b hb hab => g₀.injOn ha hb (hΦinj hab), ?_,
    fun x hx => (hΦor _).comp (g₀.preservesOrientation x hx)
      ((hΦl _).mdifferentiableAt (by simp))
      ((g₀.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)),
    fun i t u r hr => congrArg Φ (g₀.exchange i t u r hr)⟩, fun x hx => ?_⟩
  · rw [image_comp, g₀.image_compl, image_compl_eq ⟨hΦinj, hΦsurj⟩]
    congr 1
    simp only [tubeCores, image_iUnion, ← range_comp]
    rfl
  · have hxT : x ∉ T.closedTube := fun hm => by
      obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hm
      exact hx i p rfl
    have hy : ψ₀ x ∉ ⋃ i, V i := fun hm => by
      obtain ⟨i, ⟨a, w⟩, -, hp⟩ := mem_iUnion.1 hm
      rw [hf4] at hp
      by_cases hw : w = 0
      · exact g₀.image_compl.le ⟨x, hnc x (hext x hxT), rfl⟩
          (mem_iUnion.2 ⟨i, _, (show σ₀ i (_, 0) = ψ₀ x by rw [← hp, hw, smul_zero]; rfl)⟩)
      · obtain ⟨r, b, hr, hwr⟩ := Canon.Link.IsSurgeryGluing.exists_polar (z := (4 : ℝ) • w)
          (smul_ne_zero (by norm_num) hw)
        rw [hwr, g₀.onSolidTorus_eq i a b hr] at hp
        refine hx i _ (g₀.injOn (fun hm' => ?_) (hnc x (hext x hxT)) hp)
        obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm'
        exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero a))
          (T.injective hs).2.1.symm
    show Φ (ψ₀ x) = g x
    rw [hΦe _ hy, he x (hext x hxT)]

end WRT
