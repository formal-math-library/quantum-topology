/-
A tube whose boundary has a collar of fibres can be given linear fibres over a shell of radii.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertFilling.TubeExtension
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic

/-!
# Linear shells

Let the boundary torus of a tube in the three-sphere have a collar that consists of fibres. After
the tube is composed with a self-homeomorphism of the solid torus that keeps the core the fibres
on its boundary are orbits of a linear circle action, and the collar continues the tube: the
fibres over a shell of radii are then linear.

## Main results

* `Manifold3.SeifertFibration.exists_linearShell`
-/

open Set Metric Topology
open Canon.Manifold.CollaredDisc (direction coe_direction)

namespace Manifold3

namespace SeifertFibration

/-- A continuous injection of `S¹ × ℂ` is an open embedding if the images of the open tubes of
large radii are open. -/
theorem isOpenEmbedding_of_isOpen_image_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Circle × ℂ → X} (hf : Continuous f) (hi : Function.Injective f)
    (ho : ∀ R, 1 < R → IsOpen (f '' (univ ×ˢ ball 0 R))) : IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hf hi fun O hO => ?_
  have key : f '' O = ⋃ k : ℕ, (f '' (univ ×ˢ ball 0 (k + 2)) \
      f '' ((univ ×ˢ closedBall 0 (k + 2)) \ O)) := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ‖p.2‖
      refine ⟨k, ⟨p, ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩, ?_⟩
      rintro ⟨q, hq, hqp⟩
      exact hq.2 (hi hqp ▸ hp)
    · rintro ⟨k, ⟨p, hp, rfl⟩, hn⟩
      exact ⟨p, by_contra fun h => hn ⟨p, ⟨⟨trivial, ball_subset_closedBall hp.2⟩, h⟩, rfl⟩, rfl⟩
  rw [key]
  refine isOpen_iUnion fun k => (ho _ (by linarith [k.cast_nonneg (α := ℝ)])).sdiff ?_
  exact (((isCompact_univ.prod (isCompact_closedBall _ _)).diff hO).image hf).isClosed

variable {U : Set Canon.SphereThree}

/-- **Linear shells.** A tube whose boundary torus has a collar of fibres can be changed, keeping
the core and the closed unit tube, so that the fibres over the radii in `(1/2, 2)` are the orbits
of a linear action. -/
theorem exists_linearShell (S : SeifertFibration ↥U)
    {g : Circle × ℂ → Canon.SphereThree} (hg : IsOpenEmbedding g)
    {e : Canon.Torus × ℝ → Canon.SphereThree} (he : S.IsFibredCollar e)
    (hcore : Disjoint (range e) (range fun w => g (w, (0 : ℂ))))
    (hfr : frontier (g '' (univ ×ˢ closedBall 0 1)) = range fun x => e (x, 0))
    (hside : ∀ p, e p ∈ g '' (univ ×ˢ closedBall 0 1) ↔ 0 ≤ p.2) :
    ∃ (g' : Circle × ℂ → Canon.SphereThree) (a b : ℤ), IsOpenEmbedding g' ∧
      range g' = g '' (univ ×ˢ closedBall 0 1) ∪ range e ∧
      (range fun w => g' (w, (0 : ℂ))) = (range fun w => g (w, (0 : ℂ))) ∧
      g' '' (univ ×ˢ closedBall 0 1) = g '' (univ ×ˢ closedBall 0 1) ∧
      IsCoprime a b ∧ S.HasLinearShell g' a b (Ioo (1 / 2) 2) := by
  classical
  set V := g '' (univ ×ˢ closedBall 0 1) with hV
  have hVc : IsClosed V :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed
  have heo := he.isOpenEmbedding
  -- the interior and the boundary of the tube
  have hfr' : (range fun x => e (x, 0)) = g '' (univ ×ˢ sphere 0 1) := by
    rw [← hfr, hV, IsClosed.frontier_eq hVc]
    apply Subset.antisymm
    · rintro _ ⟨⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩, hn⟩
      refine ⟨(w, z), ⟨trivial, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
      refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h => hn ?_)
      exact interior_maximal (image_mono (prod_mono_right ball_subset_closedBall))
        (hg.isOpenMap _ (isOpen_univ.prod isOpen_ball))
        ⟨(w, z), ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩
    · rintro _ ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨⟨(w, z), ⟨trivial, mem_closedBall_zero_iff.2 hz.le⟩, rfl⟩, fun hn => ?_⟩
      have h1 := hg.continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 hn)
      rw [hg.injective.preimage_image, nhds_prod_eq, Filter.mem_prod_iff] at h1
      obtain ⟨A, hA, B, hB, hAB⟩ := h1
      have h2 : B ⊆ closedBall 0 1 := fun z' hz' =>
        (hAB (show (w, z') ∈ A ×ˢ B from ⟨mem_of_mem_nhds hA, hz'⟩)).2
      have h3 := mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hB h2)
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hz] at h3
      exact lt_irrefl _ h3
  have hinnerV : g '' (univ ×ˢ ball 0 1) = V \ range fun x => e (x, 0) := by
    rw [hfr', hV, ← image_sdiff hg.injective, prod_sdiff_prod, closedBall_sdiff_sphere]
    simp
  -- the boundary in the coordinates of the collar
  have hb : ∀ s : Canon.Torus, ∃ x, e (x, 0) = g (s.1, (s.2 : ℂ)) := fun s =>
    hfr'.symm.subset ⟨(s.1, (s.2 : ℂ)), ⟨trivial, mem_sphere_zero_iff_norm.2 s.2.norm_coe⟩, rfl⟩
  choose φ₀ hφ₀ using hb
  have hφb : Function.Bijective φ₀ := by
    constructor
    · intro s t h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hg.injective ((hφ₀ s).symm.trans (h ▸ hφ₀ t)))
      exact Prod.ext h1 (Circle.coe_inj.1 h2)
    · intro x
      obtain ⟨⟨w, z⟩, ⟨-, hz⟩, hx⟩ := hfr'.subset ⟨x, rfl⟩
      refine ⟨(w, ⟨z, hz⟩), congrArg Prod.fst (heo.injective (?_ : e (_, 0) = e (x, 0)))⟩
      rw [hφ₀]
      exact hx
  have hφc : Continuous φ₀ := by
    have h1 : IsEmbedding fun x : Canon.Torus => e (x, 0) :=
      heo.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    rw [h1.continuous_iff, show (fun x => e (x, 0)) ∘ φ₀ = fun s => g (s.1, (s.2 : ℂ)) from
      funext hφ₀]
    exact hg.continuous.comp (by fun_prop)
  set φ : Canon.Torus ≃ₜ Canon.Torus :=
    hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ₀ hφb)
  have hφ : ∀ s, e (φ s, 0) = g (s.1, (s.2 : ℂ)) := hφ₀
  -- the straightened tube
  obtain ⟨Ψ, β, hΨc, hΨb, hcases⟩ := exists_fibredSolidTorus_or_meridian φ
  obtain ⟨a, b, hab, hrel⟩ : ∃ a b : ℤ, IsCoprime a b ∧ ∀ x y : Canon.Torus,
      (φ (β x)).1 = (φ (β y)).1 ↔ ∃ θ : Circle, y = (θ ^ a * x.1, θ ^ b * x.2) := by
    rcases hcases with ⟨p, q, hpq, -, h⟩ | ⟨u, hu, h⟩
    · refine ⟨q, p, hpq.symm, fun x y => (h x y).trans ⟨?_, ?_⟩⟩
      · rintro ⟨θ, h1, h2⟩
        exact ⟨θ, Prod.ext h2 (Circle.coe_inj.1 (h1.trans (Circle.coe_mul _ _).symm))⟩
      · rintro ⟨θ, rfl⟩
        exact ⟨θ, Circle.coe_mul _ _, rfl⟩
    · refine ⟨0, 1, isCoprime_one_right, fun x y => ?_⟩
      rw [h, h]
      constructor
      · intro hxy
        refine ⟨y.2 / x.2, Prod.ext ?_ ?_⟩
        · rcases hu with rfl | rfl <;> simp_all
        · simp
      · rintro ⟨θ, rfl⟩
        simp
  -- the push along the collar
  set π₀ : ℝ → ℝ := fun t => t + max 0 (1 - |t| / 3) with hπ₀
  have hπ₀c : Continuous π₀ := by rw [hπ₀]; fun_prop
  have hπ₀i : StrictMono π₀ := by
    intro s t hst
    have h1 : |t| ≤ |s| + (t - s) := by
      have := abs_add_le s (t - s)
      rwa [add_sub_cancel, abs_of_pos (sub_pos.2 hst)] at this
    have h2 : max 0 (1 - |s| / 3) ≤ max 0 (1 - |t| / 3) + (t - s) / 3 :=
      max_le (by linarith [le_max_left 0 (1 - |t| / 3)])
        (by linarith [le_max_right 0 (1 - |t| / 3)])
    simp only [hπ₀]
    linarith
  have hπ₀0 : π₀ 0 = 1 := by simp [hπ₀]
  have hπ₀id : ∀ t, 3 ≤ |t| → π₀ t = t := fun t ht => by
    simp only [hπ₀]
    rw [max_eq_left (by linarith), add_zero]
  set P : Canon.SphereThree → Canon.SphereThree := fun x =>
    if h : x ∈ range e then e ((heo.isEmbedding.toHomeomorph.symm ⟨x, h⟩).1,
      π₀ (heo.isEmbedding.toHomeomorph.symm ⟨x, h⟩).2) else x with hP
  have hPe : ∀ p, P (e p) = e (p.1, π₀ p.2) := fun p => by
    rw [hP]
    simp only [mem_range_self, dite_true]
    rw [show (⟨e p, mem_range_self p⟩ : range e) = heo.isEmbedding.toHomeomorph p from rfl,
      Homeomorph.symm_apply_apply]
  have hPout : ∀ x, x ∉ range e → P x = x := fun x hx => dif_neg hx
  have hPc : Continuous P := by
    set C := e '' (univ ×ˢ Icc (-3) 3)
    have hC : IsClosed C :=
      ((isCompact_univ.prod isCompact_Icc).image heo.continuous).isClosed
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [ContinuousAt, ← heo.map_nhds_eq, Filter.tendsto_map'_iff, hPe]
      rw [show P ∘ e = fun p => e (p.1, π₀ p.2) from funext hPe]
      exact (heo.continuous.comp (by fun_prop : Continuous fun p : Canon.Torus × ℝ =>
        (p.1, π₀ p.2))).continuousAt
    · refine (continuousAt_id.congr ?_)
      filter_upwards [hC.isOpen_compl.mem_nhds (fun h => hx (image_subset_range _ _ h))] with y hy
      by_cases hye : y ∈ range e
      · obtain ⟨p, rfl⟩ := hye
        rw [hPe, hπ₀id, id]
        by_contra h
        exact hy ⟨p, ⟨trivial, abs_le.1 (not_le.1 h).le⟩, rfl⟩
      · exact (hPout y hye).symm
  have hPi : Function.Injective P := by
    intro x y h
    by_cases hx : x ∈ range e <;> by_cases hy : y ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [hPe, hPe] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (heo.injective h)
      rw [show p = q from Prod.ext h1 (hπ₀i.injective h2)]
    · obtain ⟨p, rfl⟩ := hx
      rw [hPe, hPout y hy] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨q, rfl⟩ := hy
      rw [hPe, hPout x hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hPout x hx, hPout y hy] at h
  -- the new tube
  set G : Canon.SolidTorus → Canon.SphereThree := fun s => g ((Ψ s).1, ((Ψ s).2 : ℂ)) with hG
  have hGc : Continuous G := hg.continuous.comp (by fun_prop)
  have hGb : ∀ x, G (Canon.SolidTorus.boundaryMap x) = e (φ (β x), 0) := fun x => by
    rw [hφ, hG]
    simp only [hΨb]
    rfl
  have hGV : range G = V := by
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, ⟨trivial, (Ψ s).2.2⟩, rfl⟩
    · rintro _ ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩
      exact ⟨Ψ.symm (w, ⟨z, hz⟩), by simp [hG]⟩
  have hGi : Function.Injective G := fun s t h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hg.injective h)
    exact Ψ.injective (Prod.ext h1 (Subtype.ext h2))
  set inner : Circle × ℂ → Canon.SphereThree := fun q =>
    P (G (q.1, ⟨((max 1 (2 * ‖q.2‖))⁻¹ : ℝ) • ((2 : ℝ) • q.2), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _⟩)) with hinner
  set outer : Circle × ℂ → Canon.SphereThree := fun q =>
    e (φ (β (q.1, direction q.2)), 2 - 2 * ‖q.2‖) with houter
  set g' : Circle × ℂ → Canon.SphereThree := fun q =>
    if ‖q.2‖ ≤ 1 / 2 then inner q else outer q with hg'
  -- both formulas on the middle radius
  have hmid : ∀ q : Circle × ℂ, ‖q.2‖ = 1 / 2 → inner q = outer q := by
    intro q hq
    have hd : (2 : ℝ) • q.2 = (direction q.2 : ℂ) := by
      rw [coe_direction (norm_ne_zero_iff.1 (by rw [hq]; norm_num)), hq]
      norm_num
    have hs : inner q = P (G (Canon.SolidTorus.boundaryMap (q.1, direction q.2))) := by
      refine congrArg (fun s => P (G (q.1, s))) (Subtype.ext ?_)
      show (max 1 (2 * ‖q.2‖))⁻¹ • ((2 : ℝ) • q.2) = _
      rw [hq, show max (1 : ℝ) (2 * (1 / 2)) = 1 by norm_num, inv_one, one_smul, hd]
    rw [hs, hGb, hPe, hπ₀0, houter]
    simp only [hq]
    norm_num
  have hin : ∀ q : Circle × ℂ, ‖q.2‖ ≤ 1 / 2 → g' q = inner q := fun q hq => if_pos hq
  have hout : ∀ q : Circle × ℂ, 1 / 2 ≤ ‖q.2‖ → g' q = outer q := fun q hq => by
    rcases hq.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · exact (if_pos h.ge).trans (hmid q h.symm)
  have hg'c : Continuous g' := by
    refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ fun q hq => hmid q hq
    · refine (hPc.comp (hGc.comp (continuous_fst.prodMk
        (Continuous.subtype_mk ?_ _)))).continuousOn
      exact (((continuous_const (y := (1 : ℝ))).max
        (by fun_prop : Continuous fun q : Circle × ℂ => 2 * ‖q.2‖)).inv₀ fun q =>
          ne_of_gt (lt_max_of_lt_left one_pos)).smul
        (by fun_prop : Continuous fun q : Circle × ℂ => (2 : ℝ) • q.2)
    · refine heo.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop))
      refine (φ.continuous.comp β.continuous).comp_continuousOn (continuousOn_fst.prodMk ?_)
      refine Canon.SolidTorus.continuousOn_direction.comp continuousOn_snd fun q hq => ?_
      exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (show (1 / 2 : ℝ) ≤ ‖q.2‖ from hq))
  -- the images of the inner part
  have hinV : ∀ q, inner q ∈ P '' V := fun q => ⟨_, hGV ▸ ⟨_, rfl⟩, rfl⟩
  have hPV : ∀ p : Canon.Torus × ℝ, p.2 < 1 → e p ∉ P '' V := by
    rintro p hp ⟨y, hyV, hy⟩
    by_cases hye : y ∈ range e
    · obtain ⟨q, rfl⟩ := hye
      rw [hPe] at hy
      rw [← congrArg Prod.snd (heo.injective hy), ← hπ₀0] at hp
      have := hπ₀i.le_iff_le.2 ((hside q).1 hyV)
      linarith
    · rw [hPout y hye] at hy
      exact hye ⟨p, hy.symm⟩
  have hsc : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → (max 1 (2 * ‖z‖))⁻¹ • ((2 : ℝ) • z) = (2 : ℝ) • z := by
    intro z hz
    rw [max_eq_left (by linarith), inv_one, one_smul]
  have hzero : ∀ p : Canon.SolidTorus, ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 / 2 ∧ inner q = P (G p) := by
    rintro ⟨w, z, hz⟩
    have h2 : ‖(1 / 2 : ℝ) • z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := mem_closedBall_zero_iff.1 hz
      linarith
    refine ⟨(w, (1 / 2 : ℝ) • z), h2, congrArg (fun s => P (G (w, s))) (Subtype.ext ?_)⟩
    exact (hsc _ h2).trans (by rw [smul_smul]; norm_num)
  have hg'i : Function.Injective g' := by
    intro q q' h
    rcases le_or_gt ‖q.2‖ (1 / 2) with h1 | h1 <;> rcases le_or_gt ‖q'.2‖ (1 / 2) with h2 | h2
    · rw [hin q h1, hin q' h2] at h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hGi (hPi h))
      have e2' := congrArg Subtype.val e2
      exact Prod.ext e1 (smul_right_injective ℂ (two_ne_zero : (2 : ℝ) ≠ 0)
        ((hsc _ h1).symm.trans (e2'.trans (hsc _ h2))))
    · rw [hin q h1, hout q' h2.le] at h
      exact absurd (h ▸ hinV q) (hPV _ (by linarith))
    · rw [hout q h1.le, hin q' h2] at h
      exact absurd (h.symm ▸ hinV q') (hPV _ (by linarith))
    · rw [hout q h1.le, hout q' h2.le] at h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (heo.injective h)
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (β.injective (φ.injective e1))
      have hn : ‖q.2‖ = ‖q'.2‖ := by linarith
      refine Prod.ext e3 ?_
      rw [← Canon.SolidTorus.norm_smul_direction q.2, ← Canon.SolidTorus.norm_smul_direction q'.2,
        hn, show direction q.2 = direction q'.2 from e4]
  -- the images of the tubes
  have himage : ∀ (A : Set ℂ) (T : Set ℝ), closedBall 0 (1 / 2) ⊆ A →
      (∀ z : ℂ, z ∈ A ↔ 2 - 2 * ‖z‖ ∈ T) →
      g' '' (univ ×ˢ A) = P '' V ∪ e '' (univ ×ˢ (T ∩ Iic 1)) := by
    intro A T hA hT
    apply Subset.antisymm
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      rcases le_or_gt ‖q.2‖ (1 / 2) with h | h
      · exact Or.inl (hin q h ▸ hinV q)
      · rw [hout q h.le]
        exact Or.inr ⟨(_, 2 - 2 * ‖q.2‖), ⟨trivial, (hT _).1 hq,
          show 2 - 2 * ‖q.2‖ ≤ 1 by linarith⟩, rfl⟩
    · rintro _ (⟨y, hy, rfl⟩ | ⟨⟨x, t⟩, ⟨-, ht, ht1⟩, rfl⟩)
      · obtain ⟨p, rfl⟩ := hGV.symm ▸ hy
        obtain ⟨q, hq, hqe⟩ := hzero p
        exact ⟨q, ⟨trivial, hA (mem_closedBall_zero_iff.2 hq)⟩, (hin q hq).trans hqe⟩
      · set r := (2 - t) / 2 with hr
        have hr2 : 1 / 2 ≤ r := by rw [hr]; linarith [show t ≤ 1 from ht1]
        set s := β.symm (φ.symm x)
        have hn : ‖(r : ℂ) * (s.2 : ℂ)‖ = r := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        refine ⟨(s.1, (r : ℂ) * (s.2 : ℂ)), ⟨trivial, (hT _).2 ?_⟩, ?_⟩
        · rw [hn, hr]
          convert ht using 1
          ring
        · rw [hout _ (by rw [hn]; exact hr2), houter]
          simp only [hn]
          have hd : direction ((r : ℂ) * (s.2 : ℂ)) = s.2 := Circle.ext (by
            rw [coe_direction (norm_ne_zero_iff.1 (by rw [hn]; linarith)), hn,
              ← Complex.real_smul, inv_smul_smul₀ (by linarith : r ≠ 0)])
          rw [hd]
          simp [s, hr]
          ring_nf
  have hPVsub : P '' V ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hye : y ∈ range e
    · obtain ⟨q, rfl⟩ := hye
      rw [hPe, hside]
      have := hπ₀i.le_iff_le.2 ((hside q).1 hy)
      rw [hπ₀0] at this
      linarith
    · rwa [hPout y hye]
  have hVsub : ∀ y ∈ V, y ∈ P '' V ∪ e '' (univ ×ˢ Icc 0 1) := by
    intro y hy
    by_cases hye : y ∈ range e
    · obtain ⟨⟨x, t⟩, rfl⟩ := hye
      rcases le_or_gt t 1 with h | h
      · exact Or.inr ⟨(x, t), ⟨trivial, (hside (x, t)).1 hy, h⟩, rfl⟩
      · obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (le_max_of_le_left (by linarith) :
          (0 : ℝ) ≤ max t 3) hπ₀c.continuousOn (show t ∈ Icc (π₀ 0) (π₀ (max t 3)) from
            ⟨by rw [hπ₀0]; linarith,
              by rw [hπ₀id _ (by rw [abs_of_nonneg (by positivity)]; exact le_max_right _ _)]
                 exact le_max_left _ _⟩)
        exact Or.inl ⟨e (x, s), (hside (x, s)).2 hs.1, by rw [hPe, hst]⟩
    · exact Or.inl ⟨y, hy, hPout y hye⟩
  have hmono : ∀ T : Set ℝ, Icc 0 1 ⊆ T →
      e '' (univ ×ˢ Icc 0 1) ⊆ e '' (univ ×ˢ (T ∩ Iic 1)) := fun T hT =>
    image_mono (prod_mono_right fun t ht => ⟨hT ht, ht.2⟩)
  have hball : g' '' (univ ×ˢ closedBall 0 1) = V := by
    rw [himage (closedBall 0 1) (Ici 0) (closedBall_subset_closedBall (by norm_num)) fun z => by
      rw [mem_closedBall_zero_iff, mem_Ici]
      constructor <;> intro h <;> linarith, Ici_inter_Iic]
    refine Subset.antisymm (union_subset hPVsub ?_) hVsub
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact (hside p).2 hp.1
  have hrange : range g' = V ∪ range e := by
    rw [← image_univ, ← univ_prod_univ, himage univ univ (subset_univ _) (fun z => by simp)]
    refine Subset.antisymm (union_subset_union hPVsub (image_subset_range _ _)) ?_
    rintro y (hy | ⟨⟨x, t⟩, rfl⟩)
    · exact (hVsub y hy).imp_right fun h => hmono univ (subset_univ _) h
    · rcases le_or_gt t 1 with h | h
      · exact Or.inr ⟨(x, t), ⟨trivial, trivial, h⟩, rfl⟩
      · exact (hVsub _ ((hside (x, t)).2 (by linarith : (0 : ℝ) ≤ t))).imp_right
          fun h => hmono univ (subset_univ _) h
  have hopen : IsOpenEmbedding g' := by
    refine isOpenEmbedding_of_isOpen_image_ball hg'c hg'i fun R hR => ?_
    have hR' : 2 - 2 * R < 0 := by linarith
    have hkey : g' '' (univ ×ˢ ball 0 R) =
        g '' (univ ×ˢ ball 0 1) ∪ e '' (univ ×ˢ Ioi (2 - 2 * R)) := by
      rw [himage (ball 0 R) (Ioi (2 - 2 * R)) (closedBall_subset_ball (by linarith)) fun z => by
        rw [mem_ball_zero_iff, mem_Ioi]
        constructor <;> intro h <;> linarith, hinnerV]
      apply Subset.antisymm
      · rintro y (hy | ⟨p, ⟨-, hp, -⟩, rfl⟩)
        · by_cases h0 : y ∈ range fun x => e (x, 0)
          · obtain ⟨x, rfl⟩ := h0
            exact Or.inr ⟨(x, 0), ⟨trivial, hR'⟩, rfl⟩
          · exact Or.inl ⟨hPVsub hy, h0⟩
        · exact Or.inr ⟨p, ⟨trivial, hp⟩, rfl⟩
      · rintro y (⟨hy, -⟩ | ⟨p, ⟨-, hp⟩, rfl⟩)
        · exact (hVsub y hy).imp_right fun h =>
            hmono _ (fun t ht => show 2 - 2 * R < t by linarith [ht.1]) h
        · rcases le_or_gt p.2 1 with h | h
          · exact Or.inr ⟨p, ⟨trivial, hp, h⟩, rfl⟩
          · exact (hVsub _ ((hside p).2 (by linarith))).imp_right fun h =>
              hmono _ (fun t ht => show 2 - 2 * R < t by linarith [ht.1]) h
    rw [hkey]
    exact (hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)).union
      (heo.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
  refine ⟨g', a, b, hopen, hrange, ?_, hball, hab, ?_⟩
  · have hcz : ∀ w, g' (w, (0 : ℂ)) = G (Canon.SolidTorus.core w) := fun w => by
      have hGcore : G (Canon.SolidTorus.core w) ∈ range fun w => g (w, (0 : ℂ)) := by
        obtain ⟨v, hv⟩ := hΨc.subset ⟨_, ⟨w, rfl⟩, rfl⟩
        refine ⟨v, ?_⟩
        simp only [hG]
        rw [← hv]
        rfl
      have h0 : G (Canon.SolidTorus.core w) ∉ range e := fun h =>
        disjoint_left.1 hcore h hGcore
      rw [hin _ (by simp), hinner, ← hPout _ h0]
      simp [Canon.SolidTorus.core]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, hv⟩ := hΨc.subset ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨v, ?_⟩
      simp only [hcz, hG]
      rw [← hv]
      rfl
    · rintro ⟨v, rfl⟩
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hΨc.symm.subset ⟨v, rfl⟩
      refine ⟨w, ?_⟩
      simp only [hcz, hG]
      rw [hw]
      rfl
  · intro w z hz y
    obtain ⟨hz1, hz2⟩ := hz
    have hd : ∀ θ : Circle, direction (((θ ^ b : Circle) : ℂ) * z) = θ ^ b * direction z := by
      intro θ
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      refine Circle.ext ?_
      rw [coe_direction (mul_ne_zero (Circle.coe_ne_zero _) hz0), Circle.coe_mul,
        coe_direction hz0, norm_mul, Circle.norm_coe, one_mul, mul_smul_comm]
    have hn : ∀ θ : Circle, ‖((θ ^ b : Circle) : ℂ) * z‖ = ‖z‖ := fun θ => by
      rw [norm_mul, Circle.norm_coe, one_mul]
    rw [hout (w, z) (show 1 / 2 ≤ ‖z‖ by linarith), houter]
    simp only
    rw [he.sameFibre_iff]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨θ, hθ⟩ := (hrel (w, direction z) (β.symm (φ.symm ((φ (β (w, direction z))).1, v)))).1
        (by simp)
      refine ⟨θ, ?_⟩
      rw [hout _ (show 1 / 2 ≤ ‖((θ ^ b : Circle) : ℂ) * z‖ by rw [hn]; linarith), houter]
      simp only [hd, hn, ← hθ]
      simp
    · rintro ⟨θ, rfl⟩
      refine ⟨(φ (β (θ ^ a * w, θ ^ b * direction z))).2, ?_⟩
      rw [hout _ (show 1 / 2 ≤ ‖((θ ^ b : Circle) : ℂ) * z‖ by rw [hn]; linarith), houter]
      simp only [hd, hn]
      rw [(hrel (w, direction z) (θ ^ a * w, θ ^ b * direction z)).2 ⟨θ, rfl⟩]

end SeifertFibration

end Manifold3
