/-
Slides of holes and meridians inside the union of the copies.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan
import Canon.Lemmas.DiscEmbedding.Good.SquareCircle
import Mathlib.Topology.Homotopy.Basic

/-!
# Slides of holes and meridians

In the union of the copies of the layout of depth `k` the boundary of the hole of a move is freely
homotopic, along the arc of the move, to the boundary of the band of its torus in the cap met, and
the meridian of that torus, along its slide, to the boundary of the band of the torus one stage
lower.  The pieces are read as maps into the union.

## Main results

* `DiscEmbedding.CopyRoutes.capPoint_mem`, `stagePoint_mem`, `bandPoint_mem`,
  `rimBandPoint_mem`: points of the pieces lie in the union.
* `DiscEmbedding.CopyRoutes.exists_hole_homotopy`: a hole slides to its band.
* `DiscEmbedding.CopyRoutes.exists_meridian_homotopy`: a meridian slides to the lower band.
-/

open Set Complex Function
open scoped unitInterval Pointwise ContinuousMap

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

/-- A loop pushed along a path gives a free homotopy. -/
theorem exists_slide_homotopy {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {T : Set X} {V : Set ℂ} {Φ : X × ℂ → E} (hΦ : ContinuousOn Φ (T ×ˢ V)) {Q : Set E}
    (hQ : MapsTo Φ (T ×ˢ V) Q) (w : C(Circle, ℂ)) (hw : ∀ z, w z ∈ V) {a b : X}
    (hab : JoinedIn T a b) :
    ∃ γ₀ γ₁ : C(Circle, Q), (∀ z, (γ₀ z : E) = Φ (a, w z)) ∧ (∀ z, (γ₁ z : E) = Φ (b, w z)) ∧
      γ₀.Homotopic γ₁ := by
  let H : C(I × Circle, Q) :=
    ⟨fun u => ⟨Φ (hab.somePath u.1, w u.2), hQ ⟨hab.somePath_mem u.1, hw u.2⟩⟩,
      Continuous.subtype_mk (hΦ.comp_continuous
        ((hab.somePath.continuous.comp continuous_fst).prodMk
          (w.continuous.comp continuous_snd)) fun u => ⟨hab.somePath_mem u.1, hw u.2⟩) _⟩
  refine ⟨⟨fun z => H (0, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun z => ?_, fun z => ?_, ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · show Φ (hab.somePath 0, w z) = _
    rw [hab.somePath.source]
  · show Φ (hab.somePath 1, w z) = _
    rw [hab.somePath.target]

theorem joinedIn_image_Icc {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    JoinedIn (f '' Icc a b) (f s) (f t) :=
  ((convex_Icc a b).isPathConnected ⟨s, hs⟩ |>.image' hf).joinedIn _ (mem_image_of_mem f hs) _
    (mem_image_of_mem f ht)

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- A point kept by a copy of a cap lies in the union. -/
theorem capPoint_mem (i : (R.layout k).CapCopy) {x : ℂ} (hx : x ∈ (R.layout k).sheetDomain i) :
    (R.layout k).capPos i • A.φ₂ ((R.layout k).cap i) (x, diagPoint ((R.layout k).capVal i)) ∈
      (R.layout k).support :=
  Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, _, mem_image_of_mem _ (Or.inl ⟨i, rfl, rfl, hx, rfl⟩)⟩))

/-- A point kept by a copy of a child lies in the union. -/
theorem stagePoint_mem (i : (R.layout k).StageCopy) {ω : A.Ω₁ ((R.layout k).stage i)}
    (hω : ω ∈ (R.layout k).stageDomain i) :
    (R.layout k).stagePos i •
        A.φ₁ ((R.layout k).stage i) (ω, diagPoint ((R.layout k).stageVal i)) ∈
      (R.layout k).support :=
  Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, _, mem_image_of_mem _ (Or.inl ⟨i, rfl, rfl, hω, rfl⟩)⟩))

/-- A point of a torus at any height along the dual line lies in the union off the band. -/
theorem bandPoint_mem (m : (R.layout k).Move) (y : ℝ) {w : ℂ}
    (hw : squareNorm w = (R.layout k).p m)
    (hband : ¬((sideFlip ((R.layout k).target m).2.2 w).re = (R.layout k).p m ∧
      |w.im| < (R.layout k).r m ∧
      ∃ n : ℤ, |y - n| < (R.layout k).r m)) :
    (R.layout k).movePos m • A.φ₁ _ (A.τ ((R.layout k).target m).1 ((R.layout k).target m).2.1
        (torusPoint ((R.layout k).target m).2.2 ((R.layout k).p m) y), w) ∈
      (R.layout k).support := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  set h := ((R.layout k).target m).2.2
  set p := (R.layout k).p m
  obtain ⟨n, hn⟩ : ∃ n : ℤ, y - n ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) :=
    ⟨⌈y - 1 / 2⌉, by linarith [Int.ceil_lt_add_one (y - 1 / 2)],
      by linarith [Int.le_ceil (y - 1 / 2)]⟩
  have hτ : A.τ ((R.layout k).target m).1 ((R.layout k).target m).2.1 (torusPoint h p y) =
      A.τ _ ((R.layout k).target m).2.1 (torusPoint h p (y - n)) := by
    have hl : torusPoint h p y - torusPoint h p (y - n) ∈ gaussLattice := by
      refine mem_gaussLattice.2 ?_
      cases h
      · exact ⟨⟨0, by simp [torusPoint]⟩, n, by simp [torusPoint]⟩
      · exact ⟨⟨n, by simp [torusPoint]⟩, 0, by simp [torusPoint]⟩
    rw [← A.τ_periodic _ _ (torusPoint h p (y - n)) _ hl, add_sub_cancel]
  rw [hτ]
  refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, _, mem_image_of_mem _ (Or.inr (Or.inl
    ⟨m, rfl, rfl, _, torusPoint_mem ⟨by linarith, by linarith [A.δ_pos.2]⟩ hn, rfl,
      alongCoord_torusPoint _ _ _, hw, ?_⟩))⟩))
  rintro ⟨h1, h2, h3⟩
  rw [acrossCoord_torusPoint] at h2
  exact hband ⟨h1, h3, n, h2⟩

/-- A point of a lower torus at any height along the dual curve lies in the union off the band. -/
theorem rimBandPoint_mem (m : (R.layout k).Move) (y : ℝ) {w : ℂ}
    (hw : squareNorm w = (R.layout k).q m)
    (hband : ¬((sideFlip ((R.layout k).target m).1.2 w).re = (R.layout k).q m ∧
      |w.im| < (R.layout k).p m ∧
      ∃ n : ℤ, |y - n| < (R.layout k).p m)) :
    (R.layout k).movePos m • A.φ₀ (A.σ ((R.layout k).target m).1.1
        (torusPoint ((R.layout k).target m).1.2 ((R.layout k).q m) y), w) ∈
      (R.layout k).support := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  set h := ((R.layout k).target m).1.2
  set q := (R.layout k).q m
  obtain ⟨n, hn⟩ : ∃ n : ℤ, y - n ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) :=
    ⟨⌈y - 1 / 2⌉, by linarith [Int.ceil_lt_add_one (y - 1 / 2)],
      by linarith [Int.le_ceil (y - 1 / 2)]⟩
  have hσ : A.σ ((R.layout k).target m).1.1 (torusPoint h q y) =
      A.σ ((R.layout k).target m).1.1 (torusPoint h q (y - n)) := by
    have hl : torusPoint h q y - torusPoint h q (y - n) ∈ gaussLattice := by
      refine mem_gaussLattice.2 ?_
      cases h
      · exact ⟨⟨0, by simp [torusPoint]⟩, n, by simp [torusPoint]⟩
      · exact ⟨⟨n, by simp [torusPoint]⟩, 0, by simp [torusPoint]⟩
    rw [← A.σ_periodic _ (torusPoint h q (y - n)) _ hl, add_sub_cancel]
  rw [hσ]
  refine Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ (Or.inr
    ⟨m, rfl, _, torusPoint_mem ⟨by linarith, by linarith [A.δ_pos.2]⟩ hn, rfl,
      alongCoord_torusPoint _ _ _, hw, ?_⟩)⟩)
  rintro ⟨h1, h2, h3⟩
  rw [acrossCoord_torusPoint] at h2
  exact hband ⟨h1, h3, n, h2⟩

/-- The arc of a move joins the edge of its hole to the collar inside the disc. -/
theorem joinedIn_arc (m : (R.layout k).Move) :
    JoinedIn ((R.layout k).arc m ∩ Metric.closedBall 0 1)
      ((P.site m.1.2).2.2.2.1 + sheetFlip (P.site m.1.2).2.2.2.2.2
        (diagPoint ((R.layout k).capVal ((R.layout k).src m))))
      (collarPoint ((R.layout k).p m) ((R.layout k).p m)) := by
  set e := m.1.2
  set y := (P.site e).2.2.2.1 with hy
  set b := (P.site e).2.2.2.2.2 with hb
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  have ha := (R.isValid_layout k).capVal_mem ((R.layout k).src m)
  set a := (R.layout k).capVal ((R.layout k).src m)
  set p := (R.layout k).p m
  have hpδ : p ≤ A.δ := by linarith
  have hδ := A.δ_pos
  have hynorm : ‖y‖ + 2 * A.δ < 1 - A.δ :=
    A.pairs_norm _ _ _ _ _ _ (A.rev_mem _ _ _ _ _ _ (P.site_mem e))
  have hsub : (R.layout k).arc m ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have hbox : ∀ w : ℂ, squareNorm w ≤ A.δ → ‖y + w‖ ≤ 1 := fun w hw => by
      linarith [norm_add_le y w, norm_le_two_mul_squareNorm w]
    rcases hx with (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hr') | hc) | ⟨ρ, hρ, rfl⟩
    · refine hbox _ ?_
      rw [squareNorm_sheetFlip]
      exact max_le (by rw [abs_of_pos (lt_of_lt_of_le ha.1 ht.1)]; exact ht.2)
        (show |a| ≤ A.δ by rw [abs_of_pos ha.1]; exact ha.2.le)
    · exact hbox _ (max_le (by rw [abs_of_pos hδ.1]) (abs_le.2 ht))
    · linarith [R.norm_le e x hr']
    · rw [mem_sphere_zero_iff_norm] at hc; linarith
    · rw [norm_collarPoint _ (by linarith [hρ.2])]
      linarith [show p ≤ ρ from hρ.1]
  rw [inter_eq_left.2 hsub]
  have hcont₁ : Continuous fun t : ℝ => y + sheetFlip b (⟨t, a⟩ : ℂ) := by
    have h : Continuous fun t : ℝ => (⟨t, a⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := a)))
    refine continuous_const.add ?_
    cases b
    · exact Complex.continuous_conj.comp h
    · exact h
  have hcont₂ : Continuous fun t : ℝ => y + (⟨A.δ, t⟩ : ℂ) :=
    continuous_const.add (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hcont₃ : Continuous fun ρ : ℝ => collarPoint p ρ := by unfold collarPoint; fun_prop
  have hcont₄ : Continuous fun s : ℝ => collarPoint s A.δ := by unfold collarPoint; fun_prop
  -- the segment in the box
  have h1 : JoinedIn ((R.layout k).arc m) (y + sheetFlip b (diagPoint a))
      (y + sheetFlip b ⟨A.δ, a⟩) :=
    (joinedIn_image_Icc hcont₁.continuousOn ⟨le_rfl, ha.2.le⟩ ⟨ha.2.le, le_rfl⟩).mono
      fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
  -- the side of the box
  obtain ⟨s, hs, hse⟩ : ∃ s ∈ Icc (-A.δ) A.δ, sheetFlip b ⟨A.δ, a⟩ = ⟨A.δ, s⟩ := by
    cases b
    · exact ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩,
        by apply Complex.ext <;> simp [sheetFlip]⟩
    · exact ⟨a, ⟨by linarith [ha.1], ha.2.le⟩, rfl⟩
  have h2 : JoinedIn ((R.layout k).arc m) (y + sheetFlip b ⟨A.δ, a⟩) (y + (A.δ : ℂ)) := by
    rw [hse, show (A.δ : ℂ) = ⟨A.δ, 0⟩ from rfl]
    exact (joinedIn_image_Icc hcont₂.continuousOn hs
      ⟨by linarith, by linarith⟩).mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have h3 : JoinedIn ((R.layout k).arc m) (y + (A.δ : ℂ)) (collarPoint 0 A.δ) :=
    (R.joined_cap e).mono fun x hx => Or.inl (Or.inl (Or.inr hx))
  have h4 : JoinedIn ((R.layout k).arc m) (collarPoint 0 A.δ) (collarPoint p A.δ) :=
    (joinedIn_image_Icc hcont₄.continuousOn ⟨le_rfl, (hr.trans hrp).le⟩
      ⟨(hr.trans hrp).le, le_rfl⟩).mono fun x hx => Or.inl (Or.inr (by
        obtain ⟨s, -, rfl⟩ := hx
        rw [mem_sphere_zero_iff_norm, norm_collarPoint _ (by linarith)]))
  have h5 : JoinedIn ((R.layout k).arc m) (collarPoint p A.δ) (collarPoint p p) :=
    (joinedIn_image_Icc hcont₃.continuousOn ⟨hpδ, le_rfl⟩ ⟨le_rfl, hpδ⟩).mono
      fun x hx => Or.inr hx
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **A hole slides to its band.**  The boundary of the hole of a move is freely homotopic in the
union to the boundary of the band of the torus of the move. -/
theorem exists_hole_homotopy [ContinuousConstSMul G E] (m : (R.layout k).Move) :
    ∃ γ₀ γ₁ : C(Circle, (R.layout k).support),
      (∀ z, (γ₀ z : E) = (R.layout k).capPos ((R.layout k).src m) •
        A.φ₂ ((R.layout k).cap ((R.layout k).src m)) ((P.site m.1.2).2.1 +
          squareCircle ((R.layout k).r m) z, diagPoint ((R.layout k).capVal ((R.layout k).src m)))) ∧
      (∀ z, (γ₁ z : E) = (R.layout k).movePos m • A.φ₁ _
        (A.τ ((R.layout k).target m).1 ((R.layout k).target m).2.1
          (torusPoint ((R.layout k).target m).2.2 ((R.layout k).p m)
            (sheetFlip (P.site m.1.2).2.2.2.2.2 (squareCircle ((R.layout k).r m) z)).re),
          sideFlip ((R.layout k).target m).2.2 (⟨(R.layout k).p m,
            (sheetFlip (P.site m.1.2).2.2.2.2.2 (squareCircle ((R.layout k).r m) z)).im⟩ : ℂ))) ∧
      γ₀.Homotopic γ₁ := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  have ha := (R.isValid_layout k).capVal_mem ((R.layout k).src m)
  set b := (P.site m.1.2).2.2.2.2.2 with hb
  let w : C(Circle, ℂ) := ⟨fun z => sheetFlip b (squareCircle ((R.layout k).r m) z), by
    cases b
    · exact Complex.continuous_conj.comp (squareCircle _).continuous
    · exact (squareCircle _).continuous⟩
  have hw : ∀ z, squareNorm (w z) = (R.layout k).r m := fun z =>
    (squareNorm_sheetFlip b _).trans (squareNorm_squareCircle hr.le z)
  obtain ⟨γ₀, γ₁, h₀, h₁, hhom⟩ := exists_slide_homotopy
    (T := (R.layout k).arc m ∩ Metric.closedBall 0 1)
    (V := {v | squareNorm v = (R.layout k).r m})
    (Φ := fun u => (R.layout k).movePos m • A.φ₂ ((R.layout k).target m) u)
    (Q := (R.layout k).support)
    (((A.continuous_φ₂ _).mono fun u hu => ⟨mem_closedBall_zero_iff.1 hu.1.2,
      (show squareNorm u.2 = _ from hu.2).trans_lt (by linarith)⟩).const_smul _)
    (fun u hu => Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, _, mem_image_of_mem _
      (Or.inr ⟨m, rfl, rfl, hu.1.1, mem_closedBall_zero_iff.1 hu.1.2, hu.2⟩)⟩)))
    w hw (R.joinedIn_arc k m)
  refine ⟨γ₀, γ₁, fun z => ?_, fun z => ?_, hhom⟩
  · rw [h₀]
    have hsite : ((R.layout k).cap ((R.layout k).src m), (P.site m.1.2).2.1,
        (R.layout k).target m, (P.site m.1.2).2.2.2.1, P.colour m.1.2, b) ∈ A.pairs := by
      have h := P.site_mem m.1.2
      rwa [show (R.layout k).cap ((R.layout k).src m) = (P.site m.1.2).1 from m.2.2.2.1.symm]
    rw [A.plumbed _ _ _ _ _ _ hsite (squareCircle ((R.layout k).r m) z) (diagPoint _)
      (by rw [squareNorm_squareCircle hr.le]; linarith)
      (by rw [squareNorm_diagPoint ha.1.le]; exact ha.2), ← mul_smul]
    rfl
  · rw [h₁]
    obtain ⟨h1, h2⟩ := max_le_iff.1 (hw z).le
    have hz : torusPoint ((R.layout k).target m).2.2 ((R.layout k).p m) (w z).re ∈ torusSquare :=
      torusPoint_mem ⟨by linarith, by linarith [A.δ_pos.2]⟩
        ⟨by linarith [neg_abs_le (w z).re, A.δ_pos.2], by linarith [le_abs_self (w z).re, A.δ_pos.2]⟩
    have hg := A.glue_cap ((R.layout k).target m) _ ((R.layout k).p m) (w z).im hz
      (by rw [acrossCoord_torusPoint]; linarith) ⟨by linarith, by linarith⟩ (by linarith)
    rw [alongCoord_torusPoint, acrossCoord_torusPoint] at hg
    show _ • A.φ₂ _ (_, w z) = _
    rw [hg]
    rfl

/-- The slide of a move joins its torus to the collar. -/
theorem joinedIn_path (m : (R.layout k).Move) :
    JoinedIn ((R.layout k).path m)
      (A.τ _ ((R.layout k).target m).2.1
        (torusPoint ((R.layout k).target m).2.2 ((R.layout k).p m) (1 / 4)))
      (A.rim ((R.layout k).target m).1 ((R.layout k).q m) ((R.layout k).q m)) := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  have hδ := A.δ_pos
  have h1 := (joinedIn_image_Icc (((R.continuous_line _ ((R.layout k).target m).2.1
    ((R.layout k).target m).2.2)).mono (Icc_subset_Icc (hr.trans hrp).le le_rfl))
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))).mono
    (V := (R.layout k).path m) fun x hx => Or.inl (Or.inl hx)
  have h2 : JoinedIn ((R.layout k).path m) _ _ := (R.joined_child _ ((R.layout k).target m).2.1
    ((R.layout k).target m).2.2).mono fun x hx => Or.inl (Or.inr hx)
  have hcont : ContinuousOn (fun s => A.rim ((R.layout k).target m).1 s A.δ)
      (Icc 0 ((R.layout k).q m)) :=
    (A.continuous_rim _).comp (continuousOn_id.prodMk continuousOn_const)
      fun s _ => ⟨trivial, hδ.1.le, le_rfl⟩
  have h3 := (joinedIn_image_Icc hcont (left_mem_Icc.2 (by linarith))
    (right_mem_Icc.2 (by linarith))).mono (V := (R.layout k).path m)
    fun x hx => Or.inl (Or.inr (by obtain ⟨s, -, rfl⟩ := hx; exact R.rim_mem _ _ _))
  have h4 := (joinedIn_image_Icc (f := fun ρ => A.rim ((R.layout k).target m).1 _ ρ)
    ((A.continuous_rim _).comp (continuousOn_const.prodMk continuousOn_id)
      fun ρ hρ => ⟨trivial, le_trans (hr.trans (hrp.trans hpq)).le hρ.1, hρ.2⟩)
    (right_mem_Icc.2 hq.le) (left_mem_Icc.2 hq.le)).mono (V := (R.layout k).path m)
    fun x hx => Or.inr hx
  exact h1.trans (h2.trans (h3.trans h4))

/-- **A meridian slides to the lower band.**  The meridian of the torus of a move is freely
homotopic in the union to the boundary of the band of the torus one stage lower. -/
theorem exists_meridian_homotopy [ContinuousConstSMul G E] (m : (R.layout k).Move) :
    ∃ γ₀ γ₁ : C(Circle, (R.layout k).support),
      (∀ z, (γ₀ z : E) = (R.layout k).movePos m • A.φ₁ _
        (A.τ ((R.layout k).target m).1 ((R.layout k).target m).2.1
          (torusPoint ((R.layout k).target m).2.2 ((R.layout k).p m) (1 / 4)),
          squareCircle ((R.layout k).p m) z)) ∧
      (∀ z, (γ₁ z : E) = (R.layout k).movePos m • A.φ₀
        (A.σ ((R.layout k).target m).1.1 (torusPoint ((R.layout k).target m).1.2
          ((R.layout k).q m) (squareCircle ((R.layout k).p m) z).re),
          sideFlip ((R.layout k).target m).1.2
            (⟨(R.layout k).q m, (squareCircle ((R.layout k).p m) z).im⟩ : ℂ))) ∧
      γ₀.Homotopic γ₁ := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  obtain ⟨γ₀, γ₁, h₀, h₁, hhom⟩ := exists_slide_homotopy
    (T := (R.layout k).path m) (V := {v | squareNorm v = (R.layout k).p m})
    (Φ := fun u => (R.layout k).movePos m • A.φ₁ ((R.layout k).target m).1 u)
    (Q := (R.layout k).support)
    (((A.continuous_φ₁ _).mono fun u hu =>
      (show squareNorm u.2 = _ from hu.2).trans_lt (by linarith)).const_smul _)
    (fun u hu => Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, _, mem_image_of_mem _
      (Or.inr (Or.inr ⟨m, rfl, rfl, hu.1, hu.2⟩))⟩)))
    (squareCircle ((R.layout k).p m))
    (fun z => squareNorm_squareCircle (hr.trans hrp).le z) (R.joinedIn_path k m)
  refine ⟨γ₀, γ₁, h₀, fun z => ?_, hhom⟩
  rw [h₁]
  obtain ⟨h1, h2⟩ := max_le_iff.1 (squareNorm_squareCircle (hr.trans hrp).le z).le
  have hz : torusPoint ((R.layout k).target m).1.2 ((R.layout k).q m)
      (squareCircle ((R.layout k).p m) z).re ∈ torusSquare :=
    torusPoint_mem ⟨by linarith, by linarith [A.δ_pos.2]⟩
      ⟨by linarith [neg_abs_le (squareCircle ((R.layout k).p m) z).re, A.δ_pos.2],
        by linarith [le_abs_self (squareCircle ((R.layout k).p m) z).re, A.δ_pos.2]⟩
  have hg := A.glue_child ((R.layout k).target m).1 _ ((R.layout k).q m)
    (squareCircle ((R.layout k).p m) z).im hz (by rw [acrossCoord_torusPoint]; linarith)
    ⟨by linarith, hq⟩ (by linarith)
  rw [alongCoord_torusPoint, acrossCoord_torusPoint] at hg
  show _ • A.φ₁ _ (_, squareCircle _ z) = _
  rw [hg]

end CopyRoutes

end DiscEmbedding
