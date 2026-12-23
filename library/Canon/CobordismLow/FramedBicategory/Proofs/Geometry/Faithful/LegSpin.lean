import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Reframing
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.TurnedBy
import Mathlib.CategoryTheory.Endomorphism

/-!
# Automorphisms of the bottom curve as reframings

An automorphism of a closed framed curve whose oriented class is the identity is the cylinder
turned by a map into the circle. Composed below a 2-bordism, its powers multiply the maps by which
that 2-bordism is reframed by the powers of one map, the collar turn; inserted between two
2-bordisms they reframe one composite by the powers of one map.

## Main results

* `CobordismLow.FramedTwoBordism.exists_collarTurn`: powers below a reframed 2-bordism.
* `CobordismLow.FramedTwoBordism.exists_middleTurn`: powers between two 2-bordisms.
-/

open Set Filter Topology CategoryTheory Function
open scoped Manifold ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {P M N : FramedBordism FramedPoints.empty FramedPoints.empty}

namespace FramedTwoBordism

/-- The points of a 2-bordism of closed curves over a bounded interval of heights are compact. -/
theorem isCompact_heights (S : FramedTwoBordism M N) (a b : ℝ) :
    IsCompact (S.toSurface.orientation.incl ⁻¹' {q | q.1 ∈ Icc a b}) := by
  obtain ⟨δ, -, hl⟩ := S.exists_left
  obtain ⟨R, hr⟩ := S.exists_right
  set O := S.toSurface.orientation
  refine (congrArg IsCompact ?_).mp (O.isEmbedding_incl.isInducing.isCompact_preimage'
    (S.isCompact_inter _ ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_Icc (a := δ) (b := R))))
    (inter_subset_left.trans O.range_incl.symm.subset))
  ext p
  have hp := O.incl_mem p
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hp, h,
    not_lt.1 fun ht ↦ Finset.notMem_empty _ ((hl _ ht).1.1 hp),
    not_lt.1 fun ht ↦ Finset.notMem_empty _ ((hr _ ht).1.1 hp)⟩⟩

/-- A 2-bordism turned by a factor has the class of the reframing by it. -/
theorem mk_eq_mk_reframe_of_isTurnedBy {S U : FramedTwoBordism M N} {u : SurfaceSpace → ℂ}
    (hU : IsTurnedBy U.toSurface S.toSurface u) {h : S.toSurface.orientation.Space → ℂ}
    (hh : IsCircleMap h) (he : ∀ p, u (S.toSurface.orientation.incl p) = h p) :
    FramedTwoCell.mk U = FramedTwoCell.mk (S.reframe h hh) := by
  obtain rfl : u ∘ S.toSurface.orientation.incl = h := funext he
  rw [S.eq_reframe_of_isTurnedBy hU hh]

/-- The class of a reframing by one is that of the 2-bordism. -/
theorem mk_reframe_one (S : FramedTwoBordism M N) :
    FramedTwoCell.mk (S.reframe 1 IsCircleMap.one) = FramedTwoCell.mk S :=
  (mk_eq_mk_reframe_of_isTurnedBy (u := fun _ ↦ 1) (isTurnedBy_self fun _ _ ↦ rfl)
    IsCircleMap.one fun _ ↦ rfl).symm

/-- Reframings by equal maps have equal classes. -/
theorem mk_reframe_congr (S : FramedTwoBordism M N) {h h' : S.toSurface.orientation.Space → ℂ}
    (hh : IsCircleMap h) (hh' : IsCircleMap h') (e : h = h') :
    FramedTwoCell.mk (S.reframe h hh) = FramedTwoCell.mk (S.reframe h' hh') := by
  subst e
  rfl

/-- Below some height, and above some height, a map into the circle is one. -/
theorem exists_eq_one_of_isCircleMap (S : FramedTwoBordism M N)
    {h : S.toSurface.orientation.Space → ℂ} (hh : IsCircleMap h) :
    ∃ a b, ∀ q, (q.1 < a ∨ b < q.1) → S.toSurface.extendOne h q = 1 := by
  obtain ⟨K, hK, hone⟩ := hh.exists_isCompact
  have hc := hK.image
    (continuous_fst.comp S.toSurface.orientation.isEmbedding_incl.continuous)
  obtain ⟨a, ha⟩ := hc.bddBelow
  obtain ⟨b, hb⟩ := hc.bddAbove
  refine ⟨a, b, fun q hq ↦ S.toSurface.extendOne_eq_one h fun p hp ↦ hone p fun hpK ↦ ?_⟩
  have h1 : a ≤ q.1 := hp ▸ ha ⟨p, hpK, rfl⟩
  have h2 : q.1 ≤ b := hp ▸ hb ⟨p, hpK, rfl⟩
  rcases hq with hq | hq <;> linarith

end FramedTwoBordism

/-- An automorphism whose oriented class is the identity is a turned cylinder. -/
theorem exists_cylinderTurn (x : M ⟶ M) (hx : FramedTwoCell.oriented x = 𝟙 M.oriented) :
    ∃ ψ, ∃ hψ : IsCircleMap ψ,
      x = FramedTwoCell.mk ((FramedTwoBordism.id M).reframe ψ hψ) := by
  rw [← FramedTwoCell.oriented_id] at hx
  obtain ⟨R, hR, hO⟩ := FramedTwoCell.exists_rep_oriented x
    (T := (FramedTwoBordism.id M).oriented) (by rw [hx]; rfl)
  obtain ⟨ψ, hψ, he⟩ := (FramedTwoBordism.id M).exists_isEquivalent_reframe R
    (congrArg Canon.TwoBordism.toSubmanifold hO)
  exact ⟨ψ, hψ, hR.symm.trans (FramedTwoCell.mk_eq_mk_iff.2 he)⟩

namespace FramedTwoBordism

/-- A function on a surface moved up and cut off at height `a`, which is one just below `a`,
is smooth on a 2-bordism. -/
theorem contMDiff_stackFactor_shift (S : FramedTwoBordism M N) {C : Set SurfaceSpace}
    {f : SurfaceSpace → ℂ} (hf : ContDiffOn ℝ ∞ f C) {a d : ℝ}
    (hmem : ∀ p : S.toSurface.orientation.Space, (S.toSurface.orientation.incl p).1 < a →
      S.toSurface.orientation.incl p - (d, ((0, 0) : ℝ × Ambient)) ∈ C)
    (hhigh : ∀ p : S.toSurface.orientation.Space, a - 1 < (S.toSurface.orientation.incl p).1 →
      stackFactor a (fun q ↦ f (q - (d, (0, 0)))) (fun _ ↦ 1)
        (S.toSurface.orientation.incl p) = 1) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun p ↦ stackFactor a (fun q ↦ f (q - (d, (0, 0)))) (fun _ ↦ 1)
      (S.toSurface.orientation.incl p) := by
  set O := S.toSurface.orientation
  refine O.contMDiff_comp_incl (f := stackFactor a (fun q ↦ f (q - (d, (0, 0)))) fun _ ↦ 1)
    fun q hq ↦ ?_
  rcases lt_or_ge q.1 a with h | h
  · have he : ContDiffWithinAt ℝ ∞ (fun q ↦ f (q - (d, ((0, 0) : ℝ × Ambient))))
        (S.toSurface.carrier ∩ belowHeight a) q :=
      (hf.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun r hr ↦ hmem (O.point r hr.1) hr.2) q ⟨hq, h⟩
    have he' := he.congr (f₁ := stackFactor a (fun q ↦ f (q - (d, (0, 0)))) fun _ ↦ 1)
      (fun r hr ↦ if_pos hr.2) (if_pos h)
    exact (contDiffWithinAt_inter
      ((isOpen_lt continuous_fst continuous_const).mem_nhds h)).1 he'
  · have hnear : ∀ᶠ r in 𝓝[S.toSurface.carrier] q,
        stackFactor a (fun q ↦ f (q - (d, (0, 0)))) (fun _ ↦ 1) r = 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_fst).mem_nhds
          (show a - 1 < q.1 by linarith))] with r hr hr'
      exact hhigh (O.point r hr) hr'
    exact contDiffWithinAt_const.congr_of_eventuallyEq hnear (if_neg h.not_gt)

/-- Such a function is continuous in the shift and the point. -/
theorem continuous_stackFactor_shift (S : FramedTwoBordism M N) {C : Set SurfaceSpace}
    {f : SurfaceSpace → ℂ} (hf : ContinuousOn f C) {a : ℝ} {c : ℝ → ℝ} (hc : Continuous c)
    (hmem : ∀ τ, ∀ p : S.toSurface.orientation.Space, (S.toSurface.orientation.incl p).1 < a →
      S.toSurface.orientation.incl p - (c τ, ((0, 0) : ℝ × Ambient)) ∈ C)
    (hhigh : ∀ τ, ∀ p : S.toSurface.orientation.Space,
      a - 1 < (S.toSurface.orientation.incl p).1 →
        stackFactor a (fun q ↦ f (q - (c τ, (0, 0)))) (fun _ ↦ 1)
          (S.toSurface.orientation.incl p) = 1) :
    Continuous fun x : ℝ × S.toSurface.orientation.Space ↦
      stackFactor a (fun q ↦ f (q - (c x.1, (0, 0)))) (fun _ ↦ 1)
        (S.toSurface.orientation.incl x.2) := by
  set O := S.toSurface.orientation
  refine continuous_iff_continuousAt.2 fun ⟨τ, p⟩ ↦ ?_
  have hi : Continuous fun x : ℝ × O.Space ↦ O.incl x.2 :=
    O.isEmbedding_incl.continuous.comp continuous_snd
  have hcc : Continuous fun x : ℝ × O.Space ↦ c x.1 := hc.comp continuous_fst
  rcases lt_or_ge (O.incl p).1 a with hp | hp
  · have hopen : IsOpen {x : ℝ × O.Space | (O.incl x.2).1 < a} :=
      isOpen_lt (continuous_fst.comp hi) continuous_const
    have hF : ContinuousOn (fun x : ℝ × O.Space ↦ f (O.incl x.2 - (c x.1, (0, 0))))
        {x : ℝ × O.Space | (O.incl x.2).1 < a} :=
      hf.comp (hi.sub (hcc.prodMk continuous_const)).continuousOn fun x hx ↦ hmem x.1 x.2 hx
    refine (hF.continuousAt (hopen.mem_nhds hp)).congr ?_
    filter_upwards [hopen.mem_nhds (show (τ, p) ∈ _ from hp)] with x hx
    exact (if_pos hx).symm
  · have hopen : IsOpen {x : ℝ × O.Space | a - 1 < (O.incl x.2).1} :=
      isOpen_lt continuous_const (continuous_fst.comp hi)
    refine continuousAt_const.congr (f := fun _ ↦ (1 : ℂ)) ?_
    filter_upwards [hopen.mem_nhds (show (τ, p) ∈ _ from show a - 1 < (O.incl p).1 by linarith)]
      with x hx
    exact (hhigh x.1 x.2 hx).symm

/-- An automorphism of the source whose oriented class is the identity, composed below any
reframing of a 2-bordism, multiplies the map by a fixed one. -/
theorem exists_bottomTurn (x : M ⟶ M) (hx : FramedTwoCell.oriented x = 𝟙 M.oriented)
    (S : FramedTwoBordism M N) :
    ∃ h₁, IsCircleMap h₁ ∧ ∀ h (hh : IsCircleMap h) (hh' : IsCircleMap (h * h₁)),
      x ≫ (FramedTwoCell.mk (S.reframe h hh) : M ⟶ N) =
        FramedTwoCell.mk (S.reframe (h * h₁) hh') := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_cylinderTurn x hx
  set O := S.toSurface.orientation
  set R := (FramedTwoBordism.id M).reframe ψ hψ
  set f : SurfaceSpace → ℂ := M.toSurface.extendOne ψ
  have hf : IsTurnedBy R.toSurface M.toSurface f := M.toSurface.isTurnedBy_turn (hh := hψ.contMDiff)
      (hn := hψ.norm_eq_one)
  obtain ⟨α, β, hαβ⟩ := (FramedTwoBordism.id M).exists_eq_one_of_isCircleMap hψ
  obtain ⟨b₀, hb₀⟩ := R.exists_top
  obtain ⟨a, ha⟩ := S.exists_bottom
  set d₀ := a - 1 - max β b₀
  let g : ℝ → O.Space → ℂ := fun d p ↦
    stackFactor a (fun q ↦ f (q - (d, (0, 0)))) (fun _ ↦ 1) (O.incl p)
  have hone : ∀ d, ∀ p : O.Space, ((O.incl p).1 < α + d ∨ β + d < (O.incl p).1) → g d p = 1 := by
    intro d p hp
    simp only [g, stackFactor]
    split_ifs with h
    · refine hαβ _ (hp.imp ?_ ?_) <;> intro h' <;> simp <;> linarith
    · rfl
  have hhigh : ∀ d ≤ d₀, ∀ p : O.Space, a - 1 < (O.incl p).1 → g d p = 1 := fun d hd p hp ↦
    hone d p (Or.inr (by linarith [le_max_left β b₀]))
  have hmem : ∀ p : O.Space, (O.incl p).1 < a → ∀ d,
      O.incl p - (d, ((0, 0) : ℝ × Ambient)) ∈ M.toSurface.carrier := fun p hp d ↦ by
    have h := (ha _ hp).1.1 (O.incl_mem p)
    rw [M.mem_carrier_iff_zero] at h ⊢
    rwa [show (O.incl p - (d, ((0, 0) : ℝ × Ambient))).2 = (O.incl p).2 from sub_zero _]
  have hsm : ∀ d ≤ d₀, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (g d) := fun d hd ↦
    S.contMDiff_stackFactor_shift hf.contDiffOn (fun p hp ↦ hmem p hp d) (hhigh d hd)
  have hnorm : ∀ d p, ‖g d p‖ = 1 := fun d p ↦ by
    simp only [g, stackFactor]
    split_ifs with h
    · exact (congrArg norm (M.toSurface.extendOne_incl ψ
        (M.toSurface.orientation.point _ (hmem p h d)))).trans (hψ.norm_eq_one _)
    · exact norm_one
  have hg : ∀ d ≤ d₀, IsCircleMap (g d) := fun d hd ↦ ⟨hsm d hd, hnorm d,
    _, S.isCompact_heights (α + d) (β + d), fun p hp ↦ hone d p (by
      simp only [mem_preimage, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hp
      exact hp)⟩
  refine ⟨g d₀, hg d₀ le_rfl, fun h hh hh' ↦ ?_⟩
  obtain ⟨a', b', hab'⟩ := S.exists_eq_one_of_isCircleMap hh
  obtain ⟨a'', ha''⟩ := (S.reframe h hh).exists_bottom
  set k := min (min a a') a'' - 1
  set d := min d₀ (k - max β b₀)
  have hk : k + 1 ≤ a ∧ k + 1 ≤ a' ∧ k + 1 ≤ a'' := by
    simp only [k, sub_add_cancel]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hd : d ≤ d₀ ∧ d + max β b₀ ≤ k :=
    ⟨min_le_left _ _, by linarith [min_le_right d₀ (k - max β b₀)]⟩
  have hRd : IsTurnedBy (R.moved d).toSurface (FramedTwoBordism.id M).toSurface
      fun q ↦ f (q - (d, (0, 0))) := by
    have := hf.translate d
    rwa [M.isHeightInvariant d] at this
  obtain ⟨U, hU, hUt⟩ := exists_isTurnedBy_vcomp (W := S) (S₂ := S) hRd
    (T := S.reframe h hh)
    (S.toSurface.isTurnedBy_turn (hh := hh.contMDiff) (hn := hh.norm_eq_one)) (k := k)
    ((agreeOn_translate_above hb₀ d).mono fun q (hq : k < q.1) ↦
      show b₀ + d < q.1 by linarith [le_max_right β b₀])
    (ha''.mono fun q (hq : q.1 < k + 1) ↦ show q.1 < a'' by linarith)
    (ha.mono fun q (hq : q.1 < k + 1) ↦ show q.1 < a by linarith)
    (AgreeOn.refl _ _)
  have hfac : ∀ p : O.Space, stackFactor (k + 1) (fun q ↦ f (q - (d, (0, 0))))
      (S.toSurface.extendOne h) (O.incl p) = (h * g d) p := fun p ↦ by
    rw [Pi.mul_apply, stackFactor]
    split_ifs with hp
    · rw [show h p = 1 by
        rw [← S.toSurface.extendOne_incl h p]
        exact hab' _ (Or.inl (by linarith)), one_mul]
      exact (if_pos (show (O.incl p).1 < a by linarith)).symm
    · rw [S.toSurface.extendOne_incl, hone d p (Or.inr (by linarith [le_max_left β b₀])), mul_one]
  rw [← FramedTwoBordism.mk_moved R d]
  change FramedTwoCell.vcomp _ _ = _
  rw [FramedTwoCell.vcomp_mk hU, mk_eq_mk_reframe_of_isTurnedBy hUt (hh.mul (hg d hd.1)) hfac]
  -- slide the turn from `d` up to `d₀`
  set c : ℝ → ℝ := fun τ ↦ d + max 0 (min 1 τ) * (d₀ - d)
  have hc : ∀ τ, c τ ∈ Icc d d₀ := fun τ ↦ by
    have h0 : 0 ≤ max 0 (min 1 τ) := le_max_left _ _
    have h1 : max 0 (min 1 τ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    constructor <;> simp only [c] <;> nlinarith [hd.1]
  refine FramedTwoCell.mk_eq_mk_iff.2 (S.isEquivalent_reframe_of_homotopy _ hh'
    (H := fun τ ↦ h * g (c τ)) ?_ (fun τ ↦ (hh.mul (hg _ (hc τ).2)).contMDiff)
    (fun τ ↦ (hh.mul (hg _ (hc τ).2)).norm_eq_one) ?_ ?_ ?_)
  · have hh0 : Continuous fun x : ℝ × O.Space ↦ h x.2 :=
      hh.contMDiff.continuous.comp continuous_snd
    exact hh0.mul (S.continuous_stackFactor_shift hf.contDiffOn.continuousOn
      (by fun_prop : Continuous c) (fun τ p hp ↦ hmem p hp (c τ))
      fun τ p hp ↦ hhigh _ (hc τ).2 p hp)
  · obtain ⟨K, hK, hK1⟩ := hh.exists_isCompact
    refine ⟨K ∪ O.incl ⁻¹' {q | q.1 ∈ Icc (α + d) (β + d₀)},
      hK.union (S.isCompact_heights _ _), fun τ p hp ↦ ?_⟩
    rw [mem_union, not_or] at hp
    simp only [mem_preimage, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hp
    rw [Pi.mul_apply, hK1 p hp.1, one_mul]
    exact hone _ p (hp.2.imp (fun h' ↦ by linarith [(hc τ).1]) fun h' ↦ by linarith [(hc τ).2])
  · simp [c]
  · simp [c]

/-- The powers of an automorphism of the source whose oriented class is the identity, composed
below any reframing of a 2-bordism, multiply the map by the powers of one map, the collar turn. -/
theorem exists_collarTurn (ρ : Aut M) (hρ : FramedTwoCell.oriented ρ.hom = 𝟙 M.oriented)
    (S : FramedTwoBordism M N) :
    ∃ h₁, IsCircleMap h₁ ∧ ∀ (m : ℤ) h (hh : IsCircleMap h) (hh' : IsCircleMap (h * h₁ ^ m)),
      (ρ ^ m).hom ≫ (FramedTwoCell.mk (S.reframe h hh) : M ⟶ N) =
        FramedTwoCell.mk (S.reframe (h * h₁ ^ m) hh') := by
  obtain ⟨h₁, hh₁, hstep⟩ := exists_bottomTurn ρ.hom hρ S
  have hz : ∀ (m : ℤ) (p : S.toSurface.orientation.Space), h₁ p ^ (m + 1) = h₁ p ^ m * h₁ p :=
    fun m p ↦ zpow_add_one₀ (hh₁.ne_zero p) m
  refine ⟨h₁, hh₁, fun m ↦ ?_⟩
  induction m using Int.induction_on with
  | zero =>
    intro h hh hh'
    rw [zpow_zero]
    exact (Category.id_comp _).trans (S.mk_reframe_congr hh hh' (by simp))
  | succ j ih =>
    intro h hh hh'
    rw [zpow_add_one]
    change (ρ.hom ≫ (ρ ^ (j : ℤ)).hom) ≫ _ = _
    rw [Category.assoc,
      ih h hh (hh.mul (hh₁.zpow _)), hstep _ (hh.mul (hh₁.zpow _)) ((hh.mul (hh₁.zpow _)).mul hh₁)]
    exact S.mk_reframe_congr _ hh' (funext fun p ↦ by simp [hz, mul_assoc])
  | pred j ih =>
    intro h hh hh'
    rw [zpow_sub_one]
    change (ρ.inv ≫ (ρ ^ (-(j : ℤ))).hom) ≫ _ = _
    rw [Category.assoc,
      ih h hh (hh.mul (hh₁.zpow _)),
      ← S.mk_reframe_congr (hh'.mul hh₁) (hh.mul (hh₁.zpow _)) (funext fun p ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]
        rw [mul_assoc, ← hz, sub_add_cancel]),
      ← hstep _ hh' (hh'.mul hh₁)]
    exact Iso.inv_hom_id_assoc ρ _

/-- The powers of an automorphism of the middle curve whose oriented class is the identity,
inserted between two classes, reframe one 2-bordism by the powers of one map. -/
theorem exists_middleTurn (ρ : Aut M) (hρ : FramedTwoCell.oriented ρ.hom = 𝟙 M.oriented)
    (x : P ⟶ M) (y : M ⟶ N) :
    ∃ (S₀ : FramedTwoBordism P N) (h₀ : S₀.toSurface.orientation.Space → ℂ)
      (hh₀ : IsCircleMap h₀),
      x ≫ y = FramedTwoCell.mk S₀ ∧
        ∀ m : ℤ, x ≫ (ρ ^ m).hom ≫ y = FramedTwoCell.mk (S₀.reframe (h₀ ^ m) (hh₀.zpow m)) := by
  obtain ⟨A, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨B, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨h₁, hh₁, hpow⟩ := exists_collarTurn ρ hρ B
  obtain ⟨α, β, hαβ⟩ := B.exists_eq_one_of_isCircleMap hh₁
  obtain ⟨a, ha⟩ := B.exists_bottom
  obtain ⟨b, hb⟩ := A.exists_top
  set k := min a α - 1
  have hka : k + 1 ≤ a ∧ k + 1 ≤ α := by simp [k]
  set A' := A.moved (k - b)
  have hA' : AgreeOn (aboveHeight k) A'.toSurface M.toSurface := by
    have := agreeOn_translate_above hb (k - b)
    rwa [show b + (k - b) = k by ring] at this
  have hB' : AgreeOn (belowHeight (k + 1)) (B.toSurface.translate 0 0) M.toSurface := by
    rw [translate_zero]
    exact ha.mono fun q (hq : q.1 < k + 1) ↦ show q.1 < a by linarith
  obtain ⟨W, hWl, hWu⟩ := exists_glue_heights A' B (lt_add_one k) hA' hB'
  set O := W.toSurface.orientation
  set f := B.toSurface.extendOne h₁
  let g : SurfaceSpace → ℂ := stackFactor (k + 1) (fun _ ↦ 1) f
  have hg : ∀ q, q.1 < α → g q = 1 := fun q hq ↦ by
    simp only [g, stackFactor]
    split_ifs
    · rfl
    · exact hαβ q (Or.inl hq)
  have hgf : ∀ q, k < q.1 → g q = f q := fun q _ ↦ by
    simp only [g, stackFactor]
    split_ifs with h
    · exact (hαβ q (Or.inl (by linarith))).symm
    · rfl
  have hmem : ∀ q ∈ W.toSurface.carrier, k < q.1 → q ∈ B.toSurface.carrier := fun q hq h ↦ by
    have := (hWu q h).1.1 hq
    rwa [translate_zero] at this
  have hsm : ContDiffOn ℝ ∞ g W.toSurface.carrier := fun q hq ↦ by
    rcases lt_or_ge q.1 (k + 1) with h | h
    · refine (contDiffWithinAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds ?_) (hg q (by linarith))
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with r hr
      exact hg r (lt_of_lt_of_le hr hka.2)
    · have hk : k < q.1 := by linarith
      have he : ContDiffWithinAt ℝ ∞ f (W.toSurface.carrier ∩ aboveHeight k) q :=
        (B.toSurface.contDiffOn_extendOne hh₁.contMDiff).mono (fun r hr ↦ hmem r hr.1 hr.2) q
          ⟨hq, hk⟩
      exact (contDiffWithinAt_inter
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hk)).1
          (he.congr (fun r hr ↦ hgf r hr.2) (hgf q hk))
  have hnorm : ∀ p, ‖g (O.incl p)‖ = 1 := fun p ↦ by
    simp only [g, stackFactor]
    split_ifs with h
    · exact norm_one
    · exact (congrArg norm (B.toSurface.extendOne_incl h₁
        (B.toSurface.orientation.point _ (hmem _ (O.incl_mem p) (by linarith))))).trans
          (hh₁.norm_eq_one _)
  have hh₀ : IsCircleMap (g ∘ O.incl) := ⟨O.contMDiff_comp_incl hsm, hnorm,
    _, W.isCompact_heights α β, fun p hp ↦ by
      simp only [mem_preimage, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hp
      change g (O.incl p) = 1
      rcases hp with h | h
      · exact hg _ h
      · simp only [g, stackFactor]
        split_ifs
        · rfl
        · exact hαβ _ (Or.inr h)⟩
  have hW : (FramedTwoCell.mk A').vcomp (FramedTwoCell.mk B) = FramedTwoCell.mk W :=
    FramedTwoCell.vcomp_mk ⟨0, k, k + 1, lt_add_one k, hA', hB', hWl, hWu⟩
  refine ⟨W, g ∘ O.incl, hh₀, by rw [← hW, mk_moved]; rfl, fun m ↦ ?_⟩
  have hone : IsCircleMap (1 : B.toSurface.orientation.Space → ℂ) := IsCircleMap.one
  rw [← B.mk_reframe_one, hpow m 1 hone (hone.mul (hh₁.zpow m)), ← mk_moved A (k - b)]
  have hTbot : AgreeOn (belowHeight (k + 1)) (B.reframe _ (hone.mul (hh₁.zpow m))).toSurface
      M.toSurface :=
    B.agreeOn_turn (hh := (hone.mul (hh₁.zpow m)).contMDiff)
      (hn := (hone.mul (hh₁.zpow m)).norm_eq_one)
      (ha.mono fun q (hq : q.1 < k + 1) ↦ lt_of_lt_of_le hq hka.1)
      fun q (hq : q.1 < k + 1) hqB ↦ B.toSurface.extendOne_eq_one _ fun p hp ↦ by
        have e : h₁ p = 1 := by
          rw [← B.toSurface.extendOne_incl h₁ p, hp]
          exact hαβ q (Or.inl (by linarith))
        simp [e]
  obtain ⟨U, hU, hUt⟩ := exists_isTurnedBy_vcomp (W := W) (S₁ := A') (S₂ := B)
    (isTurnedBy_self (S := A'.toSurface) (u := fun _ ↦ 1) fun _ _ ↦ rfl)
    (T := B.reframe _ (hone.mul (hh₁.zpow m)))
    (B.toSurface.isTurnedBy_turn (hh := (hone.mul (hh₁.zpow m)).contMDiff)
      (hn := (hone.mul (hh₁.zpow m)).norm_eq_one)) hA' hTbot hWl (by rwa [translate_zero] at hWu)
  change FramedTwoCell.vcomp _ _ = _
  rw [FramedTwoCell.vcomp_mk hU]
  refine mk_eq_mk_reframe_of_isTurnedBy hUt _ fun p ↦ ?_
  simp only [Pi.pow_apply, Function.comp_apply, g, stackFactor]
  split_ifs with h
  · simp
  · obtain ⟨r, hr⟩ := (B.toSurface.orientation.range_incl.symm.subset
      (hmem _ (O.incl_mem p) (by linarith)) : O.incl p ∈ range B.toSurface.orientation.incl)
    rw [← hr]
    simp [f, B.toSurface.extendOne_incl]

end FramedTwoBordism

end CobordismLow
