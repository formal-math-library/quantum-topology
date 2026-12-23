/-
Arcs across a square are carried onto each other by isotopies supported inside it.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SquareDisc
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.InteriorDiscArcs

/-!
# Straightening arcs across a square

Two smooth arcs across the open square `(-1, 1)²` with the same ends and, near them, the same
points are carried onto each other by an isotopy of the plane with compact support in the open
square.  In particular an arc from the middle of the left side to the bottom side which follows the
straight segment near both ends is carried onto that segment.

## Main definitions

* `DefectTQFT.Plane.IsSquareArc`: arcs across the square.

## Main results

* `DefectTQFT.Plane.exists_isotopy_squareArcs`: the isotopy.
* `DefectTQFT.Plane.exists_straighten_chord`: the straightened segment.
-/

open Set Filter Function Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.Plane

/-- A smooth arc across the open square, whose ends are on sides without the corners and give two
points of the circle, and which near them is transversal to the circles of the disc. -/
structure IsSquareArc (γ : ℝ → ℝ × ℝ) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  contDiffOn : ContDiffOn ℝ ∞ γ (Ioo 0 1)
  deriv_ne : ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t ≠ 0
  injOn : InjOn γ (Icc 0 1)
  mapsTo : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ openSquare
  ends : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → discDenom (γ t₀) ≠ 0 ∧ sideProduct (γ t₀) = 0
  ends_ne : squareToDisc (γ 0) ≠ squareToDisc (γ 1)
  eventually_transverse : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ∀ᶠ t in 𝓝[Ioo 0 1] t₀,
    deriv (fun x => Complex.normSq (squareToDisc (γ x))) t ≠ 0

namespace IsSquareArc

variable {γ : ℝ → ℝ × ℝ}

/-- The denominator does not vanish on an arc. -/
theorem discDenom_ne (h : IsSquareArc γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    discDenom (γ t) ≠ 0 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
  exacts [(h.ends 0 (Or.inl rfl)).1, (h.ends 1 (Or.inr rfl)).1,
    (discDenom_pos (h.mapsTo t h')).ne']

/-- An arc gives an arc across the disc. -/
theorem discArc (h : IsSquareArc γ) :
    Canon.PlaneCurves.IsInteriorSmoothDiscArc (squareToDisc ∘ γ) := by
  have hin : MapsTo (squareToDisc ∘ γ) (Ioo 0 1) (ball (0 : ℂ) 1) := fun t ht =>
    mapsTo_squareToDisc (h.mapsTo t ht)
  have hone : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ‖(squareToDisc ∘ γ) t₀‖ = 1 := fun t₀ ht₀ => by
    obtain ⟨hD, hS⟩ := h.ends t₀ ht₀
    have hn := normSq_squareToDisc hD
    rw [hS, Complex.normSq_eq_norm_sq] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hn)
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, ‖(squareToDisc ∘ γ) t‖ < 1 → t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht hlt
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
    exacts [absurd hlt (hone 0 (Or.inl rfl)).not_lt, absurd hlt (hone 1 (Or.inr rfl)).not_lt, h']
  have hinjS : InjOn squareToDisc openSquare :=
    LeftInvOn.injOn (f₁' := discToSquare) fun s hs => discToSquare_squareToDisc hs
  refine { toIsDiscArc := ⟨fun t ht => ?_, ?_, hone 0 (Or.inl rfl), hone 1 (Or.inr rfl), hin⟩,
           contDiffOn := fun t ht => ?_, deriv_ne := fun t ht => ?_,
           eventually_transverse := h.eventually_transverse }
  · exact (contDiffAt_squareToDisc (h.discDenom_ne ht)).continuousAt.comp_continuousWithinAt
      (h.continuousOn t ht)
  · intro s hs t ht e
    by_cases hs' : s ∈ Ioo (0 : ℝ) 1
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := hout t ht (e ▸ mem_ball_zero_iff.1 (hin hs'))
      exact h.injOn hs ht (hinjS (h.mapsTo s hs') (h.mapsTo t ht') e)
    · have ht' : t ∉ Ioo (0 : ℝ) 1 := fun h' =>
        hs' (hout s hs (e.symm ▸ mem_ball_zero_iff.1 (hin h')))
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h1 <;>
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h2
      all_goals first
        | rfl
        | exact absurd h1 hs'
        | exact absurd h2 ht'
        | exact absurd e h.ends_ne
        | exact absurd e.symm h.ends_ne
  · exact ((contDiffAt_squareToDisc (h.discDenom_ne (Ioo_subset_Icc_self ht))).comp t
      (h.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht))).contDiffWithinAt
  · intro e
    have hd1 := (h.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (squareToDisc ∘ γ) t :=
      ((contDiffAt_squareToDisc (h.discDenom_ne (Ioo_subset_Icc_self ht))).differentiableAt
        (by simp)).comp t hd1
    have hd3 : HasDerivAt (discToSquare ∘ squareToDisc ∘ γ)
        (fderiv ℝ discToSquare ((squareToDisc ∘ γ) t) 0) t :=
      (((contDiffAt_discToSquare (hin ht)).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt t (e ▸ hd2.hasDerivAt)
    rw [map_zero] at hd3
    refine h.deriv_ne t ht (HasDerivAt.deriv (hd3.congr_of_eventuallyEq ?_))
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (discToSquare_squareToDisc (h.mapsTo x hx)).symm

end IsSquareArc

/-- **Arcs across the square with the same ends.**  Two arcs across the square with the same ends
whose pieces next to the ends lie in each other are carried onto each other by an isotopy of the
plane with compact support in the open square. -/
theorem exists_isotopy_squareArcs {γ γ' : ℝ → ℝ × ℝ} (hγ : IsSquareArc γ) (hγ' : IsSquareArc γ')
    (h0 : γ' 0 = γ 0) (h1 : γ' 1 = γ 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t →
      γ t ∈ γ' '' Icc 0 1 ∧ γ' t ∈ γ '' Icc 0 1) :
    ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ openSquare ∧
      ψ.toFun 1 '' (γ '' Icc 0 1) = γ' '' Icc 0 1 := by
  classical
  set u : ℝ → ℂ := squareToDisc ∘ γ
  set v : ℝ → ℂ := squareToDisc ∘ γ'
  have huarc := hγ.discArc
  have hvarc := hγ'.discArc
  -- near the circle the two arcs have the same points
  obtain ⟨ρ, hρ, hρu, hρv⟩ : ∃ ρ < (1 : ℝ), (∀ t ∈ Icc δ (1 - δ), ‖u t‖ ≤ ρ) ∧
      ∀ t ∈ Icc δ (1 - δ), ‖v t‖ ≤ ρ := by
    have hsub : Icc δ (1 - δ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hδ.le (by linarith)
    have hcpt : IsCompact (u '' Icc δ (1 - δ) ∪ v '' Icc δ (1 - δ)) :=
      (isCompact_Icc.image_of_continuousOn (huarc.continuousOn.mono hsub)).union
        (isCompact_Icc.image_of_continuousOn (hvarc.continuousOn.mono hsub))
    obtain ⟨z, hz, hzmax⟩ := hcpt.exists_isMaxOn
      ⟨u δ, Or.inl (mem_image_of_mem u ⟨le_rfl, by linarith⟩)⟩ continuous_norm.continuousOn
    refine ⟨‖z‖, ?_, fun t ht => hzmax (Or.inl (mem_image_of_mem u ht)),
      fun t ht => hzmax (Or.inr (mem_image_of_mem v ht))⟩
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact mem_ball_zero_iff.1 (huarc.mapsTo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact mem_ball_zero_iff.1 (hvarc.mapsTo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hset : (⋃ _i : Fin 1, u '' Icc 0 1) \ closedBall 0 ρ =
      (⋃ _i : Fin 1, v '' Icc 0 1) \ closedBall 0 ρ := by
    simp only [iUnion_const]
    have key : ∀ {f g : ℝ → ℝ × ℝ}, (∀ t ∈ Icc δ (1 - δ), ‖squareToDisc (f t)‖ ≤ ρ) →
        (∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → f t ∈ g '' Icc 0 1) →
        (squareToDisc ∘ f) '' Icc 0 1 \ closedBall 0 ρ ⊆
          (squareToDisc ∘ g) '' Icc 0 1 \ closedBall 0 ρ := by
      rintro f g hf hfg z ⟨⟨t, ht, rfl⟩, hz⟩
      have hte : t ≤ δ ∨ 1 - δ ≤ t := by
        by_contra hno
        push Not at hno
        exact hz (mem_closedBall_zero_iff.2 (hf t ⟨hno.1.le, hno.2.le⟩))
      obtain ⟨x, hx, e⟩ := hfg t ht hte
      exact ⟨⟨x, hx, congrArg squareToDisc e⟩, hz⟩
    exact Subset.antisymm (key hρu fun t ht hte => (hend t ht hte).1)
      (key hρv fun t ht hte => (hend t ht hte).2)
  obtain ⟨M, K, hK, hKb, hfix, hM⟩ := Canon.PlaneCurves.exists_motion_interiorDiscArcs
    (u := fun _ : Fin 1 => u) (v := fun _ : Fin 1 => v) (fun _ => huarc) (fun _ => hvarc)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => congrArg squareToDisc h0) (fun _ => congrArg squareToDisc h1) hρ hset
  -- back in the square
  set K' := discToSquare '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn fun z hz =>
    (contDiffAt_discToSquare (hKb hz)).continuousAt.continuousWithinAt
  have hK'S : K' ⊆ openSquare := by rintro _ ⟨z, -, rfl⟩; exact discToSquare_mem z
  set back : (ℂ → ℂ) → ℝ × ℝ → ℝ × ℝ := fun f q =>
    if q ∈ openSquare then discToSquare (f (squareToDisc q)) else q
  have hfix' : ∀ {f : ℂ → ℂ}, (∀ z ∉ K, f z = z) → ∀ q ∉ K', back f q = q := fun {f} hf q hq => by
    by_cases hqs : q ∈ openSquare
    · simp only [back, hqs, if_true]
      rw [hf _ fun h => hq ⟨_, h, discToSquare_squareToDisc hqs⟩, discToSquare_squareToDisc hqs]
    · simp [back, hqs]
  have hball : ∀ {f g : ℂ → ℂ}, LeftInverse g f → (∀ z ∉ K, f z = z) →
      MapsTo f (ball 0 1) (ball 0 1) := fun {f g} hgf hf z hz => by
    by_contra hn
    have hfz : f z ∉ K := fun h => hn (hKb h)
    exact hn ((hgf.injective (hf _ hfz)).symm ▸ hz)
  have hinv : ∀ {f g : ℂ → ℂ}, LeftInverse g f → (∀ z ∉ K, f z = z) →
      LeftInverse (back g) (back f) := fun {f g} hgf hf q => by
    by_cases hqs : q ∈ openSquare
    · simp only [back, hqs, if_true, discToSquare_mem]
      rw [squareToDisc_discToSquare (hball hgf hf (mapsTo_squareToDisc hqs)), hgf,
        discToSquare_squareToDisc hqs]
    · simp [back, hqs]
  have hsm : ∀ {f g : ℝ → ℂ → ℂ}, (∀ s, LeftInverse (g s) (f s)) → (∀ s, ∀ z ∉ K, f s z = z) →
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => f p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ℝ × ℝ => back (f p.1) p.2 := fun {f g} hgf hf hfs => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine (contDiff_iff_contDiffAt.2 fun p => ?_).contMDiff
    by_cases hqs : p.2 ∈ openSquare
    · have h := mapsTo_squareToDisc hqs
      refine ((contDiffAt_discToSquare (hball (hgf p.1) (hf p.1) h)).comp p
        (hfs.contDiffAt.comp p (contDiffAt_fst.prodMk
          ((contDiffAt_squareToDisc (discDenom_pos hqs).ne').comp p contDiffAt_snd)))
          ).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_openSquare.mem_nhds hqs)] with p' hp'
      simp only [back, show p'.2 ∈ openSquare from hp', if_true, comp_apply]
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hK'.isClosed.isOpen_compl.mem_nhds fun h => hqs (hK'S h))] with p' hp'
      exact hfix' (hf p'.1) p'.2 hp'
  have hfixI : ∀ s, ∀ z ∉ K, M.invFun s z = z := fun s z hz => by
    conv_lhs => rw [← hfix s z hz]
    exact M.left_inv s z
  have hjoint : ∀ {f : ℝ → ℂ → ℂ}, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℂ => f p.1 p.2) → ContDiff ℝ ∞ fun p : ℝ × ℂ => f p.1 p.2 := fun hf => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
    exact hf.contDiff
  refine ⟨{
    toFun := fun s => back (M.toFun s)
    invFun := fun s => back (M.invFun s)
    support := K'
    left_inv := fun s => hinv (M.left_inv s) (hfix s)
    right_inv := fun s => hinv (M.right_inv s) (hfixI s)
    contMDiff_toFun := hsm (g := M.invFun) M.left_inv hfix (hjoint M.contMDiff_toFun)
    contMDiff_invFun := hsm (g := M.toFun) M.right_inv hfixI (hjoint M.contMDiff_invFun)
    map_zero := fun q => by
      by_cases hqs : q ∈ openSquare
      · simp only [back, hqs, if_true, M.zero]
        exact discToSquare_squareToDisc hqs
      · simp [back, hqs]
    isCompact_support := hK'
    support_subset_interior := fun x _ => BoundarylessManifold.isInteriorPoint
    fixed := fun s => hfix' (hfix s) }, hK'S, ?_⟩
  -- the image of the arc
  have hends : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → back (M.toFun 1) (γ t₀) = γ t₀ := fun t₀ ht₀ =>
    hfix' (hfix 1) _ fun h => (sideProduct_pos (hK'S h)).ne' (hγ.ends t₀ ht₀).2
  have hMu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, M.toFun 1 (u t) = v x →
      back (M.toFun 1) (γ t) = γ' x := by
    intro t ht x hx he
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | hti
    · have hut : M.toFun 1 (u 0) = v 0 := by
        rw [hfix 1 _ fun h => ?_]
        · exact congrArg squareToDisc h0.symm
        · have := mem_ball_zero_iff.1 (hKb h)
          rw [huarc.norm_zero] at this
          exact lt_irrefl 1 this
      rw [← hvarc.injOn (left_mem_Icc.2 zero_le_one) hx (hut.symm.trans he), hends 0 (Or.inl rfl),
        h0]
    · have hut : M.toFun 1 (u 1) = v 1 := by
        rw [hfix 1 _ fun h => ?_]
        · exact congrArg squareToDisc h1.symm
        · have := mem_ball_zero_iff.1 (hKb h)
          rw [huarc.norm_one] at this
          exact lt_irrefl 1 this
      rw [← hvarc.injOn (right_mem_Icc.2 zero_le_one) hx (hut.symm.trans he), hends 1 (Or.inr rfl),
        h1]
    · have hqs := hγ.mapsTo t hti
      have hM' : v x ∈ ball (0 : ℂ) 1 :=
        he ▸ hball (M.left_inv 1) (hfix 1) (huarc.mapsTo hti)
      have hxi : x ∈ Ioo (0 : ℝ) 1 := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | h
        · rw [mem_ball_zero_iff, hvarc.norm_zero] at hM'; exact absurd hM' (lt_irrefl 1)
        · rw [mem_ball_zero_iff, hvarc.norm_one] at hM'; exact absurd hM' (lt_irrefl 1)
        · exact h
      simp only [back, hqs, if_true]
      rw [show squareToDisc (γ t) = u t from rfl, he]
      exact discToSquare_squareToDisc (hγ'.mapsTo x hxi)
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx, e⟩ := (hM 0).subset (mem_image_of_mem _ (mem_image_of_mem u ht))
    exact ⟨x, hx, (hMu t ht x hx e.symm).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := (hM 0).superset (mem_image_of_mem v hx)
    exact ⟨t, ht, hMu t ht x hx e⟩

/-- The segment from the middle of the left side to the place `d` of the bottom side. -/
def chord (d : ℝ) (v : ℝ) : ℝ × ℝ := (-1 + v * (1 + d), -v)

theorem chord_mem {d : ℝ} (hd : d ∈ Ioo (-1 : ℝ) 1) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    chord d v ∈ openSquare := by
  constructor <;> constructor <;> simp only [chord] <;> nlinarith [hd.1, hd.2, hv.1, hv.2]

theorem discDenom_chord_ne {d : ℝ} (hd : d ∈ Ioo (-1 : ℝ) 1) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : discDenom (chord d v) ≠ 0 := by
  rcases eq_or_lt_of_le hv.1 with rfl | h0
  · simp [discDenom, sideProduct, chord]
  rcases eq_or_lt_of_le hv.2 with rfl | h1
  · have := one_sub_sq_pos hd
    have : discDenom (chord d 1) = (1 - d ^ 2) ^ 2 := by
      simp [discDenom, sideProduct, chord]
      ring
    rw [this]
    positivity
  · exact (discDenom_pos (chord_mem hd ⟨h0, h1⟩)).ne'

/-- The velocity of the segment. -/
theorem hasDerivAt_chord (d v : ℝ) : HasDerivAt (chord d) ((1 + d, -1) : ℝ × ℝ) v :=
  ((((hasDerivAt_id v).mul_const (1 + d)).const_add (-1)).prodMk
    (hasDerivAt_id v).neg).congr_deriv (by simp)

/-- The squared modulus along the chord has no critical point near the ends. -/
theorem eventually_deriv_normSq_chord {d : ℝ} (hd : d ∈ Ioo (-1 : ℝ) 1) {v₀ : ℝ}
    (hv₀ : v₀ = 0 ∨ v₀ = 1) : ∀ᶠ v in 𝓝[Ioo 0 1] v₀,
      deriv (fun v => Complex.normSq (squareToDisc (chord d v))) v ≠ 0 := by
  have hch : ContDiff ℝ ∞ (chord d) := by unfold chord; fun_prop
  have hmem : v₀ ∈ Icc (0 : ℝ) 1 := by rcases hv₀ with rfl | rfl <;> simp
  have hd1 := one_sub_sq_pos hd
  have h : HasDerivAt (fun v => sideProduct (chord d v))
      ((-2 * (-1 + v₀ * (1 + d)) * (1 + d)) * (1 - v₀ ^ 2) +
        (1 - (-1 + v₀ * (1 + d)) ^ 2) * (-2 * v₀)) v₀ := by
    have e : (fun v => sideProduct (chord d v)) =
        fun v => (1 - (-1 + v * (1 + d)) ^ 2) * (1 - v ^ 2) := by
      funext v
      simp [sideProduct, chord]
    have h1 : HasDerivAt (fun v : ℝ => 1 - (-1 + v * (1 + d)) ^ 2)
        (-2 * (-1 + v₀ * (1 + d)) * (1 + d)) v₀ := by
      exact (((((hasDerivAt_id v₀).mul_const (1 + d)).const_add (-1)).pow 2).const_sub 1
        ).congr_deriv (by simp)
    have h2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * v₀) v₀ :=
      (((hasDerivAt_id v₀).pow 2).const_sub 1).congr_deriv (by simp)
    rw [e]
    exact h1.mul h2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_deriv_normSq_ne
    hch.contDiffAt (discDenom_chord_ne hd hmem)
    (by rcases hv₀ with rfl | rfl <;> simp [sideProduct, chord]) (by
      rw [h.deriv]
      rcases hv₀ with rfl | rfl
      · simp
        linarith [hd.1]
      · simp
        intro h0
        nlinarith))] with v hv hN
  exact hN (chord_mem hd hv)

/-- **An arc across the square is straightened.**  A smooth arc inside the square which runs from
`(-1, 0)` to `(d, -1)` and follows the straight segment near both ends is carried onto the segment
by a diffeomorphism of the plane which is the identity outside a compact subset of the open
square. -/
theorem exists_straighten_chord {d : ℝ} (hd : d ∈ Ioo (-1 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hc : ContinuousOn γ (Icc 0 1)) (hs : ContDiffOn ℝ ∞ γ (Ioo 0 1))
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t ≠ 0) (hinj : InjOn γ (Icc 0 1))
    (hmaps : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ openSquare) (h0 : γ 0 = chord d 0)
    (h1 : γ 1 = chord d 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → γ t = chord d (-(γ t).2)) :
    ∃ T T' : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T' ∧ LeftInverse T' T ∧
      RightInverse T' T ∧ (∃ K, IsCompact K ∧ K ⊆ openSquare ∧ ∀ q ∉ K, T q = q) ∧
      T '' (γ '' Icc 0 1) = chord d '' Icc 0 1 := by
  classical
  set lv : ℝ → ℝ := fun t => -(γ t).2 with hlv
  have hlc : ContinuousOn lv (Icc 0 1) := (continuous_snd.comp_continuousOn hc).neg
  have hl0 : lv 0 = 0 := by simp [lv, h0, chord]
  have hl1 : lv 1 = 1 := by simp [lv, h1, chord]
  have hlI : ∀ t ∈ Ioo (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → lv t ∈ Ioo (0 : ℝ) 1 := fun t ht hte => by
    have h := hmaps t ht
    rw [hend t (Ioo_subset_Icc_self ht) hte] at h
    obtain ⟨⟨ha, -⟩, ⟨hb, -⟩⟩ := h
    simp only [chord] at ha hb
    refine ⟨?_, by linarith⟩
    by_contra hn
    nlinarith [hd.1, not_lt.1 hn]
  have hch : ContDiff ℝ ∞ (chord d) := by unfold chord; fun_prop
  have hv : IsSquareArc (chord d) := by
    refine ⟨hch.continuous.continuousOn, hch.contDiffOn, fun t _ => ?_, fun s _ t _ h => ?_,
      fun t ht => chord_mem hd ht, fun t₀ ht₀ => ?_, ?_,
      fun t₀ ht₀ => eventually_deriv_normSq_chord hd ht₀⟩
    · rw [(hasDerivAt_chord d t).deriv]
      simp
    · simpa [chord] using congrArg Prod.snd h
    · rcases ht₀ with rfl | rfl
      · exact ⟨discDenom_chord_ne hd (left_mem_Icc.2 zero_le_one), by simp [sideProduct, chord]⟩
      · exact ⟨discDenom_chord_ne hd (right_mem_Icc.2 zero_le_one), by simp [sideProduct, chord]⟩
    · intro e
      have := one_sub_sq_pos hd
      have e' := congrArg Complex.re e
      simp [squareToDisc, discDenom, sideProduct, chord, pow_two] at e'
  have hu : IsSquareArc γ := by
    refine ⟨hc, hs, hder, hinj, hmaps, fun t₀ ht₀ => ?_, by rw [h0, h1]; exact hv.ends_ne,
      fun t₀ ht₀ => ?_⟩
    · rcases ht₀ with rfl | rfl
      exacts [h0 ▸ hv.ends 0 (Or.inl rfl), h1 ▸ hv.ends 1 (Or.inr rfl)]
    have hmem : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
    have hl : lv t₀ = t₀ := by rcases ht₀ with rfl | rfl <;> assumption
    have hI : Ioo (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝[Ioo 0 1] t₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
    have hnear : ∀ t ∈ Ioo (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ), t ≤ δ ∨ 1 - δ ≤ t := fun t ht => by
      rcases ht₀ with rfl | rfl
      · exact Or.inl (by linarith [ht.2.2])
      · exact Or.inr (by linarith [ht.2.1])
    have htend : Tendsto lv (𝓝[Ioo 0 1] t₀) (𝓝[Ioo 0 1] t₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (hlc t₀ hmem).tendsto
        rw [hl] at h
        exact h.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      · filter_upwards [hI] with t ht using hlI t ht.1 (hnear t ht)
    filter_upwards [hI, htend.eventually (eventually_deriv_normSq_chord hd ht₀)] with t ht hN
    have hev : γ =ᶠ[𝓝 t] fun x => chord d (lv x) := by
      filter_upwards [(isOpen_Ioo.inter isOpen_Ioo).mem_nhds ht] with x hx
      exact hend x (Ioo_subset_Icc_self hx.1) (hnear x hx)
    have hdl : HasDerivAt lv (deriv lv t) t :=
      ((((hs.contDiffAt (isOpen_Ioo.mem_nhds ht.1)).differentiableAt (by simp)).snd).neg
        ).hasDerivAt
    have hdv : DifferentiableAt ℝ (fun v => Complex.normSq (squareToDisc (chord d v))) (lv t) :=
      differentiableAt_of_deriv_ne_zero hN
    have hg : deriv lv t ≠ 0 := fun h0' => by
      have h2 : HasDerivAt (fun x => chord d (lv x)) (deriv lv t • ((1 + d, -1) : ℝ × ℝ)) t :=
        (hasDerivAt_chord d (lv t)).scomp t hdl
      rw [h0', zero_smul] at h2
      exact hder t ht.1 (h2.congr_of_eventuallyEq hev).deriv
    have hcomp : (fun x => Complex.normSq (squareToDisc (γ x))) =ᶠ[𝓝 t]
        (fun v => Complex.normSq (squareToDisc (chord d v))) ∘ lv := by
      filter_upwards [hev] with x hx
      simp only [comp_apply, hx]
    rw [hcomp.deriv_eq, (hdv.hasDerivAt.comp t hdl).deriv]
    exact mul_ne_zero hN hg
  have ha : lv δ ∈ Ioo (0 : ℝ) 1 := hlI δ ⟨hδ, by linarith⟩ (Or.inl le_rfl)
  have hb : lv (1 - δ) ∈ Ioo (0 : ℝ) 1 := hlI (1 - δ) ⟨by linarith, by linarith⟩ (Or.inr le_rfl)
  set δ' := min δ (min (lv δ) (1 - lv (1 - δ)))
  have hδ'0 : 0 < δ' := lt_min hδ (lt_min ha.1 (by linarith [hb.2]))
  suffices hend' : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ' ∨ 1 - δ' ≤ t →
      γ t ∈ chord d '' Icc 0 1 ∧ chord d t ∈ γ '' Icc 0 1 by
    obtain ⟨ψ, hψ, hψγ⟩ := exists_isotopy_squareArcs hu hv (by rw [h0]) (by rw [h1]) hδ'0
      ((min_le_left _ _).trans_lt hδ') hend'
    exact ⟨ψ.toFun 1, ψ.invFun 1, (ψ.contMDiff 1).contDiff, (ψ.contMDiff_inv 1).contDiff,
      ψ.left_inv 1, ψ.right_inv 1, ⟨ψ.support, ψ.isCompact_support, hψ, ψ.fixed 1⟩, hψγ⟩
  refine fun t ht hte => ⟨?_, ?_⟩
  · have hte' : t ≤ δ ∨ 1 - δ ≤ t := hte.imp (fun h => h.trans (min_le_left _ _))
      fun h => by linarith [min_le_left δ (min (lv δ) (1 - lv (1 - δ)))]
    refine ⟨lv t, ?_, (hend t ht hte').symm⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · rw [hl0]; simp
    · rw [hl1]; simp
    · exact Ioo_subset_Icc_self (hlI t h hte')
  · suffices h : ∃ x ∈ Icc (0 : ℝ) 1, (x ≤ δ ∨ 1 - δ ≤ x) ∧ lv x = t by
      obtain ⟨x, hx, hxe, rfl⟩ := h
      exact ⟨x, hx, hend x hx hxe⟩
    rcases hte with h | h
    · obtain ⟨x, hx, e⟩ := intermediate_value_Icc hδ.le
        (hlc.mono (Icc_subset_Icc le_rfl (by linarith)))
        (hl0.symm ▸ ⟨ht.1, h.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ : t ∈ Icc _ _)
      exact ⟨x, ⟨hx.1, by linarith [hx.2]⟩, Or.inl hx.2, e⟩
    · have hlb : lv (1 - δ) ≤ t := by
        have : δ' ≤ 1 - lv (1 - δ) := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      obtain ⟨x, hx, e⟩ := intermediate_value_Icc (show (1 - δ) ≤ 1 by linarith)
        (hlc.mono (Icc_subset_Icc (by linarith) le_rfl)) (hl1.symm ▸ ⟨hlb, ht.2⟩ : t ∈ Icc _ _)
      exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, Or.inr hx.1, e⟩

end DefectTQFT.Plane

end
