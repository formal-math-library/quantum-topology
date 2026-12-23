/-
The disc of a move is rounded so that each stub crosses each rim near the disc once.
-/
import Canon.FoamCategories.Ball.Proofs.EventValues
import Canon.Lemmas.FloerLinks.EventValues.Proofs.ConvexComplement
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# A band about the disc of a move

The segments that leave the disc of a move are pieces of smooth arcs, whose pictures do not meet
near the disc outside it.  A smooth function is negative on the disc, positive far from it and
has on each of these arcs one zero, a transversal one.  One of the circles of a regular level
near zero encloses the disc, and a motion takes it to the unit circle.  Then each arc crosses all
circles of radius near one once.

## Main results

* `FloerLinks.EventValues.exists_motion_crossed_once`: the circle crossed once by arcs.
* `FloerLinks.EventValues.exists_rounding_motion`: the motion that rounds the disc of a move,
  with the stubs crossing each rim in the band once.
-/

noncomputable section

open Set Filter Metric Function FoamCat
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

/-- Every component leaves the disc of a move. -/
theorem exists_outside {D : GlFoam.DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) {U : Set (ℝ × ℝ)} {m a k : ℕ}
    (hs : IsMoveShape D U m a k) (i : Fin n) : ∃ θ, planeProj (L i θ) ∉ h '' U := by
  by_contra hno
  push Not at hno
  obtain ⟨-, -, comp, u, hu, hjoin, hall, -⟩ := hD
  have hin : ∀ e, comp e = i → InDisc D U e := fun e he => by
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (D.tail e) (D.head e) s ∈ U :=
      fun s hs => h.injective.mem_set_image.1 (by
        rw [← (hu e).2.2 s hs, he]
        exact hno _)
    have h0 := hmem 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hmem 1 ⟨zero_le_one, le_rfl⟩
    rw [AffineMap.lineMap_apply_zero] at h0
    rw [AffineMap.lineMap_apply_one] at h1
    exact ⟨h0, h1⟩
  have hnext : ∀ e e', D.tail e' = D.head e → comp e' = comp e := fun e e' he =>
    (L.injective (hjoin e e' he)).1
  have hsame : ∀ e e', SameArc D U e e' → comp e' = comp e := fun e e' he => by
    induction he with
    | refl => rfl
    | tail _ hn ih =>
      rcases hn.2.2 with e₁ | e₁
      · exact (hnext _ _ e₁).trans ih
      · exact (hnext _ _ e₁).symm.trans ih
  obtain ⟨e, s, -, he⟩ := hall i 0
  obtain rfl := (L.injective he).1
  obtain ⟨-, -, harc, -⟩ := hs
  obtain ⟨x, hx, hxe⟩ := harc e (hin e rfl)
  obtain ⟨e', he', -⟩ := D.existsUnique_prev x
  exact hx.2 e' he' (hin e' ((hnext e' x he'.symm).symm.trans (hsame x e hxe).symm))

/-- A function that passes the value one once, and injectively near there, has at levels near one
sublevels closed downwards. -/
private theorem exists_downward_levels {ψ : ℝ → ℝ} {a b c : ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hac : a < c) (hcb : c < b) (ha : 0 ≤ a) (hb : b ≤ 1) (h0 : ψ 0 < 1) (h1 : 1 < ψ 1)
    (honly : ∀ s ∈ Icc (0 : ℝ) 1, ψ s = 1 → s = c) (hinj : InjOn ψ (Icc a b)) :
    ∀ᶠ r in 𝓝 1, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ψ t ≤ r → ψ s ≤ r := by
  have hlow : ∀ s ∈ Icc 0 a, ψ s < 1 := fun s hs => by
    by_contra! hle
    obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc hs.1
      (hψ.mono (Icc_subset_Icc_right (by linarith [hs.2]))) ⟨h0.le, hle⟩
    have := honly u ⟨hu.1, by linarith [hu.2, hs.2]⟩ hu1
    linarith [hu.2, hs.2]
  have hhigh : ∀ s ∈ Icc b 1, 1 < ψ s := fun s hs => by
    by_contra! hle
    obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc hs.2
      (hψ.mono (Icc_subset_Icc_left (by linarith [hs.1]))) ⟨hle, h1.le⟩
    have := honly u ⟨by linarith [hu.1, hs.1], hu.2⟩ hu1
    linarith [hu.1, hs.1]
  have hmono : StrictMonoOn ψ (Icc a b) :=
    (hψ.mono (Icc_subset_Icc ha hb)).strictMonoOn_of_injOn_Icc (hac.trans hcb).le
      ((hlow a ⟨ha, le_rfl⟩).trans (hhigh b ⟨le_rfl, hb⟩)).le hinj
  obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ha)
    (hψ.mono (Icc_subset_Icc_right (by linarith)))
  obtain ⟨w, hw, hwmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hb)
    (hψ.mono (Icc_subset_Icc_left (by linarith)))
  filter_upwards [Ioo_mem_nhds (hlow u hu) (hhigh w hw)] with r hr s t hs hst ht hle
  rcases le_or_gt s a with h | h
  · exact (humax ⟨hs, h⟩).trans hr.1.le
  rcases le_or_gt b t with h' | h'
  · exact absurd ((hwmin ⟨h', ht⟩).trans hle) (not_le.2 hr.2)
  · exact (hmono.monotoneOn ⟨h.le, (hst.trans_lt h').le⟩ ⟨(h.le.trans hst), h'.le⟩ hst).trans hle

/-- Along an arc of a smooth immersed curve there is, short of a closed set, a window in which an
affine function increases through zero. -/
private theorem exists_window {q : ℝ → ℂ} {γ : ℝ → ℂ} {v : ℝ → ℝ} {B : Set ℂ} (hB : IsClosed B)
    (hq0 : q 0 ∉ B) (hq : ∀ s ∈ Icc (0 : ℝ) 1, q s = γ (v s)) (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ∀ τ, deriv γ τ ≠ 0) (hv : ContinuousOn v (Icc 0 1)) (hvi : InjOn v (Icc 0 1)) :
    ∃ (a b : ℝ) (ℓ : ℂ → ℝ), 0 < a ∧ a < b ∧ b < 1 ∧ ContDiff ℝ ∞ ℓ ∧
      (∀ s ∈ Icc 0 b, q s ∉ B) ∧ StrictMonoOn (ℓ ∘ q) (Icc a b) ∧ ℓ (q a) < 0 ∧ 0 < ℓ (q b) ∧
      ∀ s ∈ Ioo a b, v '' Icc a b ∈ 𝓝 (v s) ∧ deriv (ℓ ∘ γ) (v s) ≠ 0 := by
  have hqc : ContinuousOn q (Icc 0 1) := (hγ.continuous.comp_continuousOn hv).congr hq
  obtain ⟨δ, hδ, hδ1, hδB⟩ : ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ s ∈ Icc 0 δ, q s ∉ B := by
    have h := hqc 0 (left_mem_Icc.2 zero_le_one) (hB.isOpen_compl.mem_nhds hq0)
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun s hs => hsub ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  set m := δ / 2
  have hmI : m ∈ Ioo (0 : ℝ) δ := ⟨by positivity, by simp only [m]; linarith⟩
  set d := deriv γ (v m)
  set ℓ₀ : ℂ → ℝ := fun x => inner ℝ d (x - q m)
  have hℓ₀ : ContDiff ℝ ∞ ℓ₀ := contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have hder : ∀ τ, HasDerivAt (ℓ₀ ∘ γ) (inner ℝ d (deriv γ τ)) τ := fun τ => by
    simpa [ℓ₀, Function.comp_def] using
      (hasDerivAt_const τ d).inner ℝ ((hγ.differentiable (by simp) τ).hasDerivAt.sub_const (q m))
  have hcd : Continuous fun τ => inner ℝ d (deriv γ τ) :=
    continuous_const.inner (hγ.continuous_deriv (by simp))
  obtain ⟨θ, hθ, hθpos⟩ := Metric.mem_nhds_iff.1 (hcd.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (show (0 : ℝ) < inner ℝ d (deriv γ (v m)) from
      real_inner_self_pos.2 (hγ' _))))
  rw [Real.ball_eq_Ioo] at hθpos
  have hmono : StrictMonoOn (ℓ₀ ∘ γ) (Ioo (v m - θ) (v m + θ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hℓ₀.continuous.comp hγ.continuous).continuousOn
      fun τ hτ => by
        rw [(hder τ).deriv]
        exact hθpos (interior_subset hτ)
  obtain ⟨η, hη, hηsub⟩ : ∃ η > 0, ∀ s, |s - m| ≤ η →
      s ∈ Ioo 0 δ ∧ v s ∈ Ioo (v m - θ) (v m + θ) := by
    have hmem : Ioo 0 δ ∩ v ⁻¹' Ioo (v m - θ) (v m + θ) ∈ 𝓝 m := inter_mem (isOpen_Ioo.mem_nhds hmI)
      ((hv.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hmI)
        fun s hs => ⟨hs.1.le, by linarith [hs.2]⟩)).preimage_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith)))
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨η / 2, by positivity, fun s hs => hsub (by
      rw [Metric.mem_ball, Real.dist_eq]; linarith)⟩
  set a := m - η
  set b := m + η
  have hab : ∀ s ∈ Icc a b, s ∈ Ioo 0 δ ∧ v s ∈ Ioo (v m - θ) (v m + θ) := fun s hs =>
    hηsub s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have ha := (hab a ⟨le_rfl, by linarith⟩).1
  have hb := (hab b ⟨by linarith, le_rfl⟩).1
  have habI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1.le (by linarith [hb.2])
  have hgc : ContinuousOn (ℓ₀ ∘ q) (Icc a b) := hℓ₀.continuous.comp_continuousOn (hqc.mono habI)
  have hgi : InjOn (ℓ₀ ∘ q) (Icc a b) := fun s hs t ht e => hvi (habI hs) (habI ht)
    (hmono.injOn (hab s hs).2 (hab t ht).2 (by simpa [hq s (habI hs), hq t (habI ht)] using e))
  have hg0 : (ℓ₀ ∘ q) m = 0 := by simp [ℓ₀]
  have himg : ∀ s ∈ Ioo a b, v '' Icc a b ∈ 𝓝 (v s) := fun s hs => by
    have hI : ContinuousOn v (Icc a b) := hv.mono habI
    have hle : a ≤ b := (hs.1.trans hs.2).le
    have hsub : uIcc (v a) (v b) ⊆ v '' Icc a b := by
      have h := intermediate_value_uIcc (a := a) (b := b) (f := v) (by rwa [uIcc_of_le hle])
      rwa [uIcc_of_le hle] at h
    refine mem_of_superset ?_ hsub
    have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have haI : a ∈ Icc a b := left_mem_Icc.2 (hs.1.trans hs.2).le
    have hbI : b ∈ Icc a b := right_mem_Icc.2 (hs.1.trans hs.2).le
    rcases hI.strictMonoOn_of_injOn_Icc' (hs.1.trans hs.2).le (hvi.mono habI) with h | h
    · exact mem_of_superset (Ioo_mem_nhds (h haI hsI hs.1) (h hsI hbI hs.2))
        (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
    · exact mem_of_superset (Ioo_mem_nhds (h hsI hbI hs.2) (h haI hsI hs.1))
        (Ioo_subset_Icc_self.trans Icc_subset_uIcc')
  have hne : ∀ s ∈ Ioo a b, inner ℝ d (deriv γ (v s)) ≠ 0 := fun s hs =>
    (hθpos (hab s (Ioo_subset_Icc_self hs)).2).ne'
  have ham : a ≤ m := by simp only [a]; linarith
  have hmb : m ≤ b := by simp only [b]; linarith
  have hamem : a ∈ Icc a b := left_mem_Icc.2 (ham.trans hmb)
  have hbmem : b ∈ Icc a b := right_mem_Icc.2 (ham.trans hmb)
  have hlt₁ : a < m := by simp only [a]; linarith
  have hlt₂ : m < b := by simp only [b]; linarith
  have hB' : ∀ s ∈ Icc 0 b, q s ∉ B := fun s hs => hδB s ⟨hs.1, by linarith [hs.2, hb.2]⟩
  rcases hgc.strictMonoOn_of_injOn_Icc' (ham.trans hmb) hgi with h | h
  · exact ⟨a, b, ℓ₀, ha.1, hlt₁.trans hlt₂, by linarith [hb.2], hℓ₀, hB', h,
      hg0 ▸ h hamem ⟨ham, hmb⟩ hlt₁, hg0 ▸ h ⟨ham, hmb⟩ hbmem hlt₂,
      fun s hs => ⟨himg s hs, (hder _).deriv.symm ▸ hne s hs⟩⟩
  · have h' : ∀ {s t}, s ∈ Icc a b → t ∈ Icc a b → s < t → -ℓ₀ (q s) < -ℓ₀ (q t) :=
      fun hs ht hst => neg_lt_neg (h hs ht hst)
    have hq0' : ℓ₀ (q m) = 0 := hg0
    refine ⟨a, b, fun x => -ℓ₀ x, ha.1, hlt₁.trans hlt₂, by linarith [hb.2], hℓ₀.neg, hB',
      fun s hs t ht hst => h' hs ht hst, ?_, ?_, fun s hs => ⟨himg s hs, ?_⟩⟩
    · simpa [hq0'] using h' hamem ⟨ham, hmb⟩ hlt₁
    · simpa [hq0'] using h' ⟨ham, hmb⟩ hbmem hlt₂
    · exact fun h0 => hne s hs (neg_eq_zero.1 ((hder (v s)).neg.deriv.symm.trans h0))

/-- A smooth function is negative on a compact set, positive on a closed one and has exactly one
zero, a transversal one, on each of finitely many smooth arcs that lead from the first to the
second and meet only there. -/
private theorem exists_separatingFunction {ι : Type} [Finite ι] {K B : Set ℂ} (hK : IsCompact K)
    (hB : IsClosed B) (hKB : Disjoint K B) {q γ : ι → ℝ → ℂ} {v : ι → ℝ → ℝ}
    (hq : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, q i s = γ i (v i s)) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hγ' : ∀ i τ, deriv (γ i) τ ≠ 0) (hv : ∀ i, ContinuousOn (v i) (Icc 0 1))
    (hvi : ∀ i, InjOn (v i) (Icc 0 1)) (h0 : ∀ i, q i 0 ∈ K)
    (hout : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, q i s ∉ K)
    (hdis : ∀ i j, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, q i s = q j t →
      i = j ∧ s = t ∨ q i s ∈ B) :
    ∃ (f : ℂ → ℝ) (ε : ℝ), ContDiff ℝ ∞ f ∧ (∀ x ∈ K, f x < ε) ∧ (∀ x ∈ B, ε < f x) ∧
      (∀ x, f x = ε → fderiv ℝ f x ≠ 0) ∧
      ∀ i, ∃ c, ∀ s ∈ Icc (0 : ℝ) 1, f (q i s) = ε →
        s = c ∧ deriv (f ∘ γ i) (v i s) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have hqc : ∀ i, ContinuousOn (q i) (Icc 0 1) := fun i =>
    ((hγ i).continuous.comp_continuousOn (hv i)).congr (hq i)
  choose a b ℓ ha hab hb hℓ hlow hmono hneg hpos hder using fun i =>
    exists_window hB (disjoint_left.1 hKB (h0 i)) (hq i) (hγ i) (hγ' i) (hv i) (hvi i)
  set N := fun i => q i '' Icc 0 (a i)
  set P := fun i => q i '' Icc (b i) 1
  set Wd := fun i => q i '' Icc (a i) (b i)
  have hI : ∀ i, Icc 0 (a i) ⊆ Icc 0 1 ∧ Icc (b i) 1 ⊆ Icc 0 1 ∧ Icc (a i) (b i) ⊆ Icc 0 1 :=
    fun i => ⟨Icc_subset_Icc_right (by linarith [hab i, hb i]),
      Icc_subset_Icc_left (by linarith [ha i, hab i]), Icc_subset_Icc (ha i).le (hb i).le⟩
  have hN : ∀ i, IsCompact (N i) := fun i => isCompact_Icc.image_of_continuousOn
    ((hqc i).mono (hI i).1)
  have hP : ∀ i, IsCompact (P i) := fun i => isCompact_Icc.image_of_continuousOn
    ((hqc i).mono (hI i).2.1)
  have hW : ∀ i, IsCompact (Wd i) := fun i => isCompact_Icc.image_of_continuousOn
    ((hqc i).mono (hI i).2.2)
  -- how the pieces meet
  have hWK : ∀ {i x}, x ∈ Wd i → x ∉ K ∧ x ∉ B := fun {i x} ⟨s, hs, e⟩ => e ▸
    ⟨hout i s ⟨(ha i).trans_le hs.1, by linarith [hs.2, hb i]⟩,
      hlow i s ⟨(ha i).le.trans hs.1, hs.2⟩⟩
  have hNB : ∀ {i x}, x ∈ N i → x ∉ B := fun {i x} ⟨s, hs, e⟩ => e ▸
    hlow i s ⟨hs.1, hs.2.trans (hab i).le⟩
  have hPK : ∀ {i x}, x ∈ P i → x ∉ K := fun {i x} ⟨s, hs, e⟩ => e ▸
    hout i s ⟨(ha i).trans_le ((hab i).le.trans hs.1), hs.2⟩
  have hsame : ∀ {i j : ι} {s t : ℝ}, 0 < s → s ≤ b i → t ∈ Icc (0 : ℝ) 1 → q i s = q j t →
      i = j ∧ s = t := fun {i j s t} hs hsb ht e => by
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact absurd (e ▸ h0 j) (hout i s ⟨hs, by linarith [hb i]⟩)
    exact (hdis i j s ⟨hs, by linarith [hb i]⟩ t ⟨ht0, ht.2⟩ e).resolve_right
      (hlow i s ⟨hs.le, hsb⟩)
  have hWW : ∀ {i j x}, x ∈ Wd i → x ∈ Wd j → i = j := fun {i j x} ⟨s, hs, e⟩ ⟨t, ht, e'⟩ =>
    (hsame ((ha i).trans_le hs.1) hs.2 ((hI j).2.2 ht) (e.trans e'.symm)).1
  have hWN : ∀ {i j x}, x ∈ Wd i → x ∈ N j → i = j ∧ ℓ i x < 0 :=
    fun {i j x} ⟨s, hs, e⟩ ⟨t, ht, e'⟩ => by
      obtain ⟨rfl, rfl⟩ := hsame ((ha i).trans_le hs.1) hs.2 ((hI j).1 ht) (e.trans e'.symm)
      obtain rfl : s = a i := le_antisymm ht.2 hs.1
      exact ⟨rfl, e ▸ hneg i⟩
  have hWP : ∀ {i j x}, x ∈ Wd i → x ∈ P j → i = j ∧ 0 < ℓ i x :=
    fun {i j x} ⟨s, hs, e⟩ ⟨t, ht, e'⟩ => by
      obtain ⟨rfl, rfl⟩ := hsame ((ha i).trans_le hs.1) hs.2 ((hI j).2.1 ht) (e.trans e'.symm)
      obtain rfl : s = b i := le_antisymm hs.2 ht.1
      exact ⟨rfl, e ▸ hpos i⟩
  have hNP : ∀ {i j x}, x ∈ N i → x ∉ P j := fun {i j x} ⟨s, hs, e⟩ hx => by
    obtain ⟨t, ht, e'⟩ := hx
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact hout j t ⟨(ha j).trans_le ((hab j).le.trans ht.1), ht.2⟩
        (e' ▸ e ▸ h0 i)
    obtain ⟨rfl, rfl⟩ := hsame hs0 (hs.2.trans (hab i).le) ((hI j).2.1 ht) (e.trans e'.symm)
    linarith [hs.2, ht.1, hab i]
  -- the function
  set T : ℂ → Set ℝ := fun x =>
    {y | (x ∈ K → y ≤ -1) ∧ (x ∈ B → 1 ≤ y) ∧ (∀ i, x ∈ N i → y < 0) ∧
      (∀ i, x ∈ P i → 0 < y) ∧ ∀ i, x ∈ Wd i → y = ℓ i x}
  have hT : ∀ x, Convex ℝ (T x) := fun x => by
    refine (ordConnected_iff.2 fun y hy z hz _ w hw => ?_ : OrdConnected (T x)).convex
    exact ⟨fun h => hw.2.trans (hz.1 h), fun h => (hy.2.1 h).trans hw.1,
      fun i h => hw.2.trans_lt (hz.2.2.1 i h), fun i h => (hy.2.2.2.1 i h).trans_le hw.1,
      fun i h => le_antisymm (hw.2.trans_eq (hz.2.2.2.2 i h))
        ((hy.2.2.2.2 i h).symm.trans_le hw.1)⟩
  have hclU : ∀ {S : ι → Set ℂ}, (∀ i, IsCompact (S i)) → IsClosed (⋃ i, S i) := fun h =>
    isClosed_iUnion_of_finite fun i => (h i).isClosed
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    (F := ℝ) hT fun x => by
      by_cases hxW : ∃ i, x ∈ Wd i
      · obtain ⟨i, hi⟩ := hxW
        have hjW : IsClosed (⋃ j : {j // j ≠ i}, Wd j) :=
          isClosed_iUnion_of_finite fun j => (hW j).isClosed
        have hjN : IsClosed (⋃ j : {j // j ≠ i}, N j) :=
          isClosed_iUnion_of_finite fun j => (hN j).isClosed
        have hjP : IsClosed (⋃ j : {j // j ≠ i}, P j) :=
          isClosed_iUnion_of_finite fun j => (hP j).isClosed
        have hc : Continuous (ℓ i) := (hℓ i).continuous
        refine ⟨{y | y ∉ K ∧ y ∉ B ∧ y ∉ (⋃ j : {j // j ≠ i}, Wd j) ∧
            y ∉ (⋃ j : {j // j ≠ i}, N j) ∧ y ∉ (⋃ j : {j // j ≠ i}, P j) ∧
            (y ∈ N i → ℓ i y < 0) ∧ (y ∈ P i → 0 < ℓ i y)}, ?_, ℓ i,
          (hℓ i).contMDiff.contMDiffOn, ?_⟩
        · refine (hK.isClosed.isOpen_compl.eventually_mem (hWK hi).1).and
            ((hB.isOpen_compl.eventually_mem (hWK hi).2).and
            ((hjW.isOpen_compl.eventually_mem ?_).and ((hjN.isOpen_compl.eventually_mem ?_).and
            ((hjP.isOpen_compl.eventually_mem ?_).and (Eventually.and ?_ ?_)))))
          · exact fun h => (mem_iUnion.1 h).elim fun j hj => j.2 (hWW hi hj).symm
          · exact fun h => (mem_iUnion.1 h).elim fun j hj => j.2 (hWN hi hj).1.symm
          · exact fun h => (mem_iUnion.1 h).elim fun j hj => j.2 (hWP hi hj).1.symm
          · by_cases h : x ∈ N i
            · exact (hc.continuousAt.eventually (Iio_mem_nhds (hWN hi h).2)).mono fun y hy _ => hy
            · exact ((hN i).isClosed.isOpen_compl.eventually_mem h).mono fun y hy h' =>
                absurd h' hy
          · by_cases h : x ∈ P i
            · exact (hc.continuousAt.eventually (Ioi_mem_nhds (hWP hi h).2)).mono fun y hy _ => hy
            · exact ((hP i).isClosed.isOpen_compl.eventually_mem h).mono fun y hy h' =>
                absurd h' hy
        · rintro y ⟨hyK, hyB, hyW, hyN, hyP, hyn, hyp⟩
          refine ⟨fun h => absurd h hyK, fun h => absurd h hyB, fun j h => ?_, fun j h => ?_,
            fun j h => ?_⟩
          · obtain rfl : j = i := by_contra fun e => hyN (mem_iUnion.2 ⟨⟨j, e⟩, h⟩)
            exact hyn h
          · obtain rfl : j = i := by_contra fun e => hyP (mem_iUnion.2 ⟨⟨j, e⟩, h⟩)
            exact hyp h
          · obtain rfl : j = i := by_contra fun e => hyW (mem_iUnion.2 ⟨⟨j, e⟩, h⟩)
            rfl
      · have hxW' : x ∉ ⋃ i, Wd i := fun h => hxW (mem_iUnion.1 h)
        by_cases hn : x ∈ K ∪ ⋃ i, N i
        · refine ⟨(B ∪ (⋃ i, P i) ∪ ⋃ i, Wd i)ᶜ,
            ((hB.union (hclU hP)).union (hclU hW)).isOpen_compl.mem_nhds ?_, fun _ => -1,
            contMDiffOn_const, fun y hy => ?_⟩
          · rintro ((h | h) | h)
            · rcases hn with h' | h'
              · exact disjoint_left.1 hKB h' h
              · exact (mem_iUnion.1 h').elim fun i hi => hNB hi h
            · obtain ⟨j, hj⟩ := mem_iUnion.1 h
              rcases hn with h' | h'
              · exact hPK hj h'
              · exact (mem_iUnion.1 h').elim fun i hi => hNP hi hj
            · exact hxW' h
          · simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy
            exact ⟨fun _ => le_rfl, fun h => absurd h hy.1.1, fun _ _ => by norm_num,
              fun i h => absurd h (hy.1.2 i), fun i h => absurd h (hy.2 i)⟩
        by_cases hp : x ∈ B ∪ ⋃ i, P i
        · refine ⟨(K ∪ (⋃ i, N i) ∪ ⋃ i, Wd i)ᶜ,
            ((hK.isClosed.union (hclU hN)).union (hclU hW)).isOpen_compl.mem_nhds ?_, fun _ => 1,
            contMDiffOn_const, fun y hy => ?_⟩
          · rintro (h | h)
            exacts [hn h, hxW' h]
          · simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy
            exact ⟨fun h => absurd h hy.1.1, fun _ => le_rfl, fun i h => absurd h (hy.1.2 i),
              fun _ _ => by norm_num, fun i h => absurd h (hy.2 i)⟩
        · refine ⟨((K ∪ ⋃ i, N i) ∪ (B ∪ ⋃ i, P i) ∪ ⋃ i, Wd i)ᶜ,
            (((hK.isClosed.union (hclU hN)).union (hB.union (hclU hP))).union
              (hclU hW)).isOpen_compl.mem_nhds (by
                rintro ((h | h) | h)
                exacts [hn h, hp h, hxW' h]),
            fun _ => 0, contMDiffOn_const, fun y hy => ?_⟩
          simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy
          exact ⟨fun h => absurd h hy.1.1.1, fun h => absurd h hy.1.2.1,
            fun i h => absurd h (hy.1.1.2 i), fun i h => absurd h (hy.1.2.2 i),
            fun i h => absurd h (hy.2 i)⟩
  have hFc : ContDiff ℝ ∞ F := F.contMDiff.contDiff
  -- a regular value near zero
  have hlevel : ∀ᶠ ε in 𝓝 (0 : ℝ), -1 < ε ∧ ε < 1 ∧
      ∀ i, ∀ x ∈ N i ∪ P i, F x ≠ ε := by
    refine (eventually_gt_nhds (by norm_num)).and ((eventually_lt_nhds (by norm_num)).and
      (eventually_all.2 fun i => ?_))
    have h := (((hN i).union (hP i)).image hFc.continuous).isClosed.isOpen_compl.eventually_mem
      (x := 0) (by
        rintro ⟨x, hx | hx, e⟩
        exacts [((hF x).2.2.1 i hx).ne e, ((hF x).2.2.2.1 i hx).ne' e])
    exact h.mono fun ε hε x hx e => hε ⟨x, hx, e⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff.1 hlevel
  obtain ⟨ε, hε, hreg⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun x : ℂ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ))) hFc.contMDiff
    (show -ρ < ρ by linarith)
  obtain ⟨hε1, hε2, havoid⟩ := hρsub (show dist ε 0 < ρ by
    rw [Real.dist_0_eq_abs, abs_lt]; exact hε)
  refine ⟨F, ε, hFc, fun x hx => ((hF x).1 hx).trans_lt hε1,
    fun x hx => hε2.trans_le ((hF x).2.1 hx),
    fun x hx => by rw [← mfderiv_eq_fderiv]; exact hreg x hx, fun i => ?_⟩
  have hwin : ∀ s ∈ Icc (0 : ℝ) 1, F (q i s) = ε → s ∈ Ioo (a i) (b i) := fun s hs he => by
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · exact havoid i _ (Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩) he
    · exact havoid i _ (Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩) he
  have hval : ∀ s ∈ Icc (a i) (b i), F (q i s) = ℓ i (q i s) := fun s hs =>
    (hF _).2.2.2.2 i ⟨s, hs, rfl⟩
  by_cases hex : ∃ c ∈ Icc (0 : ℝ) 1, F (q i c) = ε
  · obtain ⟨c, hc, hce⟩ := hex
    refine ⟨c, fun s hs he => ⟨(hmono i).injOn (Ioo_subset_Icc_self (hwin s hs he))
      (Ioo_subset_Icc_self (hwin c hc hce)) ?_, ?_⟩⟩
    · show ℓ i (q i s) = ℓ i (q i c)
      rw [← hval s (Ioo_subset_Icc_self (hwin s hs he)),
        ← hval c (Ioo_subset_Icc_self (hwin c hc hce)), he, hce]
    · obtain ⟨hnhd, hne⟩ := hder i s (hwin s hs he)
      have heq : (F ∘ γ i : ℝ → ℝ) =ᶠ[𝓝 (v i s)] ℓ i ∘ γ i := by
        filter_upwards [hnhd] with τ ⟨t, ht, e⟩
        show F (γ i τ) = ℓ i (γ i τ)
        rw [← e, ← hq i t ((hI i).2.2 ht), hval t ht]
      rwa [heq.deriv_eq]
  · exact ⟨0, fun s hs he => absurd ⟨s, hs, he⟩ hex⟩

/-- Points that lie outside each of finitely many disjoint Jordan curves are not separated by
them. -/
private theorem mem_connectedComponentIn_compl_sUnion {𝒞 : Set (Set ℂ)} (hfin : 𝒞.Finite)
    (hdisj : 𝒞.PairwiseDisjoint id) (hc : ∀ C ∈ 𝒞, IsCompact C) {x y : ℂ}
    (h : ∀ C ∈ 𝒞, x ∈ Jordan.outside C ∧ y ∈ Jordan.outside C) :
    y ∈ connectedComponentIn (⋃₀ 𝒞)ᶜ x := by
  induction 𝒞, hfin using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ y
  | @insert C 𝒟 hC hfin ih =>
    have hd : Disjoint C (⋃₀ 𝒟) := disjoint_sUnion_right.2 fun D hD =>
      hdisj (mem_insert _ _) (mem_insert_of_mem _ hD) fun e => hC (e ▸ hD)
    have hcD : ∀ D ∈ 𝒟, IsCompact D := fun D hD => hc D (mem_insert_of_mem _ hD)
    obtain ⟨hxC, hyC⟩ := h C (mem_insert _ _)
    rw [sUnion_insert]
    refine Jordan.mem_connectedComponentIn_union (hc C (mem_insert _ _)) ?_
      (by rw [hd.inter_eq]; exact isPreconnected_empty) ?_
      (ih (hdisj.subset (subset_insert _ _)) hcD fun D hD => h D (mem_insert_of_mem _ hD))
    · rw [sUnion_eq_biUnion]
      exact hfin.isCompact_biUnion hcD
    · rw [← Jordan.outside_eq_connectedComponentIn (hc C (mem_insert _ _)) hxC]
      exact hyC

/-- A regular level between a compact connected set and a connected set about infinity has a
circle that encloses the first and leaves out the second. -/
private theorem exists_circle_between {K B : Set ℂ} (hK : IsPreconnected K) (hKne : K.Nonempty)
    (hBpre : IsPreconnected B) (hBb : Bornology.IsBounded Bᶜ) {f : ℂ → ℝ} {ε : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfK : ∀ x ∈ K, f x < ε) (hfB : ∀ x ∈ B, ε < f x)
    (hreg : ∀ x, f x = ε → fderiv ℝ f x ≠ 0) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧
      (∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) ∧ (∀ p ∈ range γ, f p = ε) ∧
      K ⊆ Jordan.inside (range γ) ∧ B ⊆ Jordan.outside (range γ) := by
  set S : Set ℂ := {x | f x = ε}
  have hS : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq hf.continuous continuous_const)
    (hBb.subset fun x (hx : f x = ε) h => (hfB x h).ne hx.symm)
  have hcurve : ∀ p ∈ S, PlaneCurve.IsCurveAt S p := fun p hp =>
    ⟨univ, fun z => f z - ε, isOpen_univ, mem_univ _, (hf.sub contDiff_const).contDiffOn,
      by rw [fderiv_sub_const]; exact hreg p hp, by ext z; simp [S, sub_eq_zero]⟩
  obtain ⟨𝒞, hfin, hU, hdisj, h𝒞⟩ := PlaneCurve.exists_circles hS hcurve
  have hsub : ∀ C ∈ 𝒞, C ⊆ S := fun C hC => hU ▸ subset_sUnion_of_mem hC
  have hcpt : ∀ C ∈ 𝒞, IsCompact C := fun C hC => by
    obtain ⟨⟨γ, hγ, -, rfl⟩, -⟩ := h𝒞 C hC
    exact isCompact_range hγ
  have hBnb : ¬Bornology.IsBounded B := fun h => NormedSpace.unbounded_univ ℝ ℂ
    (union_compl_self B ▸ h.union hBb)
  have hBout : ∀ C ∈ 𝒞, B ⊆ Jordan.outside C := fun C hC x hx => by
    have hsubC : B ⊆ Cᶜ := fun y hy hyC => (hfB y hy).ne (hsub C hC hyC).symm
    exact ⟨hsubC hx, fun hb => hBnb (hb.subset (hBpre.subset_connectedComponentIn hx hsubC))⟩
  obtain ⟨x, hx⟩ := hKne
  obtain ⟨y, hy⟩ : B.Nonempty := nonempty_iff_ne_empty.2 fun h => hBnb (by
    rw [h]; exact Bornology.isBounded_empty)
  obtain ⟨C, hC, hxC⟩ : ∃ C ∈ 𝒞, x ∈ Jordan.inside C := by
    by_contra! hno
    have hout : ∀ C ∈ 𝒞, x ∈ Jordan.outside C := fun C hC =>
      (Jordan.mem_inside_or_mem_outside fun h => (hfK x hx).ne (hsub C hC h)).resolve_left
        (hno C hC)
    have hmem := mem_connectedComponentIn_compl_sUnion hfin hdisj hcpt
      fun C hC => ⟨hout C hC, hBout C hC hy⟩
    rw [hU] at hmem
    obtain ⟨z, hz, hzε⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hmem⟩)) hmem
      hf.continuous.continuousOn ⟨(hfK x hx).le, (hfB y hy).le⟩
    exact connectedComponentIn_subset _ _ hz hzε
  obtain ⟨⟨γ, hγ, hγi, rfl⟩, hsm⟩ := h𝒞 C hC
  refine ⟨γ, hγ, hγi, hsm, fun p hp => hsub _ hC hp, fun z hz => ?_, hBout _ hC⟩
  exact Jordan.connectedComponentIn_subset_inside hxC (hK.subset_connectedComponentIn hx
    (fun w hw hwC => (hfK w hw).ne (hsub _ hC hwC)) hz)

/-- A smooth Jordan curve is carried onto the unit circle by a motion. -/
private theorem exists_motion_onto_circle {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) :
    ∃ Θ Θ' : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily univ Θ ∧
      Manifold.IsSupportedFamily univ Θ' ∧ (∀ x, Θ' 1 (Θ 1 x) = x ∧ Θ 1 (Θ' 1 x) = x) ∧
      (∀ y ∈ Jordan.inside (range γ), ‖Θ 1 y‖ < 1) ∧
      (∀ y, ‖Θ 1 y‖ = 1 ↔ y ∈ range γ) ∧
      ∀ y ∈ Jordan.outside (range γ), 1 < ‖Θ 1 y‖ := by
  obtain ⟨β, O, hβ, hO, hDO, hβi, hβd, hβs, hβb, hβc⟩ :=
    PlaneCurve.exists_smoothDisc hγ hinj hsm
  have hbij : ∀ z ∈ O, Bijective (fderiv ℝ β z) := fun z hz =>
    ⟨hβd z hz, LinearMap.injective_iff_surjective (f := (fderiv ℝ β z).toLinearMap).1 (hβd z hz)⟩
  -- a positively oriented parametrisation of the disc
  obtain ⟨ψ, W, hψ, hW, hDW, hψi, hψd, hdet, hψs, hψb⟩ :
      ∃ (ψ : ℂ → ℂ) (W : Set ℂ), ContDiff ℝ ∞ ψ ∧ IsOpen W ∧ closedBall 0 1 ⊆ W ∧ InjOn ψ W ∧
        (∀ z ∈ W, Bijective (fderiv ℝ ψ z)) ∧ 0 < (fderiv ℝ ψ 0).det ∧
        ψ '' sphere 0 1 = range γ ∧ ψ '' ball 0 1 = Jordan.inside (range γ) := by
    have h0 : (0 : ℂ) ∈ O := hDO (mem_closedBall_self zero_le_one)
    have hne : (fderiv ℝ β 0).det ≠ 0 :=
      (LinearEquiv.isUnit_det'
        (LinearEquiv.ofBijective (fderiv ℝ β 0).toLinearMap (hbij 0 h0))).ne_zero
    rcases hne.lt_or_gt with hlt | hgt
    · set σ := Complex.conjCLE
      have hσn : ∀ z, ‖σ z‖ = ‖z‖ := fun z => Complex.norm_conj z
      have hσσ : ∀ z, σ (σ z) = z := fun z => Complex.conj_conj z
      have hd : ∀ z, fderiv ℝ (β ∘ σ) z = (fderiv ℝ β (σ z)).comp (σ : ℂ →L[ℝ] ℂ) := fun z =>
        ((hβ.differentiable (by simp) _).hasFDerivAt.comp z σ.hasFDerivAt).fderiv
      refine ⟨β ∘ σ, σ ⁻¹' O, hβ.comp σ.contDiff, hO.preimage σ.continuous, fun z hz => hDO ?_,
        fun a ha b hb e => σ.injective (hβi ha hb e), fun z hz => ?_, ?_, ?_, ?_⟩
      · rwa [mem_closedBall_zero_iff, hσn, ← mem_closedBall_zero_iff]
      · rw [hd, ContinuousLinearMap.coe_comp]
        exact (hbij _ hz).comp σ.bijective
      · rw [hd, map_zero]
        show 0 < LinearMap.det ((fderiv ℝ β 0).toLinearMap ∘ₗ Complex.conjAe.toLinearMap)
        rw [LinearMap.det_comp, Complex.det_conjAe]
        simp only [mul_neg, mul_one]
        exact neg_pos.2 hlt
      · rw [image_comp, show σ '' sphere 0 1 = sphere 0 1 from ?_, hβs]
        ext z
        exact ⟨fun ⟨w, hw, e⟩ => by rw [← e]; simpa [hσn] using hw,
          fun hz => ⟨σ z, by simpa [hσn] using hz, hσσ z⟩⟩
      · rw [image_comp, show σ '' ball 0 1 = ball 0 1 from ?_, hβb]
        ext z
        exact ⟨fun ⟨w, hw, e⟩ => by rw [← e]; simpa [hσn] using hw,
          fun hz => ⟨σ z, by simpa [hσn] using hz, hσσ z⟩⟩
    · exact ⟨β, O, hβ, hO, hDO, hβi, hbij, hgt, hβs, hβb⟩
  obtain ⟨Φ, hΦ, hag⟩ := Manifold.exists_supportedFamily_eqOn_ball hW hDW hψ.contDiffOn hψi hψd hdet
  obtain ⟨Θ, hΘ, hinv⟩ := hΦ.exists_inverse
  have heq : ∀ {z}, ‖z‖ ≤ 1 → Φ 1 z = ψ z := fun hz =>
    hag.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 hz)
  have hcirc : ∀ y, ‖Θ 1 y‖ = 1 ↔ y ∈ range γ := fun y => by
    constructor
    · intro h
      rw [← (hinv 1 y).2, heq h.le, ← hψs]
      exact mem_image_of_mem ψ (mem_sphere_zero_iff_norm.2 h)
    · rw [← hψs]
      rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [← heq hz.le, (hinv 1 z).1, hz]
  refine ⟨Θ, Φ, hΘ, hΦ, fun x => ⟨(hinv 1 x).2, (hinv 1 x).1⟩, fun y hy => ?_, hcirc,
    fun y hy => not_le.1 fun h => ?_⟩
  · rw [← hψb] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_ball_zero_iff] at hz
    rwa [← heq hz.le, (hinv 1 z).1]
  · rcases h.eq_or_lt with h | h
    · exact hy.1 ((hcirc y).1 h)
    · refine (Jordan.disjoint_inside_outside _).le_bot ⟨?_, hy⟩
      rw [← hψb, ← (hinv 1 y).2, heq h.le]
      exact mem_image_of_mem ψ (mem_ball_zero_iff.2 h)

/-- Where a curve crosses a regular level transversally, a motion that takes a circle of the
level to the unit circle makes it cross that circle transversally. -/
private theorem deriv_sq_norm_ne_zero {Θ Θ' : ℝ → ℂ → ℂ} (hΘ : ContDiff ℝ ∞ (Θ 1))
    (hΘ' : ContDiff ℝ ∞ (Θ' 1)) (hinv : ∀ x, Θ' 1 (Θ 1 x) = x) {f : ℂ → ℝ} {ε : ℝ}
    (hf : ContDiff ℝ ∞ f) (hlev : ∀ z, ‖z‖ = 1 → f (Θ' 1 z) = ε) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) {τ : ℝ} (hτ : ‖Θ 1 (γ τ)‖ = 1) (hne : deriv (f ∘ γ) τ ≠ 0) :
    deriv (fun σ => ‖Θ 1 (γ σ)‖ ^ 2) τ ≠ 0 := by
  set u := Θ 1 (γ τ)
  have hγd := (hγ.differentiable (by simp) τ).hasDerivAt
  have hfd := (hf.differentiable (by simp) (γ τ)).hasFDerivAt
  have hΘd := (hΘ.differentiable (by simp) (γ τ)).hasFDerivAt
  have hΘ'd := (hΘ'.differentiable (by simp) u).hasFDerivAt
  set w := fderiv ℝ (Θ 1) (γ τ) (deriv γ τ)
  have hw : HasDerivAt (fun σ => Θ 1 (γ σ)) w τ := hΘd.comp_hasDerivAt τ hγd
  rw [hw.norm_sq.deriv]
  intro h0
  -- the velocity is then tangent to the unit circle
  set k := (w * (starRingEnd ℂ) u).im
  have hwk : w = k • (Complex.I * u) := by
    have hre : (w * (starRingEnd ℂ) u).re = 0 := by
      have h := (mul_eq_zero.1 h0).resolve_left two_ne_zero
      rwa [Complex.inner] at h
    have huu : (starRingEnd ℂ) u * u = 1 := by
      rw [Complex.conj_mul', hτ]; norm_num
    calc w = w * (starRingEnd ℂ) u * u := by rw [mul_assoc, huu, mul_one]
      _ = ((k : ℂ) * Complex.I) * u := by
        congr 1
        exact Complex.ext (by simp [hre]) (by simp [k])
      _ = k • (Complex.I * u) := by rw [Complex.real_smul, mul_assoc]
  have hcurve : HasDerivAt (fun σ : ℝ => Complex.exp (σ * Complex.I) * u) (Complex.I * u) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const u)
  have hfΘ' : HasFDerivAt (fun z => f (Θ' 1 z))
      ((fderiv ℝ f (γ τ)).comp (fderiv ℝ (Θ' 1) u)) u := by
    have h : HasFDerivAt f (fderiv ℝ f (γ τ)) (Θ' 1 u) := by rwa [hinv]
    exact h.comp u hΘ'd
  have hzero : fderiv ℝ f (γ τ) (fderiv ℝ (Θ' 1) u (Complex.I * u)) = 0 := by
    have h : HasFDerivAt (fun z => f (Θ' 1 z)) ((fderiv ℝ f (γ τ)).comp (fderiv ℝ (Θ' 1) u))
        (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * u) := by simpa using hfΘ'
    have h2 : HasDerivAt (fun σ : ℝ => f (Θ' 1 (Complex.exp (σ * Complex.I) * u)))
        (fderiv ℝ f (γ τ) (fderiv ℝ (Θ' 1) u (Complex.I * u))) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun z => f (Θ' 1 z))
        (l' := (fderiv ℝ f (γ τ)).comp (fderiv ℝ (Θ' 1) u)) (0 : ℝ) h hcurve
    refine h2.unique ((hasDerivAt_const (0 : ℝ) ε).congr_of_eventuallyEq
      (Eventually.of_forall fun σ => hlev _ ?_))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hτ]
  refine hne ?_
  have hback : deriv γ τ = fderiv ℝ (Θ' 1) u w := by
    refine hγd.unique ?_
    exact (hΘ'd.comp_hasDerivAt τ hw).congr_of_eventuallyEq
      (Eventually.of_forall fun σ => (hinv (γ σ)).symm)
  rw [(hfd.comp_hasDerivAt τ hγd).deriv, hback, hwk, map_smul, map_smul, hzero, smul_zero]

/-- **A circle crossed once.**  A motion takes a compact connected set into the unit disc and a
connected set about infinity off it, and makes finitely many smooth arcs that lead from the first
to the second and meet only there cross each circle of radius near one once. -/
theorem exists_motion_crossed_once {ι : Type} [Finite ι] {K B : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected K) (hB : IsClosed B) (hBpre : IsPreconnected B)
    (hBb : Bornology.IsBounded Bᶜ) (hKB : Disjoint K B) {q γ : ι → ℝ → ℂ} {v : ι → ℝ → ℝ}
    (hq : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, q i s = γ i (v i s)) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hγ' : ∀ i τ, deriv (γ i) τ ≠ 0) (hv : ∀ i, ContinuousOn (v i) (Icc 0 1))
    (hvi : ∀ i, InjOn (v i) (Icc 0 1)) (h0 : ∀ i, q i 0 ∈ K) (h1 : ∀ i, q i 1 ∈ B)
    (hout : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, q i s ∉ K)
    (hdis : ∀ i j, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, q i s = q j t →
      i = j ∧ s = t ∨ q i s ∈ B) :
    ∃ (Θ : ℝ → ℂ → ℂ) (η : ℝ), 0 < η ∧ η < 1 ∧ Manifold.IsSupportedFamily univ Θ ∧
      (∀ x ∈ K, ‖Θ 1 x‖ ≤ 1 - η) ∧ (∀ x ∈ B, 1 + η < ‖Θ 1 x‖) ∧
      ∀ r ∈ Ioo (1 - η) (1 + η), ∀ i s t, 0 ≤ s → s ≤ t → t ≤ 1 → ‖Θ 1 (q i t)‖ ≤ r →
        ‖Θ 1 (q i s)‖ ≤ r := by
  obtain ⟨f, ε, hf, hfK, hfB, hreg, hcross⟩ :=
    exists_separatingFunction hK hB hKB hq hγ hγ' hv hvi h0 hout hdis
  obtain ⟨δ, hδ, hδi, hsm, hlev, hin, hoff⟩ :=
    exists_circle_between hKc.isPreconnected hKc.nonempty hBpre hBb hf hfK hfB hreg
  obtain ⟨Θ, Θ', hΘ, hΘ', hinv, hinΘ, hcirc, houtΘ⟩ := exists_motion_onto_circle hδ hδi hsm
  have hΘc : Continuous (Θ 1) := (hΘ.contDiff 1).continuous
  have hN : Continuous fun y => ‖Θ 1 y‖ := continuous_norm.comp hΘc
  -- the arcs
  have harc : ∀ i, ∀ᶠ r in 𝓝 (1 : ℝ), ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      ‖Θ 1 (q i t)‖ ≤ r → ‖Θ 1 (q i s)‖ ≤ r := by
    intro i
    set φ := fun s => ‖Θ 1 (q i s)‖
    have hqc : ContinuousOn (q i) (Icc 0 1) :=
      ((hγ i).continuous.comp_continuousOn (hv i)).congr (hq i)
    have hφ : ContinuousOn φ (Icc 0 1) := hN.comp_continuousOn hqc
    have hφ0 : φ 0 < 1 := hinΘ _ (hin (h0 i))
    have hφ1 : 1 < φ 1 := houtΘ _ (hoff (h1 i))
    obtain ⟨c, hc⟩ := hcross i
    have honly : ∀ s ∈ Icc (0 : ℝ) 1, φ s = 1 → s = c := fun s hs he =>
      (hc s hs (hlev _ ((hcirc _).1 he))).1
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc zero_le_one hφ ⟨hφ0.le, hφ1.le⟩
    obtain rfl := honly s hs hse
    have hs0 : 0 < s := hs.1.lt_of_ne fun e => hφ0.ne (e ▸ hse)
    have hs1 : s < 1 := hs.2.lt_of_ne fun e => hφ1.ne' (e ▸ hse)
    set Q := fun σ => ‖Θ 1 (γ i σ)‖ ^ 2
    have hQc : ContDiff ℝ ∞ Q := ((hΘ.contDiff 1).comp (hγ i)).norm_sq ℝ
    have hQne : deriv Q (v i s) ≠ 0 :=
      deriv_sq_norm_ne_zero (hΘ.contDiff 1) (hΘ'.contDiff 1) (fun x => (hinv x).1) hf
        (fun z hz => hlev _ ((hcirc _).1 (by rwa [(hinv z).2]))) (hγ i)
        (by rw [← hq i s hs]; exact hse) (hc s hs (hlev _ ((hcirc _).1 hse))).2
    obtain ⟨J, hJ, hJi⟩ : ∃ J ∈ 𝓝 (v i s), InjOn Q J := by
      have hd := (hQc.contDiffAt (x := v i s)).hasStrictDerivAt (by simp)
      have he := hd.hasStrictFDerivAt_equiv hQne
      exact ⟨_, (he.toOpenPartialHomeomorph Q).open_source.mem_nhds
        he.mem_toOpenPartialHomeomorph_source, (he.toOpenPartialHomeomorph Q).injOn⟩
    have hIn : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs0 hs1
    obtain ⟨θ, hθ, hθsub⟩ := Metric.mem_nhds_iff.1
      (inter_mem hIn ((hv i).continuousAt hIn |>.preimage_mem_nhds hJ))
    have hwin : Icc (s - θ / 2) (s + θ / 2) ⊆ Icc 0 1 ∩ v i ⁻¹' J := fun t ht => hθsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    have ha := (hwin ⟨le_rfl, by linarith⟩).1
    have hb := (hwin ⟨by linarith, le_rfl⟩).1
    refine exists_downward_levels hφ (a := s - θ / 2) (b := s + θ / 2) (c := s) (by linarith)
      (by linarith) ha.1 hb.2 hφ0 hφ1 honly fun t ht t' ht' e => hvi i (hwin ht).1 (hwin ht').1
        (hJi (hwin ht).2 (hwin ht').2 ?_)
    show ‖Θ 1 (γ i (v i t))‖ ^ 2 = ‖Θ 1 (γ i (v i t'))‖ ^ 2
    rw [← hq i t (hwin ht).1, ← hq i t' (hwin ht').1]
    exact congrArg (· ^ 2) e
  have hKr : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ x ∈ K, ‖Θ 1 x‖ ≤ r := by
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hKc.nonempty hN.continuousOn
    exact (eventually_gt_nhds (hinΘ x (hin hx))).mono
      fun r (hr : _ < r) y hy => (hmax hy).trans hr.le
  have hBr : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ x ∈ B, r < ‖Θ 1 x‖ := by
    have hcl : IsClosed (Θ 1 '' B) := by
      rw [image_eq_preimage_of_inverse (g := Θ' 1) (fun x => (hinv x).1) fun x => (hinv x).2]
      exact hB.preimage (hΘ'.contDiff 1).continuous
    have hd : Disjoint (closedBall (0 : ℂ) 1) (Θ 1 '' B) := disjoint_left.2 fun z hz ⟨x, hx, e⟩ =>
      (houtΘ x (hoff hx)).not_ge (by rw [e]; exact mem_closedBall_zero_iff.1 hz)
    obtain ⟨θ, hθ, hsep⟩ := hd.exists_cthickenings (isCompact_closedBall 0 1) hcl
    refine (eventually_lt_nhds (lt_add_of_pos_right 1 hθ)).mono fun r (hr : r < 1 + θ) x hx =>
      not_le.1 fun h => disjoint_left.1 hsep ?_ (self_subset_cthickening _ ⟨x, hx, rfl⟩)
    rw [cthickening_closedBall hθ.le zero_le_one, mem_closedBall_zero_iff]
    linarith
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1 ((eventually_all.2 harc).and (hKr.and hBr))
  set η' := min (η / 2) (1 / 2)
  have hη' : 0 < η' := lt_min (by positivity) (by norm_num)
  have hle : ∀ r, |r - 1| ≤ η' → dist r 1 < η := fun r hr => by
    rw [Real.dist_eq]
    linarith [min_le_left (η / 2) (1 / 2 : ℝ)]
  refine ⟨Θ, η', hη', by linarith [min_le_right (η / 2) (1 / 2 : ℝ)], hΘ,
    fun x hx => (hall (hle (1 - η') (by rw [abs_le]; constructor <;> linarith))).2.1 x hx,
    fun x hx => (hall (hle (1 + η') (by rw [abs_le]; constructor <;> linarith))).2.2 x hx,
    fun r hr i => (hall (hle r (by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]))).1 i⟩

/-- Of two points on either side of a parameter neither is the other. -/
private theorem eq_of_lineMap_eq {σ s t : ℝ} {b b' : Bool} (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : 0 < s)
    (ht : 0 < t) (hb : σ ≠ if b then 1 else 0) (hb' : σ ≠ if b' then 1 else 0)
    (h : AffineMap.lineMap σ (if b then (1 : ℝ) else 0) s =
      AffineMap.lineMap σ (if b' then (1 : ℝ) else 0) t) : b = b' := by
  obtain ⟨h₁, h₂⟩ := hσ
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true,
    AffineMap.lineMap_apply_ring'] at hb hb' h ⊢
  · nlinarith [mul_pos hs (h₁.lt_of_ne hb.symm), mul_nonneg ht.le (sub_nonneg.2 h₂)]
  · nlinarith [mul_pos hs (sub_pos.2 (h₂.lt_of_ne hb)), mul_nonneg ht.le h₁]

/-- A segment meets a set in a connected piece if from one of its points in the set towards
either end the set is left once at most. -/
private theorem isPreconnected_segment_inter {a b : ℝ × ℝ} {σ : ℝ} {S : Set (ℝ × ℝ)}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hS : AffineMap.lineMap a b σ ∈ S)
    (hdown : ∀ (e : Bool) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
      AffineMap.lineMap a b (AffineMap.lineMap σ (if e then (1 : ℝ) else 0) t) ∈ S →
      AffineMap.lineMap a b (AffineMap.lineMap σ (if e then (1 : ℝ) else 0) s) ∈ S) :
    IsPreconnected (segment ℝ a b ∩ S) := by
  have hend : ∀ e : Bool, (if e then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun e => by
    cases e <;> simp
  set f := fun (e : Bool) (s : ℝ) =>
    AffineMap.lineMap a b (AffineMap.lineMap σ (if e then (1 : ℝ) else 0) s)
  set P := fun e => f e '' {s | s ∈ Icc (0 : ℝ) 1 ∧ f e s ∈ S}
  have hP : ∀ e, IsPreconnected (P e) := fun e => by
    refine ((ordConnected_iff.2 fun s hs t ht _ u hu => ?_ :
      OrdConnected _).isPreconnected).image _
        (AffineMap.lineMap_continuous.comp AffineMap.lineMap_continuous).continuousOn
    exact ⟨⟨hs.1.1.trans hu.1, hu.2.trans ht.1.2⟩,
      hdown e u t (hs.1.1.trans hu.1) hu.2 ht.1.2 ht.2⟩
  have h0 : ∀ e, AffineMap.lineMap a b σ ∈ P e := fun e =>
    ⟨0, ⟨left_mem_Icc.2 zero_le_one, by simpa [f] using hS⟩, by simp [f]⟩
  convert (hP false).union _ (h0 false) (h0 true) (hP true) using 1
  rw [segment_eq_image_lineMap]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨τ, hτ, rfl⟩, hτS⟩
    have hcover : τ ∈ segment ℝ σ (0 : ℝ) ∪ segment ℝ σ 1 := by
      simp only [segment_eq_uIcc]
      rcases le_total τ σ with h' | h'
      · exact Or.inl (Icc_subset_uIcc' ⟨hτ.1, h'⟩)
      · exact Or.inr (Icc_subset_uIcc ⟨h', hτ.2⟩)
    rw [segment_eq_image_lineMap, segment_eq_image_lineMap] at hcover
    rcases hcover with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    exacts [Or.inl ⟨s, ⟨hs, hτS⟩, rfl⟩, Or.inr ⟨s, ⟨hs, hτS⟩, rfl⟩]
  · rintro _ (⟨s, ⟨hs, hsS⟩, rfl⟩ | ⟨s, ⟨hs, hsS⟩, rfl⟩)
    exacts [⟨⟨_, (convex_Icc 0 1).lineMap_mem hσ (hend false) hs, rfl⟩, hsS⟩,
      ⟨⟨_, (convex_Icc 0 1).lineMap_mem hσ (hend true) hs, rfl⟩, hsS⟩]

/-- A motion of the plane takes the disc of a move into a round disc, meets of the rest of the
picture only pieces of segments that meet the disc of the move, and makes each of these cross
each rim between two radii once; the components of a given set, each with a point outside the
disc, keep a point outside. -/
theorem exists_rounding_motion {X : DrawnLink} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hU : StrictConvex ℝ U) (hUc : IsCompact U) (hne : (interior U).Nonempty)
    (hfit : FitsDisc X.diagram U m) {I : Set (Fin X.numComponents)}
    (hI : ∀ i ∈ I, ∃ θ, planeProj (X.link i θ) ∉ X.chart '' U) :
    ∃ (c : ℝ × ℝ) (r₀ r₁ : ℝ) (Θ : ℝ → ℝ × ℝ → ℝ × ℝ), 0 ≤ r₀ ∧ r₀ < r₁ ∧
      Manifold.IsSupportedFamily univ Θ ∧
      (∀ x ∈ X.chart '' U, Θ 1 x ∈ Canon.roundDisc c r₀) ∧
      (∀ i p, Placement.IsCrossPoint X.diagram i p → p ∉ U →
        Θ 1 (X.chart p) ∉ Canon.roundDisc c r₁) ∧
      (∀ e, X.diagram.tail e ∉ U → Θ 1 (X.chart (X.diagram.tail e)) ∉ Canon.roundDisc c r₁) ∧
      (∀ e, ∀ q ∈ segment ℝ (X.diagram.tail e) (X.diagram.head e),
        Θ 1 (X.chart q) ∈ Canon.roundDisc c r₁ →
          (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ U).Nonempty) ∧
      (∀ i ∈ I, ∃ θ, Θ 1 (planeProj (X.link i θ)) ∉ Canon.roundDisc c r₁) ∧
      ∀ r ∈ Ioo r₀ r₁, ∀ e, IsPreconnected (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩
        {q | Θ 1 (X.chart q) ∈ Canon.roundDisc c r}) := by
  classical
  set D := X.diagram
  obtain ⟨-, ⟨Pd, hPd⟩, comp, u, hu, -, -, -⟩ := id X.draws
  choose θ hθ using hI
  choose cp hcp using fun i => Placement.exists_crossPoint (D := D) i
  -- what is to stay outside
  set Pts : Set (ℝ × ℝ) := cp '' {i | cp i ∉ U} ∪ D.tail '' {e | D.tail e ∉ U} ∪
    (range fun i : I => X.chart.symm (planeProj (X.link i (θ i i.2)))) ∪
    ⋃ e ∈ {e | Disjoint (segment ℝ (D.tail e) (D.head e)) U}, segment ℝ (D.tail e) (D.head e)
  have hPc : IsCompact Pts := by
    refine (((((Set.toFinite _).image _).union ((Set.toFinite _).image _)).union
      (finite_range _)).isCompact).union ?_
    refine (Set.toFinite _).isCompact_biUnion fun e _ => ?_
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hPU : Disjoint U Pts := by
    simp only [Pts, disjoint_union_right, disjoint_iUnion_right]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun e he => he.symm⟩
    · exact disjoint_right.2 fun x ⟨i, hi, e⟩ => e ▸ hi
    · exact disjoint_right.2 fun x ⟨i, hi, e⟩ => e ▸ hi
    · exact disjoint_right.2 fun x ⟨i, e⟩ hx =>
        hθ i i.2 ⟨x, hx, e ▸ X.chart.apply_symm_apply _⟩
  obtain ⟨ρ, hρ, hthick⟩ :=
    hUc.exists_thickening_subset_open hPc.isClosed.isOpen_compl hPU.subset_compl_right
  set V := Metric.thickening ρ U
  have hUV : U ⊆ V := Metric.self_subset_thickening hρ U
  have hVb : Bornology.IsBounded V := hUc.isBounded.thickening
  have hUne : U.Nonempty := hne.mono interior_subset
  set E := Complex.equivRealProdCLM
  set h : (ℝ × ℝ) ≃ₜ ℂ := X.chart.trans E.symm.toHomeomorph
  -- a segment off the inner disc touches it once
  have huniq : ∀ e, ¬InDisc D U e → ∀ x ∈ segment ℝ (D.tail e) (D.head e), ∀ y ∈
      segment ℝ (D.tail e) (D.head e), x ∈ U → y ∈ U → x = y := by
    intro e he x hx y hy hxU hyU
    by_contra hne'
    obtain ⟨z, hz⟩ : (openSegment ℝ x y).Nonempty :=
      ⟨(2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.1 ((hfit.2.1 e).resolve_left he) z
      ⟨(convex_segment _ _).segment_subset hx hy (openSegment_subset_segment ℝ _ _ hz),
        hU.openSegment_subset hxU hyU hne' hz⟩
  -- parameters of the touching points
  let M : Fin D.numEdges → Prop := fun e =>
    ¬InDisc D U e ∧ (segment ℝ (D.tail e) (D.head e) ∩ U).Nonempty
  have hex : ∀ e, ∃ s, M e → s ∈ Icc (0 : ℝ) 1 ∧
      AffineMap.lineMap (D.tail e) (D.head e) s ∈ U := fun e => by
    by_cases hM : M e
    · obtain ⟨x, hx, hxU⟩ := hM.2
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨s, fun _ => ⟨hs, hxU⟩⟩
    · exact ⟨0, fun h => absurd h hM⟩
  choose sz hsz using hex
  let endAt : Bool → ℝ := fun b => if b then 1 else 0
  let par : Fin D.numEdges × Bool → ℝ → ℝ := fun p => AffineMap.lineMap (sz p.1) (endAt p.2)
  let pt : Fin D.numEdges × Bool → ℝ → ℝ × ℝ := fun p s =>
    AffineMap.lineMap (D.tail p.1) (D.head p.1) (par p s)
  have hend : ∀ b, endAt b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endAt]
  let ι := {p : Fin D.numEdges × Bool //
    M p.1 ∧ AffineMap.lineMap (D.tail p.1) (D.head p.1) (endAt p.2) ∉ U}
  have hparI : ∀ p, M p.1 → ∀ s ∈ Icc (0 : ℝ) 1, par p s ∈ Icc (0 : ℝ) 1 := fun p hp s hs =>
    (convex_Icc 0 1).lineMap_mem (hsz p.1 hp).1 (hend p.2) hs
  have hptseg : ∀ p, M p.1 → ∀ s ∈ Icc (0 : ℝ) 1,
      pt p s ∈ segment ℝ (D.tail p.1) (D.head p.1) := fun p hp s hs => by
    rw [segment_eq_image_lineMap]; exact ⟨_, hparI p hp s hs, rfl⟩
  have hpt0 : ∀ p, M p.1 → pt p 0 ∈ U := fun p hp => by
    simpa [pt, par] using (hsz p.1 hp).2
  have hne_end : ∀ i : ι, sz i.1.1 ≠ endAt i.1.2 := fun i e => i.2.2 (e ▸ (hsz _ i.2.1).2)
  have hparinj : ∀ i : ι, Injective (par i.1) := fun i => AffineMap.lineMap_injective ℝ (hne_end i)
  have hoff : ∀ i : ι, ∀ s ∈ Ioc (0 : ℝ) 1, pt i.1 s ∉ U := fun i s hs hU' => by
    have e := huniq _ i.2.1.1 _ (hptseg _ i.2.1 s (Ioc_subset_Icc_self hs)) _
      (hptseg _ i.2.1 0 (left_mem_Icc.2 zero_le_one)) hU' (hpt0 _ i.2.1)
    exact hs.1.ne' (hparinj i (AffineMap.lineMap_injective ℝ (D.tail_ne_head _) e))
  have hPts : ∀ x ∈ Pts, h x ∈ h '' Vᶜ := fun x hx => mem_image_of_mem h fun hV => hthick hV hx
  have hvert : ∀ e, ∀ x ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)), x ∉ U → x ∈ Pts := by
    rintro e x (rfl | rfl) hxU
    · exact Or.inl (Or.inl (Or.inr ⟨e, hxU, rfl⟩))
    · obtain ⟨e', he', -⟩ := D.existsUnique_next e
      exact Or.inl (Or.inl (Or.inr ⟨e', show D.tail e' ∉ U from he' ▸ hxU, he'⟩))
  -- the smooth arcs
  let L2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let γ : ι → ℝ → ℂ := fun i σ => L2 (Pd (comp i.1.1) σ)
  let v : ι → ℝ → ℝ := fun i s => u i.1.1 (par i.1 s)
  have hγv : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, h (pt i.1 s) = γ i (v i s) := fun i s hs => by
    show E.symm (X.chart _) = L2 (Pd _ _)
    rw [← (hu i.1.1).2.2 _ (hparI _ i.2.1 s hs), hPd.1]
    apply Complex.ext <;>
      simp [E, L2, v, planeProj, Diagram.vertProj, Complex.orthonormalBasisOneI_repr_symm_apply]
  have hdis : ∀ i j : ι, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, h (pt i.1 s) = h (pt j.1 t) →
      i = j ∧ s = t ∨ h (pt i.1 s) ∈ h '' Vᶜ := by
    intro i j s hs t ht e
    have ep := h.injective e
    by_cases hij : i.1.1 = j.1.1
    · left
      have hpar : par i.1 s = par j.1 t := by
        refine AffineMap.lineMap_injective ℝ (D.tail_ne_head i.1.1) ?_
        simpa [pt, hij] using ep
      have hi := hne_end i
      have hj := hne_end j
      rw [← hij] at hj
      have hb : i.1.2 = j.1.2 := eq_of_lineMap_eq (hsz _ i.2.1).1 hs.1 ht.1 hi hj
        (by simpa [par, endAt, hij] using hpar)
      have hp : i.1 = j.1 := Prod.ext hij hb
      obtain rfl : i = j := Subtype.ext hp
      exact ⟨rfl, hparinj i hpar⟩
    · refine Or.inr (hPts _ ?_)
      have hx := hoff i s hs
      have hsi := hptseg _ i.2.1 s (Ioc_subset_Icc_self hs)
      have hsj := hptseg _ j.2.1 t (Ioc_subset_Icc_self ht)
      rw [← ep] at hsj
      by_cases hc : ∃ c, D.overEdge c = i.1.1 ∧ D.underEdge c = j.1.1 ∨
          D.overEdge c = j.1.1 ∧ D.underEdge c = i.1.1
      · obtain ⟨c, hc⟩ := hc
        have hcross : Placement.IsCrossPoint D c (pt i.1 s) := by
          rcases hc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
            exact ⟨e₁.symm ▸ by assumption, e₂.symm ▸ by assumption⟩
        have e' := Placement.crossPoint_unique hcross (hcp c).1
        exact Or.inl (Or.inl (Or.inl ⟨c, show cp c ∉ U from e' ▸ hx, e'.symm⟩))
      · push Not at hc
        exact hvert _ _ (D.meet _ _ hij (fun c => ⟨fun h' => hc c |>.1 h'.1 h'.2,
          fun h' => hc c |>.2 h'.1 h'.2⟩) ⟨hsi, hsj⟩).1 hx
  obtain ⟨Φ, η, hη, hη1, hΦ, hΦK, hΦB, hΦq⟩ := exists_motion_crossed_once
    (ι := ι) (K := h '' U) (B := h '' Vᶜ) (q := fun i s => h (pt i.1 s)) (γ := γ) (v := v)
    (hUc.image h.continuous) ((hU.convex.isConnected hUne).image _ h.continuous.continuousOn)
    (h.isClosedMap _ Metric.isOpen_thickening.isClosed_compl)
    ((isPreconnected_compl_of_convex (hU.convex.thickening ρ) hVb (hUne.mono hUV)).image _
      h.continuous.continuousOn)
    (by rw [← image_compl_eq h.bijective, compl_compl]
        exact ((hVb.isCompact_closure).image h.continuous).isBounded.subset
          (image_mono subset_closure))
    ((disjoint_image_iff h.injective).2 (disjoint_compl_right_iff_subset.2 hUV))
    hγv (fun i => L2.contDiff.comp (Pd.contDiff' _))
    (fun i τ h0 => (map_ne_zero_iff L2 L2.injective).2 (Pd.deriv_ne_zero' _ τ)
      ((L2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ
        ((Pd.contDiff' (comp i.1.1)).differentiable (by simp) τ).hasDerivAt).deriv.symm.trans h0))
    (fun i => (hu i.1.1).1.comp AffineMap.lineMap_continuous.continuousOn (hparI _ i.2.1))
    (fun i => (hu i.1.1).2.1.injOn.comp (hparinj i).injOn (hparI _ i.2.1))
    (fun i => mem_image_of_mem h (hpt0 _ i.2.1))
    (fun i => hPts _ (hvert i.1.1 _ (by
      cases hb : i.1.2 <;> simp [pt, par, endAt, hb]) (hoff i 1 ⟨one_pos, le_rfl⟩)))
    (fun i s hs => fun hm => hoff i s hs (h.injective.mem_set_image.1 hm))
    hdis
  -- back to the plane of pairs
  set R : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => E (Φ t (E.symm x))
  have hR : Manifold.IsSupportedFamily univ R := by
    obtain ⟨hs, h0, ⟨Φ', hs', hinv⟩, C, hC, -, hid⟩ := id hΦ
    have hconj : ∀ {F : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (uncurry F) →
        ContDiff ℝ ∞ (uncurry fun (t : ℝ) (x : ℝ × ℝ) => E (F t (E.symm x))) := fun hF =>
      E.contDiff.comp (hF.comp (contDiff_fst.prodMk (E.symm.contDiff.comp contDiff_snd)))
    refine ⟨hconj hs, fun x => by simp [R, h0], ⟨fun t x => E (Φ' t (E.symm x)), hconj hs',
      fun t x => ⟨by simp [R, (hinv t _).1], by simp [R, (hinv t _).2]⟩⟩, E '' C,
      hC.image E.continuous, subset_univ _, fun t x hx => ?_⟩
    simp only [R, hid t (E.symm x) fun h => hx ⟨_, h, E.apply_symm_apply x⟩,
      ContinuousLinearEquiv.apply_symm_apply]
  have hdisc : ∀ x r, 0 ≤ r →
      (R 1 (X.chart x) ∈ Canon.roundDisc (0, 0) r ↔ ‖Φ 1 (h x)‖ ≤ r) := fun x r hr => by
    show ((R 1 (X.chart x)).1 - (0 : ℝ)) ^ 2 + ((R 1 (X.chart x)).2 - (0 : ℝ)) ^ 2 ≤ r ^ 2 ↔ _
    rw [show ((R 1 (X.chart x)).1 - (0 : ℝ)) ^ 2 + ((R 1 (X.chart x)).2 - (0 : ℝ)) ^ 2 =
      ‖Φ 1 (h x)‖ ^ 2 from ?_, sq_le_sq₀ (norm_nonneg _) hr]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [R, E, h, pow_two]
  have hfar : ∀ x ∈ Pts, R 1 (X.chart x) ∉ Canon.roundDisc (0, 0) (1 + η) := fun x hx => by
    rw [hdisc x _ (by linarith)]
    exact (hΦB _ (hPts x hx)).not_ge
  refine ⟨(0, 0), 1 - η, 1 + η, R, by linarith, by linarith, hR, ?_,
    fun i q hq hqU => hfar q (Or.inl (Or.inl (Or.inl ?_))),
    fun e he => hfar _ (Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))), fun e q hq hin => ?_,
    fun i hi => ⟨θ i hi, ?_⟩, fun r hr e => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hdisc x _ (by linarith)]
    exact hΦK _ (mem_image_of_mem h hx)
  · obtain rfl := Placement.crossPoint_unique hq (hcp i).1
    exact ⟨i, hqU, rfl⟩
  · by_contra hempty
    exact hfar q (Or.inr (mem_biUnion (show e ∈ {e | Disjoint _ U} from
      disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hempty)) hq)) hin
  · have h' := hfar _ (Or.inl (Or.inr ⟨⟨i, hi⟩, rfl⟩))
    rwa [X.chart.apply_symm_apply] at h'
  -- how a segment meets the disc of radius `r`
  have hrpos : 0 ≤ r := by linarith [hr.1]
  set S : Set (ℝ × ℝ) := {q | R 1 (X.chart q) ∈ Canon.roundDisc (0, 0) r}
  have hUS : U ⊆ S := fun x hx => (hdisc x r hrpos).2
    ((hΦK _ (mem_image_of_mem h hx)).trans hr.1.le)
  by_cases hin : InDisc D U e
  · rw [inter_eq_left.2 ((hU.convex.segment_subset hin.1 hin.2).trans hUS)]
    exact (convex_segment _ _).isPreconnected
  by_cases hmeet : (segment ℝ (D.tail e) (D.head e) ∩ U).Nonempty
  swap
  · refine (eq_empty_of_forall_notMem ?_ : segment ℝ _ _ ∩ S = ∅) ▸ isPreconnected_empty
    rintro x ⟨hx, hxS⟩
    refine hfar x (Or.inr (mem_biUnion (show e ∈ {e | Disjoint _ U} from
      disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet)) hx)) ?_
    rw [hdisc x _ (by linarith)]
    exact ((hdisc x r hrpos).1 hxS).trans hr.2.le
  have hM : M e := ⟨hin, hmeet⟩
  refine isPreconnected_segment_inter (hsz e hM).1 (hUS (hsz e hM).2) fun b a t ha hat ht hS => ?_
  by_cases hw : AffineMap.lineMap (D.tail e) (D.head e) (endAt b) ∈ U
  · have hmem : ∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (D.tail e) (D.head e) σ ∈ segment ℝ (D.tail e) (D.head e) := fun hσ =>
      segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hσ
    have hs : sz e = endAt b := AffineMap.lineMap_injective ℝ (D.tail_ne_head e)
      (huniq e hin _ (hmem (hsz e hM).1) _ (hmem (hend b)) (hsz e hM).2 hw)
    simp only [endAt] at hs
    rw [← hs, AffineMap.lineMap_same_apply]
    exact hUS (hsz e hM).2
  · exact (hdisc _ r hrpos).2 (hΦq r hr ⟨(e, b), hM, hw⟩ a t ha hat ht ((hdisc _ r hrpos).1 hS))

end FloerLinks.EventValues

end
