/-
Checked runs of polygons inside an open set of space.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RealisationHomotopy
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Runs inside an open set

If the polygons and the triangles of a checked run lie in an open set of space, the links near the
first polygon are joined to the links near the last one by links in the open set.

## Main definitions

* `FarFloer.HaydenSundberg.IsotopicWithin U L L'`: an isotopy through links in `U`.
* `FarFloer.HaydenSundberg.IsRoundedWithin U P L`: the links near a realisation of `P` are joined
  to `L` in `U`.
* `FarFloer.HaydenSundberg.runSafe`: the triangles of a run pass a test.

## Main results

* `FarFloer.HaydenSundberg.IsRoundedWithin.of_run`: checked runs in `U` keep the class.
-/

open scoped Manifold ContDiff
open Set Knot Knot.PolygonChain PolyLink

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {U : Set E3} {L L' L'' : Link 𝓘(ℝ, E3) E3 n}

/-- The links are joined by an isotopy through links in `U`. -/
def IsotopicWithin (U : Set E3) (L L' : Link 𝓘(ℝ, E3) E3 n) : Prop :=
  ∃ F : ℝ → Link 𝓘(ℝ, E3) E3 n, Link.IsSmoothFamily F ∧ F 0 = L ∧ F 1 = L' ∧
    ∀ u i t, F u i t ∈ U

namespace IsotopicWithin

theorem isotopicB (h : IsotopicWithin U L L') : L.IsotopicB L' := by
  obtain ⟨F, hF, h0, h1, -⟩ := h
  exact ⟨F, hF, h0, h1⟩

theorem symm (h : IsotopicWithin U L L') : IsotopicWithin U L' L := by
  obtain ⟨F, hF, h0, h1, hU⟩ := h
  exact ⟨fun u => F (1 - u), hF.comp (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id),
    by simpa using h1, by simpa using h0, fun u => hU _⟩

theorem trans (h : IsotopicWithin U L L') (h' : IsotopicWithin U L' L'') :
    IsotopicWithin U L L'' := by
  obtain ⟨F, hF, hF0, hF1, hFU⟩ := h
  obtain ⟨G, hG, hG0, hG1, hGU⟩ := h'
  refine ⟨fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
      else G (Real.smoothTransition (3 * u - 2)),
    (hF.comp (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).glue
      (hG.comp (φ := fun u => Real.smoothTransition (3 * u - 2))
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))
      (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num) ?_, ?_, ?_, fun u => ?_⟩
  · intro u hu hu'
    show F (Real.smoothTransition (3 * u)) = G (Real.smoothTransition (3 * u - 2))
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), hF1, hG0]
  · simp [hF0]
  · dsimp only
    rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num), hG1]
  · dsimp only
    split_ifs
    exacts [hFU _, hGU _]

/-- Links in `U` joined by segments in `U` through links. -/
theorem of_segment (hderiv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t,
      (1 - a) • deriv (L i) t + a • deriv (L' i) t ≠ 0)
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • L i s + a • L' i s = (1 - a) • L j t + a • L' j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hU : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, (1 - a) • L i t + a • L' i t ∈ U) :
    IsotopicWithin U L L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => Link.ofContDiff
    (fun i t => (1 - Real.smoothTransition u) • L i t + Real.smoothTransition u • L' i t)
    (fun i => ((L.contDiff i).const_smul _).add ((L'.contDiff i).const_smul _))
    (fun i t => by
      show (1 - _) • L i (t + 2 * Real.pi) + _ • L' i (t + 2 * Real.pi) = _
      rw [L.periodic i t, L'.periodic i t])
    (fun i t => by rw [Link.deriv_segment]; exact hderiv _ (hφ u) i t)
    (fun i j s t h => hinj _ (hφ u) i j s t h), fun i => ?_, ?_, ?_, fun u i t => hU _ (hφ u) i t⟩
  · refine Link.contMDiff_prod_of_contDiff ?_
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hu).smul ((L.contDiff i).comp contDiff_snd)).add
      (hu.smul ((L'.contDiff i).comp contDiff_snd))
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]

/-- A link in `U` and a reparametrisation of it. -/
theorem reparam (hL : ∀ i t, L i t ∈ U) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    IsotopicWithin U L (L.reparam φ hφ hpos hper) := by
  let ψ : ℝ → Fin n → ℝ → ℝ := fun u i t =>
    (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t
  have hψ : ∀ u i, ContDiff ℝ ∞ (ψ u i) := fun u i =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))
  have hψpos : ∀ u i t, 0 < deriv (ψ u i) t := fun u i t => by
    have hd : HasDerivAt (ψ u i)
        ((1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * deriv (φ i) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        ((((hφ i).differentiable (by simp)).differentiableAt).hasDerivAt.const_mul _)
    rw [hd.deriv]
    rcases (Real.smoothTransition.le_one u).lt_or_eq with h | h
    · nlinarith [mul_nonneg (Real.smoothTransition.nonneg u) (hpos i t).le]
    · rw [h]
      linarith [hpos i t]
  refine ⟨fun u => L.reparam (ψ u) (hψ u) (hψpos u) fun i t => ?_, fun i => ?_, ?_, ?_,
    fun u i t => hL i _⟩
  · simp only [ψ, hper]
    ring
  · have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact Link.contMDiff_prod_of_contDiff ((L.contDiff i).comp
      (((contDiff_const.sub hst).mul contDiff_snd).add (hst.mul ((hφ i).comp contDiff_snd))))
  · ext i t
    simp [ψ, Real.smoothTransition.zero]
  · ext i t
    simp [ψ, Real.smoothTransition.one]

end IsotopicWithin

/-- The links near the paths `p` are joined to `L` in `U`. -/
def NearWithin (U : Set E3) (p : Fin n → ℝ → E3) (L : Link 𝓘(ℝ, E3) E3 n) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ L' : Link 𝓘(ℝ, E3) E3 n, IsNear p ρ ε L' → IsotopicWithin U L' L

/-- The link `L` is joined in `U` to the links near some realisation of the polygonal link. -/
def IsRoundedWithin (U : Set E3) (P : PolyLink n) (L : Link 𝓘(ℝ, E3) E3 n) : Prop :=
  ∃ B γ q, Realises P B γ q ∧ NearWithin U q L

/-- There is room round a compact family of closed curves in an open set. -/
theorem exists_room {K : Type*} [TopologicalSpace K] [CompactSpace K] (hU : IsOpen U)
    {f : K → Fin n → ℝ → E3} (hc : ∀ i, Continuous fun x : K × ℝ => f x.1 i x.2)
    (hper : ∀ a i, Function.Periodic (f a i) (2 * Real.pi)) (hf : ∀ a i t, f a i t ∈ U) :
    ∃ ε, 0 < ε ∧ ∀ a i t y, ‖y - f a i t‖ ≤ ε → y ∈ U := by
  have hK : IsCompact (⋃ i, (fun x : K × ℝ => f x.1 i x.2) '' (univ ×ˢ Icc 0 (2 * Real.pi))) :=
    isCompact_iUnion fun i => (isCompact_univ.prod isCompact_Icc).image (hc i)
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU
    (iUnion_subset fun i => image_subset_iff.2 fun x _ => hf x.1 i x.2)
  refine ⟨ε, hε, fun a i t y hy => hsub ?_⟩
  refine Metric.mem_cthickening_of_dist_le y (f a i t) ε _
    (mem_iUnion.2 ⟨i, (a, toIcoMod Real.two_pi_pos 0 t), ⟨mem_univ _, ?_⟩, ?_⟩)
    (by rwa [dist_eq_norm])
  · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  · exact periodic_toIcoMod (hper a i) t

/-- Links near paths in `U` are joined in `U`. -/
theorem exists_isotopicWithin_of_isNear (hU : IsOpen U) {p : Fin n → ℝ → E3}
    (hc : ∀ i, Continuous (p i)) (hper : ∀ i, Function.Periodic (p i) (2 * Real.pi)) {δ : ℝ}
    (hδ : 0 < δ) (hinj : ∀ i j s t, p i s = p j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hloc : ∀ i, LocDir (p i) δ) (hp : ∀ i t, p i t ∈ U) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ M M' : Link 𝓘(ℝ, E3) E3 n, IsNear p ρ ε M → IsNear p ρ ε M' →
      IsotopicWithin U M M' := by
  obtain ⟨c, hc0, hfar⟩ := exists_farSep (K := Unit) (fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hper) (fun _ => hinj) (half_pos hδ)
  obtain ⟨ε₀, hε₀, hroom⟩ := exists_room (K := Unit) hU (f := fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hper) fun _ => hp
  refine ⟨δ / 4, by linarith, min ε₀ (c / 3), lt_min hε₀ (by linarith), fun M M' hM hM' => ?_⟩
  have hεc : min ε₀ (c / 3) < c / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hd : ∀ (N : Link 𝓘(ℝ, E3) E3 n) (i : Fin n), Differentiable ℝ (N i) := fun N i =>
    (N.contDiff i).differentiable (by simp)
  refine .of_segment (fun a ha i t => ?_) (fun a ha i j s t h => ?_) fun a ha i t =>
    hroom () i t _ (((hM.segment hM' (hd M) (hd M') ha).1 i t).trans (min_le_left _ _))
  · have h := IsNear.deriv_ne_zero (by linarith) hloc (hM.segment hM' (hd M) (hd M') ha) i t
    rwa [Link.deriv_segment] at h
  · have hδ4 : δ / 2 + 2 * (δ / 4) ≤ δ := by linarith
    have hper' : ∀ k, Function.Periodic (fun x => (1 - a) • M k x + a • M' k x) (2 * Real.pi) :=
      fun k x => by simp only [M.periodic k x, M'.periodic k x]
    exact IsNear.injective hδ4 (hfar ()) hloc hεc
      (fun k => ((hd M k).const_smul (1 - a)).add ((hd M' k).const_smul a)) hper'
      (hM.segment hM' (hd M) (hd M') ha) i j s t h

/-- A straight homotopy of paths in `U` through injective paths keeps the links near them in one
class of `U`. -/
theorem NearWithin.of_segment (hU : IsOpen U) {p₀ p₁ : Fin n → ℝ → E3}
    (hc₀ : ∀ i, Continuous (p₀ i)) (hc₁ : ∀ i, Continuous (p₁ i))
    (hper₀ : ∀ i, Function.Periodic (p₀ i) (2 * Real.pi))
    (hper₁ : ∀ i, Function.Periodic (p₁ i) (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • p₀ i s + a • p₁ i s = (1 - a) • p₀ j t + a • p₁ j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hloc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, LocDir (fun t => (1 - a) • p₀ i t + a • p₁ i t) δ)
    (hp : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, (1 - a) • p₀ i t + a • p₁ i t ∈ U)
    (h : NearWithin U p₀ L) : NearWithin U p₁ L := by
  set f : Icc (0 : ℝ) 1 → Fin n → ℝ → E3 := fun a i t => (1 - a.1) • p₀ i t + a.1 • p₁ i t
    with hf
  have hfc : ∀ i, Continuous fun x : Icc (0 : ℝ) 1 × ℝ => f x.1 i x.2 := fun i => by
    have h1 : Continuous fun x : Icc (0 : ℝ) 1 × ℝ => (x.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).smul ((hc₀ i).comp continuous_snd)).add
      (h1.smul ((hc₁ i).comp continuous_snd))
  have hfper : ∀ a i, Function.Periodic (f a i) (2 * Real.pi) := fun a i t => by
    simp only [hf, hper₀ i t, hper₁ i t]
  have e0 : f ⟨0, left_mem_Icc.2 zero_le_one⟩ = p₀ := by funext i t; simp [hf]
  have e1 : f ⟨1, right_mem_Icc.2 zero_le_one⟩ = p₁ := by funext i t; simp [hf]
  obtain ⟨c, hc, hfar⟩ := exists_farSep f hfc hfper (fun a => hinj a.1 a.2) (half_pos hδ)
  obtain ⟨εU, hεU, hroom⟩ := exists_room hU hfc hfper fun a => hp a.1 a.2
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, H₁⟩ := exists_isotopicWithin_of_isNear hU hc₁ hper₁ hδ
    (fun i j s t h => hinj 1 (by simp) i j s t (by simpa using h))
    (fun i => by simpa using hloc 1 (by simp) i)
    (fun i t => by simpa using hp 1 (by simp) i t)
  obtain ⟨ρ₀, hρ₀, ε₀, hε₀, H₀⟩ := h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min (min ρ₀ ρ₁) (δ / 4) := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min (min ε₀ ε₁) (min εU (c / 3)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ lt_min (lt_min hρ₀ hρ₁) (by linarith)
  have hε : 0 < ε := hεdef ▸ lt_min (lt_min hε₀ hε₁) (lt_min hεU (by linarith))
  obtain ⟨hρ0', hρ1', hρδ, hε0', hε1', hεU', hεc⟩ : ρ ≤ ρ₀ ∧ ρ ≤ ρ₁ ∧ δ / 2 + 2 * ρ ≤ δ ∧
      ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ εU ∧ ε < c / 2 := by
    subst hρdef hεdef
    refine ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      by linarith [min_le_right (min ρ₀ ρ₁) (δ / 4)], (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  refine ⟨ρ, hρ, ε, hε, fun L' hL' => ?_⟩
  -- a bump that works for both ends
  obtain ⟨η₀, hη₀, Hη₀⟩ := exists_forall_norm_mollify_sub_le hc₀ hper₀ hε
  obtain ⟨η₁, hη₁, Hη₁⟩ := exists_forall_norm_mollify_sub_le hc₁ hper₁ hε
  have hr : 0 < min (min η₀ η₁) (ρ / 2) := lt_min (lt_min hη₀ hη₁) (by linarith)
  let φ : ContDiffBump (0 : ℝ) := ⟨min (min η₀ η₁) (ρ / 2) / 2, min (min η₀ η₁) (ρ / 2),
    half_pos hr, half_lt_self hr⟩
  have hφρ : φ.rOut < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hcl₀ := Hη₀ φ ((min_le_left _ _).trans (min_le_left _ _))
  have hcl₁ := Hη₁ φ ((min_le_left _ _).trans (min_le_right _ _))
  have hn₀ := isNear_mollify φ hc₀ hφρ hcl₀
  have hn₁ := isNear_mollify φ hc₁ hφρ hcl₁
  obtain ⟨M₀, hM₀⟩ := Link.exists_of_isNear (half_pos hδ) hρδ (by rw [← e0]; exact hfar _)
    (fun i => by simpa using hloc 0 (by simp) i) hεc (fun i => contDiff_mollify φ (hc₀ i))
    (fun i => periodic_mollify φ (hper₀ i)) hn₀
  obtain ⟨M₁, hM₁⟩ := Link.exists_of_isNear (half_pos hδ) hρδ (by rw [← e1]; exact hfar _)
    (fun i => by simpa using hloc 1 (by simp) i) hεc (fun i => contDiff_mollify φ (hc₁ i))
    (fun i => periodic_mollify φ (hper₁ i)) hn₁
  have hM₀' : (M₀ : Fin n → ℝ → E3) = fun i => mollify φ (p₀ i) :=
    funext fun i => funext (hM₀ i)
  have hM₁' : (M₁ : Fin n → ℝ → E3) = fun i => mollify φ (p₁ i) :=
    funext fun i => funext (hM₁ i)
  have hseg : ∀ a ∈ Icc (0 : ℝ) 1, IsNear (fun i t => (1 - a) • p₀ i t + a • p₁ i t) ρ ε
      (fun i t => (1 - a) • M₀ i t + a • M₁ i t) := fun a ha => by
    rw [hM₀', hM₁']
    exact isNear_mollify_segment φ hc₀ hc₁ hφρ hcl₀ hcl₁ ha
  have h01 : IsotopicWithin U M₀ M₁ := by
    refine .of_segment (fun a ha i t => ?_) (fun a ha i j s t h => ?_) fun a ha i t =>
      hroom ⟨a, ha⟩ i t _ (((hseg a ha).1 i t).trans hεU')
    · have h := IsNear.deriv_ne_zero (by linarith) (hloc a ha) (hseg a ha) i t
      rwa [Link.deriv_segment] at h
    · have hper' : ∀ k, Function.Periodic (fun x => (1 - a) • M₀ k x + a • M₁ k x) (2 * Real.pi) :=
        fun k x => by simp only [M₀.periodic k x, M₁.periodic k x]
      have hd' : ∀ k, Differentiable ℝ fun x => (1 - a) • M₀ k x + a • M₁ k x := fun k =>
        (((M₀.contDiff k).differentiable (by simp)).const_smul (1 - a)).add
          (((M₁.contDiff k).differentiable (by simp)).const_smul a)
      exact IsNear.injective hρδ (hfar ⟨a, ha⟩) (hloc a ha) hεc hd' hper' (hseg a ha) i j s t h
  exact ((H₁ L' M₁ (hL'.mono hρ1' hε1') (by rw [hM₁']; exact hn₁.mono hρ1' hε1')).trans
    h01.symm).trans (H₀ M₀ (by rw [hM₀']; exact hn₀.mono hρ0' hε0'))

variable {P P' : PolyLink n}

/-- The points of a realisation are in the carrier. -/
theorem realises_mem {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → E3} (h : Realises P B γ q)
    (hP : P.carrier ⊆ U) (i : Fin n) (t : ℝ) : q i t ∈ U :=
  hP (h.iUnion_range ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩)

namespace IsRoundedWithin

/-- **There is a rounding in `U`.** -/
theorem exists_link (hU : IsOpen U) (hP : P.Embedded) (hc : P.carrier ⊆ U) :
    ∃ L, IsRoundedWithin U P L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨L, B, γ, q, hR, -⟩ := exists_isRoundedBy hP
    exact ⟨L, B, γ, q, hR, 1, one_pos, 1, one_pos, fun M _ =>
      ⟨fun _ => M, Link.isSmoothFamily_const M, rfl, Link.ext fun i => i.elim0,
        fun _ i => i.elim0⟩⟩
  obtain ⟨L₀, B, γ, q, hR, -⟩ := exists_isRoundedBy hP
  have hγ : 0 < γ := hR.pos ⟨0, hn⟩
  have hinj := hR.injective hP
  have hloc : ∀ i, LocDir (q i) (γ / 2) := fun i =>
    (hR.pl i).locDir hγ hR.lt_pi fun s t hst => (hinj i i s t hst).2
  obtain ⟨ρ, hρ, ε, hε, H⟩ := exists_isotopicWithin_of_isNear hU (fun i => hR.continuous i)
    hR.periodic (half_pos hγ) hinj hloc (realises_mem hR hc)
  obtain ⟨L, hL⟩ := Link.exists_isNear (fun i => hR.continuous i) hR.periodic (half_pos hγ) hinj
    hloc hρ hε
  exact ⟨L, B, γ, q, hR, ρ, hρ, ε, hε, fun M hM => H M L hM hL⟩

/-- **One class.** -/
theorem isotopicWithin (hU : IsOpen U) (hP : P.Embedded) (hc : P.carrier ⊆ U)
    (h : IsRoundedWithin U P L) (h' : IsRoundedWithin U P L') : IsotopicWithin U L L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => L, Link.isSmoothFamily_const L, rfl, Link.ext fun i => i.elim0,
      fun _ i => i.elim0⟩
  obtain ⟨B, γ, q, hR, ρ, hρ, ε, hε, H⟩ := h
  obtain ⟨B', γ', q', hR', ρ', hρ', ε', hε', H'⟩ := h'
  have hγ : 0 < γ := hR.pos ⟨0, hn⟩
  choose φ hφ hrate hcomp using fun i =>
    hR.exists_comp hR' (i := i) (by have := hP.three_le i; omega) (hP.nodup i)
  have e : q' = fun i x => q i (φ i x) := funext fun i => funext fun x => hcomp i x
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, H₁⟩ := exists_isNear_reparam (fun i => hR.continuous i) hR.periodic
    (div_pos hγ Real.two_pi_pos) (fun i x y hxy => (hrate i x y hxy).1)
    (fun i x y hxy => (hrate i x y hxy).2) hφ hρ' hε'
  obtain ⟨ε₂, hε₂, hroom⟩ := exists_room (K := Unit) hU (f := fun _ => q)
    (fun i => (hR.continuous i).comp continuous_snd) (fun _ => hR.periodic)
    fun _ => realises_mem hR hc
  have hinj := hR.injective hP
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun i => hR.continuous i) hR.periodic (half_pos hγ) hinj
    (fun i => (hR.pl i).locDir hγ hR.lt_pi fun s t hst => (hinj i i s t hst).2)
    (lt_min hρ hρ₁) (lt_min hε (lt_min hε₁ hε₂))
  obtain ⟨ψ, hψ, hψpos, hψper, hn'⟩ :=
    H₁ M (hM.mono (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  exact ((H M (hM.mono (min_le_left _ _) (min_le_left _ _))).symm.trans
    (.reparam (fun i t => hroom () i t _ ((hM.1 i t).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) ψ hψ hψpos hψper)).trans
    (H' _ (by rw [e]; exact hn'))

/-- The class in `U` is in the class. -/
theorem isRoundedBy (h : IsRoundedWithin U P L) : IsRoundedBy P L := by
  obtain ⟨B, γ, q, hR, ρ, hρ, ε, hε, H⟩ := h
  exact ⟨B, γ, q, hR, ρ, hρ, ε, hε, fun M hM => (H M hM).isotopicB⟩

/-- The class in `U` is closed under isotopy in `U`. -/
theorem trans_isotopicWithin (h : IsRoundedWithin U P L) (hL : IsotopicWithin U L L') :
    IsRoundedWithin U P L' := by
  obtain ⟨B, γ, q, hR, ρ, hρ, ε, hε, H⟩ := h
  exact ⟨B, γ, q, hR, ρ, hρ, ε, hε, fun M hM => (H M hM).trans hL⟩

/-- The class does not see the first vertices. -/
theorem of_isRotated (h : IsRoundedWithin U P L) (hr : ∀ i, (P i).IsRotated (P' i)) :
    IsRoundedWithin U P' L := by
  obtain ⟨B, γ, q, hR, hN⟩ := h
  exact ⟨B, γ, q, hR.of_isRotated hr, hN⟩

/-- **A move with its triangle in `U` keeps the class.** -/
theorem insert (hU : IsOpen U) (hP : P.Embedded) (hc : P.carrier ⊆ U) {i : Fin n} {A B C : E3}
    {l : List E3} (hrot : (P i).IsRotated (A :: B :: l))
    (hm : C ∈ openSegment ℝ A B ∨ ((∀ t : ℝ, C ≠ A + t • (B - A)) ∧
      ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B))
    (htri : triangle A B C ⊆ U) (h : IsRoundedWithin U P L) :
    IsRoundedWithin U (Function.update P i (A :: C :: B :: l)) L := by
  obtain ⟨Bs, γ, q, hR, hN⟩ := h
  rcases hm with hC | ⟨hC, hT⟩
  · obtain ⟨a, b, hg, hqa, hqb⟩ := hR.edge_mem i (A, B)
      ((mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons]))
    have hba : 0 < b - a := sub_pos.2 hg.2.2.1
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hC
    have hat : a < a + s * (b - a) := by nlinarith
    have htb : a + s * (b - a) < b := by nlinarith
    obtain ⟨B₁, γ₁, hR₁, -, -⟩ := hR.insert_time hP hrot hg hqa hqb hat htb
    have hqt : q i (a + s * (b - a)) = A + s • (B - A) := by
      rw [hR.apply_of_gap hg hat.le htb.le, hqa, hqb]
      congr 2
      field_simp
      ring
    rw [hqt] at hR₁
    exact ⟨B₁, γ₁, q, hR₁, hN⟩
  · obtain ⟨B₁, γ₁, q₁, h1, hγ₁, hu⟩ := exists_slide hR hP hrot hC hT
    exact ⟨B₁, γ₁, q₁, h1, NearWithin.of_segment hU (fun j => hR.continuous j)
      (fun j => h1.continuous j) hR.periodic h1.periodic (half_pos hγ₁)
      (fun u hu' => (hu u hu').1) (fun u hu' => (hu u hu').2.1)
      (fun u hu' j x => union_subset hc htri ((hu u hu').2.2 j x)) hN⟩

end IsRoundedWithin

/-! ### Checked runs -/

/-- The state after a step, without the checks. -/
def nextState (S : List (List Point)) : Step → List (List Point)
  | .insert i k C =>
    match (S.getD i []).rotate k with
    | A :: B :: l => S.set i (A :: C :: B :: l)
    | _ => S
  | .delete i k =>
    match (S.getD i []).rotate k with
    | A :: _ :: B :: D :: l => S.set i (A :: B :: D :: l)
    | _ => S

/-- The triangle of a step passes the test. -/
def stepSafe (safe : Point → Point → Point → Bool) (S : List (List Point)) : Step → Bool
  | .insert i k C =>
    match (S.getD i []).rotate k with
    | A :: B :: _ => safe A B C
    | _ => true
  | .delete i k =>
    match (S.getD i []).rotate k with
    | A :: C :: B :: _ => safe A B C
    | _ => true

/-- All triangles of the run pass the test. -/
def runSafe (safe : Point → Point → Point → Bool) : List Step → List (List Point) → Bool
  | [], _ => true
  | st :: steps, S => stepSafe safe S st && runSafe safe steps (nextState S st)

variable {s : ℝ} {safe : Point → Point → Point → Bool}

/-- The carrier of an updated polygonal link. -/
theorem carrier_update_subset {i : Fin n} {l : List E3} (hP : P.carrier ⊆ U)
    (hl : ∀ e ∈ edgeList l, segment ℝ e.1 e.2 ⊆ U) :
    carrier (Function.update P i l) ⊆ U := by
  rintro x ⟨e, ⟨k, he⟩, hx⟩
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self] at he
    exact hl e he hx
  · rw [Function.update_of_ne hk] at he
    exact hP ⟨e, ⟨k, he⟩, hx⟩

/-- **A checked insertion with its triangle in `U` keeps the class.** -/
theorem IsRoundedWithin.canInsert (hs : 0 < s) (hU : IsOpen U) {S : List (List Point)}
    {A B C : Point} (hS : (polyLink n s S).Embedded) (hc : (polyLink n s S).carrier ⊆ U)
    (hcan : CanInsert S A B C) {i : Fin n} {l : List E3}
    (hr : (polyLink n s S i).IsRotated (point s A :: point s B :: l))
    (htri : triangle (point s A) (point s B) (point s C) ⊆ U)
    (h : IsRoundedWithin U (polyLink n s S) L) :
    IsRoundedWithin U
      (Function.update (polyLink n s S) i (point s A :: point s C :: point s B :: l)) L := by
  obtain ⟨i', A', B', C', l', hr', e, hcases⟩ := hcan.move hs (i := i) (l := l) hr
  obtain rfl : i' = i := by
    by_contra hne
    have h1 := congrArg List.length (congrFun e i)
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)] at h1
    have h2 := hr.perm.length_eq
    simp only [List.length_cons] at h1 h2
    omega
  have h1 := congrFun e i'
  rw [Function.update_self, Function.update_self] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ : point s A = A' ∧ point s C = C' ∧ point s B = B' ∧ l = l' := by
    simpa using h1
  exact h.insert hU hS hc hr hcases htri

/-- **A checked step in `U` keeps the class.** -/
theorem step_spec (hs : 0 < s) (hU : IsOpen U)
    (hsafe : ∀ A B C, safe A B C → triangle (point s A) (point s B) (point s C) ⊆ U)
    {S T : List (List Point)} {st : Step} (hlen : S.length = n)
    (hS : (polyLink n s S).Embedded) (hc : (polyLink n s S).carrier ⊆ U)
    (hst : stepSafe safe S st) (h : applyStep S st = some T) :
    nextState S st = T ∧ T.length = n ∧ (polyLink n s T).Embedded ∧
      (polyLink n s T).carrier ⊆ U ∧
      ∀ L, IsRoundedWithin U (polyLink n s S) L → IsRoundedWithin U (polyLink n s T) L := by
  cases st with
  | insert i k C =>
    simp only [applyStep] at h
    split at h
    · rename_i A B l hrot
      split_ifs at h with hcan
      cases h
      simp only [stepSafe, hrot] at hst
      obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
      have htri := hsafe A B C hst
      have e : polyLink n s (S.set j (A :: C :: B :: l)) = Function.update (polyLink n s S) j
          (point s A :: point s C :: point s B :: l.map (point s)) := polyLink_set hlen j _
      have hm := hcan.move hs (i := j) (l := l.map (point s)) hr
      refine ⟨by simp only [nextState, hrot], by simpa using hlen,
        e ▸ hm.embedded hS, ?_, fun L hL => ?_⟩
      · rw [e]
        refine carrier_update_subset hc fun x hx => ?_
        rw [edgeList_cons_cons_cons] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact (segment_left_subset_triangle _ _ _).trans htri
        rcases List.mem_cons.1 hx with rfl | hx
        · exact (segment_right_subset_triangle _ _ _).trans htri
        · refine fun y hy => hc ⟨x, ⟨j, (mem_edgeList_of_isRotated hr).2 ?_⟩, hy⟩
          rw [List.map_cons, List.map_cons, edgeList_cons_cons]
          exact List.mem_cons_of_mem _ hx
      · rw [e]
        exact hL.canInsert hs hU hS hc hcan hr htri
    · cases h
  | delete i k =>
    simp only [applyStep] at h
    split at h
    · rename_i A C B D l hrot
      split_ifs at h with hcan
      cases h
      simp only [stepSafe, hrot] at hst
      obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
      have htri := hsafe A B C hst
      have hlen' : (S.set j (A :: B :: D :: l)).length = n := by simpa using hlen
      have hT := embedded_delete hs hlen hS hr hcan
      have e : polyLink n s (S.set j (A :: B :: D :: l)) =
          Function.update (polyLink n s S) j ((A :: B :: D :: l).map (point s)) :=
        polyLink_set hlen j _
      have hcT : (polyLink n s (S.set j (A :: B :: D :: l))).carrier ⊆ U := by
        rw [e]
        refine carrier_update_subset hc fun x hx => ?_
        rw [List.map_cons, List.map_cons, edgeList_cons_cons] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact (segment_subset_triangle _ _ _).trans htri
        · refine fun y hy => hc ⟨x, ⟨j, (mem_edgeList_of_isRotated hr).2 ?_⟩, hy⟩
          rw [List.map_cons, List.map_cons, List.map_cons, edgeList_cons_cons_cons]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      have hr' : (polyLink n s (S.set j (A :: B :: D :: l)) j).IsRotated
          (point s A :: point s B :: (D :: l).map (point s)) := by
        rw [e, Function.update_self]
        exact List.IsRotated.refl _
      have hm := hcan.move hs (i := j) (l := (D :: l).map (point s)) hr'
      refine ⟨by simp only [nextState, hrot], hlen', hT, hcT, fun L hL => ?_⟩
      obtain ⟨L₀, h₀⟩ := IsRoundedWithin.exists_link hU hT hcT
      have h₁ := h₀.canInsert hs hU hT hcT hcan hr' htri
      have hL' : IsRoundedWithin U (Function.update (polyLink n s (S.set j (A :: B :: D :: l))) j
          (point s A :: point s C :: point s B :: (D :: l).map (point s))) L := by
        refine hL.of_isRotated fun i' => ?_
        by_cases hij : i' = j
        · subst hij
          rw [Function.update_self]
          exact hr
        · rw [Function.update_of_ne hij, e, Function.update_of_ne hij]
      refine h₀.trans_isotopicWithin (h₁.isotopicWithin hU (hm.embedded hT) ?_ hL')
      refine carrier_update_subset hcT fun x hx => ?_
      rw [edgeList_cons_cons_cons] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (segment_left_subset_triangle _ _ _).trans htri
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (segment_right_subset_triangle _ _ _).trans htri
      · refine fun y hy => hcT ⟨x, ⟨j, (mem_edgeList_of_isRotated hr').2 ?_⟩, hy⟩
        rw [edgeList_cons_cons]
        exact List.mem_cons_of_mem _ hx
    · cases h

/-- **A checked run in `U` keeps the class.** -/
theorem IsRoundedWithin.of_run (hs : 0 < s) (hU : IsOpen U)
    (hsafe : ∀ A B C, safe A B C → triangle (point s A) (point s B) (point s C) ⊆ U)
    {steps : List Step} {S T : List (List Point)} (hlen : S.length = n)
    (hS : (polyLink n s S).Embedded) (hc : (polyLink n s S).carrier ⊆ U)
    (hrun : run steps S = some T) (hst : runSafe safe steps S) :
    T.length = n ∧ (polyLink n s T).Embedded ∧ (polyLink n s T).carrier ⊆ U ∧
      ∀ L, IsRoundedWithin U (polyLink n s S) L → IsRoundedWithin U (polyLink n s T) L := by
  induction steps generalizing S with
  | nil =>
    cases hrun
    exact ⟨hlen, hS, hc, fun L hL => hL⟩
  | cons st steps ih =>
    obtain ⟨R, hR, hrun⟩ := Option.bind_eq_some_iff.1 hrun
    simp only [runSafe, Bool.and_eq_true] at hst
    obtain ⟨e, h1, h2, h3, h4⟩ := step_spec hs hU hsafe hlen hS hc hst.1 hR
    obtain ⟨g1, g2, g3, g4⟩ := ih h1 h2 h3 hrun (e ▸ hst.2)
    exact ⟨g1, g2, g3, fun L hL => g4 L (h4 L hL)⟩

end FarFloer.HaydenSundberg

end
