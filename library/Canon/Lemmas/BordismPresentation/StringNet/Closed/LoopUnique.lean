import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueRadial
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueShift
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.BordismPresentation.StringNet.Local.PathInDisc
import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight

/-!
# A small loop round a puncture is unique for local functions

A local function, such as the class, has one value at the graphs with the rims of two discs round a
puncture added as loops of one colour to one graph.  The rim of either disc gives the value for
every shrunk rim; a small rim of the second disc is, in the coordinates of the first, a loop that
runs once round the centre in one sense, so after a move of its start a radial polygon, and it gives
the value for the first rim.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.loopValue_rim_eq`: the loop is unique.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

section Rays

/-- The size of a vector, one on the rim seen from the centre. -/
noncomputable def rimGauge (w : ℂ) : ℝ :=
  2 * max |w.re| |w.im|

theorem rimGauge_smul {ρ : ℝ} (hρ : 0 ≤ ρ) (w : ℂ) : rimGauge (ρ • w) = ρ * rimGauge w := by
  simp only [rimGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hρ,
    ← mul_max_of_nonneg _ _ hρ]
  ring

theorem mem_unitSquare_iff_rimGauge (z : ℂ) :
    (z ∈ unitSquare ↔ rimGauge (z - squareCentre) ≤ 1) ∧
      (z ∈ openUnitSquare ↔ rimGauge (z - squareCentre) < 1) := by
  have e : ∀ a : ℝ, (2 * a ≤ 1 ↔ a ≤ 1 / 2) ∧ (2 * a < 1 ↔ a < 1 / 2) := fun a =>
    ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  constructor
  · rw [rimGauge, (e _).1, max_le_iff, abs_le, abs_le, unitSquare]
    simp only [Complex.mem_reProdIm, mem_Icc, squareCentre, Complex.sub_re, Complex.sub_im]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [rimGauge, (e _).2, max_lt_iff, abs_lt, abs_lt, openUnitSquare]
    simp only [Complex.mem_reProdIm, mem_Ioo, squareCentre, Complex.sub_re, Complex.sub_im]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Every vector other than zero points at one time of the rim. -/
theorem exists_rim_ray {w : ℂ} (hw : w ≠ 0) :
    ∃ θ ∈ Ico (0 : ℝ) 1, 0 < rimGauge w ∧ w = rimGauge w • (rim θ - squareCentre) := by
  have hg : 0 < rimGauge w := by
    refine mul_pos two_pos (lt_max_iff.2 ?_)
    by_contra hc
    simp only [abs_pos, not_or, not_not] at hc
    exact hw (Complex.ext hc.1 hc.2)
  have h1 : rimGauge ((rimGauge w)⁻¹ • w) = 1 := by
    rw [rimGauge_smul (inv_nonneg.2 hg.le), inv_mul_cancel₀ hg.ne']
  obtain ⟨θ, hθ, e⟩ := exists_rim_eq (z := squareCentre + (rimGauge w)⁻¹ • w) (by
    obtain ⟨a, b⟩ := mem_unitSquare_iff_rimGauge (squareCentre + (rimGauge w)⁻¹ • w)
    rw [add_sub_cancel_left, h1] at a b
    exact ⟨a.2 le_rfl, fun h => (lt_irrefl (1 : ℝ)) (b.1 h)⟩)
  exact ⟨θ, hθ, hg, by rw [e, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]⟩

/-- A positive factor does not matter for rays. -/
theorem sameRay_of_pos_smul {a : ℝ} {x y : ℂ} (h : SameRay ℝ (a • x) y) (ha : 0 < a) :
    SameRay ℝ x y := by
  simpa only [inv_smul_smul₀ ha.ne'] using h.pos_smul_left (inv_pos.2 ha)

theorem continuous_rimGauge : Continuous rimGauge := by
  unfold rimGauge
  fun_prop

/-- The rim is counterclockwise about the centre in every cyclic order of the times. -/
theorem ccw_rim_fract {s x y : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    CcwVec (rim s - squareCentre) (rim (Int.fract (x + s)) - squareCentre)
      (rim (Int.fract (y + s)) - squareCentre) := by
  have hc := squareCentre_mem
  have f : ∀ z : ℝ, 0 ≤ z → z < 1 → (z + s < 1 → Int.fract (z + s) = z + s) ∧
      (1 ≤ z + s → Int.fract (z + s) = z + s - 1) := fun z h0 h1 =>
    ⟨fun h => Int.fract_eq_self.2 ⟨by linarith [hs.1], h⟩, fun h => by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith [hs.2], 1, by push_cast; ring⟩⟩
  obtain ⟨fx1, fx2⟩ := f x hx.le (hxy.trans hy)
  obtain ⟨fy1, fy2⟩ := f y (hx.trans hxy).le hy
  rcases lt_or_ge (y + s) 1 with hy1 | hy1
  · rw [fx1 (by linarith), fy1 hy1]
    exact ccw_rim hc hs.1 (by linarith) (by linarith) hy1
  rcases lt_or_ge (x + s) 1 with hx1 | hx1
  · rw [fx1 hx1, fy2 hy1]
    exact Ccw.rotate (ccw_rim hc (by linarith) (by linarith) (by linarith) hx1)
  · rw [fx2 hx1, fy2 hy1]
    exact Ccw.rotate (Ccw.rotate (ccw_rim hc (by linarith) (by linarith) (by linarith) hs.2))

/-- A positively homogeneous map keeping the counterclockwise order keeps and reflects rays. -/
theorem rayMap_facts {F : ℂ → ℂ} (hF : ∀ u v w, CcwVec u v w → CcwVec (F u) (F v) (F w)) :
    (∀ u, u ≠ 0 → F u ≠ 0) ∧ ∀ u v, SameRay ℝ (F u) (F v) → SameRay ℝ u v := by
  refine ⟨fun u hu e => not_sameRay_of_ccwVec hF (fun h => hu (eq_zero_of_sameRay_self_neg h))
    (e ▸ SameRay.zero_left (F (-u))), fun u v h => ?_⟩
  by_contra hn
  exact not_sameRay_of_ccwVec hF hn h

end Rays

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} {p : S}
  {k : Type w} [Field k] [Preadditive C] [Linear k C] {M : Type*} [AddCommGroup M] [Module k M]
  {U : Set S} {G : ColouredGraph C σ U} {f : ColouredGraph C σ U → M} {h₁ h₂ : ℂ → S}

/-- **A loop that runs once round the centre in a disc gives the value for the rim.** -/
theorem IsLocalIn.loopValue_eq_rim_of_star (hf : IsLocalIn k Pᶜ f) (hC : IsUnitCentral C)
    (hU : IsOpen U) (hP : P.Finite) (hPU : Pᶜ ⊆ U) (hh : IsPunctureDisc σ P p G.toGraphData h₁)
    (X : C) {γ : ℝ → S}
    (hγ : IsFreeLoop Pᶜ G.toGraphData γ) {Z : ℝ → ℂ} (hZc : ContinuousOn Z (Icc 0 1))
    (hZ : ∀ x ∈ Icc (0 : ℝ) 1, Z x ∈ openUnitSquare ∧ γ x = h₁ (Z x)) {θ : ℝ → ℝ}
    (hm : StrictMonoOn θ (Icc 0 1)) (h0 : θ 0 = 0) (h1 : θ 1 = 1)
    (hsurj : ∀ y ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, θ x = y)
    (hθ : ∀ x ∈ Icc (0 : ℝ) 1,
      Z x - squareCentre = rimGauge (Z x - squareCentre) • (rim (θ x) - squareCentre)) :
    loopValue f G X γ = loopValue f G X (h₁ ∘ rim) := by
  have hI : MapsTo θ (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨h0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1,
      h1 ▸ hm.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  set ρ : ℝ → ℝ := fun x => rimGauge (Z x - squareCentre) with hρdef
  have hρc : ContinuousOn ρ (Icc 0 1) :=
    continuous_rimGauge.comp_continuousOn (hZc.sub continuousOn_const)
  have hρpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < ρ x := fun x hx => by
    refine (exists_rim_ray fun e => ?_).choose_spec.2.1
    refine (hγ.mapsTo hx).1 ?_
    rw [(hZ x hx).2, sub_eq_zero.1 e, hh.centre]
    have : p ∈ h₁ '' unitSquare ∩ P := hh.only ▸ mem_singleton p
    exact this.2
  have hρ1 : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ≤ 1 := fun x hx =>
    ((mem_unitSquare_iff_rimGauge _).1).1 (openUnitSquare_subset (hZ x hx).1)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hρc
  obtain ⟨δ, hδ, hfine⟩ := hf.exists_fine_loopValue_eq_rim hC hU hP hPU hh X
    (hρpos x₀ hx₀) (hρ1 x₀ hx₀)
  obtain ⟨η₁, hη₁, hu₁⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hρc) δ hδ
  have hdir : ContinuousOn (fun x => (ρ x)⁻¹ • (Z x - squareCentre)) (Icc 0 1) :=
    (hρc.inv₀ fun x hx => (hρpos x hx).ne').smul (hZc.sub continuousOn_const)
  obtain ⟨η₂, hη₂, hu₂⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hdir) δ hδ
  obtain ⟨T, hTI, hT0, hT1, hT⟩ := exists_isTamePiece_partition hh.disc hγ.isPLPath
  choose! q hq hqθ using hsurj
  classical
  obtain ⟨N, τ, hτ, hmesh, hF⟩ := exists_nodeTimes
    (T ∪ ({1 / 4, 1 / 2, 3 / 4} : Finset ℝ).image q) (by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hTI hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        refine hq y ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> norm_num)
    (lt_min hη₁ hη₂)
  set t : ℕ → ℝ := fun i => θ (τ i) with ht
  set r : ℕ → ℝ := fun i => ρ (τ i) with hr
  have htn : IsNodeTimes N t := ⟨by simp [ht, hτ.zero, h0], by simp [ht, hτ.last, h1],
    fun i hi => hm (hτ.mem_Icc hi.le) (hτ.mem_Icc hi) (hτ.lt i hi)⟩
  have htr : IsRimTimes N t := isRimTimes_of_corners htn fun y hy => by
    obtain ⟨i, hi, e⟩ := hF (q y) (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨y, by simpa using hy, rfl⟩))
    refine ⟨i, hi, ?_⟩
    simp only [ht, e]
    refine hqθ y ?_
    rcases hy with rfl | rfl | rfl <;> norm_num
  have hrI : ∀ i ≤ N, r i ∈ Icc (ρ x₀) 1 := fun i hi =>
    ⟨hmin (hτ.mem_Icc hi), hρ1 _ (hτ.mem_Icc hi)⟩
  have hclosed : Z 1 = Z 0 := hh.disc.injOn (openUnitSquare_subset (hZ 1 (by simp)).1)
    (openUnitSquare_subset (hZ 0 (by simp)).1)
    (by rw [← (hZ 1 (by simp)).2, ← (hZ 0 (by simp)).2, hγ.closed])
  have hrN : r N = r 0 := by simp [hr, hρdef, hτ.last, hτ.zero, hclosed]
  have hnode : ∀ i ≤ N, radialNode t r i = Z (τ i) := fun i hi => by
    simp only [radialNode, ht, hr, hρdef, ← hθ _ (hτ.mem_Icc hi), add_sub_cancel]
  rw [← hfine N t r htr hrI hrN fun i hi => ⟨?_, ?_⟩]
  rotate_left
  · rw [← Real.dist_eq]
    refine hu₁ _ (hτ.mem_Icc hi.le) _ (hτ.mem_Icc hi) ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (hτ.lt i hi))]
    exact (hmesh i hi).trans_le (min_le_left _ _)
  · have e : ∀ x ∈ Icc (0 : ℝ) 1,
        (ρ x)⁻¹ • (Z x - squareCentre) = rim (θ x) - squareCentre := fun x hx => by
      conv_lhs => rw [hθ x hx]
      rw [smul_smul, inv_mul_cancel₀ (hρpos x hx).ne', one_smul]
    have := hu₂ _ (hτ.mem_Icc hi.le) _ (hτ.mem_Icc hi) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (hτ.lt i hi))]
      exact (hmesh i hi).trans_le (min_le_right _ _))
    rwa [e _ (hτ.mem_Icc hi.le), e _ (hτ.mem_Icc hi), dist_eq_norm, sub_sub_sub_cancel_right]
      at this
  -- the loop is the radial polygon in another parameter
  set φ : ℝ → ℝ := nodePath N τ t with hφ
  have hφeq : ∀ {i x}, i < N → x ∈ Icc (τ i) (τ (i + 1)) →
      φ x = t i + (x - τ i) / (τ (i + 1) - τ i) * (t (i + 1) - t i) := fun hi hx => by
    rw [hφ, nodePath_eq hτ t hi hx, smul_eq_mul]
  have hφI : ∀ {i x}, i < N → x ∈ Icc (τ i) (τ (i + 1)) → φ x ∈ Icc (t i) (t (i + 1)) :=
    fun {i x} hi hx => by
      rw [hφeq hi hx]
      have hu : (x - τ i) / (τ (i + 1) - τ i) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hx.1]) (by linarith [hτ.lt i hi]),
          (div_le_one (by linarith [hτ.lt i hi])).2 (by linarith [hx.2])⟩
      exact ⟨by nlinarith [hu.1, htn.lt i hi], by nlinarith [hu.2, htn.lt i hi]⟩
  have hφm : StrictMonoOn φ (Icc 0 1) := by
    intro x hx y hy hxy
    obtain ⟨i, hi, hxi, hlt⟩ := hτ.exists_interval hx
    obtain ⟨j, hj, hyj, -⟩ := hτ.exists_interval hy
    have hx1 : x < τ (i + 1) := hlt (hxy.trans_le hy.2)
    have hΔ := sub_pos.2 (hτ.lt i hi)
    rcases lt_trichotomy i j with h | rfl | h
    · refine lt_of_lt_of_le ?_ ((htn.mono h hj.le).trans (hφI hj hyj).1)
      rw [hφeq hi hxi]
      have := mul_lt_mul_of_pos_right ((div_lt_one hΔ).2 (by linarith : x - τ i < τ (i + 1) - τ i))
        (sub_pos.2 (htn.lt i hi))
      linarith
    · rw [hφeq hi hxi, hφeq hi hyj]
      have := mul_lt_mul_of_pos_right
        ((div_lt_div_iff_of_pos_right hΔ).2 (by linarith : x - τ i < y - τ i))
        (sub_pos.2 (htn.lt i hi))
      linarith
    · linarith [hyj.2, hxi.1, hτ.mono h hi.le]
  refine (hf.loopValue_reparam hU G X
    ((hh.isFreeLoop_radial htr (hρpos x₀ hx₀) hrI hrN).mono hPU) (hγ.mono hPU) hφm
    (continuous_nodePath t).continuousOn ?_ ?_ fun x hx => ?_).symm
  · rw [← hτ.zero, hφ, nodePath_node hτ t (Nat.zero_le N), htn.zero, hτ.zero]
  · rw [← hτ.last, hφ, nodePath_node hτ t le_rfl, htn.last, hτ.last]
  obtain ⟨i, hi, hxi, -⟩ := hτ.exists_interval hx
  have hΔ := sub_pos.2 (hτ.lt i hi)
  -- the loop is straight between two of the times
  obtain ⟨a, b, hab, hmid⟩ := exists_isGap hT0 hT1
    (τ := (τ i + τ (i + 1)) / 2)
    ⟨by linarith [(hτ.mem_Icc hi.le).1, (hτ.mem_Icc hi).1],
      by linarith [(hτ.mem_Icc hi.le).2, (hτ.mem_Icc hi).2]⟩ fun hmem => by
      obtain ⟨j, hj, e⟩ := hF _ (Finset.mem_union_left _ hmem)
      rcases le_or_gt j i with h | h
      · linarith [hτ.mono h hi.le]
      · linarith [hτ.mono h hj]
  have hai : a ≤ τ i := by
    obtain ⟨j, hj, rfl⟩ := hF _ (Finset.mem_union_left _ hab.1)
    rcases le_or_gt j i with h | h
    · exact hτ.mono h hi.le
    · linarith [hτ.mono h hj, hmid.1]
  have hib : τ (i + 1) ≤ b := by
    obtain ⟨j, hj, rfl⟩ := hF _ (Finset.mem_union_left _ hab.2.1)
    rcases le_or_gt j i with h | h
    · linarith [hτ.mono h hi.le, hmid.2]
    · exact hτ.mono h hj
  rcases hT a hab.1 b hab.2.1 hab.2.2.1 hab.2.2.2 with hout | ⟨u, v, huv⟩
  · have hm' : (τ i + τ (i + 1)) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hτ.mem_Icc hi.le).1, (hτ.mem_Icc hi).1],
        by linarith [(hτ.mem_Icc hi.le).2, (hτ.mem_Icc hi).2]⟩
    exact absurd ((hZ _ hm').2 ▸ mem_image_of_mem h₁ (openUnitSquare_subset (hZ _ hm').1))
      (hout _ hmid)
  have hline : ∀ y ∈ Icc (τ i) (τ (i + 1)), Z y = u + y • v := fun y hy => by
    have hyI : y ∈ Icc (0 : ℝ) 1 :=
      ⟨(hτ.mem_Icc hi.le).1.trans hy.1, hy.2.trans (hτ.mem_Icc hi).2⟩
    obtain ⟨h3, h4⟩ := huv y ⟨hai.trans hy.1, hy.2.trans hib⟩
    exact hh.disc.injOn (openUnitSquare_subset (hZ y hyI).1) h3 ((hZ y hyI).2.symm.trans h4)
  rw [(hZ x hx).2, comp_apply, nodePath_eq htn _ hi (hφI hi hxi), hnode i hi.le,
    hnode (i + 1) hi, hline x hxi, hline _ (left_mem_Icc.2 (hτ.lt i hi).le),
    hline _ (right_mem_Icc.2 (hτ.lt i hi).le), hφeq hi hxi, add_sub_cancel_left,
    mul_div_assoc, div_self (sub_ne_zero.2 (htn.lt i hi).ne'), mul_one,
    show u + τ (i + 1) • v - (u + τ i • v) = (τ (i + 1) - τ i) • v by module, smul_smul,
    div_mul_cancel₀ _ hΔ.ne']
  congr 1
  module

/-- **Two discs round one puncture have rims that give one value.** -/
theorem IsLocalIn.loopValue_rim_eq (hf : IsLocalIn k Pᶜ f) (hC : IsUnitCentral C) (hU : IsOpen U)
    (hP : P.Finite) (hPU : Pᶜ ⊆ U) (hp : p ∈ P) (hh₁ : IsPunctureDisc σ P p G.toGraphData h₁)
    (hh₂ : IsPunctureDisc σ P p G.toGraphData h₂) (X : C) :
    loopValue f G X (h₂ ∘ rim) = loopValue f G X (h₁ ∘ rim) := by
  set c := squareCentre
  have hc : c ∈ openUnitSquare := squareCentre_mem
  obtain ⟨e, he, hpe⟩ := σ.exists_chart p
  obtain ⟨ε₁, F₁, hε₁, hball₁, hom₁, heq₁, -, hccw₁⟩ :=
    exists_discRayMap hh₁.disc hc he (hh₁.centre ▸ hpe)
  obtain ⟨ε₂, F₂, hε₂, hball₂, hom₂, heq₂, hF₂c, hccw₂⟩ :=
    exists_discRayMap hh₂.disc hc he (hh₂.centre ▸ hpe)
  obtain ⟨hne₁, hray₁⟩ := rayMap_facts hccw₁
  obtain ⟨-, hray₂⟩ := rayMap_facts hccw₂
  -- a radius at which the second rim is in the first coordinates
  have hO : IsOpen (h₁ '' Metric.ball c ε₁) :=
    isOpen_image_disc hh₁.disc Metric.isOpen_ball fun z hz => (hball₁ z hz).1
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.1
    (((continuousOn_disc hh₂.disc).continuousAt (mem_interior_iff_mem_nhds.1
      squareCentre_mem_interior)).preimage_mem_nhds (hO.mem_nhds
        ⟨c, Metric.mem_ball_self hε₁, hh₁.centre.trans hh₂.centre.symm⟩))
  obtain ⟨R, hR, hR1, hRε, hRε₂⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ R < ε ∧ R < ε₂ :=
    ⟨min 1 (min (ε / 2) (ε₂ / 2)), by positivity, min_le_left _ _,
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₂)⟩
  obtain ⟨γ, hγ, hγeq, hclass⟩ := hf.loopValue_scaled_rim hC hU hP hPU hh₂ X hR hR1
  rw [← hclass]
  set Z : ℝ → ℂ := fun x => invFunOn h₁ unitSquare (γ x) with hZdef
  have hnorm : ∀ x ∈ Icc (0 : ℝ) 1, ‖R • (rim x - c)‖ ≤ R := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (norm_rim_sub_centre hx).2
  have hZ : ∀ x ∈ Icc (0 : ℝ) 1, Z x ∈ openUnitSquare ∧ γ x = h₁ (Z x) ∧
      F₁ (Z x - c) = R • F₂ (rim x - c) := fun x hx => by
    obtain ⟨z, hz, hze⟩ := hsmall (show c + R • (rim x - c) ∈ Metric.ball c ε by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (hnorm x hx).trans_lt hRε)
    rw [← hγeq x hx] at hze
    have hzo := (hball₁ z hz).1
    have hZz : Z x = z := by
      rw [hZdef]
      simp only
      rw [← hze, invFunOn_disc_eq hh₁.disc (openUnitSquare_subset hzo)]
    rw [hZz]
    refine ⟨hzo, hze.symm, ?_⟩
    have e1 := heq₁ (z - c) (by rwa [← dist_eq_norm])
    rw [add_sub_cancel, hze, hγeq x hx, heq₂ _ ((hnorm x hx).trans_lt hRε₂), hom₂ _ _ hR,
      hh₁.centre, hh₂.centre] at e1
    exact (add_left_cancel e1).symm
  have hZc : ContinuousOn Z (Icc 0 1) :=
    (continuousOn_invFunOn_disc hh₁.disc).comp
      (continuousOn_iff_continuous_domRestrict.2 hγ.isPLPath.1)
      fun x hx => ⟨Z x, (hZ x hx).1, (hZ x hx).2.1.symm⟩
  have hZne : ∀ x ∈ Icc (0 : ℝ) 1, Z x - c ≠ 0 := fun x hx e => (hγ.mapsTo hx).1 (by
    rw [(hZ x hx).2.1, sub_eq_zero.1 e, hh₁.centre]
    exact hp)
  choose! Θ hΘ hgpos hΘeq using fun x (hx : x ∈ Icc (0 : ℝ) 1) => exists_rim_ray (hZne x hx)
  -- the direction determines the time, and every direction is taken
  have hdir : ∀ x ∈ Icc (0 : ℝ) 1,
      R • F₂ (rim x - c) = rimGauge (Z x - c) • F₁ (rim (Θ x) - c) := fun x hx => by
    rw [← (hZ x hx).2.2, ← hom₁ _ _ (hgpos x hx), ← hΘeq x hx]
  have hinj : InjOn Θ (Ico 0 1) := fun x hx y hy e => by
    have h' : SameRay ℝ (F₂ (rim x - c)) (F₂ (rim y - c)) := by
      have sx : SameRay ℝ (R • F₂ (rim x - c)) (R • F₂ (rim y - c)) := by
        rw [hdir x (Ico_subset_Icc_self hx), hdir y (Ico_subset_Icc_self hy), e]
        exact (SameRay.sameRay_pos_smul_left _ (hgpos x (Ico_subset_Icc_self hx))).trans
          (SameRay.sameRay_pos_smul_right _ (hgpos y (Ico_subset_Icc_self hy))) fun h =>
            absurd h (hne₁ _ (sub_ne_zero.2 fun h => (rim_mem (Ico_subset_Icc_self
              (hΘ y (Ico_subset_Icc_self hy)))).2 (h ▸ hc)))
      exact (sameRay_of_pos_smul (sameRay_of_pos_smul sx hR).symm hR).symm
    exact rim_injOn hx hy (eq_of_sameRay isPiece_unitSquare.convex squareCentre_mem_interior
      (rim_mem_frontier (Ico_subset_Icc_self hx)) (rim_mem_frontier (Ico_subset_Icc_self hy))
      (hray₂ _ _ h'))
  have hrimne : ∀ y ∈ Icc (0 : ℝ) 1, rim y - c ≠ 0 := fun y hy h =>
    (rim_mem hy).2 (sub_eq_zero.1 h ▸ hc)
  have hsur : ∀ y ∈ Ico (0 : ℝ) 1, ∃ x ∈ Ico (0 : ℝ) 1, Θ x = y := fun y hy => by
    have hy' := Ico_subset_Icc_self hy
    obtain ⟨a, ha⟩ := exists_sameRay_image hF₂c hccw₂ (hne₁ _ (hrimne y hy'))
    obtain ⟨x, hx, hg, hxa⟩ := exists_rim_ray (w := (Circle.exp a : ℂ)) (by simp)
    have hx' := Ico_subset_Icc_self hx
    refine ⟨x, hx, ?_⟩
    rw [hxa, hom₂ _ _ hg] at ha
    have h2 : SameRay ℝ (F₁ (rim (Θ x) - c)) (F₁ (rim y - c)) :=
      sameRay_of_pos_smul (hdir x hx' ▸ (sameRay_of_pos_smul ha hg).pos_smul_left hR) (hgpos x hx')
    exact rim_injOn (hΘ x hx') hy (eq_of_sameRay isPiece_unitSquare.convex
      squareCentre_mem_interior (rim_mem_frontier (Ico_subset_Icc_self (hΘ x hx')))
      (rim_mem_frontier hy') (hray₁ _ _ h2))
  -- start the loop at the direction of the corner
  obtain ⟨s, hs, hs0⟩ := hsur 0 ⟨le_rfl, one_pos⟩
  rw [← hf.loopValue_shiftPath hC hU hP.isClosed.isOpen_compl hPU G X hγ hs]
  set fr : ℝ → ℝ := fun x => Int.fract (x + s) with hfr
  have hfI : ∀ x, fr x ∈ Ico (0 : ℝ) 1 := fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hf0 : fr 0 = s := by simp [hfr, Int.fract_eq_self.2 hs]
  have hZ01 : Z 0 = Z 1 := by simp only [hZdef, hγ.closed]
  let θ : ℝ → ℝ := fun x => if x < 1 then Θ (fr x) else 1
  have hθlt : ∀ x, x < 1 → θ x = Θ (fr x) := fun x hx => if_pos hx
  have hθ1 : θ 1 = 1 := if_neg (lt_irrefl 1)
  have hθ0 : θ 0 = 0 := by rw [hθlt 0 one_pos, hf0, hs0]
  refine hf.loopValue_eq_rim_of_star hC hU hP hPU hh₁ X (hγ.shift hs) (Z := fun x => Z (fr x))
    (θ := θ) ?_ (fun x _ => ⟨(hZ _ (Ico_subset_Icc_self (hfI x))).1,
      (hZ _ (Ico_subset_Icc_self (hfI x))).2.1⟩) ?_ hθ0 hθ1 (fun y hy => ?_) fun x hx => ?_
  · exact ((hZc.comp_fract'' hZ01).comp (continuous_id.add continuous_const)).continuousOn
  · have mem : ∀ x, θ x ∈ Icc (0 : ℝ) 1 := fun x => by
      rcases lt_or_ge x 1 with hx | hx
      · rw [hθlt x hx]
        exact Ico_subset_Icc_self (hΘ _ (Ico_subset_Icc_self (hfI x)))
      · simp [θ, hx.not_gt]
    have fne : ∀ x y, 0 ≤ x → x < y → y < 1 → fr x ≠ fr y := fun x y hx hxy hy e => by
      obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 e
      have h1 : (-1 : ℝ) < z := by linarith
      have h2 : (z : ℝ) < 0 := by linarith
      have : (-1 : ℤ) < z := by exact_mod_cast h1
      have : z < 0 := by exact_mod_cast h2
      omega
    intro x hx y hy hxy
    rcases hy.2.eq_or_lt with rfl | hy1
    · rw [hθ1, hθlt x hxy]
      exact (hΘ _ (Ico_subset_Icc_self (hfI x))).2
    have hx1 : x < 1 := hxy.trans hy1
    rw [hθlt x hx1, hθlt y hy1]
    have hfx := Ico_subset_Icc_self (hfI x)
    have hfy := Ico_subset_Icc_self (hfI y)
    have hne : Θ (fr x) ≠ Θ (fr y) := fun e => fne x y hx.1 hxy hy1 (hinj (hfI x) (hfI y) e)
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [hf0, hs0] at hne ⊢
      exact (hΘ _ hfy).1.lt_of_ne hne
    refine hne.lt_of_le (not_lt.1 fun hlt => ?_)
    have h3 := hccw₂ _ _ _ (ccw_rim_fract hs hx0 hxy hy1)
    rw [← ccwVec_smul_iff hR hR hR, hdir s (Ico_subset_Icc_self hs), hdir (fr x) hfx,
      hdir (fr y) hfy, ccwVec_smul_iff (hgpos _ (Ico_subset_Icc_self hs)) (hgpos _ hfx)
        (hgpos _ hfy), hs0] at h3
    have hy0 : 0 < Θ (fr y) := (hΘ _ hfy).1.lt_of_ne fun e => fne 0 y le_rfl (hx0.trans hxy) hy1
      (hinj (hfI 0) (hfI y) (by rw [hf0, hs0]; exact e))
    exact h3.asymm (hccw₁ _ _ _ (ccw_rim hc le_rfl hy0 hlt (hΘ _ hfx).2))
  · rcases hy.2.eq_or_lt with rfl | hy1
    · exact ⟨1, right_mem_Icc.2 zero_le_one, hθ1⟩
    obtain ⟨u, hu, hue⟩ := hsur y ⟨hy.1, hy1⟩
    refine ⟨Int.fract (u - s), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [hθlt _ (Int.fract_lt_one _)]
    have : fr (Int.fract (u - s)) = u := by
      simp only [hfr]
      rw [Int.fract_eq_iff]
      exact ⟨hu.1, hu.2, -⌊u - s⌋, by rw [Int.fract]; push_cast; ring⟩
    rw [this, hue]
  · rcases hx.2.eq_or_lt with rfl | hx1
    · rw [hθ1, RimLoop.rim_one, show fr 1 = s by
        simp [hfr, Int.fract_eq_self.2 hs]]
      have := hΘeq s (Ico_subset_Icc_self hs)
      rwa [hs0, RimLoop.rim_zero] at this
    · rw [hθlt x hx1]
      exact hΘeq _ (Ico_subset_Icc_self (hfI x))

end BordismPresentation.StringNets
