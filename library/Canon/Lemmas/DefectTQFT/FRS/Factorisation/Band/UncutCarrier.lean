/-
The carrier of the uncut sheet from that of a sheet cut along an interval.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPicture
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Region
import Canon.Lemmas.DefectTQFT.FRS.Net.LineFaces
import Canon.Lemmas.Jordan.Arc

/-!
# The carrier of the uncut sheet

A set on a cut sheet which has only the boundary in the two half-discs gives with the edge across
the interval a set on the sheet with the same faces: off the interval they are those of the cut
sheet off the half-discs, onto which the half-discs are squeezed, and the push of a chord collar
turns the interval into the edge.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_squeezeCap`: a half-disc is squeezed onto its margin.
* `DefectTQFT.FRS.IsChordCollar.exists_edgeMove`: a homeomorphism takes the interval to the edge.
* `DefectTQFT.FRS.IntervalCut.uncut_faces`: the faces are planes.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open BandProfile (radiusAt radiusAt_of_le lt_radiusAt radiusAt_pos strictAnti_radiusAt)

/-- A compact planar window moved within itself and fixed on its border carries subsets onto
subsets which agree outside. -/
theorem exists_homeomorph_window {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : ℝ × ℝ → Y}
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hq : ContinuousOn q K) (hinj : InjOn q K) {O : Set Y}
    (hO : IsOpen O) (hOK : O ⊆ q '' K) {D D' : Set Y} (hD : ∀ y ∉ q '' K, y ∈ D ↔ y ∈ D')
    {μ ν : ℝ × ℝ → ℝ × ℝ} (hμc : ContinuousOn μ {p ∈ K | q p ∈ D})
    (hνc : ContinuousOn ν {p ∈ K | q p ∈ D'})
    (hμ : ∀ p ∈ K, q p ∈ D → μ p ∈ K ∧ q (μ p) ∈ D' ∧ ν (μ p) = p)
    (hν : ∀ p ∈ K, q p ∈ D' → ν p ∈ K ∧ q (ν p) ∈ D ∧ μ (ν p) = p)
    (hμB : ∀ p ∈ K, q p ∈ D → q p ∉ O → μ p = p)
    (hνB : ∀ p ∈ K, q p ∈ D' → q p ∉ O → ν p = p) :
    ∃ e : D ≃ₜ D', (∀ y : D, y.1 ∉ q '' K → (e y).1 = y.1) ∧
      ∀ y : D, ∀ p ∈ K, q p = y.1 → (e y).1 = q (μ p) := by
  classical
  set h := invFunOn q K
  have hh : ∀ p ∈ K, h (q p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hhc : ContinuousOn h (q '' K) := Jordan.continuousOn_invFunOn hK hq hinj
  let F : (ℝ × ℝ → ℝ × ℝ) → Y → Y := fun m y => if y ∈ q '' K then q (m (h y)) else y
  have hF : ∀ (m : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ), p ∈ K → F m (q p) = q (m p) := fun m p hp => by
    simp only [F, if_pos (mem_image_of_mem q hp), hh p hp]
  have key : ∀ {m : ℝ × ℝ → ℝ × ℝ} {E : Set Y}, ContinuousOn m {p ∈ K | q p ∈ E} →
      (∀ p ∈ K, q p ∈ E → m p ∈ K) → (∀ p ∈ K, q p ∈ E → q p ∉ O → m p = p) →
      Continuous fun y : E => F m y := by
    intro m E hm hmaps hB
    rw [← continuousOn_univ]
    have hA : ContinuousOn (fun y : E => F m y) (Subtype.val ⁻¹' (q '' K)) := by
      have h1 : ContinuousOn (fun y => q (m (h y))) (q '' K ∩ E) := by
        refine hq.comp (hm.comp (hhc.mono inter_subset_left) ?_) ?_ <;>
          rintro _ ⟨⟨p, hp, rfl⟩, hE⟩
        · rw [hh p hp]
          exact ⟨hp, hE⟩
        · simp only [hh p hp]
          exact hmaps p hp hE
      exact (h1.comp continuous_subtype_val.continuousOn fun y hy => ⟨hy, y.2⟩).congr
        fun y hy => if_pos hy
    have hC : ContinuousOn (fun y : E => F m y) (Subtype.val ⁻¹' Oᶜ) := by
      refine continuous_subtype_val.continuousOn.congr fun y hy => ?_
      by_cases hyK : y.1 ∈ q '' K
      · obtain ⟨p, hp, he⟩ := hyK
        show F m y.1 = y.1
        rw [← he, hF m p hp, hB p hp (he.symm ▸ y.2) (he.symm ▸ hy)]
      · exact if_neg hyK
    refine (hA.union_of_isClosed hC
      ((hK.image_of_continuousOn hq).isClosed.preimage continuous_subtype_val)
      (hO.isClosed_compl.preimage continuous_subtype_val)).mono fun y _ => ?_
    by_cases hy : y.1 ∈ O
    exacts [Or.inl (hOK hy), Or.inr hy]
  have hmem : ∀ {m : ℝ × ℝ → ℝ × ℝ} {E E' : Set Y}, (∀ y ∉ q '' K, y ∈ E → y ∈ E') →
      (∀ p ∈ K, q p ∈ E → q (m p) ∈ E') → ∀ y ∈ E, F m y ∈ E' := by
    intro m E E' h1 h2 y hy
    by_cases hyK : y ∈ q '' K
    · obtain ⟨p, hp, rfl⟩ := hyK
      exact (hF m p hp).symm ▸ h2 p hp hy
    · rw [show F m y = y from if_neg hyK]
      exact h1 y hyK hy
  have hinv : ∀ {m m' : ℝ × ℝ → ℝ × ℝ} {E : Set Y},
      (∀ p ∈ K, q p ∈ E → m p ∈ K ∧ m' (m p) = p) → ∀ y ∈ E, F m' (F m y) = y := by
    intro m m' E h1 y hy
    by_cases hyK : y ∈ q '' K
    · obtain ⟨p, hp, rfl⟩ := hyK
      rw [hF m p hp, hF m' _ (h1 p hp hy).1, (h1 p hp hy).2]
    · rw [show F m y = y from if_neg hyK, show F m' y = y from if_neg hyK]
  exact ⟨
    { toFun := fun y => ⟨F μ y, hmem (fun y h => (hD y h).1) (fun p hp h => (hμ p hp h).2.1) y y.2⟩
      invFun := fun y => ⟨F ν y, hmem (fun y h => (hD y h).2) (fun p hp h => (hν p hp h).2.1) y y.2⟩
      left_inv := fun y => Subtype.ext
        (hinv (fun p hp h => ⟨(hμ p hp h).1, (hμ p hp h).2.2⟩) y y.2)
      right_inv := fun y => Subtype.ext
        (hinv (fun p hp h => ⟨(hν p hp h).1, (hν p hp h).2.2⟩) y y.2)
      continuous_toFun := (key hμc (fun p hp h => (hμ p hp h).1) hμB).subtype_mk _
      continuous_invFun := (key hνc (fun p hp h => (hν p hp h).1) hνB).subtype_mk _ },
    fun y hy => if_neg hy, fun y p hp he => (congrArg (F μ) he.symm).trans (hF μ p hp)⟩

/-- A set whose complement is homeomorphic to one with plane faces has plane faces. -/
theorem planeFaces_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Set X} {H : Set Y} (e : (Gᶜ : Set X) ≃ₜ (Hᶜ : Set Y))
    (h : ∀ y ∉ H, Nonempty (connectedComponentIn Hᶜ y ≃ₜ ℝ × ℝ)) :
    ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ) := fun x hx => by
  obtain ⟨φ⟩ := h _ (e ⟨x, hx⟩).2
  have hcomp := e.image_connectedComponentIn (mem_univ (⟨x, hx⟩ : (Gᶜ : Set X)))
  rw [image_univ, e.surjective.range_eq, connectedComponentIn_univ,
    connectedComponentIn_univ] at hcomp
  rw [connectedComponentIn_eq_image (show x ∈ Gᶜ from hx)]
  rw [connectedComponentIn_eq_image (show (e ⟨x, hx⟩).1 ∈ Hᶜ from (e ⟨x, hx⟩).2)] at φ
  exact ⟨(((Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
    ((e.image _).trans (Homeomorph.setCongr hcomp))).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _)).trans φ⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

/-- A band inside the strip is compact. -/
theorem isCompact_closedBand (c : ℝ) : IsCompact (closedBand c) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp => ?_)
  · exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const)
  · have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
    simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
    refine ⟨?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;> nlinarith

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- **Squeezing a half-disc**: what is off its part beyond the diameter is homeomorphic to all of
it, relative to a set with only the boundary there. -/
theorem exists_squeezeCap {w : ℝ} (hw : 0 < w) (hw1 : w < 1) (hwε : w < ε) (b : Bool)
    {S Z : Set Y.sheet.carrier} (hS : (𝓡∂ 2).boundary Y.sheet.carrier ⊆ S)
    (hSb : S ∩ Y.capRegion w b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier)
    (hZ : Disjoint Z (Y.capRegion w b)) :
    Nonempty (↥((S ∪ Z ∪ Y.capRegion 0 b)ᶜ : Set Y.sheet.carrier) ≃ₜ
      ↥((S ∪ Z)ᶜ : Set Y.sheet.carrier)) := by
  set s := side b
  have hs : s * s = 1 := by cases b <;> simp [s, side]
  have hss : ∀ t : ℝ, s * (s * t) = t := fun t => by rw [← mul_assoc, hs, one_mul]
  set K : Set (ℝ × ℝ) := {p ∈ unitDisc | -w ≤ s * p.2}
  have hsub : K ⊆ discCap ε b := fun p hp => ⟨hp.1, (neg_lt_neg hwε).trans_le hp.2⟩
  have hK : IsCompact K := (isCompact_closedBand 1).of_isClosed_subset
    (IsClosed.inter (isClosed_le (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (by fun_prop)
      continuous_const)
      (isClosed_le (g := fun p : ℝ × ℝ => s * p.2) continuous_const (by fun_prop)))
    fun p hp => ⟨hp.1, abs_le.2 (by
      have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
      constructor <;> nlinarith)⟩
  have hq : ContinuousOn (Y.cap b) K := (Y.cap_smooth b).continuousOn.mono hsub
  have hinj : InjOn (Y.cap b) K := fun p hp p' hp' e =>
    (Y.cap_injective b b p p' (hsub hp) (hsub hp') e).2
  have himg : Y.cap b '' K = Y.capRegion w b := rfl
  set O := (Y.cap b ∘ flatCoord) '' {x | -w < s * (flatCoord x).2}
  have hO : IsOpen O := by
    have hd : IsLocalDiffeomorphOn (𝓡∂ 2) (𝓡∂ 2) ∞ (Y.cap b ∘ flatCoord)
        {x | -w < s * (flatCoord x).2} := fun x =>
      flatPt_flatCoord x.1 ▸ Y.isLocalDiffeomorphAt_cap b (p := flatCoord x.1)
        ⟨flatCoord_mem _, (neg_lt_neg hwε).trans x.2⟩
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← hd.isLocalHomeomorphOn.map_nhds_eq hx]
    exact image_mem_map ((isOpen_lt continuous_const (continuous_const.mul
      (continuous_snd.comp contMDiff_flatCoord.continuous))).mem_nhds hx)
  have hOK : O ⊆ Y.cap b '' K := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨flatCoord x, ⟨flatCoord_mem x, le_of_lt hx⟩, rfl⟩
  have hborder : ∀ p ∈ K, Y.cap b p ∉ O → s * p.2 = -w := fun p hp h => le_antisymm
    (not_lt.1 fun hlt => h ⟨flatPt p, by
      show -w < s * (flatCoord (flatPt p)).2
      rwa [flatCoord_flatPt hp.1], congrArg (Y.cap b) (flatCoord_flatPt hp.1)⟩) hp.2
  set R : ℝ × ℝ → ℝ := fun p => √(1 - p.1 ^ 2)
  set lo : ℝ × ℝ → ℝ := fun p => max (-w) (-R p)
  set μ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1, s * (lo p + (s * p.2 - lo p) * (R p - lo p) / (-lo p)))
  set ν : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1, s * (lo p + (s * p.2 - lo p) * (-lo p) / (R p - lo p)))
  -- the points which are off the set and off the part beyond the diameter
  have hin : ∀ p ∈ K, Y.cap b p ∉ S → p.1 ^ 2 + p.2 ^ 2 < 1 := fun p hp h =>
    lt_of_le_of_ne hp.1 fun e => h (hS ((Y.cap_positive b p (hsub hp)).1.2 e))
  have hfact : ∀ p ∈ K, Y.cap b p ∉ S → 0 < R p ∧ lo p ≤ s * p.2 ∧ s * p.2 < R p ∧ lo p < 0 ∧
      R p ^ 2 = 1 - p.1 ^ 2 := fun p hp h => by
    have h1 := hin p hp h
    have hpos : 0 < 1 - p.1 ^ 2 := by nlinarith
    have hR2 : R p ^ 2 = 1 - p.1 ^ 2 := Real.sq_sqrt hpos.le
    have hR : 0 < R p := Real.sqrt_pos.2 hpos
    have hz : |s * p.2| < R p := abs_lt_of_sq_lt_sq (by nlinarith) hR.le
    exact ⟨hR, max_le hp.2 (abs_lt.1 hz).1.le, (abs_lt.1 hz).2,
      max_lt (by linarith) (by linarith), hR2⟩
  have hnotMem : ∀ p ∈ K, p.1 ^ 2 + p.2 ^ 2 < 1 → Y.cap b p ∉ S ∪ Z := by
    rintro p hp h1 (h | h)
    · exact h1.ne ((Y.cap_positive b p (hsub hp)).1.1 (hSb ⟨h, p, hp, rfl⟩))
    · exact disjoint_left.1 hZ h ⟨p, hp, rfl⟩
  have hcap0 : ∀ p ∈ K, Y.cap b p ∈ Y.capRegion 0 b ↔ 0 ≤ s * p.2 := fun p hp => by
    constructor
    · rintro ⟨p', ⟨h1, h2⟩, e⟩
      obtain rfl := (Y.cap_injective b b p' p ⟨h1, by linarith⟩ (hsub hp) e).2
      simpa using h2
    · exact fun h => ⟨p, ⟨hp.1, by linarith⟩, rfl⟩
  have hout : ∀ p ∈ K, Y.cap b p ∈ (S ∪ Z ∪ Y.capRegion 0 b)ᶜ →
      Y.cap b p ∉ S ∧ s * p.2 < 0 := fun p hp h =>
    ⟨fun h' => h (Or.inl (Or.inl h')), not_le.1 fun h' => h (Or.inr ((hcap0 p hp).2 h'))⟩
  have hlo : ∀ p p' : ℝ × ℝ, p.1 = p'.1 → R p = R p' ∧ lo p = lo p' := fun p p' e => by
    simp only [R, lo, e, and_self]
  have hlow : ∀ p, -w ≤ lo p := fun p => le_max_left _ _
  have hlowR : ∀ p, -R p ≤ lo p := fun p => le_max_right _ _
  have hedge : ∀ p ∈ K, Y.cap b p ∉ S → Y.cap b p ∉ O → s * p.2 = lo p := fun p hp h hpO =>
    le_antisymm ((hborder p hp hpO).le.trans (hlow p)) (hfact p hp h).2.1
  have hcR : Continuous R := Real.continuous_sqrt.comp (by fun_prop)
  have hclo : Continuous lo := continuous_const.max hcR.neg
  suffices h : ∃ e : ↥((S ∪ Z ∪ Y.capRegion 0 b)ᶜ : Set Y.sheet.carrier) ≃ₜ
      ↥((S ∪ Z)ᶜ : Set Y.sheet.carrier), (∀ y, y.1 ∉ Y.cap b '' K → (e y).1 = y.1) ∧
      ∀ y, ∀ p ∈ K, Y.cap b p = y.1 → (e y).1 = Y.cap b (μ p) from let ⟨e, _⟩ := h; ⟨e⟩
  refine exists_homeomorph_window hK hq hinj hO hOK (μ := μ) (ν := ν) (fun y hy => ?_) ?_ ?_
    ?_ ?_ ?_ ?_
  · have h0 : y ∉ Y.capRegion 0 b := fun ⟨p, ⟨h1, h2⟩, e⟩ =>
      hy ⟨p, ⟨h1, by linarith⟩, e⟩
    simp only [mem_compl_iff, mem_union, h0, or_false]
  · refine continuous_fst.continuousOn.prodMk (continuousOn_const.mul (hclo.continuousOn.add
      (ContinuousOn.div (by fun_prop) hclo.neg.continuousOn fun p hp => ?_)))
    exact neg_ne_zero.2 (hfact p hp.1 (hout p hp.1 hp.2).1).2.2.2.1.ne
  · refine continuous_fst.continuousOn.prodMk (continuousOn_const.mul (hclo.continuousOn.add
      (ContinuousOn.div (by fun_prop) (hcR.sub hclo).continuousOn fun p hp => ?_)))
    obtain ⟨h1, -, -, h4, -⟩ := hfact p hp.1 fun h => hp.2 (Or.inl h)
    exact sub_ne_zero.2 (h4.trans h1).ne'
  · intro p hp hD
    obtain ⟨hpS, hneg⟩ := hout p hp hD
    obtain ⟨hR, hl, hu, hl0, hR2⟩ := hfact p hp hpS
    set t := lo p + (s * p.2 - lo p) * (R p - lo p) / (-lo p)
    have ht : s * (μ p).2 = t := hss t
    have htdef : t = lo p + (s * p.2 - lo p) * (R p - lo p) / (-lo p) := rfl
    have h1 : lo p ≤ t :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have h2 : t < R p := by
      have : (s * p.2 - lo p) * (R p - lo p) / (-lo p) < R p - lo p := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hsq : p.1 ^ 2 + (s * t) ^ 2 < 1 ∨ t = -R p := by
      rcases ((hlowR p).trans h1).lt_or_eq with h | h
      · left
        nlinarith [hss t, hs]
      · exact Or.inr h.symm
    have hsq' : p.1 ^ 2 + (s * t) ^ 2 < 1 := hsq.resolve_right fun h => by
      have e : s * p.2 = lo p := by
        have : (s * p.2 - lo p) * (R p - lo p) / (-lo p) = 0 := le_antisymm
          (by linarith [hlowR p]) (div_nonneg (mul_nonneg (by linarith) (by linarith))
            (by linarith))
        rcases mul_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right (by linarith)) with h' | h'
          <;> linarith
      have hl' : lo p = -R p := le_antisymm (h ▸ h1) (hlowR p)
      have := hin p hp hpS
      nlinarith [hs]
    have hK' : μ p ∈ K := ⟨hsq'.le, (hlow p).trans (ht.symm ▸ h1)⟩
    refine ⟨hK', hnotMem _ hK' hsq', Prod.ext rfl ?_⟩
    obtain ⟨eR, el⟩ := hlo (μ p) p rfl
    simp only [ν, eR, el, ht]
    have h3 : R p - lo p ≠ 0 := by linarith
    have h4 : -lo p ≠ 0 := by linarith
    calc s * (lo p + (t - lo p) * (-lo p) / (R p - lo p)) = s * (s * p.2) := by
          rw [htdef, add_sub_cancel_left, div_mul_cancel₀ _ h4, mul_div_cancel_right₀ _ h3,
            add_sub_cancel]
      _ = p.2 := hss _
  · intro p hp hD
    have hpS : Y.cap b p ∉ S := fun h => hD (Or.inl h)
    obtain ⟨hR, hl, hu, hl0, hR2⟩ := hfact p hp hpS
    set t := lo p + (s * p.2 - lo p) * (-lo p) / (R p - lo p)
    have ht : s * (ν p).2 = t := hss t
    have htdef : t = lo p + (s * p.2 - lo p) * (-lo p) / (R p - lo p) := rfl
    have h1 : lo p ≤ t :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have h2 : t < 0 := by
      have : (s * p.2 - lo p) * (-lo p) / (R p - lo p) < -lo p := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hsq' : p.1 ^ 2 + (s * t) ^ 2 < 1 := by
      rcases ((hlowR p).trans h1).lt_or_eq with h | h
      · nlinarith [hs]
      · have e : s * p.2 = lo p := by
          have : (s * p.2 - lo p) * (-lo p) / (R p - lo p) = 0 := le_antisymm
            (by linarith [hlowR p]) (div_nonneg (mul_nonneg (by linarith) (by linarith))
              (by linarith))
          rcases mul_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right (by linarith)) with h' | h'
            <;> linarith
        have hl' : lo p = -R p := le_antisymm (h.symm ▸ h1) (hlowR p)
        have := hin p hp hpS
        nlinarith [hs]
    have hK' : ν p ∈ K := ⟨hsq'.le, (hlow p).trans (ht.symm ▸ h1)⟩
    refine ⟨hK', fun h => ?_, Prod.ext rfl ?_⟩
    · rcases h with h | h
      · exact hnotMem _ hK' hsq' h
      · exact absurd ((hcap0 _ hK').1 h) (not_le.2 (ht.symm ▸ h2))
    obtain ⟨eR, el⟩ := hlo (ν p) p rfl
    simp only [μ, eR, el, ht]
    have h3 : R p - lo p ≠ 0 := by linarith
    have h4 : -lo p ≠ 0 := by linarith
    calc s * (lo p + (t - lo p) * (R p - lo p) / (-lo p)) = s * (s * p.2) := by
          rw [htdef, add_sub_cancel_left, div_mul_cancel₀ _ h3, mul_div_cancel_right₀ _ h4,
            add_sub_cancel]
      _ = p.2 := hss _
  · intro p hp hD hpO
    obtain ⟨hpS, -⟩ := hout p hp hD
    refine Prod.ext rfl ?_
    simp only [μ, hedge p hp hpS hpO, sub_self, zero_mul, zero_div, add_zero]
    rw [← hedge p hp hpS hpO]
    exact hss _
  · intro p hp hD hpO
    have hpS : Y.cap b p ∉ S := fun h => hD (Or.inl h)
    refine Prod.ext rfl ?_
    simp only [ν, hedge p hp hpS hpO, sub_self, zero_mul, zero_div, add_zero]
    rw [← hedge p hp hpS hpO]
    exact hss _

end IntervalCut

/-- The level of the edge of height `e` over a point of the diameter. -/
def chordHeight (b : ℝ) (e : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ 2 / 5 then b * (20 - e (25 * x + 20)) / 40 else 0

theorem stripPoint_edge (b : ℝ) (e : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc (10 : ℝ) 30) :
    stripPoint b (u, e u) = ((u - 20) / 25, chordHeight b e ((u - 20) / 25)) := by
  have h : |(u - 20) / 25| ≤ 2 / 5 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [chordHeight, if_pos h, mul_div_cancel₀ _ (by norm_num : (25 : ℝ) ≠ 0), sub_add_cancel]
  rfl

theorem IsEdgeHeight.continuous_chordHeight {e : ℝ → ℝ} (he : IsEdgeHeight e) (b : ℝ) :
    Continuous (chordHeight b e) := by
  have hc := he.smooth.continuous
  refine Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const
    fun x hx => ?_
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2 / 5)).1 hx with rfl | rfl <;> norm_num [he.ends]

theorem IsEdgeHeight.abs_chordHeight_le {e : ℝ → ℝ} (he : IsEdgeHeight e) {b : ℝ} (hb : 0 ≤ b)
    (x : ℝ) : |chordHeight b e x| ≤ b / 2 := by
  unfold chordHeight
  split_ifs
  · obtain ⟨h1, h2⟩ := he.mem (25 * x + 20)
    rw [abs_le]
    constructor <;> nlinarith
  · simpa using div_nonneg hb two_pos.le

namespace IsChordCollar

variable {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ : ℝ} (hc : IsChordCollar f c r a φ₁)
  (hf : IsIntervalCollar X f ε M N) (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε)

include hc hf hr hφ₁ in
/-- The interval is moved onto its part between the lines `x = ±2/5`. -/
theorem exists_push_chord {x : ℝ} (hx : x ^ 2 ≤ 1) :
    ∃ x' : ℝ, |x'| ≤ 2 / 5 ∧ c.push (f (x, 0)) = f (x', 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-φ₁) φ₁ := ⟨by linarith [hφ₁.1], hφ₁.1.le⟩
  have hz : ((x, 0) : ℝ × ℝ) ∈ unitDisc := by
    show x ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    linarith
  have hz2 : |((x, 0) : ℝ × ℝ).2| ≤ φ₁ / 8 := by
    show |(0 : ℝ)| ≤ _
    rw [abs_zero]
    linarith [hφ₁.1]
  have hstrip : ((x, 0) : ℝ × ℝ) ∈ discStrip ε := ⟨hz, hz2.trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩
  have hr0 : r 0 = 2 / 5 := by simpa using hr.straight 0 (by norm_num)
  obtain ⟨bottom, hb, honly⟩ := hc.lines
  by_cases hl : ∃ t ∈ Icc (0 : ℝ) 4, ∃ m, c.point t m = f (x, 0)
  · obtain ⟨t, ht, m, he⟩ := hl
    obtain ⟨s, φ, hφ, rfl⟩ := honly t ⟨ht.1, ht.2.trans hc.depth.1.1⟩ m _ hz hz2 he
    rw [hb s t ⟨ht.1, ht.2.trans hc.depth.1.1⟩ φ hφ] at he
    have hsin : radiusAt (r φ) t * Real.sin φ = 0 :=
      congrArg Prod.snd (hf.injOn (endPolar_mem_strip hr hφ₁ s ht.1 hφ) hstrip he)
    have hφ0 : φ = 0 := by
      have hφ1 : |φ| < 1 := (abs_le.2 hφ).trans_lt (hφ₁.2.trans hf.width.2)
      have hπ := Real.two_le_pi
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.1 hφ1).1])
        (by linarith [(abs_lt.1 hφ1).2])).1 ((mul_eq_zero.1 hsin).resolve_left
          (radiusAt_pos (radius_mem hr φ) t).ne')
    subst hφ0
    have ht' : BoundaryCollar.shift t ∈ Icc (1 : ℝ) a :=
      ⟨BoundaryCollar.one_le_shift ht.1, ((BoundaryCollar.strictMono_shift.monotone ht.2).trans_eq
        (BoundaryCollar.shift_of_ge (by norm_num))).trans hc.depth.1.1⟩
    have hR := radiusAt_mem hr (zero_le_one.trans ht'.1) 0
    refine ⟨side s * radiusAt (r 0) (BoundaryCollar.shift t), ?_, ?_⟩
    · rw [abs_mul, show |side s| = 1 by cases s <;> simp [side], one_mul,
        abs_of_nonneg (by linarith [hR.1])]
      refine ((strictAnti_radiusAt (radius_mem hr 0)).antitone ht'.1).trans ?_
      rw [radiusAt_of_le (radius_mem hr 0) le_rfl, hr0]
      norm_num
    · rw [← he, ← hb s t ⟨ht.1, ht.2.trans hc.depth.1.1⟩ 0 h0, c.push_point ht.1,
        hb s _ ⟨zero_le_one.trans ht'.1, ht'.2⟩ 0 h0]
      congr 1
      simp [endPolar]
  · push Not at hl
    refine ⟨x, not_lt.1 fun hlt => ?_, c.push_eq_self fun p hp he => hl _
      ⟨Manifold.halfLineCoord_nonneg _, hp⟩ p.2 ((congrArg c.map
        (show (Manifold.halfLineMk (Manifold.halfLineCoord p.1), p.2) = p from
          Prod.ext (Manifold.halfLineMk_coord _) rfl)).trans he)⟩
    have hx1 : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 hx
    set t := (1 - |x|) * (5 / 3) with htdef
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity [sub_nonneg.2 hx1], by linarith⟩
    refine hl t ⟨ht.1, ht.2.trans (by norm_num)⟩ (bottom (decide (0 ≤ x)) 0) ?_
    rw [hb _ t ⟨ht.1, ht.2.trans (by linarith [hc.depth.1.1])⟩ 0 h0,
      radiusAt_of_le (radius_mem hr 0) ht.2, hr0, htdef]
    congr 1
    rcases le_or_gt 0 x with h | h
    · simp [endPolar, side, h, abs_of_nonneg h]
      ring
    · simp [endPolar, side, not_le.2 h, abs_of_neg h]
      ring

include hc hf hr hφ₁ in
/-- **A homeomorphism of the sheet takes the interval onto the edge** and fixes the boundary and
what the collar moves outside the strip of half width `φ₁ / 50`. -/
theorem exists_edgeMove {e : ℝ → ℝ} (he : IsEdgeHeight e) {b : ℝ} (hb : b ∈ Ioc 0 (φ₁ / 100)) :
    ∃ T : X.carrier ≃ₜ X.carrier, T '' (f '' chord) = edgeArc f c b e ∧
      (∀ x ∈ (𝓡∂ 2).boundary X.carrier, T x = x) ∧
      ∀ x, c.push x ∉ f '' closedBand (φ₁ / 50) → T x = x := by
  classical
  obtain ⟨hφ0, hφε⟩ := hφ₁
  obtain ⟨hε, hε1⟩ := hf.width
  set w := φ₁ / 50 with hwdef
  have hw8 : w ≤ φ₁ / 8 := by linarith
  set g := chordHeight b e
  have hgc : Continuous g := he.continuous_chordHeight b
  have hgw : ∀ x, |g x| < w := fun x =>
    (he.abs_chordHeight_le hb.1.le x).trans_lt (by linarith [hb.2])
  have hg0 : ∀ x, 2 / 5 ≤ |x| → g x = 0 := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [show g x = b * (20 - e (25 * x + 20)) / 40 from if_pos h.ge]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2 / 5)).1 h.symm with rfl | rfl <;>
        norm_num [he.ends]
  set μ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + g p.1 * (1 - |p.2| / w))
  set ν : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1, if g p.1 ≤ p.2 then (p.2 - g p.1) / (1 - g p.1 / w) else (p.2 - g p.1) / (1 + g p.1 / w))
  have hw : 0 < w := by linarith
  have hden : ∀ x, 0 < 1 - g x / w ∧ 0 < 1 + g x / w := fun x => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hgw x)
    constructor
    · rw [sub_pos, div_lt_one hw]
      exact h2
    · have : -1 < g x / w := by
        rw [lt_div_iff₀ hw]
        linarith
      linarith
  have hmemK : ∀ p ∈ closedBand w, ∀ v : ℝ, |v| ≤ w → (|p.1| ≤ 2 / 5 ∨ v = p.2) →
      (p.1, v) ∈ closedBand w := fun p hp v hv h => by
    refine ⟨?_, hv⟩
    show p.1 ^ 2 + v ^ 2 ≤ 1
    rcases h with h | rfl
    · have h1 : p.1 ^ 2 ≤ (2 / 5) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
      have h2 : v ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hv).1])
        (by linarith [(abs_le.1 hv).2])
      linarith
    · exact hp.1
  have hfix : ∀ p : ℝ × ℝ, g p.1 = 0 → μ p = p ∧ ν p = p := fun p h => by
    simp [μ, ν, h]
  have hμν : ∀ p ∈ closedBand w, μ p ∈ closedBand w ∧ ν (μ p) = p := fun p hp => by
    by_cases hx : |p.1| < 2 / 5
    swap
    · obtain ⟨h1, h2⟩ := hfix p (hg0 _ (not_lt.1 hx))
      exact ⟨h1.symm ▸ hp, by rw [h1, h2]⟩
    obtain ⟨hd1, hd2⟩ := hden p.1
    obtain ⟨hl, hu⟩ := abs_le.1 hp.2
    set G := g p.1
    rcases le_or_gt 0 p.2 with hz | hz
    · have he' : G * (1 - |p.2| / w) = G - p.2 * (G / w) := by rw [abs_of_nonneg hz]; ring
      have h1 : p.2 + G * (1 - |p.2| / w) - G = p.2 * (1 - G / w) := by rw [he']; ring
      have h2 : 0 ≤ p.2 * (1 - G / w) := mul_nonneg hz hd1.le
      have h3 : p.2 + G * (1 - |p.2| / w) - w = (p.2 - w) * (1 - G / w) := by
        rw [he']
        field_simp
        ring
      refine ⟨hmemK p hp _ (abs_le.2 ⟨?_, ?_⟩) (.inl hx.le), Prod.ext rfl ?_⟩
      · linarith [(abs_lt.1 (hgw p.1)).1]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu) hd1.le]
      · show (if G ≤ p.2 + G * (1 - |p.2| / w) then _ else _) = p.2
        rw [if_pos (by linarith), h1, mul_div_cancel_right₀ _ hd1.ne']
    · have he' : G * (1 - |p.2| / w) = G + p.2 * (G / w) := by rw [abs_of_neg hz]; ring
      have h1 : p.2 + G * (1 - |p.2| / w) - G = p.2 * (1 + G / w) := by rw [he']; ring
      have h2 : p.2 * (1 + G / w) < 0 := mul_neg_of_neg_of_pos hz hd2
      have h3 : p.2 + G * (1 - |p.2| / w) + w = (p.2 + w) * (1 + G / w) := by
        rw [he']
        field_simp
        ring
      refine ⟨hmemK p hp _ (abs_le.2 ⟨?_, ?_⟩) (.inl hx.le), Prod.ext rfl ?_⟩
      · nlinarith [mul_nonneg (show 0 ≤ p.2 + w by linarith) hd2.le]
      · linarith [(abs_lt.1 (hgw p.1)).2]
      · show (if G ≤ p.2 + G * (1 - |p.2| / w) then _ else _) = p.2
        rw [if_neg (by linarith), h1, mul_div_cancel_right₀ _ hd2.ne']
  have hνμ : ∀ p ∈ closedBand w, ν p ∈ closedBand w ∧ μ (ν p) = p := fun p hp => by
    by_cases hx : |p.1| < 2 / 5
    swap
    · obtain ⟨h1, h2⟩ := hfix p (hg0 _ (not_lt.1 hx))
      exact ⟨h2.symm ▸ hp, by rw [h2, h1]⟩
    obtain ⟨hd1, hd2⟩ := hden p.1
    obtain ⟨hl, hu⟩ := abs_le.1 hp.2
    set G := g p.1
    obtain ⟨hGl, hGu⟩ := abs_lt.1 (hgw p.1)
    by_cases hz : G ≤ p.2
    · set v := (p.2 - G) / (1 - G / w)
      have hν' : ν p = (p.1, v) := Prod.ext rfl (if_pos hz)
      have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.2 hz) hd1.le
      have hv1 : v ≤ w := by
        rw [div_le_iff₀ hd1, mul_sub, mul_one, mul_div_cancel₀ _ hw.ne']
        linarith
      rw [hν']
      refine ⟨hmemK p hp v (abs_le.2 ⟨by linarith, hv1⟩) (.inl hx.le), Prod.ext rfl ?_⟩
      show v + G * (1 - |v| / w) = p.2
      rw [abs_of_nonneg hv0, show v + G * (1 - v / w) = v * (1 - G / w) + G by ring,
        div_mul_cancel₀ _ hd1.ne', sub_add_cancel]
    · set v := (p.2 - G) / (1 + G / w)
      have hν' : ν p = (p.1, v) := Prod.ext rfl (if_neg hz)
      have hv0 : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
      have hv1 : -w ≤ v := by
        rw [le_div_iff₀ hd2, neg_mul, mul_add, mul_one, mul_div_cancel₀ _ hw.ne']
        linarith
      rw [hν']
      refine ⟨hmemK p hp v (abs_le.2 ⟨hv1, by linarith⟩) (.inl hx.le), Prod.ext rfl ?_⟩
      show v + G * (1 - |v| / w) = p.2
      rw [abs_of_nonpos hv0, show v + G * (1 - -v / w) = v * (1 + G / w) + G by ring,
        div_mul_cancel₀ _ hd2.ne', sub_add_cancel]
  have hsub : closedBand w ⊆ discStrip ε := fun p hp => ⟨hp.1, hp.2.trans_lt (by linarith)⟩
  set O := (f ∘ flatCoord) '' {x | |(flatCoord x).2| < w}
  have hO : IsOpen O := by
    have hd : IsLocalDiffeomorphOn (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ flatCoord)
        {x | |(flatCoord x).2| < w} := fun x => (hf.spec (x.2.trans (by linarith))).1
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← hd.isLocalHomeomorphOn.map_nhds_eq hx]
    exact image_mem_map ((isOpen_lt (continuous_abs.comp (continuous_snd.comp
      contMDiff_flatCoord.continuous)) continuous_const).mem_nhds hx)
  have hOK : O ⊆ f '' closedBand w := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨flatCoord x, ⟨flatCoord_mem x, le_of_lt hx⟩, rfl⟩
  have hborder : ∀ p ∈ closedBand w, f p ∉ O → μ p = p ∧ ν p = p := fun p hp h => by
    have e1 : |p.2| = w := le_antisymm hp.2 (not_lt.1 fun hlt => h ⟨flatPt p, by
      show |(flatCoord (flatPt p)).2| < w
      rwa [flatCoord_flatPt hp.1], congrArg f (flatCoord_flatPt hp.1)⟩)
    have e2 : μ p = p := Prod.ext rfl (by simp [μ, e1, div_self hw.ne'])
    exact ⟨e2, (congrArg ν e2.symm).trans (hμν p hp).2⟩
  obtain ⟨S₀, hS₀, hSμ⟩ := exists_homeomorph_window (isCompact_closedBand w)
    (hf.contMDiffOn.continuousOn.mono hsub) (hf.injOn.mono hsub) hO hOK (D := univ) (D' := univ)
    (fun _ _ => Iff.rfl) (μ := μ) (ν := ν) (by fun_prop)
    (Continuous.continuousOn (continuous_fst.prodMk (Continuous.if_le
      (Continuous.div (by fun_prop) (by fun_prop) fun p => (hden p.1).1.ne')
      (Continuous.div (by fun_prop) (by fun_prop) fun p => (hden p.1).2.ne')
      (hgc.comp continuous_fst) continuous_snd fun p hp => by simp [hp])))
    (fun p hp _ => ⟨(hμν p hp).1, mem_univ _, (hμν p hp).2⟩)
    (fun p hp _ => ⟨(hνμ p hp).1, mem_univ _, (hνμ p hp).2⟩)
    (fun p hp _ h => (hborder p hp h).1) (fun p hp _ h => (hborder p hp h).2)
  set S := (Homeomorph.Set.univ X.carrier).symm.trans (S₀.trans (Homeomorph.Set.univ X.carrier))
  have hSout : ∀ y ∉ f '' closedBand w, S y = y := fun y hy => hS₀ ⟨y, mem_univ y⟩ hy
  have hSin : ∀ p ∈ closedBand w, S (f p) = f (μ p) := fun p hp =>
    hSμ ⟨f p, mem_univ _⟩ p hp rfl
  -- the homeomorphism fixes what the collar reaches, or keeps it there
  have hrange : ∀ y, y ∈ range c.push ↔ S y ∈ range c.push := fun y => by
    by_cases hy : y ∈ f '' closedBand w
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hSin p hp]
      by_cases hx : |p.1| < 2 / 5
      · exact iff_of_true (hc.mem_range_push hf hr ⟨hφ0, hφε⟩ hp.1 (hp.2.trans hw8) hx.le)
          (hc.mem_range_push hf hr ⟨hφ0, hφε⟩ (hμν p hp).1.1 ((hμν p hp).1.2.trans hw8) hx.le)
      · rw [(hfix p (hg0 _ (not_lt.1 hx))).1]
    · rw [hSout y hy]
  let E : X.carrier ≃ₜ range c.push :=
    ((c.contMDiff_push.continuous.isClosedEmbedding c.injective_push).isEmbedding).toHomeomorph
  set T := E.trans ((S.subtype hrange).trans E.symm)
  have hT : ∀ x, c.push (T x) = S (c.push x) := fun x =>
    congrArg Subtype.val (E.apply_symm_apply ((S.subtype hrange) (E x)))
  have hchord : ∀ x' : ℝ, |x'| ≤ 2 / 5 → ((x', 0) : ℝ × ℝ) ∈ closedBand w := fun x' hx' => by
    refine ⟨?_, show |(0 : ℝ)| ≤ w by rw [abs_zero]; exact hw.le⟩
    show x' ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    nlinarith [(abs_le.1 hx').1, (abs_le.1 hx').2]
  have hSchord : ∀ x' : ℝ, |x'| ≤ 2 / 5 → S (f (x', 0)) = f (x', g x') := fun x' hx' => by
    rw [hSin _ (hchord x' hx')]
    simp [μ]
  refine ⟨T, ?_, fun x hx => c.injective_push ?_,
    fun x hx => c.injective_push ((hT x).trans (hSout _ hx))⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨⟨x, z⟩, ⟨hx, rfl⟩, rfl⟩, rfl⟩
      have hx1 : x ^ 2 ≤ 1 := by nlinarith [show x ^ 2 + (0 : ℝ) ^ 2 ≤ 1 from hx]
      obtain ⟨x', hx', he'⟩ := hc.exists_push_chord hf hr ⟨hφ0, hφε⟩ hx1
      have hu : 25 * x' + 20 ∈ Icc (10 : ℝ) 30 :=
        ⟨by linarith [(abs_le.1 hx').1], by linarith [(abs_le.1 hx').2]⟩
      refine ⟨25 * x' + 20, hu, ?_⟩
      rw [hT, he', hSchord x' hx']
      show f (stripPoint b (25 * x' + 20, e (25 * x' + 20))) = _
      rw [stripPoint_edge b e hu, add_sub_cancel_right, mul_div_cancel_left₀ _ (by norm_num)]
    · rintro ⟨u, hu, h⟩
      have hx' : |(u - 20) / 25| ≤ 2 / 5 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      set x' := (u - 20) / 25
      obtain ⟨hz, hz2⟩ := hchord x' hx'
      obtain ⟨x₀, hx₀⟩ := hc.mem_range_push hf hr ⟨hφ0, hφε⟩ hz (hz2.trans hw8) hx'
      obtain ⟨z, hz', hz0, rfl⟩ := hc.exists_eq_of_push_eq hf hr ⟨hφ0, hφε⟩ hz (hz2.trans hw8) hx₀
      have hz0' : z.2 = 0 := abs_nonpos_iff.1 (hz0.trans (by simp))
      refine ⟨f z, ⟨z, ⟨hz', hz0'⟩, rfl⟩, c.injective_push ?_⟩
      rw [hT, hx₀, hSchord x' hx', ← h]
      show f (x', g x') = f (stripPoint b (u, e u))
      rw [stripPoint_edge b e hu]
  · rw [hT]
    by_cases hy : c.push x ∈ f '' closedBand w
    · obtain ⟨p, hp, he'⟩ := hy
      have h1 := hc.abs_fst_of_push_boundary hf hr ⟨hφ0, hφε⟩ hx hp.1 (hp.2.trans hw8) he'.symm
      rw [← he', hSin p hp, (hfix p (hg0 _ h1.ge)).1]
    · exact hSout _ hy

end IsChordCollar

namespace IntervalCut

/-- **The faces on the uncut sheet** of a set of the cut sheet which has only the boundary in the
half-discs, with the edge across the interval, are planes. -/
theorem uncut_faces (Y : IntervalCut X f ε M N U U' ψ ψ') (hf : IsIntervalCollar X f ε M N)
    (P : SheetPatch Y.sheet X) (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) {c : BoundaryCollar X.carrier}
    {r : ℝ → ℝ} (hr : IsLineRadius r) {a φ₁ : ℝ} (hc : IsChordCollar f c r a φ₁)
    {G : Set Y.sheet.carrier} (hGb : (𝓡∂ 2).boundary Y.sheet.carrier ⊆ G) {c₀ : ℝ} (hφ₁ : 0 < φ₁)
    (hc₀ : φ₁ ≤ c₀) (hc₀ε : c₀ < ε)
    (hG : ∀ b, G ∩ Y.capRegion c₀ b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier)
    (hfaces : ∀ y ∉ G, Nonempty (connectedComponentIn Gᶜ y ≃ₜ ℝ × ℝ))
    {e : ℝ → ℝ} (he : IsEdgeHeight e) {b : ℝ} (hb : b ∈ Ioc 0 (φ₁ / 100)) :
    ∀ x ∉ P.toPart '' (G ∩ P.toPart.source) ∪ (𝓡∂ 2).boundary X.carrier ∪ edgeArc f c b e,
      Nonempty (connectedComponentIn
        (P.toPart '' (G ∩ P.toPart.source) ∪ (𝓡∂ 2).boundary X.carrier ∪ edgeArc f c b e)ᶜ x
          ≃ₜ ℝ × ℝ) := by
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨T, hTchord, hTb, hTout⟩ :=
    hc.exists_edgeMove hf hr ⟨hφ₁, hc₀.trans_lt hc₀ε⟩ he hb
  set G₀ := P.toPart '' (G ∩ P.toPart.source)
  have hsrc : ∀ x ∉ f '' chord, Y.rest x ∈ P.toPart.source := fun x hx => by
    rw [hPs, ← Y.image_rest_eq hf]
    exact mem_image_of_mem _ hx
  have hrest : ∀ y ∈ P.toPart.source, ∃ x ∉ f '' chord, Y.rest x = y := fun y hy => by
    rw [hPs, ← Y.image_rest_eq hf] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  have hG₀ : ∀ x ∈ G₀, T x = x := by
    rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hrest y hys
    rw [hP x hx]
    by_cases hband : c.push x ∈ f '' closedBand (φ₁ / 50)
    swap
    · exact hTout x hband
    obtain ⟨z, hz, he'⟩ := hband
    obtain ⟨z', hz', hz'2, rfl⟩ := hc.exists_eq_of_push_eq hf hr ⟨hφ₁, hc₀.trans_lt hc₀ε⟩ hz.1
      (hz.2.trans (by linarith)) he'.symm
    have hne : z'.2 ≠ 0 := fun h => hx ⟨z', ⟨hz', h⟩, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', side b' * z'.2 < 0 := by
      rcases hne.lt_or_gt with h | h
      exacts [⟨true, by simpa [side] using h⟩, ⟨false, by simpa [side] using h⟩]
    have hmem : -c₀ ≤ side b' * z'.2 := by
      have h1 : |z'.2| ≤ c₀ := by linarith [hz.2]
      cases b' <;> simp [side] <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    have hcap : Y.rest (f z') = Y.cap b' z' :=
      (Y.overlap _ hx b' z' ⟨hz', (neg_lt_neg hc₀ε).trans_le hmem⟩).2 ⟨hb', rfl⟩
    exact hTb _ ((Y.rest_smooth _ hx).2.2.1 (hG b' ⟨hy, z', ⟨hz', hmem⟩, hcap.symm⟩))
  have hfix : EqOn T id (G₀ ∪ (𝓡∂ 2).boundary X.carrier) := fun x hx => hx.elim (hG₀ x) (hTb x)
  have himg : T '' (G₀ ∪ (𝓡∂ 2).boundary X.carrier ∪ f '' chord)ᶜ =
      (G₀ ∪ (𝓡∂ 2).boundary X.carrier ∪ edgeArc f c b e)ᶜ := by
    rw [image_compl_eq T.bijective, image_union, hTchord, hfix.image_eq, image_id]
  refine planeFaces_of_homeomorph ((Homeomorph.setCongr himg.symm).trans (T.image _).symm) ?_
  -- off the interval: the cut sheet off the half-discs
  have hside : P.toPart '' (G ∪ ⋃ b, Y.capRegion 0 b)ᶜ =
      (G₀ ∪ (𝓡∂ 2).boundary X.carrier ∪ f '' chord)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hys : y ∈ P.toPart.source := hPs.symm ▸ fun h => hy (Or.inr h)
      have hyG : y ∉ G := fun h => hy (Or.inl h)
      rintro ((⟨y', ⟨hy', hys'⟩, e'⟩ | h) | h)
      · exact hyG (P.toPart.injOn hys' hys e' ▸ hy')
      · exact hyG (hGb ((P.boundary_iff y hys).1 h))
      · obtain ⟨x, hx, rfl⟩ := hrest y hys
        exact hx (hP x hx ▸ h)
    · intro hx
      have hxc : x ∉ f '' chord := fun h => hx (Or.inr h)
      refine ⟨Y.rest x, ?_, hP x hxc⟩
      rintro (h | h)
      · exact hx (Or.inl (Or.inl ⟨_, ⟨h, hsrc x hxc⟩, hP x hxc⟩))
      · exact (hPs ▸ hsrc x hxc : Y.rest x ∈ (⋃ b, Y.capRegion 0 b)ᶜ) h
  have hsub : (G ∪ ⋃ b, Y.capRegion 0 b)ᶜ ⊆ P.toPart.source := fun y hy =>
    hPs.symm ▸ fun h => hy (Or.inr h)
  refine planeFaces_of_homeomorph (P.toPart.homeomorphOfImageSubsetSource hsub hside).symm ?_
  -- the half-discs squeezed
  have hc₀0 : 0 < c₀ := hφ₁.trans_le hc₀
  have hc₀1 : c₀ < 1 := hc₀ε.trans hε1
  obtain ⟨e₁⟩ := Y.exists_squeezeCap hc₀0 hc₀1 hc₀ε true hGb (hG true)
    (Z := Y.capRegion 0 false) (disjoint_left.2 fun y ⟨p, hp, e1⟩ ⟨p', hp', e2⟩ =>
      Bool.false_ne_true (Y.cap_injective _ _ p p' ⟨hp.1, by linarith [hp.2]⟩
        ⟨hp'.1, by linarith [hp'.2]⟩ (e1.trans e2.symm)).1)
  obtain ⟨e₂⟩ := Y.exists_squeezeCap hc₀0 hc₀1 hc₀ε false hGb (hG false) (Z := ∅)
    (empty_disjoint _)
  refine planeFaces_of_homeomorph ?_ hfaces
  refine (Homeomorph.setCongr ?_).trans (e₁.trans ((Homeomorph.setCongr ?_).trans
    (e₂.trans (Homeomorph.setCongr ?_))))
  · ext y
    simp [and_assoc]
  all_goals rw [union_empty]

end IntervalCut

end DefectTQFT.FRS

end
