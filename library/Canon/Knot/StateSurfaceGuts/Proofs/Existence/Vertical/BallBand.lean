/-
A chart of a ball from squares covering its sphere off two parts of the pattern.
-/
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Blocks
import Canon.Lemmas.SkeinStructure.Guts.BallCharts
import Canon.Lemmas.SkeinStructure.Guts.BandChains

/-!
# A ball with a band of squares

Let the pattern meet a ball in two connected parts of its sphere and let squares from one part to
the other cover the rest of the sphere, any two meeting in whole vertical sides only.  By
invariance of domain every side lies on a second square, so a cycle of squares is a band.  The two
parts lie in the discs beside the band, so every square belongs to it and the discs are the parts.
Hence the ball is a product of a disc and an interval with the parts at the ends and with each
square over an arc of the rim.

## Main results

* `SkeinStructure.Guts.exists_ballChart_of_squares`
-/

open Set Topology Metric BallCut
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K T P : Set X}

/-- A square in the sphere of a ball is not a neighbourhood of a point of its vertical side. -/
private theorem range_square_notMem_nhdsWithin (hK : IsBallPair (ℂ × ℝ) K T)
    {R : C(I × I, X)} (hR : Function.Injective R) (hRS : ∀ p, R p ∈ K ∩ T) {e u : I}
    (he : e = 0 ∨ e = 1) : range R ∉ 𝓝[K ∩ T] R (e, u) := by
  intro hnhds
  obtain ⟨N, hN, hxN, hNR⟩ := mem_nhdsWithin.1 hnhds
  obtain ⟨ι, hι, hιr⟩ := exists_sphereParam hK
  obtain ⟨v, hv⟩ : ∃ v : I, v ≠ u := exists_ne u
  obtain ⟨q, hq⟩ : R (e, u) ∈ range ι := hιr ▸ hRS _
  obtain ⟨o, ho⟩ : R (e, v) ∈ range ι := hιr ▸ hRS _
  have hqo : q ≠ o := fun h => hv (congrArg Prod.snd (hR (ho.symm.trans (h ▸ hq)))).symm.symm
  obtain ⟨Φ, hΦs, -⟩ := exists_planeChart o
  -- the plane near the point, read in the square
  have hsub : ι ⁻¹' N ∩ Φ.source ⊆ Φ.source := inter_subset_right
  set U : Set ℂ := Φ '' (ι ⁻¹' N ∩ Φ.source) with hU
  have hUo : IsOpen U :=
    Φ.isOpen_image_of_subset_source ((hN.preimage hι.continuous).inter Φ.open_source) hsub
  have hUR : ∀ w ∈ U, ι (Φ.symm w) ∈ range R := by
    rintro _ ⟨y, ⟨hyN, hys⟩, rfl⟩
    rw [Φ.left_inv hys]
    exact hNR ⟨hyN, hιr ▸ mem_range_self y⟩
  have hUt : U ⊆ Φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact Φ.map_source hy.2
  let h := (R.continuous.isClosedEmbedding hR).isEmbedding.toHomeomorph
  classical
  let f : ℂ → ℂ := fun w => if hw : ι (Φ.symm w) ∈ range R then
    ((h.symm ⟨_, hw⟩).1 : ℝ) + ((h.symm ⟨_, hw⟩).2 : ℝ) * Complex.I else 0
  have hfc : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict f = fun w : U => (((h.symm ⟨_, hUR w w.2⟩).1 : ℝ) : ℂ) +
        ((h.symm ⟨_, hUR w w.2⟩).2 : ℝ) * Complex.I := funext fun w => dif_pos (hUR w w.2)
    rw [this]
    have hc : Continuous fun w : U => h.symm ⟨_, hUR w w.2⟩ :=
      h.symm.continuous.comp ((hι.continuous.comp_continuousOn
        (Φ.continuousOn_symm.mono hUt)).domRestrict.subtype_mk _)
    fun_prop
  have hfi : InjOn f U := by
    intro w hw w' hw' h'
    simp only [f, dif_pos (hUR w hw), dif_pos (hUR w' hw')] at h'
    have h1 := congrArg Complex.re h'
    have h2 := congrArg Complex.im h'
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add] at h1 h2
    have := congrArg Subtype.val (h.symm.injective
      (Prod.ext (Subtype.ext h1) (Subtype.ext h2) :
        h.symm ⟨_, hUR w hw⟩ = h.symm ⟨_, hUR w' hw'⟩))
    exact Φ.symm.injOn (hUt hw) (hUt hw') (hι.injective this)
  have hre : Complex.re '' (f '' U) ⊆ Icc 0 1 := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    simp only [f, dif_pos (hUR w hw)]
    simp
  have hopen : IsOpen (Complex.re '' (f '' U)) :=
    Complex.isOpenMap_re _ (Port.isOpen_image_of_continuousOn_injOn hUo hfc hfi)
  have hmem : ((e : ℝ)) ∈ Complex.re '' (f '' U) := by
    have hqU : Φ q ∈ U := ⟨q, ⟨by rw [mem_preimage, hq]; exact hxN, by simpa [hΦs] using hqo⟩, rfl⟩
    refine ⟨_, ⟨_, hqU, rfl⟩, ?_⟩
    have hval : h.symm ⟨_, hUR _ hqU⟩ = (e, u) := by
      rw [Homeomorph.symm_apply_eq]
      refine Subtype.ext ?_
      change ι (Φ.symm (Φ q)) = R (e, u)
      rw [Φ.left_inv (by simpa [hΦs] using hqo), hq]
    simp only [f, dif_pos (hUR _ hqU), hval]
    simp
  have := hopen.subset_interior_iff.2 hre hmem
  rw [interior_Icc] at this
  rcases he with rfl | rfl <;> simp at this

/-- The sphere of the cylinder maps to itself with the side shrunk to its middle half. -/
private theorem exists_sphere_shrink :
    ∃ r : ℂ × ℝ → ℂ × ℝ, Continuous r ∧ InjOn r (sphere 0 1) ∧
      MapsTo r (sphere 0 1) (sphere 0 1) ∧ (∀ z t, ‖z‖ = 1 → r (z, t) = (z, t / 2)) ∧
      ∀ z t, ‖z‖ ≤ 1 → |t| = 1 → 1 / 2 ≤ t * (r (z, t)).2 := by
  let r : ℂ × ℝ → ℂ × ℝ := fun p =>
    ((2 / max 1 (2 * ‖p.1‖)) • p.1, p.2 * (1 - max 0 (‖p.1‖ - 1 / 2)))
  let s : ℂ × ℝ → ℂ × ℝ := fun p =>
    ((3 / 2 - max (1 / 2) |p.2|) • p.1, max (-1) (min 1 (2 * p.2)))
  have hside : ∀ z t, ‖z‖ = 1 → r (z, t) = (z, t / 2) := fun z t hz => by
    simp only [r, hz]
    norm_num
    ring
  have hsmall : ∀ z t, ‖z‖ ≤ 1 / 2 → r (z, t) = ((2 : ℝ) • z, t) := fun z t hz => by
    simp only [r, max_eq_left (show 2 * ‖z‖ ≤ 1 by linarith),
      max_eq_left (show ‖z‖ - 1 / 2 ≤ 0 by linarith)]
    norm_num
  have hlarge : ∀ z t, 1 / 2 ≤ ‖z‖ → r (z, t) = (‖z‖⁻¹ • z, t * (3 / 2 - ‖z‖)) := fun z t hz => by
    simp only [r, max_eq_right (show 1 ≤ 2 * ‖z‖ by linarith),
      max_eq_right (show (0 : ℝ) ≤ ‖z‖ - 1 / 2 by linarith)]
    rw [show 2 / (2 * ‖z‖) = ‖z‖⁻¹ by field_simp,
      show 1 - (‖z‖ - 1 / 2) = 3 / 2 - ‖z‖ by ring]
  have hinv : LeftInvOn s r (sphere 0 1) := by
    rintro ⟨z, t⟩ hp
    obtain ⟨hz, ht, hor⟩ := mem_sphere_cylinder.1 hp
    dsimp only at hz ht hor
    rcases hor with h | h
    · rw [hside z t h]
      have h2 : |t / 2| ≤ 1 / 2 := by rw [abs_div, abs_two]; linarith
      simp only [s, max_eq_left h2]
      refine Prod.ext ?_ ?_
      · norm_num
      · obtain ⟨h3, h4⟩ := abs_le.1 ht
        rw [show 2 * (t / 2) = t by ring, min_eq_right h4, max_eq_right h3]
    · by_cases hh : ‖z‖ ≤ 1 / 2
      · rw [hsmall z t hh]
        simp only [s, h]
        refine Prod.ext ?_ ?_
        · rw [max_eq_right (show (1 / 2 : ℝ) ≤ 1 by norm_num), smul_smul]
          norm_num
        · rcases (abs_eq zero_le_one).1 h with rfl | rfl <;> norm_num
      · push Not at hh
        rw [hlarge z t hh.le]
        have hv : |t * (3 / 2 - ‖z‖)| = 3 / 2 - ‖z‖ := by
          rw [abs_mul, h, one_mul, abs_of_nonneg (by linarith)]
        simp only [s, hv, max_eq_right (show (1 / 2 : ℝ) ≤ 3 / 2 - ‖z‖ by linarith)]
        refine Prod.ext ?_ ?_
        · rw [smul_smul, show (3 / 2 - (3 / 2 - ‖z‖)) * ‖z‖⁻¹ = 1 by field_simp; ring, one_smul]
        · rcases (abs_eq zero_le_one).1 h with rfl | rfl
          · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  refine ⟨r, ?_, hinv.injOn, ?_, hside, fun z t hz ht => ?_⟩
  · have hden : Continuous fun p : ℂ × ℝ => max 1 (2 * ‖p.1‖) := by fun_prop
    exact ((continuous_const.div hden fun p => (lt_max_of_lt_left one_pos).ne').smul
      continuous_fst).prodMk (by fun_prop)
  · rintro ⟨z, t⟩ hp
    obtain ⟨hz, ht, hor⟩ := mem_sphere_cylinder.1 hp
    dsimp only at hz ht hor
    refine mem_sphere_cylinder.2 ?_
    rcases hor with h | h
    · rw [hside z t h]
      exact ⟨h.le, by rw [abs_div, abs_two]; linarith, Or.inl h⟩
    · by_cases hh : ‖z‖ ≤ 1 / 2
      · rw [hsmall z t hh]
        exact ⟨by rw [norm_smul, Real.norm_two]; linarith, h.le, Or.inr h⟩
      · push Not at hh
        rw [hlarge z t hh.le]
        have hn : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 (by linarith))
        refine ⟨hn.le, ?_, Or.inl hn⟩
        rw [abs_mul, h, one_mul, abs_of_nonneg (by linarith)]
        linarith
  · have htt : t * t = 1 := by rw [← abs_mul_abs_self, ht, one_mul]
    show 1 / 2 ≤ t * (t * (1 - max 0 (‖z‖ - 1 / 2)))
    rw [← mul_assoc, htt, one_mul]
    linarith [max_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show ‖z‖ - 1 / 2 ≤ 1 / 2 by linarith)]

/-- **A ball whose sphere is two parts of the pattern and squares between them is a product**,
each square lying over an arc of the rim. -/
theorem exists_ballChart_of_squares (hK : IsBallPair (ℂ × ℝ) K T) (hKP : K ∩ P ⊆ T)
    (F : Bool → Set X) (hF : ∀ b, IsClosed (F b)) (hFc : ∀ b, IsPreconnected (F b))
    (hFP : F false ∪ F true = K ∩ P)
    {ι : Type*} [Finite ι] [Nonempty ι] (R : ι → C(I × I, X))
    (hRi : ∀ i, Function.Injective (R i)) (hR : ∀ i p, R i p ∈ K ∩ T)
    (hRP : ∀ i p, R i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hbot : ∀ i a, R i (a, 0) ∈ F false) (htop : ∀ i a, R i (a, 1) ∈ F true)
    (hcover : (K ∩ T) \ P ⊆ ⋃ i, range (R i))
    (hmeet : ∀ i j p p', R i p = R j p' → (i = j ∧ p = p') ∨
      ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1) ∧ p'.2 = p.2 ∧
        ∀ u, R j (p'.1, u) = R i (p.1, u))) :
    ∃ g : C(closedBall (0 : ℂ) 1 × I, X), IsEmbedding g ∧ range g = K ∧
      (∀ p, g p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ p, g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧ (∀ z, g (z, 0) ∈ F false) ∧
      ∀ i, ∃ θ θ' : ℝ, θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
        ∀ a u, R i (a, u) = g (rimArc θ θ' a, u) := by
  classical
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by simpa [m] using congrArg Subtype.val h
  have hm1 : m ≠ 1 := fun h => by simpa [m] using congrArg Subtype.val h
  -- every vertical side lies on a second square
  have hnext : ∀ i b, ∃ j b', j ≠ i ∧
      ∀ u, R j (endPoint b', u) = R i (endPoint b, u) := by
    intro i b
    have heb : endPoint b = 0 ∨ endPoint b = 1 := by cases b <;> simp [endPoint]
    have hxP : R i (endPoint b, m) ∉ P := fun h => ((hRP _ _).1 h).elim hm0 hm1
    by_contra! hno
    refine range_square_notMem_nhdsWithin hK (hRi i) (hR i) (u := m) heb ?_
    have hcl : IsClosed ((F false ∪ F true) ∪ ⋃ j : {j // j ≠ i}, range (R j)) :=
      ((hF false).union (hF true)).union
        (isClosed_iUnion_of_finite fun j => (isCompact_range (R j).continuous).isClosed)
    refine mem_nhdsWithin.2 ⟨_, hcl.isOpen_compl, ?_, fun y hy => ?_⟩
    · rintro (h | h)
      · exact hxP (hFP ▸ h).2
      · obtain ⟨⟨j, hji⟩, p, hp⟩ := mem_iUnion.1 h
        rcases hmeet i j _ p hp.symm with ⟨h', -⟩ | ⟨-, he, -, hline⟩
        · exact hji h'.symm
        · obtain ⟨b', hb'⟩ : ∃ b', endPoint b' = p.1 :=
            he.elim (fun h => ⟨false, by simp [endPoint, h]⟩) fun h => ⟨true, by simp [endPoint, h]⟩
          obtain ⟨u, hu⟩ := hno j b' hji
          exact hu (hb' ▸ hline u)
    · have hyP : y ∉ P := fun h => hy.1 (Or.inl (hFP.symm ▸ ⟨hy.2.1, h⟩))
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ⟨hy.2, hyP⟩)
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)) hy.1
  obtain ⟨β, hβi, hβ⟩ := exists_band_of_squares R hRi hmeet hnext
  have hβR : ∀ z u, ∃ i a, β (z, u) = R i (a, u) := fun z u => by
    obtain ⟨i, θ, θ', -, -, ⟨a, rfl⟩, h⟩ := hβ z
    exact ⟨i, a, h a u⟩
  have hβP : ∀ z u, β (z, u) ∈ P ↔ u = 0 ∨ u = 1 := fun z u => by
    obtain ⟨i, a, h⟩ := hβR z u
    rw [h, hRP]
  -- the band as the middle half of the side of a chart
  let x₀ := β (1, 0)
  let β' : ℂ × ℝ → X := fun p => if hp : p.1 ∈ sphere (0 : ℂ) 1 then
    β (⟨p.1, hp⟩, projIcc 0 1 zero_le_one (p.2 + 1 / 2)) else x₀
  have hβ' : ∀ (z : Circle) (u : I), β' ((z : ℂ), (u : ℝ) - 1 / 2) = β (z, u) := fun z u => by
    simp only [β', dif_pos (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)), sub_add_cancel,
      projIcc_val]
    rfl
  set W : Set (ℂ × ℝ) := sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)
  have hWβ : ∀ p ∈ W, ∃ (z : Circle) (u : I), p = ((z : ℂ), (u : ℝ) - 1 / 2) := fun p hp =>
    ⟨⟨p.1, hp.1⟩, ⟨p.2 + 1 / 2, by linarith [hp.2.1], by linarith [hp.2.2]⟩,
      Prod.ext rfl (by simp)⟩
  obtain ⟨c, hcT, hcW⟩ := exists_ballChart_of_band hK (β := β')
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun p : W => β (⟨p.1.1, p.2.1⟩,
        projIcc 0 1 zero_le_one (p.1.2 + 1 / 2))) (by fun_prop) fun p => ?_
      simp only [domRestrict_apply, β', dif_pos p.2.1])
    (fun p hp q hq h => by
      obtain ⟨z, u, rfl⟩ := hWβ p hp
      obtain ⟨z', u', rfl⟩ := hWβ q hq
      rw [hβ', hβ'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hβi h)
      rfl)
    (fun p hp => by
      obtain ⟨z, u, rfl⟩ := hWβ p hp
      obtain ⟨i, a, h⟩ := hβR z u
      rw [hβ', h]
      exact hR i _)
  have hcβ : ∀ (z : Circle) (u : I) (p : closedBall (0 : ℂ × ℝ) 1),
      (p : ℂ × ℝ) = ((z : ℂ), (u : ℝ) - 1 / 2) → (c p : X) = β (z, u) := fun z u p hp => by
    rw [hcW p (by rw [hp]; exact Circle.norm_coe z)
      (by rw [hp, abs_le]; constructor <;> linarith [u.2.1, u.2.2]), hp, hβ']
  have hwall : ∀ (z : Circle) (u : I), ((z : ℂ), (u : ℝ) - 1 / 2) ∈ sphere (0 : ℂ × ℝ) 1 :=
    fun z u => mem_sphere_cylinder.2 ⟨(Circle.norm_coe z).le,
      abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩, Or.inl (Circle.norm_coe z)⟩
  -- the discs beside the band
  let ζ : Bool → ℝ := fun b => if b then 1 else -1
  let D : Bool → Set X := fun b => (fun p => (c p : X)) ''
    {p | ‖(p : ℂ × ℝ)‖ = 1 ∧ 1 / 2 ≤ ζ b * (p : ℂ × ℝ).2}
  have hDc : ∀ b, IsClosed (D b) := fun b => by
    have : CompactSpace (closedBall (0 : ℂ × ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have h1 : IsClosed {p : closedBall (0 : ℂ × ℝ) 1 | ‖(p : ℂ × ℝ)‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {p : closedBall (0 : ℂ × ℝ) 1 | 1 / 2 ≤ ζ b * (p : ℂ × ℝ).2} :=
      isClosed_le continuous_const (by fun_prop)
    exact ((h1.inter h2).isCompact.image (continuous_subtype_val.comp c.continuous)).isClosed
  have hcinj : ∀ p q, (c p : X) = c q → p = q := fun p q h => c.injective (Subtype.ext h)
  have hDd : Disjoint (D false) (D true) := disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ => by
    obtain rfl := hcinj p q (hpx.trans hqx.symm)
    have h1 := hp.2
    have h2 := hq.2
    simp only [ζ] at h1 h2
    norm_num at h1 h2
    linarith
  have hcases : ∀ x ∈ K ∩ T, x ∈ D false ∨ x ∈ D true ∨
      ∃ (z : Circle) (u : I), u ≠ 0 ∧ u ≠ 1 ∧ x = β (z, u) := by
    intro x hx
    obtain ⟨p, hp⟩ := c.surjective ⟨x, hx.1⟩
    have hn : ‖(p : ℂ × ℝ)‖ = 1 := (hcT p).1 (by rw [hp]; exact hx.2)
    have hpx : (c p : X) = x := congrArg Subtype.val hp
    by_cases h0 : (p : ℂ × ℝ).2 ≤ -1 / 2
    · exact Or.inl ⟨p, ⟨hn, by simp only [ζ, Bool.false_eq_true, if_false]; linarith⟩, hpx⟩
    by_cases h1 : 1 / 2 ≤ (p : ℂ × ℝ).2
    · exact Or.inr (Or.inl ⟨p, ⟨hn, by simp only [ζ, if_true]; linarith⟩, hpx⟩)
    push Not at h0 h1
    obtain ⟨-, -, hz | hz⟩ := mem_sphere_cylinder.1 (mem_sphere_zero_iff_norm.2 hn)
    · obtain ⟨z, u, hpu⟩ := hWβ p ⟨mem_sphere_zero_iff_norm.2 hz, h0.le, h1.le⟩
      have hu := congrArg Prod.snd hpu
      dsimp only at hu
      refine Or.inr (Or.inr ⟨z, u, fun h => ?_, fun h => ?_, hpx ▸ hcβ z u p hpu⟩) <;>
      · rw [h] at hu
        simp at hu
        linarith
    · exact absurd hz (ne_of_lt (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hDβ : ∀ b z u, β (z, u) ∈ D b → u = if b then 1 else 0 := by
    rintro b z u ⟨p, hp, hpx⟩
    obtain rfl := hcinj p ⟨_, sphere_subset_closedBall (hwall z u)⟩
      (hpx.trans (hcβ z u _ rfl).symm)
    have h := hp.2
    cases b <;> simp only [ζ, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact Subtype.ext (le_antisymm (by simpa using h) u.2.1)
    · exact Subtype.ext (le_antisymm u.2.2 (by norm_num at h ⊢; linarith))
  have hend : ∀ b z, β (z, if b then 1 else 0) ∈ D b := fun b z => by
    refine ⟨⟨_, sphere_subset_closedBall (hwall z (if b then 1 else 0))⟩,
      ⟨mem_sphere_zero_iff_norm.1 (hwall _ _), ?_⟩, hcβ z _ _ rfl⟩
    cases b <;> norm_num [ζ]
  have hFsub : ∀ b, F b ⊆ D b := by
    intro b
    have hz : β (1, if b then 1 else 0) ∈ F b := by
      obtain ⟨i, a, h⟩ := hβR 1 (if b then 1 else 0)
      cases b
      exacts [h ▸ hbot i a, h ▸ htop i a]
    have hsub : F b ⊆ D b ∪ D (!b) := fun x hx => by
      have hxP : x ∈ K ∩ P := hFP ▸ (by cases b <;> [exact Or.inl hx; exact Or.inr hx])
      rcases hcases x ⟨hxP.1, hKP hxP⟩ with h | h | ⟨z, u, h0, h1, rfl⟩
      · cases b <;> simp [h]
      · cases b <;> simp [h]
      · exact absurd ((hβP z u).1 hxP.2) (not_or.2 ⟨h0, h1⟩)
    refine fun x hx => (hsub hx).resolve_right fun hx' => ?_
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (hFc b) _ _ (hDc b) (hDc !b) hsub
      ⟨_, hz, hend b 1⟩ ⟨x, hx, hx'⟩
    cases b
    exacts [disjoint_left.1 hDd hy hy', disjoint_left.1 hDd hy' hy]
  -- every square belongs to the band
  have hsq : ∀ i, ∃ θ θ' : ℝ, θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
      ∀ a u, β (Circle.exp (θ + (a : I) * (θ' - θ)), u) = R i (a, u) := by
    intro i
    obtain ⟨u, hu0, hu1, z, v, hv⟩ : ∃ u, R i (m, u) ∉ D false ∧ R i (m, u) ∉ D true ∧
        ∃ z v, R i (m, u) = β (z, v) := by
      have hline : IsPreconnected (range fun u => R i (m, u)) :=
        isPreconnected_range (by fun_prop)
      by_contra! hno
      obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hline _ _ (hDc false) (hDc true)
        (by
          rintro _ ⟨u, rfl⟩
          rcases hcases _ (hR i (m, u)) with h | h | ⟨z, v, -, -, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · by_contra! h'
            exact hno u (fun h'' => h' (Or.inl h'')) (fun h'' => h' (Or.inr h'')) z v h)
        ⟨_, mem_range_self 0, hFsub false (hbot i m)⟩ ⟨_, mem_range_self 1, hFsub true (htop i m)⟩
      exact disjoint_left.1 hDd hy hy'
    obtain ⟨j, θ, θ', h1, h2, ⟨a, rfl⟩, h⟩ := hβ z
    rw [h a v] at hv
    rcases hmeet i j _ _ hv with ⟨rfl, -⟩ | ⟨he, -⟩
    · exact ⟨θ, θ', h1, h2, h⟩
    · exact absurd he (not_or.2 ⟨hm0, hm1⟩)
  have hDP : ∀ b, D b ⊆ P := by
    rintro b x ⟨p, hp, hx⟩
    obtain rfl : (c p : X) = x := hx
    by_contra hP
    obtain ⟨i, ⟨a, u⟩, hau⟩ := mem_iUnion.1 (hcover ⟨⟨(c p).2, (hcT p).2 hp.1⟩, hP⟩)
    obtain ⟨θ, θ', -, -, h⟩ := hsq i
    rw [← h a u] at hau
    have := hDβ b _ u ⟨p, hp, hau.symm⟩
    refine hP ?_
    rw [← hau, hβP, this]
    cases b <;> simp
  have hD0 : D false ⊆ F false := fun x hx => by
    have hxKP : x ∈ K ∩ P := ⟨by obtain ⟨p, -, rfl⟩ := hx; exact (c p).2, hDP _ hx⟩
    rcases hFP.symm ▸ hxKP with h | h
    · exact h
    · exact absurd (hFsub true h) (disjoint_left.1 hDd hx)
  -- the side is shrunk to the band
  obtain ⟨r, hrc, hri, hrm, hrside, hrend⟩ := exists_sphere_shrink
  let g₀ : ℂ × ℝ → X := fun p =>
    if hp : r p ∈ closedBall (0 : ℂ × ℝ) 1 then c ⟨r p, hp⟩ else x₀
  have hg₀ : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, ∃ hp : r p ∈ closedBall (0 : ℂ × ℝ) 1,
      g₀ p = c ⟨r p, hp⟩ := fun p hp => ⟨sphere_subset_closedBall (hrm hp), dif_pos _⟩
  obtain ⟨e, heT, heg⟩ := exists_ballChart hK (g := g₀)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun p : sphere (0 : ℂ × ℝ) 1 =>
        (c ⟨r p, sphere_subset_closedBall (hrm p.2)⟩ : X)) (by fun_prop) fun p => ?_
      obtain ⟨_, h1⟩ := hg₀ _ p.2
      exact h1.symm)
    (fun p hp q hq h => by
      obtain ⟨_, h1⟩ := hg₀ p hp
      obtain ⟨_, h2⟩ := hg₀ q hq
      rw [h1, h2] at h
      exact hri hp hq (congrArg Subtype.val (hcinj _ _ h)))
    (fun p hp => by
      obtain ⟨h', h1⟩ := hg₀ p hp
      rw [h1]
      exact ⟨(c _).2, (hcT _).2 (mem_sphere_zero_iff_norm.1 (hrm hp))⟩)
  obtain ⟨cyl, hcyl, hcyl'⟩ := exists_cylinder_homeomorph
  let g : C(closedBall (0 : ℂ) 1 × I, X) := ⟨fun p => e (cyl p), by fun_prop⟩
  have hgrim : ∀ θ (u : I), g (anglePoint θ, u) = β (Circle.exp θ, u) := fun θ u => by
    have hn : ‖(cyl (anglePoint θ, u) : ℂ × ℝ)‖ = 1 :=
      (hcyl' _).2 (Or.inl (Circle.norm_coe _))
    obtain ⟨h', h1⟩ := hg₀ _ (mem_sphere_zero_iff_norm.2 hn)
    show (e _ : X) = _
    rw [heg _ hn, h1]
    refine hcβ _ u _ ?_
    show r _ = _
    rw [hcyl]
    exact (hrside _ _ (Circle.norm_coe _)).trans (Prod.ext rfl (by ring))
  have hgend : ∀ (z : closedBall (0 : ℂ) 1) (b : Bool), g (z, if b then 1 else 0) ∈ D b := by
    intro z b
    have hn : ‖(cyl (z, if b then 1 else 0) : ℂ × ℝ)‖ = 1 :=
      (hcyl' _).2 (by cases b <;> simp)
    obtain ⟨h', h1⟩ := hg₀ _ (mem_sphere_zero_iff_norm.2 hn)
    show (e _ : X) ∈ _
    rw [heg _ hn, h1]
    refine ⟨_, ⟨mem_sphere_zero_iff_norm.1 (hrm (mem_sphere_zero_iff_norm.2 hn)), ?_⟩, rfl⟩
    show 1 / 2 ≤ ζ b * (r _).2
    have hb : 2 * ((if b then 1 else 0 : I) : ℝ) - 1 = ζ b := by
      cases b <;> norm_num [ζ]
    rw [hcyl, hb]
    exact hrend _ _ (mem_closedBall_zero_iff.1 z.2) (by cases b <;> simp [ζ])
  refine ⟨g, IsEmbedding.subtypeVal.comp (e.isEmbedding.comp cyl.isEmbedding), ?_,
    fun p => (heT _).trans (hcyl' p), fun p => ⟨fun hp => ?_, fun hp => ?_⟩,
    fun z => hD0 (hgend z false), fun i => ?_⟩
  · exact Subset.antisymm (range_subset_iff.2 fun p => (e _).2) fun x hx =>
      ⟨cyl.symm (e.symm ⟨x, hx⟩), by simp [g]⟩
  · rcases (hcyl' p).1 ((heT _).1 (hKP ⟨(e _).2, hp⟩)) with h | h
    · have hz : anglePoint (Complex.arg p.1) = p.1 := by
        refine Subtype.ext ?_
        simp only [anglePoint, Circle.coe_exp]
        have := Complex.norm_mul_exp_arg_mul_I (p.1 : ℂ)
        rwa [h, Complex.ofReal_one, one_mul] at this
      rw [← Prod.mk.eta (p := p), ← hz, hgrim, hβP] at hp
      exact hp
    · exact h
  · obtain ⟨z, u⟩ := p
    rcases hp with rfl | rfl
    exacts [hDP false (hgend z false), hDP true (hgend z true)]
  · obtain ⟨θ, θ', h1, h2, h⟩ := hsq i
    exact ⟨θ, θ', h1, h2, fun a u => ((hgrim _ u).trans (h a u)).symm⟩

end SkeinStructure.Guts

end
