/-
The two edges of a fusion of vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.CircleSlice
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Edge
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Reflection

/-!
# The two edges of a fusion of vacuum sectors

A vacuum sector has its standard space inside a tensor product with the vacuum space of the net on
one of its sides, cone into cone, with the gluing interval on the second factor and the upper half
in the algebra of the product. On the black side the gluing interval becomes `[1, 3]`, on the
white side `[-1, 1]`; in both cases the arc `[0, 2]` carries the algebra.

## Main results

* `FieldTheoryResults.ConformalNets.exists_edge_black`: the black side.
* `FieldTheoryResults.ConformalNets.exists_edge_white`: the white side.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The slice of the circle in the form used along an edge. -/
theorem exists_edge_slice {B : Net} {V : B.CircleRep} (hB : B.IsConformal) (hfin : B.IsFinite)
    (hV : V.IsVacuum) {p q r s : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsp : s < p + 4)
    {F I₁ I₂ : Interval} (hF : F.hi - F.lo < 4) (h₁ : I₁.hi - I₁.lo < 4) (h₂ : I₂.hi - I₂.lo < 4)
    (hF₀ : F.lo = q) (hF₁ : F.hi = p + 4) (h₁₀ : I₁.lo = q) (h₁₁ : I₁.hi = r) (h₂₀ : I₂.lo = s)
    (h₂₁ : I₂.hi = p + 4) (hsr : s - r < 4) (hqp : q - p < 4) :
    ∃ (κ : Type) (R : κ → (V.space →L[ℂ] V.space)), IsResolution R ∧
      (∀ k, R k ∈ V.algebra F hF) ∧
        ∀ g, (∀ a ∈ V.algebra I₁ h₁, a * g = g * a) → (∀ a ∈ V.algebra I₂ h₂, a * g = g * a) →
          (∃ y ∈ (V.algebra F hF).commutant, Compresses R g y) ∧
            ((∀ k, g ∘L R k = 0) → g = 0) := by
  obtain rfl : F = ⟨q, p + 4, by linarith⟩ := Interval.ext hF₀ hF₁
  obtain rfl : I₁ = ⟨q, r, hqr⟩ := Interval.ext h₁₀ h₁₁
  obtain rfl : I₂ = ⟨s, p + 4, hsp⟩ := Interval.ext h₂₀ h₂₁
  obtain ⟨κ, R, hR, hR1, hg⟩ := exists_circleSlice hV hB hfin hpq hqr hrs hsp hqp h₁ hsr h₂ hF
  refine ⟨κ, R, IsResolution.of_hasSum hR1, hR, fun g hg₁ hg₂ => ?_⟩
  obtain ⟨⟨y, hy, hyc⟩, hy'⟩ := hg g (mem_commutant_generated_iff.2 fun a ha => ha.elim
    (fun h => ⟨hg₁ a h, hg₁ _ (star_mem h)⟩) fun h => ⟨hg₂ a h, hg₂ _ (star_mem h)⟩)
  refine ⟨⟨y, mem_commutant_iff.2 fun a ha => ?_, hyc⟩, hy'⟩
  exact (mem_commutant_iff.1 (Net.CircleRep.algebra_le_commutant hqp hF (le_refl q)
    (show p + 4 ≤ p + 4 from le_rfl) ha) y hy).symm

/-- An arc moved onto another by a diffeomorphism that fixes a part of it. -/
theorem exists_edge_move {T U I : Interval} {a b p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b)
    (h : T.lo = p ∧ U.lo = q ∧ T.hi = U.hi ∧ b ≤ T.hi ∧ b ≤ I.lo ∨
      T.hi = p ∧ U.hi = q ∧ T.lo = U.lo ∧ T.lo ≤ a ∧ I.hi ≤ a)
    (hI : T.lo ≤ I.lo ∧ I.hi ≤ T.hi) :
    ∃ f : Interval.Emb T U, f.IsPreserving ∧ f.range = U.carrier ∧
      ∀ t, (f (Interval.Emb.incl hI.1 hI.2 t) : ℝ) = t := by
  obtain ⟨G, hG, hGd, hGp, ε, hε, hfix⟩ := Interval.Emb.exists_moving_fun hp hq
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  obtain ⟨hlo, hhi, hfixI⟩ : G T.lo = U.lo ∧ G T.hi = U.hi ∧ ∀ t ∈ I.carrier, G t = t := by
    rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩
    · exact ⟨by rw [h₁, h₂, hGp], by rw [hfix _ (.inr (by linarith)), h₃],
        fun t ht => hfix t (.inr (by linarith [ht.1]))⟩
    · exact ⟨by rw [hfix _ (.inl (by linarith)), h₃], by rw [h₁, h₂, hGp],
        fun t ht => hfix t (.inl (by linarith [ht.2]))⟩
  refine ⟨Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') fun t ht =>
    ⟨hlo.ge.trans (hmono.monotone ht.1), (hmono.monotone ht.2).trans_eq hhi⟩,
    fun x y hxy => hmono hxy, ?_, fun t => hfixI t t.2⟩
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (_ : U.carrier).2) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc T.lt.le hG.continuous.continuousOn
    (show y ∈ Icc (G T.lo) (G T.hi) by rw [hlo, hhi]; exact hy)
  exact ⟨⟨x, hx⟩, rfl⟩

/-- A black interval read in the coordinate of a window. -/
theorem map_incl_affine {B : Net} {Jw J₀ I I₀ : Interval} (h : Jw.lo ≤ I.lo ∧ I.hi ≤ Jw.hi)
    (h₀ : J₀.lo ≤ I₀.lo ∧ I₀.hi ≤ J₀.hi) (e : Interval.Emb I I₀)
    (he : ∀ t, (e t : ℝ) = J₀.lo + (J₀.hi - J₀.lo) / (Jw.hi - Jw.lo) * ((t : ℝ) - Jw.lo))
    (x : (B.alg I).Elements) :
    B.map (Interval.affine Jw J₀) (B.map (Interval.Emb.incl h.1 h.2) x) =
      B.map (Interval.Emb.incl h₀.1 h₀.2) (B.map e x) := by
  rw [← B.map_comp, ← B.map_comp]
  exact B.map_congr (fun t => (he t).symm) x

variable {A B : Net}

set_option maxHeartbeats 800000 in
-- the Hilbert tensor products make the unification of instances slow
/-- **The black edge of a vacuum sector.** -/
theorem exists_edge_black {D : BicolouredNet A B} (hB : B.IsConformal) (hfin : B.IsFinite)
    {V : B.CircleRep} (hV : V.IsVacuum) (hD : D.IsDefect) {K : Sector D D}
    [SeparableSpace K.space] {ζ : K.space}
    (hζ : IsCyclicSeparating (IsNormalMap.range (K.upper _ BiInterval.isUpper_standard)
      (K.upper_normal _ BiInterval.isUpper_standard)) ζ)
    (hW : ∀ y, hζ.subspace.conjOp (K.upper _ BiInterval.isUpper_standard y) =
      K.lower _ BiInterval.isLower_standard_reverse (D.map BiInterval.standard.flip (star y)))
    {U : Interval} (hU : U.hi - U.lo < 4) (hU₀ : U.lo = 0) (hU₂ : U.hi = 2) {η : V.space}
    (hη : IsCyclicSeparating (V.algebra U hU) η)
    (hηr : ∀ {I J : Interval} (hI : I.hi - I.lo < 4) (hJ : J.hi - J.lo < 4), 0 ≤ I.lo →
      I.hi ≤ 2 → ∀ (k : ℤ) (r : Interval.Emb I J), (∀ t, (r t : ℝ) = 4 * k - t) →
        ∀ x, hη.subspace.conjOp (V.act I hI x) = V.act J hJ (B.map r (star x)))
    {Gn : Interval} (hn : Gn.hi - Gn.lo < 4) (hn₀ : Gn.lo = 1) (hn₁ : Gn.hi = 2)
    {P : Interval} (hP : P.IsBlack) (hP₀ : P.lo = 1 / 3) (hP₁ : P.hi = 1)
    (e : Interval.Emb Gn P) (he : ∀ t, (e t : ℝ) = (2 * (t : ℝ) - 1) / 3)
    {G : Interval} (hG : G.hi - G.lo < 4) (hG₀ : G.lo = 1) (hG₁ : G.hi = 3)
    (eG : Interval.Emb G gluingBlack) (heG : ∀ t, (eG t : ℝ) = (2 * (t : ℝ) - 1) / 3) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (A₁ : VonNeumannAlgebra X) (ξ : X) (hξ : IsCyclicSeparating A₁ ξ)
      (v : K.space →ₗᵢ[ℂ] HilbertTensor X V.space),
      (∀ u ∈ hζ.naturalCone, v u ∈ (isCyclicSeparating_tensorVector hξ hη).naturalCone) ∧
      (∀ u, v (hζ.subspace.J u) = (isCyclicSeparating_tensorVector hξ hη).subspace.J (v u)) ∧
      (∀ x u, v (K.black _ isBlack_gluingBlack (B.map eG x) u) =
        HilbertTensor.map 1 (V.act G hG x) (v u)) ∧
      ∀ y, ∃ m ∈ spatialTensor A₁ (V.algebra U hU),
        (∀ u, v (K.upper _ BiInterval.isUpper_standard y u) = m (v u)) ∧
        (∀ u, v (star (K.upper _ BiInterval.isUpper_standard y) u) = star m (v u)) ∧
          ((∀ x, K.black P hP x * K.upper _ BiInterval.isUpper_standard y =
              K.upper _ BiInterval.isUpper_standard y * K.black P hP x) →
            ∀ x, HilbertTensor.map 1 (V.act Gn hn x) * m =
              m * HilbertTensor.map 1 (V.act Gn hn x)) := by
  let Jw : Interval := ⟨5 / 8, 27 / 8, by norm_num⟩
  let J₀ : Interval := ⟨1 / 12, 23 / 12, by norm_num⟩
  let Gf : Interval := ⟨2, 3, by norm_num⟩
  let Pf : Interval := ⟨1, 5 / 3, by norm_num⟩
  let F : Interval := ⟨2, 27 / 8, by norm_num⟩
  let F₀ : Interval := ⟨1, 23 / 12, by norm_num⟩
  let A₀ : Interval := ⟨13 / 4, 27 / 8, by norm_num⟩
  let Th : Interval := ⟨-1, 2, by norm_num⟩
  let T' : Interval := ⟨3, 6, by norm_num⟩
  let O : Interval := ⟨13 / 4, 37 / 8, by norm_num⟩
  let Ko : Interval := ⟨25 / 8, 19 / 4, by norm_num⟩
  let Jc : Interval := ⟨27 / 8, 37 / 8, by norm_num⟩
  have hw : Jw.hi - Jw.lo < 4 := by norm_num [Jw]
  have hJ₀ : J₀.IsBlack := ⟨by norm_num [J₀], by norm_num [J₀]⟩
  have hF₀ : F₀.IsBlack := ⟨by norm_num [F₀], by norm_num [F₀]⟩
  have hPf : Pf.IsBlack := ⟨by norm_num [Pf], by norm_num [Pf]⟩
  have hf : Gf.hi - Gf.lo < 4 := by norm_num [Gf]
  have hFl : F.hi - F.lo < 4 := by norm_num [F]
  have hAl : A₀.hi - A₀.lo < 4 := by norm_num [A₀]
  have hT : Th.hi - Th.lo < 4 := by norm_num [Th]
  have hT' : T'.hi - T'.lo < 4 := by norm_num [T']
  have hO : O.hi - O.lo < 4 := by norm_num [O]
  have hK : Ko.hi - Ko.lo < 4 := by norm_num [Ko]
  have hc : Jc.hi - Jc.lo < 4 := by norm_num [Jc]
  let aff := Interval.affine Jw J₀
  have haff : aff.IsPreserving := Interval.isPreserving_affine _ _
  let π : (B.alg Jw).Elements →⋆ₐ[ℂ] (K.space →L[ℂ] K.space) :=
    (K.black J₀ hJ₀).comp (B.mapHom aff haff)
  have hπ : IsNormalMap fun x => π x :=
    IsNormalMap.comp (K.black_normal J₀ hJ₀) (B.normalMapHom aff haff)
  have hcoord : ∀ {I I₀ : Interval} (h : Jw.lo ≤ I.lo ∧ I.hi ≤ Jw.hi) (hI₀ : I₀.IsBlack)
      (_ : J₀.lo ≤ I₀.lo ∧ I₀.hi ≤ J₀.hi) (e : Interval.Emb I I₀),
      (∀ t, (e t : ℝ) = (2 * (t : ℝ) - 1) / 3) → ∀ x,
        π (B.map (Interval.Emb.incl h.1 h.2) x) = K.black I₀ hI₀ (B.map e x) :=
    fun {I I₀} h hI₀ h₀ e he x => by
      show K.black J₀ hJ₀ (B.map aff _) = _
      rw [map_incl_affine h h₀ e (fun t => by
        rw [he]
        norm_num [Jw, J₀]
        ring), K.black_incl hI₀ hJ₀]
  have aF : F.lo ≤ A₀.lo ∧ A₀.hi ≤ F.hi := by norm_num [F, A₀]
  have aJ : Jw.lo ≤ A₀.lo ∧ A₀.hi ≤ Jw.hi := by norm_num [Jw, A₀]
  have FJ : Jw.lo ≤ F.lo ∧ F.hi ≤ Jw.hi := by norm_num [Jw, F]
  have gJ : Jw.lo ≤ G.lo ∧ G.hi ≤ Jw.hi := by norm_num [Jw, hG₀, hG₁]
  have nG : G.lo ≤ Gn.lo ∧ Gn.hi ≤ G.hi := by norm_num [hG₀, hG₁, hn₀, hn₁]
  have fG : G.lo ≤ Gf.lo ∧ Gf.hi ≤ G.hi := by norm_num [hG₀, hG₁, Gf]
  have fF : F.lo ≤ Gf.lo ∧ Gf.hi ≤ F.hi := by norm_num [F, Gf]
  have nJ : Jw.lo ≤ Gn.lo ∧ Gn.hi ≤ Jw.hi := by norm_num [Jw, hn₀, hn₁]
  have fJ : Jw.lo ≤ Gf.lo ∧ Gf.hi ≤ Jw.hi := by norm_num [Jw, Gf]
  have nT : Th.lo ≤ Gn.lo ∧ Gn.hi ≤ Th.hi := by norm_num [Th, hn₀, hn₁]
  have nU : U.lo ≤ Gn.lo ∧ Gn.hi ≤ U.hi := by norm_num [hU₀, hU₂, hn₀, hn₁]
  let eF : Interval.Emb F F₀ := Interval.affine F F₀
  have heF : ∀ t, (eF t : ℝ) = (2 * (t : ℝ) - 1) / 3 := fun t => by
    rw [show (eF t : ℝ) = _ from Interval.coe_affine_apply F F₀ t]
    norm_num [F, F₀]
    ring
  let ef : Interval.Emb Gf Pf := Interval.affine Gf Pf
  have hef : ∀ t, (ef t : ℝ) = (2 * (t : ℝ) - 1) / 3 := fun t => by
    rw [show (ef t : ℝ) = _ from Interval.coe_affine_apply Gf Pf t]
    norm_num [Gf, Pf]
    ring
  have hF₀J : J₀.lo ≤ F₀.lo ∧ F₀.hi ≤ J₀.hi := by norm_num [J₀, F₀]
  have hPJ : J₀.lo ≤ P.lo ∧ P.hi ≤ J₀.hi := by norm_num [J₀, hP₀, hP₁]
  have hπP : ∀ x, π (B.map (Interval.Emb.incl nJ.1 nJ.2) x) = K.black P hP (B.map e x) :=
    hcoord nJ hP hPJ e he
  -- the lower half left over
  let J : BiInterval := ⟨⟨-1, 1 / 12, by norm_num⟩, by norm_num, by norm_num, false⟩
  have hJ : J.IsLower := ⟨rfl, by norm_num [J], by norm_num [J]⟩
  let Cs : Set (K.space →L[ℂ] K.space) := Set.range fun z => K.lower J hJ z
  have hNlow : ∀ n ∈ IsNormalMap.range (K.upper _ BiInterval.isUpper_standard)
      (K.upper_normal _ BiInterval.isUpper_standard), ∀ z,
      K.lower J hJ z * n = n * K.lower J hJ z := fun n hn z => by
    obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hn
    exact (K.upper_lower_comm BiInterval.isUpper_standard hJ
      (show (1 : ℝ) + 1 / 12 ≤ 2 by norm_num) (show (-2 : ℝ) ≤ -1 + -1 by norm_num) y z).symm
  have hgen : ∀ y : K.space →L[ℂ] K.space, (∀ c ∈ Cs, c * y = y * c) →
      (∀ x, π (B.map (Interval.Emb.incl FJ.1 FJ.2) x) * y =
        y * π (B.map (Interval.Emb.incl FJ.1 FJ.2) x)) →
      y ∈ IsNormalMap.range (K.upper _ BiInterval.isUpper_standard)
        (K.upper_normal _ BiInterval.isUpper_standard) := fun y hc hF => by
    have hblack : ∀ a, K.black F₀ hF₀ a * y = y * K.black F₀ hF₀ a := fun a => by
      have h := hF (B.map (Interval.affine F₀ F) a)
      rwa [hcoord FJ hF₀ hF₀J eF heF, show eF = Interval.affine F F₀ from rfl, ← B.map_comp,
        Interval.affine_comp_affine_self, B.map_id] at h
    have hlow : ∀ z, K.lower _ BiInterval.isLower_standard_reverse z ∘L y =
        y ∘L K.lower _ BiInterval.isLower_standard_reverse z := by
      have hJ₁ : BiInterval.standard.reverse.lo ≤ J.lo := le_refl (-1 : ℝ)
      have hJ₂ : J.hi ≤ BiInterval.standard.reverse.hi := by
        norm_num [J, BiInterval.standard, BiInterval.reverse]
      have hL : 2 - F₀.lo ≤ BiInterval.standard.reverse.hi := by
        norm_num [F₀, BiInterval.standard, BiInterval.reverse]
      let j : BiInterval.Emb J BiInterval.standard.reverse := BiInterval.Emb.incl hJ₁ hJ₂
      let l : BiInterval.BlackEmb F₀ BiInterval.standard.reverse :=
        BiInterval.BlackEmb.below hF₀.2 hL
      have hgen' := hD.additivity_black j l <| by
        rw [show j.toEmb.range = Icc (-1 : ℝ) (1 / 12) from Subtype.range_coe,
          show l.toEmb.range = Icc (1 / 12 : ℝ) 1 from ?_]
        · exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
        · refine Subset.antisymm ?_ fun t ht => ⟨⟨2 - t, ?_⟩, sub_sub_cancel (2 : ℝ) t⟩
          · rintro _ ⟨t, rfl⟩
            have h₁ : (1 : ℝ) ≤ t := t.2.1
            have h₂ : (t : ℝ) ≤ 23 / 12 := t.2.2
            show (1 / 12 : ℝ) ≤ 2 - (t : ℝ) ∧ 2 - (t : ℝ) ≤ 1
            constructor <;> linarith
          · show (1 : ℝ) ≤ 2 - t ∧ 2 - t ≤ 23 / 12
            constructor <;> linarith [ht.1, ht.2]
      refine fun z => (IsNormalMap.comp_eq_comp_of_generators (hgen'.2 (subset_generated _))
        (K.lower _ BiInterval.isLower_standard_reverse)
        (K.lower _ BiInterval.isLower_standard_reverse) (K.lower_normal _ _) (K.lower_normal _ _)
        y ?_ z).symm
      rintro _ (⟨w, rfl⟩ | ⟨a, rfl⟩)
      · refine ⟨D.map j w, rfl, ?_, ?_⟩
        · rw [K.lower_incl hJ BiInterval.isLower_standard_reverse]
          exact (hc _ ⟨w, rfl⟩).symm
        · rw [← (D.map_oriented j).map_star, K.lower_incl hJ BiInterval.isLower_standard_reverse]
          exact (hc _ ⟨star w, rfl⟩).symm
      · refine ⟨D.black l a, rfl, ?_, ?_⟩
        · rw [K.lower_black hF₀ BiInterval.isLower_standard_reverse]
          exact (hblack a).symm
        · rw [← (D.black_oriented l).map_star, K.lower_black hF₀ BiInterval.isLower_standard_reverse]
          exact (hblack (star a)).symm
    rw [← commutant_commutant (IsNormalMap.range _ _), mem_commutant_iff]
    intro b hb
    obtain ⟨z, hz⟩ := IsNormalMap.mem_range.1 (hζ.conjOp_mem hb)
    rw [← hζ.subspace.conjOp_conjOp b, ← hz, hW]
    exact hlow _
  obtain ⟨f, hfp, hfr, hf₀⟩ := exists_edge_move (T := Th) (U := U) (I := Gn) (a := -2) (b := 3 / 4)
    (p := -1) (q := 0) (by norm_num) (by norm_num)
    (.inl ⟨rfl, hU₀, hU₂.symm, by norm_num [Th], by norm_num [hn₀]⟩) nT
  have hcomm : (V.algebra Gf hf).commutant = V.algebra Th hT := by
    rw [← Net.CircleRep.algebra_translate hT hT' (by norm_num [Th, T']) (by norm_num [Th, T'])]
    exact hV.commutant_algebra hB hf hT' rfl (by norm_num [Gf, T'])
  have hslice := exists_edge_slice hB hfin hV (p := -(5 / 8)) (q := 2) (r := 3) (s := 13 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hFl hf hAl rfl (by norm_num [F]) rfl
    rfl rfl (by norm_num [A₀]) (by norm_num) (by norm_num)
  have := hV.separableSpace hB
  obtain ⟨κ, hκ, W, hWc, hWA, hWG⟩ := exists_edge_isometry hw π hB hV hπ (O := O) (K := Ko)
    (A₀ := A₀) (G := G) (Jc := Jc) hO hK hAl hG hc (by norm_num [O, Ko]) (by norm_num [O, Ko])
    (fun a ha => mem_commutant_iff.2 fun b hb =>
      (mem_commutant_iff.1 (Net.CircleRep.algebra_le_commutant hG hK (by norm_num [hG₁, Ko])
        (by norm_num [hG₀, Ko]) hb) a ha).symm)
    rfl (by norm_num [Jc, Jw])
    (Net.CircleRep.algebra_mono hc hO (by norm_num [Jc, O]) (by norm_num [Jc, O]))
    (Interval.Emb.incl aJ.1 aJ.2) (fun _ => rfl)
    (Net.CircleRep.algebra_mono hAl hO (by norm_num [A₀, O]) (by norm_num [A₀, O]))
    (Interval.Emb.incl gJ.1 gJ.2) (fun _ => rfl)
  obtain ⟨X, iX₁, iX₂, iX₃, A₁, ξ, hξ, v, hvc, hvJ, hvG, hvN⟩ := exists_edge hB hV hw hAl hFl hG hn
    hf hU hT aF aJ FJ gJ nG fG fF nJ fJ nT nU
    (by
      show Icc Gn.lo Gn.hi ∪ Icc Gf.lo Gf.hi = Icc G.lo G.hi
      rw [hn₀, hn₁, hG₀, hG₁]
      exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num [Gf]))
    hcomm f hfp hfr hf₀ π hπ hζ hη (Cs := Cs)
    (by rintro _ ⟨z, rfl⟩; exact ⟨star z, map_star _ z⟩)
    (by
      rintro _ ⟨z, rfl⟩ x
      exact (K.black_lower_comm hJ₀ hJ (show (1 / 12 : ℝ) ≤ 2 - 23 / 12 by norm_num)
        (B.map aff x) z).symm)
    (by rintro n hn' _ ⟨z, rfl⟩; exact hNlow n hn' z)
    (fun n hn' x => by
      obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hn'
      rw [hcoord FJ hF₀ hF₀J eF heF]
      exact K.black_upper_comm hF₀ BiInterval.isUpper_standard le_rfl _ y)
    hgen
    (fun x => by
      rw [hπP, ← K.upper_black hP BiInterval.isUpper_standard hP₁.le]
      exact IsNormalMap.mem_range.2 ⟨_, rfl⟩)
    (fun x => by
      let r : Interval.Emb Gn Gf := Interval.Emb.reflect 4 (by norm_num [Gf, hn₁])
        (by norm_num [Gf, hn₀])
      let r' : Interval.Emb Gf Gn := Interval.Emb.reflect 4 (by norm_num [Gf, hn₀])
        (by norm_num [Gf, hn₁])
      let ρ : Interval.Emb P Pf := Interval.Emb.reflect 2 (by norm_num [Pf, hP₁])
        (by norm_num [Pf, hP₀])
      have hx : B.map r (star (star (B.map r' x))) = x := by
        rw [star_star, ← B.map_comp, B.map_congr (g := Interval.Emb.id Gf) (fun t => by
          show 4 - (4 - (t : ℝ)) = t
          ring), B.map_id]
      refine ⟨star (B.map r' x), ?_, ?_⟩
      · rw [hπP, conjOp_black hW hP hPf hP₁.le le_rfl ρ (fun _ => rfl),
          hcoord fJ hPf ⟨by norm_num [J₀, Pf], by norm_num [J₀, Pf]⟩ ef hef]
        conv_lhs => rw [← hx]
        rw [← B.map_star e, ← B.map_comp, ← B.map_comp]
        exact congrArg (K.black Pf hPf) (B.map_congr (fun t => by
          show (ef (r t) : ℝ) = 2 - (e t : ℝ)
          rw [hef, he]
          show (2 * (4 - (t : ℝ)) - 1) / 3 = _
          ring) _)
      · rw [hηr hn hf (by norm_num [hn₀]) (by norm_num [hn₁]) 1 r (fun t => by
          show 4 - (t : ℝ) = _
          norm_num), hx])
    (by
      obtain ⟨κ', R, hR, hRF, hg⟩ := hslice
      exact ⟨κ', R, hR, hRF, fun g h₁ h₂ => hg g h₂ h₁⟩)
    W hWc hWA hWG
  refine ⟨X, iX₁, iX₂, iX₃, A₁, ξ, hξ, v, hvc, hvJ, fun x u => ?_, fun y => ?_⟩
  · rw [← hcoord gJ isBlack_gluingBlack (by norm_num [J₀, gluingBlack]) eG heG]
    exact hvG x u
  · obtain ⟨m, hm, hm₁, hm₂, hm₃⟩ := hvN _ (IsNormalMap.mem_range.2 ⟨y, rfl⟩)
    exact ⟨m, hm, hm₁, hm₂, fun h => hm₃ fun x => by rw [hπP]; exact h _⟩

set_option maxHeartbeats 800000 in
-- the Hilbert tensor products make the unification of instances slow
/-- **The white edge of a vacuum sector.** -/
theorem exists_edge_white {C : Net} {D : BicolouredNet B C} (hB : B.IsConformal) (hfin : B.IsFinite)
    {V : B.CircleRep} (hV : V.IsVacuum) (hD : D.IsDefect) {K : Sector D D}
    [SeparableSpace K.space] {ζ : K.space}
    (hζ : IsCyclicSeparating (IsNormalMap.range (K.upper _ BiInterval.isUpper_standard)
      (K.upper_normal _ BiInterval.isUpper_standard)) ζ)
    (hW : ∀ y, hζ.subspace.conjOp (K.upper _ BiInterval.isUpper_standard y) =
      K.lower _ BiInterval.isLower_standard_reverse (D.map BiInterval.standard.flip (star y)))
    {U : Interval} (hU : U.hi - U.lo < 4) (hU₀ : U.lo = 0) (hU₂ : U.hi = 2) {η : V.space}
    (hη : IsCyclicSeparating (V.algebra U hU) η)
    (hηr : ∀ {I J : Interval} (hI : I.hi - I.lo < 4) (hJ : J.hi - J.lo < 4), 0 ≤ I.lo →
      I.hi ≤ 2 → ∀ (k : ℤ) (r : Interval.Emb I J), (∀ t, (r t : ℝ) = 4 * k - t) →
        ∀ x, hη.subspace.conjOp (V.act I hI x) = V.act J hJ (B.map r (star x)))
    {Gn : Interval} (hn : Gn.hi - Gn.lo < 4) (hn₀ : Gn.lo = 0) (hn₁ : Gn.hi = 1)
    {P : Interval} (hP : P.IsWhite) (hP₀ : P.lo = -1) (hP₁ : P.hi = -1 / 3)
    (e : Interval.Emb Gn P) (he : ∀ t, (e t : ℝ) = (2 * (t : ℝ) - 3) / 3)
    {G : Interval} (hG : G.hi - G.lo < 4) (hG₀ : G.lo = -1) (hG₁ : G.hi = 1)
    (eG : Interval.Emb G gluingWhite) (heG : ∀ t, (eG t : ℝ) = (2 * (t : ℝ) - 3) / 3) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (A₁ : VonNeumannAlgebra X) (ξ : X) (hξ : IsCyclicSeparating A₁ ξ)
      (v : K.space →ₗᵢ[ℂ] HilbertTensor X V.space),
      (∀ u ∈ hζ.naturalCone, v u ∈ (isCyclicSeparating_tensorVector hξ hη).naturalCone) ∧
      (∀ u, v (hζ.subspace.J u) = (isCyclicSeparating_tensorVector hξ hη).subspace.J (v u)) ∧
      (∀ x u, v (K.white _ isWhite_gluingWhite (B.map eG x) u) =
        HilbertTensor.map 1 (V.act G hG x) (v u)) ∧
      ∀ y, ∃ m ∈ spatialTensor A₁ (V.algebra U hU),
        (∀ u, v (K.upper _ BiInterval.isUpper_standard y u) = m (v u)) ∧
        (∀ u, v (star (K.upper _ BiInterval.isUpper_standard y) u) = star m (v u)) ∧
          ((∀ x, K.white P hP x * K.upper _ BiInterval.isUpper_standard y =
              K.upper _ BiInterval.isUpper_standard y * K.white P hP x) →
            ∀ x, HilbertTensor.map 1 (V.act Gn hn x) * m =
              m * HilbertTensor.map 1 (V.act Gn hn x)) := by
  let Jw : Interval := ⟨-(11 / 8), 11 / 8, by norm_num⟩
  let J₀ : Interval := ⟨-(23 / 12), -(1 / 12), by norm_num⟩
  let Gf : Interval := ⟨-1, 0, by norm_num⟩
  let Pf : Interval := ⟨-(5 / 3), -1, by norm_num⟩
  let F : Interval := ⟨-(11 / 8), 0, by norm_num⟩
  let F₀ : Interval := ⟨-(23 / 12), -1, by norm_num⟩
  let A₀ : Interval := ⟨-(11 / 8), -(5 / 4), by norm_num⟩
  let Th : Interval := ⟨0, 3, by norm_num⟩
  let A' : Interval := ⟨21 / 8, 11 / 4, by norm_num⟩
  let O : Interval := ⟨11 / 8, 11 / 4, by norm_num⟩
  let Ko : Interval := ⟨5 / 4, 23 / 8, by norm_num⟩
  let Jc : Interval := ⟨11 / 8, 21 / 8, by norm_num⟩
  have hw : Jw.hi - Jw.lo < 4 := by norm_num [Jw]
  have hJ₀ : J₀.IsWhite := ⟨by norm_num [J₀], by norm_num [J₀]⟩
  have hF₀ : F₀.IsWhite := ⟨by norm_num [F₀], by norm_num [F₀]⟩
  have hPf : Pf.IsWhite := ⟨by norm_num [Pf], by norm_num [Pf]⟩
  have hf : Gf.hi - Gf.lo < 4 := by norm_num [Gf]
  have hFl : F.hi - F.lo < 4 := by norm_num [F]
  have hAl : A₀.hi - A₀.lo < 4 := by norm_num [A₀]
  have hT : Th.hi - Th.lo < 4 := by norm_num [Th]
  have hA' : A'.hi - A'.lo < 4 := by norm_num [A']
  have hO : O.hi - O.lo < 4 := by norm_num [O]
  have hK : Ko.hi - Ko.lo < 4 := by norm_num [Ko]
  have hc : Jc.hi - Jc.lo < 4 := by norm_num [Jc]
  let aff := Interval.affine Jw J₀
  have haff : aff.IsPreserving := Interval.isPreserving_affine _ _
  let π : (B.alg Jw).Elements →⋆ₐ[ℂ] (K.space →L[ℂ] K.space) :=
    (K.white J₀ hJ₀).comp (B.mapHom aff haff)
  have hπ : IsNormalMap fun x => π x :=
    IsNormalMap.comp (K.white_normal J₀ hJ₀) (B.normalMapHom aff haff)
  have hcoord : ∀ {I I₀ : Interval} (h : Jw.lo ≤ I.lo ∧ I.hi ≤ Jw.hi) (hI₀ : I₀.IsWhite)
      (_ : J₀.lo ≤ I₀.lo ∧ I₀.hi ≤ J₀.hi) (e : Interval.Emb I I₀),
      (∀ t, (e t : ℝ) = (2 * (t : ℝ) - 3) / 3) → ∀ x,
        π (B.map (Interval.Emb.incl h.1 h.2) x) = K.white I₀ hI₀ (B.map e x) :=
    fun {I I₀} h hI₀ h₀ e he x => by
      show K.white J₀ hJ₀ (B.map aff _) = _
      rw [map_incl_affine h h₀ e (fun t => by
        rw [he]
        norm_num [Jw, J₀]
        ring), K.white_incl hI₀ hJ₀]
  have aF : F.lo ≤ A₀.lo ∧ A₀.hi ≤ F.hi := by norm_num [F, A₀]
  have aJ : Jw.lo ≤ A₀.lo ∧ A₀.hi ≤ Jw.hi := by norm_num [Jw, A₀]
  have FJ : Jw.lo ≤ F.lo ∧ F.hi ≤ Jw.hi := by norm_num [Jw, F]
  have gJ : Jw.lo ≤ G.lo ∧ G.hi ≤ Jw.hi := by norm_num [Jw, hG₀, hG₁]
  have nG : G.lo ≤ Gn.lo ∧ Gn.hi ≤ G.hi := by norm_num [hG₀, hG₁, hn₀, hn₁]
  have fG : G.lo ≤ Gf.lo ∧ Gf.hi ≤ G.hi := by norm_num [hG₀, hG₁, Gf]
  have fF : F.lo ≤ Gf.lo ∧ Gf.hi ≤ F.hi := by norm_num [F, Gf]
  have nJ : Jw.lo ≤ Gn.lo ∧ Gn.hi ≤ Jw.hi := by norm_num [Jw, hn₀, hn₁]
  have fJ : Jw.lo ≤ Gf.lo ∧ Gf.hi ≤ Jw.hi := by norm_num [Jw, Gf]
  have nT : Th.lo ≤ Gn.lo ∧ Gn.hi ≤ Th.hi := by norm_num [Th, hn₀, hn₁]
  have nU : U.lo ≤ Gn.lo ∧ Gn.hi ≤ U.hi := by norm_num [hU₀, hU₂, hn₀, hn₁]
  let eF : Interval.Emb F F₀ := Interval.affine F F₀
  have heF : ∀ t, (eF t : ℝ) = (2 * (t : ℝ) - 3) / 3 := fun t => by
    rw [show (eF t : ℝ) = _ from Interval.coe_affine_apply F F₀ t]
    norm_num [F, F₀]
    ring
  let ef : Interval.Emb Gf Pf := Interval.affine Gf Pf
  have hef : ∀ t, (ef t : ℝ) = (2 * (t : ℝ) - 3) / 3 := fun t => by
    rw [show (ef t : ℝ) = _ from Interval.coe_affine_apply Gf Pf t]
    norm_num [Gf, Pf]
    ring
  have hF₀J : J₀.lo ≤ F₀.lo ∧ F₀.hi ≤ J₀.hi := by norm_num [J₀, F₀]
  have hPJ : J₀.lo ≤ P.lo ∧ P.hi ≤ J₀.hi := by norm_num [J₀, hP₀, hP₁]
  have hπP : ∀ x, π (B.map (Interval.Emb.incl nJ.1 nJ.2) x) = K.white P hP (B.map e x) :=
    hcoord nJ hP hPJ e he
  -- the lower half left over
  let J : BiInterval := ⟨⟨-(1 / 12), 1, by norm_num⟩, by norm_num, by norm_num, false⟩
  have hJ : J.IsLower := ⟨rfl, by norm_num [J], by norm_num [J]⟩
  let Cs : Set (K.space →L[ℂ] K.space) := Set.range fun z => K.lower J hJ z
  have hNlow : ∀ n ∈ IsNormalMap.range (K.upper _ BiInterval.isUpper_standard)
      (K.upper_normal _ BiInterval.isUpper_standard), ∀ z,
      K.lower J hJ z * n = n * K.lower J hJ z := fun n hn z => by
    obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hn
    exact (K.upper_lower_comm BiInterval.isUpper_standard hJ
      (show (1 : ℝ) + 1 ≤ 2 by norm_num) (show (-2 : ℝ) ≤ -1 + -(1 / 12) by norm_num) y z).symm
  have hgen : ∀ y : K.space →L[ℂ] K.space, (∀ c ∈ Cs, c * y = y * c) →
      (∀ x, π (B.map (Interval.Emb.incl FJ.1 FJ.2) x) * y =
        y * π (B.map (Interval.Emb.incl FJ.1 FJ.2) x)) →
      y ∈ IsNormalMap.range (K.upper _ BiInterval.isUpper_standard)
        (K.upper_normal _ BiInterval.isUpper_standard) := fun y hc hF => by
    have hwhite : ∀ a, K.white F₀ hF₀ a * y = y * K.white F₀ hF₀ a := fun a => by
      have h := hF (B.map (Interval.affine F₀ F) a)
      rwa [hcoord FJ hF₀ hF₀J eF heF, show eF = Interval.affine F F₀ from rfl, ← B.map_comp,
        Interval.affine_comp_affine_self, B.map_id] at h
    have hlow : ∀ z, K.lower _ BiInterval.isLower_standard_reverse z ∘L y =
        y ∘L K.lower _ BiInterval.isLower_standard_reverse z := by
      have hJ₁ : BiInterval.standard.reverse.lo ≤ J.lo := by
        norm_num [J, BiInterval.standard, BiInterval.reverse]
      have hJ₂ : J.hi ≤ BiInterval.standard.reverse.hi := le_refl (1 : ℝ)
      have hL : BiInterval.standard.reverse.lo ≤ -2 - F₀.hi := by
        norm_num [F₀, BiInterval.standard, BiInterval.reverse]
      let j : BiInterval.Emb J BiInterval.standard.reverse := BiInterval.Emb.incl hJ₁ hJ₂
      let l : BiInterval.WhiteEmb F₀ BiInterval.standard.reverse :=
        BiInterval.WhiteEmb.below hF₀.1 hL
      have hgen' := hD.additivity_white j l <| by
        rw [show j.toEmb.range = Icc (-(1 / 12) : ℝ) 1 from Subtype.range_coe,
          show l.toEmb.range = Icc (-1 : ℝ) (-(1 / 12)) from ?_, union_comm]
        · exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
        · refine Subset.antisymm ?_ fun t ht => ⟨⟨-2 - t, ?_⟩, sub_sub_cancel (-2 : ℝ) t⟩
          · rintro _ ⟨t, rfl⟩
            have h₁ : -(23 / 12) ≤ (t : ℝ) := t.2.1
            have h₂ : (t : ℝ) ≤ -1 := t.2.2
            show (-1 : ℝ) ≤ -2 - (t : ℝ) ∧ -2 - (t : ℝ) ≤ -(1 / 12)
            constructor <;> linarith
          · show (-(23 / 12) : ℝ) ≤ -2 - t ∧ -2 - t ≤ -1
            constructor <;> linarith [ht.1, ht.2]
      refine fun z => (IsNormalMap.comp_eq_comp_of_generators (hgen'.2 (subset_generated _))
        (K.lower _ BiInterval.isLower_standard_reverse)
        (K.lower _ BiInterval.isLower_standard_reverse) (K.lower_normal _ _) (K.lower_normal _ _)
        y ?_ z).symm
      rintro _ (⟨w, rfl⟩ | ⟨a, rfl⟩)
      · refine ⟨D.map j w, rfl, ?_, ?_⟩
        · rw [K.lower_incl hJ BiInterval.isLower_standard_reverse]
          exact (hc _ ⟨w, rfl⟩).symm
        · rw [← (D.map_oriented j).map_star, K.lower_incl hJ BiInterval.isLower_standard_reverse]
          exact (hc _ ⟨star w, rfl⟩).symm
      · refine ⟨D.white l a, rfl, ?_, ?_⟩
        · rw [K.lower_white hF₀ BiInterval.isLower_standard_reverse]
          exact (hwhite a).symm
        · rw [← (D.white_oriented l).map_star, K.lower_white hF₀ BiInterval.isLower_standard_reverse]
          exact (hwhite (star a)).symm
    rw [← commutant_commutant (IsNormalMap.range _ _), mem_commutant_iff]
    intro b hb
    obtain ⟨z, hz⟩ := IsNormalMap.mem_range.1 (hζ.conjOp_mem hb)
    rw [← hζ.subspace.conjOp_conjOp b, ← hz, hW]
    exact hlow _
  obtain ⟨f, hfp, hfr, hf₀⟩ := exists_edge_move (T := Th) (U := U) (I := Gn) (a := 5 / 4) (b := 4)
    (p := 3) (q := 2) (by norm_num) (by norm_num)
    (.inr ⟨rfl, hU₂, hU₀.symm, by norm_num [Th], by norm_num [hn₁]⟩) nT
  have hcomm : (V.algebra Gf hf).commutant = V.algebra Th hT :=
    hV.commutant_algebra hB hf hT rfl (by norm_num [Gf, Th])
  have hslice := exists_edge_slice hB hfin hV (p := -4) (q := -(11 / 8)) (r := -(5 / 4)) (s := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hFl hAl hf rfl (by norm_num [F]) rfl
    rfl rfl (by norm_num [Gf]) (by norm_num) (by norm_num)
  have := hV.separableSpace hB
  obtain ⟨κ, hκ, W, hWc, hWA, hWG⟩ := exists_edge_isometry hw π hB hV hπ (O := O) (K := Ko)
    (A₀ := A₀) (G := G) (Jc := Jc) hO hK hAl hG hc (by norm_num [O, Ko]) (by norm_num [O, Ko])
    (fun a ha => mem_commutant_iff.2 fun b hb =>
      (mem_commutant_iff.1 (Net.CircleRep.algebra_le_commutant hG hK (by norm_num [hG₁, Ko])
        (by norm_num [hG₀, Ko]) hb) a ha).symm)
    rfl (by norm_num [Jc, Jw])
    (Net.CircleRep.algebra_mono hc hO (by norm_num [Jc, O]) (by norm_num [Jc, O]))
    (Interval.Emb.incl aJ.1 aJ.2) (fun _ => rfl)
    (by
      rw [← Net.CircleRep.algebra_translate hAl hA' (by norm_num [A₀, A']) (by norm_num [A₀, A'])]
      exact Net.CircleRep.algebra_mono hA' hO (by norm_num [A', O]) (by norm_num [A', O]))
    (Interval.Emb.incl gJ.1 gJ.2) (fun _ => rfl)
  obtain ⟨X, iX₁, iX₂, iX₃, A₁, ξ, hξ, v, hvc, hvJ, hvG, hvN⟩ := exists_edge hB hV hw hAl hFl hG hn
    hf hU hT aF aJ FJ gJ nG fG fF nJ fJ nT nU
    (by
      show Icc Gn.lo Gn.hi ∪ Icc Gf.lo Gf.hi = Icc G.lo G.hi
      rw [hn₀, hn₁, hG₀, hG₁, union_comm]
      exact Icc_union_Icc_eq_Icc (by norm_num [Gf]) (by norm_num))
    hcomm f hfp hfr hf₀ π hπ hζ hη (Cs := Cs)
    (by rintro _ ⟨z, rfl⟩; exact ⟨star z, map_star _ z⟩)
    (by
      rintro _ ⟨z, rfl⟩ x
      exact (K.white_lower_comm hJ₀ hJ (show -2 - -(23 / 12) ≤ (-(1 / 12) : ℝ) by norm_num)
        (B.map aff x) z).symm)
    (by rintro n hn' _ ⟨z, rfl⟩; exact hNlow n hn' z)
    (fun n hn' x => by
      obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hn'
      rw [hcoord FJ hF₀ hF₀J eF heF]
      exact K.white_upper_comm hF₀ BiInterval.isUpper_standard le_rfl _ y)
    hgen
    (fun x => by
      rw [hπP, ← K.upper_white hP BiInterval.isUpper_standard hP₀.ge]
      exact IsNormalMap.mem_range.2 ⟨_, rfl⟩)
    (fun x => by
      let r : Interval.Emb Gn Gf := Interval.Emb.reflect 0 (by norm_num [Gf, hn₁])
        (by norm_num [Gf, hn₀])
      let r' : Interval.Emb Gf Gn := Interval.Emb.reflect 0 (by norm_num [Gf, hn₀])
        (by norm_num [Gf, hn₁])
      let ρ : Interval.Emb P Pf := Interval.Emb.reflect (-2) (by norm_num [Pf, hP₁])
        (by norm_num [Pf, hP₀])
      have hx : B.map r (star (star (B.map r' x))) = x := by
        rw [star_star, ← B.map_comp, B.map_congr (g := Interval.Emb.id Gf) (fun t => by
          show 0 - (0 - (t : ℝ)) = t
          ring), B.map_id]
      refine ⟨star (B.map r' x), ?_, ?_⟩
      · rw [hπP, conjOp_white hW hP hPf hP₀.ge le_rfl ρ (fun _ => rfl),
          hcoord fJ hPf ⟨by norm_num [J₀, Pf], by norm_num [J₀, Pf]⟩ ef hef]
        conv_lhs => rw [← hx]
        rw [← B.map_star e, ← B.map_comp, ← B.map_comp]
        exact congrArg (K.white Pf hPf) (B.map_congr (fun t => by
          show (ef (r t) : ℝ) = -2 - (e t : ℝ)
          rw [hef, he]
          show (2 * (0 - (t : ℝ)) - 3) / 3 = _
          ring) _)
      · rw [hηr hn hf (by norm_num [hn₀]) (by norm_num [hn₁]) 0 r (fun t => by
          show 0 - (t : ℝ) = _
          norm_num), hx])
    hslice
    W hWc hWA hWG
  refine ⟨X, iX₁, iX₂, iX₃, A₁, ξ, hξ, v, hvc, hvJ, fun x u => ?_, fun y => ?_⟩
  · rw [← hcoord gJ isWhite_gluingWhite (by norm_num [J₀, gluingWhite]) eG heG]
    exact hvG x u
  · obtain ⟨m, hm, hm₁, hm₂, hm₃⟩ := hvN _ (IsNormalMap.mem_range.2 ⟨y, rfl⟩)
    exact ⟨m, hm, hm₁, hm₂, fun h => hm₃ fun x => by rw [hπP]; exact h _⟩

end FieldTheoryResults.ConformalNets
