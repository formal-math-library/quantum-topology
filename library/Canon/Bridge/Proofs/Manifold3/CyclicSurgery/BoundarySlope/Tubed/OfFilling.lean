/-
A split of a manifold straight at its torus gives a tubed position in each filling.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.CoreAngle
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Injective
import Canon.Lemmas.Manifold3.DehnFillingHausdorff
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Topology.SolidTorusRadial

/-!
# Tubed positions in fillings

A manifold split in two pieces, straight in a collar of its torus, gives a tubed position in a
filling: the collar is continued radially into the solid torus, and the core angle of the solid
torus, straightened on the boundary, is the angle that the position needs.  Its exponents are
coprime and vanish on the meridian, so the first is, up to sign, the distance of the two slopes.

## Main definitions

* `CyclicSurgery.Split`: the split manifold.

## Main results

* `CyclicSurgery.Split.exists_tubedPosition`: the position and its angle.
* `CyclicSurgery.Split.slope_null`, `CyclicSurgery.isBoundaryIncompressibleRel_congr`: the
  hypotheses on slope and surface, read in the filling.
-/

open Set Metric Topology Real
open scoped unitInterval NNReal

noncomputable section

namespace CyclicSurgery

/-- A space split in two closed pieces, straight in a collar of a torus. -/
structure Split (M : Type*) [TopologicalSpace M] where
  /-- The piece that carries the tubes. -/
  pieceOne : Set M
  /-- The other piece. -/
  pieceTwo : Set M
  isClosed_pieceOne : IsClosed pieceOne
  isClosed_pieceTwo : IsClosed pieceTwo
  union_eq_univ : pieceOne ∪ pieceTwo = univ
  /-- Half the number of circles on the torus. -/
  num : ℕ
  num_pos : 0 < num
  /-- The collar of the torus. -/
  collar : (Circle × Circle) × ℝ≥0 → M
  isOpenEmbedding_collar : IsOpenEmbedding collar
  collar_mem_pieceOne : ∀ q, collar q ∈ pieceOne ↔ ((q.1.2 : ℂ) ^ num).im ≤ 0
  collar_mem_pieceTwo : ∀ q, collar q ∈ pieceTwo ↔ 0 ≤ ((q.1.2 : ℂ) ^ num).im

namespace Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The torus. -/
def torus : C(Circle × Circle, M) :=
  ⟨fun q => S.collar (q, 0), S.isOpenEmbedding_collar.continuous.comp (by fun_prop)⟩

variable {W : Type*} [TopologicalSpace W] {j : M → W}
  {g : Unit → closedBall (0 : ℂ) 1 × Circle → W} {c : Unit → Circle → M}

/-- A filling of a split space has the tubed position that continues the collar radially. -/
theorem exists_position [T2Space M]
    (h : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus) c)
    (δ : C(Circle, Circle × Circle)) (hc : ∀ u, c () u = S.torus (δ u)) :
    ∃ (P : TubedPosition W) (Ψ : Circle × Circle ≃ₜ Circle × Circle), P.num = S.num ∧
      P.solid = range (g ()) ∧ P.pieceOne = j '' S.pieceOne ∧ P.pieceTwo = j '' S.pieceTwo ∧
      (∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r))) ∧
      (∀ q, g () (Complex.solidTorusCollar (0, Ψ q)) = j (S.torus q)) ∧
      ∀ u, Ψ (δ u) = (u, 1) := by
  have hseam : ∀ x, g () x ∈ range j ↔ ‖(x.1 : ℂ)‖ = 1 := h.apply_mem_range_iff_norm_eq_one ()
  have hpre : j ⁻¹' range (g ()) = range S.torus := h.preimage_range ()
  obtain ⟨hj, hg, -, hcov, hint, hbd, hmer⟩ := h
  replace hcov : range j ∪ range (g ()) = univ := by
    rwa [show (⋃ i, range (g i)) = range (g ()) from
      le_antisymm (iUnion_subset fun _ => subset_rfl) (subset_iUnion (fun i => range (g i)) ())]
      at hcov
  let bd : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun y =>
    Complex.solidTorusCollar (0, y)
  have hbdemb : IsEmbedding bd :=
    Complex.isOpenEmbedding_solidTorusCollar.isEmbedding.comp (isEmbedding_prodMkRight 0)
  have hT : IsEmbedding S.torus :=
    S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hrange : range (g () ∘ bd) = j '' range S.torus := by
    rw [← hbd ()]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨bd y, by simp [bd, Complex.solidTorusCollar_zero, Circle.norm_coe], rfl⟩
    · rintro ⟨⟨⟨u, hu⟩, v⟩, hn, rfl⟩
      refine ⟨(⟨u, by simpa [Submonoid.unitSphere] using hn⟩, v), congrArg (g ())
        (Prod.ext (Subtype.ext ?_) rfl)⟩
      simp [bd, Complex.solidTorusCollar_zero]
  obtain ⟨Ψ₀, hΨ₀⟩ := Manifold3.exists_homeomorph_of_range_eq_image
    ((hg ()).isEmbedding.comp hbdemb) hj.isEmbedding hrange
  let Ψ : Circle × Circle ≃ₜ Circle × Circle := hT.toHomeomorph.trans Ψ₀.symm
  have hΨ : ∀ q, g () (bd (Ψ q)) = j (S.torus q) := fun q => by
    rw [← Function.comp_apply (f := g ()), ← hΨ₀]
    exact congrArg j (congrArg Subtype.val (Ψ₀.apply_symm_apply (hT.toHomeomorph q)))
  let chart : (Circle × Circle) × ℝ → W := fun q =>
    if q.2 ≤ 0 then g () (Complex.solidTorusCollar ((-q.2).toNNReal, Ψ q.1))
    else j (S.collar (q.1, q.2.toNNReal))
  have hchart0 : ∀ q, chart (q, 0) = j (S.torus q) := fun q => by
    simp [chart, ← hΨ, bd]
  have hcont : Continuous chart :=
    Continuous.if_le ((hg ()).continuous.comp
        (Complex.isOpenEmbedding_solidTorusCollar.continuous.comp (by fun_prop)))
      (hj.continuous.comp (S.isOpenEmbedding_collar.continuous.comp (by fun_prop)))
      continuous_snd continuous_const (fun q hq => by
        simp only [hq, neg_zero, Real.toNNReal_zero]
        exact hΨ q.1)
  have hpos : ∀ (q : Circle × Circle) (r : ℝ≥0), chart (q, r) = j (S.collar (q, r)) := by
    intro q r
    rcases eq_or_lt_of_le r.coe_nonneg with hr | hr
    · obtain rfl : r = 0 := NNReal.coe_eq_zero.1 hr.symm
      exact hchart0 q
    · simp [chart, hr.not_ge]
  have hneg : ∀ (q : Circle × Circle) (r : ℝ≥0),
      chart (q, -(r : ℝ)) = g () (Complex.solidTorusCollar (r, Ψ q)) := by
    intro q r
    simp [chart]
  have hsplit : ∀ q : (Circle × Circle) × ℝ,
      (∃ (x : Circle × Circle) (r : ℝ≥0), q = (x, -(r : ℝ))) ∨
        ∃ (x : Circle × Circle) (r : ℝ≥0), 0 < r ∧ q = (x, (r : ℝ)) := by
    rintro ⟨x, t⟩
    rcases le_or_gt t 0 with h | h
    · exact .inl ⟨x, (-t).toNNReal, by rw [Real.coe_toNNReal _ (by linarith), neg_neg]⟩
    · exact .inr ⟨x, t.toNNReal, Real.toNNReal_pos.2 h, by rw [Real.coe_toNNReal _ h.le]⟩
  have hTmem : ∀ x (r : ℝ≥0), j (S.collar (x, r)) ∈ range (g ()) → r = 0 := fun x r hr => by
    obtain ⟨q, hq⟩ : S.collar (x, r) ∈ range S.torus := hpre ▸ hr
    exact (congrArg Prod.snd (S.isOpenEmbedding_collar.injective hq)).symm
  have hnorm : ∀ (r : ℝ≥0) y, g () (Complex.solidTorusCollar (r, y)) ∈ range j → r = 0 := by
    intro r y hy
    have h1 : (0 : ℝ) < 1 + r := by positivity
    have h2 := (hseam _).1 hy
    simp only [Complex.solidTorusCollar, norm_div, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg h1.le, div_eq_one_iff_eq h1.ne'] at h2
    exact NNReal.coe_eq_zero.1 (by linarith)
  have hinj : Function.Injective chart := by
    intro p q hpq
    rcases hsplit p with ⟨x, r, rfl⟩ | ⟨x, r, hr, rfl⟩ <;>
      rcases hsplit q with ⟨y, s, rfl⟩ | ⟨y, s, hs, rfl⟩ <;> simp only [hpos, hneg] at hpq
    · have e := Complex.isOpenEmbedding_solidTorusCollar.injective ((hg ()).injective hpq)
      rw [Prod.mk.injEq] at e
      rw [e.1, Ψ.injective e.2]
    · exact absurd (hTmem _ _ ⟨_, hpq⟩) hs.ne'
    · exact absurd (hTmem _ _ ⟨_, hpq.symm⟩) hr.ne'
    · have e := S.isOpenEmbedding_collar.injective (hj.injective hpq)
      rw [Prod.mk.injEq] at e
      rw [e.1, e.2]
  have hjchart : ∀ U, j ⁻¹' (chart '' U) =
      S.collar '' ((fun q : (Circle × Circle) × ℝ≥0 => (q.1, (q.2 : ℝ))) ⁻¹' U) := by
    intro U
    ext n
    constructor
    · rintro ⟨q, hq, e⟩
      rcases hsplit q with ⟨x, r, rfl⟩ | ⟨x, r, -, rfl⟩
      · rw [hneg] at e
        obtain rfl : r = 0 := hnorm r _ ⟨n, e.symm⟩
        rw [NNReal.coe_zero, neg_zero] at hq
        exact ⟨(x, 0), by simpa using hq, hj.injective ((hΨ x).symm.trans e)⟩
      · exact ⟨(x, r), hq, hj.injective ((hpos _ r).symm.trans e)⟩
    · rintro ⟨⟨x, r⟩, hq, rfl⟩
      exact ⟨(x, r), hq, hpos x r⟩
  have hgchart : ∀ U, g () ⁻¹' (chart '' U) = Complex.solidTorusCollar ''
      ((fun p : ℝ≥0 × (Circle × Circle) => (Ψ.symm p.2, -(p.1 : ℝ))) ⁻¹' U) := by
    intro U
    ext x
    constructor
    · rintro ⟨q, hq, e⟩
      rcases hsplit q with ⟨y, r, rfl⟩ | ⟨y, r, hr, rfl⟩
      · exact ⟨(r, Ψ y), by simpa using hq, (hg ()).injective ((hneg _ r).symm.trans e)⟩
      · exact absurd (hTmem _ _ ⟨x, e.symm.trans (hpos _ r)⟩) hr.ne'
    · rintro ⟨⟨r, y⟩, hq, rfl⟩
      exact ⟨(Ψ.symm y, -(r : ℝ)), hq, by rw [hneg, Ψ.apply_symm_apply]⟩
  have hopen : IsOpenMap chart := fun U hU => by
    rw [← isClosed_compl_iff]
    have e : (chart '' U)ᶜ =
        j '' (j ⁻¹' (chart '' U)ᶜ) ∪ g () '' (g () ⁻¹' (chart '' U)ᶜ) := by
      rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range,
        ← inter_union_distrib_left, hcov, inter_univ]
    rw [e, preimage_compl, preimage_compl, hjchart, hgchart]
    exact (hj.isClosedMap _
      (S.isOpenEmbedding_collar.isOpenMap _ (hU.preimage (by fun_prop))).isClosed_compl).union
      ((hg ()).isClosedMap _ (Complex.isOpenEmbedding_solidTorusCollar.isOpenMap _
        (hU.preimage (by fun_prop))).isClosed_compl)
  have hsolid : ∀ q, chart q ∈ range (g ()) ↔ q.2 ≤ 0 := fun q => by
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · rcases hsplit q with ⟨y, r, rfl⟩ | ⟨y, r, hr, rfl⟩
      · simp
      · rw [hpos] at hq; exact absurd (hTmem _ _ hq) hr.ne'
    · simp [chart, hq]
  have hpiece : ∀ (A : Set M) (p : Circle × Circle → Prop),
      (∀ q, S.collar q ∈ A ↔ p q.1) → ∀ q, chart q ∈ j '' A ↔ 0 ≤ q.2 ∧ p q.1 := by
    intro A p hA q
    constructor
    · rintro ⟨n, hn, e⟩
      have hm : n ∈ j ⁻¹' (chart '' {q}) := ⟨q, rfl, e.symm⟩
      rw [hjchart] at hm
      obtain ⟨⟨x, r⟩, hx, rfl⟩ := hm
      obtain rfl : (x, (r : ℝ)) = q := hx
      exact ⟨r.coe_nonneg, (hA _).1 hn⟩
    · rintro ⟨h0, hq⟩
      exact ⟨S.collar (q.1, q.2.toNNReal), (hA _).2 hq, by
        rw [← hpos, Real.coe_toNNReal _ h0]⟩
  let P : TubedPosition W :=
    { solid := range (g ())
      pieceOne := j '' S.pieceOne
      pieceTwo := j '' S.pieceTwo
      isClosed_solid := (hg ()).isClosed_range
      isClosed_pieceOne := hj.isClosedMap _ S.isClosed_pieceOne
      isClosed_pieceTwo := hj.isClosedMap _ S.isClosed_pieceTwo
      union_eq_univ := by
        rw [union_assoc, ← image_union, S.union_eq_univ, image_univ, union_comm, hcov]
      num := S.num
      num_pos := S.num_pos
      chart := chart
      isOpenEmbedding_chart := .of_continuous_injective_isOpenMap hcont hinj hopen
      chart_mem_solid := hsolid
      chart_mem_pieceOne := hpiece _ (fun x => ((x.2 : ℂ) ^ S.num).im ≤ 0) S.collar_mem_pieceOne
      chart_mem_pieceTwo := hpiece _ (fun x => 0 ≤ ((x.2 : ℂ) ^ S.num).im) S.collar_mem_pieceTwo
      solid_inter := by
        rintro z ⟨hzK, hz⟩
        obtain ⟨n, rfl⟩ : z ∈ range j :=
          hz.elim (fun h => image_subset_range _ _ h) fun h => image_subset_range _ _ h
        obtain ⟨q, rfl⟩ : n ∈ range S.torus := hpre ▸ hzK
        exact ⟨(q, 0), hchart0 q⟩ }
  refine ⟨P, Ψ, rfl, rfl, rfl, rfl, hpos, hΨ, fun u => hbdemb.injective ((hg ()).injective ?_)⟩
  rw [hΨ, ← hc, ← hmer () u]
  refine congrArg (g ()) (Prod.ext (Subtype.ext ?_) rfl)
  simp [bd, Complex.solidTorusCollar_zero, Manifold3.solidTorusMeridian]

/-- A filling of a split space has a tubed position with an angle of coprime exponents that
vanish on the meridian. -/
theorem exists_tubedPosition [T2Space M]
    (h : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus) c) {a b : ℤ}
    (δ : C(Circle, Circle × Circle)) (hδ : δ.Homotopic ⟨fun u => (u ^ a, u ^ b), by fun_prop⟩)
    (hc : ∀ u, c () u = S.torus (δ u)) :
    ∃ P : TubedPosition W, P.num = S.num ∧ P.solid = range (g ()) ∧
      P.pieceOne = j '' S.pieceOne ∧ P.pieceTwo = j '' S.pieceTwo ∧
      (∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r))) ∧
      ∃ (θ : C(↥(P.solid ∪ range P.chart), Circle)) (α β : ℤ),
        (∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 → θ ⟨P.angleChart p, .inr ⟨_, rfl⟩⟩ =
          Circle.exp (α * p.1 + β * p.2.1)) ∧
        IsCoprime α β ∧ α * a + β * b = 0 := by
  obtain ⟨P, Ψ, hnum, hK, h₁, h₂, hpos, hΨ, hmer⟩ := S.exists_position h δ hc
  obtain ⟨α, β, θ₀, hθ₀, hcop, hvan⟩ := exists_coreAngle Ψ δ hmer hδ
  refine ⟨P, hnum, hK, h₁, h₂, hpos, ?_⟩
  let Y : Set W := P.solid ∪ range P.chart
  let e := ((h.2.1 ()).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hK.symm)
  let e' := P.isOpenEmbedding_chart.isEmbedding.toHomeomorph
  let k : C(range P.chart, Circle × Circle) := ⟨fun z => (e'.symm z).1, by fun_prop⟩
  classical
  let θ : Y → Circle := fun z => if hz : (z : W) ∈ P.solid then θ₀ (e.symm ⟨z, hz⟩) else
    θ₀ (Complex.solidTorusCollar (0, Ψ (k ⟨z, z.2.resolve_left hz⟩)))
  have hθc : ∀ q : (Circle × Circle) × ℝ, 0 ≤ q.2 → ∀ hz : P.chart q ∈ Y,
      θ ⟨P.chart q, hz⟩ = θ₀ (Complex.solidTorusCollar (0, Ψ q.1)) := fun q hq hz => by
    by_cases hs : P.chart q ∈ P.solid
    · simp only [θ, dif_pos hs]
      refine congrArg θ₀ ((Homeomorph.symm_apply_eq e).2 (Subtype.ext ?_))
      have h0 : q.2 = 0 := le_antisymm ((P.chart_mem_solid q).1 hs) hq
      show P.chart q = g () (Complex.solidTorusCollar (0, Ψ q.1))
      rw [hΨ, show q = (q.1, ((0 : ℝ≥0) : ℝ)) from Prod.ext rfl (by simpa using h0), hpos]
      rfl
    · simp only [θ, dif_neg hs]
      exact congrArg (fun z : (Circle × Circle) × ℝ => θ₀ (Complex.solidTorusCollar (0, Ψ z.1)))
        (e'.symm_apply_apply q)
  let A : Set Y := {z | (z : W) ∈ P.solid}
  let B : Set Y := {z | (z : W) ∈ range j}
  have hAB : A ∪ B = univ := eq_univ_of_forall fun z => by
    rcases (P.union_eq_univ ▸ mem_univ (z : W) :
      (z : W) ∈ P.solid ∪ P.pieceOne ∪ P.pieceTwo) with (h | h) | h
    exacts [.inl h, .inr (image_subset_range j _ (h₁ ▸ h)), .inr (image_subset_range j _ (h₂ ▸ h))]
  have hcA : ContinuousOn θ A := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e1 : A.domRestrict θ = fun z : A => θ₀ (e.symm ⟨z.1.1, z.2⟩) := funext fun z =>
      dif_pos (show (z.1 : W) ∈ P.solid from z.2)
    rw [e1]
    fun_prop
  have hcB : ContinuousOn θ B := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hchartB : ∀ z : B, (z.1 : W) ∈ range P.chart := fun z => by
      rcases z.1.2 with hs | hs
      · obtain ⟨n, hn⟩ := z.2
        refine P.solid_inter ⟨hs, ?_⟩
        rw [← hn, h₁, h₂]
        exact ((S.union_eq_univ ▸ mem_univ n : n ∈ S.pieceOne ∪ S.pieceTwo)).imp
          (mem_image_of_mem j) (mem_image_of_mem j)
      · exact hs
    have e1 : B.domRestrict θ =
        fun z : B => θ₀ (Complex.solidTorusCollar (0, Ψ (k ⟨z.1.1, hchartB z⟩))) := by
      funext z
      obtain ⟨q, hq⟩ := hchartB z
      have hq0 : 0 ≤ q.2 := by
        obtain ⟨n, hn⟩ := z.2
        have hmem : P.chart q ∈ P.pieceOne ∪ P.pieceTwo := by
          rw [hq, ← hn, h₁, h₂]
          exact ((S.union_eq_univ ▸ mem_univ n : n ∈ S.pieceOne ∪ S.pieceTwo)).imp
            (mem_image_of_mem j) (mem_image_of_mem j)
        exact hmem.elim (fun h => ((P.chart_mem_pieceOne q).1 h).1)
          fun h => ((P.chart_mem_pieceTwo q).1 h).1
      have hz : (z.1 : Y) = ⟨P.chart q, hq ▸ z.1.2⟩ := Subtype.ext hq.symm
      show θ z.1 = _
      refine (congrArg θ hz).trans ((hθc q hq0 _).trans ?_)
      refine congrArg (fun y => θ₀ (Complex.solidTorusCollar (0, Ψ y))) ?_
      exact (congrArg Prod.fst (e'.symm_apply_apply q)).symm.trans
        (congrArg (fun z => (e'.symm z).1) (Subtype.ext hq))
    rw [e1]
    exact θ₀.continuous.comp (Complex.isOpenEmbedding_solidTorusCollar.continuous.comp
      (continuous_const.prodMk (Ψ.continuous.comp (k.continuous.comp (by fun_prop)))))
  have hθcont : Continuous θ := continuousOn_univ.1 (hAB ▸ hcA.union_of_isClosed hcB
    (P.isClosed_solid.preimage continuous_subtype_val)
    (h.1.isClosed_range.preimage continuous_subtype_val))
  exact ⟨⟨θ, hθcont⟩, α, β, fun p hp => (hθc ((Circle.exp p.1, Circle.exp p.2.1), p.2.2) hp
    (.inr ⟨_, rfl⟩)).trans (hθ₀ p.1 p.2.1), hcop, hvan⟩

/-- The exponent along the slope is, up to sign, the distance to the meridian. -/
theorem natAbs_exponent_eq {α β a b : ℤ} (h : α * a + β * b = 0) (hαβ : IsCoprime α β)
    (hab : IsCoprime a b) : α.natAbs = b.natAbs := by
  have h₁ : b ∣ α := hab.symm.dvd_of_dvd_mul_right ⟨-β, by linarith⟩
  have h₂ : α ∣ b := hαβ.dvd_of_dvd_mul_left ⟨-a, by linarith⟩
  exact Int.natAbs_eq_of_dvd_dvd h₂ h₁

/-- With an injective torus the slope is no null loop of the pieces in the filling. -/
theorem slope_null {P : TubedPosition W} (hj : IsEmbedding j)
    (h₁ : P.pieceOne = j '' S.pieceOne) (h₂ : P.pieceTwo = j '' S.pieceTwo)
    (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
    (hT : ∀ q, Function.Injective (FundamentalGroup.map S.torus q))
    (a : P.manifold) (l : Path a a) (p : ℝ × ℝ × ℝ) (n : ℤ) (hp : 0 ≤ p.2.2)
    (hl : ∀ t : I, P.angleChart (p.1 + n * (2 * π) * t, p.2) = l t)
    (hnull : l.Homotopic (Path.refl a)) : n = 0 := by
  have hM : P.manifold = range j := by
    rw [TubedPosition.manifold, h₁, h₂, ← image_union, S.union_eq_univ, image_univ]
  let r : ℝ≥0 := p.2.2.toNNReal
  let κ : C(Circle × Circle, M) :=
    ⟨fun q => S.collar (q, r), S.isOpenEmbedding_collar.continuous.comp (by fun_prop)⟩
  have hom : S.torus.Homotopic κ := ⟨
    { toFun := fun z => S.collar (z.2, Real.toNNReal ((z.1 : ℝ) * p.2.2))
      continuous_toFun := S.isOpenEmbedding_collar.continuous.comp (by fun_prop)
      map_zero_left := fun q => by simp [torus]
      map_one_left := fun q => by simp [κ, r] }⟩
  let q₀ : Circle × Circle := (Circle.exp p.1, Circle.exp p.2.1)
  let L : Path q₀ q₀ :=
    ⟨⟨fun t => (Circle.exp (p.1 + n * (2 * π) * t), Circle.exp p.2.1), by fun_prop⟩,
      by simp [q₀], by simp [q₀, Circle.exp_add]⟩
  let em : M ≃ₜ P.manifold := hj.toHomeomorph.trans (Homeomorph.setCongr hM.symm)
  have hval : ∀ q, ((em (κ q) : P.manifold) : W) = P.chart (q, p.2.2) := fun q => by
    show j (S.collar (q, r)) = _
    rw [← hpos, Real.coe_toNNReal _ hp]
  have hbase : em (κ q₀) = a := Subtype.ext (by
    rw [hval, ← l.source, ← hl 0]
    simp [q₀, TubedPosition.angleChart])
  have hLl : (L.map κ.continuous).map em.continuous = l.cast hbase hbase :=
    Path.ext (funext fun t => Subtype.ext ((hval _).trans (hl t)))
  have h1 : ((L.map κ.continuous).map em.continuous).Homotopic (Path.refl (em (κ q₀))) := by
    rw [hLl]
    rw [show Path.refl (em (κ q₀)) = (Path.refl a).cast hbase hbase from
      Path.ext (funext fun _ => hbase)]
    exact hnull.pathCast hbase hbase
  have hL : L.Homotopic (Path.refl q₀) := TubedPosition.homotopic_refl_of_injective
    (Canon.fundamentalGroup_map_injective_of_homotopic hom (hT q₀)) L
    (TubedPosition.homotopic_refl_of_injective
      (Canon.fundamentalGroup_map_bijective_of_homeomorph em (κ q₀)).1 (L.map κ.continuous) h1)
  have := angle_change_eq_of_homotopic (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))
    hL ⟨fun t => p.1 + n * (2 * π) * t, by fun_prop⟩ (ContinuousMap.const I p.1)
    (fun t => rfl) (fun t => rfl)
  simp at this
  exact this

end Split

/-- A homeomorphism carries relative boundary incompressibility. -/
theorem isBoundaryIncompressibleRel_congr {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : N ≃ₜ M) {B S : Set M} (h : Manifold3.IsBoundaryIncompressibleRel B S) :
    Manifold3.IsBoundaryIncompressibleRel (e ⁻¹' B) (e ⁻¹' S) := by
  intro x y α hx hy ⟨β, hβ, hhom⟩
  let eS : C(↥(e ⁻¹' S), S) := ⟨fun z => ⟨e z, z.2⟩, by fun_prop⟩
  let eS' : C(S, ↥(e ⁻¹' S)) :=
    ⟨fun z => ⟨e.symm z, by simp [z.2]⟩, by fun_prop⟩
  obtain ⟨β', hβ', hhom'⟩ := h (eS x) (eS y) (α.map eS.continuous) hx hy
    ⟨β.map e.continuous, by rintro _ ⟨t, rfl⟩; exact hβ ⟨t, rfl⟩, hhom.map (e : C(N, M))⟩
  have ex : eS' (eS x) = x := Subtype.ext (e.symm_apply_apply _)
  have ey : eS' (eS y) = y := Subtype.ext (e.symm_apply_apply _)
  refine ⟨(β'.map eS'.continuous).cast ex.symm ey.symm, fun t => ?_, ?_⟩
  · show e (e.symm (β' t : M)) ∈ B
    rw [e.apply_symm_apply]
    exact hβ' t
  · have e1 : α = ((α.map eS.continuous).map eS'.continuous).cast ex.symm ey.symm :=
      Path.ext (funext fun t => Subtype.ext (e.symm_apply_apply _).symm)
    rw [e1]
    exact (hhom'.map eS').pathCast ex.symm ey.symm

end CyclicSurgery
