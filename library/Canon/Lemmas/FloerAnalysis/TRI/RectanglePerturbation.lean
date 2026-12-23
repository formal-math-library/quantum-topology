/-
Perturbations of a family over rectangles away from the vertices.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TRI.FamilyOn
import Canon.Lemmas.FloerAnalysis.TRI.PerturbationTaming
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamily
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePerturbation

/-!
# Perturbations of families over rectangles

A family over rectangles is changed only for heights in an interval `(a, b)` and at points near
the segment from the centre of the disc to `1`, which is uniformly away from the four vertices.
On a compact convex body around this region the changed families form a first countable Baire
space; each of them extends by the given family to a family over rectangles, and finitely many
directions at each give a finite-dimensional family in the space.

## Main definitions and results

* `FloerAnalysis.rectangleBody`, `FloerAnalysis.rectangleCore`: the body and the region.
* `FloerAnalysis.PerturbedSpace`: the space, with `extendFamily` to all rectangles.
* `FloerAnalysis.isRectangleFamily_extendFamily`: the extensions are families over rectangles.
* `FloerAnalysis.baireSpace_perturbedSpace`: the Baire property.
* `FloerAnalysis.exists_perturbedRectangleFamily`: the family in given directions.
-/

open Complex Set Filter Metric Function HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-! ### The region -/

/-- The points of the disc within `1 / 3` of the segment from the centre to `1`. -/
def bodyDisc : Set ℂ :=
  closedBall 0 1 ∩ {z | |z.im| ≤ 1 / 3 ∧ -(1 / 3) ≤ z.re}

/-- The open region within `1 / 4` of that segment. -/
def coreDisc : Set ℂ := {z | |z.im| < 1 / 4 ∧ -(1 / 4) < z.re}

/-- The body of the heights in `[a/2, b+1]` and those points. -/
def rectangleBody (a b : ℝ) : Set (ℝ × ℂ) := Icc (a / 2) (b + 1) ×ˢ bodyDisc

/-- The region in which families are perturbed. -/
def rectangleCore (a b : ℝ) : Set (ℝ × ℂ) := Ioo a b ×ˢ coreDisc

/-- The body of points is compact, convex and a neighbourhood of the centre. -/
theorem bodyDisc_spec :
    IsCompact bodyDisc ∧ Convex ℝ bodyDisc ∧ (0 : ℂ) ∈ interior bodyDisc := by
  have h : {z : ℂ | |z.im| ≤ 1 / 3 ∧ -(1 / 3) ≤ z.re} =
      Complex.imCLM ⁻¹' Icc (-(1 / 3)) (1 / 3) ∩ Complex.reCLM ⁻¹' Ici (-(1 / 3)) := by
    ext z
    simp [abs_le]
  refine ⟨(isCompact_closedBall _ _).inter_right ?_, (convex_closedBall _ _).inter ?_, ?_⟩
  · rw [h]
    exact (isClosed_Icc.preimage Complex.imCLM.continuous).inter
      (isClosed_Ici.preimage Complex.reCLM.continuous)
  · rw [h]
    exact ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap).inter
      ((convex_Ici _).linear_preimage Complex.reCLM.toLinearMap)
  · refine mem_interior.2 ⟨ball 0 (1 / 4), fun z hz => ?_, isOpen_ball, by simp⟩
    rw [mem_ball_zero_iff] at hz
    refine ⟨mem_closedBall_zero_iff.2 (by linarith), ?_, ?_⟩
    · linarith [Complex.abs_im_le_norm z]
    · linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]

/-- The body is compact, convex and has interior points, for `a ≤ b`. -/
theorem rectangleBody_spec {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsCompact (rectangleBody a b) ∧ Convex ℝ (rectangleBody a b) ∧
      (interior (rectangleBody a b)).Nonempty := by
  obtain ⟨h1, h2, h3⟩ := bodyDisc_spec
  refine ⟨isCompact_Icc.prod h1, (convex_Icc _ _).prod h2, ⟨(a, 0), ?_⟩⟩
  rw [rectangleBody, interior_prod_eq, interior_Icc]
  exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- The vertices are on the left half of the circle. -/
theorem rectangleCorner_left (h : ℝ) (k : Fin 4) :
    ‖rectangleCorner h k‖ = 1 ∧ (rectangleCorner h k).re ≤ 0 := by
  fin_cases k
  · simp [rectangleCorner]
  · simp [rectangleCorner]
  · show ‖(heightPoint h : ℂ)‖ = 1 ∧ (heightPoint h : ℂ).re ≤ 0
    exact ⟨norm_stripMap_of_re_eq_zero (by simp),
      (re_stripMap_neg_of_re_eq_zero (by simp)).le⟩
  · simp [rectangleCorner]

/-- A point within `1 / 20` of a point of the left half of the circle is outside the body. -/
theorem notMem_bodyDisc_of_near {v z : ℂ} (hv : ‖v‖ = 1) (hre : v.re ≤ 0)
    (hz : ‖z - v‖ < 1 / 20) : z ∉ bodyDisc := by
  rintro ⟨-, hi, hr⟩
  have h1 := Complex.abs_re_le_norm (z - v)
  have h2 := Complex.abs_im_le_norm (z - v)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  have hn : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
  obtain ⟨h1', h1''⟩ := abs_le.1 (h1.trans hz.le)
  obtain ⟨h2', h2''⟩ := abs_le.1 (h2.trans hz.le)
  obtain ⟨hi', hi''⟩ := abs_le.1 hi
  nlinarith

/-- The body avoids the vertices. -/
theorem rectangleBody_subset {a b : ℝ} (ha : 0 < a) : rectangleBody a b ⊆ rectangleDomain := by
  rintro ⟨h, z⟩ ⟨hh, hz⟩
  refine ⟨lt_of_lt_of_le (half_pos ha) hh.1, hz.1, fun hv => ?_⟩
  rw [rectangleCorners_eq] at hv
  obtain ⟨k, hk⟩ := hv
  exact notMem_bodyDisc_of_near (rectangleCorner_left h k).1 (rectangleCorner_left h k).2
    (by rw [hk]; simp) hz

/-- Every point of a rectangle has a neighbourhood in the rectangles inside the body or outside
the region. -/
theorem body_or_outside {a b : ℝ} (ha : 0 < a) {q : ℝ × ℂ} :
    (∀ᶠ p in 𝓝[rectangleDomain] q, p ∈ rectangleBody a b) ∨
      ∀ᶠ p in 𝓝[rectangleDomain] q, p ∉ rectangleCore a b := by
  by_cases hq : q ∈ Ioo (a / 2) (b + 1) ×ˢ {z : ℂ | |z.im| < 1 / 3 ∧ -(1 / 3) < z.re}
  · left
    have ho : IsOpen (Ioo (a / 2) (b + 1) ×ˢ {z : ℂ | |z.im| < 1 / 3 ∧ -(1 / 3) < z.re}) :=
      isOpen_Ioo.prod ((isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_re))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hq), self_mem_nhdsWithin]
      with p hp hpD
    exact ⟨Ioo_subset_Icc_self hp.1, hpD.2.1, hp.2.1.le, hp.2.2.le⟩
  · right
    have hc : IsClosed (Icc a b ×ˢ {z : ℂ | |z.im| ≤ 1 / 4 ∧ -(1 / 4) ≤ z.re}) :=
      isClosed_Icc.prod ((isClosed_le (f := fun z : ℂ => |z.im|) (by fun_prop)
        continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re))
    have hqc : q ∉ Icc a b ×ˢ {z : ℂ | |z.im| ≤ 1 / 4 ∧ -(1 / 4) ≤ z.re} := fun h =>
      hq ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hqc)] with p hp hpc
    exact hp ⟨Ioo_subset_Icc_self hpc.1, hpc.2.1.le, hpc.2.2.le⟩

/-! ### The space -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Fields of endomorphisms over the pairs of a height and a point. -/
abbrev RectangleFields (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (d : ℕ) : Type _ :=
  ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x

variable (V : Set (SymmetricProductSpace S d))
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
  (J₀ : RectangleFields S d) (a b : ℝ)

/-- The values allowed to a changed family: almost complex, `i` on `V`, and those of `J₀` outside
the region. -/
def rectangleValues (q : ℝ × ℂ) (x : SymmetricProductSpace S d) :
    Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  {L | (∀ v, L (L v) = -v) ∧ (x ∈ V → ∀ v, L v = Complex.I • v) ∧
    (q ∉ rectangleCore a b → L = J₀ q x)}

/-- The smooth families over the body that differ from `J₀` only in the region and are nearly
symmetric. -/
abbrev PerturbedSpace : Type _ :=
  {J : FamilyOn.Family (Fin d → ℂ) (SymmetricProductSpace S d) (rectangleBody a b) //
    J ∈ FamilyOn.smoothFamilies (Fin d → ℂ) (rectangleBody a b) (rectangleValues V J₀ a b) ∧
      ∀ q ∈ rectangleBody a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J q}

variable {V g J₀ a b}

open Classical in
/-- A family over the body, continued by `J₀`. -/
def extendFamily (J₀ : RectangleFields S d)
    (J : FamilyOn.Family (Fin d → ℂ) (SymmetricProductSpace S d) (rectangleBody a b)) :
    RectangleFields S d :=
  fun q => if q ∈ rectangleBody a b then J q else J₀ q

/-- Outside the region an extension is `J₀`. -/
theorem extendFamily_eq_of_notMem (J : PerturbedSpace V g J₀ a b) {q : ℝ × ℂ}
    (hq : q ∉ rectangleCore a b) : extendFamily J₀ J.1 q = J₀ q := by
  classical
  by_cases hb : q ∈ rectangleBody a b
  · rw [show extendFamily J₀ J.1 q = J.1 q from if_pos hb]
    exact funext fun x => (J.2.1.2 q hb x).2.2 hq
  · exact if_neg hb

/-- **An extension is a family over rectangles.** -/
theorem isRectangleFamily_extendFamily {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {δ : ℝ → ℝ} (hJ₀ : IsRectangleFamily V g P δ J₀) (ha : 0 < a)
    (J : PerturbedSpace V g J₀ a b) : IsRectangleFamily V g P δ (extendFamily J₀ J.1) := by
  classical
  have hbody : ∀ q ∈ rectangleBody a b, extendFamily J₀ J.1 q = J.1 q := fun q hq => if_pos hq
  refine ⟨fun p hp => ?_, fun q hq => ?_, hJ₀.shift_smooth, fun h₁ h₂ h => ?_⟩
  · have hproj : Tendsto (fun c : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace S d) => c.1)
        (𝓝[rectangleDomain ×ˢ univ] p) (𝓝[rectangleDomain] p.1) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun c hc => hc.1
    rcases body_or_outside (a := a) (b := b) ha (q := p.1) with hev | hev
    · have hmem : p.1 ∈ rectangleBody a b := hev.self_of_nhdsWithin hp.1
      refine ((Scaling.contMDiffOn_of_coefficients_param (s := rectangleBody a b) (J := J.1)
        J.2.1.1 p ⟨hmem, mem_univ _⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hproj.eventually hev] with c hc using ⟨hc, mem_univ _⟩
      · filter_upwards [hproj.eventually hev] with c hc
        rw [hbody _ hc]
      · rw [hbody _ hmem]
    · refine (hJ₀.smooth p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hproj.eventually hev] with c hc
        rw [extendFamily_eq_of_notMem J hc]
      · rw [extendFamily_eq_of_notMem J (hev.self_of_nhdsWithin hp.1)]
  · by_cases hb : q ∈ rectangleBody a b
    · rw [hbody q hb]
      exact J.2.2 q hb
    · rw [show extendFamily J₀ J.1 q = J₀ q from if_neg hb]
      exact hJ₀.nearlySymmetric q hq
  · obtain ⟨ε, hε, hc⟩ := hJ₀.corners h₁ h₂ h
    refine ⟨min ε (1 / 20), lt_min hε (by norm_num), fun t ht k z hp hz => ?_⟩
    have hb : (t, z) ∉ rectangleBody a b := fun hb =>
      notMem_bodyDisc_of_near (rectangleCorner_left t k).1 (rectangleCorner_left t k).2
        (hz.trans_le (min_le_right _ _)) hb.2
    rw [show extendFamily J₀ J.1 (t, z) = J₀ (t, z) from if_neg hb]
    exact hc t ht k z hp (hz.trans_le (min_le_left _ _))

variable [CompactSpace S]

/-- In the smooth families over the body taming is an open condition. -/
theorem eventually_nearlySymmetric (ha : 0 < a) (hab : a ≤ b) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w)
    (J : PerturbedSpace V g J₀ a b) :
    ∀ᶠ K : FamilyOn.smoothFamilies (Fin d → ℂ) (rectangleBody a b) (rectangleValues V J₀ a b)
        in 𝓝 ⟨J.1, J.2.1⟩,
      ∀ q ∈ rectangleBody a b,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => K.1 q := by
  obtain ⟨hK, hconv, hint⟩ := rectangleBody_spec ha hab
  have hu : UniqueDiffOn ℝ (rectangleBody a b) := uniqueDiffOn_convex hconv hint
  set Q := FamilyOn.smoothFamilies (Fin d → ℂ) (rectangleBody a b) (rectangleValues V J₀ a b)
  have hc := FamilyOn.continuous_action hK hu (Q := Q) fun K hK => hK.1
  have hloc : ∀ q ∈ (univ : Set (rectangleBody a b)),
      ∀ᶠ l : Q × rectangleBody a b in 𝓝 (⟨J.1, J.2.1⟩, q),
        ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
          mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p w =
            l.1.1 l.2 (SymmetricProductSpace.mk p)
              (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
                SymmetricProductSpace.mk p v) →
          0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
    intro q _
    obtain ⟨C, -, hC⟩ := exists_forall_sum_sq_le_taming g hV hdiag hg
      (J := fun l : Q × rectangleBody a b => l.1.1 l.2) hc
      (fun l x hx v => (l.1.2.2 l.2 l.2.2 x).2.1 hx v) (l₀ := (⟨J.1, J.2.1⟩, q))
      fun p hp v w hv hw => (J.2.2 q q.2).2.2 0 (left_mem_Icc.2 zero_le_one) p hp v w hv hw
    filter_upwards [hC] with l hl p hp v w hv hvw
    obtain ⟨h0, hle⟩ := hl p (not_not.1 fun h => hp (hdiag ⟨p, h, rfl⟩)) v w hvw
    refine h0.lt_of_ne fun heq => ?_
    rw [← heq, mul_zero] at hle
    have hpos := sum_inner_self_pos g p hv
    have hnn : 0 ≤ ∑ k, g.inner (p k) (w k) (w k) := by
      rcases eq_or_ne w 0 with rfl | hw
      · exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (p k) (0 : ℂ))).ge
      · exact (sum_inner_self_pos g p hw).le
    rw [Finset.sum_add_distrib] at hle
    linarith
  have := isCompact_iff_compactSpace.1 hK
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (K : Q) (q : rectangleBody a b) => ∀ p : Fin d → S,
      SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk p w =
          K.1 q (SymmetricProductSpace.mk p)
            (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) hloc] with K hK' q hq
  refine ⟨⟨fun _ _ x v => (K.2.2 q hq x).1 v, ?_⟩,
    fun _ _ x hx v => (K.2.2 q hq x).2.1 hx v,
    fun _ _ p hp => hK' ⟨q, hq⟩ (mem_univ _) p hp⟩
  exact (Scaling.contMDiffOn_of_coefficients_param (s := rectangleBody a b) K.2.1).comp
    ((contMDiff_const (c := q)).prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hq, mem_univ _⟩

/-- **The space of changed families is a Baire space.** -/
theorem baireSpace_perturbedSpace (ha : 0 < a) (hab : a ≤ b) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w) :
    BaireSpace (PerturbedSpace V g J₀ a b) := by
  obtain ⟨hK, hconv, hint⟩ := rectangleBody_spec ha hab
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace (ContinuousMap.continuous _)
  set Q := FamilyOn.smoothFamilies (Fin d → ℂ) (rectangleBody a b) (rectangleValues V J₀ a b)
  have : BaireSpace Q := FamilyOn.baireSpace_smoothFamilies hK hconv hint fun q _ x => by
    have h : ∀ v, Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L (L v) := fun v =>
      continuous_id.clm_apply (continuous_id.clm_apply continuous_const)
    simp only [rectangleValues, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun v => isClosed_eq (h v) continuous_const).inter
      ((isClosed_iInter fun _ => isClosed_iInter fun v =>
        isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_eq continuous_id continuous_const))
  have ho : IsOpen {J : Q | ∀ q ∈ rectangleBody a b,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J.1 q} :=
    isOpen_iff_mem_nhds.2 fun J hJ =>
      eventually_nearlySymmetric ha hab hV hdiag hg ⟨J.1, J.2, hJ⟩
  have := ho.baireSpace
  let e : {J : Q | ∀ q ∈ rectangleBody a b,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J.1 q} ≃ₜ
        PerturbedSpace V g J₀ a b :=
    { toFun := fun J => ⟨J.1.1, J.1.2, J.2⟩
      invFun := fun J => ⟨⟨J.1, J.2.1⟩, J.2.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.baireSpace

/-- The space of changed families is first countable. -/
theorem firstCountableTopology_perturbedSpace (ha : 0 < a) (hab : a ≤ b) :
    FirstCountableTopology (PerturbedSpace V g J₀ a b) := by
  obtain ⟨hK, hconv, hint⟩ := rectangleBody_spec ha hab
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace (ContinuousMap.continuous _)
  have := FamilyOn.firstCountableTopology_smoothFamilies (A := rectangleValues V J₀ a b) hK
    (uniqueDiffOn_convex hconv hint)
  exact (Topology.IsInducing.subtypeVal.of_comp_iff.1 (show Topology.IsInducing
    (Subtype.val ∘ fun J : PerturbedSpace V g J₀ a b =>
      (⟨J.1, J.2.1⟩ : FamilyOn.smoothFamilies (Fin d → ℂ) (rectangleBody a b)
        (rectangleValues V J₀ a b))) from Topology.IsInducing.subtypeVal)).firstCountableTopology

/-! ### Directions -/

variable (V a b) in
/-- A direction of perturbation: a cut-off supported in the region and a field zero on `V`. -/
abbrev RectangleDirection : Type _ :=
  {y : (ℝ × ℂ → ℝ) × EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
    ContDiff ℝ ∞ y.1 ∧ (∀ q, y.1 q ∈ Icc (0 : ℝ) 1) ∧ HasCompactSupport y.1 ∧
      tsupport y.1 ⊆ rectangleCore a b ∧
      (∀ x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients y.2 x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) ∧
      ∀ x ∈ V, y.2 0 x = 0}

open PathCoefficients (coefficients) in
/-- **The family in given directions**, through a changed family: continuous in the space, smooth
in the parameters on all rectangles, with derivative the commutators. -/
theorem exists_perturbedRectangleFamily {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {δ : ℝ → ℝ} (hJ₀ : IsRectangleFamily V g P δ J₀) (ha : 0 < a) (hab : a ≤ b) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w)
    (J : PerturbedSpace V g J₀ a b) {m : ℕ} (y : Fin m → RectangleDirection V a b) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (F : EuclideanSpace ℝ (Fin m) → PerturbedSpace V g J₀ a b),
      IsOpen U ∧ 0 ∈ U ∧ F 0 = J ∧ ContinuousAt F 0 ∧
      (∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
        (fun e : EuclideanSpace ℝ (Fin m) × ((ℝ × ℂ) × (Fin d → ℂ)) =>
          coefficients (fun _ => extendFamily J₀ (F e.1).1 e.2.1) x₀ (0, e.2.2))
        (U ×ˢ (rectangleDomain ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) ∧
      ∀ (x₀ : SymmetricProductSpace S d) (q : (ℝ × ℂ) × (Fin d → ℂ)),
        q ∈ rectangleDomain ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
        ∀ c : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun r : ℝ =>
              coefficients (fun _ => extendFamily J₀ (F (r • c)).1 q.1) x₀ (0, q.2))
            (∑ i, (c i * (y i).1.1 q.1) • ((coefficients (y i).1.2 x₀ (0, q.2)).comp
                (coefficients (fun _ => extendFamily J₀ J.1 q.1) x₀ (0, q.2)) -
              (coefficients (fun _ => extendFamily J₀ J.1 q.1) x₀ (0, q.2)).comp
                (coefficients (y i).1.2 x₀ (0, q.2)))) 0 := by
  classical
  obtain ⟨hK, hconv, hint⟩ := rectangleBody_spec ha hab
  have hu : UniqueDiffOn ℝ (rectangleBody a b) := uniqueDiffOn_convex hconv hint
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace (ContinuousMap.continuous _)
  set Jx := extendFamily J₀ J.1
  have hJx := isRectangleFamily_extendFamily hJ₀ ha J
  obtain ⟨U₀, Jt, hU₀, h0, hJt0, hsq, hfix, hsm, hder⟩ :=
    exists_conjugate_family (D := rectangleDomain) (J := Jx)
      (fun q hq x v => (hJx.nearlySymmetric q hq).1.1 0 (left_mem_Icc.2 zero_le_one) x v)
      (contDiffOn_coefficients_family hJx.smooth) (Y := fun i => (y i).1.2)
      (fun i => (y i).2.2.2.2.2.1) (ψ := fun i => (y i).1.1) (fun i => (y i).2.1)
      fun i => (y i).2.2.1
  have hfix' : ∀ r q, q ∉ rectangleCore a b → Jt r q = J₀ q := fun r q hq => by
    funext x
    rw [hfix r q x fun i =>
      Or.inl (image_eq_zero_of_notMem_tsupport fun h => hq ((y i).2.2.2.2.1 h))]
    exact congrFun (extendFamily_eq_of_notMem J hq) x
  have hfixV : ∀ r q, ∀ x ∈ V, Jt r q x = Jx q x := fun r q x hx =>
    hfix r q x fun i => Or.inr ((y i).2.2.2.2.2.2 x hx)
  have hbD : rectangleBody a b ⊆ rectangleDomain := rectangleBody_subset ha
  -- on the rectangles the conjugates are changed only inside the body
  have hbc : ∀ q ∈ rectangleDomain, q ∉ rectangleBody a b → q ∉ rectangleCore a b :=
    fun q hq hb hc => hb ⟨⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, hq.2.1,
      hc.2.1.le.trans (by norm_num), by linarith [hc.2.2]⟩
  let Jb : (Fin m → ℝ) → RectangleFields S d := fun r q =>
    if q ∈ rectangleBody a b then Jt r q else J.1 q
  have hJb : ∀ r, ∀ q ∈ rectangleBody a b, Jb r q = Jt r q := fun r q hq => if_pos hq
  have hJb0 : ∀ q ∈ rectangleBody a b, Jb 0 q = Jx q := fun q hq => by rw [hJb 0 q hq, hJt0]
  have hsmb : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun e : (Fin m → ℝ) × ((ℝ × ℂ) × (Fin d → ℂ)) =>
        coefficients (fun _ => Jb e.1 e.2.1) x₀ (0, e.2.2))
      (U₀ ×ˢ (rectangleBody a b ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ =>
    ((hsm x₀).mono (prod_mono subset_rfl (prod_mono hbD subset_rfl))).congr fun e he => by
      rw [hJb e.1 e.2.1 he.2.1]
  have hev := eventually_isNearlySymmetricPathFor_family (g := g) hV hdiag hg hK subset_rfl hU₀ h0
    (Jt := Jb) (fun r hr q hq x v => by rw [hJb r q hq]; exact hsq r hr q (hbD hq) x v) hsmb
    (fun q hq => by rw [hJb0 q hq]; exact hJx.nearlySymmetric q (hbD hq)) fun r q x hqx => by
      by_cases hb : q ∈ rectangleBody a b
      · rw [hJb r q hb, hJb 0 q hb]
        exact (hfixV r q x (hqx.resolve_left (not_not.2 hb))).trans
          (hfixV 0 q x (hqx.resolve_left (not_not.2 hb))).symm
      · rw [show Jb r q = J.1 q from if_neg hb, show Jb 0 q = J.1 q from if_neg hb]
  obtain ⟨O, hO, hOo, hO0⟩ := _root_.eventually_nhds_iff.1 hev
  set e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  set U : Set (EuclideanSpace ℝ (Fin m)) := e ⁻¹' (U₀ ∩ O)
  have hsec : ∀ r ∈ U₀, ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun q : (ℝ × ℂ) × (Fin d → ℂ) => coefficients (fun _ => Jb r q.1) x₀ ((0 : ℝ), q.2))
      (rectangleBody a b ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := by
    intro r hr x₀
    have := (hsmb x₀).comp ((contDiff_const (c := r)).prodMk
      (contDiff_id : ContDiff ℝ ∞ (id : (ℝ × ℂ) × (Fin d → ℂ) → _))).contDiffOn
      (fun q hq => mk_mem_prod hr hq)
    exact this
  let F : EuclideanSpace ℝ (Fin m) → PerturbedSpace V g J₀ a b := fun c =>
    if h : c ∈ U then ⟨Jb (e c), ⟨hsec _ h.1, fun q hq x => by
      refine ⟨fun v => (hO _ h.2 q hq).1.1 0 (left_mem_Icc.2 zero_le_one) x v,
        fun hx v => (hO _ h.2 q hq).2.1 0 (left_mem_Icc.2 zero_le_one) x hx v, fun hc => ?_⟩
      rw [hJb _ q hq, hfix' _ q hc]⟩, fun q hq => hO _ h.2 q hq⟩
    else J
  have hUo : IsOpen U := (hU₀.inter hOo).preimage e.continuous
  have h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ U := by
    simpa [U] using (show (0 : Fin m → ℝ) ∈ U₀ ∩ O from ⟨h0, hO0⟩)
  have hF : ∀ c ∈ U, (F c).1 = Jb (e c) := fun c hc => by
    rw [show F c = _ from dif_pos hc]
  have hext : ∀ c ∈ U, ∀ q ∈ rectangleDomain, extendFamily J₀ (F c).1 q = Jt (e c) q := by
    intro c hc q hq
    by_cases hb : q ∈ rectangleBody a b
    · rw [show extendFamily J₀ (F c).1 q = (F c).1 q from if_pos hb, hF c hc, hJb _ q hb]
    · rw [show extendFamily J₀ (F c).1 q = J₀ q from if_neg hb, hfix' _ q (hbc q hq hb)]
  have hzero : F 0 = J := Subtype.ext <| by
    rw [hF 0 h0U, map_zero]
    funext q
    by_cases hb : q ∈ rectangleBody a b
    · rw [hJb0 q hb]
      exact if_pos hb
    · exact if_neg hb
  have hcont : ContinuousAt (fun c => (F c).1) 0 :=
    ((FamilyOn.continuousOn_of_contDiffOn (K := rectangleBody a b) hu (hU₀.inter hOo)
      (J := fun r => Jb r) fun x₀ => (hsmb x₀).mono (prod_mono inter_subset_left subset_rfl)
      ).continuousAt ((hU₀.inter hOo).mem_nhds h0U)).comp_of_eq e.continuous.continuousAt rfl
      |>.congr (eventually_of_mem (hUo.mem_nhds h0U) fun c hc => (hF c hc).symm)
  refine ⟨U, F, hUo, h0U, hzero, tendsto_subtype_rng.2 hcont.tendsto, fun x₀ => ?_,
    fun x₀ q hq c => ?_⟩
  · refine ((hsm x₀).comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun z hz => ⟨hz.1.1, hz.2⟩).congr fun z hz => ?_
    rw [hext z.1 hz.1 z.2.1 hz.2.1]
    rfl
  · have hd := hder x₀ q hq (e c)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [e, EuclideanSpace.equiv, Jx])
    have hlim : Tendsto (fun r : ℝ => r • c) (𝓝 0) (𝓝 0) := by
      simpa [Pi.smul_def'] using (continuous_id.smul (continuous_const (y := c))).tendsto (0 : ℝ)
    filter_upwards [hlim.eventually (hUo.mem_nhds h0U)] with r hr
    rw [hext _ hr q.1 hq.1, map_smul]

end FloerAnalysis
