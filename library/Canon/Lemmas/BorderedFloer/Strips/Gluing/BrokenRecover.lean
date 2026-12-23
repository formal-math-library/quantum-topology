/-
Late maps near a broken curve from the weighted parts of their sections.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenCurveWinding
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenMatched

/-!
# Late maps from weighted parts

A weighted section determines the parameter and the components away from the neck, and at the
neck where the weight is not zero.  The tuples of a late map near a broken curve are those of the
sections of the two levels up to the middle of the neck and beyond it.  So late maps whose
sections have equal weighted parts are equal: gluing is injective on maps.

## Main results

* `BorderedFloer.Strips.Gluing.eq_of_mul_sectionEnd_eq`: what a weighted section determines.
* `BorderedFloer.Strips.CurveModel.eventually_stripForm_eq`: one level.
* `BorderedFloer.Strips.eventually_eq_of_mul_eq`: **late maps from weighted parts**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

namespace Gluing

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ ι : Type*} [Fintype γ] [Fintype ι] {ch : γ ↪ ι}
  {I : Set ℝ} {S : GluingSystem ι d} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Elements with equal products at an end differ by an insertion of the complementary cut-off. -/
theorem End.sub_eq_inn_of_mul_eq {A W X : Type*} [CommRing A] [Algebra ℝ A] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ : A →ₐ[ℝ] W →L[ℝ] W}
    {U : Ideal A} (e : End ρ U X) {a : A} {x x' : X} (h : e.mul a x = e.mul a x') :
    x - x' = e.inn (ρ (1 - a) (e.out (x - x'))) := by
  rw [End.mul_apply, End.mul_apply] at h
  rw [map_sub e.out, map_sub, map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 h

/-- Multiplying at an end moved up the neck. -/
theorem IsNeck.mul_leftEnd {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W}
    {T : ℝ → W ≃ₗᵢ[ℝ] W} (hρ : IsNeck ρ T) {r R : ℝ} (e : End ρ (supportedIn (Ici r)) X)
    (hR : 2 * r ≤ R) (a : slowFunctions) (x : X) :
    (hρ.leftEnd e hR).mul a x = e.mul (timeTranslate (-R) a) x :=
  End.mul_moved e a x

/-- Multiplying at an end moved down the neck. -/
theorem IsNeck.mul_rightEnd {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W}
    {T : ℝ → W ≃ₗᵢ[ℝ] W} (hρ : IsNeck ρ T) {r R : ℝ} (e : End ρ (supportedIn (Iic (-r))) X)
    (hR : 2 * r ≤ R) (a : slowFunctions) (x : X) :
    (hρ.rightEnd e hR).mul a x = e.mul (timeTranslate (-(-R)) a) x :=
  End.mul_moved e a x

set_option maxSynthPendingDepth 3 in
/-- **What a weighted section determines**: the parameter, the components outside the end and,
where the weight is not zero, those at the end. -/
theorem eq_of_mul_sectionEnd_eq (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hS : IsIsolatedCharts S.glue ch I) {f : slowFunctions} (hf : 1 - f ∈ supportedIn I)
    {y y' : Q × S.sections p}
    (h : ((sectionEnd hp' hp hW hS.1).withParam Q).mul f y =
      ((sectionEnd hp' hp hW hS.1).withParam Q).mul f y') :
    y.1 = y'.1 ∧
      (∀ k ∉ range ch, (y.2 : ι → TR.StripSections d p) k =
        (y'.2 : ι → TR.StripSections d p) k) ∧
      ∀ m, ∀ x ∈ strip, (f : ℝ → ℝ) x.2 ≠ 0 →
        CR.rep ((y.2 : ι → TR.StripSections d p) (ch m)) x =
          CR.rep ((y'.2 : ι → TR.StripSections d p) (ch m)) x := by
  have hz : y - y' = ((sectionEnd hp' hp hW hS.1).withParam Q).inn (neckMul γ hW (1 - f)
      (((sectionEnd hp' hp hW hS.1).withParam Q).out (y - y'))) :=
    End.sub_eq_inn_of_mul_eq _ h
  have hcomp : ((y - y').2 : ι → TR.StripSections d p) = extend ch _ (neckMul γ hW (1 - f)
      (((sectionEnd hp' hp hW hS.1).withParam Q).out (y - y'))) :=
    (congrArg (fun z : Q × S.sections p => (z.2 : ι → TR.StripSections d p)) hz).trans
      (combine_extend hp hp' hS fun m x hx hxI => rep_neckMul_eq_zero hW hf _ m hx hxI)
  refine ⟨sub_eq_zero.1 (congrArg Prod.fst hz), fun k hk => ?_, fun m x hx hne => ?_⟩
  · have h' := (congrFun hcomp k).trans (extend_apply_of_notMem _ hk)
    exact sub_eq_zero.1 h'
  · have h' : (y.2 : ι → TR.StripSections d p) (ch m) - (y'.2 : ι → TR.StripSections d p) (ch m) =
        jetMul hW (1 - f) ((y.2 : ι → TR.StripSections d p) (ch m) -
          (y'.2 : ι → TR.StripSections d p) (ch m)) :=
      (congrFun hcomp (ch m)).trans (extend_apply ch _ m)
    have hrep := congrArg (fun ξ => CR.rep ξ x) h'
    simp only [rep_jetMul hW (1 - f) _ hx, coe_one_sub] at hrep
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_eq_left] at hrep
    have h0 := (smul_eq_zero.1 hrep).resolve_left hne
    rw [← TR.stripClamp_of_mem hx, ← TR.stripEval_apply hp hp', map_sub] at h0
    have h1 := sub_eq_zero.1 h0
    rwa [TR.stripEval_apply, TR.stripEval_apply, TR.stripClamp_of_mem hx] at h1

/-- Sections that differ from one by sections with one value agree. -/
theorem rep_eq_of_rep_sub_eq (hp : 2 < p) (hp' : p ≠ ⊤) {ξ η η' : TR.StripSections d p} {a : ℝ × ℝ}
    (ha : a ∈ strip) (h : CR.rep (η - ξ) a = CR.rep (η' - ξ) a) : CR.rep η a = CR.rep η' a := by
  rw [← TR.stripClamp_of_mem ha, ← TR.stripEval_apply hp hp', ← TR.stripEval_apply hp hp',
    map_sub, map_sub] at h
  rw [← TR.stripClamp_of_mem ha, ← TR.stripEval_apply hp hp', ← TR.stripEval_apply hp hp']
  exact sub_left_inj.1 h

set_option maxSynthPendingDepth 3 in
/-- What the weighted increments of a lower level determine. -/
theorem eq_of_mul_leftEnd_eq (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {r₀ s : ℝ}
    (hS : IsIsolatedCharts S.glue ch (Ici r₀)) (hR : 2 * r₀ ≤ s) (hpos : 0 < s) {q q' : Q}
    (ξ η η' : S.sections p)
    (h : ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hR).mul
        (neckWeight s) (q, η - ξ) =
      ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hR).mul
        (neckWeight s) (q', η' - ξ)) :
    q = q' ∧
      (∀ k ∉ range ch, (η : ι → TR.StripSections d p) k = (η' : ι → TR.StripSections d p) k) ∧
      ∀ m, ∀ a ∈ strip, 8 * a.2 < 9 * s →
        CR.rep ((η : ι → TR.StripSections d p) (ch m)) a =
          CR.rep ((η' : ι → TR.StripSections d p) (ch m)) a := by
  have e := (IsNeck.mul_leftEnd (isNeck_neckMul hW)
    ((sectionEnd hp' hp hW hS.1).withParam Q) hR)
  replace h := ((e _ _).symm.trans h).trans (e _ _)
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_mul_sectionEnd_eq hp hp' hW hS
    (f := timeTranslate (-s) (neckWeight s))
    (by rw [← map_one (timeTranslate (-s)), ← map_sub]
        exact timeTranslate_mem_Ici hR _ (isSplit_neck hpos).compl_mem) h
  refine ⟨h₁, fun k hk => sub_left_inj.1 (h₂ k hk), fun m a ha hlt =>
    rep_eq_of_rep_sub_eq hp hp' ha (h₃ m a ha ?_)⟩
  rw [coe_timeTranslate, ← sub_eq_add_neg]
  exact neckWeight_ne_zero hpos (by linarith)

set_option maxSynthPendingDepth 3 in
/-- What the weighted increments of an upper level determine. -/
theorem eq_of_mul_rightEnd_eq (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {r₀ s : ℝ}
    (hS : IsIsolatedCharts S.glue ch (Iic (-r₀))) (hR : 2 * r₀ ≤ s) (hpos : 0 < s) {q q' : Q}
    (ξ η η' : S.sections p)
    (h : ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hR).mul
        (1 - neckWeight s) (q, η - ξ) =
      ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hR).mul
        (1 - neckWeight s) (q', η' - ξ)) :
    q = q' ∧
      (∀ k ∉ range ch, (η : ι → TR.StripSections d p) k = (η' : ι → TR.StripSections d p) k) ∧
      ∀ m, ∀ a ∈ strip, -(9 * s) < 8 * a.2 →
        CR.rep ((η : ι → TR.StripSections d p) (ch m)) a =
          CR.rep ((η' : ι → TR.StripSections d p) (ch m)) a := by
  have e := (IsNeck.mul_rightEnd (isNeck_neckMul hW)
    ((sectionEnd hp' hp hW hS.1).withParam Q) hR)
  replace h := ((e _ _).symm.trans h).trans (e _ _)
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_mul_sectionEnd_eq hp hp' hW hS
    (f := timeTranslate (-(-s)) (1 - neckWeight s))
    (by rw [← map_one (timeTranslate (-(-s))), ← map_sub, map_one, sub_sub_cancel]
        exact timeTranslate_mem_Iic hR _ (isSplit_neck hpos).mem) h
  refine ⟨h₁, fun k hk => sub_left_inj.1 (h₂ k hk), fun m a ha hlt =>
    rep_eq_of_rep_sub_eq hp hp' ha (h₃ m a ha ?_)⟩
  rw [coe_timeTranslate, neg_neg, coe_one_sub, sub_ne_zero]
  exact (neckWeight_ne_one hpos (by linarith)).symm

end Gluing

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set H.Surface}
  {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ) {γ : Type*} (ch : γ ↪ Fin M.cover.size)
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hc : IsSimpleCurve H J x y ρs Pm Pp E u v} {δ : ℝ} {b b' : ℕ → M.data.Parameter}
  {c : ℕ → ℝ} {G G' : ℕ → Set X} {I : ℕ → Set ℝ}
  {w w' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {ξ : (M.cover.system hc.isStripMap (M.isFrame hc.boundary hc.isStripMap)).sections p}
  {η η' : ℕ → (M.cover.system hc.isStripMap (M.isFrame hc.boundary hc.isStripMap)).sections p}

/-- **One level.**  Sections with one parameter, equal outside the charts `ch` and in them at the
times in `T n`, have late maps that agree over the heights in `T n`. -/
theorem eventually_stripForm_eq (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsec : M.IsPartSections hc δ b c G I w ξ η) (hsec' : M.IsPartSections hc δ b' c G' I w' ξ η')
    (hb : Tendsto b atTop (𝓝 0))
    (hch : ∀ m, (M.cover.nbhd (ch m) ∩ (Pm ∪ Pp)).Nonempty)
    {T : ℕ → Set ℝ} (hT : ∀ n, IsOpen (T n)) (hTI : ∀ᶠ n in atTop, T n ⊆ I n)
    (hT0 : ∀ R : ℝ, ∀ᶠ n in atTop, Icc (-R) R ⊆ T n) :
    ∀ᶠ n in atTop, b n = b' n → (∀ i ∉ range ch, (η n).1 i = (η' n).1 i) →
      (∀ m, ∀ a ∈ strip, a.2 ∈ T n → CR.rep ((η n).1 (ch m)) a = CR.rep ((η' n).1 (ch m)) a) →
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ T n,
        stripForm (w n) (σ, t + c n) = stripForm (w' n) (σ, t + c n) := by
  have hv := hc.isStripMap
  obtain ⟨C, hC⟩ := M.data.exists_deform_bound hv
  filter_upwards [hsec.small, hsec'.small, hsec.tuples, hsec'.tuples, hb.eventually hC, hTI,
    hT0 C] with n hsm hsm' ⟨B, hB, htup⟩ ⟨B', hB', htup'⟩ hCn hTIn hTC heq hout hin σ hσ t ht
  have hcurve : ∀ r ∉ Pm ∪ Pp, (M.data.deform (b n) r).im ∈ T n →
      M.curve (η n).1 r = M.curve (η' n).1 r := fun r hr hrT => by
    obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero hr
    have hrep : CR.rep ((η n).1 i) (Complex.equivRealProdCLM ((M.cover.chart i).toFun r)) =
        CR.rep ((η' n).1 i) (Complex.equivRealProdCLM ((M.cover.chart i).toFun r)) := by
      by_cases hir : i ∈ range ch
      · obtain ⟨m, rfl⟩ := hir
        obtain ⟨q, hq, hqP⟩ := hch m
        have hcv : (M.cover.chart (ch m)).toFun r = v r :=
          M.cover.coord_eq (ch m) ⟨q, hq, hv.subset_boundary hqP⟩ hi
        refine hin m _ ⟨?_, mem_univ _⟩ ?_
        · exact (congrArg (fun z : ℂ => z.re ∈ Icc (0 : ℝ) 1) hcv).mpr (hv.strip r hr)
        · refine (congrArg (fun z : ℂ => z.im ∈ T n) hcv).mpr ?_
          rcases hCn r hr with e | ⟨-, e⟩
          · exact (congrArg (fun z : ℂ => z.im ∈ T n) e).mp hrT
          · exact hTC (abs_le.1 e)
      · exact congrArg (CR.rep · _) (hout i hir)
    have hpatch := (M.cover.rep_section hv (M.isFrame hc.boundary hv) hp hp' (η n) i hi).symm.trans
      (hrep.trans (M.cover.rep_section hv (M.isFrame hc.boundary hv) hp hp' (η' n) i hi))
    exact (hsm i r hi).2.1.trans
      ((congrArg (M.point i r) (smul_right_injective _ hψ hpatch)).trans (hsm' i r hi).2.1.symm)
  let g : ℝ × ℝ → ℝ × ℝ := fun a => (a.1, a.2 + c n)
  have key : ∀ a ∉ g '' (B ∪ B'), a.1 ∈ Ioo (0 : ℝ) 1 → a.2 ∈ (fun τ => τ - c n) ⁻¹' T n →
      stripForm (w n) a = stripForm (w' n) (a.1, a.2 + 0) := fun a haB ha hat => by
    have ha0 : g (a.1, a.2 - c n) = a := by simp [g]
    obtain ⟨S, hS, hval⟩ := htup (a.1, a.2 - c n)
      (fun h => haB ⟨_, .inl h, ha0⟩) ha (hTIn hat)
    obtain ⟨S', hS', hval'⟩ := htup' (a.1, a.2 - c n)
      (fun h => haB ⟨_, .inr h, ha0⟩) ha (hTIn hat)
    obtain rfl : S = S' := Finset.ext fun r => (hS r).trans (Iff.trans
      (Eq.to_iff (congrArg (fun β => r ∉ Pm ∪ Pp ∧ M.data.deform β r =
        (a.1 : ℂ) + ((a.2 - c n : ℝ) : ℂ) * Complex.I) heq)) (hS' r).symm)
    simp only [sub_add_cancel, Prod.mk.eta] at hval hval'
    refine Eq.trans ?_ (congrArg (fun t => stripForm (w' n) (a.1, t)) (add_zero a.2).symm)
    refine Sym.coe_injective (hval.trans (Eq.trans ?_ hval'.symm))
    refine Multiset.map_congr rfl fun r hr => ?_
    obtain ⟨hrP, hd⟩ := (hS r).1 hr
    exact hcurve r hrP ((congrArg (fun z : ℂ => z.im ∈ T n) hd).mpr (by simpa using hat))
  simpa only [add_zero] using eq_stripForm_of_eq_off_finite
    ((hT n).preimage (continuous_id.sub continuous_const)) ((hB.union hB').image g) key hσ
    (t := t + c n) (by simpa using ht)

end CurveModel

section Pair

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {V : Set H.Surface} {Jp₁ : P₁ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {Jp₂ : P₂ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → H.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → H.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂]
  {J : H.StructureFamily} {x z y : H.Generator}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Gluing in
set_option maxSynthPendingDepth 3 in
/-- **Late maps from weighted parts.**  Late maps whose sections over one neck have, on both
levels, equal weighted parts are equal. -/
theorem eventually_eq_of_mul_eq {γ : Type*} [Fintype γ]
    (M₁ : CurveModel H V Jp₁ U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel H V Jp₂ U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    {h₁ : IsSimpleCurve H J x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁}
    {h₂ : IsSimpleCurve H J z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂}
    {δ₁ δ₂ : ℝ} {b₁ b₁' : ℕ → M₁.data.Parameter} {b₂ b₂' : ℕ → M₂.data.Parameter}
    {c₁ c₂ s : ℕ → ℝ} {G₁ G₁' : ℕ → Set X₁} {G₂ G₂' : ℕ → Set X₂}
    {w w' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {ξ₁ : (M₁.cover.system h₁.isStripMap (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p}
    {η₁ η₁' :
      ℕ → (M₁.cover.system h₁.isStripMap (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p}
    {ξ₂ : (M₂.cover.system h₂.isStripMap (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p}
    {η₂ η₂' :
      ℕ → (M₂.cover.system h₂.isStripMap (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p}
    (hsec₁ : M₁.IsPartSections h₁ δ₁ b₁ c₁ G₁ (fun n => Iio (5 / 4 * s n)) w ξ₁ η₁)
    (hsec₁' : M₁.IsPartSections h₁ δ₁ b₁' c₁ G₁' (fun n => Iio (5 / 4 * s n)) w' ξ₁ η₁')
    (hsec₂ : M₂.IsPartSections h₂ δ₂ b₂ c₂ G₂ (fun n => Ioi (-(5 / 4 * s n))) w ξ₂ η₂)
    (hsec₂' : M₂.IsPartSections h₂ δ₂ b₂' c₂ G₂' (fun n => Ioi (-(5 / 4 * s n))) w' ξ₂ η₂')
    (hb₁ : Tendsto b₁ atTop (𝓝 0)) (hb₂ : Tendsto b₂ atTop (𝓝 0))
    (hs : Tendsto s atTop atTop) (hgap : ∀ n, c₂ n - c₁ n = 2 * s n)
    (ch : γ ↪ Fin M₁.cover.size) (ch' : γ ↪ Fin M₂.cover.size)
    (hch : ∀ m, (M₁.cover.nbhd (ch m) ∩ (Pm₁ ∪ Pp₁)).Nonempty)
    (hch' : ∀ m, (M₂.cover.nbhd (ch' m) ∩ (Pm₂ ∪ Pp₂)).Nonempty)
    (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections 1 p) GLUA.isTimeInvariant_strip K) {r₀ : ℝ}
    (hS : IsIsolatedCharts (M₁.cover.system h₁.isStripMap
      (M₁.isFrame h₁.boundary h₁.isStripMap)).glue ch (Ici r₀))
    (hT : IsIsolatedCharts (M₂.cover.system h₂.isStripMap
      (M₂.isFrame h₂.boundary h₂.isStripMap)).glue ch' (Iic (-r₀))) :
    ∀ᶠ n in atTop, ∀ hR : 2 * r₀ ≤ s n,
      ((isNeck_neckMul hW).leftEnd
          ((sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter) hR).mul (neckWeight (s n))
        (b₁ n, η₁ n - ξ₁) =
      ((isNeck_neckMul hW).leftEnd
          ((sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter) hR).mul (neckWeight (s n))
        (b₁' n, η₁' n - ξ₁) →
      ((isNeck_neckMul hW).rightEnd
          ((sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter) hR).mul (1 - neckWeight (s n))
        (b₂ n, η₂ n - ξ₂) =
      ((isNeck_neckMul hW).rightEnd
          ((sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter) hR).mul (1 - neckWeight (s n))
        (b₂' n, η₂' n - ξ₂) →
      w n = w' n := by
  filter_upwards [M₁.eventually_stripForm_eq ch hp hp' hsec₁ hsec₁' hb₁ hch
      (T := fun n => Iio (s n + 1)) (fun n => isOpen_Iio)
      ((hs.eventually (eventually_ge_atTop 4)).mono fun n hn =>
        Iio_subset_Iio (by linarith))
      (fun R => (hs.eventually (eventually_ge_atTop R)).mono fun n hn a ha => mem_Iio.2
        (by linarith [ha.2])),
    M₂.eventually_stripForm_eq ch' hp hp' hsec₂ hsec₂' hb₂ hch'
      (T := fun n => Ioi (-(s n + 1))) (fun n => isOpen_Ioi)
      ((hs.eventually (eventually_ge_atTop 4)).mono fun n hn =>
        Ioi_subset_Ioi (by linarith))
      (fun R => (hs.eventually (eventually_ge_atTop R)).mono fun n hn a ha => mem_Ioi.2
        (by linarith [ha.1])),
    hs.eventually (eventually_gt_atTop 8)] with n hlo hhi hn hR he₁ he₂
  have hpos : 0 < s n := by linarith
  obtain ⟨hb₁e, hout₁, hin₁⟩ :=
    eq_of_mul_leftEnd_eq hp hp' hW hS hR hpos ξ₁ (η₁ n) (η₁' n) he₁
  obtain ⟨hb₂e, hout₂, hin₂⟩ :=
    eq_of_mul_rightEnd_eq hp hp' hW hT hR hpos ξ₂ (η₂ n) (η₂' n) he₂
  have hl := hlo hb₁e hout₁ fun m a ha hat => hin₁ m a ha (by linarith [mem_Iio.1 hat])
  have hh := hhi hb₂e hout₂ fun m a ha hat => hin₂ m a ha (by linarith [mem_Ioi.1 hat])
  refine ContinuousMap.ext (congrFun (StripPath.denseRange_stripPoint.equalizer
    (w n).continuous (w' n).continuous (funext fun a => ?_)))
  obtain ⟨t, σ⟩ := a
  show w n (StripPath.stripPoint (t, σ)) = w' n (StripPath.stripPoint (t, σ))
  rw [show w n (StripPath.stripPoint (t, σ)) = stripForm (w n) ((σ : ℝ), t) from
      GLUB.apply_stripPointIn _ σ t,
    show w' n (StripPath.stripPoint (t, σ)) = stripForm (w' n) ((σ : ℝ), t) from
      GLUB.apply_stripPointIn _ σ t]
  rcases le_total t (c₁ n + s n) with h | h
  · simpa using hl σ σ.2 (t - c₁ n) (mem_Iio.2 (by linarith))
  · simpa using hh σ σ.2 (t - c₂ n) (mem_Ioi.2 (by linarith [hgap n]))

end Pair

end BorderedFloer.Strips
