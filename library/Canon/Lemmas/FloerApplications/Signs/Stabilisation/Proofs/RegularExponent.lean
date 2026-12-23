/-
Regular discs of index one in the charts of the exponent four.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.ChartNearness
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula

/-!
# Regularity does not depend on the exponent

The kernels of the linearised equation at a disc are the decaying sections that the operator on
the strip kills, for every exponent above two, and the index is the Maslov index for each.  So a
regular disc of index one is regular, with a line as kernel, in small charts of the exponent four,
in which the signs of nearby discs are compared.

## Main results

* `FarFloer.Signs.finrank_ker_linOperator_eq`: the kernels for two exponents.
* `FarFloer.Signs.exists_smallChart_four`: the chart of the exponent four.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (IsTamedPath two_lt_four four_ne_top FramedTori stripRealisation
  sectionSubmodule lead)

noncomputable section

namespace FarFloer.Signs

section Kernel

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {r : StripRep d X}

omit [T2Space X] in
/-- The kernel of a realised operator is the image of the kernel on the decaying sections. -/
theorem finrank_ker_linOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (K₀ : Submodule ℝ (sectionSubmodule d))
    (hK₀ : ∀ u : sectionSubmodule d, u ∈ K₀ ↔ r.operator J u = 0) :
    Module.finrank ℝ (TR.linOperator (lead r J) r.potential :
      TR.StripSections d p →L[ℝ] _).ker = Module.finrank ℝ K₀ := by
  have hR := hJ.realises hp hp' hF hr
  set T : TR.StripSections d p →L[ℝ] _ := TR.linOperator (lead r J) r.potential
  set emb := (stripRealisation (d := d) hp hp').emb
  have hmem : ∀ u : sectionSubmodule d, emb u ∈ T.ker ↔ u ∈ K₀ := fun u => by
    rw [hK₀, LinearMap.mem_ker]
    refine Iff.trans (Eq.congr_left (hR.comm u)) ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg Subtype.val
        ((stripRealisation (d := d) hp hp').tgt_injective (h.trans (map_zero _).symm))
    · exact (congrArg (stripRealisation (d := d) hp hp').tgt
        (show (⟨r.operator J u, hR.mapsTo u⟩ : Orientation.targetSubmodule d) = 0 from
          Subtype.ext h)).trans (map_zero _)
  have hle : T.ker ≤ LinearMap.range emb := fun w hw =>
    hR.regular w 0 ((LinearMap.mem_ker.1 hw).trans (map_zero _).symm)
  have hK : K₀ = Submodule.comap emb T.ker := Submodule.ext fun u => (hmem u).symm
  rw [hK, (Submodule.equivMapOfInjective emb (stripRealisation (d := d) hp hp').emb_injective
    (Submodule.comap emb T.ker)).finrank_eq, Submodule.map_comap_eq_self hle]

omit [T2Space X] in
/-- **The kernels for two exponents** have one dimension. -/
theorem finrank_ker_linOperator_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hq : 2 < q) (hq' : q ≠ ⊤) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (hr : r.IsOver φ) :
    Module.finrank ℝ (TR.linOperator (lead r J) r.potential :
      TR.StripSections d p →L[ℝ] _).ker =
    Module.finrank ℝ (TR.linOperator (lead r J) r.potential :
      TR.StripSections d q →L[ℝ] _).ker := by
  have hlin := (hJ.realises hp hp' hF hr).isLinearMap
  let K₀ : Submodule ℝ (sectionSubmodule d) :=
    LinearMap.ker (IsLinearMap.mk' _ hlin)
  have h : ∀ u : sectionSubmodule d, u ∈ K₀ ↔ r.operator J u = 0 := fun _ => Iff.rfl
  rw [finrank_ker_linOperator hp hp' hJ hF hr K₀ h, finrank_ker_linOperator hq hq' hJ hF hr K₀ h]

end Kernel

/-- The linearisation is the derivative of the equation. -/
theorem linearisation_eq_fderiv_equation {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {ξ : StripSections d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    TR.linearisation Φ J ξ =
      fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ := by
  obtain ⟨δ, hδ, hev⟩ := Persistence.exists_deriv_close (ι := Unit) (l := pure ())
    (J := fun _ => J) hp hp' hc (fun _ => hJ) hJ tendsto_const_nhds hξ zero_lt_one
  obtain ⟨T, hT, -⟩ := eventually_pure.1 hev 0 (by simpa using hδ.le)
  rw [add_zero] at hT
  refine (TR.linearisation_eq_fderiv Φ J ξ hT.differentiableAt).trans ?_
  rw [equation_const]
  rfl

variable {D : PointedDiagram} {A : AnalyticData D}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x y : D.Generator} {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- A disc has a small chart. -/
theorem exists_smallChart (hJ : A.IsPath J) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hrW : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1) :
    ∃ Φ Ψ V W ρ R, IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R ∧
      ∃ ξ : StripSections D.d q, IsSectionOf Φ ρ ξ u ∧ ∀ z, ‖CR.rep ξ z‖ ≤ ρ / 4 := by
  obtain ⟨e, he, hye, hy0, heflat⟩ := GLUA.exists_generatorChart A.toNearlySymmetricData hJ y
  obtain ⟨T, hT, hTinj, hT₀, hT₁⟩ := GLUA.exists_rotation D.d
  obtain ⟨hy, hx⟩ := GLUA.stripForm_limits hrW
  obtain ⟨G, U, R, hG, -⟩ := GLUA.exists_discCoordinates_diagram A ⟨J, hJ⟩ x y
    (contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hrW)
    (StripDisc.stripForm_mem_of_one hrW) hy hx he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, h⟩ := hG.exists_sectionChart (p := q) hrW hsm hends x.2 y.2
    (GLUA.isFlattened_upperTorus A.toNearlySymmetricData hJ)
    (GLUA.isFlattened_lowerTorus A.toNearlySymmetricData hJ)
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := h (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hc, -, ξ, hξ, hb⟩ := h δ ⟨hδ, le_rfl⟩
  exact ⟨Φ, Ψ, _, W, ρ, _, hc, ξ, hξ, hb⟩

variable {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ}

/-- In a small chart of the exponent four a regular disc of index one has a linearised equation
that is onto with a line as kernel. -/
theorem surjective_and_finrank_four (hJ : A.IsPath J)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d 4} (hξ : IsSectionOf Φ ρ ξ u) (hb : ∀ z, ‖CR.rep ξ z‖ ≤ ρ / 4) :
    Function.Surjective (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J) ξ) ∧
      Module.finrank ℝ (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J) ξ).ker = 1 := by
  obtain ⟨hJc, hrW, hrφ, hhol⟩ := id hu
  have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J, hJ⟩ u hd.1
  have hρ := hc.radius_pos
  have hL := isStraightJoining_const A.toNearlySymmetricData hJ 0
  have hJt : IsTamedPath (lowerTorus D) (upperTorus D) J := hL.tamed 0
  have hf := isDecayingSection_rep hc hsm hends hξ
  -- the section of the same values for the given exponent
  obtain ⟨ξ', hξ'⟩ := GLUA.exists_isSectionOf (p := p) hc hrW (contMDiffOn_stripForm_of_smooth hsm)
    hends
    (show ρ / 4 < ρ by linarith) (fun q hq => ⟨(hξ.eq_inverse hc hq).1, by
      rw [(hξ.eq_inverse hc hq).2]; exact hb q⟩)
  have hrep : CR.rep ξ' = CR.rep ξ := funext fun q => by
    by_cases hq : q ∈ strip
    · exact (hξ'.1.eq_inverse hc hq).2.symm.trans (hξ.eq_inverse hc hq).2
    · rw [CR.rep_of_notMem _ hq, CR.rep_of_notMem _ hq]
  have hf' : IsDecayingSection ρ (CR.rep ξ') := hrep ▸ hf
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  have hover := hL.isOver hc hf hrW hξ.2
  have heq : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (_ : 2 < q) (_ : q ≠ ⊤) (η : StripSections D.d q),
      IsSectionOf Φ ρ η u → CR.rep η = CR.rep ξ →
      TR.linearisation Φ J η = TR.linOperator (lead (memberRep Φ (fun _ => J) (CR.rep ξ)) J)
        (memberRep Φ (fun _ => J) (CR.rep ξ)).potential := by
    intro q _ hq hq' η hη hre
    rw [linearisation_eq_fderiv_equation hq hq' hc hJc hη.1,
      hL.fderiv_eq hq hq' hc hrW (hre ▸ hf) hη.2, hre]
    rfl
  obtain ⟨-, -, hdim⟩ := GLUA.finrank_ker_linearisation_of_isRegularDisc (J := ⟨J, hJ⟩) (n := 1)
    hp hp' (A.hasDiscIndex hp hp') (by exact_mod_cast hμ) hu hreg hc hξ'.1
  obtain ⟨hFr, hidx⟩ := A.hasDiscIndex two_lt_four four_ne_top ⟨J, hJ⟩ x y u ⟨hrW, hhol⟩ Φ Ψ V W
    ρ R hc ξ hξ
  have h1 := hidx 1 (show IsMaslovIndex _ _ (Quot.mk _ ⟨u, hrW⟩) _ from hrφ.symm ▸ hμ)
  have hk : Module.finrank ℝ (TR.linearisation Φ J ξ).ker = 1 :=
    (congrArg (fun T : StripSections D.d 4 →L[ℝ] _ => Module.finrank ℝ T.ker)
      (heq two_lt_four four_ne_top ξ hξ rfl)).trans
      ((finrank_ker_linOperator_eq two_lt_four four_ne_top hp hp' hJt hF hover).trans
        ((congrArg (fun T : StripSections D.d p →L[ℝ] _ => Module.finrank ℝ T.ker)
          (heq hp hp' ξ' hξ'.1 hrep)).symm.trans hdim))
  have hsur : Function.Surjective (TR.linearisation Φ J ξ) := by
    have : Module.Finite ℝ (_ ⧸ (TR.linearisation Φ J ξ).range) := hFr.finite_coker
    rw [LinearMap.index_eq_finrank_sub] at h1
    dsimp only at h1
    refine LinearMap.range_eq_top.1 ((Submodule.Quotient.subsingleton_iff
      (p := (TR.linearisation Φ J ξ).range)).1 ?_)
    refine (Module.finrank_zero_iff (R := ℝ)).1 ?_
    omega
  rw [linearisation_eq_fderiv_equation two_lt_four four_ne_top hc hJc hξ.1] at hk hsur
  exact ⟨hsur, hk⟩

/-- **A regular disc of index one in a small chart of the exponent four**: the linearised
equation is onto with a line as kernel. -/
theorem exists_smallChart_four (hJ : A.IsPath J)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 y.1 u) :
    ∃ Φ Ψ V W ρ R r, IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R ∧
      2 * r < ρ ∧ ∃ ξ : StripSections D.d 4, IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
        Function.Surjective (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J) ξ) ∧
        Module.finrank ℝ (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J) ξ).ker = 1 := by
  obtain ⟨-, hrW, -⟩ := id hu
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J, hJ⟩ u
    ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hb⟩ :=
    exists_smallChart (q := (4 : ℝ≥0∞)) hJ hrW hsm hends
  exact ⟨Φ, Ψ, V, W, ρ, R, ρ / 4, hc, by linarith [hc.radius_pos], ξ, hξ, hb,
    surjective_and_finrank_four hJ hμ hu hp hp' hreg hc hξ hb⟩

end FarFloer.Signs

end
