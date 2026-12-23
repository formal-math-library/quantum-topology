/-
Singular parameters of the pieces of the members of a space of perturbations are null.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilySurjective
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCharts
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Singular parameters of the members

At a non-constant disc of a member finitely many places of the parameters make the derivative of
the equation in parameters and sections onto.  More places keep it onto, moves factoring; so do
the discs of the same member near it, as the derivative is continuous in the section.  By Sard's
theorem the small motions in such places with a nearby singular disc then form a null set.  This
is the hypothesis of perturbation of the argument of genericity on the pieces.

## Main results

* `FloerAnalysis.Continuation.IsPerturbation.eventually_exists_member_section_mem`: discs near a
  disc, of members with nearby parameters, have sections near its section.
* `FloerAnalysis.Continuation.IsPerturbation.isNullSingularAt_of_surjective`: null singular
  parameters at one disc.
* `FloerAnalysis.Continuation.IsPerturbation.hasNullSingularMoves`: near every disc of every
  piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Continuation

open TR

/-- A motion in some places is, linearly, a motion in places that contain them. -/
theorem exists_linear_moved_eq {m n₀ n : ℕ} {y₀ : Fin n₀ → ℕ × Fin m} {y : Fin n → ℕ × Fin m}
    (hy : range y₀ ⊆ range y) :
    ∃ S : EuclideanSpace ℝ (Fin n₀) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ (c : ℕ → Fin m → ℝ) (a : EuclideanSpace ℝ (Fin n₀)),
        movedFamily c y (S a) = movedFamily c y₀ a := by
  classical
  choose σ hσ using fun i => hy (mem_range_self i)
  let S : EuclideanSpace ℝ (Fin n₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun a => WithLp.toLp 2 fun j => ∑ i, if σ i = j then a i else 0
      map_add' := fun a b => by
        ext j
        simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      map_smul' := fun r a => by
        ext j
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp }
  refine ⟨S.toContinuousLinearMap, fun c a => funext fun k => funext fun l => ?_⟩
  simp only [movedFamily, moved, LinearMap.coe_toContinuousLinearMap', S, LinearMap.coe_mk,
    AddHom.coe_mk]
  congr 1
  have h : ∀ j, (if y j = (k, l) then ∑ i, (if σ i = j then a i else 0) else 0) =
      ∑ i, if σ i = j then (if y₀ i = (k, l) then a i else 0) else 0 := fun j => by
    split_ifs with hj
    · exact Finset.sum_congr rfl fun i _ => by
        split_ifs with h1 h2 <;> first | rfl | exact absurd ((hσ i).symm.trans (h1 ▸ hj)) h2
    · exact (Finset.sum_eq_zero fun i _ => by
        split_ifs with h1 h2 <;> first | rfl | exact absurd (h1 ▸ (hσ i).trans h2) hj).symm
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

namespace IsPerturbation

variable {D : PointedDiagram} {A : AnalyticData D} {m : ℕ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : D.Generator}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

include H

/-- The derivative in the section of the equation with moved parameters is that of the equation
of the member. -/
theorem fderiv_moved_comp_inr (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (c : ℕ → Fin m → ℝ)
    {n : ℕ} (ys : Fin n → ℕ × Fin m) (a : EuclideanSpace ℝ (Fin n)) {ξ : StripSections D.d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    (fderiv ℝ (stripMap (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) =>
        member J Y h (movedFamily c ys a))
      (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (movedFamily c ys a)))
        (a, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (StripSections D.d p)) =
      fderiv ℝ (equation (p := p) Φ (member J Y h (movedFamily c ys a))) ξ := by
  have hd := ((contDiffOn_stripMap (p := p) hp hp' (H.isStripCoeff_moved c hc ys)).contDiffAt
    ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds (x := (a, ξ))
      ⟨mem_univ _, hξ⟩)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right a ξ)
  exact h.fderiv.symm

/-- Discs near a disc with Fredholm linearisation, of members with nearby parameters, have
sections in a given neighbourhood of its section. -/
theorem eventually_exists_member_section_mem (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) {c : ℕ → Fin m → ℝ}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    {ξ₀ : StripSections D.d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u)
    (hF : (fderiv ℝ (equation (p := p) Φ (member J Y h c)) ξ₀).IsFredholm)
    {N : Set (StripSections D.d p)} (hN : N ∈ 𝓝 ξ₀) :
    ∀ᶠ i : (ℕ → Fin m → ℝ) × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
        in 𝓝 (c, u), ∀ φ', i.2 ∈ discs (member J Y h i.1) (lowerTorus D) (upperTorus D) x.1 y.1 φ' →
      ∃ ξ ∈ N, IsSectionOf Φ ρ ξ i.2 := by
  classical
  set s := {i : (ℕ → Fin m → ℝ) × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
    ∃ φ', i.2 ∈ discs (member J Y h i.1) (lowerTorus D) (upperTorus D) x.1 y.1 φ'}
  set l := 𝓝 (c, u) ⊓ 𝓟 s
  have hlc : Tendsto Prod.fst l (𝓝 c) := (continuous_fst.tendsto (c, u)).mono_left inf_le_left
  have hlu : Tendsto Prod.snd l (𝓝 u) := (continuous_snd.tendsto (c, u)).mono_left inf_le_left
  have hjoin := H.isPathJoining_member
  have hwu : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u :=
    ((mem_discs_iff (hjoin c)).1 hu).1
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
  have hex : ∀ᶠ i in l, ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ i.2 := by
    filter_upwards [hlu.eventually (eventually_exists_section hc hp hp' hwu hξ₀),
      mem_inf_of_right (mem_principal_self s)] with i hi ⟨φ', hd⟩
    obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A (hjoin i.1)
      (H.isPath_member i.1) hd
    exact (hi ((mem_discs_iff (hjoin i.1)).1 hd).1 hsm hends).imp fun ξ hξ => hξ.1
  set η : (ℕ → Fin m → ℝ) × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) →
      StripSections D.d p := fun i =>
    if hi : ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ i.2 then hi.choose else ξ₀ with hη
  have hηs : ∀ᶠ i in l, IsSectionOf Φ ρ (η i) i.2 := hex.mono fun i hi => by
    simp only [hη, dif_pos hi]
    exact hi.choose_spec
  have : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (fun η : StripSections D.d p =>
      stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c)
        (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c)
        ((0 : EuclideanSpace ℝ (Fin 0)), η)) ξ₀ : StripSections D.d p →ₗ[ℝ]
          Lp (Fin D.d → ℂ) p (volume.restrict strip))) := hF.finite_ker
  have hlim : Tendsto η l (𝓝 ξ₀) := by
    refine tendsto_section_of_stripMap_eq_zero (c := (0 : EuclideanSpace ℝ (Fin 0))) (l := l)
      (η := η) hp hp' (H.isStripCoeff_member hc c)
      (fun i => H.isStripCoeff_member hc i.1) (mem_univ _)
      (r := (r + ρ) / 2) (by linarith) (r₀ := (ρ - r) / 2) (by linarith)
      (fun q _ => by linarith [hle q]) (equation_eq_zero_of_isSectionOf (hjoin c) hc hu hξ₀)
      hF.isClosed_range (fun ε hε => ?_) (fun ε hε => ?_) ?_
    · filter_upwards [H.eventually_member_close hc (r := (r + ρ) / 2) (by linarith) hlc hε]
        with i hi z hz v hv
      exact ⟨(hi z hz v hv).1.1, (hi z hz 0 (mem_closedBall_self (by linarith))).2.1,
        (hi z hz v hv).2.2⟩
    · filter_upwards [hηs, hlu.eventually
        (eventually_norm_repBounded_sub_le hc hp hp' hwu hξ₀ hε)] with i h₁ h₂ q hq
      refine le_trans ?_ (h₂ _ h₁)
      simpa only [BoundedContinuousFunction.sub_apply, repBounded_apply] using
        (repBounded hp hp' (η i) - repBounded hp hp' ξ₀).norm_coe_le_norm ⟨q, hq⟩
    · filter_upwards [hηs, mem_inf_of_right (mem_principal_self s)] with i hi ⟨φ', hd⟩ using
        equation_eq_zero_of_isSectionOf (hjoin i.1) hc hd hi
  filter_upwards [eventually_inf_principal.1 (hηs.and (hlim.eventually_mem hN))] with i hi φ' hd
  exact ⟨η i, (hi ⟨φ', hd⟩).2, (hi ⟨φ', hd⟩).1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E} {L : ℝ}

/-- Where moving some places makes the derivative of the equation onto at the section of a disc
with Fredholm linearisation, the small singular motions near this disc are null. -/
theorem isNullSingularAt_of_surjective (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) {c : ℕ → Fin m → ℝ}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : v ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    {ξ₀ : StripSections D.d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ v)
    (hF : (fderiv ℝ (equation (p := p) Φ (member J Y h c)) ξ₀).IsFredholm)
    {n : ℕ} (ys : Fin n → ℕ × Fin m)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) =>
          member J Y h (movedFamily c ys a))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (movedFamily c ys a)))
      (0, ξ₀))) :
    IsNullSingularAt
      (fun c => familyPiece (lowerTorus D) (upperTorus D) e x.1 y.1 L (member J Y h c))
      (fun c w => IsRegularMember p (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 w)
      (movedFamily c ys) v := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  set P := EuclideanSpace ℝ (Fin n)
  have hzero : movedFamily c ys (0 : P) = c := movedFamily_zero c ys
  set f := stripMap (p := p) (familyLead Φ fun a : P => member J Y h (movedFamily c ys a))
    (familyZero Φ fun a : P => member J Y h (movedFamily c ys a))
  have hopen := isOpen_stripDomain (d := D.d) (p := p) (U := (univ : Set P)) hp hp' isOpen_univ ρ
  have : FiniteDimensional ℝ ((fderiv ℝ f (0, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ P (StripSections D.d p))).ker := by
    rw [H.fderiv_moved_comp_inr hp hp' hc c ys 0 hξ₀.1, hzero]
    exact hF.finite_ker
  obtain ⟨B, hB, hzB, hBD, hnull⟩ := exists_nhds_null_singular_parameters volume hopen (F := f)
    (contDiffOn_stripMap hp hp' (H.isStripCoeff_moved c hc ys)) (z₀ := ((0 : P), ξ₀))
    ⟨mem_univ _, hξ₀.1⟩ hsurj
  obtain ⟨U₁, hU₁, O₁, hO₁, hsub⟩ := mem_nhds_prod_iff.1 (hB.mem_nhds hzB)
  have hmove : Continuous
      fun q : P × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) =>
        (movedFamily c ys q.1, q.2) :=
    ((continuous_movedFamily c ys).comp continuous_fst).prodMk continuous_snd
  have hev := (hmove.tendsto' ((0 : P), v) (c, v) (by simp only [hzero])).eventually
    (H.eventually_exists_member_section_mem hp hp' hc hv hξ₀ hF hO₁)
  rw [nhds_prod_eq] at hev
  obtain ⟨U₂, hU₂, N, hN, hUN⟩ := mem_prod_iff.1 hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU₁ hU₂)
  refine ⟨N, hN, ε, hε, measure_mono_null ?_ hnull⟩
  rintro a ⟨ha, w, ⟨hw, hwN⟩, hnot⟩
  have haU := hball (mem_ball_zero_iff.2 ha)
  obtain ⟨φ', hd⟩ := mem_discs_of_mem_familyPiece (H.isPathJoining_member _) hw
  obtain ⟨η, hηO, hη⟩ := hUN (mk_mem_prod haU.2 hwN) φ' hd
  have h0 := equation_eq_zero_of_isSectionOf (H.isPathJoining_member _) hc hd hη
  refine ⟨(a, η), ⟨hsub ⟨haU.1, hηO⟩, h0, fun hs => hnot ?_⟩, rfl⟩
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, η, hη, h0, ?_⟩
  rw [H.fderiv_moved_comp_inr hp hp' hc c ys a hη.1] at hs
  rwa [show fderiv ℝ (equation (p := p) Φ (member J Y h (movedFamily c ys a))) η = _ from
    ((((contDiffOn_stripMap (p := p) hp hp' (H.isStripCoeff_member hc _)).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
        (x := ((0 : EuclideanSpace ℝ (Fin 0)), η)) ⟨mem_univ _, hη.1⟩)).differentiableAt
          (by simp)).hasFDerivAt.comp η
      (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) η)).fderiv] at hs

/-- A motion in more places has an onto derivative where the one in fewer places has. -/
theorem surjective_fderiv_moved_of_subset (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (c : ℕ → Fin m → ℝ)
    {n₀ n : ℕ} {y₀ : Fin n₀ → ℕ × Fin m} {ys : Fin n → ℕ × Fin m} (hy : range y₀ ⊆ range ys)
    {ξ : StripSections D.d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (familyLead Φ fun a : EuclideanSpace ℝ (Fin n₀) =>
          member J Y h (movedFamily c y₀ a))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n₀) => member J Y h (movedFamily c y₀ a)))
      (0, ξ))) :
    Function.Surjective (fderiv ℝ
      (stripMap (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) =>
          member J Y h (movedFamily c ys a))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (movedFamily c ys a)))
      (0, ξ)) := by
  obtain ⟨S, hS⟩ := exists_linear_moved_eq hy
  set f := stripMap (p := p) (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) =>
      member J Y h (movedFamily c ys a))
    (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (movedFamily c ys a))
  set G := S.prodMap (ContinuousLinearMap.id ℝ (StripSections D.d p))
  have hfG : stripMap (p := p) (familyLead Φ fun a : EuclideanSpace ℝ (Fin n₀) =>
      member J Y h (movedFamily c y₀ a))
      (familyZero Φ fun a : EuclideanSpace ℝ (Fin n₀) => member J Y h (movedFamily c y₀ a)) =
      f ∘ G := by
    rw [show (fun a : EuclideanSpace ℝ (Fin n₀) => member J Y h (movedFamily c y₀ a)) =
      fun a => member J Y h (movedFamily c ys (S a)) from funext fun a => by rw [hS]]
    rfl
  have hG : G ((0 : EuclideanSpace ℝ (Fin n₀)), ξ) = (0, ξ) := by simp [G]
  have hd : HasFDerivAt f (fderiv ℝ f (0, ξ)) (0, ξ) :=
    (((contDiffOn_stripMap hp hp' (H.isStripCoeff_moved c hc ys)).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds (x := (0, ξ))
        ⟨mem_univ _, hξ⟩)).differentiableAt (by simp)).hasFDerivAt
  intro z
  obtain ⟨w, rfl⟩ := hsurj z
  refine ⟨G w, ?_⟩
  have hd' : HasFDerivAt f (fderiv ℝ f (0, ξ)) (G ((0 : EuclideanSpace ℝ (Fin n₀)), ξ)) := by
    rwa [hG]
  rw [hfG, (hd'.comp ((0 : EuclideanSpace ℝ (Fin n₀)), ξ) G.hasFDerivAt).fderiv]
  rfl

/-- Ontoness of the derivative in motion and section persists in nearby sections. -/
theorem eventually_surjective_fderiv_moved (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (c : ℕ → Fin m → ℝ)
    {n : ℕ} (ys : Fin n → ℕ × Fin m) {ξ₀ : StripSections D.d p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r)
    (hF : (fderiv ℝ (equation (p := p) Φ (member J Y h c)) ξ₀).IsFredholm)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) =>
          member J Y h (movedFamily c ys a))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (movedFamily c ys a)))
      (0, ξ₀))) :
    ∀ᶠ ξ in 𝓝 ξ₀, Function.Surjective (fderiv ℝ
      (stripMap (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) =>
          member J Y h (movedFamily c ys a))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (movedFamily c ys a)))
      (0, ξ)) := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  set P := EuclideanSpace ℝ (Fin n)
  set f := stripMap (p := p) (familyLead Φ fun a : P => member J Y h (movedFamily c ys a))
    (familyZero Φ fun a : P => member J Y h (movedFamily c ys a))
  have hopen := isOpen_stripDomain (d := D.d) (p := p) (U := (univ : Set P)) hp hp' isOpen_univ ρ
  have hfd : ContinuousAt (fun ξ : StripSections D.d p => fderiv ℝ f (0, ξ)) ξ₀ :=
    (((contDiffOn_stripMap hp hp' (H.isStripCoeff_moved c hc ys)).continuousOn_fderiv_of_isOpen
      hopen (by simp)).continuousAt (hopen.mem_nhds (x := ((0 : P), ξ₀))
        ⟨mem_univ _, hξ₀⟩)).comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
  have : FiniteDimensional ℝ ((fderiv ℝ f (0, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ P (StripSections D.d p))).ker := by
    rw [H.fderiv_moved_comp_inr hp hp' hc c ys 0 hξ₀,
      show movedFamily c ys (0 : P) = c from movedFamily_zero c ys]
    exact hF.finite_ker
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f (0, ξ₀))
  exact hfd.eventually (eventually_surjective_of_closedComplemented hsurj
    (Submodule.ClosedComplemented.of_finiteDimensional _))

/-- **Null sets of singular parameters.**  Near every disc of a piece of a member moving finitely
many parameters makes the singular parameters null. -/
theorem hasNullSingularMoves (hp : 2 < p) (hp' : p ≠ ⊤) : HasNullSingularMoves J Y h p := by
  classical
  intro N e x y L c hL u hu
  have hfred := H.hasFredholmMembers (p := p) hp hp'
  obtain ⟨φ, hd⟩ := mem_discs_of_mem_familyPiece (H.isPathJoining_member c) hu
  have hne : ∃ z z', u z ≠ u z' := by
    obtain ⟨w, hw⟩ := hu.2.2.exists_far
    refine ⟨w, ⟨-Complex.I, by simp⟩, fun h' => ?_⟩
    rw [h', hu.1.1 _ rfl, dist_self] at hw
    exact (one_div_pos.2 hL).not_ge hw
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ₀, hξ₀⟩ :=
    exists_sectionChart_disc (p := p) (H.isPathJoining_member c) (H.isPath_member c) hd
  have hF := hfred x y c φ u hd Φ Ψ V W ρ R hc ξ₀ hξ₀
  obtain ⟨Ys, hYs⟩ := H.exists_finset_surjective_fderiv c hp hp' hd hne hc hξ₀ hF
  set y₀ : Fin Ys.card → ℕ × Fin m := fun i => (Ys.equivFin.symm i : ℕ × Fin m) with hy₀
  have hrange : range y₀ = ↑Ys := by
    ext z
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (Ys.equivFin.symm i).2,
      fun hz => ⟨Ys.equivFin ⟨z, hz⟩, by simp [hy₀]⟩⟩
  have hev := ((Continuous.prodMk_right c).tendsto u).eventually
    (H.eventually_exists_member_section_mem hp hp' hc hd hξ₀ hF
      (H.eventually_surjective_fderiv_moved hp hp' hc c y₀ hξ₀.1 hF (hYs _ y₀ hrange.superset)))
  refine ⟨Ys, _, hev, fun {n} ys hys v ⟨hv, hvN⟩ => ?_⟩
  obtain ⟨φ', hdv⟩ := mem_discs_of_mem_familyPiece (H.isPathJoining_member c) hv
  obtain ⟨ξ, hs, hξ⟩ := hvN φ' hdv
  exact H.isNullSingularAt_of_surjective hp hp' hc hdv hξ
    (hfred x y c φ' v hdv Φ Ψ V W ρ R hc ξ hξ) ys
    (H.surjective_fderiv_moved_of_subset hp hp' hc c (hrange ▸ hys) hξ.1 hs)

end IsPerturbation

end FloerAnalysis.Continuation
