import Canon.AlgebraicTopology.Spectrum.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CompactOpen

/-!
# Loop spectra over a finite-dimensional universe

For a based space `(X, x₀)` and a finite-dimensional real inner product space `U`, the spaces
`Ω^{U - V} X` of based maps `S^{U - V} → X`, for `V` a subspace of `U` and `U - V` its orthogonal
complement, form a coordinate-free prespectrum: the structure map
`Ω^{U - V} X ∧ S^{W - V} → Ω^{U - W} X` sends `(γ, a)` to the loop `b ↦ γ (a + b)`. Over the line
`U = ℝ`, whose subspaces are `0` and `ℝ`, it is a spectrum with the two levels `Ω X` and `X`, and
the orthogonal complement `ℝ - 0` of its one proper inclusion is not zero.

## Main definitions and results

* `CoordinateFree.LoopSpectrum.sphereAdd`, `continuous_sphereAdd`: the sum of spheres.
* `CoordinateFree.LoopSpectrum.loopPre`: the loop prespectrum.
* `CoordinateFree.LoopSpectrum.isHomeomorph_adjointStructureMap_self`: for `V = W` the adjoint
  structure map of any prespectrum is a homeomorphism.
* `CoordinateFree.LoopSpectrum.loopSpec`: the loop spectrum over the line.
* `CoordinateFree.LoopSpectrum.loopPush`: composition of loops with a based map, which commutes
  with the structure homeomorphisms (`loopPush_comm`).
* `CoordinateFree.LoopSpectrum.loopReverse`: reversal of loops. It commutes with the structure
  maps at the origin of each sphere and with the structure homeomorphisms for `V = W`, it is the
  identity on the level `ℝ` of the line, and on the circle `S^ℝ` it moves the identity loop
  (`loopReverse_idLoop_ne`).
-/

noncomputable section

namespace CoordinateFree.LoopSpectrum

open OnePoint Topology Filter

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The sum `S^{W - V} ∧ S^{U - W} → S^{U - V}` of spheres: the orthogonal sum of two vectors, and
the point at infinity when one of them is. -/
def sphereAdd (V W : Submodule ℝ U) (h : V ≤ W)
    (p : OnePoint ↥(W ⊓ Vᗮ) × OnePoint ↥(⊤ ⊓ Wᗮ)) : OnePoint ↥(⊤ ⊓ Vᗮ) :=
  p.1.elim ∞ fun a => p.2.elim ∞ fun b =>
    ((⟨a + b, trivial, add_mem a.2.2 (Submodule.orthogonal_le h b.2.2)⟩ : ↥(⊤ ⊓ Vᗮ)) :
      OnePoint ↥(⊤ ⊓ Vᗮ))

/-- The sum of spheres `sphereAdd V W h` sends a pair whose second entry is the point at infinity to
the point at infinity. -/
theorem sphereAdd_infty_right (V W : Submodule ℝ U) (h : V ≤ W) (a : OnePoint ↥(W ⊓ Vᗮ)) :
    sphereAdd V W h (a, ∞) = ∞ := by
  induction a using OnePoint.rec <;> rfl

/-- For `a` in `W ⊓ Vᗮ` and `b` in `Wᗮ`, the norms of `a` and of `b` are at most the norm of `a +
b`. -/
theorem norm_le_norm_add (V W : Submodule ℝ U) (a : ↥(W ⊓ Vᗮ)) (b : ↥(⊤ ⊓ Wᗮ)) :
    ‖(a : U)‖ ≤ ‖(a : U) + b‖ ∧ ‖(b : U)‖ ≤ ‖(a : U) + b‖ := by
  have h0 : inner ℝ (a : U) (b : U) = 0 := Submodule.inner_right_of_mem_orthogonal a.2.1 b.2.2
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  constructor
  · refine le_of_not_gt fun hlt => ?_
    nlinarith [norm_nonneg (a : U), norm_nonneg (b : U), norm_nonneg ((a : U) + b)]
  · refine le_of_not_gt fun hlt => ?_
    nlinarith [norm_nonneg (a : U), norm_nonneg (b : U), norm_nonneg ((a : U) + b)]

/-- For `W = ⊤` the sum of spheres `sphereAdd V ⊤ h` sends the pair `(a, 0)` to `a`. -/
theorem sphereAdd_zero_right (V : Submodule ℝ U) (h : V ≤ ⊤) (a : OnePoint ↥(⊤ ⊓ Vᗮ)) :
    sphereAdd V ⊤ h (a, ((0 : ↥(⊤ ⊓ (⊤ : Submodule ℝ U)ᗮ)) : OnePoint _)) = a := by
  induction a using OnePoint.rec with
  | infty => rfl
  | coe a => exact congrArg OnePoint.some (Subtype.ext (add_zero (a : U)))

variable [FiniteDimensional ℝ U]

/-- Near a point with an infinite coordinate the sum of spheres is near infinity. -/
theorem tendsto_sphereAdd_infty (V W : Submodule ℝ U) (h : V ≤ W)
    (p : OnePoint ↥(W ⊓ Vᗮ) × OnePoint ↥(⊤ ⊓ Wᗮ)) (hp : p.1 = ∞ ∨ p.2 = ∞) :
    Tendsto (sphereAdd V W h) (𝓝 p) (𝓝 ∞) := by
  refine hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.2.isBounded.subset_closedBall 0
  have h1 : ((↑) '' (Metric.closedBall (0 : ↥(W ⊓ Vᗮ)) R)ᶜ ∪ {∞} : Set (OnePoint ↥(W ⊓ Vᗮ))) ∈
      𝓝 (∞ : OnePoint ↥(W ⊓ Vᗮ)) :=
    hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
  have h2 : ((↑) '' (Metric.closedBall (0 : ↥(⊤ ⊓ Wᗮ)) R)ᶜ ∪ {∞} : Set (OnePoint ↥(⊤ ⊓ Wᗮ))) ∈
      𝓝 (∞ : OnePoint ↥(⊤ ⊓ Wᗮ)) :=
    hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
  have key : ∀ (a : ↥(W ⊓ Vᗮ)) (b : ↥(⊤ ⊓ Wᗮ)), (R < ‖a‖ ∨ R < ‖b‖) →
      sphereAdd V W h (↑a, ↑b) ∈ ((↑) '' Kᶜ ∪ {∞} : Set (OnePoint ↥(⊤ ⊓ Vᗮ))) := by
    intro a b hab
    refine Or.inl ⟨_, fun hmem => ?_, rfl⟩
    have h3 : ‖(a : U) + b‖ ≤ R := by simpa [dist_zero_right] using hR hmem
    rcases hab with hab | hab
    · exact absurd ((norm_le_norm_add V W a b).1.trans h3) (not_le.2 hab)
    · exact absurd ((norm_le_norm_add V W a b).2.trans h3) (not_le.2 hab)
  obtain ⟨p1, p2⟩ := p
  rcases hp with hp | hp
  · obtain rfl : p1 = ∞ := hp
    filter_upwards [prod_mem_nhds h1 (univ_mem : Set.univ ∈ 𝓝 p2)] with q hq
    obtain ⟨q1, q2⟩ := q
    induction q1 using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe a =>
      induction q2 using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe b =>
        refine key a b (Or.inl ?_)
        rcases hq.1 with ⟨a', ha', haa'⟩ | hq'
        · obtain rfl : a' = a := OnePoint.coe_injective haa'
          simpa [dist_zero_right] using ha'
        · exact absurd hq' (OnePoint.coe_ne_infty a)
  · obtain rfl : p2 = ∞ := hp
    filter_upwards [prod_mem_nhds (univ_mem : Set.univ ∈ 𝓝 p1) h2] with q hq
    obtain ⟨q1, q2⟩ := q
    induction q1 using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe a =>
      induction q2 using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe b =>
        refine key a b (Or.inr ?_)
        rcases hq.2 with ⟨b', hb', hbb'⟩ | hq'
        · obtain rfl : b' = b := OnePoint.coe_injective hbb'
          simpa [dist_zero_right] using hb'
        · exact absurd hq' (OnePoint.coe_ne_infty b)

/-- The sum of spheres `sphereAdd V W h` is continuous. -/
theorem continuous_sphereAdd (V W : Submodule ℝ U) (h : V ≤ W) : Continuous (sphereAdd V W h) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨p1, p2⟩ := p
  induction p1 using OnePoint.rec with
  | infty => exact tendsto_sphereAdd_infty V W h _ (Or.inl rfl)
  | coe a =>
    induction p2 using OnePoint.rec with
    | infty =>
      have := tendsto_sphereAdd_infty V W h ((a : OnePoint ↥(W ⊓ Vᗮ)), ∞) (Or.inr rfl)
      exact this
    | coe b =>
      have hc : Continuous fun x : ↥(W ⊓ Vᗮ) × ↥(⊤ ⊓ Wᗮ) =>
          ((⟨x.1 + x.2, trivial, add_mem x.1.2.2 (Submodule.orthogonal_le h x.2.2.2)⟩ :
            ↥(⊤ ⊓ Vᗮ)) : OnePoint ↥(⊤ ⊓ Vᗮ)) :=
        continuous_coe.comp (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).add
            (continuous_subtype_val.comp continuous_snd)) _)
      exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff
        (g := sphereAdd V W h) (x := (a, b))).1 hc.continuousAt

variable (A : IndexingSet U) {X : Type} [TopologicalSpace X] (x₀ : X)

/-- The map `(γ, a, b) ↦ γ (a + b)` from `Ω^{U - V} X × S^{W - V} × S^{U - W}` to `X`. -/
def evalAdd (V W : Submodule ℝ U) (h : V ≤ W) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥(⊤ ⊓ Vᗮ)) x₀ × OnePoint ↥(W ⊓ Vᗮ)) ×
      OnePoint ↥(⊤ ⊓ Wᗮ), X) :=
  ⟨fun q => q.1.1.1 (sphereAdd V W h (q.1.2, q.2)),
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_sphereAdd V W h).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩

/-- The **loop prespectrum** of a based space `(X, x₀)` indexed on a finite-dimensional inner
product space `U`: its space at `V` is `Ω^{U - V} X`, the based maps `S^{U - V} → X`, and the
structure map `Ω^{U - V} X ∧ S^{W - V} → Ω^{U - W} X` sends `(γ, a)` to `b ↦ γ (a + b)`. -/
def loopPre : Prespectrum.{0, 0} A where
  space V := ContinuousMap.BasedMap (∞ : OnePoint ↥(⊤ ⊓ V.1ᗮ)) x₀
  base V := ⟨.const _ x₀, rfl⟩
  structureMap V W h :=
    ⟨fun p => ⟨(evalAdd x₀ V.1 W.1 h).curry p,
      (congrArg p.1.1 (sphereAdd_infty_right V.1 W.1 h p.2)).trans p.1.2⟩,
      (evalAdd x₀ V.1 W.1 h).curry.continuous.subtype_mk _⟩
  structureMap_base V W h a := rfl
  structureMap_infty V W h x := Subtype.ext (ContinuousMap.ext fun b => x.2)
  structureMap_self V x := Subtype.ext (ContinuousMap.ext fun b => by
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b =>
      exact congrArg (fun t : ↥(⊤ ⊓ V.1ᗮ) => x.1 (t : OnePoint ↥(⊤ ⊓ V.1ᗮ)))
        (Subtype.ext (zero_add (b : U))))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := Subtype.ext (ContinuousMap.ext fun c => by
    induction c using OnePoint.rec with
    | infty => rfl
    | coe c =>
      exact congrArg (fun t : ↥(⊤ ⊓ V₁.1ᗮ) => x.1 (t : OnePoint ↥(⊤ ⊓ V₁.1ᗮ)))
        (Subtype.ext (add_assoc (a : U) b c).symm))

omit [FiniteDimensional ℝ U] in
/-- For `V = W` the adjoint structure map `E V → Ω⁰ (E V)` of a prespectrum is a
homeomorphism: its inverse evaluates at the point `0` of `S⁰`. -/
theorem isHomeomorph_adjointStructureMap_self {A : IndexingSet U} (E : Prespectrum.{0, 0} A)
    (V : A) (h : V.1 ≤ V.1) : IsHomeomorph (E.adjointStructureMap V V h) := by
  have h0 : ∀ a : ↥(V.1 ⊓ V.1ᗮ), a = 0 := fun a =>
    Subtype.ext ((Submodule.mem_bot ℝ).1 (V.1.inf_orthogonal_eq_bot ▸ a.2))
  let e : E.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (E.base V) :=
    { toFun := E.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => E.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (E.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [h0 a]
          exact E.structureMap_self V _)
      continuous_toFun := (E.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- Evaluation of a loop in `Ω^{U - V} X` at the origin of the sphere `S^{U - V}`. -/
def evalZero (V : Submodule ℝ U) : C(ContinuousMap.BasedMap (∞ : OnePoint ↥(⊤ ⊓ Vᗮ)) x₀, X) :=
  ⟨fun g => g.1 ((0 : ↥(⊤ ⊓ Vᗮ)) : OnePoint ↥(⊤ ⊓ Vᗮ)),
    (continuous_eval_const _).comp continuous_subtype_val⟩

/-- The indexing space `0` of the line. -/
abbrev botIdx : (IndexingSet.univ : IndexingSet ℝ) :=
  ⟨⊥, inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ ℝ))⟩

/-- The indexing space `ℝ` of the line. -/
abbrev topIdx : (IndexingSet.univ : IndexingSet ℝ) :=
  ⟨⊤, inferInstanceAs (FiniteDimensional ℝ (⊤ : Submodule ℝ ℝ))⟩

/-- The indexing space `0` of the line is contained in the indexing space `ℝ`. -/
theorem botIdx_le_topIdx : botIdx.1 ≤ topIdx.1 :=
  bot_le

/-- The line has two indexing spaces. -/
theorem eq_botIdx_or_eq_topIdx (V : (IndexingSet.univ : IndexingSet ℝ)) :
    V = botIdx ∨ V = topIdx :=
  (eq_bot_or_eq_top V.1).imp (fun h => Subtype.ext h) fun h => Subtype.ext h

/-- Over the line the loop prespectrum of a based space is a spectrum. -/
theorem isSpectrum_loopPre :
    Prespectrum.IsSpectrum (loopPre (IndexingSet.univ : IndexingSet ℝ) x₀) := by
  intro V W h
  rcases eq_botIdx_or_eq_topIdx V with rfl | rfl <;> rcases eq_botIdx_or_eq_topIdx W with rfl | rfl
  · exact isHomeomorph_adjointStructureMap_self _ _ h
  · let ev : C((loopPre (IndexingSet.univ : IndexingSet ℝ) x₀).space topIdx, X) :=
      evalZero x₀ ⊤
    let e : (loopPre (IndexingSet.univ : IndexingSet ℝ) x₀).space botIdx ≃ₜ
        ContinuousMap.BasedMap (∞ : OnePoint ↥(topIdx.1 ⊓ botIdx.1ᗮ))
          ((loopPre (IndexingSet.univ : IndexingSet ℝ) x₀).base topIdx) :=
      { toFun := (loopPre (IndexingSet.univ : IndexingSet ℝ) x₀).adjointStructureMap botIdx topIdx h
        invFun := fun Φ => ⟨ev.comp Φ.1, congrArg ev Φ.2⟩
        left_inv := fun γ => Subtype.ext (ContinuousMap.ext fun c =>
          congrArg γ.1 (sphereAdd_zero_right _ h c))
        right_inv := fun Φ => Subtype.ext (ContinuousMap.ext fun a =>
          Subtype.ext (ContinuousMap.ext fun b => by
            induction b using OnePoint.rec with
            | infty =>
              refine Eq.trans ?_ (Φ.1 a).2.symm
              exact (congrArg (fun t => ev (Φ.1 t)) (sphereAdd_infty_right _ _ h a)).trans
                (congrArg ev Φ.2)
            | coe b =>
              obtain rfl : b = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1
                ((⊤ : Submodule ℝ ℝ).inf_orthogonal_eq_bot ▸ b.2))
              exact congrArg (fun t => ev (Φ.1 t)) (sphereAdd_zero_right _ h a)))
        continuous_toFun := ((loopPre (IndexingSet.univ : IndexingSet ℝ) x₀).structureMap
          botIdx topIdx h).curry.continuous.subtype_mk _
        continuous_invFun := ((ContinuousMap.continuous_postcomp ev).comp
          continuous_subtype_val).subtype_mk _ }
    exact e.isHomeomorph
  · exact absurd (le_bot_iff.1 h) top_ne_bot
  · exact isHomeomorph_adjointStructureMap_self _ _ h

/-- The **loop spectrum** of a based space `(X, x₀)` over the line: `X` at the level `ℝ` (as
the based maps `S⁰ → X`) and `Ω X` at the level `0`. -/
def loopSpec : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet ℝ) :=
  ⟨loopPre _ x₀, isSpectrum_loopPre x₀⟩

variable {x₀} {Y : Type} [TopologicalSpace Y] {y₀ : Y}

/-- Composition of loops with a based map `φ : X → Y`: the map `Ω^{U - V} X → Ω^{U - V} Y`. -/
def loopPush (φ : C(X, Y)) (hφ : φ x₀ = y₀) (V : A) :
    C((loopPre A x₀).space V, (loopPre A y₀).space V) :=
  ⟨fun γ => ⟨φ.comp γ.1, (congrArg φ γ.2).trans hφ⟩,
    ((ContinuousMap.continuous_postcomp φ).comp continuous_subtype_val).subtype_mk _⟩

/-- Composition of loops with a based map `φ` sends the base point of `Ω^{U - V} X` to the base
point of `Ω^{U - V} Y`. -/
theorem loopPush_base (φ : C(X, Y)) (hφ : φ x₀ = y₀) (V : A) :
    loopPush A φ hφ V ((loopPre A x₀).base V) = (loopPre A y₀).base V :=
  Subtype.ext (ContinuousMap.ext fun _ => hφ)

/-- Composition with a based map commutes with the structure homeomorphisms. -/
theorem loopPush_comm (φ : C(X, Y)) (hφ : φ x₀ = y₀) (V W : A) (h : V.1 ≤ W.1)
    (γ : (loopPre A x₀).space V) :
    ((loopPre A y₀).adjointStructureMap V W h (loopPush A φ hφ V γ)).1 =
      (loopPush A φ hφ W).comp ((loopPre A x₀).adjointStructureMap V W h γ).1 :=
  rfl

variable (x₀)

/-- The antipodal map of the sphere `S^{U - V}`: `a ↦ -a`, fixing the point at infinity. -/
def sphereNeg (V : Submodule ℝ U) : C(OnePoint ↥(⊤ ⊓ Vᗮ), OnePoint ↥(⊤ ⊓ Vᗮ)) :=
  ⟨(Homeomorph.neg ↥(⊤ ⊓ Vᗮ)).onePointCongr, (Homeomorph.neg ↥(⊤ ⊓ Vᗮ)).onePointCongr.continuous⟩

/-- Reversal of loops: the map `Ω^{U - V} X → Ω^{U - V} X` sending `γ` to `a ↦ γ (-a)`. -/
def loopReverse (V : A) : C((loopPre A x₀).space V, (loopPre A x₀).space V) :=
  ⟨fun γ => ⟨γ.1.comp (sphereNeg V.1), γ.2⟩,
    ((ContinuousMap.continuous_precomp (sphereNeg V.1)).comp continuous_subtype_val).subtype_mk _⟩

/-- Reversal of loops fixes the base point of `Ω^{U - V} X`. -/
theorem loopReverse_base (V : A) :
    loopReverse A x₀ V ((loopPre A x₀).base V) = (loopPre A x₀).base V :=
  rfl

/-- Reversal of loops commutes with the structure maps at the origin of the sphere `S^{W - V}`. -/
theorem structureMap_loopReverse_zero (V W : A) (h : V.1 ≤ W.1) (γ : (loopPre A x₀).space V) :
    (loopPre A x₀).structureMap V W h (loopReverse A x₀ V γ, ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _)) =
      loopReverse A x₀ W
        ((loopPre A x₀).structureMap V W h (γ, ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _))) :=
  Subtype.ext (ContinuousMap.ext fun b => by
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b =>
      exact congrArg (fun t : ↥(⊤ ⊓ V.1ᗮ) => γ.1 (t : OnePoint ↥(⊤ ⊓ V.1ᗮ)))
        (Subtype.ext (by simp)))

/-- Reversal of loops commutes with the structure homeomorphisms `E V → Ω⁰ (E V)`. -/
theorem loopReverse_comm_self (V : A) (h : V.1 ≤ V.1) (γ : (loopPre A x₀).space V) :
    ((loopPre A x₀).adjointStructureMap V V h (loopReverse A x₀ V γ)).1 =
      (loopReverse A x₀ V).comp ((loopPre A x₀).adjointStructureMap V V h γ).1 :=
  ContinuousMap.ext fun a => by
    induction a using OnePoint.rec with
    | infty =>
      exact ((loopPre A x₀).structureMap_infty V V h _).trans
        (congrArg (loopReverse A x₀ V) ((loopPre A x₀).structureMap_infty V V h γ)).symm
    | coe a =>
      obtain rfl : a = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1 (V.1.inf_orthogonal_eq_bot ▸ a.2))
      exact structureMap_loopReverse_zero A x₀ V V h γ

/-- On the level `ℝ` of the line, where the loops are the points of `X`, reversal is the
identity. -/
theorem loopReverse_topIdx :
    loopReverse (IndexingSet.univ : IndexingSet ℝ) x₀ topIdx = ContinuousMap.id _ :=
  ContinuousMap.ext fun γ => Subtype.ext (ContinuousMap.ext fun b => by
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b =>
      obtain rfl : b = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1
        ((⊤ : Submodule ℝ ℝ).inf_orthogonal_eq_bot ▸ b.2))
      exact congrArg (fun t : ↥(⊤ ⊓ topIdx.1ᗮ) => γ.1 (t : OnePoint ↥(⊤ ⊓ topIdx.1ᗮ)))
        (Subtype.ext (by simp)))

/-- The circle `S^ℝ`, the one-point compactification of the line, with base point `∞`. -/
abbrev LineCircle : Type := OnePoint ↥(⊤ ⊓ (botIdx.1)ᗮ)

/-- The identity loop of the circle, a point of `Ω S^ℝ`. -/
def idLoop : (loopPre (IndexingSet.univ : IndexingSet ℝ) (∞ : LineCircle)).space botIdx :=
  ⟨ContinuousMap.id _, rfl⟩

/-- The point `1` of the line, as a point of the circle. -/
def circleOne : ↥(⊤ ⊓ (botIdx.1)ᗮ) :=
  ⟨1, trivial, Submodule.bot_orthogonal_eq_top (𝕜 := ℝ) (E := ℝ) ▸ Submodule.mem_top⟩

/-- The reversed identity loop of the circle is not the identity loop. -/
theorem loopReverse_idLoop_ne :
    loopReverse (IndexingSet.univ : IndexingSet ℝ) (∞ : LineCircle) botIdx idLoop ≠ idLoop := by
  intro h
  have h1 : ((-circleOne : ↥(⊤ ⊓ (botIdx.1)ᗮ)) : LineCircle) = (circleOne : LineCircle) :=
    congrArg (fun γ : (loopPre (IndexingSet.univ : IndexingSet ℝ) (∞ : LineCircle)).space botIdx =>
      γ.1 (circleOne : LineCircle)) h
  have h2 : (-1 : ℝ) = 1 := congrArg Subtype.val (OnePoint.coe_injective h1)
  norm_num at h2

end CoordinateFree.LoopSpectrum
