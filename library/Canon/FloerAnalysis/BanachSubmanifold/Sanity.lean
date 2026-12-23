/-
Tests of submanifolds of Banach spaces.
-/
import Canon.FloerAnalysis.BanachSubmanifold
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Topology.Stratified.Whitney
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests of `FloerAnalysis.IsBanachSubmanifold`

Examples (the space itself, closed complemented affine subspaces, graphs of `C^r` functions, open
pieces, the fibres of a Fredholm projection), non-examples (a closed half line, a corner, a dense
proper subspace, a space of infinite dimension for a model of finite dimension), the dependence
on the class `r`, the submanifolds of dimension `n` as those modelled on `ℝⁿ`, uniqueness of the
dimension, and the comparison in finite dimension with submanifolds given by charts of the
maximal atlas.
-/

noncomputable section

namespace FloerAnalysis.BanachSubmanifoldTests

open Filter Module Set Topology
open scoped ContDiff Manifold LinearMap.FiniteRangeSetoid

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-! ### Examples -/

/-- The empty set is a submanifold with every model. -/
theorem empty (r : WithTop ℕ∞) : IsBanachSubmanifold r Y (∅ : Set X) :=
  fun _ hx => absurd hx (notMem_empty _)

/-- A translate of a closed complemented subspace `W` is a submanifold modelled on `W`, of every
class, whatever the dimension of `W`. -/
theorem affine_subspace (r : WithTop ℕ∞) (x₀ : X) {W : Submodule ℝ X} (hW : W.ClosedComplemented)
    (e : W ≃L[ℝ] Y) : IsBanachSubmanifold r Y {x | x - x₀ ∈ W} := by
  intro x _
  refine ⟨(Homeomorph.addRight (-x₀)).toOpenPartialHomeomorph, W, trivial, hW, ⟨e⟩, ?_, ?_, ?_⟩
  · exact (contDiff_id.add contDiff_const).contDiffOn
  · exact (contDiff_id.add contDiff_const).contDiffOn
  · ext y
    simp [sub_eq_add_neg]

/-- A point is a submanifold of dimension zero. -/
theorem point (r : WithTop ℕ∞) (x₀ : X) :
    IsBanachSubmanifold r (EuclideanSpace ℝ (Fin 0)) ({x₀} : Set X) := by
  simpa [sub_eq_zero] using affine_subspace r x₀ Submodule.closedComplemented_bot
    (ContinuousLinearEquiv.ofFinrankEq (by simp) :
      (⊥ : Submodule ℝ X) ≃L[ℝ] EuclideanSpace ℝ (Fin 0))

/-- Every space, of whatever dimension, is a submanifold of itself modelled on itself. -/
theorem univ_self (r : WithTop ℕ∞) : IsBanachSubmanifold r X (univ : Set X) := by
  simpa using affine_subspace r (0 : X) Submodule.closedComplemented_top
    { LinearEquiv.ofTop (⊤ : Submodule ℝ X) rfl with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }

/-- The real line is a submanifold of itself, a curve. -/
theorem real_line (r : WithTop ℕ∞) : IsBanachSubmanifold r ℝ (univ : Set ℝ) :=
  univ_self r

/-- The model `ℝⁿ` gives the submanifolds of dimension `n`: those straightened onto subspaces of
dimension `n`. -/
theorem euclidean_iff {r : WithTop ℕ∞} {n : ℕ} {S : Set X} :
    IsBanachSubmanifold r (EuclideanSpace ℝ (Fin n)) S ↔
      ∀ x ∈ S, ∃ (φ : OpenPartialHomeomorph X X) (V : Submodule ℝ X),
        x ∈ φ.source ∧ FiniteDimensional ℝ V ∧ finrank ℝ V = n ∧
          ContDiffOn ℝ r φ φ.source ∧ ContDiffOn ℝ r φ.symm φ.target ∧
          φ '' (φ.source ∩ S) = φ.target ∩ V := by
  refine forall₂_congr fun x _ => exists₂_congr fun φ V => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨-, ⟨e⟩, h⟩
    exact ⟨e.toLinearEquiv.symm.finiteDimensional,
      e.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin, h⟩
  · rintro ⟨hV, hn, h⟩
    exact ⟨Submodule.ClosedComplemented.of_finiteDimensional V,
      ⟨ContinuousLinearEquiv.ofFinrankEq (hn.trans finrank_euclideanSpace_fin.symm)⟩, h⟩

/-- The homeomorphism of the plane subtracting the graph of a continuous function. -/
def shear (g : ℝ → ℝ) (hg : Continuous g) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.2 - g p.1)
  invFun p := (p.1, p.2 + g p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The graph of a `C^r` function is a `C^r` curve in the plane. -/
theorem graph (r : WithTop ℕ∞) {g : ℝ → ℝ} (hg : ContDiff ℝ r g) :
    IsBanachSubmanifold r ℝ {p : ℝ × ℝ | p.2 = g p.1} := by
  intro x _
  refine ⟨(shear g hg.continuous).toOpenPartialHomeomorph,
    LinearMap.range (LinearMap.inl ℝ ℝ ℝ), trivial, .of_finiteDimensional _,
    ⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  · exact (contDiff_fst.prodMk (contDiff_snd.sub (hg.comp contDiff_fst))).contDiffOn
  · exact (contDiff_fst.prodMk (contDiff_snd.add (hg.comp contDiff_fst))).contDiffOn
  · ext ⟨a, b⟩
    simp [shear, eq_comm]

/-- The part of a submanifold in an open set is a submanifold. -/
theorem inter_open {r : WithTop ℕ∞} {S : Set X} (hS : IsBanachSubmanifold r Y S)
    {O : Set X} (hO : IsOpen O) : IsBanachSubmanifold r Y (S ∩ O) := by
  intro x hx
  obtain ⟨φ, V, hxs, hV, hn, h1, h2, himg⟩ := hS x hx.1
  refine ⟨φ.restrOpen O hO, V, ⟨hxs, hx.2⟩, hV, hn, h1.mono inter_subset_left,
    h2.mono inter_subset_left, ?_⟩
  ext y
  constructor
  · rintro ⟨z, ⟨⟨hz, hzO⟩, hzS, -⟩, rfl⟩
    exact ⟨(φ.restrOpen O hO).map_source ⟨hz, hzO⟩,
      (himg ▸ ⟨z, ⟨hz, hzS⟩, rfl⟩ : φ z ∈ φ.target ∩ (V : Set X)).2⟩
  · rintro ⟨hy, hyV⟩
    obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := (himg.symm ▸ ⟨hy.1, hyV⟩ : y ∈ φ '' (φ.source ∩ S))
    subst hzy
    have hzO : z ∈ O := by simpa [φ.left_inv hz] using hy.2
    exact ⟨z, ⟨⟨hz, hzO⟩, hzS, hzO⟩, rfl⟩

/-- An open subset of a space is a submanifold modelled on the space. -/
theorem of_isOpen (r : WithTop ℕ∞) {O : Set X} (hO : IsOpen O) : IsBanachSubmanifold r X O := by
  simpa using inter_open (univ_self r) hO

/-- A submanifold of class `C^r` is one of every lower class. -/
theorem of_le {r r' : WithTop ℕ∞} {S : Set X} (h : r' ≤ r)
    (hS : IsBanachSubmanifold r Y S) : IsBanachSubmanifold r' Y S := by
  intro x hx
  obtain ⟨φ, V, hxs, hV, hn, h1, h2, himg⟩ := hS x hx
  exact ⟨φ, V, hxs, hV, hn, h1.of_le h, h2.of_le h, himg⟩

/-- The projection `X × Y → X`, for finite-dimensional `Y`, is Fredholm of index `dim Y`, and
its fibres are submanifolds modelled on `Y`, so of that dimension. -/
theorem fredholm_projection [FiniteDimensional ℝ Y] (x₀ : X) :
    (ContinuousLinearMap.fst ℝ X Y).IsFredholm ∧
      (ContinuousLinearMap.fst ℝ X Y).toLinearMap.index = finrank ℝ Y ∧
      Manifold.IsRegularValueOn 𝓘(ℝ, X × Y) 𝓘(ℝ, X) (Prod.fst : X × Y → X) x₀ univ ∧
      IsBanachSubmanifold ω Y ((Prod.fst : X × Y → X) ⁻¹' {x₀}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse
      (v := ContinuousLinearMap.inl ℝ X Y) (And.intro ?_ ?_)
    · refine LinearMap.FiniteRangeSetoid.equiv_of_eqOn_coFG
        (A := LinearMap.range (LinearMap.inl ℝ X Y)) ?_ ?_
      · rw [LinearMap.range_inl]
        exact LinearMap.ker_coFG_iff_hasFiniteRange.2 LinearMap.HasFiniteRange.of_isNoetherian_rng
      · rintro _ ⟨x, rfl⟩; rfl
    · exact Setoid.refl _
  · rw [LinearMap.index_of_surjective]
    · have e : LinearMap.ker (ContinuousLinearMap.fst ℝ X Y).toLinearMap ≃ₗ[ℝ] Y :=
        { toFun := fun z => z.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          invFun := fun y => ⟨(0, y), rfl⟩,
          left_inv := fun z => by
            obtain ⟨⟨a, b⟩, h⟩ := z
            simp only [LinearMap.mem_ker] at h
            ext <;> simp_all
          right_inv := fun _ => rfl }
      exact_mod_cast e.finrank_eq
    · exact fun x => ⟨(x, 0), rfl⟩
  · intro x _ _
    have hd : HasFDerivAt (Prod.fst : X × Y → X) (ContinuousLinearMap.fst ℝ X Y) x :=
      hasFDerivAt_fst
    refine ⟨hd.differentiableAt.mdifferentiableAt, ?_⟩
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact fun v => ⟨(v, 0), rfl⟩
  · have h := affine_subspace ω ((x₀, 0) : X × Y)
      (W := LinearMap.range (LinearMap.inr ℝ X Y)) (.of_finiteDimensional _)
      (ContinuousLinearEquiv.ofFinrankEq
        (LinearMap.finrank_range_of_inj LinearMap.inr_injective) : _ ≃L[ℝ] Y)
    convert h using 1
    ext ⟨a, b⟩
    simp [sub_eq_zero, eq_comm]

/-- The fibre over `0` of the nonlinear map `(x, y) ↦ x - g y`, for a `C^r` map `g` from a
finite-dimensional space: the point `0` is a regular value and the fibre, the graph of `g`, is a
`C^r` submanifold whose dimension is that of the parameter space. -/
theorem nonlinear_fibre [FiniteDimensional ℝ Y] {r : WithTop ℕ∞} (hr : 1 ≤ r) {g : Y → X}
    (hg : ContDiff ℝ r g) :
    Manifold.IsRegularValueOn 𝓘(ℝ, X × Y) 𝓘(ℝ, X) (fun p : X × Y => p.1 - g p.2) 0 univ ∧
      IsBanachSubmanifold r Y ((fun p : X × Y => p.1 - g p.2) ⁻¹' {0}) := by
  refine ⟨fun p _ _ => ?_, fun p _ => ?_⟩
  · have hr0 : r ≠ 0 := fun h => by simp [h] at hr
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub
      (((hg.differentiable hr0).differentiableAt).hasFDerivAt.comp p hasFDerivAt_snd)
    refine ⟨hd.differentiableAt.mdifferentiableAt, ?_⟩
    rw [mfderiv_eq_fderiv]
    erw [hd.fderiv]
    have key : Function.Surjective
        (ContinuousLinearMap.fst ℝ X Y - (fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ X Y)) :=
      fun w => ⟨(w, 0), by simp⟩
    exact key
  · let e : (X × Y) ≃ₜ (X × Y) :=
      { toFun := fun q => (q.1 - g q.2, q.2)
        invFun := fun q => (q.1 + g q.2, q.2)
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        continuous_toFun := (continuous_fst.sub (hg.continuous.comp continuous_snd)).prodMk
          continuous_snd
        continuous_invFun := (continuous_fst.add (hg.continuous.comp continuous_snd)).prodMk
          continuous_snd }
    refine ⟨e.toOpenPartialHomeomorph, LinearMap.range (LinearMap.inr ℝ X Y), trivial,
      .of_finiteDimensional _, ⟨ContinuousLinearEquiv.ofFinrankEq
        (LinearMap.finrank_range_of_inj LinearMap.inr_injective)⟩, ?_, ?_, ?_⟩
    · exact ((contDiff_fst.sub (hg.comp contDiff_snd)).prodMk contDiff_snd).contDiffOn
    · exact ((contDiff_fst.add (hg.comp contDiff_snd)).prodMk contDiff_snd).contDiffOn
    · ext ⟨a, b⟩
      constructor
      · rintro ⟨⟨u, v⟩, ⟨-, hu : u - g v = 0⟩, he⟩
        refine ⟨trivial, b, ?_⟩
        obtain rfl : v = b := congrArg Prod.snd he
        exact Prod.ext (hu.symm.trans (congrArg Prod.fst he)) rfl
      · rintro ⟨-, z, hz⟩
        obtain rfl : (0 : X) = a := congrArg Prod.fst hz
        exact ⟨(g b, b), ⟨trivial, sub_self (g b)⟩, Prod.ext (sub_self (g b)) rfl⟩

/-! ### Tangent vectors and the dimension -/

/-- A vector is in a closed subspace when it is the right derivative of a curve in it. -/
theorem mem_of_hasDerivWithinAt {F : Submodule ℝ X} (hF : IsClosed (F : Set X)) {c : ℝ → X}
    {v : X} (hc : HasDerivWithinAt c v (Ioi 0) 0) (h0 : c 0 ∈ F)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ F) : v ∈ F := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hc
  have : Ioi (0 : ℝ) \ {0} = Ioi 0 := by simp
  rw [this] at hs
  refine hF.mem_of_tendsto hs ?_
  filter_upwards [hmem] with t ht
  rw [slope_def_module]
  exact F.smul_mem _ (F.sub_mem ht h0)

/-- The derivative of a chart of a `C¹` submanifold at a point is invertible and sends the
velocities of curves in the submanifold into the closed model subspace. -/
theorem chart_derivative {r : WithTop ℕ∞} (hr : 1 ≤ r) {S : Set X} {x : X}
    {φ : OpenPartialHomeomorph X X} {V : Submodule ℝ X} (hVc : IsClosed (V : Set X))
    (hxs : x ∈ φ.source) (h1 : ContDiffOn ℝ r φ φ.source)
    (h2 : ContDiffOn ℝ r φ.symm φ.target) (himg : φ '' (φ.source ∩ S) = φ.target ∩ V)
    (hx : x ∈ S) :
    (∀ v, fderiv ℝ φ.symm (φ x) (fderiv ℝ φ x v) = v) ∧
      (∀ v, fderiv ℝ φ x (fderiv ℝ φ.symm (φ x) v) = v) ∧
      ∀ (c : ℝ → X) (v : X), c 0 = x → HasDerivWithinAt c v (Ioi 0) 0 →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ S) → fderiv ℝ φ x v ∈ V := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((h1.differentiableOn hr0).differentiableAt (φ.open_source.mem_nhds hxs)).hasFDerivAt
  have hd' : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ x)) (φ x) :=
    ((h2.differentiableOn hr0).differentiableAt
      (φ.open_target.mem_nhds (φ.map_source hxs))).hasFDerivAt
  refine ⟨fun v => ?_, fun v => ?_, fun c v hc0 hc hS => ?_⟩
  · have hid : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ X) x := by
      refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hxs] with y hy using φ.left_inv hy
    exact (DFunLike.congr_fun (hid.unique (hd'.comp x hd)) v).symm
  · have hid : HasFDerivAt (φ ∘ φ.symm) (ContinuousLinearMap.id ℝ X) (φ x) := by
      refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hxs)] with y hy using φ.right_inv hy
    have hdx : HasFDerivAt φ (fderiv ℝ φ x) (φ.symm (φ x)) := by rwa [φ.left_inv hxs]
    exact (DFunLike.congr_fun (hid.unique (hdx.comp (φ x) hd')) v).symm
  · have hdc : HasFDerivAt φ (fderiv ℝ φ x) (c 0) := hc0 ▸ hd
    refine mem_of_hasDerivWithinAt hVc
      (hdc.comp_hasDerivWithinAt (0 : ℝ) hc) ?_ ?_
    · simpa [hc0] using (himg ▸ ⟨x, ⟨hxs, hx⟩, rfl⟩ : φ x ∈ φ.target ∩ (V : Set X)).2
    · have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ φ.source :=
        hc.continuousWithinAt.eventually_mem (φ.open_source.mem_nhds (hc0 ▸ hxs))
      filter_upwards [hS, hsrc] with t ht hts
      exact (himg ▸ ⟨c t, ⟨hts, ht⟩, rfl⟩ : φ (c t) ∈ φ.target ∩ (V : Set X)).2

/-- A nonempty `C¹` submanifold has one dimension. -/
theorem dimension_unique {r : WithTop ℕ∞} (hr : 1 ≤ r) {m n : ℕ} {S : Set X}
    (hm : IsBanachSubmanifold r (EuclideanSpace ℝ (Fin m)) S)
    (hn : IsBanachSubmanifold r (EuclideanSpace ℝ (Fin n)) S) (hS : S.Nonempty) : m = n := by
  suffices key : ∀ {m n : ℕ}, IsBanachSubmanifold r (EuclideanSpace ℝ (Fin m)) S →
      IsBanachSubmanifold r (EuclideanSpace ℝ (Fin n)) S → m ≤ n from
    le_antisymm (key hm hn) (key hn hm)
  intro m n hm hn
  obtain ⟨x, hx⟩ := hS
  obtain ⟨φ, V, hxφ, hV, hVm, hφ, hφ', hφV⟩ := euclidean_iff.1 hm x hx
  obtain ⟨ψ, W, hxψ, hW, hWn, hψ, hψ', hψW⟩ := euclidean_iff.1 hn x hx
  obtain ⟨-, hAB, -⟩ := chart_derivative hr V.closed_of_finiteDimensional hxφ hφ hφ' hφV hx
  obtain ⟨hBA, -, htan⟩ :=
    chart_derivative hr W.closed_of_finiteDimensional hxψ hψ hψ' hψW hx
  set B := fderiv ℝ φ.symm (φ x)
  have hmem : ∀ v ∈ V, fderiv ℝ ψ x (B v) ∈ W := by
    intro v hv
    have hline : HasDerivAt (fun t : ℝ => φ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ x)
    have hd : HasFDerivAt φ.symm B (φ x + (0 : ℝ) • v) := by
      have hr0 : r ≠ 0 := fun h => by simp [h] at hr
      simpa using ((hφ'.differentiableOn hr0).differentiableAt
        (φ.open_target.mem_nhds (φ.map_source hxφ))).hasFDerivAt
    refine htan (fun t => φ.symm (φ x + t • v)) (B v) (by simp [φ.left_inv hxφ])
      (hd.comp_hasDerivAt (0 : ℝ) hline).hasDerivWithinAt ?_
    have htgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ x + t • v ∈ φ.target :=
      (hline.continuousAt.eventually_mem (φ.open_target.mem_nhds
        (by simpa using φ.map_source hxφ))).filter_mono nhdsWithin_le_nhds
    filter_upwards [htgt] with t ht
    have hxV : φ x ∈ φ.target ∩ (V : Set X) := hφV ▸ ⟨x, ⟨hxφ, hx⟩, rfl⟩
    obtain ⟨z, ⟨hz, hzS⟩, hzt⟩ :=
      (hφV.symm ▸ ⟨ht, V.add_mem hxV.2 (V.smul_mem t hv)⟩ :
        φ x + t • v ∈ φ '' (φ.source ∩ S))
    rw [← hzt, φ.left_inv hz]
    exact hzS
  let g : V →ₗ[ℝ] W :=
    (((fderiv ℝ ψ x).comp B).toLinearMap ∘ₗ V.subtype).codRestrict W fun v => hmem v v.2
  have hg : Function.Injective g := by
    intro a b h
    have h' : fderiv ℝ ψ x (B a) = fderiv ℝ ψ x (B b) := congrArg Subtype.val h
    have h'' := congrArg (fderiv ℝ ψ.symm (ψ x)) h'
    rw [hBA, hBA] at h''
    exact Subtype.ext (by simpa [hAB] using congrArg (fderiv ℝ φ x) h'')
  exact hVm ▸ hWn ▸ LinearMap.finrank_le_finrank_of_injective hg

/-- A point is not a submanifold of dimension one. -/
theorem point_not_one {r : WithTop ℕ∞} : ¬ IsBanachSubmanifold r ℝ ({0} : Set ℝ) := by
  intro h
  obtain ⟨φ, V, hxs, -, ⟨e⟩, -, -, himg⟩ := h 0 rfl
  have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq e.toLinearEquiv.finrank_eq
  subst htop
  have hsub : φ.target ⊆ {φ 0} := fun y hy => by
    obtain ⟨z, ⟨-, rfl⟩, rfl⟩ :=
      (himg.symm ▸ ⟨hy, trivial⟩ : y ∈ φ '' (φ.source ∩ {0}))
    rfl
  exact not_isOpen_singleton (φ 0) (subset_antisymm hsub
    (singleton_subset_iff.2 (φ.map_source hxs)) ▸ φ.open_target)

/-! ### Non-examples -/

/-- A closed half line is not a submanifold of the line: there are no boundary points. -/
theorem half_line_not {r : WithTop ℕ∞} : ¬ IsBanachSubmanifold r ℝ (Ici (0 : ℝ)) := by
  intro h
  obtain ⟨φ, V, hxs, -, ⟨e⟩, -, -, himg⟩ := h 0 self_mem_Ici
  have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq e.toLinearEquiv.finrank_eq
  subst htop
  have hsub : φ.source ⊆ Ici (0 : ℝ) := by
    intro y hy
    obtain ⟨z, ⟨hz, hz0⟩, hzy⟩ :=
      (himg.symm ▸ ⟨φ.map_source hy, trivial⟩ : φ y ∈ φ '' (φ.source ∩ Ici 0))
    exact φ.injOn hz hy hzy ▸ hz0
  have := (φ.open_source.subset_interior_iff.2 hsub) hxs
  simp at this

/-- The graph of the absolute value is not a `C¹` curve. -/
theorem corner_not : ¬ IsBanachSubmanifold 1 ℝ {p : ℝ × ℝ | p.2 = |p.1|} := by
  intro h
  obtain ⟨φ, V, hxs, -, ⟨e⟩, h1, h2, himg⟩ := h (0, 0) (by simp)
  have hn : finrank ℝ V = 1 := e.toLinearEquiv.finrank_eq.trans (finrank_self ℝ)
  obtain ⟨hinj, -, htan⟩ :=
    chart_derivative le_rfl V.closed_of_finiteDimensional hxs h1 h2 himg (by simp)
  set A := fderiv ℝ φ (0, 0)
  have side : ∀ s : ℝ, |s| = 1 → A (s, 1) ∈ V := by
    intro s hs
    refine htan (fun t => (s * t, t)) (s, 1) (by simp) ?_ ?_
    · have hc : HasDerivAt (fun t : ℝ => (s * t, t)) (s, 1) 0 :=
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul s : HasDerivAt (fun t : ℝ => s * t) s 0).prodMk
          (hasDerivAt_id (0 : ℝ))
      exact hc.hasDerivWithinAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp [abs_mul, hs, abs_of_pos (mem_Ioi.1 ht)]
  let g : ℝ × ℝ →ₗ[ℝ] V := A.toLinearMap.codRestrict V fun v => by
    have : v = ((v.1 + v.2) / 2) • ((1 : ℝ), (1 : ℝ)) + ((v.2 - v.1) / 2) • ((-1 : ℝ), (1 : ℝ)) :=
      by ext <;> simp <;> ring
    show A v ∈ V
    rw [this, map_add, map_smul, map_smul]
    exact V.add_mem (V.smul_mem _ (side 1 (by simp))) (V.smul_mem _ (side (-1) (by simp)))
  have hg : Function.Injective g := fun a b e => by
    rw [← hinj a, ← hinj b]
    exact congrArg (fderiv ℝ φ.symm (φ (0, 0))) (congrArg Subtype.val e)
  have := LinearMap.finrank_le_finrank_of_injective hg
  simp [hn] at this

/-- A space of infinite dimension is not a submanifold of itself with a model of finite
dimension. -/
theorem univ_not {r : WithTop ℕ∞} (hr : 1 ≤ r) (hX : ¬ FiniteDimensional ℝ X)
    [FiniteDimensional ℝ Y] : ¬ IsBanachSubmanifold r Y (univ : Set X) := by
  intro h
  obtain ⟨φ, V, hxs, hVc, ⟨e⟩, h1, h2, himg⟩ := h 0 (mem_univ _)
  have : FiniteDimensional ℝ V := e.toLinearEquiv.symm.finiteDimensional
  obtain ⟨hinj, -, htan⟩ := chart_derivative hr hVc.isClosed hxs h1 h2 himg (mem_univ _)
  have hmem : ∀ v, fderiv ℝ φ 0 v ∈ V := fun v =>
    htan (fun t => t • v) v (zero_smul ℝ v)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt)
      (Eventually.of_forall fun _ => mem_univ _)
  exact hX (FiniteDimensional.of_injective ((fderiv ℝ φ 0).toLinearMap.codRestrict V hmem)
    fun a b e => by
      rw [← hinj a, ← hinj b]
      exact congrArg (fderiv ℝ φ.symm (φ 0)) (congrArg Subtype.val e))

/-- The sequence space `ℓ²` has infinite dimension. -/
theorem ell2_infinite : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := by
  intro h
  let coe : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f i => f i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hli : LinearIndependent ℝ (fun i : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ)) := by
    refine LinearIndependent.of_comp coe ?_
    convert Pi.linearIndependent_single_one ℕ ℝ using 1
    funext i j
    change (lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) : ∀ _ : ℕ, ℝ) j = _
    rw [lp.single_apply]
  have hinf : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- `ℓ²` is a submanifold of itself, and of no finite dimension. -/
theorem ell2 :
    IsBanachSubmanifold ω (lp (fun _ : ℕ => ℝ) 2) (univ : Set (lp (fun _ : ℕ => ℝ) 2)) ∧
      ¬ IsBanachSubmanifold 1 (EuclideanSpace ℝ (Fin 0))
        (univ : Set (lp (fun _ : ℕ => ℝ) 2)) :=
  ⟨univ_self ω, univ_not le_rfl ell2_infinite⟩

/-- A dense proper subspace is no submanifold, whatever the model: the models are closed. -/
theorem dense_subspace_not {r : WithTop ℕ∞} {W : Submodule ℝ X} (hd : Dense (W : Set X))
    (hW : W ≠ ⊤) : ¬ IsBanachSubmanifold r Y (W : Set X) := by
  intro h
  obtain ⟨φ, V, hxs, hVc, -, -, -, himg⟩ := h 0 W.zero_mem
  have hcl : φ '' φ.source ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem : y ∈ closure (φ.source ∩ (W : Set X)) :=
      hd.open_subset_closure_inter φ.open_source hy
    refine hVc.isClosed.closure_subset (closure_mono ?_
      (((φ.continuousAt hy).continuousWithinAt).mem_closure_image hmem))
    rintro _ hz
    exact (himg.subset hz).2
  have hsub : φ.source ⊆ W := by
    intro y hy
    obtain ⟨z, ⟨hz, hzW⟩, hzy⟩ := himg.symm.subset ⟨φ.map_source hy, hcl ⟨y, hy, rfl⟩⟩
    exact φ.injOn hz hy hzy ▸ hzW
  exact hW (W.eq_top_of_nonempty_interior' ⟨0, (φ.open_source.subset_interior_iff.2 hsub) hxs⟩)

/-! ### The class matters -/

/-- The derivative of `t ↦ t |t|`. -/
theorem hasDerivAt_mul_abs : ∀ a : ℝ, HasDerivAt (fun t : ℝ => t * |t|) (2 * |a|) a := by
  intro a
  rcases lt_trichotomy a 0 with ha | ha | ha
  · refine (((hasDerivAt_id a).mul (hasDerivAt_id a)).neg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [abs_of_neg ha]; simp; ring
    · filter_upwards [eventually_lt_nhds ha] with t ht
      simp [abs_of_neg ht]
  · subst ha
    rw [hasDerivAt_iff_tendsto_slope]
    have : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 (2 * |(0 : ℝ)|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    simp only [zero_mul, abs_zero, sub_zero]
    field_simp [mem_compl_singleton_iff.1 ht]
  · refine (((hasDerivAt_id a).mul (hasDerivAt_id a)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [abs_of_pos ha]; simp; ring
    · filter_upwards [eventually_gt_nhds ha] with t ht
      simp [abs_of_pos ht]

/-- `t ↦ t |t|` is of class `C¹`. -/
theorem contDiff_one_mul_abs : ContDiff ℝ 1 (fun t : ℝ => t * |t|) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun a => (hasDerivAt_mul_abs a).differentiableAt, ?_⟩
  have : deriv (fun t : ℝ => t * |t|) = fun a => 2 * |a| :=
    funext fun a => (hasDerivAt_mul_abs a).deriv
  rw [this]
  fun_prop

/-- The graph of `t ↦ t |t|` is a `C¹` curve and no `C²` curve. -/
theorem class_one_not_two :
    IsBanachSubmanifold 1 ℝ {p : ℝ × ℝ | p.2 = p.1 * |p.1|} ∧
      ¬ IsBanachSubmanifold 2 ℝ {p : ℝ × ℝ | p.2 = p.1 * |p.1|} := by
  refine ⟨graph 1 contDiff_one_mul_abs, fun h => ?_⟩
  obtain ⟨φ, V, hxs, -, ⟨e⟩, h1, h2, himg⟩ := h (0, 0) (by simp)
  have hn : finrank ℝ V = 1 := e.toLinearEquiv.finrank_eq.trans (finrank_self ℝ)
  obtain ⟨-, hright, -⟩ :=
    chart_derivative one_le_two V.closed_of_finiteDimensional hxs h1 h2 himg (by simp)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ V := by
    by_contra! hall
    have : V = ⊤ := eq_top_iff.2 fun x _ => hall x
    subst this
    simp at hn
  obtain ⟨f₀, hfw, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  let f : ℝ × ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f₀
  have hf0 : ∀ y ∈ V, f y = 0 := fun y hy => by
    have : f₀ y ∈ V.map f₀ := ⟨y, hy, rfl⟩
    simpa [hfV, f] using this
  let ψ : ℝ × ℝ → ℝ := f ∘ φ
  have hψ : ContDiffOn ℝ 2 ψ φ.source := f.contDiff.comp_contDiffOn h1
  have hne : fderiv ℝ ψ (0, 0) ≠ 0 := by
    have hd : DifferentiableAt ℝ φ (0, 0) :=
      (h1.differentiableOn (by norm_num)).differentiableAt (φ.open_source.mem_nhds hxs)
    rw [show fderiv ℝ ψ (0, 0) = f.comp (fderiv ℝ φ (0, 0)) from
      (f.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
    intro h0
    have := DFunLike.congr_fun h0 (fderiv ℝ φ.symm (φ (0, 0)) w)
    simp [hright, f] at this
    exact hfw this
  let γ : ℝ → ℝ × ℝ := fun t => (t, t * |t|)
  have hγ : ∀ a, HasDerivAt γ (1, 2 * |a|) a := fun a =>
    (hasDerivAt_id a).prodMk (hasDerivAt_mul_abs a)
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = (0, 0) := by simp [γ]
  have hsrc : γ ⁻¹' φ.source ∈ 𝓝 (0 : ℝ) :=
    hγc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (by rwa [hγ0]))
  obtain ⟨O, hOs, hOo, hO0⟩ := mem_nhds_iff.1 hsrc
  have hzero : ∀ a ∈ O, fderiv ℝ ψ (γ a) (1, 0) + 2 * |a| * fderiv ℝ ψ (γ a) (0, 1) = 0 := by
    intro a ha
    have hd : DifferentiableAt ℝ ψ (γ a) :=
      (hψ.differentiableOn (by norm_num)).differentiableAt (φ.open_source.mem_nhds (hOs ha))
    have hl := hd.hasFDerivAt.comp_hasDerivAt a (hγ a)
    have hz : HasDerivAt (ψ ∘ γ) 0 a := by
      refine (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hOo.mem_nhds ha] with t ht
      have : φ (γ t) ∈ φ.target ∩ (V : Set (ℝ × ℝ)) := himg ▸ ⟨γ t, ⟨hOs ht, rfl⟩, rfl⟩
      exact hf0 _ this.2
    have he := hl.unique hz
    have : ((1 : ℝ), 2 * |a|) = ((1 : ℝ), (0 : ℝ)) + (2 * |a|) • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul] at he
    simpa using he
  have hD : DifferentiableAt ℝ (fderiv ℝ ψ) (γ 0) := by
    rw [hγ0]
    exact ((hψ.contDiffAt (φ.open_source.mem_nhds hxs)).fderiv_right (m := 1) (by norm_num)
      ).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (fun a => fderiv ℝ ψ (γ a) (1, 0)) 0 :=
    (hD.comp (0 : ℝ) (hγ 0).differentiableAt).clm_apply (differentiableAt_const _)
  have hhc : ContinuousAt (fun a => fderiv ℝ ψ (γ a) (0, 1)) 0 :=
    ((hD.comp (0 : ℝ) (hγ 0).differentiableAt).clm_apply (differentiableAt_const _)).continuousAt
  have hg0 : fderiv ℝ ψ (γ 0) (1, 0) = 0 := by simpa using hzero 0 hO0
  have hs := hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt
  set d := deriv (fun a => fderiv ℝ ψ (γ a) (1, 0)) 0
  set b := fderiv ℝ ψ (γ 0) (0, 1) with hb
  have hr : d = -2 * b := by
    refine tendsto_nhds_unique (hs.mono_left (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht) :
      𝓝[Ioi (0 : ℝ)] 0 ≤ _)) ?_
    refine ((hhc.tendsto.const_mul (-2 : ℝ)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hOo.mem_nhds hO0)] with t ht htO
    have := hzero t htO
    rw [abs_of_pos (mem_Ioi.1 ht)] at this
    rw [slope_def_field, hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt (mem_Ioi.1 ht))]
    linarith
  have hl : d = 2 * b := by
    refine tendsto_nhds_unique (hs.mono_left (nhdsWithin_mono _ (fun _ ht => ne_of_lt ht) :
      𝓝[Iio (0 : ℝ)] 0 ≤ _)) ?_
    refine ((hhc.tendsto.const_mul (2 : ℝ)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hOo.mem_nhds hO0)] with t ht htO
    have := hzero t htO
    rw [abs_of_neg (mem_Iio.1 ht)] at this
    rw [slope_def_field, hg0, sub_zero, sub_zero, eq_div_iff (ne_of_lt (mem_Iio.1 ht))]
    linarith
  have hb0 : b = 0 := by linarith
  apply hne
  ext
  · simpa [← hγ0] using hg0
  · simpa [← hγ0, hb] using hb0

/-! ### Comparison with charts of the maximal atlas -/

/-- In finite dimension these are the submanifolds of codimension `dim X - n` given by charts of
the maximal `C^r` atlas. -/
theorem iff_isSubmanifoldAt [FiniteDimensional ℝ X] {r : WithTop ℕ∞} {n d : ℕ} {S : Set X}
    (hd : n + d = finrank ℝ X) :
    IsBanachSubmanifold r (EuclideanSpace ℝ (Fin n)) S ↔
      ∀ x ∈ S, IsSubmanifoldAt ℝ X r d S x := by
  have hatlas : ∀ e : OpenPartialHomeomorph X X,
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) r X ↔
        ContDiffOn ℝ r e e.source ∧ ContDiffOn ℝ r e.symm e.target := by
    intro e
    simp [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff, contDiffGroupoid,
      mem_groupoid_of_pregroupoid, contDiffPregroupoid, and_comm]
  have hrank : ∀ V : Submodule ℝ X, finrank ℝ V = n ↔ Module.rank ℝ (X ⧸ V) = d := by
    intro V
    have := V.finrank_quotient_add_finrank
    rw [← finrank_eq_rank, Nat.cast_inj]
    omega
  rw [euclidean_iff]
  constructor
  · intro h x hx
    obtain ⟨φ, V, hxs, hV, hn, h1, h2, himg⟩ := h x hx
    exact ⟨φ, (hatlas φ).2 ⟨h1, h2⟩, hxs, V, (hrank V).1 hn, himg⟩
  · intro h x hx
    obtain ⟨φ, hφ, hxs, V, hV, himg⟩ := h x hx
    exact ⟨φ, V, hxs, inferInstance, (hrank V).2 hV, ((hatlas φ).1 hφ).1, ((hatlas φ).1 hφ).2,
      himg⟩

end FloerAnalysis.BanachSubmanifoldTests

end
