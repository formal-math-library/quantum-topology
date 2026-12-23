/-
First properties of systems of arcs and closed curves.
-/
import Canon.Clasper.CurveSystem
import Canon.Lemmas.Clasper.Link
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Systems of arcs and closed curves: first properties

The relation `Clasper.SameParam` is an equivalence relation, the curve system of a link is an
injective proper immersion of the parameter space modulo this relation, and conversely such a
curve system is the curve system of exactly one link.  Homotopy of curve systems is reflexive,
symmetric and transitive, and equivalent links have homotopic curve systems.

The last two sections contain facts used for examples: positively oriented frames under
reversal of the orientation and under exchange of the two branches, the drift of a family of
curve systems run backwards, closed links in a summand of a disjoint union of two manifolds
(`Clasper.linkInl`, `Clasper.linkInr`), and a criterion for two curve systems in a disjoint union
not to be homotopic.
-/

open scoped Manifold ContDiff
open Set Module

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c k : ℕ}
  {P : Fin a × Bool → M}

/-! ### Parameters standing for the same point -/

/-- Two parameters of arcs stand for the same point only if they are equal. -/
theorem sameParam_inl_inl {p q : Fin a × Icc (0 : ℝ) 1} :
    SameParam (Sum.inl p : CurveParam a c) (Sum.inl q) ↔ p = q := by
  simp [SameParam]

/-- Two parameters of circles stand for the same point exactly when they lie on the same circle
and differ by a multiple of `2π`. -/
theorem sameParam_inr_inr {p q : Fin c × ℝ} :
    SameParam (Sum.inr p : CurveParam a c) (Sum.inr q) ↔
      p.1 = q.1 ∧ ∃ n : ℤ, p.2 - q.2 = n * (2 * Real.pi) := by
  simp [SameParam]

/-- A parameter of an arc and a parameter of a circle never stand for the same point. -/
theorem not_sameParam_inl_inr {p : Fin a × Icc (0 : ℝ) 1} {q : Fin c × ℝ} :
    ¬ SameParam (Sum.inl p : CurveParam a c) (Sum.inr q) := by
  simp [SameParam]

/-- A parameter of a circle and a parameter of an arc never stand for the same point. -/
theorem not_sameParam_inr_inl {p : Fin c × ℝ} {q : Fin a × Icc (0 : ℝ) 1} :
    ¬ SameParam (Sum.inr p : CurveParam a c) (Sum.inl q) := by
  simp [SameParam]

/-- Every parameter stands for the same point as itself. -/
theorem SameParam.refl (x : CurveParam a c) : SameParam x x := by
  rcases x with p | p
  · exact sameParam_inl_inl.2 rfl
  · exact sameParam_inr_inr.2 ⟨rfl, 0, by simp⟩

/-- Standing for the same point is a symmetric relation. -/
theorem SameParam.symm {x y : CurveParam a c} (h : SameParam x y) : SameParam y x := by
  rcases x with p | p <;> rcases y with q | q
  · exact sameParam_inl_inl.2 (sameParam_inl_inl.1 h).symm
  · exact absurd h not_sameParam_inl_inr
  · exact absurd h not_sameParam_inr_inl
  · obtain ⟨h1, n, hn⟩ := sameParam_inr_inr.1 h
    refine sameParam_inr_inr.2 ⟨h1.symm, -n, ?_⟩
    push_cast
    linarith

/-- Standing for the same point is a transitive relation. -/
theorem SameParam.trans {x y z : CurveParam a c} (h : SameParam x y) (h' : SameParam y z) :
    SameParam x z := by
  rcases x with p | p <;> rcases y with q | q <;> rcases z with r | r
  · exact sameParam_inl_inl.2 ((sameParam_inl_inl.1 h).trans (sameParam_inl_inl.1 h'))
  · exact absurd h' not_sameParam_inl_inr
  · exact absurd h not_sameParam_inl_inr
  · exact absurd h not_sameParam_inl_inr
  · exact absurd h not_sameParam_inr_inl
  · exact absurd h not_sameParam_inr_inl
  · exact absurd h' not_sameParam_inr_inl
  · obtain ⟨h1, n, hn⟩ := sameParam_inr_inr.1 h
    obtain ⟨h2, m, hm⟩ := sameParam_inr_inr.1 h'
    refine sameParam_inr_inr.2 ⟨h1.trans h2, n + m, ?_⟩
    push_cast
    linarith

/-- A parameter of a circle and the parameter one period later stand for the same point. -/
theorem sameParam_add_two_pi (j : Fin c) (s : ℝ) :
    SameParam (Sum.inr (j, s + 2 * Real.pi) : CurveParam a c) (Sum.inr (j, s)) :=
  sameParam_inr_inr.2 ⟨rfl, 1, by simp⟩

/-! ### Velocities -/

/-- The velocity of a curve system at a parameter of an arc is the derivative of that arc. -/
theorem velocity_inl (S : CurveParam a c → M) (p : Fin a × Icc (0 : ℝ) 1) :
    velocity I S (Sum.inl p) = mfderiv (𝓡∂ 1) I (fun t => S (Sum.inl (p.1, t))) p.2 1 := rfl

/-- The velocity of a curve system at a parameter of a circle is the derivative of that circle. -/
theorem velocity_inr (S : CurveParam a c → M) (p : Fin c × ℝ) :
    velocity I S (Sum.inr p) = mfderiv 𝓘(ℝ, ℝ) I (fun s => S (Sum.inr (p.1, s))) p.2 (1 : ℝ) :=
  rfl

/-- The unit tangent vector of the interval is not zero. -/
theorem one_tangentSpace_Icc_ne_zero (t : Icc (0 : ℝ) 1) : (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := by
  intro h0
  have h := mfderiv_subtypeVal_Icc_one t
  rw [h0, map_zero] at h
  exact zero_ne_one (α := ℝ) h

/-- A linear map on the tangent line of the interval that kills the unit vector is zero. -/
theorem mfderiv_Icc_eq_zero_of_apply_one {f : Icc (0 : ℝ) 1 → M} {t : Icc (0 : ℝ) 1}
    (h : mfderiv (𝓡∂ 1) I f t 1 = 0) : mfderiv (𝓡∂ 1) I f t = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hfin : finrank ℝ (TangentSpace (𝓡∂ 1) t) = 1 := by
    change finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one hfin (one_tangentSpace_Icc_ne_zero t) v
  rw [map_smul, h, smul_zero]
  rfl

/-- A linear map on the real line that kills `1` is zero. -/
theorem mfderiv_real_eq_zero_of_apply_one {f : ℝ → M} {t : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) I f t (1 : ℝ) = 0) : mfderiv 𝓘(ℝ, ℝ) I f t = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hfin : finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) t) = 1 := by
    change finrank ℝ ℝ = 1
    simp
  have h1 : (1 : TangentSpace 𝓘(ℝ, ℝ) t) ≠ 0 := one_ne_zero (α := ℝ)
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one hfin h1 v
  have key : mfderiv 𝓘(ℝ, ℝ) I f t (r • (1 : TangentSpace 𝓘(ℝ, ℝ) t)) =
      r • mfderiv 𝓘(ℝ, ℝ) I f t (1 : TangentSpace 𝓘(ℝ, ℝ) t) := map_smul _ _ _
  have h' : mfderiv 𝓘(ℝ, ℝ) I f t (1 : TangentSpace 𝓘(ℝ, ℝ) t) = 0 := h
  rw [key, h', smul_zero]
  rfl

namespace Link

/-- The curve system of a link at a parameter of an arc is the point of the arc. -/
@[simp] theorem curves_inl (γ : Link I M P c) (p : Fin a × Icc (0 : ℝ) 1) :
    γ.curves (Sum.inl p) = γ.arc p.1 p.2 := rfl

/-- The curve system of a link at a parameter of a circle is the point of the circle. -/
@[simp] theorem curves_inr (γ : Link I M P c) (p : Fin c × ℝ) :
    γ.curves (Sum.inr p) = γ.toFun p.1 p.2 := rfl

/-- Two parameters have the same image under a link exactly when they stand for the same
point. -/
theorem curves_eq_iff (γ : Link I M P c) {x y : CurveParam a c} :
    γ.curves x = γ.curves y ↔ SameParam x y := by
  rcases x with p | p <;> rcases y with q | q
  · rw [sameParam_inl_inl, curves_inl, curves_inl]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := γ.arc_injective h
      exact Prod.ext h1 h2
    · rintro rfl
      rfl
  · rw [curves_inl, curves_inr]
    exact ⟨fun h => absurd h (γ.arc_ne_circle _ _ _ _), fun h => absurd h not_sameParam_inl_inr⟩
  · rw [curves_inl, curves_inr]
    exact ⟨fun h => absurd h.symm (γ.arc_ne_circle _ _ _ _),
      fun h => absurd h not_sameParam_inr_inl⟩
  · rw [sameParam_inr_inr, curves_inr, curves_inr]
    constructor
    · intro h
      exact γ.toLink.injective h
    · rintro ⟨h1, n, hn⟩
      obtain ⟨j, s⟩ := p
      obtain ⟨j', s'⟩ := q
      simp only at h1 hn
      subst h1
      have hs : s = s' + n * (2 * Real.pi) := by linarith
      rw [hs]
      exact (γ.toLink.periodic j).int_mul n s'

/-- A link is determined by its curve system. -/
theorem curves_injective : Function.Injective (curves : Link I M P c → CurveParam a c → M) := by
  intro γ γ' h
  refine Link.ext (fun i t => ?_) (fun j s => ?_)
  · exact congrFun h (Sum.inl (i, t))
  · exact congrFun h (Sum.inr (j, s))

/-- The velocity of a link vanishes nowhere. -/
theorem velocity_curves_ne_zero (γ : Link I M P c) (x : CurveParam a c) :
    velocity I γ.curves x ≠ 0 := by
  rcases x with p | p
  · intro h
    exact γ.arc_mfderiv_ne_zero p.1 p.2 (mfderiv_Icc_eq_zero_of_apply_one h)
  · intro h
    exact γ.toLink.mfderiv_ne_zero p.1 p.2 (mfderiv_real_eq_zero_of_apply_one h)

/-- A link sits properly in the manifold. -/
theorem isProper_curves (γ : Link I M P c) : IsProper I γ.curves :=
  ⟨fun i t => γ.arc_mem_boundary_iff i t, fun i t ht => γ.arc_transverse' i t ht,
    fun j s => γ.circle_mem_interior j s⟩

/-- A smooth curve system with nowhere vanishing velocity that sits properly in the manifold,
identifies two parameters only when they stand for the same point, and whose arcs have the end
points of the pattern `P` is the curve system of a link of that pattern. -/
theorem exists_curves_eq [IsManifold I ∞ M] [T2Space M] {S : CurveParam a c → M}
    (harc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => S (Sum.inl (i, t)))
    (hcirc : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => S (Sum.inr (j, s)))
    (hvel : ∀ x, velocity I S x ≠ 0) (hproper : IsProper I S)
    (hinj : ∀ x y, S x = S y ↔ SameParam x y)
    (hP : ∀ i : Fin a, S (Sum.inl (i, 0)) = P (i, false) ∧ S (Sum.inl (i, 1)) = P (i, true)) :
    ∃ γ : Link I M P c, γ.curves = S := by
  refine ⟨{ toFun := fun j s => S (Sum.inr (j, s))
            contMDiff' := hcirc
            periodic' := fun j s => (hinj _ _).2 (sameParam_add_two_pi j s)
            mfderiv_ne_zero' := fun j s h => hvel (Sum.inr (j, s)) (by
              rw [velocity_inr]
              exact congrArg (fun L => L (1 : ℝ)) h)
            injective' := fun i j s t h => sameParam_inr_inr.1 ((hinj _ _).1 h)
            arc := fun i t => S (Sum.inl (i, t))
            arc_zero' := fun i => (hP i).1
            arc_one' := fun i => (hP i).2
            arc_contMDiff' := harc
            arc_mfderiv_ne_zero' := fun i t h => hvel (Sum.inl (i, t)) (by
              rw [velocity_inl]
              exact congrArg (fun L => L 1) h)
            arc_injective' := fun i i' t t' h => by
              have := sameParam_inl_inl.1 ((hinj _ _).1 h)
              exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
            arc_ne_circle' := fun i t j s h => not_sameParam_inl_inr ((hinj _ _).1 h)
            arc_mem_boundary_iff' := hproper.1
            arc_transverse' := hproper.2.1
            circle_mem_interior' := hproper.2.2 }, ?_⟩
  funext x
  rcases x with p | p <;> rfl

end Link

/-! ### Continuity on the parameter space -/

/-- A map on the product of a space with the parameter space of curve systems is continuous as
soon as it is continuous on each arc and on each circle. -/
theorem continuous_prod_curveParam {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × CurveParam a c → Y}
    (harc : ∀ i : Fin a, Continuous fun p : X × Icc (0 : ℝ) 1 => f (p.1, Sum.inl (i, p.2)))
    (hcirc : ∀ j : Fin c, Continuous fun p : X × ℝ => f (p.1, Sum.inr (j, p.2))) :
    Continuous f := by
  rw [← (Homeomorph.prodSumDistrib (X := X) (Y := Fin a × Icc (0 : ℝ) 1)
    (Z := Fin c × ℝ)).symm.comp_continuous_iff']
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · have h1 : Continuous fun q : Fin a × (X × Icc (0 : ℝ) 1) => f (q.2.1, Sum.inl (q.1, q.2.2)) :=
      continuous_prod_of_discrete_left.2 harc
    have h2 : Continuous fun p : X × (Fin a × Icc (0 : ℝ) 1) => (p.2.1, (p.1, p.2.2)) := by
      fun_prop
    have h3 : (f ∘ (Homeomorph.prodSumDistrib (X := X) (Y := Fin a × Icc (0 : ℝ) 1)
        (Z := Fin c × ℝ)).symm) ∘ Sum.inl =
        (fun q : Fin a × (X × Icc (0 : ℝ) 1) => f (q.2.1, Sum.inl (q.1, q.2.2))) ∘
          fun p : X × (Fin a × Icc (0 : ℝ) 1) => (p.2.1, (p.1, p.2.2)) := by
      funext p
      rfl
    rw [h3]
    exact h1.comp h2
  · have h1 : Continuous fun q : Fin c × (X × ℝ) => f (q.2.1, Sum.inr (q.1, q.2.2)) :=
      continuous_prod_of_discrete_left.2 hcirc
    have h2 : Continuous fun p : X × (Fin c × ℝ) => (p.2.1, (p.1, p.2.2)) := by
      fun_prop
    have h3 : (f ∘ (Homeomorph.prodSumDistrib (X := X) (Y := Fin a × Icc (0 : ℝ) 1)
        (Z := Fin c × ℝ)).symm) ∘ Sum.inr =
        (fun q : Fin c × (X × ℝ) => f (q.2.1, Sum.inr (q.1, q.2.2))) ∘
          fun p : X × (Fin c × ℝ) => (p.2.1, (p.1, p.2.2)) := by
      funext p
      rfl
    rw [h3]
    exact h1.comp h2

/-- A map on the parameter space of curve systems is continuous as soon as it is continuous on
each arc and on each circle. -/
theorem continuous_curveParam {Y : Type*} [TopologicalSpace Y] {f : CurveParam a c → Y}
    (harc : ∀ i : Fin a, Continuous fun t : Icc (0 : ℝ) 1 => f (Sum.inl (i, t)))
    (hcirc : ∀ j : Fin c, Continuous fun s : ℝ => f (Sum.inr (j, s))) : Continuous f :=
  continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 harc,
    continuous_prod_of_discrete_left.2 hcirc⟩

/-- The curve system of a link is continuous. -/
theorem Link.continuous_curves (γ : Link I M P c) : Continuous γ.curves :=
  continuous_curveParam (fun i => γ.continuous_arc i) (fun j => (γ.toLink.contMDiff j).continuous)

/-! ### Homotopy of curve systems -/

namespace CurveHomotopic

variable {S S' S'' : CurveParam a c → M}

/-- A continuous curve system that takes the same value on parameters standing for the same
point is homotopic to itself. -/
theorem refl (hS : Continuous S) (hsame : ∀ x y, SameParam x y → S x = S y) :
    CurveHomotopic S S :=
  ⟨fun _ => S, hS.comp continuous_snd, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => hsame⟩

/-- The first of two homotopic curve systems is continuous. -/
theorem continuous_left (h : CurveHomotopic S S') : Continuous S := by
  obtain ⟨h, hc, h0, -, -, -⟩ := h
  rw [← h0]
  exact hc.comp (Continuous.prodMk_right (0 : ℝ))

/-- The second of two homotopic curve systems is continuous. -/
theorem continuous_right (h : CurveHomotopic S S') : Continuous S' := by
  obtain ⟨h, hc, -, h1, -, -⟩ := h
  rw [← h1]
  exact hc.comp (Continuous.prodMk_right (1 : ℝ))

/-- Homotopic curve systems have the same initial points of arcs. -/
theorem apply_inl_zero (h : CurveHomotopic S S') (i : Fin a) :
    S' (Sum.inl (i, 0)) = S (Sum.inl (i, 0)) := by
  obtain ⟨h, -, -, h1, he, -⟩ := h
  rw [← h1]
  exact (he 1 i).1

/-- Homotopic curve systems have the same final points of arcs. -/
theorem apply_inl_one (h : CurveHomotopic S S') (i : Fin a) :
    S' (Sum.inl (i, 1)) = S (Sum.inl (i, 1)) := by
  obtain ⟨h, -, -, h1, he, -⟩ := h
  rw [← h1]
  exact (he 1 i).2

/-- Homotopy of curve systems is symmetric. -/
theorem symm (h : CurveHomotopic S S') : CurveHomotopic S' S := by
  have e0 := h.apply_inl_zero
  have e1 := h.apply_inl_one
  obtain ⟨h, hc, h0, h1, he, hs⟩ := h
  refine ⟨fun s => h (1 - s), ?_, ?_, ?_, fun s i => ?_, fun s => hs (1 - s)⟩
  · have : Continuous fun p : ℝ × CurveParam a c => ((1 : ℝ) - p.1, p.2) := by fun_prop
    exact hc.comp this
  · simp only [sub_zero]
    exact h1
  · simp only [sub_self]
    exact h0
  · rw [e0 i, e1 i]
    exact he (1 - s) i

/-- Homotopy of curve systems is transitive. -/
theorem trans (h : CurveHomotopic S S') (h' : CurveHomotopic S' S'') : CurveHomotopic S S'' := by
  have e0 := h.apply_inl_zero
  have e1 := h.apply_inl_one
  obtain ⟨h, hc, h0, h1, he, hs⟩ := h
  obtain ⟨h', hc', h0', h1', he', hs'⟩ := h'
  refine ⟨fun s => if s ≤ 1 / 2 then h (2 * s) else h' (2 * s - 1), ?_, ?_, ?_, fun s i => ?_,
    fun s x y hxy => ?_⟩
  · have hA : Continuous fun p : ℝ × CurveParam a c => h (2 * p.1) p.2 := by
      have : Continuous fun p : ℝ × CurveParam a c => ((2 : ℝ) * p.1, p.2) := by fun_prop
      exact hc.comp this
    have hB : Continuous fun p : ℝ × CurveParam a c => h' (2 * p.1 - 1) p.2 := by
      have : Continuous fun p : ℝ × CurveParam a c => ((2 : ℝ) * p.1 - 1, p.2) := by fun_prop
      exact hc'.comp this
    have hmain : Continuous fun p : ℝ × CurveParam a c =>
        if p.1 ≤ 1 / 2 then h (2 * p.1) p.2 else h' (2 * p.1 - 1) p.2 := by
      refine Continuous.if_le hA hB continuous_fst continuous_const fun p hp => ?_
      have e2 : (2 : ℝ) * p.1 = 1 := by rw [hp]; norm_num
      have e3 : (2 : ℝ) * p.1 - 1 = 0 := by rw [e2]; norm_num
      change h (2 * p.1) p.2 = h' (2 * p.1 - 1) p.2
      rw [e3, e2, h1, h0']
    refine hmain.congr fun p => ?_
    by_cases hp : p.1 ≤ 1 / 2
    · simp only [hp, if_true]
    · simp only [hp, if_false]
  · have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [this, if_true, mul_zero]
    exact h0
  · have : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [this, if_false]
    have e : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [e]
    exact h1'
  · by_cases hp : s ≤ 1 / 2
    · simp only [hp, if_true]
      exact he _ i
    · simp only [hp, if_false]
      rw [← e0 i, ← e1 i]
      exact he' _ i
  · by_cases hp : s ≤ 1 / 2
    · simp only [hp, if_true]
      exact hs _ x y hxy
    · simp only [hp, if_false]
      exact hs' _ x y hxy

end CurveHomotopic

/-- In a continuous family of curve systems over `ℝ^k` whose members take the same value on
parameters standing for the same point and have the end points of the member at `0`, every
member is homotopic to the member at `0`. -/
theorem curveHomotopic_of_family {F : (Fin k → ℝ) → CurveParam a c → M}
    (hF : Continuous fun p : (Fin k → ℝ) × CurveParam a c => F p.1 p.2)
    (hends : ∀ (u : Fin k → ℝ) (i : Fin a), F u (Sum.inl (i, 0)) = F 0 (Sum.inl (i, 0)) ∧
      F u (Sum.inl (i, 1)) = F 0 (Sum.inl (i, 1)))
    (hsame : ∀ (u : Fin k → ℝ) (x y : CurveParam a c), SameParam x y → F u x = F u y)
    (u : Fin k → ℝ) : CurveHomotopic (F 0) (F u) := by
  refine ⟨fun s => F (s • u), ?_, ?_, ?_, fun s i => hends _ i, fun s => hsame _⟩
  · have : Continuous fun p : ℝ × CurveParam a c => (p.1 • u, p.2) := by fun_prop
    exact hF.comp this
  · simp only [zero_smul]
  · simp only [one_smul]

/-! ### Faces of a family -/

/-- Appending a fixed last coordinate is a smooth map `ℝ^k → ℝ^(k+1)`. -/
theorem contDiff_snoc (s : ℝ) :
    ContDiff ℝ ∞ fun u : Fin k → ℝ => (Fin.snoc (α := fun _ => ℝ) u s : Fin (k + 1) → ℝ) := by
  rw [contDiff_pi]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact contDiff_const
  · simp only [Fin.snoc_castSucc]
    exact contDiff_apply ℝ ℝ j

/-- The drift of the face of a family on which the last coordinate has a fixed value is the
drift of the family. -/
theorem drift_snoc (F : (Fin (k + 1) → ℝ) → CurveParam a c → M) (s : ℝ) (u : Fin k → ℝ)
    (l : Fin k) (x : CurveParam a c) :
    drift I (fun u : Fin k → ℝ => F (Fin.snoc (α := fun _ => ℝ) u s)) u l x =
      drift I F (Fin.snoc (α := fun _ => ℝ) u s) l.castSucc x := by
  have h : (fun t : ℝ => F (Fin.snoc (α := fun _ => ℝ) (Function.update u l t) s) x) =
      fun t : ℝ => F (Function.update (Fin.snoc (α := fun _ => ℝ) u s) l.castSucc t) x := by
    funext t
    rw [Fin.snoc_update]
  have h2 : (Fin.snoc (α := fun _ => ℝ) u s : Fin (k + 1) → ℝ) l.castSucc = u l :=
    Fin.snoc_castSucc (α := fun _ => ℝ) s u l
  simp only [drift]
  rw [h, h2]
  rfl

namespace Link

/-- The curve system of a link takes the same value on parameters standing for the same
point. -/
theorem curves_eq_of_sameParam (γ : Link I M P c) {x y : CurveParam a c} (h : SameParam x y) :
    γ.curves x = γ.curves y := γ.curves_eq_iff.2 h

/-- A link is homotopic to its image under the diffeomorphism at time `1` of an ambient isotopy
that fixes its end points. -/
theorem curveHomotopic_comp_isotopy (γ : Link I M P c) {ψ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) (hfix : ∀ t e, ψ t (γ.endPoint e) = γ.endPoint e) :
    CurveHomotopic γ.curves (fun x => ψ 1 (γ.curves x)) := by
  refine ⟨fun s x => ψ s (γ.curves x), ?_, ?_, rfl, fun s i => ⟨?_, ?_⟩, fun s x y hxy => ?_⟩
  · have : Continuous fun p : ℝ × CurveParam a c => (p.1, γ.curves p.2) :=
      continuous_fst.prodMk (γ.continuous_curves.comp continuous_snd)
    exact hψ.continuous.comp this
  · funext x
    change ψ 0 (γ.curves x) = γ.curves x
    rw [h0]
    rfl
  · exact hfix s (i, false)
  · exact hfix s (i, true)
  · change ψ s (γ.curves x) = ψ s (γ.curves y)
    rw [γ.curves_eq_of_sameParam hxy]

/-- A link is homotopic to a reparametrisation of itself by orientation preserving changes of
parameter. -/
theorem curveHomotopic_reparam (γ : Link I M P c) {g : M → M} (hg : Continuous g)
    {φ : Fin a → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφc : ∀ i, Continuous (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) (hφ1 : ∀ i, φ i 1 = 1)
    {χ : Fin c → ℝ → ℝ} (hχc : ∀ j, Continuous (χ j))
    (hχ : ∀ j s, χ j (s + 2 * Real.pi) = χ j s + 2 * Real.pi) :
    CurveHomotopic (fun x => g (γ.curves x))
      (Sum.elim (fun p => g (γ.arc p.1 (φ p.1 p.2))) (fun p => g (γ.toFun p.1 (χ p.1 p.2)))) := by
  -- the clamped time
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl : Continuous cl := by fun_prop
  have hcl0 : ∀ s, 0 ≤ cl s := fun s => le_max_left _ _
  have hcl1 : ∀ s, cl s ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
  have hmem : ∀ (s : ℝ) (i : Fin a) (t : Icc (0 : ℝ) 1),
      (1 - cl s) * (t : ℝ) + cl s * (φ i t : ℝ) ∈ Icc (0 : ℝ) 1 := by
    intro s i t
    have h1 := t.2.1
    have h2 := t.2.2
    have h3 := (φ i t).2.1
    have h4 := (φ i t).2.2
    have h5 := hcl0 s
    have h6 := hcl1 s
    constructor
    · have : 0 ≤ (1 - cl s) * (t : ℝ) := mul_nonneg (by linarith) h1
      have : 0 ≤ cl s * (φ i t : ℝ) := mul_nonneg h5 h3
      linarith
    · have : (1 - cl s) * (t : ℝ) ≤ (1 - cl s) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have : cl s * (φ i t : ℝ) ≤ cl s * 1 := mul_le_mul_of_nonneg_left h4 h5
      linarith
  refine ⟨fun s => Sum.elim
    (fun p => g (γ.arc p.1 ⟨(1 - cl s) * (p.2 : ℝ) + cl s * (φ p.1 p.2 : ℝ), hmem s p.1 p.2⟩))
    (fun p => g (γ.toFun p.1 ((1 - s) * p.2 + s * χ p.1 p.2))), ?_, ?_, ?_, fun s i => ⟨?_, ?_⟩,
    fun s x y hxy => ?_⟩
  · refine continuous_prod_curveParam (fun i => ?_) (fun j => ?_)
    · simp only [Sum.elim_inl]
      refine hg.comp ((γ.continuous_arc i).comp (Continuous.subtype_mk ?_ _))
      have h1 : Continuous fun p : ℝ × Icc (0 : ℝ) 1 => ((p.2 : Icc (0 : ℝ) 1) : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      have h2 : Continuous fun p : ℝ × Icc (0 : ℝ) 1 => ((φ i p.2 : Icc (0 : ℝ) 1) : ℝ) :=
        continuous_subtype_val.comp ((hφc i).comp continuous_snd)
      have h3 : Continuous fun p : ℝ × Icc (0 : ℝ) 1 => cl p.1 := hcl.comp continuous_fst
      exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
    · simp only [Sum.elim_inr]
      refine hg.comp (((γ.toLink.contMDiff j).continuous).comp ?_)
      have h2 : Continuous fun p : ℝ × ℝ => χ j p.2 := (hχc j).comp continuous_snd
      exact ((continuous_const.sub continuous_fst).mul continuous_snd).add (continuous_fst.mul h2)
  · funext x
    have hc0 : cl 0 = 0 := by simp [cl]
    rcases x with p | p
    · simp only [Sum.elim_inl, curves_inl]
      congr 2
      apply Subtype.ext
      simp [hc0]
    · simp only [Sum.elim_inr, curves_inr]
      congr 2
      ring
  · funext x
    have hc1 : cl 1 = 1 := by simp [cl]
    rcases x with p | p
    · simp only [Sum.elim_inl]
      congr 2
      apply Subtype.ext
      simp [hc1]
    · simp only [Sum.elim_inr]
      congr 2
      ring
  · simp only [Sum.elim_inl, curves_inl]
    congr 2
    apply Subtype.ext
    simp [hφ0 i]
  · simp only [Sum.elim_inl, curves_inl]
    congr 2
    apply Subtype.ext
    simp only [hφ1 i]
    simp
  · rcases x with p | p <;> rcases y with q | q
    · rw [sameParam_inl_inl.1 hxy]
    · exact absurd hxy not_sameParam_inl_inr
    · exact absurd hxy not_sameParam_inr_inl
    · obtain ⟨h1, n, hn⟩ := sameParam_inr_inr.1 hxy
      obtain ⟨j, t⟩ := p
      obtain ⟨j', t'⟩ := q
      simp only at h1 hn
      subst h1
      simp only [Sum.elim_inr]
      congr 1
      have ht : t = t' + n * (2 * Real.pi) := by linarith
      have e : (1 - s) * t + s * χ j t = ((1 - s) * t' + s * χ j t') + n * (2 * Real.pi) := by
        rw [ht, Knot.Link.add_int_mul_two_pi_of_add_two_pi (hχ j)]
        ring
      rw [e]
      exact (γ.toLink.periodic j).int_mul n _

/-- Equivalent links are homotopic relative to the end points. -/
theorem Equivalent.curveHomotopic {γ γ' : Link I M P c} (h : γ.Equivalent γ') :
    CurveHomotopic γ.curves γ'.curves := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  choose φ hφ0 hφ using harc
  choose χ hχp hχ using hcirc
  have h1 := γ.curveHomotopic_comp_isotopy hsm h0
    (fun t e => by rw [Link.endPoint_eq]; exact hfix t e)
  have h2 := γ.curveHomotopic_reparam (g := ψ 1) (ψ 1).continuous
    (φ := fun i => φ i) (fun i => (φ i).continuous) hφ0
    (fun i => diffeomorph_Icc_apply_one (hφ0 i))
    (χ := fun j => χ j) (fun j => (χ j).continuous) hχp
  have h3 : (Sum.elim (fun p => ψ 1 (γ.arc p.1 (φ p.1 p.2)))
      (fun p => ψ 1 (γ.toFun p.1 (χ p.1 p.2))) : CurveParam a c → M) = γ'.curves := by
    funext x
    rcases x with p | p
    · simp only [Sum.elim_inl, curves_inl, hφ]
    · simp only [Sum.elim_inr, curves_inr, hχ]
  rw [h3] at h2
  exact h1.trans h2

end Link

/-! ### Frames and the orientation

The frame of an unfolding at a double point consists of the velocities of the two branches and
the velocity of their separation.  Reversing the third vector of a frame reverses the
orientation for which it is positive, exchanging the first two vectors does the same, and three
linearly independent vectors in dimension three are a positive frame for an orientation or for
the opposite one.  When all the parameters of a family of curve systems are reversed, the drift
of every point is reversed. -/

section Frames

variable [IsManifold I 1 M]

/-- Reversing the third vector of a positively oriented frame gives a positively oriented frame
for the opposite orientation. -/
theorem IsPositiveFrame.neg {o o' : Manifold.Orientation I M} {p : M} {v₀ v₁ w : E}
    (ho : o'.toFun p = -o.toFun p) (h : IsPositiveFrame o p ![v₀, v₁, w]) :
    IsPositiveFrame o' p ![v₀, v₁, -w] := by
  obtain ⟨h3, b, hb, hbo⟩ := h
  refine ⟨h3, b.unitsSMul (Function.update 1 (Fin.cast h3.symm 2) (-1)), fun i => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast h3.symm j := ⟨Fin.cast h3 i, by simp⟩
    rw [Basis.unitsSMul_apply, hb]
    fin_cases j
    · rw [Function.update_of_ne (by simp [Fin.ext_iff])]
      exact one_smul _ _
    · rw [Function.update_of_ne (by simp [Fin.ext_iff])]
      exact one_smul _ _
    · rw [show (Fin.cast h3.symm ⟨2, by norm_num⟩ : Fin (finrank ℝ E)) = Fin.cast h3.symm 2
        from rfl, Function.update_self]
      exact (Units.neg_smul _ _).trans (congrArg Neg.neg (one_smul _ _))
  · rw [Basis.orientation_neg_single, hbo, ho]

/-- Exchanging the first two vectors of a positively oriented frame and reversing the third
gives a positively oriented frame. -/
theorem IsPositiveFrame.swap {o : Manifold.Orientation I M} {p : M} {v₀ v₁ w : E}
    (h : IsPositiveFrame o p ![v₀, v₁, w]) : IsPositiveFrame o p ![v₁, v₀, -w] := by
  obtain ⟨h3, b, hb, hbo⟩ := h
  set σ : Equiv.Perm (Fin (finrank ℝ E)) :=
    Equiv.swap (Fin.cast h3.symm 0) (Fin.cast h3.symm 1) with hσ
  have h01 : (Fin.cast h3.symm 0 : Fin (finrank ℝ E)) ≠ Fin.cast h3.symm 1 := by
    simp [Fin.ext_iff]
  have hne : (b.reindex σ).orientation = -b.orientation := by
    refine (Basis.orientation_ne_iff_eq_neg b _).1 fun heq => ?_
    have hdet := (Basis.orientation_eq_iff_det_pos b (b.reindex σ)).1 heq.symm
    rw [Basis.coe_reindex, AlternatingMap.map_perm, Basis.det_self, hσ, Equiv.symm_swap,
      Equiv.Perm.sign_swap h01] at hdet
    norm_num at hdet
  refine ⟨h3, (b.reindex σ).unitsSMul (Function.update 1 (Fin.cast h3.symm 2) (-1)),
    fun i => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast h3.symm j := ⟨Fin.cast h3 i, by simp⟩
    rw [Basis.unitsSMul_apply, Basis.reindex_apply, hb]
    fin_cases j
    · rw [Function.update_of_ne (by simp [Fin.ext_iff])]
      have h0 : σ.symm (Fin.cast h3.symm 0) = Fin.cast h3.symm 1 := by
        rw [hσ, Equiv.symm_swap]
        exact Equiv.swap_apply_left _ _
      refine (one_smul _ _).trans ?_
      erw [h0]
      rfl
    · rw [Function.update_of_ne (by simp [Fin.ext_iff])]
      have h1 : σ.symm (Fin.cast h3.symm 1) = Fin.cast h3.symm 0 := by
        rw [hσ, Equiv.symm_swap]
        exact Equiv.swap_apply_right _ _
      refine (one_smul _ _).trans ?_
      erw [h1]
      rfl
    · have h2 : σ.symm (Fin.cast h3.symm 2) = Fin.cast h3.symm 2 := by
        rw [hσ, Equiv.symm_swap]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      rw [show (Fin.cast h3.symm ⟨2, by norm_num⟩ : Fin (finrank ℝ E)) = Fin.cast h3.symm 2
        from rfl, Function.update_self]
      refine (Units.neg_smul _ _).trans (congrArg Neg.neg ((one_smul _ _).trans ?_))
      erw [h2]
      rfl
  · rw [Basis.orientation_neg_single, hne]
    exact (neg_neg _).trans hbo

/-- Three linearly independent tangent vectors at a point of an oriented manifold of dimension
three form a positively oriented frame for the orientation or for the opposite one. -/
theorem isPositiveFrame_or_neg (o : Manifold.Orientation I M) (p : M) {v : Fin 3 → E}
    (h3 : finrank ℝ E = 3) (hv : LinearIndependent ℝ v) :
    IsPositiveFrame o p v ∨ IsPositiveFrame (-o) p v := by
  have hcard : Fintype.card (Fin 3) = finrank ℝ E := by rw [h3, Fintype.card_fin]
  let b₀ : Basis (Fin 3) ℝ E := basisOfLinearIndependentOfCardEqFinrank hv hcard
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p) := b₀.reindex (finCongr h3.symm)
  have hb : ∀ i, b i = v (Fin.cast h3 i) := by
    intro i
    show (b₀.reindex (finCongr h3.symm)) i = v (Fin.cast h3 i)
    rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  rcases b.orientation_eq_or_eq_neg (o.toFun p) with h | h
  · exact Or.inl ⟨h3, b, hb, h.symm⟩
  · refine Or.inr ⟨h3, b, hb, ?_⟩
    show b.orientation = -o.toFun p
    rw [h]
    exact (neg_neg b.orientation).symm

omit [IsManifold I 1 M] in
/-- The derivative of a curve in a manifold after reversal of its parameter. -/
theorem mfderiv_comp_neg_apply_one (g : ℝ → M) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => g (-s)) t (1 : ℝ) = -mfderiv 𝓘(ℝ, ℝ) I g (-t) (1 : ℝ) := by
  have hneg : ∀ s : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) s := fun s =>
    (differentiable_neg s).mdifferentiableAt
  by_cases hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g (-t)
  · have h' : mfderiv 𝓘(ℝ, ℝ) I (fun s => g (-s)) t =
        (mfderiv 𝓘(ℝ, ℝ) I g (-t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t) :=
      mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (f := fun s : ℝ => -s)
        (g := g) t hg (hneg t)
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t (1 : ℝ) = (-1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      have h2 : fderiv ℝ (fun s : ℝ => -s) t = -ContinuousLinearMap.id ℝ ℝ := by
        rw [fderiv_fun_neg, fderiv_fun_id]
      rw [h2]
      rfl
    rw [h']
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I g (-t)) h1).trans (map_neg _ _)
  · have hg' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => g (-s)) t := by
      intro h
      apply hg
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => g (-s)) (- -t) := by rwa [neg_neg]
      have := MDifferentiableAt.comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
        (f := fun s : ℝ => -s) (g := fun s => g (-s)) (-t) h2 (hneg (-t))
      have h3 : ((fun s => g (-s)) ∘ fun s : ℝ => -s) = g := by
        funext s
        simp
      rwa [h3] at this
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hg']
    exact neg_zero.symm

omit [IsManifold I 1 M] in
/-- The drift of a family after reversal of all the parameters. -/
theorem drift_comp_neg (F : (Fin k → ℝ) → CurveParam a c → M) (u : Fin k → ℝ) (l : Fin k)
    (x : CurveParam a c) :
    drift I (fun u => F (-u)) u l x = -drift I F (-u) l x := by
  have key := mfderiv_comp_neg_apply_one (I := I) (fun s => F (Function.update (-u) l s) x) (u l)
  have h : (fun s => F (-Function.update u l s) x) =
      fun s => F (Function.update (-u) l (-s)) x := by
    funext s
    congr 2
    funext i
    by_cases hi : i = l
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  show mfderiv 𝓘(ℝ, ℝ) I (fun s => F (-Function.update u l s) x) (u l) (1 : ℝ) =
    -mfderiv 𝓘(ℝ, ℝ) I (fun s => F (Function.update (-u) l s) x) ((-u) l) (1 : ℝ)
  rw [h]
  exact key

end Frames

/-! ### Links in a disjoint union

A closed link of a manifold `M` is also a closed link of the disjoint union `M ⊕ M'` with a
second manifold, and likewise for `M'`.  A curve system that has a point in the first summand is
not homotopic to a curve system that has the corresponding point in the second summand: along a
homotopy the point would trace a path from one summand to the other. -/

section DisjointUnion

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- A closed link of `M`, as a link in the first summand of the disjoint union `M ⊕ M'`. -/
def linkInl [IsManifold I ∞ M'] [T2Space M'] (L : Knot.Link I M c) : Knot.Link I (M ⊕ M') c where
  isManifold := have := L.isManifold; inferInstance
  t2Space := have := L.t2Space; inferInstance
  toFun i t := Sum.inl (L i t)
  contMDiff' i := ContMDiff.inl.comp (L.contMDiff i)
  periodic' i t := congrArg Sum.inl (L.periodic i t)
  mfderiv_ne_zero' i t := by
    intro h0
    have hg : ContMDiff I I ∞ (Sum.elim id (fun _ => L i t) : M ⊕ M' → M) :=
      contMDiff_id.sumElim contMDiff_const
    have h1 := mfderiv_comp (f := fun s => (Sum.inl (L i s) : M ⊕ M')) t
      (hg.mdifferentiableAt (by simp))
      ((ContMDiff.inl.comp (L.contMDiff i)).mdifferentiableAt (by simp))
    have h2 : (Sum.elim id (fun _ => L i t) : M ⊕ M' → M) ∘
        (fun s => (Sum.inl (L i s) : M ⊕ M')) = L i := rfl
    rw [h2, h0, ContinuousLinearMap.comp_zero] at h1
    exact L.mfderiv_ne_zero i t h1
  injective' _ _ _ _ h := L.injective (Sum.inl_injective h)

/-- A closed link of `M'`, as a link in the second summand of the disjoint union `M ⊕ M'`. -/
def linkInr [IsManifold I ∞ M] [T2Space M] (L : Knot.Link I M' c) : Knot.Link I (M ⊕ M') c where
  isManifold := have := L.isManifold; inferInstance
  t2Space := have := L.t2Space; inferInstance
  toFun i t := Sum.inr (L i t)
  contMDiff' i := ContMDiff.inr.comp (L.contMDiff i)
  periodic' i t := congrArg Sum.inr (L.periodic i t)
  mfderiv_ne_zero' i t := by
    intro h0
    have hg : ContMDiff I I ∞ (Sum.elim (fun _ => L i t) id : M ⊕ M' → M') :=
      contMDiff_const.sumElim contMDiff_id
    have h1 := mfderiv_comp (f := fun s => (Sum.inr (L i s) : M ⊕ M')) t
      (hg.mdifferentiableAt (by simp))
      ((ContMDiff.inr.comp (L.contMDiff i)).mdifferentiableAt (by simp))
    have h2 : (Sum.elim (fun _ => L i t) id : M ⊕ M' → M') ∘
        (fun s => (Sum.inr (L i s) : M ⊕ M')) = L i := rfl
    rw [h2, h0, ContinuousLinearMap.comp_zero] at h1
    exact L.mfderiv_ne_zero i t h1
  injective' _ _ _ _ h := L.injective (Sum.inr_injective h)

/-- Two curve systems in a disjoint union are not homotopic if some point of the parametrising
curves is mapped into the first summand by the one and into the second summand by the other. -/
theorem not_curveHomotopic_of_isLeft_of_isRight {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S S' : CurveParam a c → X ⊕ Y} (x : CurveParam a c)
    (hx : (S x).isLeft = true) (hx' : (S' x).isRight = true) : ¬ CurveHomotopic S S' := by
  rintro ⟨h, hcont, h0, h1, -, -⟩
  have hc : Continuous fun s : ℝ => h s x :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hrange : {p : X ⊕ Y | p.isLeft = true} = range Sum.inl := by
    ext p
    rcases p with p | p <;> simp
  have hclopen : IsClopen {s : ℝ | (h s x).isLeft = true} := by
    have h2 : IsClopen {p : X ⊕ Y | p.isLeft = true} := by
      rw [hrange]
      exact ⟨isClosed_range_inl, isOpen_range_inl⟩
    exact h2.preimage hc
  have h0' : (0 : ℝ) ∈ {s : ℝ | (h s x).isLeft = true} := by
    show (h 0 x).isLeft = true
    rw [h0]
    exact hx
  have huniv := hclopen.eq_univ ⟨0, h0'⟩
  have h1' : (1 : ℝ) ∈ {s : ℝ | (h s x).isLeft = true} := by
    rw [huniv]
    exact mem_univ _
  have h3 : (S' x).isLeft = true := by
    rw [← h1]
    exact h1'
  rw [Sum.isRight_eq_false.2 h3] at hx'
  exact Bool.false_ne_true hx'

end DisjointUnion

end Clasper
