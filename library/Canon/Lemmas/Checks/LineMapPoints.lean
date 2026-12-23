/-
Natural maps on the points of `S × ℝ^{1|1}` are the maps from this product.
-/
import Canon.Lemmas.Supergeometry.LinePointPath

/-!
# Maps from a product with the super Euclidean line

The maps `S × ℝ^{1|1} → X` are given by their values on points, naturally in the parameters.  By
Yoneda's lemma these are the maps `P → X` for every supermanifold `P` that is the product, that is
whose points are the pairs of a point of `S` and a point of `ℝ^{1|1}`.  Over a point the product is
the odd tangent bundle of `ℝ`, with coordinates `t` and `dt`.

## Main definition

* `Checks.LineMapPoints.IsLineProduct`: the universal property of `S × ℝ^{1|1}`.

## Main results

* `Checks.LineMapPoints.bijective_onPoints`: natural maps on points are the maps from the product.
* `Checks.LineMapPoints.exists_isLineProduct`: the product over a point.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Checks.LineMapPoints

open Supermanifold SuperCommAlgebra OddTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
  [I.Boundaryless] [T2Space X] [SecondCountableTopology X] {S P : Supermanifold.{u}}

/-- The supermanifold `P` is the product `S × ℝ^{1|1}`, with projection `f` to `S` and coordinates
`u` in `ℝ^{1|1}`: its points over `T` are the pairs of a point of `S` and one of `ℝ^{1|1}`. -/
def IsLineProduct (f : Supermanifold.Hom P S) (u : LinePoint (P.functions ⊤)) : Prop :=
  ∀ {T : Supermanifold.{u}} (g : Supermanifold.Hom T S) (p : LinePoint (T.functions ⊤)),
    ∃! h : Supermanifold.Hom T P, f.comp h = g ∧ u.map h.onGlobal = p

/-- Composition of maps to a manifold with two morphisms. -/
theorem comp_comp {T T' : Supermanifold.{u}} (m : MapToManifold I X S) (h : Supermanifold.Hom T S)
    (k : Supermanifold.Hom T' T) : m.comp (h.comp k) = (m.comp h).comp k :=
  MapToManifold.ext (AlgHom.ext fun _ => onGlobal_comp h k _)

/-- **Yoneda's lemma for `S × ℝ^{1|1}`**: every map of the product is the value at the universal
point of exactly one natural map on its points. -/
theorem bijective_onPoints {f : Supermanifold.Hom P S} {u : LinePoint (P.functions ⊤)}
    (hP : IsLineProduct f u) :
    Function.Bijective fun φ : LineMap I X S => φ.onPoints f u := by
  refine ⟨fun φ ψ h => LineMap.ext (funext fun {T} => funext fun g => funext fun p => ?_),
    fun m => ?_⟩
  · obtain ⟨k, ⟨rfl, rfl⟩, -⟩ := hP g p
    rw [φ.natural, ψ.natural]
    exact congrArg (MapToManifold.comp · k) h
  · choose h hh huniq using fun {T} g p => hP (T := T) g p
    refine ⟨⟨fun g p => m.comp (h g p), fun {T T'} k g p => ?_⟩, ?_⟩
    · rw [← comp_comp]
      refine congrArg m.comp (huniq _ _ _ ⟨?_, ?_⟩).symm
      · exact congrArg (Supermanifold.Hom.comp · k) (hh g p).1
      · refine Eq.trans ?_ (congrArg (LinePoint.map k.onGlobal) (hh g p).2)
        exact LinePoint.ext (onGlobal_comp _ _ _) (onGlobal_comp _ _ _)
    · have hid : h f u = Supermanifold.Hom.id P := (huniq f u _ ⟨rfl, LinePoint.ext
        (Supermanifold.Hom.onGlobal_id_apply _) (Supermanifold.Hom.onGlobal_id_apply _)⟩).symm
      refine MapToManifold.ext (AlgHom.ext fun k => ?_)
      change (h f u).onGlobal (m.pullback k) = _
      rw [hid, Supermanifold.Hom.onGlobal_id_apply]

/-! ### The product over a point -/

/-- A derivation of the smooth functions along a homomorphism that sends the coordinate to a number
plus a nilpotent vanishes if it kills the coordinate. -/
theorem eq_zero_of_derivation {q : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (φ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] A) (D : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] A)
    (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g) (h0 : D lineCoord = 0) (c : ℝ)
    (hn : (φ lineCoord - algebraMap ℝ A c) ^ q = 0) : D = 0 := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [mul_one, map_one φ, mul_one, one_mul] at h
    exact left_eq_add.1 h
  have hc : ∀ r, D (algebraMap ℝ _ r) = 0 := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have key : ∀ k : ℕ, ∀ f, ∃ g, D f = (φ lineCoord - algebraMap ℝ A c) ^ k * D g := by
    intro k
    induction k with
    | zero => exact fun f => ⟨f, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      intro f
      obtain ⟨g, hg⟩ := ih f
      obtain ⟨g', hg'⟩ := exists_eq_sub_mul g c
      refine ⟨g', ?_⟩
      rw [hg, hg', map_add, hc, zero_add, hD, map_sub D, h0, hc, sub_zero, zero_mul, zero_add,
        map_sub φ, AlgHom.commutes, pow_succ, mul_assoc]
  refine LinearMap.ext fun f => ?_
  obtain ⟨g, hg⟩ := key q f
  rw [hg, hn, zero_mul, LinearMap.zero_apply]

/-- A family of odd lines in `ℝ` is given by the pullback of the coordinate. -/
theorem oddPath_ext {T : Supermanifold.{0}} {P Q : OddPath 𝓘(ℝ) ℝ T}
    (h : P.constGlobal lineCoord = Q.constGlobal lineCoord)
    (h' : P.coeffGlobal lineCoord = Q.coeffGlobal lineCoord) : P = Q := by
  have hconst : P.constGlobal = Q.constGlobal := by
    rw [eq_smoothEval P.constGlobal, eq_smoothEval Q.constGlobal, h]
  have hpoint : ∀ {x₀ p : T.space} (hp : p ∈ T.chartDomain x₀),
      P.pointHom hp = Q.pointHom hp := fun hp => by
    rw [OddPath.pointHom, OddPath.pointHom, hconst]
  have hder : ∀ {x₀ p : T.space} (hp : p ∈ T.chartDomain x₀),
      P.pointDer hp = Q.pointDer hp := fun {x₀ p} hp => by
    rw [← sub_eq_zero]
    refine eq_zero_of_derivation (P.pointHom hp) _ (fun f g => ?_) ?_
      (ExteriorAlgebra.algebraMapInv (P.pointHom hp lineCoord)) (nilPart_pow _)
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, P.pointDer_mul,
        Q.pointDer_mul, ← hpoint hp, sub_mul, mul_sub]
      abel
    · rw [LinearMap.sub_apply, sub_eq_zero]
      exact congrArg (T.chartEval x₀ hp (Opens.mem_top p)) h'
  have hspace : P.toContinuousMap = Q.toContinuousMap := ContinuousMap.ext fun p => by
    have hp := T.mem_chartDomain p
    have h1 := P.algebraMapInv_pointHom hp lineCoord
    rw [hpoint hp, Q.algebraMapInv_pointHom hp lineCoord] at h1
    exact h1.symm
  have hpull : ∀ (V : Opens ℝ) (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) (x₀ q : T.space)
      (hq : q ∈ T.chartDomain x₀) (hP : q ∈ Opens.comap P.toContinuousMap V)
      (hQ : q ∈ Opens.comap Q.toContinuousMap V),
      T.chartEval x₀ hq hP (P.pullback V f).const = T.chartEval x₀ hq hQ (Q.pullback V f).const ∧
        T.chartEval x₀ hq hP (P.pullback V f).coeff =
          T.chartEval x₀ hq hQ (Q.pullback V f).coeff := by
    intro V f x₀ q hq hP hQ
    obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1
      (OddPath.germExtension_eventuallyEq f ⟨P.toContinuousMap q, hP⟩)
    let W' : Opens ℝ := ⟨Subtype.val '' W, V.2.isOpenMap_subtype_val _ hWo⟩
    have hW' : W' ≤ V := by rintro _ ⟨z, -, rfl⟩; exact z.2
    have hf : ∀ y : W', f ⟨y.1, hW' y.2⟩ =
        OddPath.germExtension f ⟨P.toContinuousMap q, hP⟩ y.1 := by
      rintro ⟨_, z, hz, rfl⟩
      exact hW z hz
    have hqW' : P.toContinuousMap q ∈ W' := ⟨_, hqW, rfl⟩
    obtain ⟨h1, h2⟩ := P.chartEval_pullback hq hP f _ hqW' hW' hf
    obtain ⟨h3, h4⟩ := Q.chartEval_pullback hq hQ f _ (hspace ▸ hqW') hW' hf
    exact ⟨h1.trans ((DFunLike.congr_fun (hpoint hq) _).trans h3.symm),
      h2.trans ((DFunLike.congr_fun (hder hq) _).trans h4.symm)⟩
  obtain ⟨c, P', hP, hr⟩ := P
  obtain ⟨c', Q', hQ, hr'⟩ := Q
  obtain rfl : c = c' := hspace
  refine OddPath.ext_pullback rfl (heq_of_eq (funext fun V => AlgHom.ext fun f => ?_))
  exact ThetaPair.ext (T.ext_chartEval fun x₀ q hq hqV => (hpull V f x₀ q hq hqV hqV).1)
    (T.ext_chartEval fun x₀ q hq hqV => (hpull V f x₀ q hq hqV hqV).2)

/-- **The super Euclidean line is a product over a point**: its functions are the forms on `ℝ`, with
coordinates `t` and `dt`. -/
theorem exists_isLineProduct : ∃ u : LinePoint ((base 𝓘(ℝ) ℝ).functions ⊤),
    IsLineProduct (toPoint (base 𝓘(ℝ) ℝ)) u := by
  refine ⟨⟨((eval 𝓘(ℝ) ℝ).onGlobal lineCoord).const, ((eval 𝓘(ℝ) ℝ).onGlobal lineCoord).coeff,
    ((eval 𝓘(ℝ) ℝ).parity_onGlobal lineCoord).1, ((eval 𝓘(ℝ) ℝ).parity_onGlobal lineCoord).2⟩,
    fun {T} g p => ?_⟩
  have hmap : ∀ h : Supermanifold.Hom T (base 𝓘(ℝ) ℝ),
      ((eval 𝓘(ℝ) ℝ).comp h).constGlobal lineCoord =
          h.onGlobal ((eval 𝓘(ℝ) ℝ).onGlobal lineCoord).const ∧
        ((eval 𝓘(ℝ) ℝ).comp h).coeffGlobal lineCoord =
          h.onGlobal ((eval 𝓘(ℝ) ℝ).onGlobal lineCoord).coeff :=
    fun h => (eval 𝓘(ℝ) ℝ).comp_onGlobal h lineCoord
  obtain ⟨h, hh, huniq⟩ := existsUnique_classify (OddPath.ofLinePoint p)
  refine ⟨h, ⟨(eq_toPoint _).trans (eq_toPoint g).symm, LinePoint.ext ?_ ?_⟩, fun k hk => ?_⟩
  · exact (hmap h).1.symm.trans (hh ▸ (OddPath.ofLinePoint_onGlobal p).1)
  · exact (hmap h).2.symm.trans (hh ▸ (OddPath.ofLinePoint_onGlobal p).2)
  · refine huniq k (oddPath_ext ?_ ?_)
    · exact (hmap k).1.trans ((congrArg LinePoint.time hk.2).trans
        (OddPath.ofLinePoint_onGlobal p).1.symm)
    · exact (hmap k).2.trans ((congrArg LinePoint.odd hk.2).trans
        (OddPath.ofLinePoint_onGlobal p).2.symm)

end Checks.LineMapPoints
