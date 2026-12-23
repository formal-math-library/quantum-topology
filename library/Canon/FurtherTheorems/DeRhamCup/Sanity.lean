/-
Tests for the cup product on de Rham cohomology.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.TorusDeRham
import Canon.Lemmas.FurtherTheorems.StolzTeichner.TorusArea
import Canon.Manifold.DeRhamMap
import Canon.Manifold.Integral.Sanity
import Canon.FurtherTheorems.DeRhamCup

/-!
# Tests for `FurtherTheorems.DeRhamCup.cup`

The product of the classes of two closed forms is the class of their wedge product.  The cup product
is associative and graded commutative, the class of the constant function `1` is neutral, and smooth
maps respect it.  On the torus the classes of `dx` and `dy` have a product with integral `1`, and
the square of either vanishes.
-/

noncomputable section

open DirectSum Manifold
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.DeRhamCup.Sanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P Q R : ℕ → Prop} {p q r : ℕ}

set_option backward.inferInstanceAs.wrap false in
/-- The class of a closed form. -/
def mk : LinearMap.ker (extDerivLinear I M q) →ₗ[ℝ] deRhamCohomology I M q :=
  Submodule.mkQ _

set_option backward.inferInstanceAs.wrap false in
theorem exists_mk_eq (c : deRhamCohomology I M q) : ∃ η, mk η = c :=
  Submodule.Quotient.mk_surjective _ c

/-- A class of degree `q`, as a class with parts in the degrees `Q`. -/
def part (hq : Q q) (c : deRhamCohomology I M q) : ⨁ r : {r // Q r}, deRhamCohomology I M r :=
  DirectSum.lof ℝ {r // Q r} (fun r => deRhamCohomology I M r) ⟨q, hq⟩ c

/-- **The product of two classes is the class of the wedge product.** -/
theorem cup_mk (h : ∀ p q, P p → Q q → R (p + q)) (hp : P p) (hq : Q q)
    (α : LinearMap.ker (extDerivLinear I M p)) (β : LinearMap.ker (extDerivLinear I M q)) :
    cup I M h (part hp (mk α)) (part hq (mk β)) =
      part (h p q hp hq) (mk (wedgeClosed I M p q α β)) := by
  unfold cup part
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

/-- Forms of two degrees that are equal have one class if their values agree. -/
theorem part_mk_congr (hp : Q p) (hq : Q q) (h : q = p)
    {η : LinearMap.ker (extDerivLinear I M p)} {θ : LinearMap.ker (extDerivLinear I M q)}
    (e : ∀ x (v : Fin p → TangentSpace I x), η.1.1 x v = θ.1.1 x (v ∘ ⇑(finCongr h))) :
    part hp (mk η) = part hq (mk θ) := by
  subst h
  exact congrArg (part hp) (congrArg mk (Subtype.ext (Subtype.ext
    (funext fun x => ContinuousAlternatingMap.ext fun v => e x v))))

/-- The cohomology in all degrees. -/
abbrev Total (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] :=
  ⨁ r : {r : ℕ // (fun _ => True) r}, deRhamCohomology I M r

/-- The cup product on the cohomology in all degrees. -/
abbrev mul : Total I M →ₗ[ℝ] Total I M →ₗ[ℝ] Total I M :=
  cup I M (P := fun _ => True) (Q := fun _ => True) (R := fun _ => True) fun _ _ _ _ => trivial

/-- Two bilinear operations agree if they do on the classes of closed forms. -/
theorem total_induction {C : Total I M → Prop} (a : Total I M) (h0 : C 0)
    (hadd : ∀ a b, C a → C b → C (a + b))
    (h : ∀ (p : ℕ) (α : LinearMap.ker (extDerivLinear I M p)),
      C (part (Q := fun _ => True) trivial (mk α))) : C a := by
  induction a using DirectSum.induction_on with
  | zero => exact h0
  | add a b ha hb => exact hadd a b ha hb
  | of p c =>
    obtain ⟨α, rfl⟩ := exists_mk_eq c
    exact h p α

/-- **The cup product is associative.** -/
theorem mul_assoc (a b c : Total I M) : mul (mul a b) c = mul a (mul b c) := by
  induction a using total_induction with
  | h0 => simp
  | hadd a a' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | h p α =>
    induction b using total_induction with
    | h0 => simp
    | hadd b b' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | h q β =>
      induction c using total_induction with
      | h0 => simp
      | hadd c c' h h' => simp only [map_add, h, h']
      | h r γ =>
        rw [cup_mk, cup_mk, cup_mk, cup_mk]
        exact part_mk_congr _ _ (Nat.add_assoc _ _ _).symm fun x v =>
          WedgeAlgebra.wedgeAt_assoc _ _ _ _

/-- **The cup product is graded commutative.** -/
theorem cup_comm (h : ∀ p q, P p → Q q → R (p + q)) (h' : ∀ q p, Q q → P p → R (q + p)) (hp : P p)
    (hq : Q q) (c : deRhamCohomology I M p) (d : deRhamCohomology I M q) :
    cup I M h (part hp c) (part hq d) =
      (-1 : ℝ) ^ (p * q) • cup I M h' (part hq d) (part hp c) := by
  obtain ⟨α, rfl⟩ := exists_mk_eq c
  obtain ⟨β, rfl⟩ := exists_mk_eq d
  rw [cup_mk, cup_mk]
  refine (part_mk_congr _ (h' q p hq hp) (Nat.add_comm q p)
    (θ := (-1 : ℝ) ^ (p * q) • wedgeClosed I M q p β α) fun x v =>
      WedgeAlgebra.wedgeAt_comm _ _ _).trans ?_
  unfold part
  rw [map_smul, map_smul]

/-- The form `1 ∧ b` is `b`. -/
theorem wedgeAt_one (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (0 + q) → E) :
    wedgeAt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) b v =
      b (v ∘ ⇑(finCongr (Nat.zero_add q).symm)) := by
  have h := WedgeAlgebra.altSum_comp_equiv (finCongr (Nat.zero_add q).symm) (b : (Fin q → E) → ℝ) v
  rw [WedgeAlgebra.altSum_map] at h
  rw [WedgeAlgebra.wedgeAt_apply]
  have e : (fun u : Fin (0 + q) → E => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
      (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd 0)) =
      fun u => b (u ∘ ⇑(finCongr (Nat.zero_add q).symm)) := by
    funext u
    refine (_root_.one_mul _).trans (congrArg b (congrArg (u ∘ ·) (funext fun i => Fin.ext ?_)))
    simp
  rw [e, ← h, Nat.factorial_zero, Nat.cast_one, _root_.one_mul, smul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 q.factorial_ne_zero)]

/-- The class of the constant function `1`. -/
def one : deRhamCohomology I M 0 :=
  mk ⟨⟨_, isSmoothForm_constOfIsEmpty_const (1 : ℝ)⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const (1 : ℝ))⟩

/-- **The class of the constant function `1` is neutral.** -/
theorem one_mul (a : Total I M) : mul (part (Q := fun _ => True) trivial one) a = a := by
  induction a using total_induction with
  | h0 => simp
  | hadd a a' h h' => rw [map_add, h, h']
  | h q α =>
    rw [one, cup_mk]
    refine part_mk_congr _ _ (Nat.zero_add q).symm fun x v => ?_
    exact wedgeAt_one (E := E) _ v

/-- **Smooth maps respect the cup product.** -/
theorem map_wedgeClass {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] (g : C^∞⟮J, N; I, M⟯)
    (c : deRhamCohomology I M p) (d : deRhamCohomology I M q) :
    deRhamCohomologyMap g (p + q) (wedgeClass I M p q c d) =
      wedgeClass J N p q (deRhamCohomologyMap g p c) (deRhamCohomologyMap g q d) := by
  obtain ⟨α, rfl⟩ := exists_mk_eq c
  obtain ⟨β, rfl⟩ := exists_mk_eq d
  exact congrArg mk (Subtype.ext (Subtype.ext (WedgeAlgebra.pullback_wedgeForms g α.1.1 β.1.1)))

/-- The class of the form `dxᵢ` on the torus. -/
def dx (i : Fin 2) : LinearMap.ker (extDerivLinear (𝓡 2) (FlatTorus 2) 1) :=
  ⟨⟨FlatTorus.constForm (Pi.single i (1 : ℝ)), FlatTorus.isSmoothForm_constForm _⟩,
    LinearMap.mem_ker.2 (FlatTorus.extDeriv_constForm _)⟩

/-- On the torus the form `dx ∧ dy` has integral one. -/
theorem integral_dx_dy :
    integral (𝓡 2) (FlatTorus.orientation 2) (wedgeForms (dx 0).1.1 (dx 1).1.1) = 1 :=
  (congrArg _ (one_smul ℝ _).symm).trans (StolzTeichner.integral_smul_dx_wedge_dy 1)

set_option backward.inferInstanceAs.wrap false in
/-- On the torus closed forms with one class have one integral. -/
theorem integral_eq_of_mk_eq {η θ : LinearMap.ker (extDerivLinear (𝓡 2) (FlatTorus 2) 2)}
    (h : mk η = mk θ) : integral (𝓡 2) (FlatTorus.orientation 2) η.1.1 =
      integral (𝓡 2) (FlatTorus.orientation 2) θ.1.1 := by
  obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.eq _).1 h
  have e : integral (𝓡 2) (FlatTorus.orientation 2) (fun x => θ.1.1 x + (η - θ).1.1 x) =
      integral (𝓡 2) (FlatTorus.orientation 2) θ.1.1 +
        integral (𝓡 2) (FlatTorus.orientation 2) (η - θ).1.1 := by
    first
    | exact Integral.Sanity.integral_add_of_isSmoothForm (I := 𝓡 2) (FlatTorus.orientation 2)
        θ.1.2 (η - θ).1.2
    | exact Sanity.integral_add_of_isSmoothForm (I := 𝓡 2) (FlatTorus.orientation 2)
        θ.1.2 (η - θ).1.2
    | exact IntegralSanity.integral_add_of_isSmoothForm (I := 𝓡 2) (FlatTorus.orientation 2)
        θ.1.2 (η - θ).1.2
    | have h2 : 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
      have h₁ : IsSmoothForm (𝓡 2) θ.1.1 := θ.1.2
      have h₂ : IsSmoothForm (𝓡 2) (η - θ).1.1 := (η - θ).1.2
      unfold integral
      rw [dif_pos h2, dif_pos h2, dif_pos h2]
      exact chartSum_add (𝓡 2) (FlatTorus.orientation 2) h₁.continuousInCharts
        isClosed_closure.isCompact h₂.continuousInCharts isClosed_closure.isCompact h2
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)))
        (chartPartition (𝓡 2) (FlatTorus 2)).1.toPartitionOfUnity id
        (chartPartition_isSubordinate (𝓡 2))
  have e0 : integral (𝓡 2) (FlatTorus.orientation 2) (η - θ).1.1 = 0 :=
    (congrArg _ hζ.symm).trans (integral_flatTorus_extDeriv ζ.2)
  rw [e0, add_zero] at e
  exact (congrArg _ (funext fun x => (add_sub_cancel (θ.1.1 x) (η.1.1 x)).symm)).trans e

/-- **On the torus the product of the classes of `dx` and `dy`, in this order, has integral
one.** -/
theorem integral_eq_one {η : LinearMap.ker (extDerivLinear (𝓡 2) (FlatTorus 2) 2)}
    (h : mul (part trivial (mk (dx 0))) (part trivial (mk (dx 1))) =
      part (Q := fun _ => True) trivial (mk η)) :
    integral (𝓡 2) (FlatTorus.orientation 2) η.1.1 = 1 := by
  rw [cup_mk] at h
  have h' := DirectSum.of_injective (β := fun r : {r : ℕ // True} =>
    deRhamCohomology (𝓡 2) (FlatTorus 2) r) ⟨2, trivial⟩ h
  exact (integral_eq_of_mk_eq h'.symm).trans integral_dx_dy

/-- The classes of `dx` and `dy` on the torus have a product that is not zero. -/
theorem wedgeClass_dx_dy_ne_zero :
    wedgeClass (𝓡 2) (FlatTorus 2) 1 1 (mk (dx 0)) (mk (dx 1)) ≠ 0 := fun h =>
  one_ne_zero (α := ℝ) (integral_dx_dy.symm.trans
    ((integral_eq_of_mk_eq (θ := 0) (h.trans (map_zero mk).symm)).trans
      ((congrArg (integral (𝓡 2) (FlatTorus.orientation 2))
        (map_zero (extDerivLinear (𝓡 2) (FlatTorus 2) 1)).symm).trans
        (integral_flatTorus_extDeriv (0 : smoothForms (𝓡 2) (FlatTorus 2) 1).2))))

/-- The square of a class of odd degree vanishes. -/
theorem wedgeClass_self (hp : Odd p) (c : deRhamCohomology I M p) : wedgeClass I M p p c c = 0 := by
  have h := cup_comm (P := fun _ => True) (Q := fun _ => True) (R := fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) trivial trivial c c
  rw [(hp.mul hp).neg_one_pow, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℝ,
    smul_eq_zero_iff_right two_ne_zero] at h
  obtain ⟨α, rfl⟩ := exists_mk_eq c
  rw [cup_mk] at h
  exact DirectSum.of_injective (β := fun r : {r : ℕ // True} => deRhamCohomology I M r) _
    (h.trans (map_zero _).symm)

end FurtherTheorems.DeRhamCup.Sanity

end
