/-
The integrals of the graphs along a polynomial path of gauge data.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.PolynomialProduct
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphPointFactors

/-!
# Graphs along a path of gauge data

Along a path of propagators and representatives that is a combination of fixed ones with
polynomial coefficients, the integral of a graph is a polynomial.  Its derivative is the sum over
the insertions of the integrals with the form of that insertion replaced by its derivative.

* `BVBFV.GaugeFormPath`: such a path, with `BVBFV.GaugeFormPath.at'`.
* `BVBFV.GaugeFormPath.slotFactor`: a slot of a graph along the path.
* `BVBFV.GaugeFormPath.isConfigurationIntegrable_graphIntegrand`
* `BVBFV.GaugeFormPath.hasDerivAt_configurationIntegral_graphIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

section Residual

variable {ι : Type} {G : GaugeData n P.M P.N} {l : List (G.variables ι).Point} {a : Fin l.length}

/-- The form of a variable for the `B`-fields. -/
theorem residualForm_of_false {j : ι} {r : G.Res}
    {z : (G.variables ι).space (Sum.inl (false, j, r))}
    (h : l.get a = ⟨Sum.inl (false, j, r), z⟩) (x : P.M) :
    residualForm (G := G) a x = ⟨n + 1 - G.deg r, (show ℝ from z) •
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from
        G.chiDual r x)⟩ := by
  unfold residualForm
  rw [h]

/-- The form of a variable for the `A`-fields. -/
theorem residualForm_of_true {j : ι} {r : G.Res}
    {z : (G.variables ι).space (Sum.inl (true, j, r))}
    (h : l.get a = ⟨Sum.inl (true, j, r), z⟩) (x : P.M) :
    residualForm (G := G) a x = ⟨G.deg r, (show ℝ from z) •
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from G.chi r x)⟩ := by
  unfold residualForm
  rw [h]

/-- A composite variable has no residual form. -/
theorem residualForm_of_composite {c : Bool × { I : List ι // I ≠ [] } × ℕ}
    {z : (G.variables ι).space (Sum.inr c)}
    (h : l.get a = ⟨Sum.inr c, z⟩) (x : P.M) :
    residualForm (G := G) a x = ⟨0, 0⟩ := by
  unfold residualForm
  rw [h]

end Residual

/-- A scalar passes a combination. -/
theorem smul_sum_smul_comm {J W : Type*} [Fintype J] [AddCommGroup W] [Module ℝ W] (c : ℝ)
    (a : J → ℝ) (f : J → W) : c • ∑ i, a i • f i = ∑ i, a i • c • f i := by
  simp only [Finset.smul_sum, smul_comm c]

/-- A combination of homogeneous forms given in equal degrees. -/
theorem sigma_sum_smul {W J : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype J]
    {q₀ Q : ℕ} {q : J → ℕ} (a : ∀ i, W [⋀^Fin (q i)]→L[ℝ] ℝ) (b : J → W [⋀^Fin q₀]→L[ℝ] ℝ)
    (c : J → ℝ) (hab : ∀ i, (⟨q i, a i⟩ : HomForm W) = ⟨q₀, b i⟩) (h : ∀ i, q i = Q)
    (hQ : q₀ = Q) :
    (⟨Q, ∑ i, c i • castDegree (h i) (a i)⟩ : HomForm W) = ⟨q₀, ∑ i, c i • b i⟩ := by
  subst hQ
  refine congrArg (Sigma.mk q₀) (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (c i • ·) (eq_of_heq (Sigma.mk.inj
    ((sigma_castDegree (h i) (a i)).trans (hab i))).2)

/-- A path of gauge data with the boundary and the degrees of `G`: propagators and
representatives combined with polynomial coefficients. -/
structure GaugeFormPath (G : GaugeData n P.M P.N) where
  /-- The number of terms. -/
  order : ℕ
  /-- The coefficients. -/
  coeff : Fin order → Polynomial ℝ
  /-- The propagators combined. -/
  eta : Fin order → P.PairForm n
  /-- The representatives for the `A`-fields combined. -/
  chi : Fin order → (r : G.Res) →
    (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ
  /-- The representatives for the `B`-fields combined. -/
  chiDual : Fin order → (r : G.Res) →
    (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ

namespace GaugeFormPath

variable {G : GaugeData n P.M P.N}

/-- The gauge data of one term. -/
abbrev data (D : GaugeFormPath G) (i : Fin D.order) : GaugeData n P.M P.N :=
  G.withForms (D.eta i) (D.chi i) (D.chiDual i)

/-- The gauge data at a parameter. -/
abbrev at' (D : GaugeFormPath G) (t : ℝ) : GaugeData n P.M P.N :=
  G.withForms (fun x => ∑ i, (D.coeff i).eval t • D.eta i x)
    (fun r x => ∑ i, (D.coeff i).eval t • D.chi i r x)
    (fun r x => ∑ i, (D.coeff i).eval t • D.chiDual i r x)

/-- The derivative of the path in its parameter. -/
def derivative (D : GaugeFormPath G) : GaugeFormPath G :=
  { D with coeff := fun i => Polynomial.derivative (D.coeff i) }

/-- The forms of the terms are smooth. -/
structure IsSmooth (D : GaugeFormPath G) : Prop where
  /-- The propagators are smooth on two points. -/
  eta : ∀ i, IsSmoothOnTwoPoints P (D.eta i)
  /-- The representatives for the `A`-fields are smooth. -/
  chi : ∀ i r, IsSmoothForm (𝓡∂ (n + 1)) (D.chi i r)
  /-- The representatives for the `B`-fields are smooth. -/
  chiDual : ∀ i r, IsSmoothForm (𝓡∂ (n + 1)) (D.chiDual i r)

variable {ι : Type} {V : Interaction n P.M ι} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}

/-- A slot of a graph along the path. -/
def slotFactor (D : GaugeFormPath G) (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    GraphSlot V G τ l → PolynomialFactor n k (boundaryCount G l) P.M P.N
  | Sum.inl v => PolynomialFactor.const (slotPointFactor Γ (Sum.inl v))
  | Sum.inr h =>
      match Γ h with
      | Sum.inl h' =>
          { degree := n
            order := D.order
            term := fun i => PointFactor.pair h.vertex h'.vertex n (D.eta i)
            degree_term := fun _ => rfl
            coeff := D.coeff }
      | Sum.inr a =>
          { degree := variableFormDegree G (l.get a).1
            order := D.order
            term := fun i => PointFactor.point h.vertex (variableFormDegree (D.data i) (l.get a).1)
              (residualFieldForm (G := D.data i) a)
            degree_term := fun _ => variableFormDegree_withForms _ _ _ _
            coeff := D.coeff }

/-- Along the path the form of a residual variable is the combination of those of the terms. -/
theorem exists_residualForm_at (D : GaugeFormPath G) (t : ℝ) (a : Fin l.length) (x : P.M) :
    ∃ (q : ℕ) (A : Fin D.order → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
      residualForm (G := D.at' t) a x = ⟨q, ∑ i, (D.coeff i).eval t • A i⟩ ∧
        ∀ i, residualForm (G := D.data i) a x = ⟨q, A i⟩ := by
  rcases hla : l.get a with ⟨(⟨_ | _, j, r⟩ | c), z⟩
  · refine ⟨_, fun i => (show ℝ from z) • (show EuclideanSpace ℝ (Fin (n + 1))
      [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from D.chiDual i r x), ?_,
      fun i => residualForm_of_false (G := D.data i) hla x⟩
    refine (residualForm_of_false (G := D.at' t) hla x).trans
      (congrArg (Sigma.mk (n + 1 - G.deg r)) ?_)
    exact smul_sum_smul_comm (show ℝ from z) (fun i => (D.coeff i).eval t) fun i =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from D.chiDual i r x)
  · refine ⟨_, fun i => (show ℝ from z) • (show EuclideanSpace ℝ (Fin (n + 1))
      [⋀^Fin (G.deg r)]→L[ℝ] ℝ from D.chi i r x), ?_,
      fun i => residualForm_of_true (G := D.data i) hla x⟩
    refine (residualForm_of_true (G := D.at' t) hla x).trans
      (congrArg (Sigma.mk (G.deg r)) ?_)
    exact smul_sum_smul_comm (show ℝ from z) (fun i => (D.coeff i).eval t) fun i =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from D.chi i r x)
  · exact ⟨0, fun _ => 0, (residualForm_of_composite (G := D.at' t) hla x).trans (by simp),
      fun i => residualForm_of_composite (G := D.data i) hla x⟩

/-- The form of a boundary variable is the same along the path. -/
theorem boundaryForm_at (D : GaugeFormPath G) (t : ℝ) (a : Fin l.length) (z : P.N) :
    boundaryForm (G := D.at' t) a z = boundaryForm (G := G) a z := by
  unfold boundaryForm
  rcases hla : l.get a with ⟨c | c, v⟩ <;> rfl

/-- The value of a slot along the path is the slot of the data at the parameter. -/
theorem hom_slotFactor (D : GaugeFormPath G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) (t : ℝ)
    (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N) (s : GraphSlot V G τ l) :
    (D.slotFactor Γ s).hom G t x y = slotHom (G := D.at' t) Γ x y s := by
  rcases s with (v | b) | h
  · refine (PolynomialFactor.hom_const t x y _).trans ?_
    rfl
  · refine (PolynomialFactor.hom_const t x y _).trans ?_
    refine (mk_castDegree_comp _ (boundaryForm_degree (isSome_block_boundaryPositions b) (y b))
      (boundaryProjection n b)).trans ?_
    refine Eq.trans ?_ (mk_castDegree_comp _ (boundaryForm_degree (G := D.at' t)
      (isSome_block_boundaryPositions (G := D.at' t) (l := l) b) (y b))
        (boundaryProjection n b)).symm
    exact congrArg (fun A : HomForm (EuclideanSpace ℝ (Fin n)) =>
      (⟨A.1, A.2.compContinuousLinearMap (boundaryProjection n b)⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l)))) (boundaryForm_at D t _ _).symm
  · show (D.slotFactor Γ (Sum.inr h)).hom G t x y =
      (⟨insertionDegree (G := D.at' t) (Γ h), insertionFormAt (G := D.at' t) x y h (Γ h)⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l)))
    simp only [slotFactor]
    rcases e : Γ h with h' | a
    · refine congrArg (Sigma.mk n) (ContinuousAlternatingMap.ext fun w => ?_)
      refine (ContinuousAlternatingMap.sum_apply _ _).trans ?_
      refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply _ _).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases h with g | g <;> rcases h' with g' | g' <;> rfl
    · have hb := block_eq_none_of_isGraph hΓ h a e
      obtain ⟨q, A, hAt, hAi⟩ := exists_residualForm_at D t a (h.point x y)
      have hq : q = variableFormDegree G (l.get a).1 :=
        ((congrArg Sigma.fst hAt).symm.trans
          (residualForm_degree (G := D.at' t) hb (h.point x y))).trans
            (variableFormDegree_withForms _ _ _ _)
      have hterm : ∀ i, (⟨(PointFactor.point (n := n) (M := P.M) (N := P.N) h.vertex
            (variableFormDegree (D.data i) (l.get a).1)
            (residualFieldForm (G := D.data i) a)).degree,
          (PointFactor.point h.vertex (variableFormDegree (D.data i) (l.get a).1)
            (residualFieldForm (G := D.data i) a)).value G x y⟩ :
              HomForm (ConfigurationVector n k (boundaryCount G l))) =
          ⟨q, (A i).compContinuousLinearMap (h.pointDeriv y)⟩ := fun i => by
        have hh := (mk_castDegree_comp _ (residualForm_degree (G := D.data i) hb (h.point x y))
          (h.pointDeriv y)).trans (congrArg (fun A : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
            (⟨A.1, A.2.compContinuousLinearMap (h.pointDeriv y)⟩ :
              HomForm (ConfigurationVector n k (boundaryCount G l)))) (hAi i))
        refine Eq.trans ?_ hh
        rcases h with g | g <;>
          exact congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun w => by
            simp only [PointFactor.value, residualFieldForm, dif_pos hb]
            rfl)
      refine (sigma_sum_smul _ _ (fun i => (D.coeff i).eval t) hterm _ hq).trans ?_
      refine Eq.trans ?_ ((congrArg (fun A : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
        (⟨A.1, A.2.compContinuousLinearMap (h.pointDeriv y)⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l)))) hAt).symm.trans ?_)
      · exact congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun w => by simp)
      · refine (mk_castDegree_comp _ (residualForm_degree (G := D.at' t) hb (h.point x y))
          (h.pointDeriv y)).symm.trans ?_
        exact congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun w => by
          simp only [insertionFormAt, residualFieldForm, dif_pos hb]
          rcases h with g | g <;> rfl)

/-- The slots along the path are regular. -/
theorem isRegular_slotFactor {D : GaugeFormPath G} (hD : D.IsSmooth)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (s : GraphSlot V G τ l) : (D.slotFactor Γ s).IsRegular := by
  rcases s with (v | b) | h
  · exact fun _ => V.isSmooth (τ v)
  · exact fun _ => isSmoothForm_boundaryFieldForm b
  · simp only [slotFactor]
    rcases e : Γ h with h' | a
    · exact fun i => ⟨(hΓ.1 h h' e).2.vertex_ne, hD.eta i⟩
    · exact fun i => isSmoothForm_residualFieldForm (G := D.data i) (hD.chi i) (hD.chiDual i) a

/-- The integrand along the path is a sign times a product of polynomial factors. -/
theorem graphIntegrand_at (D : GaugeFormPath G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) (t : ℝ)
    (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V (D.at' t) τ l Γ x y w = ((graphSign Γ : ℤ) : ℂ) *
      polynomialProduct G ((graphSlots V G τ l Γ).map (D.slotFactor Γ)) t x y w := by
  refine (graphIntegrand_eq_graphSign (G := D.at' t) Γ ((isGraph_withForms _ _ _).2 hΓ)
    x y w).trans ?_
  rw [polynomialProduct, List.map_map]
  exact congrArg₂
    (fun (σ : ℤˣ) (S : List (HomForm (ConfigurationVector n k (boundaryCount G l)))) =>
      ((σ : ℤ) : ℂ) * (wedgeValue S w : ℂ)) (graphSign_withForms _ _ _)
    ((congrArg (List.map (slotHom (G := D.at' t) Γ x y)) (graphSlots_withForms _ _ _)).trans
      (List.map_congr_left fun s _ => (hom_slotFactor D hΓ t x y s).symm))

/-- **The integrands along the path are absolutely integrable.** -/
theorem isConfigurationIntegrable_graphIntegrand (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) {D : GaugeFormPath G} (hD : D.IsSmooth)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) (t : ℝ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V (D.at' t) τ l Γ) := by
  have h := IsConfigurationIntegrable.mul_left ((graphSign Γ : ℤ) : ℂ)
    (isConfigurationIntegrable_polynomialProduct hincl heta
      (L := (graphSlots V G τ l Γ).map (D.slotFactor Γ)) (fun F hF => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hF
        exact isRegular_slotFactor hD hΓ s) t)
  exact Eq.mp (congrArg _ (funext fun x => funext fun y => funext fun w =>
    (graphIntegrand_at D hΓ t x y w).symm)) h

/-- **The derivative of the integral of a graph along the path**: the sum over the insertions of
the integrals with the form of that insertion replaced by its derivative. -/
theorem hasDerivAt_configurationIntegral_graphIntegrand (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) {D : GaugeFormPath G} (hD : D.IsSmooth)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) (t : ℝ) :
    HasDerivAt (fun t => configurationIntegral P.orientation P.boundaryOrientation
        (graphIntegrand V (D.at' t) τ l Γ))
      (((graphSign Γ : ℤ) : ℂ) *
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (graphSlots V G τ l Γ).length => ((graphSlots V G τ l Γ).get i).isRight),
          configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
            (wedgeValue (((graphSlots V G τ l Γ).map (slotHom (G := D.at' t) Γ x y)).set i
              (slotHom (G := D.derivative.at' t) Γ x y ((graphSlots V G τ l Γ).get i))) w : ℂ))
      t := by
  set S := graphSlots V G τ l Γ
  have hreg : ∀ F ∈ S.map (D.slotFactor Γ), F.IsRegular := fun F hF => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hF
    exact isRegular_slotFactor hD hΓ s
  have hfun : (fun t => configurationIntegral P.orientation P.boundaryOrientation
      (graphIntegrand V (D.at' t) τ l Γ)) = fun t => ((graphSign Γ : ℤ) : ℂ) *
        configurationIntegral P.orientation P.boundaryOrientation
          (polynomialProduct G (S.map (D.slotFactor Γ)) t) := funext fun t => by
    rw [← configurationIntegral_mul_left]
    exact congrArg _ (funext fun x => funext fun y => funext fun w =>
      graphIntegrand_at D hΓ t x y w)
  rw [hfun]
  refine HasDerivAt.const_mul _
    ((hasDerivAt_configurationIntegral_polynomialProduct hincl heta hreg t).congr_deriv ?_)
  have hlen : (S.map (D.slotFactor Γ)).length = S.length := by simp
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
  have hget : (S.map (D.slotFactor Γ)).get i = D.slotFactor Γ (S.get (finCongr hlen i)) := by
    simp
  have hwedge : ∀ x y (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)),
      polynomialProduct G ((S.map (D.slotFactor Γ)).set i
          ((S.map (D.slotFactor Γ)).get i).derivative) t x y w =
        (wedgeValue ((S.map (slotHom (G := D.at' t) Γ x y)).set i
          ((D.slotFactor Γ (S.get (finCongr hlen i))).derivative.hom G t x y)) w : ℂ) := by
    intro x y w
    rw [polynomialProduct, List.map_set, List.map_map, hget]
    congr 3
    exact List.map_congr_left fun s _ => hom_slotFactor D hΓ t x y s
  rcases hs : S.get (finCongr hlen i) with v | h
  · simp only [Sum.isRight_inl, Bool.false_eq_true, if_false]
    refine (congrArg _ (funext fun x => funext fun y => funext fun w => ?_)).trans
      ((configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
        (∅ : Finset Unit) (fun _ _ _ _ => (0 : ℂ)) (by simp)).2.trans Finset.sum_empty)
    rw [hwedge, hs, Finset.sum_empty, Complex.ofReal_eq_zero]
    have h0 : (D.slotFactor Γ (Sum.inl v)).derivative.hom G t x y =
        ⟨(slotPointFactor Γ (Sum.inl v)).degree, 0⟩ :=
      congrArg (Sigma.mk _) (Finset.sum_eq_zero fun j _ => by
        simp only [slotFactor, PolynomialFactor.derivative, PolynomialFactor.const,
          Polynomial.derivative_one, Polynomial.eval_zero]
        exact zero_smul ℝ _)
    refine wedgeValue_eq_zero_of_mem (q := (slotPointFactor Γ (Sum.inl v)).degree) ?_ w
    rw [← h0]
    exact List.mem_set (lt_of_lt_of_eq i.2
      ((List.length_map _).trans (List.length_map _).symm)) _
  · simp only [Sum.isRight_inr, if_true]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    rw [hwedge, hs]
    have e : (D.slotFactor Γ (Sum.inr h)).derivative = D.derivative.slotFactor Γ (Sum.inr h) := by
      simp only [slotFactor]
      cases Γ h <;> rfl
    exact congrArg (fun a => (wedgeValue ((S.map (slotHom (G := D.at' t) Γ x y)).set _ a) w : ℂ))
      ((congrArg (PolynomialFactor.hom G t x y) e).trans
        (hom_slotFactor D.derivative hΓ t x y (Sum.inr h)))

end GaugeFormPath

end BVBFV
