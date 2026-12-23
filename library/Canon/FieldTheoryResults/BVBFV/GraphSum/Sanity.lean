/-
Tests for the sum over Feynman graphs.
-/
import Canon.FieldTheoryResults.BVBFV.GraphSum
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Supplements.BVBFV.ConnectedGraphs
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# Tests for the forms of Feynman graphs

* a vertex `θ A B` with two leaves has the form `± θ ∧ χ_r ∧ χ⁺_s`, and each leaf takes one kind of
  residual field only;
* a vertex `θ A` with one leaf has the form `± θ ∧ χ_r`, whether it has top degree or not;
* joined to the boundary fields `𝔸` and `𝔹` it has the form `-θ ∧ 𝔸 ∧ 𝔹 ∧ η ∧ η`, the propagators
  leading from the vertex to `𝔸` and from `𝔹` to the vertex;
* the edges from a composite field `[𝔹_i 𝔹_j]` to functions `𝔸^i` and `𝔸^j` have the form
  `𝔸^i 𝔸^j [𝔹_i 𝔹_j] ∧ η ∧ η`;
* the form of every graph is integrable over the configurations of its vertices, and the sum over
  graphs is a formal function of the fields;
* the sum over graphs is the sum over pairings of field insertions, and the exponential of the sum
  over connected graphs.
-/

namespace FieldTheoryResults.BVBFV.GraphSumSanity

open _root_.BVBFV _root_.BVBFV.FeynmanGraph Supplements

noncomputable section

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-! ### All graphs -/

section General

variable {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- **The form of every Feynman graph is integrable** over the configurations of its vertices. -/
theorem isConfigurationIntegrable_graphForm {Γ : FeynmanGraph V k (boundaryWord l)}
    (δ : Γ.Decoration) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x y w =>
      (formValue (W.graphForm Γ δ x y) w : ℂ) :=
  W.graphIntegrand_next δ ▸
    QuantisationTheory.BVBFV.feynmanStateConverges W V.toInteraction k _ l _ (W.isGraph_next δ)

/-- The sum over Feynman graphs is the sum over pairings of field insertions. -/
theorem graphSum_eq (V : BFLikeTheory n P.M (1 : ι → ℤ)) :
    W.graphSum V =
      feynmanState V.toInteraction W.gaugeData P.orientation P.boundaryOrientation :=
  W.graphSum_eq_feynmanState V

/-- **The sum over Feynman graphs is a formal function** of the residual and boundary fields. -/
theorem graphSum_mem_formalFunctions (V : BFLikeTheory n P.M (1 : ι → ℤ)) :
    W.graphSum V ∈ formalFunctions (W.fields ι) StateRing := by
  rw [graphSum_eq]
  exact feynmanState_mem_formalFunctionals (G := W.gaugeData) W.deg_le
    (QuantisationTheory.BVBFV.feynmanStateConverges W V.toInteraction)

end General

section Connected

variable {P : PolarisedManifold (n + 1)} (W : ResidualSpace P) {ι : Type}
  (V : BFLikeTheory (n + 1) P.M (1 : ι → ℤ))

open Classical in
/-- The sum over the connected Feynman graphs. -/
def connectedSum (l : List (W.fields ι).Point) : StateRing :=
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ • ∑ Γ : FeynmanGraph V k (boundaryWord l),
    if Γ.IsConnected then ∑ δ : Γ.Decoration, W.graphWeight Γ δ else 0

/-- **The sum over Feynman graphs is the exponential of the connected ones**: for the graphs without
fields in the variable that counts vertices, and then in the fields. -/
theorem graphSum_eq_exponential :
    PowerSeries.coeff 0 (W.graphSum V []) = 1 ∧
    PowerSeries.derivative (LaurentPolynomial ℂ) (W.graphSum V []) = W.graphSum V [] *
      PowerSeries.derivative (LaurentPolynomial ℂ) (connectedSum W V []) ∧
    ∀ l, W.graphSum V l = W.graphSum V [] *
      exponential (fun l => if l = [] then 0 else connectedSum W V l) rfl l := by
  refine ⟨?_, derivative_graphSum_nil W V, fun l => ?_⟩
  · rw [graphSum_eq]
    exact coeff_zero_feynmanState_empty _ _
  · rw [graphSum_eq_mul_exponential]
    simp only [List.length_eq_zero_iff]
    rfl

end Connected

/-! ### Factors -/

section Factors

variable {k m : ℕ}

/-- The tangent vector of `M` at a bulk vertex. -/
abbrev bulkVector (v : Fin k) :
    ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The tangent vector of the boundary at a boundary vertex. -/
abbrev boundaryVector (b : Fin m) : ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The tangent vector of `M` at a boundary vertex, which lies at `z`. -/
abbrev inclVector (z : P.N) (b : Fin m) :
    ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (boundaryVector b)

/-- A form at a bulk vertex, pulled back to the configurations. -/
abbrev bulkFactor (v : Fin k) {q : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) :
    HomForm (ConfigurationVector n k m) :=
  ⟨q, a.compContinuousLinearMap (bulkVector v)⟩

/-- A form at a boundary vertex, pulled back to the configurations. -/
abbrev boundaryFactor (b : Fin m) {q : ℕ} (a : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) :
    HomForm (ConfigurationVector n k m) :=
  ⟨q, a.compContinuousLinearMap (boundaryVector b)⟩

/-- The propagator from `z` to `z'`, pulled back to the configurations. -/
abbrev edgeFactor (z z' : P.M)
    (f f' : ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    HomForm (ConfigurationVector n k m) :=
  ⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
    from W.propagator (z, z')).compContinuousLinearMap (f.prod f')⟩

theorem formValue_graphForm_of_factors {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {l : List (W.fields ι).Point} {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)
    (x : Fin k → P.M) (y : Fin (boundaryVertices l).length → P.N) {s σ : ℤˣ} {L}
    (hs : Γ.sign = s) (hL : W.graphFactors δ x y = L)
    (hσ : s * parameterSign L (k * (n + 1) + (boundaryVertices l).length * n) = σ) {N : ℕ}
    (w : Fin N → ConfigurationVector n k (boundaryVertices l).length) :
    formValue (W.graphForm Γ δ x y) w = (σ : ℤ) * wedgeValue (L.map Prod.fst) w := by
  subst hσ hL hs
  unfold formValue wedgeValue ResidualSpace.graphForm
  dsimp only
  split_ifs
  · rw [Units.smul_def, ContinuousAlternatingMap.smul_apply, zsmul_eq_mul]
  · rw [mul_zero]

theorem reorderingSign_eq {α : Type} (degree : α → ℤ) {L L' : List α} (key : α → ℕ)
    (h : (L'.map key).Pairwise (· < ·)) (hL : L ⊆ L') :
    reorderingSign degree L L' = sortingSign (L.map fun a => (degree a, key a)) :=
  reorderingSign_eq_sortingSign degree (List.pairwise_map.1 h) fun _ ha => hL ha

end Factors

/-! ### A vertex with leaves -/

/-- The product of a one-form with itself vanishes. -/
theorem wedgeValue_one_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) {N : ℕ} (v : Fin N → E) : wedgeValue [⟨1, a⟩, ⟨1, a⟩] v = 0 := by
  have h := wedgeValue_swap ⟨1, a⟩ ⟨1, a⟩ [] v
  simp only [mul_one, pow_one] at h
  linarith

/-- The theory with the interaction `θ A B` for a closed one-form `θ`. -/
abbrev mass (θ : LinearMap.ker (Manifold.extDerivLinear (𝓡∂ (n + 1)) P.M 1)) :
    BFLikeTheory n P.M (1 : Unit → ℤ) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 2
  field _ := ![Sum.inl (), Sum.inr ()]
  coeffDegree _ := 1
  coeff _ := θ.1.1
  degree_eq _ := by simp [shiftedDegree]; ring
  isSmooth _ := θ.1.2
  closed _ := θ.2
  masterEquation w x q v := by
    have h := wedgeValue_one_one (E := EuclideanSpace ℝ (Fin (n + 1))) (θ.1.1 x) v
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    split_ifs
    · exact mul_eq_zero_of_right _ h
    · rfl

variable (θ : LinearMap.ker (Manifold.extDerivLinear (𝓡∂ (n + 1)) P.M 1))

section Leaves

variable (r s : W.Res) (u v : ℝ)

/-- The residual fields `v z⁺_s` and `u z^r`. -/
abbrev residualPair : List (W.fields Unit).Point :=
  [⟨Sum.inl (false, (), s), v⟩, ⟨Sum.inl (true, (), r), u⟩]

/-- The graph with the vertex `θ A B` and no edge. -/
def leafGraph : FeynmanGraph (mass θ) 1 (boundaryWord (residualPair W r s u v)) where
  monomial _ := ()
  word_ne_nil := Supplements.boundaryWord_ne_nil _
  partner _ := none
  partner_partner e := (Option.some_ne_none _ e.symm).elim
  field_partner e := (Option.some_ne_none _ e.symm).elim
  vertex_partner e := (Option.some_ne_none _ e.symm).elim

/-- The leaf `A` carries `z^r` and the leaf `B` carries `z⁺_s`. -/
def leafDecoration : (leafGraph W θ r s u v).Decoration :=
  ⟨{ toFun := fun h =>
       ⟨(h.1.elim (fun c => 1 - c.2) fun c => (show Fin 0 from c.1).elim0 : Fin 2), by
         rcases h with ⟨⟨w, c⟩ | ⟨d, _⟩, _⟩
         · rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) c with rfl | rfl <;> rfl
         · exact (show Fin 0 from d).elim0⟩
     invFun := fun c => ⟨Sum.inl ⟨0, (1 - c.1 : Fin 2)⟩, rfl⟩
     left_inv := by
       rintro ⟨⟨w, c⟩ | ⟨d, _⟩, _⟩
       · obtain rfl : w = 0 := Subsingleton.elim _ _
         rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) c with rfl | rfl <;> rfl
       · exact (show Fin 0 from d).elim0
     right_inv := by
       rintro ⟨c, _⟩
       rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) c with rfl | rfl <;> rfl }, by
    rintro ⟨⟨w, c⟩ | ⟨d, _⟩, _⟩
    · rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) c with rfl | rfl
      exacts [⟨(), r, Or.inl ⟨rfl, rfl⟩⟩, ⟨(), s, Or.inr ⟨rfl, rfl⟩⟩]
    · exact (show Fin 0 from d).elim0⟩

/-- The leaf `A` can only carry `z^r` and the leaf `B` only `z⁺_s`. -/
theorem card_decoration_leaf : Fintype.card (leafGraph W θ r s u v).Decoration = 1 := by
  refine Fintype.card_eq_one_iff.2 ⟨leafDecoration W θ r s u v, fun δ => Subtype.ext (Equiv.ext
    fun h => Subtype.ext ?_)⟩
  have hc : ∀ c : Fin 2, (∃ i r', h.1.field = Sum.inl i ∧ ((residualPair W r s u v).get c).1 =
      Sum.inl (true, i, r') ∨ h.1.field = Sum.inr i ∧ ((residualPair W r s u v).get c).1 =
        Sum.inl (false, i, r')) → c = ((leafDecoration W θ r s u v).1 h).1 := by
    rcases h with ⟨⟨w, d⟩ | ⟨d, _⟩, e⟩
    · rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) d with rfl | rfl
      · refine Fin.cases ?_ (Fin.cases (fun _ => rfl) fun d => d.elim0)
        rintro ⟨i, r', ⟨-, h⟩ | ⟨h, -⟩⟩
        · exact absurd (congrArg Prod.fst (Sum.inl.inj h)) Bool.false_ne_true
        · exact (Sum.inl_ne_inr h).elim
      · refine Fin.cases (fun _ => rfl) (Fin.cases ?_ fun d => d.elim0)
        rintro ⟨i, r', ⟨h, -⟩ | ⟨-, h⟩⟩
        · exact (Sum.inr_ne_inl h).elim
        · exact absurd (congrArg Prod.fst (Sum.inl.inj h)) Bool.false_ne_true.symm
    · exact (show Fin 0 from d).elim0
  exact hc _ (δ.2 h)

theorem sign_leaf : (leafGraph W θ r s u v).sign = 1 := by
  have h : (leafGraph W θ r s u v).sign = reorderingSign (leafGraph W θ r s u v).factorDegree
      [Sum.inl (Sum.inl 0), Sum.inr (Sum.inl ⟨0, (0 : Fin 2)⟩), Sum.inr (Sum.inl ⟨0, (1 : Fin 2)⟩)]
      [Sum.inl (Sum.inl 0), Sum.inr (Sum.inl ⟨0, (0 : Fin 2)⟩),
        Sum.inr (Sum.inl ⟨0, (1 : Fin 2)⟩)] := rfl
  rw [h, reorderingSign]
  simp [sortingSign, sortingParity]

theorem graphFactors_leaf (x : Fin 1 → P.M)
    (y : Fin (boundaryVertices (residualPair W r s u v)).length → P.N) :
    W.graphFactors (leafDecoration W θ r s u v) x y =
      [(bulkFactor 0 (θ.1.1 (x 0)), none),
        (bulkFactor 0 (u • (W.chi r).1 (x 0)),
          some (1 : Fin 2)),
        (bulkFactor 0 (v • (W.chiDual s).1 (x 0)),
          some (0 : Fin 2))] := rfl

/-- Pulling back a product of three forms with two scalars. -/
theorem wedgeValue_three {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q r : ℕ} (a : E [⋀^Fin p]→L[ℝ] ℝ)
    (b : E [⋀^Fin q]→L[ℝ] ℝ) (c : E [⋀^Fin r]→L[ℝ] ℝ) (u v : ℝ) (f : F →L[ℝ] E) {N : ℕ}
    (w : Fin N → F) :
    wedgeValue [⟨p, a.compContinuousLinearMap f⟩, ⟨q, (u • b).compContinuousLinearMap f⟩,
      ⟨r, (v • c).compContinuousLinearMap f⟩] w =
        u * v * wedgeValue [⟨p, a⟩, ⟨q, b⟩, ⟨r, c⟩] fun i => f (w i) := by
  have h := wedgeValue_map_comp [(⟨p, a⟩ : HomForm E), ⟨q, u • b⟩, ⟨r, v • c⟩] f w
  have h1 := wedgeValue_smul [(⟨p, a⟩ : HomForm E)] [⟨r, v • c⟩] u b fun i => f (w i)
  have h2 := wedgeValue_smul [(⟨p, a⟩ : HomForm E), ⟨q, b⟩] [] v c fun i => f (w i)
  exact h.trans (h1.trans ((congrArg (u * ·) h2).trans (mul_assoc _ _ _).symm))

/-- **The form of a vertex `θ A B` with two leaves** is the product of `θ` and the residual fields,
with the sign of exchanging their parameters. -/
theorem graphForm_leaf (x : Fin 1 → P.M)
    (y : Fin (boundaryVertices (residualPair W r s u v)).length → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n 1 _) :
    formValue (W.graphForm (leafGraph W θ r s u v) (leafDecoration W θ r s u v) x y) w =
      (-1) ^ (n * (W.deg r + W.deg s + 1) + W.deg s) *
        (u * v * wedgeValue [⟨1, θ.1.1 (x 0)⟩, ⟨W.deg r, (W.chi r).1 (x 0)⟩,
          ⟨n + 1 - W.deg s, (W.chiDual s).1 (x 0)⟩] fun i => (w i).1 0) := by
  have hv := wedgeValue_three (θ.1.1 (x 0) : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 1]→L[ℝ] ℝ)
    ((W.chi r).1 (x 0)) ((W.chiDual s).1 (x 0)) u v (bulkVector 0) w
  refine (formValue_graphForm_of_factors W _ x y (sign_leaf W θ r s u v)
    (graphFactors_leaf W θ r s u v x y)
      (σ := (-1) ^ (n * (W.deg r + W.deg s + 1) + W.deg s)) ?_ w).trans
        (congrArg₂ (· * ·) (by push_cast; rfl) hv)
  have h2 : sortingSign [(1 - (W.deg r : ℤ), 1), ((W.deg s : ℤ) - 2, 0)] =
      ((1 - (W.deg r : ℤ)) * (W.deg s - 2)).negOnePow := by
    simp [sortingSign, sortingParity]
  have h3 : (-1 : ℤˣ) ^ (n * (W.deg r + W.deg s + 1) + W.deg s) =
      ((n * (W.deg r + W.deg s + 1) + W.deg s : ℕ) : ℤ).negOnePow := by
    rw [Int.negOnePow_def, zpow_natCast]
  refine (one_mul _).trans ?_
  show ((1 : ℤ) * ((1 - W.deg r) + ((W.deg s - 2) + 0)) + ((W.deg r : ℤ) * ((W.deg s - 2) + 0) +
    (((n + 1 - W.deg s : ℕ) : ℤ) * 0 + 0)) + ((1 * (n + 1) + 0 * n : ℕ) : ℤ) *
      (0 + ((1 - (W.deg r : ℤ)) + ((W.deg s - 2) + 0)))).negOnePow *
        sortingSign [(1 - (W.deg r : ℤ), 1), ((W.deg s : ℤ) - 2, 0)] = _
  rw [h2, h3, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  refine (congrArg Even ?_).mpr (even_two_mul (W.deg s - W.deg r - 2 - n * (W.deg r + 1) : ℤ))
  push_cast
  ring

end Leaves

/-! ### A form below the top degree -/

section Source

variable (θ : LinearMap.ker (Manifold.extDerivLinear (𝓡∂ (n + 1)) P.M n))

/-- The theory with the interaction `θ A` for a closed form `θ` of degree `n`. -/
abbrev source : BFLikeTheory n P.M (1 : Unit → ℤ) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 1
  field _ := ![Sum.inl ()]
  coeffDegree _ := n
  coeff _ := θ.1.1
  degree_eq _ := by simp [shiftedDegree]
  isSmooth _ := θ.1.2
  closed _ := θ.2
  masterEquation _ _ _ _ := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ =>
      if_neg fun ⟨⟨_, _, h⟩, _⟩ => by
        obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact Sum.inl_ne_inr h

variable (r : W.Res) (u : ℝ)

/-- The residual field `u z^r`. -/
abbrev residualSingle : List (W.fields Unit).Point :=
  [⟨Sum.inl (true, (), r), u⟩]

/-- The graph with the vertex `θ A` and no edge. -/
def sourceGraph : FeynmanGraph (source θ) 1 (boundaryWord (residualSingle W r u)) where
  monomial _ := ()
  word_ne_nil := Supplements.boundaryWord_ne_nil _
  partner _ := none
  partner_partner e := (Option.some_ne_none _ e.symm).elim
  field_partner e := (Option.some_ne_none _ e.symm).elim
  vertex_partner e := (Option.some_ne_none _ e.symm).elim

/-- The leaf carries `z^r`. -/
def sourceDecoration : (sourceGraph W θ r u).Decoration :=
  ⟨{ toFun := fun _ => ⟨(0 : Fin 1), rfl⟩
     invFun := fun _ => ⟨Sum.inl ⟨0, (0 : Fin 1)⟩, rfl⟩
     left_inv := by
       rintro ⟨⟨v, c⟩ | ⟨d, _⟩, _⟩
       · obtain rfl : v = 0 := Subsingleton.elim _ _
         obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
         rfl
       · exact (show Fin 0 from d).elim0
     right_inv := by
       rintro ⟨c, _⟩
       obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
       rfl }, by
    rintro ⟨⟨v, c⟩ | ⟨d, _⟩, _⟩
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨(), r, Or.inl ⟨rfl, rfl⟩⟩
    · exact (show Fin 0 from d).elim0⟩

theorem sign_source : (sourceGraph W θ r u).sign = 1 := by
  have h : (sourceGraph W θ r u).sign = reorderingSign (sourceGraph W θ r u).factorDegree
      [Sum.inl (Sum.inl 0), Sum.inr (Sum.inl ⟨0, (0 : Fin 1)⟩)]
      [Sum.inl (Sum.inl 0), Sum.inr (Sum.inl ⟨0, (0 : Fin 1)⟩)] := rfl
  rw [h, reorderingSign]
  simp [sortingSign, sortingParity]

theorem graphFactors_source (x : Fin 1 → P.M)
    (y : Fin (boundaryVertices (residualSingle W r u)).length → P.N) :
    W.graphFactors (sourceDecoration W θ r u) x y =
      [(bulkFactor 0 (θ.1.1 (x 0)), none),
        (bulkFactor 0 (u • (W.chi r).1 (x 0)), some (0 : Fin 1))] := rfl

/-- **The form of a vertex `θ A` with one leaf** is the product of `θ` and the residual field, of
degree `n` and more, and not only its part of top degree. -/
theorem graphForm_source (x : Fin 1 → P.M)
    (y : Fin (boundaryVertices (residualSingle W r u)).length → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n 1 _) :
    formValue (W.graphForm (sourceGraph W θ r u) (sourceDecoration W θ r u) x y) w =
      (-1) ^ (W.deg r + 1) *
        (u * wedgeValue [⟨n, θ.1.1 (x 0)⟩, ⟨W.deg r, (W.chi r).1 (x 0)⟩] fun i => (w i).1 0) := by
  have h1 := wedgeValue_map_comp
    [(⟨n, θ.1.1 (x 0)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))),
      ⟨W.deg r, u • (W.chi r).1 (x 0)⟩] (bulkVector 0) w
  have h2 := wedgeValue_smul [(⟨n, θ.1.1 (x 0)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] [] u
    ((W.chi r).1 (x 0)) fun i => (w i).1 0
  refine (formValue_graphForm_of_factors W _ x y (sign_source W θ r u)
    (graphFactors_source W θ r u x y) (σ := (-1) ^ (W.deg r + 1)) ?_ w).trans
      (congrArg₂ (· * ·) (by push_cast; rfl) (h1.trans h2))
  have h3 : (-1 : ℤˣ) ^ (W.deg r + 1) = ((W.deg r + 1 : ℕ) : ℤ).negOnePow := by
    rw [Int.negOnePow_def, zpow_natCast]
  have h4 : sortingSign [(1 - (W.deg r : ℤ), 0)] = 1 := by simp [sortingSign, sortingParity]
  refine (one_mul _).trans ?_
  show ((n : ℤ) * ((1 - W.deg r) + 0) + ((W.deg r : ℤ) * 0 + 0) +
    ((1 * (n + 1) + 0 * n : ℕ) : ℤ) * (0 + ((1 - (W.deg r : ℤ)) + 0))).negOnePow *
      sortingSign [(1 - (W.deg r : ℤ), 0)] = _
  rw [h3, h4, mul_one, Int.negOnePow_eq_iff]
  refine (congrArg Even ?_).mpr (even_two_mul (n * (1 - W.deg r) - W.deg r : ℤ))
  push_cast
  ring

end Source

/-! ### A vertex joined to the boundary -/

section Chain

variable {p q : ℕ} (a : sideForms n P.N P.aPart p) (b : sideForms n P.N P.aPartᶜ q)

/-- The boundary fields `𝔸` and `𝔹`. -/
abbrev boundaryPair : List (W.fields Unit).Point :=
  [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, p), a⟩,
    ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, q), b⟩]

/-- The half-edges of the vertex `θ A B` and of the boundary fields: for `true` the fields `A`, at
the bulk vertex for `true` and at `𝔹` for `false`, and for `false` the fields `B`. -/
def chainHalf (isA atBulk : Bool) : FeynmanGraph.HalfEdge (mass θ) (fun _ : Fin 1 => ())
    (boundaryWord (boundaryPair W a b)) :=
  bif atBulk then Sum.inl ⟨0, bif isA then (0 : Fin 2) else (1 : Fin 2)⟩
  else bif isA then Sum.inr ⟨(1 : Fin 2), (0 : Fin 1)⟩ else Sum.inr ⟨(0 : Fin 2), (0 : Fin 1)⟩

theorem exists_chainHalf (h : FeynmanGraph.HalfEdge (mass θ) (fun _ : Fin 1 => ())
    (boundaryWord (boundaryPair W a b))) : ∃ s t, h = chainHalf W θ a b s t := by
  rcases h with ⟨v, c⟩ | ⟨d, c⟩
  · obtain rfl : v = 0 := Subsingleton.elim _ _
    rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) c with rfl | rfl
    exacts [⟨true, true, rfl⟩, ⟨false, true, rfl⟩]
  · revert c
    revert d
    refine Fin.cases ?_ (Fin.cases ?_ fun d => d.elim0) <;>
    · intro c
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      first | exact ⟨false, false, rfl⟩ | exact ⟨true, false, rfl⟩

/-- The graph in which the fields of the vertex `θ A B` are joined to `𝔸` and `𝔹`. -/
def chainGraph : FeynmanGraph (mass θ) 1 (boundaryWord (boundaryPair W a b)) where
  monomial _ := ()
  word_ne_nil := Supplements.boundaryWord_ne_nil _
  partner h := some (h.elim
    (fun c => if c.2 = (0 : Fin 2) then chainHalf W θ a b false false
      else chainHalf W θ a b true false)
    fun c => if c.1 = (0 : Fin 2) then chainHalf W θ a b true true
      else chainHalf W θ a b false true)
  partner_partner := by
    intro h h' e
    obtain rfl := Option.some.inj e
    obtain ⟨s, t, rfl⟩ := exists_chainHalf W θ a b h
    cases s <;> cases t <;> rfl
  field_partner := by
    intro h h' e
    obtain rfl := Option.some.inj e
    obtain ⟨s, t, rfl⟩ := exists_chainHalf W θ a b h
    cases s <;> cases t <;> rfl
  vertex_partner := by
    intro h h' e
    obtain rfl := Option.some.inj e
    obtain ⟨s, t, rfl⟩ := exists_chainHalf W θ a b h
    cases s <;> cases t
    exacts [Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inl_ne_inr, Sum.inr_ne_inl]

/-- It has no leaves. -/
def chainDecoration : (chainGraph W θ a b).Decoration :=
  ⟨{ toFun := fun h => (Option.some_ne_none _ h.2).elim
     invFun := fun c => (Fin.cases (fun h => (Option.some_ne_none _ h).elim)
       (Fin.cases (fun h => (Option.some_ne_none _ h).elim) fun d => d.elim0) :
         ∀ c : Fin 2, CompositeIndex.block? ((boundaryPair W a b).get c).1 = none → _) c.1 c.2
     left_inv := fun h => (Option.some_ne_none _ h.2).elim
     right_inv := fun c => (Fin.cases (fun h => (Option.some_ne_none _ h).elim)
       (Fin.cases (fun h => (Option.some_ne_none _ h).elim) fun d => d.elim0) :
         ∀ (c : Fin 2) (_ : CompositeIndex.block? ((boundaryPair W a b).get c).1 = none), _)
           c.1 c.2 }, fun h => (Option.some_ne_none _ h.2).elim⟩

theorem sign_chain : (chainGraph W θ a b).sign = -1 := by
  let key : (chainGraph W θ a b).ActionFactor → ℕ
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr c) => c + 1
    | Sum.inr (Sum.inl h) => 3 * (h.2 : ℕ) + 3
    | Sum.inr (Sum.inr h) => h.1 + 4
  have h : (chainGraph W θ a b).sign =
      sortingSign [((1 : ℤ), 0), (1, 3), ((n : ℤ) - 1, 6), (compositeDegree n true 1, 1),
        ((n : ℤ) - 1, 4), (compositeDegree n false 1, 2), (1, 5)] :=
    reorderingSign_eq (chainGraph W θ a b).factorDegree
      (L := [Sum.inl (Sum.inl 0), Sum.inr (chainHalf W θ a b true true),
        Sum.inr (chainHalf W θ a b false true), Sum.inl (Sum.inr (0 : Fin 2)),
        Sum.inr (chainHalf W θ a b false false), Sum.inl (Sum.inr (1 : Fin 2)),
        Sum.inr (chainHalf W θ a b true false)])
      (L' := [Sum.inl (Sum.inl 0), Sum.inl (Sum.inr (0 : Fin 2)), Sum.inl (Sum.inr (1 : Fin 2)),
        Sum.inr (chainHalf W θ a b true true), Sum.inr (chainHalf W θ a b false false),
        Sum.inr (chainHalf W θ a b true false), Sum.inr (chainHalf W θ a b false true)])
      key (show [0, 1, 2, 3, 4, 5, 6].Pairwise (· < ·) by decide) (by
        simp only [List.cons_subset, List.mem_cons, true_or, or_true, and_self, List.nil_subset])
  have h1 : sortingParity [((1 : ℤ), 0), (1, 3), ((n : ℤ) - 1, 6), (compositeDegree n true 1, 1),
      ((n : ℤ) - 1, 4), (compositeDegree n false 1, 2), (1, 5)] =
        1 + ((n : ℤ) * (n - 1) + 2 * (n * (n - 1))) := by
    simp [sortingParity, compositeDegree]
    ring
  rw [h, sortingSign, h1, Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_even _
    (.add (by simpa using Int.even_mul_pred_self n) (even_two_mul _)), mul_one]

theorem graphFactors_chain (x : Fin 1 → P.M)
    (y : Fin (boundaryVertices (boundaryPair W a b)).length → P.N) :
    W.graphFactors (chainDecoration W θ a b) x y =
      [(bulkFactor 0 (θ.1.1 (x 0)), none),
        (boundaryFactor (0 : Fin 2) (a.1 (y (0 : Fin 2))),
          some (0 : Fin 2)),
        (boundaryFactor (1 : Fin 2) (b.1 (y (1 : Fin 2))),
          some (1 : Fin 2)),
        (edgeFactor W (x 0) (P.incl (y (0 : Fin 2))) (bulkVector 0)
          (inclVector (y (0 : Fin 2)) (0 : Fin 2)), none),
        (edgeFactor W (P.incl (y (1 : Fin 2))) (x 0) (inclVector (y (1 : Fin 2)) (1 : Fin 2))
          (bulkVector 0), none)] := rfl

/-- **The form of a vertex `θ A B` joined to the boundary fields `𝔸` and `𝔹`** is the product of
`θ`, the boundary fields and the propagators from the vertex to `𝔸` and from `𝔹` to the vertex, with
the sign minus if it has top degree. -/
theorem graphForm_chain (x : Fin 1 → P.M)
    (y : Fin (boundaryVertices (boundaryPair W a b)).length → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n 1 _) :
    formValue (W.graphForm (chainGraph W θ a b) (chainDecoration W θ a b) x y) w =
      (-1) ^ ((n + p) * (q + 1) + 1) * wedgeValue
        [bulkFactor 0 (θ.1.1 (x 0)),
          boundaryFactor (0 : Fin 2) (a.1 (y (0 : Fin 2))),
          boundaryFactor (1 : Fin 2) (b.1 (y (1 : Fin 2))),
          edgeFactor W (x 0) (P.incl (y (0 : Fin 2))) (bulkVector 0)
            (inclVector (y (0 : Fin 2)) (0 : Fin 2)),
          edgeFactor W (P.incl (y (1 : Fin 2))) (x 0) (inclVector (y (1 : Fin 2)) (1 : Fin 2))
            (bulkVector 0)] w := by
  refine (formValue_graphForm_of_factors W _ x y (sign_chain W θ a b)
    (graphFactors_chain W θ a b x y) (σ := (-1) ^ ((n + p) * (q + 1) + 1)) ?_ w).trans
      (congrArg (· * _) (by push_cast; rfl))
  have h3 : compositeDegree n true 1 = 1 := by simp [compositeDegree]
  have h4 : compositeDegree n false 1 = n - 1 := by simp [compositeDegree]
  have h5 : sortingSign [(compositeDegree n true 1 - (p : ℤ), 0),
      (compositeDegree n false 1 - (q : ℤ), 1)] = 1 := by
    simp [sortingSign, sortingParity]
  have h6 : (-1 : ℤˣ) ^ ((n + p) * (q + 1) + 1) =
      -1 * (((n + p) * (q + 1) : ℕ) : ℤ).negOnePow := by
    rw [Int.negOnePow_def, zpow_natCast, pow_succ, mul_comm]
  rw [h6]
  refine congrArg (-1 * ·) ?_
  show (((1 : ℕ) : ℤ) * ((compositeDegree n true 1 - p) +
    ((compositeDegree n false 1 - q) + (0 + (0 + 0)))) +
      ((p : ℤ) * ((compositeDegree n false 1 - q) + (0 + (0 + 0))) + ((q : ℤ) * (0 + (0 + 0)) +
        ((n : ℤ) * (0 + 0) + ((n : ℤ) * 0 + 0)))) +
          ((1 * (n + 1) + 2 * n : ℕ) : ℤ) * (0 + ((compositeDegree n true 1 - p) +
            ((compositeDegree n false 1 - q) + (0 + (0 + 0)))))).negOnePow *
              sortingSign [(compositeDegree n true 1 - (p : ℤ), 0),
                (compositeDegree n false 1 - (q : ℤ), 1)] = _
  rw [h5, mul_one, h4, h3, Int.negOnePow_eq_iff]
  refine (congrArg Even ?_).mpr ((Int.even_mul_pred_self (n : ℤ)).add
    (even_two_mul (n ^ 2 + n - 2 * p - q - p * q - n * p - 2 * n * q : ℤ)))
  push_cast
  ring

end Chain

/-! ### A composite boundary field -/

section Composite

variable {ι : Type} (V : BFLikeTheory n P.M (1 : ι → ℤ)) (i j : ι)
  (a a' : sideForms n P.N P.aPart 0) (b : sideForms n P.N P.aPartᶜ n)

/-- The boundary fields `𝔸^i`, `𝔸^j` and `[𝔹_i 𝔹_j]`. -/
abbrev boundaryTriple : List (W.fields ι).Point :=
  [⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, 0), a⟩,
    ⟨Sum.inr (true, ⟨[j], List.cons_ne_nil _ _⟩, 0), a'⟩,
    ⟨Sum.inr (false, ⟨[i, j], List.cons_ne_nil _ _⟩, n), b⟩]

/-- The half-edges: for `true` those of the composite field, for `false` the other halves of their
edges. -/
def compositeHalf (c : Bool) (d : Fin 2) :
    FeynmanGraph.HalfEdge V (Fin.elim0 : Fin 0 → V.Monomial)
      (boundaryWord (boundaryTriple W i j a a' b)) :=
  bif c then Sum.inr ⟨(2 : Fin 3), d⟩
  else if d = 0 then Sum.inr ⟨(0 : Fin 3), (0 : Fin 1)⟩ else Sum.inr ⟨(1 : Fin 3), (0 : Fin 1)⟩

theorem exists_compositeHalf (h : FeynmanGraph.HalfEdge V (Fin.elim0 : Fin 0 → V.Monomial)
    (boundaryWord (boundaryTriple W i j a a' b))) :
    ∃ c d, h = compositeHalf W V i j a a' b c d := by
  rcases h with ⟨v, _⟩ | ⟨d, c⟩
  · exact v.elim0
  · revert c
    revert d
    refine Fin.cases (fun c => ⟨false, 0, ?_⟩) (Fin.cases (fun c => ⟨false, 1, ?_⟩)
      (Fin.cases (fun c => ⟨true, c, rfl⟩) fun d => d.elim0)) <;>
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- The graph in which the letters of `[𝔹_i 𝔹_j]` are joined to `𝔸^i` and `𝔸^j`. -/
def compositeGraph : FeynmanGraph V 0 (boundaryWord (boundaryTriple W i j a a' b)) where
  monomial := Fin.elim0
  word_ne_nil := Supplements.boundaryWord_ne_nil _
  partner h := some (h.elim (fun c => c.1.elim0) fun c =>
    if c.1 = (0 : Fin 3) then compositeHalf W V i j a a' b true 0
    else if c.1 = (1 : Fin 3) then compositeHalf W V i j a a' b true 1
    else compositeHalf W V i j a a' b false (if (c.2 : ℕ) = 0 then 0 else 1))
  partner_partner := by
    intro h h' e
    obtain rfl := Option.some.inj e
    obtain ⟨c, d, rfl⟩ := exists_compositeHalf W V i j a a' b h
    rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) d with rfl | rfl <;> cases c <;> rfl
  field_partner := by
    intro h h' e
    obtain rfl := Option.some.inj e
    obtain ⟨c, d, rfl⟩ := exists_compositeHalf W V i j a a' b h
    rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) d with rfl | rfl <;> cases c <;> rfl
  vertex_partner := by
    intro h h' e
    obtain rfl := Option.some.inj e
    obtain ⟨c, d, rfl⟩ := exists_compositeHalf W V i j a a' b h
    have h0 : (2 : Fin 3) ≠ 0 := by decide
    have h1 : (2 : Fin 3) ≠ 1 := by decide
    rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) d with rfl | rfl <;> cases c
    exacts [fun h => h0 (Sum.inr.inj h), fun h => h0 (Sum.inr.inj h).symm,
      fun h => h1 (Sum.inr.inj h), fun h => h1 (Sum.inr.inj h).symm]

/-- It has no leaves. -/
def compositeDecoration : (compositeGraph W V i j a a' b).Decoration :=
  ⟨{ toFun := fun h => (Option.some_ne_none _ h.2).elim
     invFun := fun c => (Fin.cases (fun h => (Option.some_ne_none _ h).elim)
       (Fin.cases (fun h => (Option.some_ne_none _ h).elim)
         (Fin.cases (fun h => (Option.some_ne_none _ h).elim) fun d => d.elim0)) : ∀ c : Fin 3,
          CompositeIndex.block? ((boundaryTriple W i j a a' b).get c).1 = none → _) c.1 c.2
     left_inv := fun h => (Option.some_ne_none _ h.2).elim
     right_inv := fun c => (Fin.cases (fun h => (Option.some_ne_none _ h).elim)
       (Fin.cases (fun h => (Option.some_ne_none _ h).elim)
         (Fin.cases (fun h => (Option.some_ne_none _ h).elim) fun d => d.elim0)) : ∀ (c : Fin 3)
          (_ : CompositeIndex.block? ((boundaryTriple W i j a a' b).get c).1 = none), _) c.1 c.2 },
    fun h => (Option.some_ne_none _ h.2).elim⟩

theorem edges_composite : (compositeGraph W V i j a a' b).edges =
    [(compositeHalf W V i j a a' b true 0, compositeHalf W V i j a a' b false 0),
      (compositeHalf W V i j a a' b true 1, compositeHalf W V i j a a' b false 1)] := rfl

theorem leaves_composite : (compositeGraph W V i j a a' b).leaves = [] := rfl

theorem sign_composite : (compositeGraph W V i j a a' b).sign = 1 := by
  let key : (compositeGraph W V i j a a' b).ActionFactor → ℕ
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr c) => c
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr h) => if (h.1 : ℕ) = 2 then 2 * (h.2 : ℕ) + 3 else 2 * (h.1 : ℕ) + 4
  have h : (compositeGraph W V i j a a' b).sign =
      reorderingSign (compositeGraph W V i j a a' b).factorDegree
        [Sum.inl (Sum.inr (0 : Fin 3)), Sum.inr (compositeHalf W V i j a a' b false 0),
          Sum.inl (Sum.inr (1 : Fin 3)), Sum.inr (compositeHalf W V i j a a' b false 1),
          Sum.inl (Sum.inr (2 : Fin 3)), Sum.inr (compositeHalf W V i j a a' b true 0),
          Sum.inr (compositeHalf W V i j a a' b true 1)]
        [Sum.inl (Sum.inr (0 : Fin 3)), Sum.inl (Sum.inr (1 : Fin 3)),
          Sum.inl (Sum.inr (2 : Fin 3)), Sum.inr (compositeHalf W V i j a a' b true 0),
          Sum.inr (compositeHalf W V i j a a' b false 0),
          Sum.inr (compositeHalf W V i j a a' b true 1),
          Sum.inr (compositeHalf W V i j a a' b false 1)] := by
    unfold sign
    rw [edges_composite, leaves_composite]
    rfl
  have h0 := h.trans (reorderingSign_eq _ key
    (show [0, 1, 2, 3, 4, 5, 6].Pairwise (· < ·) by decide)
    (by simp only [List.cons_subset, List.mem_cons, true_or, or_true, and_self, List.nil_subset]))
  replace h0 : (compositeGraph W V i j a a' b).sign =
      sortingSign [(compositeDegree n true 1, 0), ((n : ℤ) - 1, 4), (compositeDegree n true 1, 1),
        ((n : ℤ) - 1, 6), (compositeDegree n false 2, 2), (1, 3), (1, 5)] := h0
  have h1 : sortingParity [(compositeDegree n true 1, 0), ((n : ℤ) - 1, 4),
      (compositeDegree n true 1, 1), ((n : ℤ) - 1, 6), (compositeDegree n false 2, 2), (1, 3),
      (1, 5)] = 2 * (((n : ℤ) - 1) * n) := by
    simp [sortingParity, compositeDegree]
    ring
  rw [h0, sortingSign, h1, Int.negOnePow_even _ (even_two_mul _)]

theorem graphFactors_composite (x : Fin 0 → P.M)
    (y : Fin (boundaryVertices (boundaryTriple W i j a a' b)).length → P.N) :
    W.graphFactors (compositeDecoration W V i j a a' b) x y =
      [(boundaryFactor (0 : Fin 3) (a.1 (y (0 : Fin 3))),
          some (0 : Fin 3)),
        (boundaryFactor (1 : Fin 3) (a'.1 (y (1 : Fin 3))), some (1 : Fin 3)),
        (boundaryFactor (2 : Fin 3) (b.1 (y (2 : Fin 3))),
          some (2 : Fin 3)),
        (edgeFactor W (P.incl (y (2 : Fin 3))) (P.incl (y (0 : Fin 3)))
          (inclVector (y (2 : Fin 3)) (2 : Fin 3)) (inclVector (y (0 : Fin 3)) (0 : Fin 3)), none),
        (edgeFactor W (P.incl (y (2 : Fin 3))) (P.incl (y (1 : Fin 3)))
          (inclVector (y (2 : Fin 3)) (2 : Fin 3)) (inclVector (y (1 : Fin 3)) (1 : Fin 3)),
            none)] := by
  have h : (compositeDecoration W V i j a a' b).leaves = [] := rfl
  unfold ResidualSpace.graphFactors
  rw [edges_composite, h]
  rfl

/-- **The form of the edges from `[𝔹_i 𝔹_j]` to functions `𝔸^i` and `𝔸^j`** is the product of the
boundary fields and the propagators. -/
theorem graphForm_composite (x : Fin 0 → P.M)
    (y : Fin (boundaryVertices (boundaryTriple W i j a a' b)).length → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n 0 _) :
    formValue (W.graphForm (compositeGraph W V i j a a' b) (compositeDecoration W V i j a a' b)
      x y) w = wedgeValue
        [boundaryFactor (0 : Fin 3) (a.1 (y (0 : Fin 3))),
          boundaryFactor (1 : Fin 3) (a'.1 (y (1 : Fin 3))),
          boundaryFactor (2 : Fin 3) (b.1 (y (2 : Fin 3))),
          edgeFactor W (P.incl (y (2 : Fin 3))) (P.incl (y (0 : Fin 3)))
            (inclVector (y (2 : Fin 3)) (2 : Fin 3)) (inclVector (y (0 : Fin 3)) (0 : Fin 3)),
          edgeFactor W (P.incl (y (2 : Fin 3))) (P.incl (y (1 : Fin 3)))
            (inclVector (y (2 : Fin 3)) (2 : Fin 3)) (inclVector (y (1 : Fin 3)) (1 : Fin 3))]
        w := by
  refine (formValue_graphForm_of_factors W _ x y (sign_composite W V i j a a' b)
    (graphFactors_composite W V i j a a' b x y) (σ := 1) ?_ w).trans ?_
  swap
  · rw [Units.val_one, Int.cast_one, one_mul]
    rfl
  have h3 : compositeDegree n true 1 = 1 := by simp [compositeDegree]
  have h4 : compositeDegree n false 2 - (n : ℤ) = -2 := by
    simp [compositeDegree]
    ring
  have h5 : sortingSign [(compositeDegree n true 1 - ((0 : ℕ) : ℤ), 0),
      (compositeDegree n true 1 - ((0 : ℕ) : ℤ), 1), (compositeDegree n false 2 - (n : ℤ), 2)] =
        1 := by
    simp [sortingSign, sortingParity]
  refine (one_mul _).trans ?_
  show (((0 : ℕ) : ℤ) * ((compositeDegree n true 1 - (0 : ℕ)) + ((compositeDegree n false 2 - n) +
    (0 + (0 + 0)))) + (((0 : ℕ) : ℤ) * ((compositeDegree n false 2 - n) + (0 + (0 + 0))) +
      ((n : ℤ) * (0 + (0 + 0)) + ((n : ℤ) * (0 + 0) + ((n : ℤ) * 0 + 0)))) +
        ((0 * (n + 1) + 3 * n : ℕ) : ℤ) * ((compositeDegree n true 1 - (0 : ℕ)) +
          ((compositeDegree n true 1 - (0 : ℕ)) + ((compositeDegree n false 2 - n) +
            (0 + (0 + 0)))))).negOnePow *
              sortingSign [(compositeDegree n true 1 - ((0 : ℕ) : ℤ), 0),
                (compositeDegree n true 1 - ((0 : ℕ) : ℤ), 1),
                  (compositeDegree n false 2 - (n : ℤ), 2)] = 1
  rw [h5, h4, h3]
  simp

end Composite

end

end FieldTheoryResults.BVBFV.GraphSumSanity
