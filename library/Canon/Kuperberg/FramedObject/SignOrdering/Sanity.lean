/-
Tests for the canonical sign-ordering of the circles of a Heegaard diagram.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Canon.Kuperberg.FramedDiagram.Sanity
import Canon.Kuperberg.FramedObject.SignOrdering
import Canon.Kuperberg.FramedObject.SignOrdering.Witnesses.SurfaceCircles
import Canon.Lemmas.Kuperberg.CircleDirection
import Canon.Lemmas.Kuperberg.SignOrdering.RealHomology
import Canon.Lemmas.Kuperberg.SurfaceCircles
import Canon.Lemmas.Manifold3.CodeUnique
import Canon.Lemmas.Manifold3.HeegaardCodeOrder
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.Manifold3.HeegaardTurn
import Canon.Lemmas.Manifold3.PantsDegree
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for `Kuperberg.IsSignOrdered`

* Winding numbers: a closed curve has exactly one for a function which is continuous along it, and
  homotopic curves have the same; a curve run backwards has the opposite one.
* Intersection numbers do not depend on the names of the crossings.
* The order of the circles is canonical if their intersection matrix has a positive determinant, and
  for rational homology spheres of every genus only then; without circles it is canonical.
* Proposition 2.5 of the source, for all diagrams of smooth circles: exactly one of the two
  sign-orderings of the oriented circles is canonical. An order is canonical no more when one circle
  is run backwards, and it stays canonical when one circle is slid over another one, or replaced by
  a homologous one.
* The signs of the maps in the exact sequence of the source: another choice exchanges the two
  sign-orderings if the first Betti number of the manifold is odd, and otherwise changes nothing.
* The 3-sphere: the order of the two circles on the Clifford torus is canonical for the standard
  orientation; it is not for the opposite orientation, and not when one of the circles is run
  backwards; it is when both are.
* The product of the 2-sphere and the circle: the circles are homologous and do not meet; their
  order is canonical when they run in the same direction and not when they run in opposite
  directions.
-/

namespace Kuperberg

open scoped Manifold ContDiff Real Matrix
open Set Metric Manifold3

section Winding

variable {M : Type*} [TopologicalSpace M] {f : M → Circle} {c : Circle → M} {w w' : ℤ}

omit [TopologicalSpace M] in
/-- Property. A closed curve has at most one winding number for a circle-valued function. -/
theorem HasWinding.unique (h : HasWinding f c w) (h' : HasWinding f c w') : w = w' := by
  obtain ⟨φ, hφ, hf, hw⟩ := h
  obtain ⟨φ', hφ', hf', hw'⟩ := h'
  have h0 : Circle.exp (φ 0 - φ' 0) = 1 := by
    rw [Circle.exp_sub, ← hf, ← hf', div_self']
  have key : φ = fun s => φ' s + (φ 0 - φ' 0) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq hφ (hφ'.add continuous_const) (funext fun s => ?_)
      0 (by ring)
    rw [Function.comp_apply, Function.comp_apply, Circle.exp_add, h0, mul_one, ← hf, ← hf']
  have h1 := congrFun key (2 * π)
  have h2 : (w : ℝ) = w' := by
    have h3 : 2 * π * (w : ℝ) = 2 * π * w' := by linarith
    exact mul_left_cancel₀ (by positivity) h3
  exact_mod_cast h2

omit [TopologicalSpace M] in
/-- Property. A closed curve which is run backwards has the opposite winding number. -/
theorem HasWinding.inv (h : HasWinding f c w) : HasWinding f (fun u => c u⁻¹) (-w) := by
  obtain ⟨φ, hφ, hf, hw⟩ := h
  have h1 : ∀ s, Circle.exp (φ (2 * π - s)) = f (c (Circle.exp s)⁻¹) := fun s => by
    rw [← hf, Circle.exp_sub, Circle.exp_two_pi, one_div]
  refine ⟨fun s => φ (2 * π - s), by fun_prop, fun s => (h1 s).symm, ?_⟩
  simp only [sub_self, sub_zero, hw]
  push_cast
  ring

omit [TopologicalSpace M] in
/-- Property. The winding number along a closed curve which is run in the direction `σ`. -/
theorem HasWinding.zpow (h : HasWinding f c w) (σ : ℤˣ) :
    HasWinding f (fun u => c (u ^ (σ : ℤ))) (σ * w) := by
  rcases comp_zpow_unit c σ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rw [h1]
  · simpa using h
  · simpa using h.inv

omit [TopologicalSpace M] in
/-- Property. The winding number along a closed curve, from the one along the curve run in the
direction `σ`. -/
theorem HasWinding.of_zpow {σ : ℤˣ} (h : HasWinding f (fun u => c (u ^ (σ : ℤ))) w) :
    HasWinding f c (σ * w) := by
  have hσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  simpa only [← zpow_mul, hσ, zpow_one] using h.zpow σ

omit [TopologicalSpace M] in
/-- The winding number of a function along a closed curve is the degree of its values. -/
theorem hasWinding_iff_eq_degree (u : C(Circle, Circle)) (h : ∀ s, f (c s) = u s) :
    HasWinding f c w ↔ w = Circle.degree u := by
  constructor
  · rintro ⟨φ, hφ, hf, hw⟩
    exact (Circle.degree_eq_of_lift hφ (fun s => (hf s).symm.trans (h _)) (t := 0)
      (by rw [zero_add, hw]; ring)).symm
  · rintro rfl
    obtain ⟨φ, hφ⟩ := Circle.exists_lift u
    refine ⟨φ, φ.continuous, fun s => (h _).trans (hφ s).symm, ?_⟩
    have := Circle.lift_add_two_pi φ.continuous hφ 0
    rw [zero_add] at this
    rw [this]
    ring

/-- Property. The winding number is a homotopy invariant: closed curves `h t`, which run in a set
where the function `f` is continuous and depend continuously on `t`, have one winding number. -/
theorem exists_forall_hasWinding {R : Set M} (hf : ContinuousOn f R) {h : ℝ → Circle → M}
    (hh : Continuous fun p : ℝ × Circle => h p.1 p.2) (hR : ∀ t u, h t u ∈ R) :
    ∃ w : ℤ, ∀ t, HasWinding f (h t) w := by
  have hF : Continuous fun p : ℝ × ℝ => f (h p.1 (Circle.exp p.2)) :=
    hf.comp_continuous (hh.comp (continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd)))
      fun p => hR _ _
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨_, hF⟩
    ((0 : ℝ), (0 : ℝ)) (Complex.arg (f (h 0 (Circle.exp 0)))) (Circle.exp_arg _)
  have hφ' : ∀ t s, Circle.exp (φ (t, s)) = f (h t (Circle.exp s)) := fun t s => congrFun hφ (t, s)
  have h1 : Circle.exp (φ (0, 2 * π) - φ (0, 0)) = 1 := by
    rw [Circle.exp_sub, hφ', hφ', Circle.exp_two_pi, Circle.exp_zero, div_self']
  obtain ⟨w, hw⟩ := Circle.exp_eq_one.1 h1
  have key : (fun p : ℝ × ℝ => φ (p.1, p.2 + 2 * π)) =
      fun p => φ p + (φ (0, 2 * π) - φ (0, 0)) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun p => ?_)
      (0, 0) (by simp)
    rw [Function.comp_apply, Function.comp_apply, hφ', Circle.exp_add _ (φ (0, 2 * π) - _), h1,
      mul_one, hφ' p.1 p.2, Circle.exp_add, Circle.exp_two_pi, mul_one]
  refine ⟨w, fun t => ⟨fun s => φ (t, s), by fun_prop, fun s => (hφ' t s).symm, ?_⟩⟩
  have h2 := congrFun key (t, 0)
  simp only [zero_add] at h2
  show φ (t, 2 * π) = φ (t, 0) + 2 * π * w
  rw [h2, hw]
  ring

end Winding

section Code

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g c : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

/-- The determinant of the block of all indices is the determinant. -/
theorem det_toSquareBlockProp_of_forall (A : Matrix (Fin g) (Fin g) ℝ) {p : Fin g → Prop}
    [DecidablePred p] (hp : ∀ i, p i) : (A.toSquareBlockProp p).det = A.det :=
  Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv hp) A

/-- Property. If the intersection matrix of the circles has a positive determinant, their order is
canonical. -/
theorem isSignOrdered_of_det_pos (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (hd : 0 < (intersectionMatrix lower upper ε).det) : IsSignOrdered o H₁ H₂ α β := by
  refine ⟨c, lower, upper, ε, ∅, 1, 1, h, by simp, by simp, ?_⟩
  rwa [det_toSquareBlockProp_of_forall _ (by simp), Matrix.transpose_one, one_mul, mul_one]

/-- Value. Without circles the order is canonical. -/
theorem isSignOrdered_zero {α β : Fin 0 → Circle → M} (h : IsHeegaardSplitting 0 H₁ H₂) :
    IsSignOrdered o H₁ H₂ α β :=
  isSignOrdered_of_det_pos (h.isHeegaardCode_zero o α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0)
    (by simp)

/-- The intersection number of the two circles of a diagram of genus one is the sum of the signs of
all crossings. -/
theorem intersectionMatrix_fin_one {α β : Fin 1 → Circle → M} {lower upper : Fin 1 → List (Fin c)}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    intersectionMatrix lower upper ε 0 0 = ((∑ x, (ε x : ℤ) : ℤ) : ℝ) := by
  rw [intersectionMatrix, Matrix.of_apply, Finset.filter_true_of_mem fun x _ => ?_, Int.cast_sum]
  have hl := h.count_lower x
  have hu := h.count_upper x
  rw [List.ofFn_succ, List.ofFn_zero, List.flatten_singleton] at hl hu
  exact ⟨List.count_pos_iff.1 (by omega), List.count_pos_iff.1 (by omega)⟩

/-- The intersection matrix of the upper and the lower circles is the transpose. -/
theorem intersectionMatrix_swap :
    intersectionMatrix upper lower ε = (intersectionMatrix lower upper ε).transpose := by
  ext i j
  simp [intersectionMatrix, and_comm]

/-- The intersection matrix after the lower circles are run in the directions `σ`: the rows get the
signs `σ`. -/
theorem exists_isHeegaardCode_turn_lower (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (σ : Fin g → ℤˣ) : ∃ (lower' : Fin g → List (Fin c)) (ε' : Fin c → ℤˣ),
      IsHeegaardCode o H₁ H₂ (fun i u => α i (u ^ (σ i : ℤ))) β lower' upper ε' ∧
      intersectionMatrix lower' upper ε' =
        Matrix.diagonal (fun i => ((σ i : ℤ) : ℝ)) * intersectionMatrix lower upper ε := by
  obtain ⟨lower', ε', h', hl⟩ := h.turn_lower σ
  refine ⟨lower', ε', h', ?_⟩
  ext i j
  rw [Matrix.diagonal_mul, intersectionMatrix, intersectionMatrix, Matrix.of_apply, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => by rw [(hl i x).1]) fun x hx => ?_
  rw [(hl i x).2 (Finset.mem_filter.1 hx).2.1]
  push_cast
  rfl

/-- The intersection matrix after the circles are run in the directions `σ` and `τ`. -/
theorem exists_isHeegaardCode_turn (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (σ τ : Fin g → ℤˣ) : ∃ (lower' upper' : Fin g → List (Fin c)) (ε' : Fin c → ℤˣ),
      IsHeegaardCode o H₁ H₂ (fun i u => α i (u ^ (σ i : ℤ))) (fun j u => β j (u ^ (τ j : ℤ)))
        lower' upper' ε' ∧
      intersectionMatrix lower' upper' ε' = Matrix.diagonal (fun i => ((σ i : ℤ) : ℝ)) *
        intersectionMatrix lower upper ε * Matrix.diagonal (fun j => ((τ j : ℤ) : ℝ)) := by
  obtain ⟨lower', ε', h', hA'⟩ := exists_isHeegaardCode_turn_lower h σ
  obtain ⟨upper', ε'', h'', hA''⟩ := exists_isHeegaardCode_turn_lower h'.symm τ
  refine ⟨lower', upper', ε'', h''.symm, ?_⟩
  rw [← hA', intersectionMatrix_swap, hA'', Matrix.transpose_mul, Matrix.diagonal_transpose,
    intersectionMatrix_swap, Matrix.transpose_transpose]

/-- The change of the intersection matrix when circles are listed in the order `p` and run in the
directions `σ`. -/
noncomputable def rearrangement (p : Equiv.Perm (Fin g)) (σ : Fin g → ℤˣ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.diagonal (fun i => ((σ i : ℤ) : ℝ)) * p.permMatrix ℝ

/-- The determinant is the sign of the rearrangement. -/
theorem det_rearrangement (p : Equiv.Perm (Fin g)) (σ : Fin g → ℤˣ) :
    (rearrangement p σ).det = ((p.sign * ∏ i, σ i : ℤˣ) : ℤ) := by
  rw [rearrangement, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, mul_comm]
  push_cast
  rfl

/-- A rearrangement can be undone. -/
theorem det_rearrangement_ne_zero (p : Equiv.Perm (Fin g)) (σ : Fin g → ℤˣ) :
    (rearrangement p σ).det ≠ 0 := by
  rw [det_rearrangement]
  exact Int.cast_ne_zero.2 (Units.ne_zero _)

/-- The numbers of the rearranged circles. -/
theorem rearrangement_mulVec (p : Equiv.Perm (Fin g)) (σ : Fin g → ℤˣ) (a : Fin g → ℝ) :
    rearrangement p σ *ᵥ a = fun i => σ i * a (p i) := by
  ext i
  rw [rearrangement, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal]
  rfl

/-- The homology relations between the curves `α` and `β` in `R`, as pairs of coefficients. -/
def relations (R : Set M) (α β : Fin g → Circle → M) : Set ((Fin g → ℝ) × (Fin g → ℝ)) :=
  {p | AreHomologous R α β p.1 p.2}

omit [T2Space M] in
/-- The homologous combinations of the rearranged circles. -/
theorem mem_relations_rearranged_iff {R : Set M} {p q : Equiv.Perm (Fin g)} {σ τ : Fin g → ℤˣ}
    (x : (Fin g → ℝ) × (Fin g → ℝ)) :
    x ∈ relations R (fun i s => α (p i) (s ^ (σ i : ℤ))) (fun j s => β (q j) (s ^ (τ j : ℤ))) ↔
      (x.1 ᵥ* rearrangement p σ, x.2 ᵥ* rearrangement q τ) ∈ relations R α β := by
  have hsum : ∀ (p : Equiv.Perm (Fin g)) (σ : Fin g → ℤˣ) (u : Fin g → ℝ) (a : Fin g → ℤ),
      ∑ j, (u ᵥ* rearrangement p σ) j * a j = ∑ i, u i * (σ i * a (p i) : ℤ) := fun p σ u a => by
    refine (Matrix.dotProduct_mulVec u (rearrangement p σ) fun j => (a j : ℝ)).symm.trans ?_
    simp [rearrangement_mulVec, dotProduct]
  have hback : ∀ {γ : Fin g → Circle → M} {p : Equiv.Perm (Fin g)} {σ : Fin g → ℤˣ} {f : M → Circle}
      {a : Fin g → ℤ}, (∀ i, HasWinding f (fun s => γ (p i) (s ^ (σ i : ℤ))) (a i)) →
        ∃ a' : Fin g → ℤ, (∀ i, HasWinding f (γ i) (a' i)) ∧ ∀ i, a i = σ i * a' (p i) :=
    fun {γ p σ f a} ha => by
      have hσ : ∀ i, (σ i : ℤ) * σ i = 1 := fun i => by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      refine ⟨fun i => σ (p.symm i) * a (p.symm i), fun i => ?_, fun i => ?_⟩
      · have h1 := (ha (p.symm i)).zpow (σ (p.symm i))
        simpa only [← zpow_mul, hσ, zpow_one, Equiv.apply_symm_apply] using h1
      · beta_reduce
        rw [Equiv.symm_apply_apply, ← mul_assoc, hσ, one_mul]
  constructor
  · intro h f a b hf ha hb
    rw [hsum, hsum]
    exact h f _ _ hf (fun i => (ha (p i)).zpow (σ i)) fun j => (hb (q j)).zpow (τ j)
  · intro h f a b hf ha hb
    obtain ⟨a', ha', ha⟩ := hback ha
    obtain ⟨b', hb', hb⟩ := hback hb
    have h1 := h f a' b' hf ha' hb'
    rw [hsum, hsum] at h1
    simpa only [ha, hb] using h1

/-- The intersection matrix of the circles in another order and with other directions. -/
theorem exists_isHeegaardCode_rearranged (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (p q : Equiv.Perm (Fin g)) (σ τ : Fin g → ℤˣ) :
    ∃ (lower' upper' : Fin g → List (Fin c)) (ε' : Fin c → ℤˣ),
      IsHeegaardCode o H₁ H₂ (fun i s => α (p i) (s ^ (σ i : ℤ)))
        (fun j s => β (q j) (s ^ (τ j : ℤ))) lower' upper' ε' ∧
      intersectionMatrix lower' upper' ε' =
        rearrangement p σ * intersectionMatrix lower upper ε * (rearrangement q τ)ᵀ := by
  obtain ⟨lower', upper', ε', h', hA⟩ := exists_isHeegaardCode_turn (h.perm p q) σ τ
  refine ⟨lower', upper', ε', h', hA.trans ?_⟩
  have h1 : intersectionMatrix (fun i => lower (p i)) (fun j => upper (q j)) ε =
      p.permMatrix ℝ * intersectionMatrix lower upper ε * (q.permMatrix ℝ)ᵀ := by
    rw [PEquiv.toMatrix_toPEquiv_mul, ← Matrix.transpose_transpose (Matrix.submatrix _ _ _),
      ← Matrix.transpose_mul, PEquiv.toMatrix_toPEquiv_mul]
    rfl
  rw [h1, rearrangement, rearrangement, Matrix.transpose_mul, Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- Property (every Heegaard diagram). A canonical order stays canonical under an even change: the
circles are listed in the orders `p` and `q` and run in the directions `σ` and `τ`, and the product
of all signs is `1`. -/
theorem IsSignOrdered.rearranged (h : IsSignOrdered o H₁ H₂ α β) {p q : Equiv.Perm (Fin g)}
    {σ τ : Fin g → ℤˣ} (heven : (p.sign * ∏ i, σ i) * (q.sign * ∏ j, τ j) = 1) :
    IsSignOrdered o H₁ H₂ (fun i s => α (p i) (s ^ (σ i : ℤ)))
      (fun j s => β (q j) (s ^ (τ j : ℤ))) := by
  obtain ⟨c, lower, upper, ε, K, U, V, h, hUV, hK, hd⟩ := h
  obtain ⟨lower', upper', ε', h', hA⟩ := exists_isHeegaardCode_rearranged h p q σ τ
  have h1 : 1 * ((rearrangement p σ).det * (rearrangement q τ).det) = 1 := by
    rw [det_rearrangement, det_rearrangement, ← Int.cast_mul, ← Units.val_mul, heven]
    simp
  obtain ⟨K, U, V, hUV, hK, hd⟩ := (hasKernelSign_changeBases_iff
    (N := relations (H₁ ∩ H₂) α β) (N' := relations (H₁ ∩ H₂) _ _)
    (det_rearrangement_ne_zero p σ) (det_rearrangement_ne_zero q τ)
    mem_relations_rearranged_iff).2 ⟨K, U, V, by rwa [h1, one_mul], hK, hd⟩
  exact ⟨c, lower', upper', ε', K, U, V, h', by rwa [one_mul] at hUV, hK, by rwa [hA]⟩

end Code

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M}
  {g c c' : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {lower upper : Fin g → List (Fin c)}
  {ε : Fin c → ℤˣ} {lower' upper' : Fin g → List (Fin c')} {ε' : Fin c' → ℤˣ}

/-- Property. The intersection numbers of the circles are numbers of the diagram: they do not depend
on the names of the crossings. -/
theorem intersectionMatrix_unique (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (h' : IsHeegaardCode o H₁ H₂ α β lower' upper' ε') :
    intersectionMatrix lower' upper' ε' = intersectionMatrix lower upper ε := by
  obtain ⟨e, hl, hu, hε⟩ := h.exists_equiv h'
  ext i j
  rw [intersectionMatrix, intersectionMatrix, Matrix.of_apply, Matrix.of_apply]
  refine (Finset.sum_equiv e (fun x => ?_) fun x _ => ?_).symm
  · simp [hl, hu]
  · rw [hε]

/-- Value (every genus). Suppose the lower circles are independent of the upper circles on the
Heegaard surface: there are functions `f k`, which do not wind along the upper circles and whose
winding numbers `a k j` along the lower circles have a nonzero determinant. Then the order of the
circles is canonical exactly when their intersection matrix has a positive determinant. -/
theorem isSignOrdered_iff_det_pos (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    {f : Fin g → M → Circle} (hf : ∀ k, ContinuousOn (f k) (H₁ ∩ H₂))
    {a : Matrix (Fin g) (Fin g) ℤ} (ha : a.det ≠ 0) (hα : ∀ k j, HasWinding (f k) (α j) (a k j))
    (hβ : ∀ k j, HasWinding (f k) (β j) 0) :
    IsSignOrdered o H₁ H₂ α β ↔ 0 < (intersectionMatrix lower upper ε).det := by
  refine ⟨?_, isSignOrdered_of_det_pos h⟩
  rintro ⟨c', lower', upper', ε', K, U, V, h', hUV, hK, hd⟩
  have hK0 : ∀ i, i ∉ K := fun i hi => by
    have h1 : (a.map (Int.cast : ℤ → ℝ)).mulVec (U i) = 0 := funext fun k => by
      have h2 := hK i hi (f k) (a k) (fun _ => 0) (hf k) (hα k) (hβ k)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h2
    have h2 : U i = 0 := Matrix.eq_zero_of_mulVec_eq_zero (by
      have h3 := (Int.castRingHom ℝ).map_det a
      simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at h3
      rw [← h3]
      exact_mod_cast ha) h1
    rw [Matrix.det_eq_zero_of_row_eq_zero i (congrFun h2), zero_mul] at hUV
    exact lt_irrefl _ hUV
  rw [det_toSquareBlockProp_of_forall _ hK0, intersectionMatrix_unique h h', Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose] at hd
  refine (mul_pos_iff_of_pos_left hUV).1 ?_
  linarith

/-- Property (Proposition 2.5, under the same conditions). When the circles are run in the
directions `σ` and `τ`, the determinant gets the product of all signs as a factor: if one circle is
run backwards, the order which was canonical is not canonical any more. -/
theorem isSignOrdered_turn_iff (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    {f : Fin g → M → Circle} (hf : ∀ k, ContinuousOn (f k) (H₁ ∩ H₂))
    {a : Matrix (Fin g) (Fin g) ℤ} (ha : a.det ≠ 0) (hα : ∀ k j, HasWinding (f k) (α j) (a k j))
    (hβ : ∀ k j, HasWinding (f k) (β j) 0) (σ τ : Fin g → ℤˣ) :
    IsSignOrdered o H₁ H₂ (fun i u => α i (u ^ (σ i : ℤ))) (fun j u => β j (u ^ (τ j : ℤ))) ↔
      0 < (((∏ i, σ i) * ∏ j, τ j : ℤˣ) : ℤ) * (intersectionMatrix lower upper ε).det := by
  obtain ⟨lower', upper', ε', h', hA⟩ := exists_isHeegaardCode_turn h σ τ
  rw [isSignOrdered_iff_det_pos h' hf (a := a * Matrix.diagonal fun j => (σ j : ℤ)) ?_
    (fun k j => ?_) (fun k j => by simpa using (hβ k j).zpow (τ j)), hA, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  · push_cast
    rw [mul_right_comm]
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero ha (Finset.prod_ne_zero_iff.2 fun j _ => (σ j).ne_zero)
  · rw [Matrix.mul_diagonal, mul_comm]
    exact (hα k j).zpow (σ j)

/-- Value (genus one). Suppose some function on the Heegaard surface winds along the lower circle
and not along the upper circle. Then the order of the circles is canonical exactly when their
intersection number, the sum of the signs of the crossings, is positive. -/
theorem isSignOrdered_fin_one_iff {α β : Fin 1 → Circle → M} {lower upper : Fin 1 → List (Fin c)}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) {f : M → Circle}
    (hf : ContinuousOn f (H₁ ∩ H₂)) {a : ℤ} (ha : a ≠ 0) (hα : HasWinding f (α 0) a)
    (hβ : HasWinding f (β 0) 0) : IsSignOrdered o H₁ H₂ α β ↔ 0 < ∑ x, (ε x : ℤ) := by
  have h1 : (Matrix.of fun _ _ : Fin 1 => a).det ≠ 0 := by simpa using ha
  rw [isSignOrdered_iff_det_pos h (f := fun _ => f) (fun _ => hf) h1
    (fun _ j => by simpa [Subsingleton.elim j 0] using hα)
    (fun _ j => by simpa [Subsingleton.elim j 0] using hβ), Matrix.det_fin_one,
    intersectionMatrix_fin_one h]
  exact Int.cast_pos

end Unique

section Slide

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {R : Set M} {γ γ' : Fin g → Circle → M}

/-- A circle `γ j` of the family `γ` is *slid* over another circle `γ i` in the surface `R`: the old
circle `γ j`, the new circle `γ' j`, which runs in the same direction, and the circle `γ i` bound a
pair of pants in `R`. -/
def IsSlide (R : Set M) (γ γ' : Fin g → Circle → M) : Prop :=
  ∃ (i j : Fin g) (σ : ℤˣ) (P : C(discWithHoles 2, M)), i ≠ j ∧ range P ⊆ R ∧
    (∀ k, k ≠ j → γ' k = γ k) ∧ (∀ u, P (pantsOuter u) = γ' j u) ∧
    (∀ u, P (pantsInner₀ u) = γ j u) ∧ ∀ u, P (pantsInner₁ u) = γ i (u ^ (σ : ℤ))

/-- Property. A slide adds the class of one circle to that of another one or subtracts it. This
change of bases has the determinant `1`. -/
theorem IsSlide.exists_det_eq_one (h : IsSlide R γ γ') : ∃ P : Matrix (Fin g) (Fin g) ℝ,
    P.det = 1 ∧ ∀ k, AreHomologous R γ' γ (Pi.single k 1) (P k) := by
  obtain ⟨i, j, σ, P, hij, hP, hγ', h₂, h₀, h₁⟩ := h
  refine ⟨Matrix.transvection j i ((σ : ℤ) : ℝ), Matrix.det_transvection_of_ne _ _ hij.symm _,
    fun k f a b hf ha hb => ?_⟩
  have hsum : ∑ l, Matrix.transvection j i ((σ : ℤ) : ℝ) k l * b l =
      b k + if k = j then (σ * b i : ℤ) else 0 := by
    simp [Matrix.transvection, add_mul, Finset.sum_add_distrib, Matrix.one_apply,
      Matrix.single_apply, eq_comm, ite_and]
  rw [hsum]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have hak := ha k
  rcases eq_or_ne k j with rfl | hk
  · let F : C(discWithHoles 2, Circle) :=
      ⟨fun z => f (P z), hf.comp_continuous P.continuous fun z => hP (mem_range_self z)⟩
    have h3 := (hasWinding_iff_eq_degree (F.comp pantsOuter) fun u => congrArg f (h₂ u).symm).1 hak
    have h4 := (hasWinding_iff_eq_degree (F.comp pantsInner₀) fun u => congrArg f (h₀ u).symm).1
      (hb k)
    have h5 := (hasWinding_iff_eq_degree (F.comp pantsInner₁) fun u => congrArg f (h₁ u).symm).1
      ((hb i).zpow σ)
    rw [if_pos rfl, h3, degree_comp_pantsOuter, ← h4, ← h5]
    push_cast
    rfl
  · rw [hγ' k hk] at hak
    rw [if_neg hk, Int.cast_zero, add_zero, hak.unique (hb k)]

end Slide

section Smooth

open FloerTheory.AbsoluteGrading FloerAnalysis HeegaardFloer Topology

/-- Combinations of circles on a Riemann surface in `M` are homologous when their classes are
equal. -/
theorem areHomologous_iff {M : Type*} [TopologicalSpace M] {g : ℕ} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M} (hι : IsEmbedding ι)
    {a b : Fin g → Circle → S} {x y : S} (ha : IsAttachingFamily a x) (hb : IsAttachingFamily b y)
    {u v : Fin g → ℝ} :
    AreHomologous (range ι) (fun i => ι ∘ a i) (fun i => ι ∘ b i) u v ↔
      classSum ha u = classSum hb v := by
  have hw : ∀ {c : Fin g → Circle → S} {y : S} (hc : IsAttachingFamily c y) i {f : M → Circle}
      {w : C(S, Circle)}, (∀ x, f (ι x) = w x) → ∀ {n}, HasWinding f (ι ∘ c i) n ↔
        n = Circle.degree (w.comp (circleMap (hc.1 i))) := fun hc i f w hf n =>
    hasWinding_iff_eq_degree _ fun s => hf _
  rw [classSum_eq_classSum_iff]
  constructor
  · intro h w
    have hf : ∀ x, Function.extend ι w (fun _ => 1) (ι x) = w x := hι.injective.extend_apply _ _
    refine h (Function.extend ι w fun _ => 1) _ _ ?_ (fun j => (hw ha j hf).2 rfl)
      fun j => (hw hb j hf).2 rfl
    rw [continuousOn_iff_continuous_domRestrict]
    refine (w.continuous.comp hι.toHomeomorph.symm.continuous).congr fun y => ?_
    obtain ⟨x, hx⟩ := hι.toHomeomorph.surjective y
    rw [← hx, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (hf x).symm
  · intro h f a' b' hf ha' hb'
    have hc : Continuous (f ∘ ι) := hf.comp_continuous hι.continuous fun x => mem_range_self x
    simpa only [← (hw ha _ (w := ⟨f ∘ ι, hc⟩) fun _ => rfl).1 (ha' _),
      ← (hw hb _ (w := ⟨f ∘ ι, hc⟩) fun _ => rfl).1 (hb' _)] using h ⟨f ∘ ι, hc⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g c : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

omit [FiniteDimensional ℝ E] in
/-- The order of the circles is canonical exactly when their intersection matrix has a positive
sign on the homology relations. -/
theorem isSignOrdered_iff_hasKernelSign (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsSignOrdered o H₁ H₂ α β ↔
      HasKernelSign (intersectionMatrix lower upper ε) (relations (H₁ ∩ H₂) α β) 1 := by
  constructor
  · rintro ⟨c', lower', upper', ε', K, U, V, h', hUV, hK, hd⟩
    rw [intersectionMatrix_unique h h'] at hd
    exact ⟨K, U, V, by rwa [one_mul], hK, hd⟩
  · rintro ⟨K, U, V, hUV, hK, hd⟩
    exact ⟨c, lower, upper, ε, K, U, V, h, by rwa [one_mul] at hUV, hK, hd⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
  (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (α i))
  (hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (β i))

include hι hα hβ

/-- The circles on the Riemann surface, with their intersection matrix. -/
theorem exists_isAttachingFamily_intersectionMatrix
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    ∃ (a b : Fin g → Circle → S) (x y : S), IsAttachingFamily a x ∧
      IsAttachingFamily b y ∧ (fun i => ι ∘ a i) = α ∧ (fun i => ι ∘ b i) = β ∧
      IsTransversePair a b ∧
      ∀ i j, intersectionMatrix lower upper ε i j = algebraicIntersection (a i) (b j) := by
  obtain ⟨a, b, x, y, ha, hb, hαa, hβb, hab, hA⟩ := exists_isAttachingFamily_pair h hι hα hβ
  refine ⟨a, b, x, y, ha, hb, hαa, hβb, hab, fun i j => ?_⟩
  rw [intersectionMatrix, Matrix.of_apply, ← hA, Int.cast_sum]

/-- The homology relations match the kernels of the intersection matrix. -/
theorem exists_matchesKernels (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    ∃ N : Submodule ℝ ((Fin g → ℝ) × (Fin g → ℝ)),
      MatchesKernels (intersectionMatrix lower upper ε) N ∧
        relations (H₁ ∩ H₂) α β = N := by
  have hS := isOfType_of_isSurfaceComplexStructure hι
  have := hS.compactSpace
  obtain ⟨a, b, x, y, ha, hb, rfl, rfl, hab, hA⟩ :=
    exists_isAttachingFamily_intersectionMatrix hι hα hβ h
  refine ⟨homologousPairs ha hb, matchesKernels_homologousPairs hS ha hb hab hA, ?_⟩
  rw [← hι.range_eq]
  exact Set.ext fun p => areHomologous_iff hι.isEmbedding ha hb

/-- Property (Proposition 2.5). Exactly one of the two sign-orderings of the oriented circles is
canonical, and it is reversed with the direction of a circle: when the circles are listed in the
orders `p` and `q` and run in the directions `σ` and `τ`, an even change does not matter; by an odd
change a canonical order becomes one that is not canonical, and conversely. -/
theorem isSignOrdered_rearranged_iff (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (p q : Equiv.Perm (Fin g)) (σ τ : Fin g → ℤˣ) :
    IsSignOrdered o H₁ H₂ (fun i s => α (p i) (s ^ (σ i : ℤ)))
        (fun j s => β (q j) (s ^ (τ j : ℤ))) ↔
      (IsSignOrdered o H₁ H₂ α β ↔ (p.sign * ∏ i, σ i) * (q.sign * ∏ j, τ j) = 1) := by
  obtain ⟨lower', upper', ε', h', hA⟩ := exists_isHeegaardCode_rearranged h p q σ τ
  obtain ⟨N, hN, hN'⟩ := exists_matchesKernels hι hα hβ h
  have hp := det_rearrangement_ne_zero p σ
  have hq := det_rearrangement_ne_zero q τ
  rw [isSignOrdered_iff_hasKernelSign h', hA, hasKernelSign_changeBases_iff
    (N := relations (H₁ ∩ H₂) α β) hp hq mem_relations_rearranged_iff,
    isSignOrdered_iff_hasKernelSign h, hN', hN.hasKernelSign_mul_iff one_ne_zero
      (mul_ne_zero hp hq), det_rearrangement, det_rearrangement, ← Int.cast_mul, ← Units.val_mul,
    Int.cast_pos]
  refine iff_congr Iff.rfl ?_
  rcases Int.units_eq_one_or ((p.sign * ∏ i, σ i) * (q.sign * ∏ j, τ j)) with h | h <;> simp [h]

/-- Property (Proposition 2.5). The canonical order depends on the classes of the circles only: if
the circles of another diagram on the same surface are homologous to combinations of the old ones,
the order of the new circles agrees with that of the old circles when the determinants of the
coefficients have the same sign. -/
theorem isSignOrdered_iff_of_areHomologous (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    {c' : ℕ} {α' β' : Fin g → Circle → M} {lower' upper' : Fin g → List (Fin c')} {ε' : Fin c' → ℤˣ}
    (h' : IsHeegaardCode o H₁ H₂ α' β' lower' upper' ε')
    (hα' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (α' i))
    (hβ' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (β' i))
    {P Q : Matrix (Fin g) (Fin g) ℝ}
    (hP : ∀ i, AreHomologous (H₁ ∩ H₂) α' α (Pi.single i 1) (P i))
    (hQ : ∀ j, AreHomologous (H₁ ∩ H₂) β' β (Pi.single j 1) (Q j)) :
    IsSignOrdered o H₁ H₂ α' β' ↔ (IsSignOrdered o H₁ H₂ α β ↔ 0 < P.det * Q.det) := by
  have hS := isOfType_of_isSurfaceComplexStructure hι
  have := hS.compactSpace
  obtain ⟨N, hN, hN'⟩ := exists_matchesKernels hι hα hβ h
  obtain ⟨a, b, x, y, ha, hb, rfl, rfl, hab, hA⟩ :=
    exists_isAttachingFamily_intersectionMatrix hι hα hβ h
  obtain ⟨a', b', x', y', ha', hb', rfl, rfl, hab', hA'⟩ :=
    exists_isAttachingFamily_intersectionMatrix hι hα' hβ' h'
  simp only [← hι.range_eq, areHomologous_iff hι.isEmbedding ha' ha,
    areHomologous_iff hι.isEmbedding hb' hb] at hP hQ
  have hPd := det_ne_zero_of_classSum ha ha' hP
  have hQd := det_ne_zero_of_classSum hb hb' hQ
  rw [isSignOrdered_iff_hasKernelSign h', eq_mul_of_classSum hS ha hb hab hA ha' hb' hab' hA' hP hQ,
    hasKernelSign_changeBases_iff (N := N) hPd hQd fun p => ?_,
    hN.hasKernelSign_mul_iff one_ne_zero (mul_ne_zero hPd hQd), isSignOrdered_iff_hasKernelSign h,
    hN']
  rw [← hN', ← hι.range_eq]
  refine (areHomologous_iff hι.isEmbedding ha' hb').trans ?_
  rw [← classSum_vecMul ha ha' hP, ← classSum_vecMul hb hb' hQ]
  exact (areHomologous_iff hι.isEmbedding ha hb).symm

/-- Property (Proposition 2.5). The canonical order is preserved by the handle slide move, in which
one circle is slid over another circle of the same handlebody. -/
theorem isSignOrdered_slide_iff (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    {c' : ℕ} {α' β' : Fin g → Circle → M} {lower' upper' : Fin g → List (Fin c')} {ε' : Fin c' → ℤˣ}
    (h' : IsHeegaardCode o H₁ H₂ α' β' lower' upper' ε')
    (hα' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (α' i))
    (hβ' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (β' i))
    (hslide : IsSlide (H₁ ∩ H₂) α α' ∧ β' = β ∨ α' = α ∧ IsSlide (H₁ ∩ H₂) β β') :
    IsSignOrdered o H₁ H₂ α' β' ↔ IsSignOrdered o H₁ H₂ α β := by
  have hrefl : ∀ (γ : Fin g → Circle → M) k, AreHomologous (H₁ ∩ H₂) γ γ (Pi.single k 1)
      ((1 : Matrix (Fin g) (Fin g) ℝ) k) := fun γ k f a b _ ha hb => by
    simp [Matrix.one_apply, Pi.single_apply, (ha k).unique (hb k)]
  rcases hslide with ⟨h1, rfl⟩ | ⟨rfl, h1⟩ <;> obtain ⟨P, hP, h2⟩ := h1.exists_det_eq_one
  · rw [isSignOrdered_iff_of_areHomologous hι hα hβ h h' hα' hβ' h2 (hrefl _), hP]
    simp
  · rw [isSignOrdered_iff_of_areHomologous hι hα hβ h h' hα' hβ' (hrefl _) h2, hP]
    simp

end Smooth

section Clifford

/-- A function on the Clifford torus which winds once along the lower circle and not at all along
the upper circle: the direction of the first pair of coordinates. -/
theorem exists_hasWinding_clifford :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle,
      ContinuousOn f (cliffordLowerTorus ∩ cliffordUpperTorus) ∧
      HasWinding f cliffordLowerCircle 1 ∧ HasWinding f cliffordUpperCircle 0 := by
  refine ⟨fun x => Circle.exp (Complex.arg
    (((x : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) + (x : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I)),
    continuousOn_exp_arg (by fun_prop) fun x hx h0 => ?_, ?_, ?_⟩
  · have h00 : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by simpa using congrArg Complex.re h0
    have h01 : (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by simpa using congrArg Complex.im h0
    have h1 : (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := hx.2
    have h2 := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h2
    simp only [Real.norm_eq_abs, sq_abs, h00, h01] at h1 h2
    linarith
  · refine ⟨id, continuous_id, fun s => ?_, by simp⟩
    have h1 : ∀ u : Circle, (((cliffordLowerCircle u : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) +
        (cliffordLowerCircle u : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I) =
        ((√2)⁻¹ : ℝ) * (u : ℂ) := fun u => by
      refine Complex.ext ?_ ?_ <;> simp [cliffordLowerCircle, div_eq_inv_mul]
    beta_reduce
    rw [h1, Complex.arg_real_mul _ (by positivity), Circle.exp_arg, id]
  · refine ⟨fun _ => π, continuous_const, fun s => ?_, by simp⟩
    have h1 : (((cliffordUpperCircle (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) 0 : ℂ) +
        (cliffordUpperCircle (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I) =
        ((-1 / √2 : ℝ) : ℂ) := by
      simp [cliffordUpperCircle]
    beta_reduce
    rw [h1, Complex.arg_ofReal_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity))]

/-- The two circles on the Clifford torus cross once, with the sign `1`. -/
theorem isHeegaardCode_cliffordCircles :
    IsHeegaardCode (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
      (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
      (fun _ => [(0 : Fin 1)]) (fun _ => [(0 : Fin 1)]) (fun _ => 1) :=
  isHeegaardCode_clifford_exp_pi (fun _ _ => rfl) (fun _ _ => rfl)

/-- Example (the 3-sphere). The lower circle `u ↦ (u, -1) / √2` and the upper circle
`u ↦ (-1, u) / √2` on the Clifford torus cross once, with the sign `1` for the standard orientation:
this order is canonical. -/
theorem isSignOrdered_clifford :
    IsSignOrdered (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
      (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle) := by
  refine isSignOrdered_of_det_pos isHeegaardCode_cliffordCircles ?_
  rw [Matrix.det_fin_one, intersectionMatrix_fin_one isHeegaardCode_cliffordCircles]
  simp

/-- Fails. For the opposite orientation of the 3-sphere the crossing has the sign `-1`, and the
order of the same circles is not canonical. -/
theorem not_isSignOrdered_clifford_neg :
    ¬IsSignOrdered (-Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
      (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle) := by
  obtain ⟨f, hf, h1, h2⟩ := exists_hasWinding_clifford
  rw [isSignOrdered_fin_one_iff isHeegaardCode_cliffordCircles.neg_orientation hf one_ne_zero h1 h2]
  simp

/-- Fails. When the lower circle is run backwards, the order is not canonical. -/
theorem not_isSignOrdered_clifford_reverse :
    ¬IsSignOrdered (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
      (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹) (fun _ => cliffordUpperCircle) := by
  obtain ⟨f, hf, h1, h2⟩ := exists_hasWinding_clifford
  rw [isSignOrdered_fin_one_iff isHeegaardCode_cliffordCircles.reverse_lower hf (by decide) h1.inv
    h2]
  simp

/-- Fails. When the upper circle is run backwards, the order is not canonical. -/
theorem not_isSignOrdered_clifford_reverse_upper :
    ¬IsSignOrdered (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
      (fun _ : Fin 1 => cliffordLowerCircle) (fun _ u => cliffordUpperCircle u⁻¹) := by
  obtain ⟨f, hf, h1, h2⟩ := exists_hasWinding_clifford
  rw [isSignOrdered_fin_one_iff isHeegaardCode_cliffordCircles.symm.reverse_lower.symm hf
    one_ne_zero h1 h2.inv]
  simp

/-- Value. When both circles are run backwards, the order is canonical again. -/
theorem isSignOrdered_clifford_reverse_both :
    IsSignOrdered (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
      (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹) (fun _ u => cliffordUpperCircle u⁻¹) := by
  have h := isHeegaardCode_cliffordCircles.reverse_lower.symm.reverse_lower.symm
  refine isSignOrdered_of_det_pos h ?_
  rw [Matrix.det_fin_one, intersectionMatrix_fin_one h]
  simp

end Clifford

section SphereCircle

variable {a b : Circle} {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  (hab : a ≠ b)
  (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
  (hα₂ : ∀ i u, (α i u).2 = a)
  (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
  (hβ₂ : ∀ j u, (β j u).2 = b)
  (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))

include hab hα₁ hα₂ hβ₁ hβ₂

/-- Example (the product of the 2-sphere and the circle). The circles of the diagram of genus one
are two parallel equators, which do not meet and are homologous on the Heegaard surface. When they
run in the same direction, the order is canonical, for both orientations of the manifold. -/
theorem isSignOrdered_sphereCircle :
    IsSignOrdered o
      {p | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}
      α β := by
  have hcode := isHeegaardCode_sphereCircle hab o hα₁ hα₂ hβ₁ hβ₂ (X := Fin 0) Fin.elim0
  refine ⟨0, _, _, _, Finset.univ, 1, 1, hcode, by simp, fun i _ f v w hf hv hw => ?_, ?_⟩
  · have hc : Continuous fun u => (α 0 u).1 :=
      continuous_fst.comp (hcode.1.lower_isEmbedding 0).continuous
    obtain ⟨m, hm⟩ := exists_forall_hasWinding hf (h := fun t u => ((α 0 u).1, Circle.exp t))
      ((hc.comp continuous_snd).prodMk (Circle.exp.continuous.comp continuous_fst))
      (fun t u => by simp [hα₁])
    have h1 : v 0 = m := (hv 0).unique <| by
      have h := hm (Complex.arg a)
      rwa [show (fun u => ((α 0 u).1, Circle.exp (Complex.arg a))) = α 0 from
        funext fun u => Prod.ext rfl (by rw [hα₂, Circle.exp_arg])] at h
    have h2 : w 0 = m := (hw 0).unique <| by
      have h := hm (Complex.arg b)
      rwa [show (fun u => ((α 0 u).1, Circle.exp (Complex.arg b))) = β 0 from
        funext fun u => Prod.ext (Subtype.ext (by rw [hα₁, hβ₁]))
          (by rw [hβ₂, Circle.exp_arg])] at h
    simp [h1, h2]
  · have : IsEmpty {i : Fin 1 // i ∉ Finset.univ} := ⟨fun i => i.2 (Finset.mem_univ _)⟩
    rw [Matrix.det_isEmpty]
    exact one_pos

/-- Fails. When the two parallel circles run in opposite directions, the order is not canonical. -/
theorem not_isSignOrdered_sphereCircle_reverse :
    ¬IsSignOrdered o
      {p | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}
      (fun i u => α i u⁻¹) β := by
  rintro ⟨c, lower, upper, ε, K, U, V, h, hUV, hK, hd⟩
  rw [Matrix.det_fin_one, Matrix.det_fin_one] at hUV
  -- the circles do not meet, so there is no crossing
  have hc : IsEmpty (Fin c) := ⟨fun x => by
    obtain ⟨-, i, j, s, t, -, hcr, -⟩ := h
    have h1 := congrArg Prod.snd (hcr x).eq
    rw [hα₂, hβ₂] at h1
    exact hab h1⟩
  -- the equators wind once around the axis of the sphere
  let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → Circle := fun p =>
    Circle.exp (Complex.arg
      (((p.1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I))
  have hf : ContinuousOn f ({p | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} ∩
      {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}) :=
    continuousOn_exp_arg (by fun_prop) fun p hp h0 => by
      have h00 : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by simpa using congrArg Complex.re h0
      have h01 : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by simpa using congrArg Complex.im h0
      have h02 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := le_antisymm hp.1 hp.2
      have h1 := sphere_fin_three_sq p.1
      rw [h00, h01, h02] at h1
      norm_num at h1
  have hw : ∀ c : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      (∀ u, ((c u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0]) →
      HasWinding f c 1 := fun c hc => by
    refine ⟨id, continuous_id, fun s => ?_, by simp⟩
    have h1 : ∀ u : Circle, (((c u).1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        ((c u).1 : EuclideanSpace ℝ (Fin 3)) 1 * Complex.I = u := fun u => by
      rw [hc]
      simp
    show Circle.exp (Complex.arg _) = _
    rw [h1, Circle.exp_arg, id]
  by_cases h0 : (0 : Fin 1) ∈ K
  · have h1 := hK 0 h0 f (fun _ => -1) (fun _ => 1) hf (fun j => (hw _ (hα₁ j)).inv)
      (fun j => hw _ (hβ₁ j))
    have h2 : V 0 0 = -U 0 0 := by
      simp at h1
      linarith
    rw [h2] at hUV
    nlinarith [mul_self_nonneg (U 0 0)]
  · rw [det_toSquareBlockProp_of_forall _ (fun i => by rwa [Subsingleton.elim i 0])] at hd
    have h1 : intersectionMatrix lower upper ε = 0 := by
      ext i j
      simp [intersectionMatrix]
    rw [h1] at hd
    simp at hd

end SphereCircle

end Kuperberg

namespace Supplements.SignOrdering

open Kuperberg Manifold3 Set
open scoped Manifold ContDiff Real

section Homology

open StandardForms.Blanchfield
open scoped TensorProduct

/-- Property. The winding number is the degree of a self-map of the circle. -/
theorem hasWinding_iff_degree {M : Type*} {f : M → Circle} {c : Circle → M} {u : C(Circle, Circle)}
    (hu : ∀ z, u z = f (c z)) {w : ℤ} : HasWinding f c w ↔ Circle.degree u = w := by
  constructor
  · rintro ⟨φ, hφ, hf, hw⟩
    refine Circle.degree_eq_of_lift hφ (fun t => by rw [hu, hf]) (t := 0) ?_
    rw [zero_add, hw]
    ring
  · rintro rfl
    obtain ⟨F, hF⟩ := Circle.exists_lift u
    refine ⟨F, F.continuous, fun s => by rw [hF, hu], ?_⟩
    have h := Circle.lift_add_two_pi F.continuous hF 0
    rw [zero_add] at h
    rw [h]
    ring

/-- The functions on a surface in a manifold can be read on a copy of the surface. -/
theorem areHomologous_iff_degree {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] {R : Set M}
    {ι : S → M} (hι : Topology.IsEmbedding ι) (hR : range ι = R) {g : ℕ} {α β : Fin g → Circle → M}
    {a b : Fin g → C(Circle, S)} (ha : ∀ i u, ι (a i u) = α i u) (hb : ∀ i u, ι (b i u) = β i u)
    {u v : Fin g → ℝ} : AreHomologous R α β u v ↔ ∀ f : C(S, Circle),
      ∑ j, u j * Circle.degree (f.comp (a j)) = ∑ j, v j * Circle.degree (f.comp (b j)) := by
  subst hR
  constructor
  · intro h f
    have hext : ∀ x, Function.extend ι f 1 (ι x) = f x := fun x => hι.injective.extend_apply f 1 x
    refine h (Function.extend ι f 1) _ _ ?_
      (fun j => (hasWinding_iff_degree fun z => by rw [← ha, hext]; rfl).2 rfl)
      fun j => (hasWinding_iff_degree fun z => by rw [← hb, hext]; rfl).2 rfl
    rw [← image_univ, hι.isInducing.continuousOn_image_iff, continuousOn_univ]
    exact f.continuous.congr fun x => (hext x).symm
  · intro h f m n hf hm hn
    have h1 := h ⟨f ∘ ι, hf.comp_continuous hι.continuous mem_range_self⟩
    convert h1 using 4 with j _ j _
    · exact ((hasWinding_iff_degree fun z => by rw [← ha]; rfl).1 (hm j)).symm
    · exact ((hasWinding_iff_degree fun z => by rw [← hb]; rfl).1 (hn j)).symm

/-- Property. On a closed surface `R` two combinations of closed curves are homologous exactly when
their classes in the first singular homology `ℝ ⊗ H₁(R; ℤ)` with real coefficients are equal. -/
theorem areHomologous_iff_curveClass {M : Type} [TopologicalSpace M] {R : Set M} {k : ℕ}
    (hR : Surface.IsOfType R k 0 0) {g : ℕ} {α β : Fin g → Circle → M} {a b : Fin g → C(Circle, R)}
    (ha : ∀ i u, (a i u : M) = α i u) (hb : ∀ i u, (b i u : M) = β i u) {u v : Fin g → ℝ} :
    AreHomologous R α β u v ↔
      ∑ j, u j ⊗ₜ[ℤ] curveClass (a j) = ∑ j, v j ⊗ₜ[ℤ] curveClass (b j) :=
  (areHomologous_iff_degree .subtypeVal Subtype.range_coe ha hb).trans
    (sum_tmul_curveClass_eq_iff hR a b u v).symm

end Homology

/-- Property (every Heegaard diagram). The handlebodies can be exchanged: this changes the
orientation of the Heegaard surface, and the order of the circles. -/
theorem isSignOrdered_swap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (h : IsSignOrdered o H₁ H₂ α β) : IsSignOrdered o H₂ H₁ β α := by
  obtain ⟨c, lower, upper, ε, K, U, V, h, hUV, hK, hd⟩ := h
  refine ⟨c, upper, lower, ε, K, V, U, h.symm, by rwa [mul_comm], fun i hi f a b hf ha hb =>
    (hK i hi f b a (by rwa [inter_comm]) hb ha).symm, ?_⟩
  have h1 : V * (intersectionMatrix lower upper ε).transpose * U.transpose =
      (U * intersectionMatrix lower upper ε * V.transpose).transpose := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [intersectionMatrix_swap, h1]
  exact hd.trans_eq (Matrix.det_transpose _).symm

section Smooth

open FloerTheory.AbsoluteGrading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {H₁ H₂ : Set M} {g : ℕ} {α β α' β' : Fin g → Circle → M}

omit [FiniteDimensional ℝ E] in
/-- A Heegaard diagram is *smooth* if the Heegaard surface is a smoothly embedded Riemann surface,
the circles are smooth, and the diagram has a code: the crossings of the circles are transverse and
avoid the base points. -/
structure IsSmoothDiagram (o : Manifold.Orientation 𝓘(ℝ, E) M) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) : Prop where
  /-- The Heegaard surface has a complex structure. -/
  exists_surface : ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
    (_ : RiemannSurface S) (ι : S → M), HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι
  /-- The diagram has a code. -/
  exists_code : ∃ (c : ℕ) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
    IsHeegaardCode o H₁ H₂ α β lower upper ε
  /-- The lower circles are smooth. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (α i)
  /-- The upper circles are smooth. -/
  upper_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (β i)

/-- Example (the 3-sphere). The Heegaard diagram on the Clifford torus is smooth, and the order of
its circles is canonical. -/
theorem isSmoothDiagram_clifford :
    IsSmoothDiagram (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
        (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle) ∧
      IsSignOrdered (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
        (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle) := by
  obtain ⟨ι, α, β, w, -, hα, hβ, -, hd⟩ := HeegaardFloer.exists_isComplexHeegaardDiagram_clifford
  obtain rfl : α = fun _ => cliffordLowerCircle := funext fun i => funext fun u =>
    Subtype.ext (hα i u)
  obtain rfl : β = fun _ => cliffordUpperCircle := funext fun i => funext fun u =>
    Subtype.ext (hβ i u)
  exact ⟨⟨⟨_, _, _, inferInstance, ι, hd.complexStructure⟩,
    ⟨_, _, _, _, isHeegaardCode_cliffordCircles⟩, hd.lower_isSmoothEmbedding,
    hd.upper_isSmoothEmbedding⟩, isSignOrdered_clifford⟩

/-- Property (Proposition 2.5, every smooth diagram). Let `(α, β)` and `(α', β')` be Heegaard
diagrams on the same splitting, and let the matrices `A` and `B` express the classes of the lower
circles `α'` by those of `α` and the classes of the upper circles `β'` by those of `β`. If
`det A * det B` is positive, the orders of both diagrams are canonical or neither is; otherwise the
order of exactly one of the two diagrams is canonical. -/
theorem isSignOrdered_iff_of_homologous (h : IsSmoothDiagram o H₁ H₂ α β)
    (h' : IsSmoothDiagram o H₁ H₂ α' β') {A B : Matrix (Fin g) (Fin g) ℝ}
    (hA : ∀ i, AreHomologous (H₁ ∩ H₂) α' α (Pi.single i 1) (A i))
    (hB : ∀ i, AreHomologous (H₁ ∩ H₂) β' β (Pi.single i 1) (B i)) :
    IsSignOrdered o H₁ H₂ α' β' ↔ (IsSignOrdered o H₁ H₂ α β ↔ 0 < A.det * B.det) := by
  obtain ⟨⟨S, _, _, _, ι, hι⟩, ⟨c, lower, upper, ε, h⟩, hα, hβ⟩ := h
  obtain ⟨-, ⟨c', lower', upper', ε', h'⟩, hα', hβ'⟩ := h'
  have hS : Surface.IsOfType S g 0 0 := hι.isHeegaardSplitting.isOfType_inter.of_homeomorph
    (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)).symm
  have := hS.compactSpace
  -- the circles on the Riemann surface
  obtain ⟨a, _, haα, ha⟩ :=
    exists_isAttachingFamily hι hα h.1.lower_subset h.1.lower_disjoint h.1.lower_connected
  obtain ⟨b, _, hbβ, hb⟩ :=
    exists_isAttachingFamily hι hβ h.1.upper_subset h.1.upper_disjoint h.1.upper_connected
  obtain ⟨a', _, haα', ha'⟩ :=
    exists_isAttachingFamily hι hα' h'.1.lower_subset h'.1.lower_disjoint h'.1.lower_connected
  obtain ⟨b', _, hbβ', hb'⟩ :=
    exists_isAttachingFamily hι hβ' h'.1.upper_subset h'.1.upper_disjoint h'.1.upper_connected
  have hcl : ∀ {γ δ : Fin g → Circle → M} {c d : Fin g → Circle → S} {y z : S}
      (hc : FloerAnalysis.IsAttachingFamily c y) (hd : FloerAnalysis.IsAttachingFamily d z),
      (∀ i u, ι (c i u) = γ i u) → (∀ i u, ι (d i u) = δ i u) → ∀ {u v : Fin g → ℝ},
      AreHomologous (H₁ ∩ H₂) γ δ u v ↔ ∑ j, u j • circleClass ℝ (circleMap (hc.1 j)) =
        ∑ j, v j • circleClass ℝ (circleMap (hd.1 j)) := fun hc hd hcγ hdδ =>
    (areHomologous_iff_degree hι.isEmbedding hι.range_eq hcγ hdδ).trans
      sum_smul_circleClass_eq_iff.symm
  have key : ∀ {n : ℕ} {γ δ : Fin g → Circle → M} {l r : Fin g → List (Fin n)} {e : Fin n → ℤˣ}
      {c d : Fin g → Circle → S} {y z : S} (hk : IsHeegaardCode o H₁ H₂ γ δ l r e)
      (hc : FloerAnalysis.IsAttachingFamily c y) (hd : FloerAnalysis.IsAttachingFamily d z),
      (∀ i u, ι (c i u) = γ i u) → (∀ i u, ι (d i u) = δ i u) →
      (IsSignOrdered o H₁ H₂ γ δ ↔ HasLagrangianSign (fun i => circleClass ℝ (circleMap (hc.1 i)))
        (fun i => circleClass ℝ (circleMap (hd.1 i))) (intersectionMatrix l r e) 1) := by
    intro n γ δ l r e c d y z hk hc hd hcγ hdδ
    constructor
    · rintro ⟨_, _, _, _, K, U, V, hk', hUV, hK, hdet⟩
      exact ⟨K, U, V, by rwa [one_mul], fun i hi => (hcl hc hd hcγ hdδ).1 (hK i hi),
        by rwa [← intersectionMatrix_unique hk hk']⟩
    · rintro ⟨K, U, V, hUV, hK, hdet⟩
      exact ⟨n, l, r, e, K, U, V, hk, by rwa [one_mul] at hUV,
        fun i hi => (hcl hc hd hcγ hdδ).2 (hK i hi), hdet⟩
  obtain ⟨htr, hN⟩ := algebraicIntersection_eq hι h ha hb haα hbβ
  obtain ⟨htr', hN'⟩ := algebraicIntersection_eq hι h' ha' hb' haα' hbβ'
  rw [key h ha hb haα hbβ, key h' ha' hb' haα' hbβ']
  refine hasLagrangianSign_iff_of_classes hS ha hb ha' hb' htr htr' (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) fun i => ?_
  · rw [hN, intersectionMatrix, Matrix.of_apply, Int.cast_sum]
  · rw [hN', intersectionMatrix, Matrix.of_apply, Int.cast_sum]
  · simpa [Pi.single_apply, ite_smul] using (hcl ha' ha haα' haα).1 (hA i)
  · simpa [Pi.single_apply, ite_smul] using (hcl hb' hb hbβ' hbβ).1 (hB i)

/-- A sign is a positive number exactly when it is `1`. -/
theorem cast_units_pos_iff (ρ : ℤˣ) : 0 < ((ρ : ℤ) : ℝ) ↔ ρ = 1 := by
  rcases Int.units_eq_one_or ρ with rfl | rfl
  · simp
  · exact iff_of_false (by norm_num) (by decide)

/-- Property (Proposition 2.5, every smooth diagram). When the circles are run in the directions `σ`
and `τ`, the order stays canonical, or stays not canonical, exactly when an even number of circles
is run backwards. In particular exactly one of the two directions of a circle makes it canonical. -/
theorem isSignOrdered_turn_iff (h : IsSmoothDiagram o H₁ H₂ α β) (σ τ : Fin g → ℤˣ) :
    IsSignOrdered o H₁ H₂ (fun i u => α i (u ^ (σ i : ℤ))) (fun j u => β j (u ^ (τ j : ℤ))) ↔
      (IsSignOrdered o H₁ H₂ α β ↔ (∏ i, σ i) * ∏ j, τ j = 1) := by
  obtain ⟨hι, ⟨_, _, _, _, hc⟩, hα, hβ⟩ := id h
  obtain ⟨_, _, _, h', -⟩ := exists_isHeegaardCode_turn hc σ τ
  have hs : ∀ {γ : Circle → M} (ρ : ℤˣ), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ fun u => γ (u ^ (ρ : ℤ)) := fun {γ} ρ hγ => by
    rcases comp_zpow_unit γ ρ with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    · exact hγ
    · exact hγ.comp_diffeomorph ⟨Equiv.inv Circle, contMDiff_inv _ _, contMDiff_inv _ _⟩
  have key := isSignOrdered_iff_of_homologous h ⟨hι, ⟨_, _, _, _, h'⟩, fun i => hs (σ i) (hα i),
    fun i => hs (τ i) (hβ i)⟩ (A := Matrix.diagonal fun i => ((σ i : ℤ) : ℝ))
    (B := Matrix.diagonal fun i => ((τ i : ℤ) : ℝ)) (fun i f a b _ ha hb => ?_)
    fun i f a b _ ha hb => ?_
  · rw [key, Matrix.det_diagonal, Matrix.det_diagonal]
    simp [← cast_units_pos_iff]
  · have h1 := (ha i).unique ((hb i).zpow (σ i))
    simp [Pi.single_apply, Matrix.diagonal_apply, h1]
  · have h1 := (ha i).unique ((hb i).zpow (τ i))
    simp [Pi.single_apply, Matrix.diagonal_apply, h1]

/-- Property (every smooth diagram). A sign-ordering consists of half of all orders: when the lower
and the upper circles are numbered differently, by the permutations `σ` and `τ`, the order stays
canonical, or stays not canonical, exactly when the permutation of all circles is even. -/
theorem isSignOrdered_perm_iff (h : IsSmoothDiagram o H₁ H₂ α β) (σ τ : Equiv.Perm (Fin g)) :
    IsSignOrdered o H₁ H₂ (α ∘ σ) (β ∘ τ) ↔
      (IsSignOrdered o H₁ H₂ α β ↔ Equiv.Perm.sign σ * Equiv.Perm.sign τ = 1) := by
  obtain ⟨hι, ⟨_, _, _, _, hc⟩, hα, hβ⟩ := id h
  have key := isSignOrdered_iff_of_homologous h ⟨hι, ⟨_, _, _, _, isHeegaardCode_comp_perm hc σ τ⟩,
    fun i => hα (σ i), fun i => hβ (τ i)⟩ (A := σ.permMatrix ℝ) (B := τ.permMatrix ℝ)
    (fun i f a b _ ha hb => ?_) fun i f a b _ ha hb => ?_
  · rw [key, Matrix.det_permutation, Matrix.det_permutation]
    simp [← cast_units_pos_iff]
  · have h1 := (ha i).unique (hb (σ i))
    simp [Pi.single_apply, PEquiv.toMatrix_apply, h1]
  · have h1 := (ha i).unique (hb (τ i))
    simp [Pi.single_apply, PEquiv.toMatrix_apply, h1]

/-- Value (connected sums). Let the lower circle `i` be homologous to the upper circle `i` for every
`i` in `K`, and let the intersection matrix of the other circles have a nonzero determinant. Then
the order is canonical exactly when this determinant is positive. -/
theorem isSignOrdered_iff_det_block_pos {c : ℕ} {lower upper : Fin g → List (Fin c)}
    {ε : Fin c → ℤˣ} (h : IsSmoothDiagram o H₁ H₂ α β)
    (hc : IsHeegaardCode o H₁ H₂ α β lower upper ε) {K : Finset (Fin g)}
    (hK : ∀ i ∈ K, AreHomologous (H₁ ∩ H₂) α β (Pi.single i 1) (Pi.single i 1))
    (hd : ((intersectionMatrix lower upper ε).toSquareBlockProp (· ∉ K)).det ≠ 0) :
    IsSignOrdered o H₁ H₂ α β ↔
      0 < ((intersectionMatrix lower upper ε).toSquareBlockProp (· ∉ K)).det := by
  have key : ∀ {γ : Fin g → Circle → M} {l : Fin g → List (Fin c)} {e : Fin c → ℤˣ},
      IsHeegaardCode o H₁ H₂ γ β l upper e →
      (∀ i ∈ K, AreHomologous (H₁ ∩ H₂) γ β (Pi.single i 1) (Pi.single i 1)) →
      0 < ((intersectionMatrix l upper e).toSquareBlockProp (· ∉ K)).det →
      IsSignOrdered o H₁ H₂ γ β := fun hk hK' hd' =>
    ⟨c, _, _, _, K, 1, 1, hk, by simp, fun i hi => by
      convert hK' i hi using 1 <;> exact funext fun j => Matrix.one_eq_pi_single,
      by rwa [Matrix.transpose_one, one_mul, mul_one]⟩
  refine ⟨fun hs => ?_, key hc hK⟩
  by_contra hn
  -- turn one of the other circles
  obtain ⟨k, hk⟩ : ∃ k, k ∉ K := by
    by_contra! hall
    have : IsEmpty {i // i ∉ K} := ⟨fun i => i.2 (hall i)⟩
    exact hn (by rw [Matrix.det_isEmpty]; exact one_pos)
  let σ : Fin g → ℤˣ := Function.update 1 k (-1)
  have hσ : ∏ i, σ i = -1 := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ k)]
    simp
  obtain ⟨l, e, hc', hl⟩ := exists_isHeegaardCode_turn_lower hc σ
  have h1 := key hc' (fun i hi f a b hf ha hb => ?_) ?_
  · have h2 := isSignOrdered_turn_iff h σ 1
    simp [hσ, hs, h1] at h2
  · have h2 := hK i hi f (fun j => σ j * a j) b hf (fun j => (ha j).of_zpow) hb
    simpa [Pi.single_apply, σ, ne_of_mem_of_not_mem hi hk] using h2
  · have h2 : (intersectionMatrix l upper e).toSquareBlockProp (· ∉ K) =
        Matrix.diagonal (fun i : {i // i ∉ K} => ((σ i : ℤ) : ℝ)) *
          (intersectionMatrix lower upper ε).toSquareBlockProp (· ∉ K) := by
      ext i j
      simp [hl, Matrix.toSquareBlockProp]
    rw [h2, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_single ⟨k, hk⟩ (fun i _ hi => ?_) (by simp)]
    · simpa [σ] using lt_of_le_of_ne (not_lt.1 hn) hd
    · simp [σ, show (i : Fin g) ≠ k from fun h => hi (Subtype.ext h)]

end Smooth

section Classes

open StandardForms.Blanchfield
open scoped TensorProduct

/-- A transvection adds a multiple of one element of a family to another one. -/
theorem sum_transvection_smul {G : Type*} [AddCommGroup G] {g : ℕ} (x : Fin g → G) (i j : Fin g)
    (s : ℤ) (m : Fin g) : ∑ n, Matrix.transvection i j s m n • x n =
      Function.update x i (x i + s • x j) m := by
  rcases eq_or_ne m i with rfl | hm
  · simp [Matrix.transvection, add_smul, Finset.sum_add_distrib, Matrix.one_apply,
      Matrix.single_apply, ite_smul]
  · simp [Matrix.transvection, Matrix.one_apply, ite_smul, hm, hm.symm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {H₁ H₂ : Set M} {g : ℕ}
  {a b a' b' : Fin g → C(Circle, ↥(H₁ ∩ H₂))}
  (h : IsSmoothDiagram o H₁ H₂ (fun i u => a i u) (fun i u => b i u))
  (h' : IsSmoothDiagram o H₁ H₂ (fun i u => a' i u) (fun i u => b' i u))

include h h'

/-- Property (Proposition 2.5, every smooth diagram). Let `(a, b)` and `(a', b')` be Heegaard
diagrams on the same splitting, and let the matrices `A` and `B` express the classes of the lower
circles `a'` and of the upper circles `b'` in the first singular homology of the Heegaard surface by
those of `a` and of `b`. If `det A * det B` is positive, the orders of both diagrams are canonical
or neither is; otherwise the order of exactly one of the two diagrams is canonical. -/
theorem isSignOrdered_iff_of_curveClass {A B : Matrix (Fin g) (Fin g) ℤ}
    (hA : ∀ i, curveClass (a' i) = ∑ j, A i j • curveClass (a j))
    (hB : ∀ i, curveClass (b' i) = ∑ j, B i j • curveClass (b j)) :
    IsSignOrdered o H₁ H₂ (fun i u => a' i u) (fun i u => b' i u) ↔
      (IsSignOrdered o H₁ H₂ (fun i u => a i u) (fun i u => b i u) ↔ 0 < A.det * B.det) := by
  obtain ⟨_, _, _, _, _, hι⟩ := h.exists_surface
  have hR := hι.isHeegaardSplitting.isOfType_inter
  have key : ∀ {d d' : Fin g → C(Circle, ↥(H₁ ∩ H₂))} {C : Matrix (Fin g) (Fin g) ℤ},
      (∀ i, curveClass (d' i) = ∑ j, C i j • curveClass (d j)) → ∀ i,
      AreHomologous (H₁ ∩ H₂) (fun i u => (d' i u : M)) (fun i u => (d i u : M)) (Pi.single i 1)
        (C.map (Int.cast : ℤ → ℝ) i) := fun {d d' C} hC i => by
    refine (areHomologous_iff_curveClass hR (fun _ _ => rfl) fun _ _ => rfl).2 ?_
    have h1 : ∀ j, (C i j : ℝ) ⊗ₜ[ℤ] curveClass (d j) =
        TensorProduct.mk ℤ ℝ _ 1 (C i j • curveClass (d j)) := fun j => by
      rw [map_zsmul, TensorProduct.mk_apply, ← zsmul_one, TensorProduct.smul_tmul']
    simp only [Matrix.map_apply, h1, ← map_sum, ← hC]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
    rfl
  rw [isSignOrdered_iff_of_homologous h h' (key hA) (key hB)]
  simp only [← Int.coe_castRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp only [Int.coe_castRingHom]
  norm_cast

/-- Property (Proposition 2.5, every smooth diagram). A circle slide adds a multiple of the class of
a circle to the class of another circle of its family. Slides of lower and of upper circles do not
change whether the order is canonical. -/
theorem isSignOrdered_slide_iff {i j k l : Fin g} (hij : i ≠ j) (hkl : k ≠ l) {s t : ℤ}
    (hA : (fun m => curveClass (a' m)) =
      Function.update (fun m => curveClass (a m)) i (curveClass (a i) + s • curveClass (a j)))
    (hB : (fun m => curveClass (b' m)) =
      Function.update (fun m => curveClass (b m)) k (curveClass (b k) + t • curveClass (b l))) :
    IsSignOrdered o H₁ H₂ (fun i u => a' i u) (fun i u => b' i u) ↔
      IsSignOrdered o H₁ H₂ (fun i u => a i u) (fun i u => b i u) := by
  rw [isSignOrdered_iff_of_curveClass h h' (A := Matrix.transvection i j s)
    (B := Matrix.transvection k l t) (fun m => ?_) fun m => ?_,
    Matrix.det_transvection_of_ne _ _ hij, Matrix.det_transvection_of_ne _ _ hkl]
  · simp
  · exact (congrFun hA m).trans (sum_transvection_smul _ i j s m).symm
  · exact (congrFun hB m).trans (sum_transvection_smul _ k l t m).symm

end Classes

end Supplements.SignOrdering

namespace AdditionalLemmas.SignOrdering

open Kuperberg Manifold3 Supplements.SignOrdering
open scoped Manifold ContDiff

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  {N : Submodule ℝ ((ι → ℝ) × (ι → ℝ))} (h : MatchesKernels A N)

include h

/-- As many vectors are matched as the rank of the matrix lacks. -/
theorem card_sub_rank {K : Finset ι} {U V : Matrix ι ι ℝ} (hUV : U.det * V.det ≠ 0)
    (hK : ∀ i ∈ K, (U i, V i) ∈ N)
    (hd : ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det ≠ 0) :
    Fintype.card ι - A.rank = K.card := by
  have h1 : (U * A * V.transpose).rank = A.rank := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _
      (by rw [Matrix.det_transpose]; exact right_ne_zero_of_mul hUV),
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (left_ne_zero_of_mul hUV)]
  have h2 : (U * A * V.transpose).rank ≤ Kᶜ.card :=
    Matrix.rank_le_card_of_support_subset _ _ fun i hi => by
      by_contra h0
      exact hi (funext fun j => h.apply_eq_zero hK (.inl (by simpa using h0)))
  have h3 : Fintype.card {i // i ∉ K} ≤ (U * A * V.transpose).rank :=
    (Matrix.rank_of_det_ne_zero hd).symm.trans_le (Matrix.rank_submatrix_le _ Subtype.val
      Subtype.val)
  have h4 := Fintype.card_subtype_compl (· ∈ K)
  rw [Fintype.card_coe] at h4
  rw [Finset.card_compl] at h2
  have := K.card_le_univ
  omega

/-- When the opposites of the vectors are matched, the sign changes exactly if the corank of the
matrix is odd. -/
theorem exists_neg_iff :
    (∃ (K : Finset ι) (U V : Matrix ι ι ℝ), 0 < U.det * V.det ∧ (∀ i ∈ K, (U i, -V i) ∈ N) ∧
      0 < ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det) ↔
      (HasKernelSign A N 1 ↔ Even (Fintype.card ι - A.rank)) := by
  -- the vectors of `K` are replaced by their opposites
  let D : Finset ι → Matrix ι ι ℝ := fun K => Matrix.diagonal fun i => if i ∈ K then -1 else 1
  have hD : ∀ K, (D K).det = (-1) ^ K.card := fun K => by simp [D, Matrix.det_diagonal]
  have hDK : ∀ (K : Finset ι) (V : Matrix ι ι ℝ), ∀ i ∈ K, (D K * V) i = -V i := fun K V i hi => by
    ext j
    simp [D, Matrix.diagonal_mul, hi]
  have hDb : ∀ (K : Finset ι) (B V : Matrix ι ι ℝ),
      (B * (D K * V).transpose).toSquareBlockProp (· ∉ K) =
        (B * V.transpose).toSquareBlockProp (· ∉ K) := fun K B V => by
    ext i j
    show ∑ k, B i k * (D K * V) j k = ∑ k, B i k * V j k
    simp [D, Matrix.diagonal_mul, j.2]
  have hs : ∀ n : ℕ, (-1 : ℝ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
  have hpow : ∀ n : ℕ, (0 : ℝ) < (-1) ^ n ↔ Even n := fun n => by
    rcases Nat.even_or_odd n with h | h
    · simp [h.neg_one_pow, h]
    · simp [h.neg_one_pow, Nat.not_even_iff_odd.2 h]
  rw [← hpow, ← h.hasKernelSign_mul_iff one_ne_zero (pow_ne_zero _ (by norm_num)), one_mul]
  constructor
  · rintro ⟨K, U, V, hUV, hK, hd⟩
    have hK' : ∀ i ∈ K, (U i, (D K * V) i) ∈ N := fun i hi => by rw [hDK K V i hi]; exact hK i hi
    have hd' : 0 < ((U * A * (D K * V).transpose).toSquareBlockProp (· ∉ K)).det := by rwa [hDb]
    refine ⟨K, U, D K * V, ?_, hK', hd'⟩
    have h1 : U.det * (D K * V).det = (-1) ^ K.card * (U.det * V.det) := by
      rw [Matrix.det_mul, hD]
      ring
    rw [h1, card_sub_rank h (by rw [h1]; exact mul_ne_zero (by simp) hUV.ne') hK' hd'.ne']
    linear_combination hUV - U.det * V.det * hs K.card
  · rintro ⟨K, U, V, hUV, hK, hd⟩
    rw [card_sub_rank h (right_ne_zero_of_mul hUV.ne') hK hd.ne'] at hUV
    refine ⟨K, U, D K * V, ?_, fun i hi => ?_, by rwa [hDb]⟩
    · rw [Matrix.det_mul, hD]
      linear_combination hUV
    · rw [hDK K V i hi, neg_neg]
      exact hK i hi

end Matrix

/-- Property (every smooth diagram). If one of the maps in the exact sequence of p. 9 had the other
sign, the order `x₁, -x₁, x₂, -x₂, …` would be positive for a basis `x₁, x₂, …` of `L_l ∩ L_u`. This
would exchange the two sign-orderings exactly when the corank of the intersection matrix, which is
the first Betti number of the manifold, is odd. -/
theorem isSignOrdered_opposite_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M} {H₁ H₂ : Set M} {g c : ℕ}
    {α β : Fin g → Circle → M} {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}
    (h : IsSmoothDiagram o H₁ H₂ α β) (hc : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    (∃ (K : Finset (Fin g)) (U V : Matrix (Fin g) (Fin g) ℝ), 0 < U.det * V.det ∧
      (∀ i ∈ K, AreHomologous (H₁ ∩ H₂) α β (U i) (-V i)) ∧
      0 < ((U * intersectionMatrix lower upper ε * V.transpose).toSquareBlockProp (· ∉ K)).det) ↔
      (IsSignOrdered o H₁ H₂ α β ↔ Even (g - (intersectionMatrix lower upper ε).rank)) := by
  obtain ⟨_, _, _, _, _, hι⟩ := h.exists_surface
  obtain ⟨N, hN, hN'⟩ := exists_matchesKernels hι h.lower_isSmoothEmbedding
    h.upper_isSmoothEmbedding hc
  have key := exists_neg_iff hN
  rw [← hN', ← isSignOrdered_iff_hasKernelSign hc, Fintype.card_fin] at key
  rw [← key]
  have h1 : ∀ p, p ∈ relations (H₁ ∩ H₂) α β ↔ p ∈ N := fun p => by rw [hN']; rfl
  exact exists_congr fun K => exists_congr fun U => exists_congr fun V => and_congr_right fun _ =>
    and_congr_left fun _ => forall₂_congr fun i _ => h1 (U i, -V i)

end AdditionalLemmas.SignOrdering
