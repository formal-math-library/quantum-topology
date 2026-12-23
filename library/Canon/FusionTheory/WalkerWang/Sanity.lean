/-
Tests for the Walker–Wang plaquette operators and Hamiltonian.
-/
import Canon.FusionTheory.WalkerWang
import Canon.Lemmas.CombinatorialMap.DumbbellPlaquette
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Canon.Lemmas.FusionTheory.SemionBraiding
import Canon.Lemmas.FusionTheory.WalkerWang.SemionTheta
import Canon.Lemmas.FusionTheory.WalkerWang.SemionHamiltonian
import Canon.Lemmas.FusionTheory.WalkerWang.VertexIdentities
import Canon.Lemmas.FusionTheory.Braiding
import Canon.Lemmas.Anyon.Fibonacci
import Canon.Lemmas.FusionTheory.Cyclic
import Canon.FusionTheory.Braiding.Sanity

/-!
# Tests for the Walker–Wang model

In every theory a plaquette operator kills a configuration without a state at one of its
vertices. For the trivial theory every plaquette operator is the identity and the Hamiltonian
counts vertices and plaquettes. On the theta graph, a loop along a face makes a loop of
Fibonacci anyons from the vacuum with the coefficient `φ / (1 + φ²)`, and moves a string to the
other side of the face with the factor `φ⁻¹`. A semion loop wound once round a leg gets the
conjugate twist, or the twist when a string is already there; a loop over one edge and under the
other gets the twist. With the wound loop as its one plaquette the semion Hamiltonian has the
energy `-5 / 2` at the vacuum and vanishes where the labels do not fuse. Sliding a Fibonacci string round the
corners of a fusion vertex has its weights, and with third roots of unity as F-symbols the
reverse slides come conjugated. A plaquette round one loop of a dumbbell leaves the
other loop as it is. In every braided theory the plaquette operators are commuting orthogonal
projections, the empty string is the unit of the strings, and the energy is at least minus the
number of terms, with equality exactly on the vectors that all terms fix; a semion string
squares to the empty one.
-/

namespace FusionTheory

namespace WalkerWangTest

open CombinatorialMapB CombinatorialMapB.ThetaSphere Matrix

set_option synthInstance.maxSize 2000

section AnyTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (T : FusionTheory M) (B : T.Braiding) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : Γ.PlaquetteSystem P) (p : P)

/-- A plaquette operator vanishes on a configuration without a state at one of the vertices
that its loop passes. -/
theorem walkerWangPlaquette_single_eq_zero (c : (x : E ⊕ V) → T.SiteBasis Γ x) {x}
    (hx : x ∈ L.loop p) {r : D} (hr : Γ.vert r = Γ.vert x.1) (hroot : Γ.IsRoot b.1 r)
    (h : ∀ X, ¬ T.IsStateAt Γ b.1 c r X) :
    T.walkerWangPlaquette B Γ b L p (EuclideanSpace.single c 1) = 0 := by
  have hv : Γ.vert r ∈ plaquetteVertices Γ L p :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hr.symm⟩)
  have h0 : ∀ s, T.walkerWangLoopOp B Γ b L p s (EuclideanSpace.single c 1) = 0 := by
    intro s
    refine PiLp.ext fun c' => ?_
    rw [walkerWangLoopOp, toEuclideanCLM_single]
    simp only [Matrix.of_apply]
    split_ifs
    · exact Finset.sum_eq_zero fun X' _ => Finset.sum_eq_zero fun X _ =>
        Finset.sum_eq_zero fun ψ _ => if_neg fun hX => h _ (hX ⟨_, hv⟩ r rfl hroot).2
    · rfl
  simp [walkerWangPlaquette, h0]

end AnyTheory

section Trivial

variable {D V E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] (B : trivial.Braiding) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : Γ.PlaquetteSystem P)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The trivial theory has one configuration, admissible everywhere. -/
theorem isStateAt_trivial (c : (x : E ⊕ V) → trivial.SiteBasis Γ x) (r : D)
    (X : Σ a b c, trivial.V a b c) : trivial.IsStateAt Γ b.1 c r X := by
  refine ⟨Subsingleton.elim (α := Unit × Unit × Unit) _ _, ?_⟩
  cases hc : c (Sum.inr (Γ.vert r)) with
  | none => exact Fintype.card_unique (α := Unit)
  | some y => exact absurd y.2 (not_lt_of_ge (Fintype.card_unique (α := Unit)).le)

/-- The trivial theory has one splitting vector for each triple of labels. -/
local instance uniqueVTrivial (x y z : Unit) : Unique (trivial.V x y z) :=
  inferInstanceAs (Unique Unit)

/-- The trivial theory has one vertex state. -/
local instance uniqueStateTrivial : Unique (Σ x y z, trivial.V x y z) :=
  ⟨⟨⟨(), (), (), ()⟩⟩, fun ⟨(), (), (), ()⟩ => rfl⟩

/-- The trivial theory has one tree. -/
local instance uniqueTreeTrivial {f g h k l m : Unit → Unit} :
    Unique (Σ e : Unit, trivial.V (f e) (g e) (h e) × trivial.V (k e) (l e) (m e)) :=
  ⟨⟨⟨(), (), ()⟩⟩, fun ⟨(), (), ()⟩ => rfl⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- All steps of the trivial theory are trivial. -/
theorem stepMatrix_trivial (p : P) (a : D ⊕ (D × Bool × Bool))
    (ha : ∀ d, a = Sum.inl d → Γ.vert d ∈ plaquetteVertices Γ L p) (z i) :
    trivial.stepMatrix B Γ b L p () a z i = 1 := by
  obtain ⟨hR, hθ⟩ := BraidingTest.topologicalSpin_vacuum trivial B
  obtain d | ⟨d, top, back⟩ := a
  · simp only [stepMatrix, Matrix.of_apply, dif_pos (ha d rfl)]
    refine (if_pos fun w _ => Subsingleton.elim _ _).trans ?_
    have hF : ∀ x y z u l r, trivial.F x y z u l r = 1 := fun _ _ _ _ _ _ => rfl
    unfold slideMatrix
    split_ifs <;>
      simp [Matrix.sum_apply, qdim_trivial, hF, Matrix.single_apply,
        eq_iff_true_of_subsingleton]
  · simp only [stepMatrix, Matrix.of_apply]
    refine (if_pos (Subsingleton.elim _ _)).trans ?_
    have hR' : ∀ x y z u v, B.R x y z u v = 1 := fun _ _ _ _ _ => hR _ _
    unfold crossMatrix
    split_ifs <;>
      simp [Matrix.sum_apply, hR', show trivial.topologicalSpin B () = 1 from hθ,
        Matrix.single_apply, eq_iff_true_of_subsingleton]

/-- For the trivial theory every plaquette operator is the identity and the Hamiltonian is minus
the number of vertices and plaquettes. -/
theorem walkerWangHamiltonian_trivial [Fintype P] :
    (∀ p, trivial.walkerWangPlaquette B Γ b L p = 1) ∧
      trivial.walkerWangHamiltonian B Γ b L =
        -((Fintype.card V + Fintype.card P : ℂ)) • 1 := by
  have hsub : Subsingleton ((x : E ⊕ V) → trivial.SiteBasis Γ x) := by
    refine ⟨fun c c' => funext fun x => ?_⟩
    cases x with
    | inl e => exact Subtype.ext (funext fun _ => Subsingleton.elim (α := Unit) _ _)
    | inr v =>
      have h : ∀ y : trivial.SiteBasis Γ (Sum.inr v : E ⊕ V), y = none := by
        rintro (_ | ⟨y, hy⟩)
        · rfl
        · exact absurd hy (by rw [Fintype.card_unique]; exact lt_irrefl 1)
      rw [h (c _), h (c' _)]
  have hA : ∀ v, trivial.vertexProj Γ b v = 1 := by
    intro v
    rw [vertexProj, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    congr 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext c
    exact if_pos fun r _ _ => ⟨default, isStateAt_trivial Γ b c r _⟩
  have hprod : ∀ p (l : List (D ⊕ (D × Bool × Bool))),
      (∀ a ∈ l, ∀ d, a = Sum.inl d → Γ.vert d ∈ plaquetteVertices Γ L p) → ∀ z i,
      ((l.map (trivial.stepMatrix B Γ b L p ())).reverse).prod z i = 1 := by
    intro p l
    induction l with
    | nil => intro _ z i; simp [Subsingleton.elim z i]
    | cons a l ih =>
      intro hl z i
      have : Unique ((plaquetteVertices Γ L p → Σ x y z, trivial.V x y z) ×
          (Σ x y z, trivial.V x y z)) := uniqueOfSubsingleton z
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Matrix.mul_apply, Fintype.sum_unique, ih fun a' ha' => hl a' (List.mem_cons_of_mem _ ha'),
        stepMatrix_trivial B Γ b L p a (hl a List.mem_cons_self), one_mul]
  have hB : ∀ p, trivial.walkerWangPlaquette B Γ b L p = 1 := by
    intro p
    have hmem : ∀ a ∈ (L.loop p).flatMap (fun x => chordSteps Γ b L x (L.chord x)), ∀ d,
        a = Sum.inl d → Γ.vert d ∈ plaquetteVertices Γ L p := by
      intro a ha d hd
      obtain ⟨x, hx, hax⟩ := List.mem_flatMap.1 ha
      have hv : Γ.vert d = Γ.vert x.1 := by
        subst hd
        simp only [chordSteps, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons] at hax
        rcases hax with hax | ⟨j, -, hj | hj⟩
        · split_ifs at hax <;> simp at hax
        · obtain rfl : d = (Γ.rot ^ j) x.1 := Sum.inl.inj hj
          exact ((Γ.vert_eq_iff _ _).2 ⟨j, by rw [zpow_natCast]⟩).symm
        · split_ifs at hj <;> simp at hj
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hv.symm⟩)
    have hl : trivial.walkerWangLoopOp B Γ b L p () = 1 := by
      rw [walkerWangLoopOp, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
      congr 1
      ext c' c
      obtain rfl : c' = c := Subsingleton.elim _ _
      rw [Matrix.one_apply_eq]
      simp only [Matrix.of_apply]
      refine (if_pos (by simp)).trans ?_
      simp only [Fintype.sum_unique]
      exact (if_pos fun w r _ _ => ⟨isStateAt_trivial Γ b _ r _, isStateAt_trivial Γ b _ r _⟩).trans
        (hprod p _ hmem _ _)
    rw [walkerWangPlaquette]
    simp [hl, qdim_trivial]
  refine ⟨hB, ?_⟩
  rw [walkerWangHamiltonian, Finset.sum_congr rfl fun v _ => hA v,
    Finset.sum_congr rfl fun p _ => hB p]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
  module

end Trivial

section Semion

set_option synthInstance.maxSize 2000

/-- A semion loop that winds once round a leg is created from the vacuum with the conjugate of
its twist, over two. -/
theorem curl_vacuum :
    (semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching curlSystem 0
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![-1, -1, 1]) =
      -Complex.I / 2 :=
  curlSystem_entry

/-- The same loop on a semion string: the phase is the opposite one. -/
theorem curl_string :
    (semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching curlSystem 0
      (EuclideanSpace.single (config ![-1, 1, -1]) 1)).ofLp (config ![1, -1, -1]) =
      Complex.I / 2 := by
  obtain ⟨hsteps, hv, hedge⟩ := curl_loop
  refine plaquette_entry curlSystem 0 _ _ (by decide) (by decide)
    (fun e h => by rw [hedge e h]; rfl) rfl (by decide) ?_
  rw [transferMatrix, hsteps]
  have h := isCol_steps _ (isCol_first curlSystem 0 (d := 0) (y := st 1 (-1)) rfl hv
      (by simpa using slide0 1 (-1))) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossOut 1 (by decide) 1 true true)) <|
    isCol_steps _ (isCol_first curlSystem 0 (d := 1) rfl hv (by simpa using slide1 (-1) 1)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossIn 2 (by decide) 1 true true)) <|
    isCol_steps _ (isCol_first curlSystem 0 (d := 2) rfl hv (by simpa using slide2 1 1)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossOut 0 (by decide) 1 false true)) <|
    isCol_steps _ (isCol_first curlSystem 0 (d := 0) rfl hv (by simpa using slide0 1 (-1))) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossOut 1 (by decide) 1 true false)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0 (crossIn 4 (by decide) 1 true false)) <|
    isCol_steps _ (isCol_second curlSystem 0 (d := 4) rfl hv (by simpa using slide4 1 (-1))) <|
    isCol_nil _ _
  have h1 : states ![-1, 1, -1] = ![st 1 (-1), st 1 (-1)] := by funext w; fin_cases w <;> rfl
  have h2 : states ![1, -1, -1] = ![st (-1) 1, st (-1) 1] := by funext w; fin_cases w <;> rfl
  rw [h1, h2]
  convert h using 1 <;> first | rfl | simp +decide [semionPhase, semionCocycle]

/-- The steps along `linkedSystem`. -/
theorem linked_loop : (linkedSystem.loop 0).flatMap
      (fun x => chordSteps thetaSphere thetaBranching linkedSystem x (linkedSystem.chord x)) =
    [Sum.inl 0, Sum.inr (1, false, false), Sum.inr (4, false, false), Sum.inl 4,
      Sum.inr (3, false, true), Sum.inl 3, Sum.inr (5, true, true), Sum.inl 5,
      Sum.inr (4, true, true), Sum.inl 4] ∧
    (∀ w, w ∈ plaquetteVertices thetaSphere linkedSystem 0) ∧
    ∀ e, (∀ x ∈ linkedSystem.loop 0, x.2.1 = false → thetaSphere.edge x.1 ≠ e) → e = 2 := by
  have hp : Function.minimalPeriod linkedSystem.next (linkedSystem.start 0) = 4 := by
    have h4 : Function.IsPeriodicPt linkedSystem.next 4 (linkedSystem.start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt; decide
    have h2 : ¬ Function.IsPeriodicPt linkedSystem.next 2 (linkedSystem.start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt; decide
    exact Function.minimalPeriod_eq_prime_pow (hp := Nat.fact_prime_two) (k := 1) h2 h4
  rw [plaquetteVertices, PlaquetteSystem.loop, hp]
  decide

/-- A loop over one edge and under the other, linking the graph, gets the twist itself. -/
theorem linked_vacuum :
    (semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching linkedSystem 0
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![-1, -1, 1]) =
      Complex.I / 2 := by
  obtain ⟨hsteps, hv, hedge⟩ := linked_loop
  refine plaquette_entry linkedSystem 0 _ _ (by decide) (by decide)
    (fun e h => by rw [hedge e h]; rfl) rfl (by decide) ?_
  rw [transferMatrix, hsteps]
  have h := isCol_steps _ (isCol_first linkedSystem 0 (d := 0) (y := st 1 1) rfl hv (slide0 1 1)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching linkedSystem 0 (crossOut 1 (by decide) 1 false false)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching linkedSystem 0 (crossIn 4 (by decide) 1 false false)) <|
    isCol_steps _ (isCol_second linkedSystem 0 (d := 4) rfl hv (slide4 1 1)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching linkedSystem 0 (crossIn 3 (by decide) (-1) false true)) <|
    isCol_steps _ (isCol_second linkedSystem 0 (d := 3) rfl hv
      (by simpa using slide3 (-1) (-1))) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching linkedSystem 0 (crossOut 5 (by decide) 1 true true)) <|
    isCol_steps _ (isCol_second linkedSystem 0 (d := 5) rfl hv (by simpa using slide5 (-1) 1)) <|
    isCol_steps _ (isCol_inr semion semionBraiding thetaSphere thetaBranching linkedSystem 0 (crossIn 4 (by decide) 1 true true)) <|
    isCol_steps _ (isCol_second linkedSystem 0 (d := 4) rfl hv (slide4 1 1)) <|
    isCol_nil _ _
  have h1 : states ![1, 1, 1] = ![st 1 1, st 1 1] := by funext w; fin_cases w <;> rfl
  have h2 : states ![-1, -1, 1] = ![st (-1) (-1), st (-1) (-1)] := by
    funext w; fin_cases w <;> rfl
  rw [h1, h2]
  convert h using 1 <;> first | rfl | simp +decide [semionPhase, semionCocycle]

/-- With the wound loop as its one plaquette the Hamiltonian has the entries `-5 / 2` at the
vacuum and `I / 2` from it to the loop, and no energy for labels that do not fuse. -/
theorem walkerWangHamiltonian_curlSystem :
    (semion.walkerWangHamiltonian semionBraiding thetaSphere thetaBranching curlSystem
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![1, 1, 1]) = -5 / 2 ∧
    (semion.walkerWangHamiltonian semionBraiding thetaSphere thetaBranching curlSystem
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![-1, -1, 1]) =
        Complex.I / 2 ∧
    ∀ l : Fin 3 → ℤˣ, ¬ l 1 * l 0 = l 2 →
      semion.walkerWangHamiltonian semionBraiding thetaSphere thetaBranching curlSystem
        (EuclideanSpace.single (config l) 1) = 0 :=
  walkerWangHamiltonian_semion

end Semion

section Fibonacci

/-- A state of the Fibonacci anyons. -/
def fst' (a b c : Bool) (h : Anyon.fibN a b c := by decide) : Σ a b c, fibonacci.V a b c :=
  ⟨a, b, c, ⟨h⟩⟩

/-- A sum over a splitting space of the Fibonacci anyons has at most one term. -/
theorem sum_V_fibonacci {A : Type*} [AddCommMonoid A] (a b c : Bool)
    (f : fibonacci.V a b c → A) :
    ∑ i, f i = if h : Anyon.fibN a b c then f ⟨h⟩ else 0 := by
  split_ifs with h
  · exact Fintype.sum_eq_single _ fun i hi => absurd (Subsingleton.elim i _) hi
  · exact Finset.sum_eq_zero fun i _ => absurd i.down h

/-- The F-symbols of the Fibonacci anyons. -/
theorem fibonacci_F (a b c u : Bool) (l r) :
    fibonacci.F a b c u l r = Anyon.fibF a b c u l.1 r.1 := rfl

/-- Sliding into the vacuum at the vertex `0`. -/
theorem fibSlide0_vacuum : IsCol (fibonacci.slideMatrix thetaSphere thetaBranching true 0)
    (fst' false false false, fst' true true false) (fst' true true false, fst' false true true) 1 := by
  intro Z
  rw [slideMatrix, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_fibonacci,
    Fintype.sum_bool]
  simp +decide [fst', fibonacci_F, Anyon.fibF, Matrix.single_apply,
    eq_comm (a := Z)]

/-- Sliding along a string at the vertex `0`. -/
theorem fibSlide0_string : IsCol (fibonacci.slideMatrix thetaSphere thetaBranching true 0)
    (fst' false true true, fst' true false true) (fst' true false true, fst' false true true) 1 := by
  intro Z
  rw [slideMatrix, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_fibonacci,
    Fintype.sum_bool]
  simp +decide [fst', fibonacci_F, Anyon.fibF, Matrix.single_apply,
    eq_comm (a := Z)]

/-- Sliding into the vacuum at the vertex `1`. -/
theorem fibSlide4_vacuum : IsCol (fibonacci.slideMatrix thetaSphere thetaBranching true 4)
    (fst' false false false, fst' false true true) (fst' true true false, fst' true true false) 1 := by
  intro Z
  rw [slideMatrix, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_fibonacci,
    Fintype.sum_bool]
  simp +decide [fst', fibonacci_F, Anyon.fibF, qdim_fibonacci, Matrix.single_apply,
    eq_comm (a := Z), Real.goldenRatio_pos.ne']

/-- Sliding along a string at the vertex `1`. -/
theorem fibSlide4_string : fibonacci.slideMatrix thetaSphere thetaBranching true 4
    (fst' true false true, fst' true false true) (fst' false true true, fst' false true true) =
      ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  rw [slideMatrix, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_fibonacci,
    Fintype.sum_bool]
  simp +decide [fst', fibonacci_F, Anyon.fibF, qdim_fibonacci]
  rw [Real.sqrt_mul_self (by positivity)]
  push_cast
  rfl

/-- Swinging past a vacuum leg. -/
theorem fibCross {B : fibonacci.Braiding} (hB : ∀ a b c i j, B.R a b c i j = Anyon.fibR a b c) :
    IsCol (fibonacci.crossMatrix B thetaSphere thetaBranching true 1 true false)
      (fst' false true true) (fst' true false true) 1 ∧
    IsCol (fibonacci.crossMatrix B thetaSphere thetaBranching true 4 true false)
      (fst' true false true) (fst' false true true) 1 := by
  constructor <;> intro Z
  · rw [crossMatrix, if_pos (by decide)]
    simp only [Matrix.sum_apply, sum_V_fibonacci, Fintype.sum_bool]
    simp +decide [fst', Matrix.single_apply, eq_comm (a := Z)]
    refine if_congr Iff.rfl ?_ rfl
    exact (congrArg (starRingEnd ℂ) (hB _ _ _ _ _)).trans (by simp +decide [Anyon.fibR])
  · rw [crossMatrix, if_neg (by decide)]
    simp only [Matrix.sum_apply, sum_V_fibonacci, Fintype.sum_bool]
    simp +decide [fst', Matrix.single_apply, eq_comm (a := Z)]
    refine if_congr Iff.rfl ?_ rfl
    exact (hB _ _ _ _ _).trans (by simp +decide [Anyon.fibR])

/-- A configuration of the Fibonacci anyons on the theta graph with the labels `l`. -/
def fibConfig (l : Fin 3 → Bool) : (x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaSphere x
  | Sum.inl e => ⟨fun _ => l e, fun _ => rfl⟩
  | Sum.inr _ => none

/-- The states of an admissible configuration of the Fibonacci anyons. -/
theorem isStateAt_fibConfig (l : Fin 3 → Bool) (hl : Anyon.fibN (l 1) (l 0) (l 2)) {r : Fin 6}
    (hr : thetaSphere.IsRoot thetaBranching.1 r) (X : Σ a b c, fibonacci.V a b c) :
    fibonacci.IsStateAt thetaSphere thetaBranching.1 (fibConfig l) r X ↔
      X = fst' (l 1) (l 0) (l 2) hl := by
  have key : fibonacci.stateLabels thetaSphere thetaBranching.1 (fibConfig l) r =
      (l 1, l 0, l 2) := by
    have hr' : r = 2 ∨ r = 5 := by revert r; decide
    rcases hr' with rfl | rfl
    · rw [stateLabels, if_neg (by decide)]; rfl
    · rw [stateLabels, if_pos (by decide)]; rfl
  obtain ⟨a, b, c, v⟩ := X
  constructor
  · rintro ⟨h, -⟩
    rw [key] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact congrArg (fun w => (⟨l 1, l 0, l 2, w⟩ : Σ a b c, fibonacci.V a b c))
      (Subsingleton.elim _ _)
  · intro h
    rw [h]
    exact ⟨by rw [key]; rfl, Fintype.card_eq_one_iff.2 ⟨⟨hl⟩, fun _ => Subsingleton.elim _ _⟩⟩

/-- The steps along the loop of the first face. -/
theorem facial_loop : (facialSystem.loop 0).flatMap
      (fun x => chordSteps thetaSphere thetaBranching facialSystem x (facialSystem.chord x)) =
    [Sum.inl 0, Sum.inr (1, true, false), Sum.inr (4, true, false), Sum.inl 4] ∧
    (∀ w, w ∈ plaquetteVertices thetaSphere facialSystem 0) ∧
    ∀ e, (∀ x ∈ facialSystem.loop 0, x.2.1 = false → thetaSphere.edge x.1 ≠ e) → e = 2 := by
  have hp : Function.minimalPeriod facialSystem.next (facialSystem.start 0) = 2 := by
    have h4 : Function.IsPeriodicPt facialSystem.next 2 (facialSystem.start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt; decide
    have h2 : ¬ Function.IsPeriodicPt facialSystem.next 1 (facialSystem.start 0) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt; decide
    exact Function.minimalPeriod_eq_prime_pow (hp := Nat.fact_prime_two) (k := 0) h2 h4
  rw [plaquetteVertices, PlaquetteSystem.loop, hp]
  decide

/-- An entry of a plaquette operator of the Fibonacci anyons that changes the first edge, given
the entry of the transfer matrix. -/
theorem fibPlaquette_entry (B : fibonacci.Braiding) (l l' : Fin 3 → Bool)
    (hl : Anyon.fibN (l 1) (l 0) (l 2)) (hl' : Anyon.fibN (l' 1) (l' 0) (l' 2))
    (h2 : l' 2 = l 2) (h0 : ¬ Anyon.fibN false (l' 0) (l 0))
    (hJ : Anyon.fibN true (l' 0) (l 0)) :
    (fibonacci.walkerWangPlaquette B thetaSphere thetaBranching facialSystem 0
      (EuclideanSpace.single (fibConfig l) 1)).ofLp (fibConfig l') =
      (Real.goldenRatio : ℂ) / (1 + (Real.goldenRatio : ℂ) ^ 2) *
        fibonacci.transferMatrix B thetaSphere thetaBranching facialSystem 0 true
          (onLoop fibonacci thetaSphere facialSystem 0 (fun _ => fst' (l' 1) (l' 0) (l' 2) hl')
            (fst' true (l' 0) (l 0) hJ))
          (onLoop fibonacci thetaSphere facialSystem 0 (fun _ => fst' (l 1) (l 0) (l 2) hl)
            (fst' true (l' 0) (l 0) hJ)) := by
  have key := fun s => loopOp_single_apply fibonacci B thetaSphere thetaBranching facialSystem 0
    (fibConfig l) (fibConfig l') 0 (rest := (facialSystem.start 0).2) rfl (by decide)
    (fun _ => fst' (l 1) (l 0) (l 2) hl) (fun _ => fst' (l' 1) (l' 0) (l' 2) hl')
    (fun e h => by
      obtain rfl := facial_loop.2.2 e h
      exact h2) (fun _ => rfl) (by decide)
    (fun r hr X => isStateAt_fibConfig l hl hr X) (fun r hr X => isStateAt_fibConfig l' hl' hr X) s
  rw [walkerWangPlaquette]
  simp only [Fintype.sum_bool, _root_.smul_apply, _root_.add_apply, WithLp.ofLp_smul,
    WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, key, smul_eq_mul, qdim_fibonacci]
  rw [sum_V_fibonacci, sum_V_fibonacci, dif_pos, dif_neg]
  · have alg : ∀ (g : ℝ) (X : ℂ),
        (((g * g + 1 * 1 : ℝ) : ℂ))⁻¹ * ((g : ℂ) * X + ((1 : ℝ) : ℂ) * 0) =
          (g : ℂ) / (1 + (g : ℂ) ^ 2) * X := by
      intro g X
      push_cast
      rw [div_eq_mul_inv]
      ring_nf
    simp only [Bool.false_eq_true, if_false, if_true]
    exact (alg _ _).trans rfl
  · exact h0
  · exact hJ

/-- A loop of Fibonacci anyons along a face is created from the vacuum with the coefficient
`d_τ / D²`. -/
theorem facial_vacuum {B : fibonacci.Braiding}
    (hB : ∀ a b c i j, B.R a b c i j = Anyon.fibR a b c) :
    (fibonacci.walkerWangPlaquette B thetaSphere thetaBranching facialSystem 0
      (EuclideanSpace.single (fibConfig ![false, false, false]) 1)).ofLp
        (fibConfig ![true, true, false]) =
      (Real.goldenRatio : ℂ) / (1 + (Real.goldenRatio : ℂ) ^ 2) := by
  obtain ⟨hsteps, hv, -⟩ := facial_loop
  rw [fibPlaquette_entry B ![false, false, false] ![true, true, false] (by decide) (by decide)
    rfl (by decide) (by decide), transferMatrix, hsteps]
  have h := isCol_steps _ (isCol_inl fibonacci B thetaSphere thetaBranching facialSystem 0
      (d := 0) (v := 0) rfl hv (G := ![fst' false false false, fst' false false false])
      (G' := ![fst' true true false, fst' false false false])
      (fun w hw => by fin_cases w <;> simp_all) fibSlide0_vacuum) <|
    isCol_steps _ (isCol_inr fibonacci B thetaSphere thetaBranching facialSystem 0
      (fibCross hB).1) <|
    isCol_steps _ (isCol_inr fibonacci B thetaSphere thetaBranching facialSystem 0
      (fibCross hB).2) <|
    isCol_steps _ (isCol_inl fibonacci B thetaSphere thetaBranching facialSystem 0
      (d := 4) (v := 1) rfl hv (G' := ![fst' true true false, fst' true true false])
      (fun w hw => by fin_cases w <;> simp_all) fibSlide4_vacuum) <|
    isCol_nil _ _
  have e1 : (fun _ => fst' false false false : Fin 2 → Σ a b c, fibonacci.V a b c) =
      ![fst' false false false, fst' false false false] := by funext w; fin_cases w <;> rfl
  have e2 : (fun _ => fst' true true false : Fin 2 → Σ a b c, fibonacci.V a b c) =
      ![fst' true true false, fst' true true false] := by funext w; fin_cases w <;> rfl
  conv_rhs => rw [← mul_one ((Real.goldenRatio : ℂ) / _)]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [← show (1 : ℂ) * 1 * 1 * 1 * 1 = 1 by ring]
  refine Eq.trans ?_ ((h _).trans (if_pos rfl))
  exact congrArg₂ _ (Prod.ext (funext fun w => congrFun e2 w.1) rfl)
    (Prod.ext (funext fun w => congrFun e1 w.1) rfl)

/-- On the way back to its start a Fibonacci string that runs along one side of a face is moved
to the other side with the factor `φ⁻¹`, a ratio of quantum dimensions at the fusion vertex. -/
theorem facial_string {B : fibonacci.Braiding}
    (hB : ∀ a b c i j, B.R a b c i j = Anyon.fibR a b c) :
    (fibonacci.walkerWangPlaquette B thetaSphere thetaBranching facialSystem 0
      (EuclideanSpace.single (fibConfig ![true, false, true]) 1)).ofLp
        (fibConfig ![false, true, true]) = 1 / (1 + (Real.goldenRatio : ℂ) ^ 2) := by
  obtain ⟨hsteps, hv, -⟩ := facial_loop
  rw [fibPlaquette_entry B ![true, false, true] ![false, true, true] (by decide) (by decide)
    rfl (by decide) (by decide), transferMatrix, hsteps]
  have h := isCol_steps _ (isCol_inl fibonacci B thetaSphere thetaBranching facialSystem 0
      (d := 0) (v := 0) rfl hv (G := ![fst' false true true, fst' false true true])
      (G' := ![fst' true false true, fst' false true true])
      (fun w hw => by fin_cases w <;> simp_all) fibSlide0_string) <|
    isCol_steps _ (isCol_inr fibonacci B thetaSphere thetaBranching facialSystem 0
      (fibCross hB).1) <|
    isCol_steps _ (isCol_inr fibonacci B thetaSphere thetaBranching facialSystem 0
      (fibCross hB).2) <|
    isCol_nil _ _
  have last : fibonacci.stepMatrix B thetaSphere thetaBranching facialSystem 0 true (Sum.inl 4)
      (onLoop fibonacci thetaSphere facialSystem 0 (fun _ => fst' true false true)
        (fst' true false true))
      (onLoop fibonacci thetaSphere facialSystem 0 ![fst' true false true, fst' false true true]
        (fst' false true true)) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    simp only [stepMatrix, Matrix.of_apply, dif_pos (hv (thetaSphere.vert 4)), onLoop]
    refine (if_pos fun w hw => ?_).trans fibSlide4_string
    obtain ⟨w, hw'⟩ := w
    fin_cases w
    · rfl
    · exact absurd (Subtype.ext rfl) hw
  have e1 : (fun _ => fst' false true true : Fin 2 → Σ a b c, fibonacci.V a b c) =
      ![fst' false true true, fst' false true true] := by funext w; fin_cases w <;> rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have e : ∀ {L : List _} {i j : _} {k : ℂ}, IsCol ((L.map (fibonacci.stepMatrix B thetaSphere
      thetaBranching facialSystem 0 true)).reverse.prod) i j k → ∀ a z,
      ((L ++ [a]).map (fibonacci.stepMatrix B thetaSphere thetaBranching facialSystem 0
        true)).reverse.prod z i = fibonacci.stepMatrix B thetaSphere thetaBranching facialSystem 0
          true a z j * k := by
    intro L i j k hL a z
    rw [List.map_append, List.reverse_append, List.prod_append, List.map_singleton,
      List.reverse_singleton, List.prod_singleton, Matrix.mul_apply,
      Fintype.sum_eq_single j fun y hy => by rw [hL y, if_neg hy, mul_zero], hL j, if_pos rfl]
  have h' := e h (Sum.inl 4) (onLoop fibonacci thetaSphere facialSystem 0
    (fun _ => fst' true false true) (fst' true false true))
  rw [last] at h'
  have e2 : onLoop fibonacci thetaSphere facialSystem 0 (fun _ => fst' false true true)
      (fst' true false true) = onLoop fibonacci thetaSphere facialSystem 0
        ![fst' false true true, fst' false true true] (fst' true false true) :=
    Prod.ext (funext fun w => congrFun e1 w.1) rfl
  refine (congrArg ((Real.goldenRatio : ℂ) / _ * ·) ((congrArg₂ _ rfl e2).trans h')).trans ?_
  have hg : (Real.goldenRatio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.goldenRatio_pos.ne'
  rw [Complex.ofReal_inv]
  generalize (Real.goldenRatio : ℂ) = g at hg ⊢
  simp [div_eq_mul_inv, mul_right_comm g, mul_inv_cancel₀ hg]

/-- Bending a Fibonacci string at a fusion vertex: past a vacuum leg under the root the
amplitude is one, and turning a leg with a string into a pair from the vacuum costs `φ⁻¹`. -/
theorem fibSlide_weights :
    fibonacci.slideMatrix thetaSphere thetaBranching true 5
      (fst' true true false, fst' true true false) (fst' false true true, fst' true false true) = 1 ∧
    fibonacci.slideMatrix thetaSphere thetaBranching true 3
      (fst' true true false, fst' true true false) (fst' true false true, fst' false true true) =
        ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  constructor
  · rw [slideMatrix, if_pos (by decide), if_pos (by decide)]
    simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_fibonacci,
      Fintype.sum_bool]
    simp +decide [fst', fibonacci_F, Anyon.fibF, qdim_fibonacci]
    rw [Real.sqrt_mul_self (by positivity), ← Complex.ofReal_ofNat 2]
    norm_cast
    rw [Real.goldenRatio]
    field_simp
  · rw [slideMatrix, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
    simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_fibonacci,
      Fintype.sum_bool]
    simp +decide [fst', fibonacci_F, Anyon.fibF, qdim_fibonacci]
    rw [Real.sqrt_mul_self (by positivity)]
    push_cast
    rfl

end Fibonacci

section ThirdRoots

/-- A state of the theory of the group of order three. -/
def st₃ (a b c : ZMod 3) (h : a + b = c := by decide) : Σ a b c, zmodThree.V a b c :=
  ⟨a, b, c, ⟨h⟩⟩

/-- The F-symbols of the theory of order three. -/
theorem zmodThree_F (a b c u : ZMod 3) (l r) :
    zmodThree.F a b c u l r = zmodThreeCocycle a b c := rfl

/-- At the three corners where a slide undoes an F-move, the third roots of unity of the theory
of order three come conjugated: `ζ²` and not `ζ`. -/
theorem zmodThree_slide_conj :
    zmodThree.slideMatrix thetaSphere thetaBranching 1 5 (st₃ 2 1 0, st₃ 1 2 0)
        (st₃ 0 1 1, st₃ 1 0 1) = ZMod.stdAddChar (2 : ZMod 3) ∧
      zmodThree.slideMatrix thetaSphere thetaBranching 1 3 (st₃ 2 2 1, st₃ 0 1 1)
        (st₃ 2 1 0, st₃ 1 1 2) = ZMod.stdAddChar (2 : ZMod 3) ∧
      zmodThree.slideMatrix thetaSphere thetaBranching 1 0 (st₃ 0 1 1, st₃ 2 1 0)
        (st₃ 2 2 1, st₃ 1 1 2) = ZMod.stdAddChar (2 : ZMod 3) := by
  have hz : star (ZMod.stdAddChar (1 : ZMod 3)) = ZMod.stdAddChar (2 : ZMod 3) := by
    rw [show (2 : ZMod 3) = -1 by decide]
    exact (AddChar.map_neg_eq_conj _ _).symm
  have hz' : (starRingEnd ℂ) (ZMod.stdAddChar (1 : ZMod 3)) = ZMod.stdAddChar (2 : ZMod 3) := hz
  have he1 : zmodThreeExp 2 1 1 = 1 := by decide
  have he2 : zmodThreeExp 1 2 1 = 1 := by decide
  have hl : ∀ {a b c d e f : ZMod 3 → ZMod 3} (x y : Σ e' : ZMod 3,
      zmodThree.V (a e') (b e') (c e') × zmodThree.V (d e') (e e') (f e')), x.1 = y.1 → x = y := by
    rintro a b c d e f ⟨x, ⟨x1⟩, ⟨x2⟩⟩ ⟨y, ⟨y1⟩, ⟨y2⟩⟩ rfl
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [slideMatrix, if_pos (by decide), if_pos (by decide)]
    simp only [Matrix.sum_apply]
    rw [Fintype.sum_eq_single (2 : ZMod 3), Fintype.sum_eq_single (1 : ZMod 3),
      Fintype.sum_eq_single (1 : ZMod 3),
      Fintype.sum_eq_single ⟨(0 : ZMod 3), ⟨by decide⟩, ⟨by decide⟩⟩,
      Fintype.sum_eq_single ⟨(0 : ZMod 3), ⟨by decide⟩, ⟨by decide⟩⟩]
    · simp [st₃, zmodThreeCocycle, zmodThree_F, qdim_zmodThree, he2, hz']
    all_goals
      intro x hx
      first
        | have hx' : x.1 ≠ 0 := fun h => hx (hl _ _ h)
        | skip
      simp only [Matrix.single_apply]
      first
        | simp [st₃, *]; done
        | exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ =>
            if_neg fun h => hx (congrArg (fun z => z.1.2.2.1) h.2)
  · rw [slideMatrix, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
    simp only [Matrix.sum_apply]
    rw [Fintype.sum_eq_single (2 : ZMod 3), Fintype.sum_eq_single (1 : ZMod 3),
      Fintype.sum_eq_single (1 : ZMod 3),
      Fintype.sum_eq_single ⟨(0 : ZMod 3), ⟨by decide⟩, ⟨by decide⟩⟩,
      Fintype.sum_eq_single ⟨(2 : ZMod 3), ⟨by decide⟩, ⟨by decide⟩⟩]
    · simp [st₃, zmodThreeCocycle, zmodThree_F, qdim_zmodThree, he1, hz']
    all_goals
      intro x hx
      first
        | have hx' : x.1 ≠ 0 := fun h => hx (hl _ _ h)
        | have hx' : x.1 ≠ 2 := fun h => hx (hl _ _ h)
        | skip
      simp only [Matrix.single_apply]
      first
        | simp [st₃, *]; done
        | exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ =>
            if_neg fun h => hx (congrArg (fun z => z.1.2.2.1) h.1)
  · rw [slideMatrix, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    simp only [Matrix.sum_apply]
    rw [Fintype.sum_eq_single (2 : ZMod 3), Fintype.sum_eq_single (1 : ZMod 3),
      Fintype.sum_eq_single (1 : ZMod 3),
      Fintype.sum_eq_single ⟨(0 : ZMod 3), ⟨by decide⟩, ⟨by decide⟩⟩,
      Fintype.sum_eq_single ⟨(2 : ZMod 3), ⟨by decide⟩, ⟨by decide⟩⟩]
    · simp [st₃, zmodThreeCocycle, zmodThree_F, he1, hz']
    all_goals
      intro x hx
      first
        | have hx' : x.1 ≠ 0 := fun h => hx (hl _ _ h)
        | have hx' : x.1 ≠ 2 := fun h => hx (hl _ _ h)
        | skip
      simp only [Matrix.single_apply]
      first
        | simp [st₃, *]; done
        | exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ =>
            if_neg fun h => hx (congrArg (fun z => z.1.2.2.1) h.2)

end ThirdRoots

section Locality

open CombinatorialMapB.Dumbbell

/-- A configuration of the semions on the dumbbell with the labels `l` on the edges. -/
def dumbConfig (l : Fin 3 → ℤˣ) : (x : Fin 3 ⊕ Fin 2) → semion.SiteBasis dumbbell x
  | Sum.inl e => ⟨fun _ => l e, fun _ => (Int.units_inv_eq_self _).symm⟩
  | Sum.inr _ => none

/-- The one step along the loop of the dumbbell. -/
theorem dumbbell_loop : (loopSystem.loop 0).flatMap
      (fun x => chordSteps dumbbell dumbbellBranching loopSystem x (loopSystem.chord x)) =
    [Sum.inl 0] ∧
    (∀ w, w ∈ plaquetteVertices dumbbell loopSystem 0 ↔ w = 0) ∧
    (∀ x ∈ loopSystem.loop 0, dumbbell.edge x.1 = 0) := by
  have hp : Function.minimalPeriod loopSystem.next (loopSystem.start 0) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (by unfold Function.IsFixedPt; decide)
  rw [plaquetteVertices, PlaquetteSystem.loop, hp]
  decide

/-- A slide of a vacuum string at the vertex of a loop without labels. -/
theorem dumbSlide : semion.slideMatrix dumbbell dumbbellBranching 1 0 (st 1 1, st 1 1)
    (st 1 1, st 1 1) = 1 := by
  rw [slideMatrix, if_neg (by decide), if_pos (by decide), if_pos (by decide)]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
    UnitsInt.univ]
  simp +decide [st, Finset.sum_insert, semion_F, semionCocycle, Matrix.single_apply]

/-- The plaquette of the first loop keeps the vacuum with the amplitude one half and does not
flip the label of the far loop, at whose vertex it does not pass. -/
theorem dumbbell_locality :
    (semion.walkerWangPlaquette semionBraiding dumbbell dumbbellBranching loopSystem 0
      (EuclideanSpace.single (dumbConfig ![1, 1, 1]) 1)).ofLp (dumbConfig ![1, 1, 1]) = 1 / 2 ∧
    (semion.walkerWangPlaquette semionBraiding dumbbell dumbbellBranching loopSystem 0
      (EuclideanSpace.single (dumbConfig ![1, 1, 1]) 1)).ofLp (dumbConfig ![1, 1, -1]) = 0 := by
  obtain ⟨hsteps, hv, hedge⟩ := dumbbell_loop
  have key : ∀ s, (semion.walkerWangLoopOp semionBraiding dumbbell dumbbellBranching loopSystem 0 s
      (EuclideanSpace.single (dumbConfig ![1, 1, 1]) 1)).ofLp (dumbConfig ![1, 1, 1]) =
        if s = 1 then 1 else 0 := by
    intro s
    rw [walkerWangLoopOp, toEuclideanCLM_single]
    simp only [Matrix.of_apply]
    refine (if_pos ⟨fun _ _ => True.intro, fun _ _ => True.intro⟩).trans ?_
    rw [Fintype.sum_eq_single (fun _ => st 1 1) fun X hX => ?_,
      Fintype.sum_eq_single (fun _ => st 1 1) fun X hX => ?_]
    rotate_left
    · refine Finset.sum_eq_zero fun ψ _ => if_neg fun h => hX (funext fun w => ?_)
      obtain ⟨w, hw⟩ := w
      obtain rfl := (hv w).1 hw
      have h' := (h ⟨0, hw⟩ 1 rfl (by decide)).2.1
      exact semion_state_ext (congrArg (·.1) h') (congrArg (·.2.1) h')
    · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun ψ _ =>
        if_neg fun h => hX (funext fun w => ?_)
      obtain ⟨w, hw⟩ := w
      obtain rfl := (hv w).1 hw
      have h' := (h ⟨0, hw⟩ 1 rfl (by decide)).1.1
      exact semion_state_ext (congrArg (·.1) h') (congrArg (·.2.1) h')
    rw [sum_V_semion]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [dif_pos (by decide), if_pos rfl, if_pos]
      · rw [transferMatrix, hsteps]
        simp only [List.map_cons, List.map_nil, List.reverse_singleton, List.prod_singleton,
          stepMatrix, Matrix.of_apply]
        rw [dif_pos ((hv _).2 (by decide)), if_pos fun _ _ => True.intro]
        exact dumbSlide
      · rintro ⟨w, hw⟩ r hr hroot
        obtain rfl := (hv w).1 hw
        have hr' : r = 1 := by
          change dumbbell.vert r = 0 at hr
          clear hw
          revert hr hroot; revert r; decide
        subst hr'
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        all_goals first
          | exact Fintype.card_eq_one_iff.2
              ⟨⟨rfl⟩, fun _ => Subsingleton.elim (α := PLift _) _ _⟩
          | rfl
    · rw [dif_neg (by decide), if_neg (by decide)]
  constructor
  · rw [walkerWangPlaquette, qdim_sum_semion]
    simp [UnitsInt.univ, qdim_semion, key]
  · rw [walkerWangPlaquette]
    have h0 : ∀ s, (semion.walkerWangLoopOp semionBraiding dumbbell dumbbellBranching loopSystem
        0 s (EuclideanSpace.single (dumbConfig ![1, 1, 1]) 1)).ofLp (dumbConfig ![1, 1, -1]) =
          0 := by
      intro s
      rw [walkerWangLoopOp, toEuclideanCLM_single]
      simp only [Matrix.of_apply]
      refine if_neg fun h => ?_
      have := h.1 2 fun x hx _ => by rw [hedge x hx]; decide
      exact absurd this (by decide)
    simp [h0]

end Locality

section Laws

open scoped InnerProductSpace

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} (B : T.Braiding) {Γ : CombinatorialMapB D V E F} (hΓ : Γ.IsTrivalent)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} [Fintype P] (L : Γ.PlaquetteSystem P)
include hΓ

/-- Property (projectors). The plaquette operators are orthogonal projections, and they commute
with one another and with the vertex operators. -/
theorem isStarProjection_walkerWangPlaquette :
    (∀ p, IsStarProjection (T.walkerWangPlaquette B Γ b L p)) ∧
      (∀ p q, Commute (T.walkerWangPlaquette B Γ b L p) (T.walkerWangPlaquette B Γ b L q)) ∧
      ∀ v p, Commute (T.vertexProj Γ b v) (T.walkerWangPlaquette B Γ b L p) := by
  obtain ⟨-, hp, -, hvp, hpq, -⟩ := walkerWang_commuting_projectors_of_local (L := L) hΓ
    (isBondGauge_bondGauge B) (fusesAtVisits (b := b) B hΓ L) (isUnitaryAtVisits hΓ)
    (isTrivialForVacuum hΓ) fun _ _ hne s t =>
      ⟨exchangesAtEqualDarts B hΓ hne s t, exchangesAtOppositeDarts B hΓ hne s t⟩
  exact ⟨hp, hpq, hvp⟩

omit [Fintype P] in
/-- Property (empty string). The string with the vacuum label changes no other string. -/
theorem walkerWangLoopOp_one_mul (p : P) (s : M) :
    T.walkerWangLoopOp B Γ b L p T.one * T.walkerWangLoopOp B Γ b L p s =
      T.walkerWangLoopOp B Γ b L p s := by
  rw [walkerWangLoopOp_mul_of_local hΓ (isBondGauge_bondGauge B) (fusesAtVisits B hΓ L),
    Finset.sum_eq_single s (fun u _ hu => ?_) (by simp)]
  · have : Fintype.card (T.V T.one s s) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨T.unitR s, T.unitR_unique s⟩
    rw [this, Nat.cast_one, one_smul]
  · have : IsEmpty (T.V T.one s u) := ⟨fun x => hu (T.vacuum_left s u x).symm⟩
    rw [Fintype.card_eq_zero]
    refine ContinuousLinearMap.ext fun x => ?_
    simp

/-- Property (energy). The Hamiltonian is self-adjoint, the energy of a vector exceeds minus the
number of terms times its square norm by the squares of the distances to the ranges of the
terms, and it has this lowest value exactly on the vectors that all terms fix. -/
theorem walkerWangHamiltonian_energy :
    IsSelfAdjoint (T.walkerWangHamiltonian B Γ b L) ∧
      ∀ w,
        (⟪w, T.walkerWangHamiltonian B Γ b L w⟫_ℂ).re +
            (Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 =
          (∑ v, ‖w - T.vertexProj Γ b v w‖ ^ 2) +
            ∑ p, ‖w - T.walkerWangPlaquette B Γ b L p w‖ ^ 2 ∧
        ((⟪w, T.walkerWangHamiltonian B Γ b L w⟫_ℂ).re =
            -(Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 ↔
          (∀ v, T.vertexProj Γ b v w = w) ∧ ∀ p, T.walkerWangPlaquette B Γ b L p w = w) := by
  obtain ⟨hp, -, -⟩ := isStarProjection_walkerWangPlaquette B hΓ b L
  have hv : ∀ v, IsStarProjection (T.vertexProj Γ b v) := isStarProjection_vertexProj
  refine ⟨?_, fun w => ?_⟩
  · rw [isSelfAdjoint_iff, walkerWangHamiltonian, ContinuousLinearMap.star_eq_adjoint, map_sub,
      map_neg, map_sum, map_sum]
    simp only [← ContinuousLinearMap.star_eq_adjoint, (hv _).isSelfAdjoint.star_eq,
      (hp _).isSelfAdjoint.star_eq]
  have gap : ∀ {A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}, IsStarProjection A →
      ‖w - A w‖ ^ 2 = ‖w‖ ^ 2 - (⟪w, A w⟫_ℂ).re := by
    intro A hA
    have h2 : ⟪A w, A w⟫_ℂ = ⟪w, A w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hA.isSelfAdjoint.star_eq, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        hA.isIdempotentElem.eq]
    rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (A w), h2]
    simp only [RCLike.re_to_complex]
    ring
  have he : (⟪w, T.walkerWangHamiltonian B Γ b L w⟫_ℂ).re +
      (Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 =
      (∑ v, ‖w - T.vertexProj Γ b v w‖ ^ 2) +
        ∑ p, ‖w - T.walkerWangPlaquette B Γ b L p w‖ ^ 2 := by
    simp only [gap (hv _), gap (hp _), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, walkerWangHamiltonian, _root_.neg_apply, _root_.sub_apply,
      _root_.sum_apply, inner_sub_right, inner_neg_right, inner_sum, Complex.sub_re,
      Complex.neg_re, Complex.re_sum]
    ring
  refine ⟨he, ?_⟩
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_mul, neg_neg, he,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _)
      (Finset.sum_nonneg fun p _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_imp_iff, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact and_congr (forall_congr' fun v => eq_comm) (forall_congr' fun p => eq_comm)

end Laws

section SemionString

universe u

variable {D : Type} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*}
  (L : Γ.PlaquetteSystem P)

/-- Property (semion). The semion string squares to the empty string. -/
theorem walkerWangLoopOp_semion_sq (hΓ : Γ.IsTrivalent) (p : P) :
    semion.walkerWangLoopOp semionBraiding Γ b L p (-1) *
        semion.walkerWangLoopOp semionBraiding Γ b L p (-1) =
      semion.walkerWangLoopOp semionBraiding Γ b L p 1 := by
  rw [walkerWangLoopOp_mul_of_local hΓ (isBondGauge_bondGauge semionBraiding)
    (fusesAtVisits semionBraiding hΓ L), Finset.sum_eq_single (1 : ℤˣ) (fun u _ hu => ?_) (by simp)]
  · have h : Fintype.card (semion.V (-1) (-1) 1) = 1 := by
      rw [← mul_one (Fintype.card _), ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        sum_V_semion]
      simp
    rw [h, Nat.cast_one, one_smul]
  · have h : Fintype.card (semion.V (-1) (-1) u) = 0 := by
      rw [← mul_one (Fintype.card _), ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        sum_V_semion, dif_neg]
      exact fun h => hu (h.symm.trans (by decide))
    rw [h]
    refine ContinuousLinearMap.ext fun x => ?_
    simp

end SemionString

end WalkerWangTest

end FusionTheory
