/-
Tests for closed subvarieties of a product of two Grassmannians.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety
import Canon.Lemmas.Grassmannian.RealTopology
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for closed subvarieties of a product of two Grassmannians

* Every point has a coframe, its members are linearly independent, the Plücker coordinates of
  a coframe are not all zero, change by the determinant under a change of coframe and determine
  the point.
* The empty set, the whole product, single points, intersections and finite unions of closed sets
  are closed, so two points of the projective line are closed, which no linear equations cut out;
  in the projective line an infinite set with infinite complement is not.
* Arbitrary intersections of closed sets are closed; the incidence set `{(U, W) | W ≤ U}` and the
  diagonal are closed, and the diagonal of two projective lines is not a product of two sets.  An
  infinite set of pairs that meets each line of either ruling at most once is not closed.
* The identity, constant maps, the exchange of the two factors and composites of regular maps are
  regular, and regular maps are continuous for the Zariski topology; exchanging two points of the
  projective line is not regular, in either factor.
  The map from the plane conic `x z = y²` to the projective line is regular, though no one family
  of polynomials gives it everywhere, and so is its inverse, though no linear polynomials give it.
* In the classical topology the subspaces through a given vector form a closed set, and the
  points `[1 : t]` of the complex projective line tend to `[1 : 0]`, which is not an open point.
* A complex Grassmannian is compact Hausdorff in the classical topology, so it is not its Zariski
  topology, Zariski closed sets are closed in it, and the projective line is homeomorphic to the
  two-sphere.
* In a Euclidean space the classical topology is the quotient topology of the orthonormal frames,
  and that of the orthogonal projections.
-/

namespace Module.Grassmannian
namespace PairVarietySanity

open MvPolynomial

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b l : ℕ}

theorem finrank_quotient (W : Grassmannian K V l) : finrank K (V ⧸ W.toSubmodule) = l := by
  have h := congrFun (rankAtStalk_eq_finrank_of_free (R := K) (M := V ⧸ W.toSubmodule))
    (⊥ : PrimeSpectrum K)
  rw [W.rankAtStalk_eq] at h
  simpa using h.symm

/-- Every point of the Grassmannian has a coframe, at which the coordinate map onto `K^l` is
onto. -/
theorem exists_isCoframe (W : Grassmannian K V l) : ∃ φ, W.IsCoframe φ := by
  let e : (V ⧸ W.toSubmodule) ≃ₗ[K] (Fin l → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_quotient, finrank_fin_fun])
  refine ⟨fun i => (LinearMap.proj i).comp (e.toLinearMap.comp W.toSubmodule.mkQ), ?_⟩
  rw [IsCoframe]
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.proj_apply, Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_eq_zero W.toSubmodule, ← e.map_eq_zero_iff, funext_iff]
  rfl

/-- A coframe gives a surjection onto `K^l`. -/
theorem surjective_of_isCoframe {W : Grassmannian K V l} {φ : Fin l → Dual K V}
    (h : W.IsCoframe φ) : Function.Surjective (LinearMap.pi φ) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_fin_fun, ← (LinearMap.quotKerEquivRange (LinearMap.pi φ)).finrank_eq,
    show LinearMap.ker (LinearMap.pi φ) = W.toSubmodule by rw [LinearMap.ker_pi]; exact h,
    finrank_quotient]

/-- The members of a coframe are linearly independent. -/
theorem linearIndependent_of_isCoframe {W : Grassmannian K V l} {φ : Fin l → Dual K V}
    (h : W.IsCoframe φ) : LinearIndependent K φ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨v, hv⟩ := surjective_of_isCoframe h (Pi.single i 1)
  have := LinearMap.congr_fun hg v
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at this
  simpa [fun j => show φ j v = (Pi.single i (1 : K) : Fin l → K) j from congrFun hv j,
    Pi.single_apply] using this

/-- Some Plücker coordinate of a coframe is `1`. -/
theorem exists_pluckerCoord_eq_one {W : Grassmannian K V l} {φ : Fin l → Dual K V}
    (h : W.IsCoframe φ) : ∃ v, pluckerCoord φ v = 1 := by
  choose v hv using fun j => surjective_of_isCoframe h (Pi.single j 1)
  refine ⟨v, ?_⟩
  rw [pluckerCoord, show (Matrix.of fun i j => φ i (v j)) = (1 : Matrix (Fin l) (Fin l) K) by
    ext i j
    rw [Matrix.of_apply, show φ i (v j) = (Pi.single j (1 : K) : Fin l → K) i from
      congrFun (hv j) i, Matrix.one_apply, Pi.single_apply], Matrix.det_one]

/-- A change of coframe multiplies all coordinates by one determinant. -/
theorem pluckerCoord_changeCoframe (A : Matrix (Fin l) (Fin l) K) (φ : Fin l → Dual K V)
    (v : Fin l → V) :
    pluckerCoord (fun i => ∑ k, A i k • φ k) v = A.det * pluckerCoord φ v := by
  rw [pluckerCoord, pluckerCoord, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

/-- A point contains exactly the vectors at which every coordinate with that vector in one place
vanishes: the coordinates determine the point. -/
theorem mem_iff_pluckerCoord_update {W : Grassmannian K V l} {φ : Fin l → Dual K V}
    (h : W.IsCoframe φ) (x : V) :
    x ∈ W.toSubmodule ↔ ∀ v i, pluckerCoord φ (Function.update v i x) = 0 := by
  have hmem : x ∈ W.toSubmodule ↔ ∀ i, φ i x = 0 := by
    rw [← h, Submodule.mem_iInf]; rfl
  refine ⟨fun hx v i => Matrix.det_eq_zero_of_column_eq_zero i fun k => ?_, fun H => hmem.2 ?_⟩
  · simp [hmem.1 hx k]
  intro i
  choose v hv using fun j => surjective_of_isCoframe h (Pi.single j 1)
  have hc := H v i
  rw [pluckerCoord] at hc
  rwa [show (Matrix.of fun k j => φ k (Function.update v i x j)) =
    (1 : Matrix (Fin l) (Fin l) K).updateCol i (fun k => φ k x) by
      ext k j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Matrix.updateCol_ne hj, Matrix.of_apply, Function.update_of_ne hj,
          show φ k (v j) = (Pi.single j (1 : K) : Fin l → K) k from congrFun (hv j) k,
          Matrix.one_apply, Pi.single_apply],
    ← Matrix.cramer_apply, Matrix.cramer_one] at hc

/-- Points with a common coframe are equal. -/
theorem eq_of_isCoframe {W W' : Grassmannian K V l} {φ : Fin l → Dual K V} (h : W.IsCoframe φ)
    (h' : W'.IsCoframe φ) : W = W' :=
  Grassmannian.ext (h.symm.trans h')

/-- Coframes of the same point have proportional coordinates. -/
theorem pluckerCoord_proportional {W : Grassmannian K V l} {φ φ' : Fin l → Dual K V}
    (h : W.IsCoframe φ) (h' : W.IsCoframe φ') (v v' : Fin l → V) :
    pluckerCoord φ' v * pluckerCoord φ v' = pluckerCoord φ' v' * pluckerCoord φ v := by
  have hspan : ∀ i, φ' i ∈ Submodule.span K (Set.range φ) := fun i =>
    mem_span_of_iInf_ker_le_ker (h.le.trans (h'.ge.trans (iInf_le _ i)))
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (hspan i)
  have : φ' = fun i => ∑ k, (Matrix.of A) i k • φ k := funext fun i => (hA i).symm
  rw [this, pluckerCoord_changeCoframe, pluckerCoord_changeCoframe]
  ring

/-- The whole product is closed. -/
theorem isZariskiClosedPair_univ :
    IsZariskiClosedPair (Set.univ : Set (Grassmannian K V a × Grassmannian K V b)) :=
  ⟨∅, fun _ _ _ _ _ => by simp⟩

/-- The empty set is closed. -/
theorem isZariskiClosedPair_empty :
    IsZariskiClosedPair (∅ : Set (Grassmannian K V a × Grassmannian K V b)) :=
  ⟨{1}, fun _ _ _ _ _ => by simp⟩

/-- An intersection of two closed sets is closed. -/
theorem isZariskiClosedPair_inter {S T : Set (Grassmannian K V a × Grassmannian K V b)}
    (hS : IsZariskiClosedPair S) (hT : IsZariskiClosedPair T) : IsZariskiClosedPair (S ∩ T) := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨P ∪ Q, fun W φ ψ h₁ h₂ => ?_⟩
  rw [Set.mem_inter_iff, hP W φ ψ h₁ h₂, hQ W φ ψ h₁ h₂]
  simp [or_imp, forall_and]

/-- Two subspaces of the same codimension, one inside the other, are equal. -/
theorem eq_of_le {W W' : Grassmannian K V l} (h : W.toSubmodule ≤ W'.toSubmodule) : W = W' := by
  refine Grassmannian.ext (le_antisymm h fun x hx => ?_)
  have hker : LinearMap.ker (Submodule.factor h) = ⊥ := by
    apply LinearMap.ker_eq_bot_of_injective
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_quotient, finrank_quotient])).2 (Submodule.factor_surjective h)
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (LinearMap.ker_eq_bot'.1 hker) _ (by simpa [Submodule.Quotient.mk_eq_zero] using hx)

/-- A single point is closed. -/
theorem isZariskiClosedPair_singleton (W₀ : Grassmannian K V a × Grassmannian K V b) :
    IsZariskiClosedPair ({W₀} : Set (Grassmannian K V a × Grassmannian K V b)) := by
  refine ⟨{p | (∃ x ∈ W₀.1.toSubmodule, ∃ v i, p = X (Sum.inl (Function.update v i x))) ∨
    ∃ x ∈ W₀.2.toSubmodule, ∃ v i, p = X (Sum.inr (Function.update v i x))},
    fun W φ ψ h₁ h₂ => ⟨?_, fun H => ?_⟩⟩
  · rintro rfl p (⟨x, hx, v, i, rfl⟩ | ⟨x, hx, v, i, rfl⟩) <;> rw [eval_X]
    · exact (mem_iff_pluckerCoord_update h₁ x).1 hx v i
    · exact (mem_iff_pluckerCoord_update h₂ x).1 hx v i
  refine (Prod.ext (eq_of_le fun x hx => ?_) (eq_of_le fun x hx => ?_)).symm
  · exact (mem_iff_pluckerCoord_update h₁ x).2 fun v i => by
      simpa [pairCoord] using H (X _) (Or.inl ⟨x, hx, v, i, rfl⟩)
  · exact (mem_iff_pluckerCoord_update h₂ x).2 fun v i => by
      simpa [pairCoord] using H (X _) (Or.inr ⟨x, hx, v, i, rfl⟩)

/-- Any intersection of closed sets is closed. -/
theorem isZariskiClosedPair_iInter {ι : Sort*}
    {S : ι → Set (Grassmannian K V a × Grassmannian K V b)}
    (hS : ∀ i, IsZariskiClosedPair (S i)) : IsZariskiClosedPair (⋂ i, S i) := by
  choose P hP using hS
  refine ⟨⋃ i, P i, fun W φ ψ h₁ h₂ => ?_⟩
  rw [Set.mem_iInter]
  constructor
  · intro h p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    exact (hP i W φ ψ h₁ h₂).1 (h i) p hi
  · exact fun h i => (hP i W φ ψ h₁ h₂).2 fun p hp => h p (Set.mem_iUnion.2 ⟨i, hp⟩)

/-- The incidence set of the pairs whose second subspace lies in the first is closed: it is cut
out by bilinear equations. -/
theorem isZariskiClosedPair_incidence :
    IsZariskiClosedPair
      {W : Grassmannian K V a × Grassmannian K V b | W.2.toSubmodule ≤ W.1.toSubmodule} := by
  refine ⟨{p | ∃ (v : Fin b → V) (u : V) (w : Fin a → V) (j : Fin a),
    p = X (Sum.inr v) * X (Sum.inl (Function.update w j u)) -
      ∑ i, X (Sum.inr (Function.update v i u)) * X (Sum.inl (Function.update w j (v i)))},
    fun W φ ψ hφ hψ => ⟨?_, fun h x hx => ?_⟩⟩
  · rintro hle p ⟨v, u, w, j, rfl⟩
    simp only [map_sub, map_mul, map_sum, eval_X, pairCoord, Sum.elim_inl, Sum.elim_inr,
      sub_eq_zero]
    exact (forall_mem_imp_iff_pluckerCoord hψ hφ LinearMap.id).1 (fun x hx => hle hx) v u w j
  · refine (forall_mem_imp_iff_pluckerCoord hψ hφ LinearMap.id).2 (fun v u w j => ?_) x hx
    have := h _ ⟨v, u, w, j, rfl⟩
    simpa [pairCoord, sub_eq_zero] using this

/-- The diagonal is closed. -/
theorem isZariskiClosedPair_diagonal :
    IsZariskiClosedPair {W : Grassmannian K V l × Grassmannian K V l | W.1 = W.2} := by
  convert isZariskiClosedPair_incidence (K := K) (V := V) (a := l) (b := l) using 1
  ext W
  exact ⟨fun h => (congrArg Grassmannian.toSubmodule h).ge, fun h => (eq_of_le h).symm⟩

/-- A constant map is regular. -/
theorem isRegularPairMap_const {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' : ℕ}
    (S : Set (Grassmannian K V a × Grassmannian K V b))
    (T : Set (Grassmannian K V' a' × Grassmannian K V' b')) (t : T) :
    IsRegularPairMap S T fun _ => t := by
  obtain ⟨φ₀, h₁⟩ := exists_isCoframe t.1.1
  obtain ⟨ψ₀, h₂⟩ := exists_isCoframe t.1.2
  refine fun x => ⟨fun v => C (pluckerCoord φ₀ v), fun w => C (pluckerCoord ψ₀ w),
    fun _ _ _ _ => ⟨?_, ?_⟩, fun y φ ψ φ' ψ' _ _ hφ' hψ' =>
      ⟨fun v v' => ?_, fun w w' => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_pluckerCoord_eq_one h₁
    exact ⟨v, by simp [hv]⟩
  · obtain ⟨w, hw⟩ := exists_pluckerCoord_eq_one h₂
    exact ⟨w, by simp [hw]⟩
  · simpa using pluckerCoord_proportional h₁ hφ' v v'
  · simpa using pluckerCoord_proportional h₂ hψ' w w'

/-- The identity is regular. -/
theorem isRegularPairMap_id (S : Set (Grassmannian K V a × Grassmannian K V b)) :
    IsRegularPairMap S S id := by
  refine fun x => ⟨fun v => X (Sum.inl v), fun w => X (Sum.inr w),
    fun φ ψ h₁ h₂ => ⟨?_, ?_⟩, fun y φ ψ φ' ψ' hφ hψ hφ' hψ' =>
      ⟨fun v v' => ?_, fun w w' => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_pluckerCoord_eq_one h₁
    exact ⟨v, by simp [pairCoord, hv]⟩
  · obtain ⟨w, hw⟩ := exists_pluckerCoord_eq_one h₂
    exact ⟨w, by simp [pairCoord, hw]⟩
  · simpa [pairCoord] using pluckerCoord_proportional hφ hφ' v v'
  · simpa [pairCoord] using pluckerCoord_proportional hψ hψ' w w'

/-- The exchange of the two factors is regular. -/
theorem isRegularPairMap_exchange :
    IsRegularPairMap (Set.univ : Set (Grassmannian K V a × Grassmannian K V b))
      (Set.univ : Set (Grassmannian K V b × Grassmannian K V a))
      fun W => ⟨(W.1.2, W.1.1), trivial⟩ := by
  refine fun x => ⟨fun v => X (Sum.inr v), fun w => X (Sum.inl w),
    fun φ ψ hφ hψ => ⟨?_, ?_⟩, fun y φ ψ φ' ψ' hφ hψ hφ' hψ' => ⟨fun v v' => ?_, fun w w' => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_pluckerCoord_eq_one hψ
    exact ⟨v, by simp [pairCoord, hv]⟩
  · obtain ⟨w, hw⟩ := exists_pluckerCoord_eq_one hφ
    exact ⟨w, by simp [pairCoord, hw]⟩
  · simpa [pairCoord] using pluckerCoord_proportional hψ hφ' v v'
  · simpa [pairCoord] using pluckerCoord_proportional hφ hψ' w w'

section Operations

/-- A union of two closed sets is closed. -/
theorem isZariskiClosedPair_union {S T : Set (Grassmannian K V a × Grassmannian K V b)}
    (hS : IsZariskiClosedPair S) (hT : IsZariskiClosedPair T) : IsZariskiClosedPair (S ∪ T) := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨Set.image2 (· * ·) P Q, fun W φ ψ h₁ h₂ => ?_⟩
  rw [Set.mem_union, hP W φ ψ h₁ h₂, hQ W φ ψ h₁ h₂, Set.forall_mem_image2]
  simp only [map_mul, mul_eq_zero]
  refine ⟨fun h p hp q hq => h.imp (fun h => h p hp) fun h => h q hq, fun h => ?_⟩
  by_contra! hc
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hc
  exact (h p hp q hq).elim hp' hq'

/-- A non-zero multiple of the coordinates of a point of positive codimension is again that of
a coframe. -/
theorem exists_scaled_coframe {W : Grassmannian K V l} {φ : Fin l → Dual K V}
    (h : W.IsCoframe φ) (hl : l ≠ 0) {c : K} (hc : c ≠ 0) :
    ∃ φ', W.IsCoframe φ' ∧ ∀ v, pluckerCoord φ' v = c * pluckerCoord φ v := by
  let i₀ : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
  let d : Fin l → K := fun i => if i = i₀ then c else 1
  have hd : ∀ i, d i ≠ 0 := fun i => by
    dsimp only [d]
    split <;> [exact hc; exact one_ne_zero]
  refine ⟨fun i => ∑ j, Matrix.diagonal d i j • φ j, ?_, fun v => ?_⟩
  · have e : ∀ i, (∑ j, Matrix.diagonal d i j • φ j) = d i • φ i := fun i => by
      simp [Matrix.diagonal_apply]
    simp only [IsCoframe, e, LinearMap.ker_smul _ _ (hd _)]
    exact h
  · rw [pluckerCoord_changeCoframe, Matrix.det_diagonal, Fintype.prod_ite_eq']

variable {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' : ℕ}

/-- Values proportional to the coordinates of a point, not zero at `v₀`, become the coordinates of
a coframe once those of a point of codimension `0` are replaced by `1`. -/
theorem exists_coframe_of_proportional {W : Grassmannian K V l} {φ : Fin l → Dual K V}
    (h : W.IsCoframe φ) {f : (Fin l → V) → K} {v₀ : Fin l → V} (h₀ : f v₀ ≠ 0)
    (hf : ∀ v v', pluckerCoord φ v * f v' = pluckerCoord φ v' * f v) :
    ∃ φ', W.IsCoframe φ' ∧ (fun v => if l = 0 then 1 else f v) = pluckerCoord φ' := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨φ, h, funext fun v => by simp [pluckerCoord]⟩
  obtain ⟨v₁, h₁⟩ := exists_pluckerCoord_eq_one h
  have hv : ∀ v, f v = f v₁ * pluckerCoord φ v := fun v => by
    have := hf v v₁
    rw [h₁, one_mul] at this
    rw [← this, mul_comm]
  obtain ⟨φ', hφ', hc⟩ := exists_scaled_coframe h hl.ne' (c := f v₁)
    (fun h' => h₀ (by rw [hv v₀, h', zero_mul]))
  exact ⟨φ', hφ', funext fun v => by rw [if_neg hl.ne', hv, hc]⟩

/-- The substitution of the polynomials of a regular map. -/
noncomputable def substitution
    (F : (Fin a' → V') → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K)
    (G : (Fin b' → V') → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K) :
    MvPolynomial ((Fin a' → V') ⊕ (Fin b' → V')) K →ₐ[K]
      MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K :=
  bind₁ (Sum.elim (fun v => if a' = 0 then 1 else F v) fun w => if b' = 0 then 1 else G w)

omit [AddCommGroup V] [Module K V] in
/-- Where the polynomials of a regular map do not vanish, substituting them evaluates at
coordinates of the image. -/
theorem exists_coframes_eval_substitution
    {W' : Grassmannian K V' a' × Grassmannian K V' b'}
    {F : (Fin a' → V') → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K}
    {G : (Fin b' → V') → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K}
    {e : (Fin a → V) ⊕ (Fin b → V) → K} {φ' : Fin a' → Dual K V'} {ψ' : Fin b' → Dual K V'}
    (h₁ : W'.1.IsCoframe φ') (h₂ : W'.2.IsCoframe ψ') {v₀ : Fin a' → V'} {w₀ : Fin b' → V'}
    (hv₀ : eval e (F v₀) ≠ 0) (hw₀ : eval e (G w₀) ≠ 0)
    (hF : ∀ v v', pluckerCoord φ' v * eval e (F v') = pluckerCoord φ' v' * eval e (F v))
    (hG : ∀ w w', pluckerCoord ψ' w * eval e (G w') = pluckerCoord ψ' w' * eval e (G w)) :
    ∃ φ'' ψ'', W'.1.IsCoframe φ'' ∧ W'.2.IsCoframe ψ'' ∧
      ∀ p, eval e (substitution F G p) = eval (pairCoord φ'' ψ'') p := by
  obtain ⟨φ'', hφ, hφc⟩ := exists_coframe_of_proportional h₁ hv₀ hF
  obtain ⟨ψ'', hψ, hψc⟩ := exists_coframe_of_proportional h₂ hw₀ hG
  refine ⟨φ'', ψ'', hφ, hψ, fun p => (eval₂Hom_bind₁ _ _ _ p).trans ?_⟩
  refine congrArg (fun f => eval f p) (funext fun s => ?_)
  rcases s with v | w
  · simp only [Sum.elim_inl, pairCoord, ← congrFun hφc v]
    split <;> simp
  · simp only [Sum.elim_inr, pairCoord, ← congrFun hψc w]
    split <;> simp

variable {V'' : Type*} [AddCommGroup V''] [Module K V''] {a'' b'' : ℕ}
  {S : Set (Grassmannian K V a × Grassmannian K V b)}
  {T : Set (Grassmannian K V' a' × Grassmannian K V' b')}
  {U : Set (Grassmannian K V'' a'' × Grassmannian K V'' b'')}

/-- A composite of regular maps is regular. -/
theorem isRegularPairMap_comp {g : S → T} {h : T → U} (hg : IsRegularPairMap S T g)
    (hh : IsRegularPairMap T U h) : IsRegularPairMap S U (h ∘ g) := by
  intro x
  obtain ⟨F, G, hne, hprop⟩ := hg x
  obtain ⟨F', G', hne', hprop'⟩ := hh (g x)
  obtain ⟨φ₀, hφ₀⟩ := exists_isCoframe x.1.1
  obtain ⟨ψ₀, hψ₀⟩ := exists_isCoframe x.1.2
  obtain ⟨⟨v₀, hv₀⟩, w₀, hw₀⟩ := hne φ₀ ψ₀ hφ₀ hψ₀
  refine ⟨fun v => substitution F G (F' v) * (F v₀ * G w₀),
    fun w => substitution F G (G' w) * (F v₀ * G w₀), fun φ ψ h₁ h₂ => ?_,
    fun y φ ψ φ'' ψ'' h₁ h₂ h₁'' h₂'' => ?_⟩
  · obtain ⟨φ', hφ'⟩ := exists_isCoframe (g x).1.1
    obtain ⟨ψ', hψ'⟩ := exists_isCoframe (g x).1.2
    obtain ⟨hF, hG⟩ := hprop x φ ψ φ' ψ' h₁ h₂ hφ' hψ'
    obtain ⟨⟨v, hv⟩, w, hw⟩ := hne φ ψ h₁ h₂
    obtain ⟨φ₁, ψ₁, k₁, k₂, he⟩ := exists_coframes_eval_substitution hφ' hψ' hv hw hF hG
    have hv' : eval (pairCoord φ ψ) (F v₀) ≠ 0 := fun h0 => by
      have e₀ := (hprop x φ₀ ψ₀ φ' ψ' hφ₀ hψ₀ hφ' hψ').1
      obtain ⟨v₁, hv₁⟩ := exists_pluckerCoord_eq_one hφ'
      have hcoord : pluckerCoord φ' v₀ ≠ 0 := fun hz => hv₀ (by
        have := e₀ v₀ v₁
        rw [hz, hv₁, zero_mul, one_mul] at this
        exact this.symm)
      have := hF v₀ v
      rw [h0, mul_zero] at this
      exact mul_ne_zero hcoord hv this
    have hw' : eval (pairCoord φ ψ) (G w₀) ≠ 0 := fun h0 => by
      have e₀ := (hprop x φ₀ ψ₀ φ' ψ' hφ₀ hψ₀ hφ' hψ').2
      obtain ⟨w₁, hw₁⟩ := exists_pluckerCoord_eq_one hψ'
      have hcoord : pluckerCoord ψ' w₀ ≠ 0 := fun hz => hw₀ (by
        have := e₀ w₀ w₁
        rw [hz, hw₁, zero_mul, one_mul] at this
        exact this.symm)
      have := hG w₀ w
      rw [h0, mul_zero] at this
      exact mul_ne_zero hcoord hw this
    obtain ⟨⟨v', hv₂⟩, w', hw₂⟩ := hne' φ₁ ψ₁ k₁ k₂
    exact ⟨⟨v', by simp only [map_mul, he]; exact mul_ne_zero hv₂ (mul_ne_zero hv' hw')⟩,
      w', by simp only [map_mul, he]; exact mul_ne_zero hw₂ (mul_ne_zero hv' hw')⟩
  · simp only [map_mul]
    by_cases hz : eval (pairCoord φ ψ) (F v₀) * eval (pairCoord φ ψ) (G w₀) = 0
    · simp [hz]
    obtain ⟨hv, hw⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨φ', hφ'⟩ := exists_isCoframe (g y).1.1
    obtain ⟨ψ', hψ'⟩ := exists_isCoframe (g y).1.2
    obtain ⟨hF, hG⟩ := hprop y φ ψ φ' ψ' h₁ h₂ hφ' hψ'
    obtain ⟨φ₁, ψ₁, k₁, k₂, he⟩ := exists_coframes_eval_substitution hφ' hψ' hv hw hF hG
    obtain ⟨hF', hG'⟩ := hprop' (g y) φ₁ ψ₁ φ'' ψ'' k₁ k₂ h₁'' h₂''
    exact ⟨fun v v' => by rw [he, he, ← mul_assoc, hF' v v', mul_assoc],
      fun w w' => by rw [he, he, ← mul_assoc, hG' w w', mul_assoc]⟩

/-- A regular map on a closed set pulls closed sets back to closed sets. -/
theorem isZariskiClosedPair_preimage {g : S → T} (hg : IsRegularPairMap S T g)
    (hS : IsZariskiClosedPair S) {Z : Set (Grassmannian K V' a' × Grassmannian K V' b')}
    (hZ : IsZariskiClosedPair Z) :
    IsZariskiClosedPair {W | ∃ h : W ∈ S, (g ⟨W, h⟩).1 ∈ Z} := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hZ
  choose F G hne hprop using hg
  refine ⟨P ∪ {r | ∃ x, ∃ q ∈ Q, ∃ v w, r = substitution (F x) (G x) q * (F x v * G x w)},
    fun W φ ψ h₁ h₂ => ⟨?_, fun H => ?_⟩⟩
  · rintro ⟨hW, hgW⟩ r (hr | ⟨x, q, hq, v, w, rfl⟩)
    · exact (hP W φ ψ h₁ h₂).1 hW r hr
    simp only [map_mul]
    by_cases hz : eval (pairCoord φ ψ) (F x v) * eval (pairCoord φ ψ) (G x w) = 0
    · rw [hz, mul_zero]
    obtain ⟨hv, hw⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨φ', hφ'⟩ := exists_isCoframe (g ⟨W, hW⟩).1.1
    obtain ⟨ψ', hψ'⟩ := exists_isCoframe (g ⟨W, hW⟩).1.2
    obtain ⟨hF, hG⟩ := hprop x ⟨W, hW⟩ φ ψ φ' ψ' h₁ h₂ hφ' hψ'
    obtain ⟨φ₁, ψ₁, k₁, k₂, he⟩ := exists_coframes_eval_substitution hφ' hψ' hv hw hF hG
    rw [he, (hQ _ φ₁ ψ₁ k₁ k₂).1 hgW q hq, zero_mul]
  · have hW : W ∈ S := (hP W φ ψ h₁ h₂).2 fun p hp => H p (Or.inl hp)
    obtain ⟨⟨v, hv⟩, w, hw⟩ := hne ⟨W, hW⟩ φ ψ h₁ h₂
    obtain ⟨φ', hφ'⟩ := exists_isCoframe (g ⟨W, hW⟩).1.1
    obtain ⟨ψ', hψ'⟩ := exists_isCoframe (g ⟨W, hW⟩).1.2
    obtain ⟨hF, hG⟩ := hprop ⟨W, hW⟩ ⟨W, hW⟩ φ ψ φ' ψ' h₁ h₂ hφ' hψ'
    obtain ⟨φ₁, ψ₁, k₁, k₂, he⟩ := exists_coframes_eval_substitution hφ' hψ' hv hw hF hG
    refine ⟨hW, (hQ _ φ₁ ψ₁ k₁ k₂).2 fun q hq => ?_⟩
    have := H _ (Or.inr ⟨⟨W, hW⟩, q, hq, v, w, rfl⟩)
    simp only [map_mul, he] at this
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hv hw)

end Operations

/-! ### The projective line -/

/-- The coframe `x + t y` of the plane. -/
noncomputable def lineForm (t : ℂ) : Fin 1 → Dual ℂ (Fin 2 → ℂ) :=
  fun _ => LinearMap.proj 0 + t • LinearMap.proj 1

theorem surjective_lineForm (t : ℂ) : Function.Surjective (lineForm t 0) :=
  fun c => ⟨![c, 0], by simp [lineForm]⟩

/-- The point `ker (x + t y)` of the projective line. -/
noncomputable def linePoint (t : ℂ) : Grassmannian ℂ (Fin 2 → ℂ) 1 where
  toSubmodule := ⨅ i, LinearMap.ker (lineForm t i)
  finite_quotient := inferInstance
  projective_quotient := Module.Projective.of_free
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      show (⨅ i, LinearMap.ker (lineForm t i)) = LinearMap.ker (lineForm t 0) from iInf_unique ..,
      ((lineForm t 0).quotKerEquivOfSurjective (surjective_lineForm t)).finrank_eq, finrank_self]

theorem isCoframe_linePoint (t : ℂ) : (linePoint t).IsCoframe (lineForm t) := rfl

theorem linePoint_injective : Function.Injective linePoint := fun s t h => by
  have hs : ![-s, 1] ∈ (linePoint s).toSubmodule := by simp [linePoint, lineForm]
  rw [h] at hs
  simpa [linePoint, lineForm, neg_add_eq_zero] using hs

/-- The unique point of the Grassmannian of codimension `0`. -/
noncomputable def topPoint : Grassmannian ℂ (Fin 2 → ℂ) 0 where
  toSubmodule := ⊤
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_zero_of_subsingleton]; rfl

theorem isCoframe_topPoint (ψ : Fin 0 → Dual ℂ (Fin 2 → ℂ)) : topPoint.IsCoframe ψ := by
  rw [IsCoframe, iInf_of_empty]
  rfl

theorem pairCoord_line (t : ℂ) (s : (Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) :
    pairCoord (lineForm t) (fun i => Fin.elim0 i) s =
      Polynomial.eval t (Sum.elim
        (fun v => Polynomial.C (v 0 0) + Polynomial.C (v 0 1) * Polynomial.X) (fun _ => 1) s) := by
  rcases s with v | w
  · show (Matrix.of fun i j => lineForm t i (v j)).det = _
    rw [Matrix.det_fin_one]
    show v 0 0 + t * v 0 1 =
      Polynomial.eval t (Polynomial.C (v 0 0) + Polynomial.C (v 0 1) * Polynomial.X)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm]
  · simp [pairCoord, pluckerCoord]

theorem eval_line (p : MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, eval (pairCoord (lineForm t) (fun i => Fin.elim0 i)) p = q.eval t := by
  refine ⟨eval₂ Polynomial.C (Sum.elim
    (fun v => Polynomial.C (v 0 0) + Polynomial.C (v 0 1) * Polynomial.X) fun _ => 1) p,
    fun t => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    rw [map_mul, eval_X, hp, pairCoord_line, eval₂_mul, eval₂_X, Polynomial.eval_mul]

/-- In the projective line the infinite set of the points `[1 : n]`, `n ∈ ℕ`, is not closed. -/
theorem not_isZariskiClosedPair_natPoints :
    ¬ IsZariskiClosedPair {W : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0 |
      ∃ n : ℕ, W.1 = linePoint n} := by
  rintro ⟨P, hP⟩
  have hmem : (linePoint (-1), topPoint) ∈
      {W : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0 |
        ∃ n : ℕ, W.1 = linePoint n} := by
    rw [hP _ _ (fun i => Fin.elim0 i) (isCoframe_linePoint _) (isCoframe_topPoint _)]
    intro p hp
    obtain ⟨q, hq⟩ := eval_line p
    have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective
        fun n => by
          show q.eval (n : ℂ) = 0
          rw [← hq]
          exact (hP (linePoint n, topPoint) _ _ (isCoframe_linePoint _)
            (isCoframe_topPoint fun i => Fin.elim0 i)).1 ⟨n, rfl⟩ p hp
    rw [hq, hq0, Polynomial.eval_zero]
  obtain ⟨n, hn⟩ := hmem
  have h : ((n : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
    simpa using (linePoint_injective hn).symm
  have h' : (n : ℝ) = -1 := Complex.ofReal_inj.1 h
  linarith [n.cast_nonneg (α := ℝ)]

open Classical in
/-- Exchanging two points of the projective line is a bijection which is not regular. -/
theorem not_isRegularPairMap_swap :
    ¬ IsRegularPairMap
      (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0))
      Set.univ (fun W => ⟨(Equiv.swap (linePoint 0) (linePoint 1) W.1.1, W.1.2), trivial⟩) := by
  intro h
  obtain ⟨F, G, hne, hprop⟩ := h ⟨(linePoint 0, topPoint), trivial⟩
  let v : Fin 2 → Fin 1 → Fin 2 → ℂ := fun k _ => Pi.single k 1
  obtain ⟨q₀, hq₀⟩ := eval_line (F (v 0))
  obtain ⟨q₁, hq₁⟩ := eval_line (F (v 1))
  have hv : ∀ t : ℂ, pluckerCoord (lineForm t) (v 0) = 1 ∧ pluckerCoord (lineForm t) (v 1) = t :=
    fun t => by simp [v, pluckerCoord, lineForm]
  have hgen : q₁ - Polynomial.X * q₀ = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n + 2 : ℕ) : ℂ)) (fun m n hmn => by simpa using hmn) fun n => ?_)
    have hfix : Equiv.swap (linePoint 0) (linePoint 1) (linePoint ((n + 2 : ℕ) : ℂ)) =
        linePoint ((n + 2 : ℕ) : ℂ) := by
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> intro e <;>
        have e' := linePoint_injective e
      · exact absurd (Nat.cast_eq_zero.1 e') (by omega)
      · exact absurd (Nat.cast_eq_one.1 e') (by omega)
    have := (hprop ⟨(linePoint ((n + 2 : ℕ) : ℂ), topPoint), trivial⟩ _ (fun i => Fin.elim0 i)
      (lineForm ((n + 2 : ℕ) : ℂ)) (fun i => Fin.elim0 i) (isCoframe_linePoint _)
      (isCoframe_topPoint _) (by simpa only [hfix] using isCoframe_linePoint _)
      (isCoframe_topPoint _)).1 (v 0) (v 1)
    rw [(hv _).1, (hv _).2, one_mul, hq₀, hq₁] at this
    show Polynomial.eval _ _ = 0
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, this, sub_self]
  have h01 := (hprop ⟨(linePoint 0, topPoint), trivial⟩ _ (fun i => Fin.elim0 i) (lineForm 1)
    (fun i => Fin.elim0 i) (isCoframe_linePoint _) (isCoframe_topPoint _)
    (by simpa using isCoframe_linePoint 1) (isCoframe_topPoint _)).1
  have e01 := h01 (v 0) (v 1)
  rw [(hv 1).1, (hv 1).2, one_mul, one_mul, hq₀, hq₁] at e01
  have e1 : q₁.eval 0 = 0 := by rw [sub_eq_zero.1 hgen]; simp
  obtain ⟨⟨w, hw⟩, -⟩ := hne _ _ (isCoframe_linePoint 0) (isCoframe_topPoint fun i => Fin.elim0 i)
  have := h01 (v 0) w
  rw [(hv 1).1, one_mul, hq₀, ← e01, e1, mul_zero] at this
  exact hw this

open Classical in
/-- Exchanging two points of the second factor is not regular either. -/
theorem not_isRegularPairMap_swap_snd :
    ¬ IsRegularPairMap
      (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 0 × Grassmannian ℂ (Fin 2 → ℂ) 1))
      Set.univ (fun W => ⟨(W.1.1, Equiv.swap (linePoint 0) (linePoint 1) W.1.2), trivial⟩) :=
  fun h => not_isRegularPairMap_swap <|
    isRegularPairMap_comp (isRegularPairMap_comp isRegularPairMap_exchange h)
      isRegularPairMap_exchange

/-- Two points of the projective line form a closed set. -/
theorem isZariskiClosedPair_twoPoints :
    IsZariskiClosedPair ({(linePoint 0, topPoint), (linePoint 1, topPoint)} :
      Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)) := by
  rw [Set.insert_eq]
  exact isZariskiClosedPair_union (isZariskiClosedPair_singleton _)
    (isZariskiClosedPair_singleton _)

/-- The diagonal of two projective lines is closed and is not the product of a set of first
factors and a set of second factors. -/
theorem isZariskiClosedPair_diagonal_ne_prod :
    IsZariskiClosedPair
        {W : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 1 | W.1 = W.2} ∧
      ∀ (A B : Set (Grassmannian ℂ (Fin 2 → ℂ) 1)),
        {W : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 1 | W.1 = W.2} ≠ A ×ˢ B := by
  refine ⟨isZariskiClosedPair_diagonal, fun A B h => ?_⟩
  have h₀ : (linePoint 0, linePoint 0) ∈ A ×ˢ B := by rw [← h]; exact rfl
  have h₁ : (linePoint 1, linePoint 1) ∈ A ×ˢ B := by rw [← h]; exact rfl
  have h₀₁ : (linePoint 0, linePoint 1) ∈ A ×ˢ B := ⟨h₀.1, h₁.2⟩
  rw [← h] at h₀₁
  exact zero_ne_one (linePoint_injective h₀₁)

/-- Along the diagonal the points `([1 : n], [1 : n])`, `n ∈ ℕ`, are not closed, though they meet
each line of either ruling at most once. -/
theorem not_isZariskiClosedPair_natPairs :
    ¬ IsZariskiClosedPair {W : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 1 |
      ∃ n : ℕ, W = (linePoint n, linePoint n)} := by
  rintro ⟨P, hP⟩
  let pol : (Fin 1 → Fin 2 → ℂ) ⊕ (Fin 1 → Fin 2 → ℂ) → Polynomial ℂ :=
    Sum.elim (fun v => Polynomial.C (v 0 0) + Polynomial.C (v 0 1) * Polynomial.X)
      (fun v => Polynomial.C (v 0 0) + Polynomial.C (v 0 1) * Polynomial.X)
  have hpol : ∀ (p : MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 1 → Fin 2 → ℂ)) ℂ) (t : ℂ),
      eval (pairCoord (lineForm t) (lineForm t)) p = (eval₂ Polynomial.C pol p).eval t := by
    intro p t
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p s hp =>
      rw [map_mul, eval_X, hp, eval₂_mul, eval₂_X, Polynomial.eval_mul]
      congr 1
      rcases s with v | v <;>
      · show (Matrix.of fun i j => lineForm t i (v j)).det = _
        rw [Matrix.det_fin_one]
        show v 0 0 + t * v 0 1 =
          Polynomial.eval t (Polynomial.C (v 0 0) + Polynomial.C (v 0 1) * Polynomial.X)
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
          Polynomial.eval_X, mul_comm]
  have hmem := (hP (linePoint (-1), linePoint (-1)) _ _ (isCoframe_linePoint _)
    (isCoframe_linePoint _)).2 fun p hp => by
      have hq0 : eval₂ Polynomial.C pol p = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
        Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective
          fun n => by
            show (eval₂ Polynomial.C pol p).eval (n : ℂ) = 0
            rw [← hpol]
            exact (hP (linePoint n, linePoint n) _ _ (isCoframe_linePoint _)
              (isCoframe_linePoint _)).1 ⟨n, rfl⟩ p hp
      rw [hpol, hq0, Polynomial.eval_zero]
  obtain ⟨n, hn⟩ := hmem
  have h := congrArg Complex.re (linePoint_injective (congrArg Prod.fst hn))
  simp at h
  linarith [n.cast_nonneg (α := ℝ)]

/-! ### The conic -/

/-- The point cut out by a surjective linear form. -/
noncomputable def formPoint {n : ℕ} (f : Dual ℂ (Fin n → ℂ)) (hf : Function.Surjective f) :
    Grassmannian ℂ (Fin n → ℂ) 1 where
  toSubmodule := LinearMap.ker f
  finite_quotient := inferInstance
  projective_quotient := Module.Projective.of_free
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      (f.quotKerEquivOfSurjective hf).finrank_eq, finrank_self]

theorem isCoframe_formPoint {n : ℕ} (f : Dual ℂ (Fin n → ℂ)) (hf : Function.Surjective f) :
    (formPoint f hf).IsCoframe fun _ => f := iInf_unique ..

/-- The form `s x + t y` of the plane. -/
noncomputable def sourceForm (s t : ℂ) : Dual ℂ (Fin 2 → ℂ) :=
  s • LinearMap.proj 0 + t • LinearMap.proj 1

/-- The form `s² x + s t y + t² z`: the points of the conic. -/
noncomputable def conicForm (s t : ℂ) : Dual ℂ (Fin 3 → ℂ) :=
  (s * s) • LinearMap.proj 0 + (s * t) • LinearMap.proj 1 + (t * t) • LinearMap.proj 2

/-- The coframe of the second, one-point, factor. -/
noncomputable def noForms {n : ℕ} : Fin 0 → Dual ℂ (Fin n → ℂ) := fun i => Fin.elim0 i

/-- The conic in the projective plane, times a point. -/
noncomputable def conic :
    Set (Grassmannian ℂ (Fin 3 → ℂ) 1 × Grassmannian ℂ (Fin 3 → ℂ) 0) :=
  {W | ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ W.1.IsCoframe fun _ => conicForm s t}

theorem conicForm_surjective {s t : ℂ} (h : s ≠ 0 ∨ t ≠ 0) :
    Function.Surjective (conicForm s t) := fun c => by
  rcases h with h | h
  · exact ⟨![c / (s * s), 0, 0], by simp [conicForm]; field_simp⟩
  · exact ⟨![0, 0, c / (t * t)], by simp [conicForm]; field_simp⟩

/-- The point of codimension `0`. -/
noncomputable def fullPoint (n : ℕ) : Grassmannian ℂ (Fin n → ℂ) 0 where
  toSubmodule := ⊤
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_zero_of_subsingleton]; rfl

theorem isCoframe_fullPoint {n : ℕ} (ψ : Fin 0 → Dual ℂ (Fin n → ℂ)) :
    (fullPoint n).IsCoframe ψ := by
  rw [IsCoframe, iInf_of_empty]
  rfl

theorem sourceForm_surjective {s t : ℂ} (h : s ≠ 0 ∨ t ≠ 0) :
    Function.Surjective (sourceForm s t) := fun c => by
  rcases h with h | h
  · exact ⟨![c / s, 0], by simp [sourceForm]; field_simp⟩
  · exact ⟨![0, c / t], by simp [sourceForm]; field_simp⟩

/-- A coordinate of a single form is its value. -/
theorem pluckerCoord_fin_one {n : ℕ} (f : Dual ℂ (Fin n → ℂ)) (v : Fin 1 → Fin n → ℂ) :
    pluckerCoord (fun _ => f) v = f (v 0) := by
  simp [pluckerCoord]

/-- The map `[s² : s t : t²] ↦ [s : t]` from the conic to the projective line is regular: it is
`[x : y]` where `x ≠ 0` and `[y : z]` where `z ≠ 0`. -/
theorem exists_isRegularPairMap_conic :
    ∃ g : conic → (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)),
      IsRegularPairMap conic Set.univ g ∧
      ∀ (W : conic) (s t : ℂ), s ≠ 0 ∨ t ≠ 0 → W.1.1.IsCoframe (fun _ => conicForm s t) →
        (g W).1.1.IsCoframe fun _ => sourceForm s t := by
  choose s t hst hW using fun W : conic => W.2
  let p : conic → Grassmannian ℂ (Fin 2 → ℂ) 1 := fun W =>
    formPoint (sourceForm (s W) (t W)) (sourceForm_surjective (hst W))
  let e : Fin 3 → Fin 1 → Fin 3 → ℂ := fun i _ => Pi.single i 1
  refine ⟨fun W => ⟨(p W, fullPoint 2), trivial⟩, fun x => ?_, fun W a c hac hWc => ?_⟩
  ·
    obtain ⟨i, j, hij, hx⟩ : ∃ i j : Fin 3, ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) ∧
        (conicForm (s x) (t x) (Pi.single i 1) ≠ 0 ∨
          conicForm (s x) (t x) (Pi.single j 1) ≠ 0) := by
      rcases hst x with h | h
      · exact ⟨0, 1, .inl ⟨rfl, rfl⟩, .inl (by simp [conicForm, h])⟩
      · exact ⟨1, 2, .inr ⟨rfl, rfl⟩, .inr (by simp [conicForm, h])⟩
    refine ⟨fun v => C (v 0 0) * X (Sum.inl (e i)) + C (v 0 1) * X (Sum.inl (e j)), fun _ => 1,
      fun φ ψ hφ _ => ⟨?_, 0, by simp⟩, fun y φ ψ φ' ψ' hφ _ hφ' _ => ⟨fun v v' => ?_,
        fun w w' => by simp [pluckerCoord]⟩⟩
    · have key : ∀ k, conicForm (s x) (t x) (Pi.single k 1) ≠ 0 → pluckerCoord φ (e k) ≠ 0 := by
        intro k hk hz
        obtain ⟨u, hu⟩ := exists_pluckerCoord_eq_one hφ
        have := pluckerCoord_proportional hφ (hW x) (e k) u
        rw [pluckerCoord_fin_one, hu, hz, mul_zero, mul_one] at this
        exact hk this
      rcases hx with h | h
      · exact ⟨fun _ => ![1, 0], by simpa [pairCoord] using key i h⟩
      · exact ⟨fun _ => ![0, 1], by simpa [pairCoord] using key j h⟩
    · obtain ⟨u, hu⟩ := exists_pluckerCoord_eq_one (hW y)
      obtain ⟨u', hu'⟩ := exists_pluckerCoord_eq_one (isCoframe_formPoint _
        (sourceForm_surjective (hst y)))
      have hc := fun k => pluckerCoord_proportional (hW y) hφ k u
      have hd := fun k => pluckerCoord_proportional (isCoframe_formPoint _
        (sourceForm_surjective (hst y))) hφ' k u'
      simp only [hu, mul_one] at hc
      simp only [hu', mul_one] at hd
      simp only [map_add, map_mul, eval_C, eval_X, pairCoord, Sum.elim_inl]
      rw [hc (e i), hc (e j), hd v, hd v']
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pluckerCoord_fin_one, conicForm, sourceForm, e] <;> ring
  ·
    have hdet : s W * c = t W * a := by
      have h₀ := pluckerCoord_proportional hWc (hW W) (e 0) (e 1)
      have h₂ := pluckerCoord_proportional hWc (hW W) (e 1) (e 2)
      simp only [pluckerCoord_fin_one, e] at h₀ h₂
      simp [conicForm] at h₀ h₂
      rcases hst W with hs | ht
      · rcases eq_or_ne a 0 with rfl | ha
        · have hc : c ≠ 0 := hac.resolve_left (by simp)
          have := pluckerCoord_proportional hWc (hW W) (e 0) (e 2)
          simp only [pluckerCoord_fin_one, e] at this
          simp [conicForm, hs, hc] at this
        · exact mul_left_cancel₀ (mul_ne_zero hs ha) (by linear_combination h₀)
      · rcases eq_or_ne c 0 with rfl | hc
        · have ha : a ≠ 0 := hac.resolve_right (by simp)
          have := pluckerCoord_proportional hWc (hW W) (e 0) (e 2)
          simp only [pluckerCoord_fin_one, e] at this
          simp [conicForm, ht, ha] at this
        · exact mul_left_cancel₀ (mul_ne_zero ht hc) (by linear_combination h₂)
    have hker : LinearMap.ker (sourceForm (s W) (t W)) = LinearMap.ker (sourceForm a c) := by
      ext u
      simp [sourceForm]
      constructor <;> intro h
      · rcases hst W with hs | ht
        · exact (mul_eq_zero.1 (show s W * (a * u 0 + c * u 1) = 0 by
            linear_combination a * h + u 1 * hdet)).resolve_left hs
        · exact (mul_eq_zero.1 (show t W * (a * u 0 + c * u 1) = 0 by
            linear_combination c * h - u 0 * hdet)).resolve_left ht
      · rcases hac with ha | hc
        · exact (mul_eq_zero.1 (show a * (s W * u 0 + t W * u 1) = 0 by
            linear_combination s W * h - u 1 * hdet)).resolve_left ha
        · exact (mul_eq_zero.1 (show c * (s W * u 0 + t W * u 1) = 0 by
            linear_combination t W * h + u 0 * hdet)).resolve_left hc
    exact (iInf_unique ..).trans hker.symm

/-- Proportional pairs give the same point of the conic. -/
theorem ker_conicForm_le {s t s' t' : ℂ} (h : s ≠ 0 ∨ t ≠ 0) (hdet : s * t' = t * s') :
    LinearMap.ker (conicForm s t) ≤ LinearMap.ker (conicForm s' t') := fun u hu => by
  simp only [conicForm, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul] at hu ⊢
  rcases h with hs | ht
  · refine (mul_eq_zero.1 (?_ : s ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hs)
    linear_combination s' ^ 2 * hu + (s * s' * u 1 + (s * t' + t * s') * u 2) * hdet
  · refine (mul_eq_zero.1 (?_ : t ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 ht)
    linear_combination t' ^ 2 * hu - (t * t' * u 1 + (s * t' + t * s') * u 0) * hdet

/-- The map `[s : t] ↦ [s² : s t : t²]` from the projective line to the conic is regular, though
no linear polynomials give it. -/
theorem exists_isRegularPairMap_veronese :
    ∃ g : ↥(Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)) → conic,
      IsRegularPairMap Set.univ conic g ∧
      ∀ W φ, W.1.1.IsCoframe φ →
        (g W).1.1.IsCoframe fun _ => conicForm (φ 0 (Pi.single 0 1)) (φ 0 (Pi.single 1 1)) := by
  let U : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0) := Set.univ
  have hne (W : U) (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (hφ : W.1.1.IsCoframe φ) :
      φ 0 (Pi.single 0 1) ≠ 0 ∨ φ 0 (Pi.single 1 1) ≠ 0 := by
    by_contra! h
    refine (linearIndependent_of_isCoframe hφ).ne_zero 0 (LinearMap.pi_ext' fun i => ?_)
    ext
    fin_cases i
    · simpa using h.1
    · simpa using h.2
  choose φ₀ hφ₀ using fun W : U => exists_isCoframe W.1.1
  let q : (W : U) → Grassmannian ℂ (Fin 3 → ℂ) 1 := fun W =>
    formPoint _ (conicForm_surjective (hne W _ (hφ₀ W)))
  have hq (W : U) (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (hφ : W.1.1.IsCoframe φ) :
      (q W).IsCoframe fun _ => conicForm (φ 0 (Pi.single 0 1)) (φ 0 (Pi.single 1 1)) := by
    have h := pluckerCoord_proportional hφ (hφ₀ W) (fun _ => Pi.single 0 1)
      fun _ => Pi.single 1 1
    simp only [pluckerCoord, Matrix.det_fin_one, Matrix.of_apply] at h
    exact (iInf_unique ..).trans (le_antisymm
      (ker_conicForm_le (hne W φ hφ) (by linear_combination -h))
      (ker_conicForm_le (hne W _ (hφ₀ W)) (by linear_combination h)))
  refine ⟨fun W => ⟨(q W, fullPoint 3), _, _, hne W _ (hφ₀ W), hq W _ (hφ₀ W)⟩, fun x => ?_, hq⟩
  let e : Fin 2 → MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ :=
    fun i => X (Sum.inl fun _ => Pi.single i 1)
  have he (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) ψ (v : Fin 1 → Fin 3 → ℂ) :
      eval (pairCoord φ ψ) (C (v 0 0) * e 0 ^ 2 + C (v 0 1) * (e 0 * e 1) + C (v 0 2) * e 1 ^ 2) =
        pluckerCoord (fun _ => conicForm (φ 0 (Pi.single 0 1)) (φ 0 (Pi.single 1 1))) v := by
    simp [e, pairCoord, pluckerCoord, conicForm]
    ring
  refine ⟨fun v => C (v 0 0) * e 0 ^ 2 + C (v 0 1) * (e 0 * e 1) + C (v 0 2) * e 1 ^ 2,
    fun _ => 1, fun φ ψ hφ _ => ⟨?_, 0, by simp⟩, fun y φ ψ φ' ψ' hφ _ hφ' _ => ⟨fun v v' => ?_,
      fun w w' => by simp [pluckerCoord]⟩⟩
  · obtain ⟨v, hv⟩ := exists_pluckerCoord_eq_one (hq x φ hφ)
    exact ⟨v, by rw [he, hv]; exact one_ne_zero⟩
  · rw [he, he]
    exact pluckerCoord_proportional (hq y φ hφ) hφ' v v'

/-! ### The classical topology -/

section Topology

attribute [local instance] classicalTopology

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- The subspaces that contain a given vector form a closed set. -/
theorem isClosed_setOf_mem [T1Space K] (x : V) :
    IsClosed {W : Grassmannian K V l | x ∈ W.toSubmodule} := by
  let _ : TopologicalSpace (Dual K V) := moduleTopology K (Dual K V)
  let _ : TopologicalSpace (Submodule K V) :=
    .coinduced (fun φ : {φ : Fin l → Dual K V // LinearIndependent K φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
  refine ⟨?_⟩
  refine isOpen_induced_iff.2 ⟨{U | x ∉ U}, isOpen_coinduced.2 ?_, rfl⟩
  have : IsClosed {φ : {φ : Fin l → Dual K V // LinearIndependent K φ} | ∀ i, φ.1 i x = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_singleton.preimage
      (f := fun φ : {φ : Fin l → Dual K V // LinearIndependent K φ} => φ.1 i x) ?_
    exact (IsModuleTopology.continuous_of_linearMap (Dual.eval K V x)).comp
      ((continuous_apply i).comp continuous_subtype_val)
  convert this.isOpen_compl using 1
  ext φ
  simp [Submodule.mem_iInf]

/-- In the complex projective line the points `ker (x + t y)` tend to `ker x` as `t` tends to `0`,
so that point is not open. -/
theorem not_isOpen_singleton_linePoint :
    ¬ IsOpen ({linePoint 0} : Set (Grassmannian ℂ (Fin 2 → ℂ) 1)) := by
  let _ : TopologicalSpace (Dual ℂ (Fin 2 → ℂ)) := moduleTopology ℂ (Dual ℂ (Fin 2 → ℂ))
  have : ContinuousAdd (Dual ℂ (Fin 2 → ℂ)) := IsModuleTopology.toContinuousAdd ℂ _
  let _ : TopologicalSpace (Submodule ℂ (Fin 2 → ℂ)) :=
    .coinduced (fun φ : {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ) // LinearIndependent ℂ φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
  intro h
  have hc : Continuous linePoint := by
    refine continuous_induced_rng.2 ?_
    let g : ℂ → {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ) // LinearIndependent ℂ φ} :=
      fun t => ⟨lineForm t, linearIndependent_of_isCoframe (isCoframe_linePoint t)⟩
    let e₀ : Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 0
    let e₁ : Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 1
    have hl : Continuous fun t : ℂ => e₀ + t • e₁ :=
      Continuous.add (f := fun _ : ℂ => e₀) (g := fun t : ℂ => t • e₁) continuous_const
        (Continuous.smul (f := fun t : ℂ => t) (g := fun _ : ℂ => e₁) continuous_id
          continuous_const)
    have hg : Continuous g :=
      Continuous.subtype_mk (f := fun t : ℂ => lineForm t) (continuous_pi fun _ => hl) _
    let q : {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ) // LinearIndependent ℂ φ} →
        Submodule ℂ (Fin 2 → ℂ) := fun φ => ⨅ i, LinearMap.ker (φ.1 i)
    have hq : Continuous q := continuous_coinduced_rng
    have hqg : Continuous (fun t => q (g t)) := hq.comp hg
    convert hqg using 1
    funext t
    rfl
  have h0 := h.preimage hc
  rw [show linePoint ⁻¹' {linePoint 0} = {0} by
    ext t; simp [linePoint_injective.eq_iff]] at h0
  exact not_isOpen_singleton 0 h0

section Complex

variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] [Module.Finite ℂ V₀] {c : ℕ}

/-- A complex Grassmannian is compact in the classical topology. -/
theorem compactSpace_grassmannian : CompactSpace (Grassmannian ℂ V₀ c) := by
  obtain ⟨e, -⟩ := exists_homeomorph_projectors (Module.finBasis ℂ V₀) c
  have := isCompact_iff_compactSpace.1 (isCompact_projectorSet (finrank ℂ V₀) c)
  exact e.symm.compactSpace

/-- A complex Grassmannian is Hausdorff in the classical topology. -/
theorem t2Space_grassmannian : T2Space (Grassmannian ℂ V₀ c) := by
  obtain ⟨e, -⟩ := exists_homeomorph_projectors (Module.finBasis ℂ V₀) c
  exact e.isEmbedding.t2Space

/-- Zariski closed sets are closed in the classical topology. -/
theorem isClosed_of_isZariskiClosedPair {d : ℕ}
    {S : Set (Grassmannian ℂ V₀ c × Grassmannian ℂ V₀ d)} (hS : IsZariskiClosedPair S) :
    IsClosed S := by
  have := t2Space_grassmannian (V₀ := V₀) (c := c)
  have := t2Space_grassmannian (V₀ := V₀) (c := d)
  exact (isCompact_iff_compactSpace.2 hS.compactSpace).isClosed

end Complex

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- In a Euclidean space the classical topology is the quotient topology of the orthonormal frames,
each being sent to the subspace that it spans. -/
theorem exists_isQuotientMap_span (h : n + l = finrank ℝ E) :
    ∃ p : {v : Fin n → E // Orthonormal ℝ v} → Grassmannian ℝ E l,
      Topology.IsQuotientMap p ∧ ∀ v, (p v).toSubmodule = Submodule.span ℝ (Set.range v.1) :=
  exists_isQuotientMap_orthonormal h

/-- In a Euclidean space the classical topology is the topology of the orthogonal projections. -/
theorem exists_homeomorph_projections (h : n + l = finrank ℝ E) :
    ∃ e : Grassmannian ℝ E l ≃ₜ RealGrassmannian n E, ∀ W, (e W).toSubmodule = W.toSubmodule :=
  exists_homeomorph_realGrassmannian h

end Real

open OnePoint Filter Topology in
/-- In the classical topology the complex projective line is the two-sphere. -/
theorem nonempty_homeomorph_sphere :
    Nonempty (Grassmannian ℂ (Fin 2 → ℂ) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let _ : TopologicalSpace (Dual ℂ (Fin 2 → ℂ)) := moduleTopology ℂ (Dual ℂ (Fin 2 → ℂ))
  have : ContinuousAdd (Dual ℂ (Fin 2 → ℂ)) := IsModuleTopology.toContinuousAdd ℂ _
  have : ContinuousSMul ℂ (Dual ℂ (Fin 2 → ℂ)) := IsModuleTopology.toContinuousSMul ℂ _
  have := t2Space_grassmannian (V₀ := Fin 2 → ℂ) (c := 1)
  let e₀ : Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 0
  let e₁ : Dual ℂ (Fin 2 → ℂ) := LinearMap.proj 1
  let form : {d : ℂ × ℂ // d ≠ 0} → Dual ℂ (Fin 2 → ℂ) := fun d => d.1.1 • e₀ + d.1.2 • e₁
  have hform : ∀ d k, form d (Pi.single k 1) = ![d.1.1, d.1.2] k := fun d k => by
    fin_cases k <;> simp [form, e₀, e₁]
  have hsurj : ∀ d, Function.Surjective (form d) := fun d => by
    refine LinearMap.surjective fun h => d.2 (Prod.ext ?_ ?_)
    · simpa [hform] using LinearMap.congr_fun h (Pi.single 0 1)
    · simpa [hform] using LinearMap.congr_fun h (Pi.single 1 1)
  let pt : {d : ℂ × ℂ // d ≠ 0} → Grassmannian ℂ (Fin 2 → ℂ) 1 := fun d => formPoint _ (hsurj d)
  have hpt : ∀ d x, x ∈ (pt d).toSubmodule ↔ d.1.1 * x 0 + d.1.2 * x 1 = 0 := fun d x => by
    simp [pt, formPoint, form, e₀, e₁]
  have hcont : Continuous pt := by
    let _ : TopologicalSpace (Submodule ℂ (Fin 2 → ℂ)) :=
      .coinduced (fun φ : {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ) // LinearIndependent ℂ φ} =>
        ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
    refine continuous_induced_rng.2 ?_
    have hg : Continuous fun d : {d : ℂ × ℂ // d ≠ 0} =>
        (⟨fun _ => form d, linearIndependent_of_isCoframe (isCoframe_formPoint _ (hsurj d))⟩ :
          {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ) // LinearIndependent ℂ φ}) :=
      Continuous.subtype_mk (continuous_pi fun _ =>
        (continuous_subtype_val.fst.smul continuous_const).add
          (continuous_subtype_val.snd.smul continuous_const)) _
    exact (continuous_coinduced_rng.comp hg).congr fun d => isCoframe_formPoint _ (hsurj d)
  have heq : ∀ d e, pt d = pt e → d.1.1 * e.1.2 = d.1.2 * e.1.1 := fun d e h => by
    have hm : ![d.1.2, -d.1.1] ∈ (pt d).toSubmodule := (hpt _ _).2 (by simp; ring)
    rw [h, hpt] at hm
    simp at hm
    linear_combination -hm
  let ψ : OnePoint ℂ → Grassmannian ℂ (Fin 2 → ℂ) 1 := fun p =>
    p.elim (pt ⟨(0, 1), by simp⟩) fun t => pt ⟨(1, t), by simp⟩
  have hinj : Function.Injective ψ := fun p q h => by
    induction p using OnePoint.rec <;> induction q using OnePoint.rec
    · rfl
    · simpa using heq _ _ h
    · simpa using heq _ _ h
    · simpa [eq_comm] using heq _ _ h
  have hsurjψ : Function.Surjective ψ := fun W => by
    obtain ⟨φ, hφ⟩ := exists_isCoframe W
    have hW : ∀ x, x ∈ W.toSubmodule ↔
        φ 0 (Pi.single 0 1) * x 0 + φ 0 (Pi.single 1 1) * x 1 = 0 := fun x => by
      rw [hφ.mem_iff, Fin.forall_fin_one]
      conv_lhs => rw [show x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 by
        ext k; fin_cases k <;> simp]
      simp [mul_comm]
    by_cases h₀ : φ 0 (Pi.single 0 1) = 0
    · refine ⟨∞, eq_of_le fun x hx => ?_⟩
      simp only [ψ, OnePoint.elim_infty, hpt, zero_mul, one_mul, zero_add] at hx
      rw [hW, h₀, hx]
      simp
    · refine ⟨((φ 0 (Pi.single 1 1) / φ 0 (Pi.single 0 1) : ℂ) : OnePoint ℂ),
        eq_of_le fun x hx => ?_⟩
      simp only [ψ, OnePoint.elim_some, hpt] at hx
      rw [hW]
      field_simp at hx
      linear_combination hx
  have hψ : Continuous ψ := by
    rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
    refine ⟨?_, hcont.comp
      (Continuous.subtype_mk (f := fun t : ℂ => ((1, t) : ℂ × ℂ)) (by fun_prop) fun t => by simp)⟩
    have hlim : Tendsto (fun t : ℂ => (⟨(t⁻¹, 1), by simp⟩ : {d : ℂ × ℂ // d ≠ 0}))
        (cocompact ℂ) (𝓝 ⟨(0, 1), by simp⟩) := by
      rw [tendsto_subtype_rng, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.prodMk_nhds tendsto_const_nhds
    refine ((hcont.tendsto _).comp hlim).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
    have ht' : t ≠ 0 := ht
    refine eq_of_le fun x hx => ?_
    simp only [Function.comp_apply, hpt] at hx
    simp only [ψ, OnePoint.elim_some, hpt]
    field_simp at hx
    linear_combination hx
  have e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hinj, hsurjψ⟩) hψ
  exact ⟨e.symm.trans (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp [Complex.finrank_real_complex]))⟩

end Topology

end PairVarietySanity
end Module.Grassmannian
