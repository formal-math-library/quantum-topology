import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Quotient
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# The ring of functions on the space of Laurent series

The Laurent series over `k` are the union of the spaces of series with a pole of order at most `n`.
A function on the space of series with a pole of order at most `n` is a polynomial in the
coefficients `x m`, `-n ≤ m`, and a function on the space of all Laurent series is a compatible
family of such polynomials.  These functions form a complete topological ring: a function is near
`0` when it vanishes on the series with a pole of order at most `n`, for a large `n`.

This is the basic example of a reasonable ind-scheme that is no scheme: the ideal of the functions
that vanish on the series with a pole of order at most `n`, read among the functions on the series
with a pole of order at most `m`, has a finite resolution by free modules of finite rank.
-/

universe u

open MvPolynomial TensorProduct

namespace ComplementaryLemmas

variable (k : Type u) [CommRing k]

/-- The restriction of a polynomial in the coefficients to the series with a pole of order at most
`n`: the coefficients `x m` with `m < -n` are set to zero. -/
noncomputable def restrictPole (n : ℕ) : MvPolynomial ℤ k →ₐ[k] MvPolynomial ℤ k :=
  aeval fun m => if -(n : ℤ) ≤ m then X m else 0

/-- Restricting twice is restricting to the smaller space. -/
theorem restrictPole_restrictPole (n m : ℕ) (f : MvPolynomial ℤ k) :
    restrictPole k n (restrictPole k m f) = restrictPole k (min n m) f := by
  have : (restrictPole k n).comp (restrictPole k m) = restrictPole k (min n m) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [restrictPole, AlgHom.comp_apply, aeval_X]
    split_ifs with h1 h2 h2
    · rw [aeval_X, if_pos (by omega)]
    · rw [aeval_X, if_neg (by omega)]
    · omega
    · exact map_zero _
  exact DFunLike.congr_fun this f

/-- The functions on the space of Laurent series: the compatible families of polynomials in the
coefficients. -/
def LaurentFunctions : Subring (ℕ → MvPolynomial ℤ k) where
  carrier := {f | ∀ n m, n ≤ m → restrictPole k n (f m) = f n}
  mul_mem' hf hg n m h := by simp only [Pi.mul_apply, map_mul, hf n m h, hg n m h]
  one_mem' n m _ := by simp only [Pi.one_apply, map_one]
  add_mem' hf hg n m h := by simp only [Pi.add_apply, map_add, hf n m h, hg n m h]
  zero_mem' n m _ := by simp only [Pi.zero_apply, map_zero]
  neg_mem' hf n m h := by simp only [Pi.neg_apply, map_neg, hf n m h]

namespace LaurentFunctions

/-- A polynomial in the coefficients as a function on the space of Laurent series. -/
noncomputable def ofPolynomial : MvPolynomial ℤ k →+* LaurentFunctions k :=
  (RingHom.pi fun n => (restrictPole k n : MvPolynomial ℤ k →+* MvPolynomial ℤ k)).codRestrict
    (LaurentFunctions k) fun f n m h => by
      change restrictPole k n (restrictPole k m f) = restrictPole k n f
      rw [restrictPole_restrictPole, min_eq_left h]

/-- The ideal of the functions that vanish on the series with a pole of order at most `n`. -/
noncomputable def vanishing (n : ℕ) : Ideal (LaurentFunctions k) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : ℕ => MvPolynomial ℤ k) n).comp
    (LaurentFunctions k).subtype)

variable {k}

/-- A function belongs to `vanishing k n` when its polynomial at `n` is zero. -/
theorem mem_vanishing {n : ℕ} {f : LaurentFunctions k} : f ∈ vanishing k n ↔ f.1 n = 0 := Iff.rfl

/-- The polynomial of a function at `n` involves only the coefficients `x m` with `-n ≤ m`. -/
theorem restrictPole_apply_self (f : LaurentFunctions k) (n : ℕ) :
    restrictPole k n (f.1 n) = f.1 n := f.2 n n le_rfl

/-- The series with a pole of order at most `n` form an increasing family of spaces. -/
theorem antitone_vanishing : Antitone (vanishing k) := fun n m h f hf => by
  rw [mem_vanishing] at hf ⊢
  rw [← f.2 n m h, hf, map_zero]

/-- The topology of the ring of functions: a function is near `0` when it vanishes on the series
with a pole of order at most `n`, for a large `n`. -/
instance : TopologicalSpace (LaurentFunctions k) :=
  .induced Subtype.val (@Pi.topologicalSpace ℕ (fun _ => MvPolynomial ℤ k) fun _ => ⊥)

instance : IsTopologicalRing (LaurentFunctions k) := by
  let _ : TopologicalSpace (MvPolynomial ℤ k) := ⊥
  have : DiscreteTopology (MvPolynomial ℤ k) := ⟨rfl⟩
  exact inferInstanceAs (IsTopologicalRing (LaurentFunctions k))

/-- The functions that vanish on the series with a pole of order at most `n` form an open ideal. -/
theorem isOpen_vanishing (n : ℕ) : IsOpen (vanishing k n : Set (LaurentFunctions k)) := by
  let _ : TopologicalSpace (MvPolynomial ℤ k) := ⊥
  have : DiscreteTopology (MvPolynomial ℤ k) := ⟨rfl⟩
  have h : Continuous fun f : LaurentFunctions k => f.1 n :=
    (continuous_apply n).comp continuous_subtype_val
  exact (isOpen_discrete ({0} : Set (MvPolynomial ℤ k))).preimage h

/-- The open ideals `vanishing k n` are a basis of neighbourhoods of `0`. -/
theorem exists_vanishing_subset {U : Set (LaurentFunctions k)}
    (hU : U ∈ nhds (0 : LaurentFunctions k)) :
    ∃ n, (vanishing k n : Set (LaurentFunctions k)) ⊆ U := by
  let _ : TopologicalSpace (MvPolynomial ℤ k) := ⊥
  have : DiscreteTopology (MvPolynomial ℤ k) := ⟨rfl⟩
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, t, ht, hI⟩ := hV
  refine ⟨I.sup id, fun f hf => hVU (hI fun i hi => ?_)⟩
  have h0 : f.1 i = 0 := antitone_vanishing (Finset.le_sup (f := id) hi) hf
  rw [h0]
  exact mem_of_mem_nhds (ht i)

/-- The ring of functions is complete and separated: a family of functions that agree on the smaller
spaces comes from exactly one function. -/
theorem existsUnique_sub_mem (z : ℕ → LaurentFunctions k)
    (hz : ∀ n m, n ≤ m → z m - z n ∈ vanishing k n) : ∃! f, ∀ n, f - z n ∈ vanishing k n := by
  have h1 : ∀ n m, n ≤ m → (z m).1 n = (z n).1 n := fun n m h => sub_eq_zero.1 (hz n m h)
  refine ⟨⟨fun n => (z n).1 n, fun n m h => ?_⟩, fun n => sub_self ((z n).1 n), fun f hf => ?_⟩
  · rw [(z m).2 n m h, h1 n m h]
  · exact Subtype.ext (funext fun n => sub_eq_zero.1 (hf n))

/-- A function that vanishes on the series with a pole of order at most `n` is, on those with a pole
of order at most `n + 1`, a multiple of the coefficient `x (-(n + 1))`. -/
theorem exists_eq_X_mul {n : ℕ} {f : LaurentFunctions k} (hf : f ∈ vanishing k n) :
    ∃ g, f.1 (n + 1) = X (-(n + 1 : ℤ)) * g := by
  let I : Ideal (MvPolynomial ℤ k) := Ideal.span {X (-(n + 1 : ℤ))}
  have h1 : (Ideal.Quotient.mkₐ k I).comp (restrictPole k (n + 1)) =
      (Ideal.Quotient.mkₐ k I).comp (restrictPole k n) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [restrictPole, AlgHom.comp_apply, aeval_X]
    split_ifs with h1 h2 h2
    · rfl
    · obtain rfl : i = -(n + 1 : ℤ) := by omega
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    · omega
    · rfl
  have h2 := DFunLike.congr_fun h1 (f.1 (n + 1))
  simp only [AlgHom.comp_apply, restrictPole_apply_self, f.2 n (n + 1) n.le_succ,
    mem_vanishing.1 hf, map_zero] at h2
  exact Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2) |>.imp fun g hg => by
    rw [← hg, mul_comm]

/-- The functions that vanish on the series with a pole of order at most `n`, read on those with a
pole of order at most `n + 1`, are a free module of rank one. -/
theorem nonempty_equiv_map_vanishing (n : ℕ) :
    Nonempty ((LaurentFunctions k ⧸ vanishing k (n + 1))
      ≃ₗ[LaurentFunctions k ⧸ vanishing k (n + 1)]
        (vanishing k n).map (Ideal.Quotient.mk (vanishing k (n + 1)))) := by
  set q := Ideal.Quotient.mk (vanishing k (n + 1))
  let x : LaurentFunctions k := ofPolynomial k (X (-(n + 1 : ℤ)))
  have hx : x.1 (n + 1) = X (-(n + 1 : ℤ)) := by
    change restrictPole k (n + 1) (X (-(n + 1 : ℤ))) = _
    rw [restrictPole, aeval_X, if_pos (by push_cast; rfl)]
  have hx0 : x ∈ vanishing k n := by
    change restrictPole k n (X (-(n + 1 : ℤ))) = 0
    rw [restrictPole, aeval_X, if_neg (by omega)]
  have hi : Function.Injective (LinearMap.toSpanSingleton (LaurentFunctions k ⧸ vanishing k (n + 1))
      (LaurentFunctions k ⧸ vanishing k (n + 1)) (q x)) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      at hy
    have hy' : f.1 (n + 1) * X (-(n + 1 : ℤ)) = 0 * X (-(n + 1 : ℤ)) := by
      rw [← hx, zero_mul]
      exact hy
    exact Ideal.Quotient.eq_zero_iff_mem.2 (isRegular_X.right hy')
  refine ⟨(LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ ?_)⟩
  rw [LinearMap.range_toSpanSingleton]
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 (Ideal.mem_map_of_mem q hx0))
    (Ideal.map_le_iff_le_comap.2 fun f hf => ?_)
  obtain ⟨g, hg⟩ := exists_eq_X_mul hf
  refine Submodule.mem_span_singleton.2 ⟨q (ofPolynomial k g), ?_⟩
  rw [smul_eq_mul, ← map_mul]
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (sub_eq_zero.2 ?_)
  change restrictPole k (n + 1) g * restrictPole k (n + 1) (X (-(n + 1 : ℤ))) = f.1 (n + 1)
  rw [← map_mul, mul_comm, ← hg, restrictPole_apply_self]

/-- For `n ≤ m` the functions on the series with a pole of order at most `n` have a finite
resolution by free modules of finite rank over those on the series with a pole of order at most `m`.
-/
theorem resolved_tensor_vanishing {n m : ℕ} (h : n ≤ m) :
    Resolved (LaurentFunctions k ⧸ vanishing k m)
      ((LaurentFunctions k ⧸ vanishing k m) ⊗[LaurentFunctions k]
        (LaurentFunctions k ⧸ vanishing k n)) := by
  induction m, h using Nat.le_induction with
  | base =>
    obtain ⟨e⟩ := nonempty_equiv_tensor (J := vanishing k n)
      (M := LaurentFunctions k ⧸ vanishing k n)
    exact (Resolved.of_projective _).of_equiv e
  | succ m h ih =>
    refine resolved_tensor_of_le (antitone_vanishing m.le_succ) (fun z hz f => ?_)
      ((resolved_tensor_quotient_iff (antitone_vanishing m.le_succ)).2 ?_) ih
    · rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 (antitone_vanishing h hz), zero_mul]
    · obtain ⟨e⟩ := nonempty_equiv_map_vanishing (k := k) m
      exact (Resolved.of_projective _).of_equiv e

/-- For `n ≤ m` the ideal of the functions that vanish on the series with a pole of order at most
`n`, read on the series with a pole of order at most `m`, has a finite resolution by free modules of
finite rank. -/
theorem resolved_map_vanishing {n m : ℕ} (h : n ≤ m) :
    Resolved (LaurentFunctions k ⧸ vanishing k m)
      ((vanishing k n).map (Ideal.Quotient.mk (vanishing k m))) :=
  (resolved_tensor_quotient_iff (antitone_vanishing h)).1 (resolved_tensor_vanishing h)

/-- For `n ≤ m` the ideal of the functions that vanish on the series with a pole of order at most
`n` is finitely generated on the series with a pole of order at most `m`. -/
theorem fg_map_vanishing {n m : ℕ} (h : n ≤ m) :
    ((vanishing k n).map (Ideal.Quotient.mk (vanishing k m))).FG := by
  have := (resolved_map_vanishing (k := k) h).finitePresentation
  exact Module.Finite.iff_fg.1 inferInstance

/-- The value at `0` of a polynomial does not change when it is restricted. -/
theorem constantCoeff_restrictPole (n : ℕ) (p : MvPolynomial ℤ k) :
    constantCoeff (restrictPole k n p) = constantCoeff p := by
  have h : (constantCoeff : MvPolynomial ℤ k →+* k).comp
      (restrictPole k n : MvPolynomial ℤ k →+* MvPolynomial ℤ k) = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp
    · simp only [RingHom.comp_apply, RingHom.coe_coe, restrictPole, aeval_X]
      split_ifs
      · rfl
      · rw [map_zero, constantCoeff_X]
  exact DFunLike.congr_fun h p

variable (k) in
/-- The value of a function at the Laurent series `0`. -/
noncomputable def evalZero : LaurentFunctions k →+* k :=
  constantCoeff.comp ((Pi.evalRingHom (fun _ : ℕ => MvPolynomial ℤ k) 0).comp
    (LaurentFunctions k).subtype)

/-- Every function that vanishes on the power series vanishes at `0`. -/
theorem vanishing_zero_le_ker_evalZero : vanishing k 0 ≤ RingHom.ker (evalZero k) := fun f hf => by
  change constantCoeff (f.1 0) = 0
  rw [mem_vanishing.1 hf, map_zero]

/-- The functions that vanish at the series `0` are not finitely generated as an ideal, on no space
of series with a bounded pole: they need all the coefficients. -/
theorem not_fg_map_ker_evalZero [Nontrivial k] (n : ℕ) :
    ¬ ((RingHom.ker (evalZero k)).map (Ideal.Quotient.mk (vanishing k n))).FG := by
  classical
  rintro ⟨S, hS⟩
  have hmem : ∀ s ∈ S, ∃ f : LaurentFunctions k, evalZero k f = 0 ∧
      Ideal.Quotient.mk (vanishing k n) f = s := fun s hs => by
    have h1 : s ∈ (RingHom.ker (evalZero k)).map (Ideal.Quotient.mk (vanishing k n)) :=
      hS ▸ Ideal.subset_span hs
    exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
  choose! f hf0 hf using hmem
  obtain ⟨N, hN⟩ := (Set.infinite_range_of_injective Int.ofNat_injective).exists_notMem_finset
    (S.biUnion fun s => ((f s).1 n).vars)
  obtain ⟨⟨N, rfl⟩, hN⟩ := hN
  let ψ : LaurentFunctions k →+* k := (eval (Pi.single (Int.ofNat N) 1)).comp
    ((Pi.evalRingHom (fun _ : ℕ => MvPolynomial ℤ k) n).comp (LaurentFunctions k).subtype)
  have hψ : ∀ g ∈ vanishing k n, ψ g = 0 := fun g hg => by
    change eval _ (g.1 n) = 0
    rw [mem_vanishing.1 hg, map_zero]
  let ψ' := Ideal.Quotient.lift (vanishing k n) ψ hψ
  have h1 : (RingHom.ker (evalZero k)).map (Ideal.Quotient.mk (vanishing k n)) ≤
      RingHom.ker ψ' := by
    rw [← hS]
    refine Ideal.span_le.2 fun s hs => ?_
    change ψ' s = 0
    rw [← hf s hs, Ideal.Quotient.lift_mk]
    change eval _ ((f s).1 n) = 0
    rw [eval, eval₂Hom_eq_constantCoeff_of_vars _ fun i hi => ?_]
    · have h2 : constantCoeff ((f s).1 0) = 0 := hf0 s hs
      rwa [← (f s).2 0 n n.zero_le, constantCoeff_restrictPole] at h2
    · refine Pi.single_eq_of_ne (fun h => hN ?_) _
      exact Finset.mem_biUnion.2 ⟨s, hs, h ▸ hi⟩
  have h2 : Ideal.Quotient.mk (vanishing k n) (ofPolynomial k (X (Int.ofNat N))) ∈
      RingHom.ker ψ' := h1 (Ideal.mem_map_of_mem _ (by
    change constantCoeff (restrictPole k 0 (X (Int.ofNat N))) = 0
    rw [constantCoeff_restrictPole, constantCoeff_X]))
  rw [RingHom.mem_ker, Ideal.Quotient.lift_mk] at h2
  change eval _ (restrictPole k n (X (Int.ofNat N))) = 0 at h2
  rw [restrictPole, aeval_X, if_pos (by simp only [Int.ofNat_eq_natCast]; omega), eval_X,
    Pi.single_eq_same] at h2
  exact one_ne_zero h2

end LaurentFunctions

end ComplementaryLemmas
