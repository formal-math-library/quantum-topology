import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.InfiniteStiefel.Classifying
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Restricting linear isometric embeddings in `ℝ^∞`

A linear isometric embedding of `ℝⁿ` in `ℝ^∞` is given by the images of the standard basis, so that
the space of these embeddings is `RealInfinity.OrthonormalFrames n`.  An embedding of `ℝⁿ ⊕ ℝᵐ`
restricts to embeddings of `ℝⁿ` and of `ℝᵐ`, compatibly with the orthogonal groups.

## Main definitions and results

* `ComplementaryLemmas.GlobalBorel.first`, `ComplementaryLemmas.GlobalBorel.last`: the two restrictions.
* `ComplementaryLemmas.GlobalBorel.restrict_inv_smul`: they are equivariant.
* `ComplementaryLemmas.GlobalBorel.continuous_of_compact`: a criterion for a family of maps to be
  continuous.
-/

open Matrix RealInfinity Topology
open scoped RealInfinity

noncomputable section

namespace ComplementaryLemmas.GlobalBorel

variable {n m k : ℕ}

/-- The vectors of a frame depend continuously on it. -/
theorem continuous_coe : Continuous fun v : OrthonormalFrames n => v.1 :=
  continuous_subtype_val

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → OrthonormalFrames n} :
    Continuous f ↔ ∀ i, Continuous fun x => (f x).1 i :=
  (IsInducing.continuous_iff (g := fun v : OrthonormalFrames n => v.1) .subtypeVal).trans
    continuous_pi_iff

/-- The restriction `L(ℝᵏ, ℝ^∞) → L(ℝⁿ, ℝ^∞)` along the inclusion of the coordinates in the
places `e`. -/
def restrict (e : Fin n ↪ Fin k) : C(OrthonormalFrames k, OrthonormalFrames n) where
  toFun v := ⟨v.1 ∘ e, fun i j => by
    simp only [Function.comp_apply, v.2, e.injective.eq_iff]⟩
  continuous_toFun := continuous_iff.2 fun i => (continuous_apply (e i)).comp continuous_coe

/-- The restriction of an embedding of `ℝⁿ ⊕ ℝᵐ` to `ℝⁿ`. -/
def first (h : n + m = k) : C(OrthonormalFrames k, OrthonormalFrames n) :=
  restrict ((Fin.castAddEmb m).trans (finCongr h).toEmbedding)

/-- The restriction of an embedding of `ℝⁿ ⊕ ℝᵐ` to `ℝᵐ`. -/
def last (h : n + m = k) : C(OrthonormalFrames k, OrthonormalFrames m) :=
  restrict ((Fin.natAddEmb n).trans (finCongr h).toEmbedding)

theorem first_apply (h : n + m = k) (v : OrthonormalFrames k) (i : Fin n) :
    (first h v).1 i = v.1 (Fin.cast h (Fin.castAdd m i)) := rfl

theorem last_apply (h : n + m = k) (v : OrthonormalFrames k) (i : Fin m) :
    (last h v).1 i = v.1 (Fin.cast h (Fin.natAdd n i)) := rfl

/-- The action of the orthogonal group on the embeddings is continuous. -/
instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (OrthonormalFrames n) := by
  refine ⟨continuous_iff.2 fun j => ?_⟩
  have hg (i : Fin n) : Continuous fun p : orthogonalGroup (Fin n) ℝ × OrthonormalFrames n =>
      (p.1 : Matrix (Fin n) (Fin n) ℝ) j i :=
    (continuous_subtype_val.comp continuous_fst).matrix_elem j i
  simp only [OrthonormalFrames.smul_apply]
  exact continuous_finsetSum _ fun i _ =>
    (hg i).smul ((continuous_apply i).comp (continuous_coe.comp continuous_snd))

instance : T2Space (OrthonormalFrames n) :=
  inferInstanceAs (T2Space {v : Fin n → RealInfinity //
    ∀ i j, form (v i) (v j) = if i = j then 1 else 0})

/-- A family of maps is continuous if its values on every compact set are jointly continuous. -/
theorem continuous_of_compact {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {F : W → C(X, Y)}
    (h : ∀ K : Set X, CompactSpace K → Continuous fun p : W × K => F p.1 p.2) : Continuous F := by
  rw [ContinuousMap.compactOpen_eq_iInf_induced]
  exact continuous_iInf_rng.2 fun K => continuous_iInf_rng.2 fun hK => continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry _ (h K (isCompact_iff_compactSpace.1 hK)))

/-- The value of a map at a point of a compact Hausdorff space over its source is continuous. -/
theorem continuous_apply_comp {K X Y : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [TopologicalSpace Y] {r : K → X} (hr : Continuous r) :
    Continuous fun p : C(X, Y) × K => p.1 (r p.2) :=
  (continuous_eval (F := C(K, Y))).comp₂ ((ContinuousMap.continuous_precomp ⟨r, hr⟩).comp
    continuous_fst) continuous_snd

/-- A block matrix acts on an embedding of `ℝⁿ ⊕ ℝᵐ` through its restrictions. -/
theorem restrict_smul (h : n + m = k) (A : orthogonalGroup (Fin n) ℝ)
    (B : orthogonalGroup (Fin m) ℝ) (C : orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1))
    (v : OrthonormalFrames k) :
    first h (C • v) = A • first h v ∧ last h (C • v) = B • last h v := by
  have hc (x : Fin n ⊕ Fin m) : (C • v).1 (finCongr h (finSumFinEquiv x)) =
      ∑ y, Matrix.fromBlocks A.1 0 0 B.1 x y • v.1 (finCongr h (finSumFinEquiv y)) := by
    rw [OrthonormalFrames.smul_apply, hC, ← (finSumFinEquiv.trans (finCongr h)).sum_comp]
    simp
  refine ⟨Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
  · refine (hc (.inl i)).trans ?_
    rw [OrthonormalFrames.smul_apply, Fintype.sum_sum_type]
    simp [first_apply]
  · refine (hc (.inr i)).trans ?_
    rw [OrthonormalFrames.smul_apply, Fintype.sum_sum_type]
    simp [last_apply]

/-- The inverse of a block matrix acts through the inverses of its blocks. -/
theorem restrict_inv_smul (h : n + m = k) (A : orthogonalGroup (Fin n) ℝ)
    (B : orthogonalGroup (Fin m) ℝ) (C : orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1))
    (v : OrthonormalFrames k) :
    first h (C⁻¹ • v) = A⁻¹ • first h v ∧ last h (C⁻¹ • v) = B⁻¹ • last h v := by
  obtain ⟨h₁, h₂⟩ := restrict_smul h A B C hC (C⁻¹ • v)
  rw [smul_inv_smul] at h₁ h₂
  exact ⟨by rw [h₁, inv_smul_smul], by rw [h₂, inv_smul_smul]⟩

theorem last_last {p l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : n + (m + p) = l)
    (v : OrthonormalFrames l) : last rfl (last h₃ v) = last h₂ v :=
  Subtype.ext <| funext fun i => congrArg v.1 <| Fin.ext <| by
    subst h₁
    exact (Nat.add_assoc n m i).symm

theorem last_zero_add (v : OrthonormalFrames n) : last (Nat.zero_add n) v = v :=
  Subtype.ext <| funext fun i => congrArg v.1 <| Fin.ext <| Nat.zero_add i

/-- The rotation of the coordinates takes the last places to the first ones. -/
theorem last_inv_smul (C : orthogonalGroup (Fin (n + 1)) ℝ)
    (hC : (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = (finRotate (n + 1)).permMatrix ℝ)
    (v : OrthonormalFrames (n + 1)) : last (Nat.add_comm 1 n) (C⁻¹ • v) = first rfl v := by
  have h (w : OrthonormalFrames (n + 1)) (i : Fin (n + 1)) : (C • w).1 i = w.1 (finRotate _ i) := by
    rw [OrthonormalFrames.smul_apply, hC]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  refine Subtype.ext (funext fun i => ?_)
  have hi := h (C⁻¹ • v) i.castSucc
  rw [smul_inv_smul] at hi
  refine Eq.trans (congrArg (C⁻¹ • v).1 (Fin.ext ?_)) hi.symm
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
  exact Nat.add_comm 1 i

end ComplementaryLemmas.GlobalBorel

end
