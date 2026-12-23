import Canon.Algebra.PDG.Suspension
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Derived.Trunc
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Lemmas.PDG.Morita.TensorComm
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The suspension of a p-DG module as a tensor product

Khovanov and Qi define `M[1]` as the tensor product of `M` with the p-complex `Ṽ{-p}`, where `Ṽ`
has a basis of `p - 1` vectors in the degrees `2 - p, 4 - p, …, p - 2` that the differential runs
through.  Here this is proved of `PDG.Mod.suspension`, naturally in `M`.

## Main definitions

* `Checks.PDGSuspension.IsBalanced`: the bases of the balanced p-complexes.

## Main results

* `Checks.PDGSuspension.exists_balanced`: these p-complexes exist.
* `Checks.PDGSuspension.exists_iso`: the suspension is the tensor product.
-/

noncomputable section

open CategoryTheory Module PDG
open scoped TensorProduct

namespace Checks.PDGSuspension

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A basis of `n` vectors of a p-complex in the degrees `1 - n, 3 - n, …, n - 1`, each sent to the
next by the differential and the last one to zero: the p-complex is the balanced indecomposable
one of dimension `n`. -/
structure IsBalanced {V : Mod (Ground.alg k p 2)} {n : ℕ} (v : Basis (Fin n) k V.carrier) :
    Prop where
  /-- The degrees. -/
  mem : ∀ l : Fin n, v l ∈ V.grading (2 * (l : ℕ) - (n - 1))
  /-- The differential. -/
  d_eq : ∀ l, V.d (v l) = if h : (l : ℕ) + 1 < n then v ⟨l + 1, h⟩ else 0

/-- The balanced p-complexes of dimension at most `p` exist. -/
theorem exists_balanced {n : ℕ} (hn : n ≤ p) :
    ∃ (V : Mod (Ground.alg k p 2)) (v : Basis (Fin n) k V.carrier), IsBalanced v := by
  let B := Ground.alg k p 2
  let W : Mod B := (Mod.trunc (Mod.regular B) n hn).shift (2 * (p - 1) - (n - 1))
  let v : Basis (Fin n) k (Fin n → k) := Pi.basisFun k (Fin n)
  have hv : ∀ l i : Fin n, v l i = if i = l then 1 else 0 := fun l i => by
    simp [v, Pi.single_apply]
  refine ⟨W, v, ⟨fun l => Submodule.mem_pi.2 fun i _ => ?_, fun l => funext fun i => ?_⟩⟩
  · change v l i ∈ if 2 * ((l : ℕ) : ℤ) - (n - 1) - (2 * (p - 1) - (n - 1)) +
      (p - 1 - (i : ℕ)) * 2 = 0 then (⊤ : Submodule k k) else ⊥
    rw [hv]
    rcases eq_or_ne i l with rfl | hi
    · rw [if_pos (by ring)]
      exact Submodule.mem_top
    · rw [if_neg hi]
      exact zero_mem _
  · have hd : (W.d (v l) : Fin n → k) i =
        if h : 1 ≤ (i : ℕ) then v l ⟨i - 1, by omega⟩ else 0 := by
      have h := Mod.truncStep_pow_apply (Mod.regular B) n 1 (v l) i
      rw [pow_one] at h
      exact (congrArg (fun t : k => (0 : k) + t) h).trans (zero_add _)
    refine hd.trans (Eq.symm ?_)
    change (if h : (l : ℕ) + 1 < n then v ⟨l + 1, h⟩ else 0 : Fin n → k) i =
      (if h : 1 ≤ (i : ℕ) then v l ⟨i - 1, by omega⟩ else 0 : k)
    by_cases h : (l : ℕ) + 1 < n
    · rw [dif_pos h, hv]
      simp only [hv, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    · rw [dif_neg h, Pi.zero_apply]
      simp only [hv, Fin.ext_iff]
      split_ifs <;> first | rfl | omega

variable {A : Alg k p 2}

section Spread

variable {V : Mod (Ground.alg k p 2)} {n : ℕ} (v : Basis (Fin n) k V.carrier) (M : Mod A)

/-- The tensor with given coordinates in a basis of the second factor. -/
def spread : (Fin n → M.carrier) →ₗ[A.carrier] M.carrier ⊗[k] V.carrier where
  toFun x := ∑ l, x l ⊗ₜ[k] v l
  map_add' x y := by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, TensorProduct.smul_tmul']

omit [CharP k p] in
/-- Every tensor has unique coordinates. -/
theorem bijective_spread : Function.Bijective (spread v M) := by
  let e : M.carrier ⊗[k] V.carrier ≃ₗ[k] (Fin n → M.carrier) :=
    (TensorProduct.congr (LinearEquiv.refl k M.carrier) v.equivFun).trans
      (TensorProduct.piScalarRight k k M.carrier (Fin n))
  have h : ∀ x, spread v M x = e.symm x := fun x => by
    rw [LinearEquiv.eq_symm_apply]
    funext i
    simp [spread, e, Finset.sum_apply, Finsupp.single_apply]
  rw [show ⇑(spread v M) = e.symm from funext h]
  exact e.symm.bijective

omit [CharP k p] in
/-- Moving the coordinates up is moving the basis up. -/
theorem sum_step (x : Fin n → M.carrier) :
    ∑ l : Fin n, (if _ : (l : ℕ) = 0 then 0 else x ⟨l - 1, by omega⟩) ⊗ₜ[k] v l =
      ∑ l : Fin n, x l ⊗ₜ[k] (if h : (l : ℕ) + 1 < n then v ⟨l + 1, h⟩ else 0) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp [Fin.castSucc, Fin.succ, Fin.castAdd, Fin.castLE]

end Spread

/-- The suspension maps to the tensor product by its components. -/
def toTensor {V : Mod (Ground.alg k p 2)} {v : Basis (Fin (p - 1)) k V.carrier}
    (hv : IsBalanced v) (M : Mod A) : M.suspension ⟶ M.tensorMod (V.shift (-p)) where
  toLinearMap := (spread v M).comp
    (LinearMap.snd A.carrier (Mod.zero A).carrier (Fin (p - 1) → M.carrier))
  map_mem e x hx := by
    have hp := (Fact.out : p.Prime).one_le
    change ∑ l, x.2 l ⊗ₜ[k] v l ∈ Submodule.tensorGrading M.grading (V.shift (-p)).grading e
    refine Submodule.sum_mem _ fun l _ => ?_
    have h1 := Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 l (Set.mem_univ l)
    have h2 : v l ∈ (V.shift (-p)).grading (2 * (l : ℕ) - (p - 2) - p) := by
      have := hv.mem l
      rwa [Nat.cast_sub hp, Nat.cast_one, show 2 * ((l : ℕ) : ℤ) - (p - 1 - 1) =
        2 * (l : ℕ) - (p - 2) - p - -p by ring] at this
    have h3 := Submodule.tmul_mem_tensorGrading h1 h2
    rwa [show e + ((p : ℤ) - 1 - (l : ℕ)) * 2 + (2 * (l : ℕ) - (p - 2) - p) = e by ring] at h3
  map_d x := by
    have hd (m : M.carrier) (w : V.carrier) : (M.tensorMod (V.shift (-p))).d (m ⊗ₜ[k] w) =
        M.d m ⊗ₜ[k] w + m ⊗ₜ[k] V.d w := rfl
    change ∑ l, (M.d (x.2 l) + if _ : (l : ℕ) = 0 then 0 else x.2 ⟨l - 1, by omega⟩) ⊗ₜ[k] v l =
      (M.tensorMod (V.shift (-p))).d (∑ l, x.2 l ⊗ₜ[k] v l)
    refine Eq.trans ?_ (map_sum (M.tensorMod (V.shift (-p))).d _ _).symm
    simp only [hd, TensorProduct.add_tmul, Finset.sum_add_distrib, hv.d_eq]
    rw [sum_step]
    exact Finset.sum_add_distrib.symm

/-- **The suspension is the tensor product with `Ṽ{-p}`**, where `Ṽ` is the balanced p-complex of
dimension `p - 1`: the component `l` of an element goes to the summand of the vector `l` of the
basis, and this is natural. -/
theorem exists_iso {V : Mod (Ground.alg k p 2)} {v : Basis (Fin (p - 1)) k V.carrier}
    (hv : IsBalanced v) :
    ∃ e : ∀ M : Mod A, M.suspension ≅ M.tensorMod (V.shift (-p)),
      (∀ M x, (e M).hom.toLinearMap x = ∑ l, x.2 l ⊗ₜ[k] v l) ∧
        ∀ {M N : Mod A} (f : M ⟶ N),
          Mod.suspensionMap f ≫ (e N).hom = (e M).hom ≫ Mod.rTensorHom f (V.shift (-p)) := by
  have h (M : Mod A) : IsIso (toTensor hv M) :=
    Mod.isIso_of_bijective _ ((bijective_spread v M).comp
      ⟨fun x y hxy => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) hxy,
        fun y => ⟨(0, y), rfl⟩⟩)
  refine ⟨fun M => asIso (toTensor hv M), fun M x => rfl, fun {M N} f => Mod.hom_ext fun x => ?_⟩
  exact (map_sum (Mod.rTensorHom f (V.shift (-p))).toLinearMap (fun l => x.2 l ⊗ₜ[k] v l)
    Finset.univ).symm

end Checks.PDGSuspension
