import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CoordinateRestriction
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift

/-!
# Holonomic modules and projections forgetting one coordinate

Let `φ : R → R'` carry the derivations of a frame `Φ` of rank `n` to those of a frame `Φ'` of rank
`n + 1` other than the one of index `t`, which kills the image. Then the operators of `Φ` map to
those of `Φ'` and commute with `∂ t`, so for a module `M` over `Φ'` the kernel and the cokernel of
`∂ t` are modules over `Φ`. They are holonomic if `M` is: this is the direct image along the
projection.

## Main results

* `DifferentialFrame.exists_ringHom_of_der`: the map of operators.
* `DifferentialFrame.HasCharDimLE.ker_op`, `DifferentialFrame.HasCharDimLE.coker_op`: kernel and
  cokernel of `∂ t` on a holonomic module.
-/

noncomputable section

open Module

namespace DifferentialFrame

section Hom

variable {R D R' D' : Type*} [CommRing R] [Ring D] [CommRing R'] [Ring D'] {n m : ℕ}
  {Φ : DifferentialFrame R D n} {Φ' : DifferentialFrame R' D' m}

/-- A map of functions compatible with some of the derivations gives a map of the operators. -/
theorem exists_ringHom_of_der (φ : R →+* R') (e : Fin n → Fin m)
    (hder : ∀ i f, Φ'.der (e i) (φ f) = φ (Φ.der i f)) :
    ∃ ψ : D →+* D', (∀ f, ψ (Φ.coeff f) = Φ'.coeff (φ f)) ∧
      (∀ i, ψ (Φ.op i) = Φ'.op (e i)) ∧
      ∀ t, (∀ f, Φ'.der t (φ f) = 0) → ∀ P, Commute (Φ'.op t) (ψ P) := by
  let ψ : D →+* D' := Φ.lift (Φ'.coeff.comp φ) (fun i => Φ'.op (e i))
    (fun i j => Φ'.op_commute _ _) fun i f => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Φ'.op_coeff, hder]
  refine ⟨ψ, Φ.lift_coeff _ _ _ _, Φ.lift_op _ _ _ _, fun t ht P => ?_⟩
  induction P using Φ.operator_induction with
  | add P Q hP hQ => rw [map_add]; exact hP.add_right hQ
  | mono c α =>
    rw [map_mul]
    refine Commute.mul_right ?_ ?_
    · rw [show ψ (Φ.coeff c) = Φ'.coeff (φ c) from Φ.lift_coeff _ _ _ _ c, Commute, SemiconjBy,
        Φ'.op_coeff, ht, map_zero, add_zero]
    · induction hd : α.degree generalizing α with
      | zero =>
        rw [(Finsupp.degree_eq_zero_iff α).1 hd, opMonomial_zero, map_one]
        exact Commute.one_right _
      | succ d ih =>
        obtain ⟨β, i, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at hd)
        rw [map_add, Finsupp.degree_single] at hd
        rw [opMonomial_add, opMonomial_single, map_mul]
        exact (ih β (by omega)).mul_right (by
          rw [show ψ (Φ.op i) = Φ'.op (e i) from Φ.lift_op _ _ _ _ i]
          exact Φ'.op_commute _ _)

end Hom

variable {k R D R' D' : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Ring D]
  [Algebra k D] [CommRing R'] [Algebra k R'] [Ring D'] [Algebra k D'] {n : ℕ}
  {Φ : DifferentialFrame R D n} {Φ' : DifferentialFrame R' D' (n + 1)} {σ σ' : Type*} [Finite σ]
  [Finite σ'] {g : σ → R} {g' : σ' → R'}
  {M : Type*} [AddCommGroup M] [Module D M] [Module D' M] {φ : R →ₐ[k] R'} {t : Fin (n + 1)}
  (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c) (x : Fin n → R)
  (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
  (hg : Algebra.adjoin k (Set.range g) = ⊤)
  (hk' : ∀ c, Φ'.coeff (algebraMap k R' c) = algebraMap k D' c) (x' : Fin (n + 1) → R')
  (hx' : ∀ i j, Φ'.der i (x' j) = if i = j then 1 else 0)
  (hg' : Algebra.adjoin k (Set.range g') = ⊤)
  (hcoeff : ∀ f (m : M), Φ.coeff f • m = Φ'.coeff (φ f) • m)
  (hop : ∀ i (m : M), Φ.op i • m = Φ'.op (t.succAbove i) • m)
  (h : Φ'.HasCharDimLE M (n + 1)) (T : M →ₗ[D] M) (hT : ∀ m, T m = Φ'.op t • m)

include hk hx hg hk' hx' hg' hcoeff hop h hT

/-- **Direct image along a coordinate, kernel.** The kernel of `∂ t` on a holonomic module is
holonomic over the remaining coordinates. -/
theorem HasCharDimLE.ker_op : Φ.HasCharDimLE (LinearMap.ker T) n := by
  let _ : Module k M := Module.compHom M (algebraMap k D')
  have : IsScalarTower k D' M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k D M := IsScalarTower.of_algebraMap_smul fun c m => by
    rw [← hk, hcoeff, φ.commutes, hk']
    rfl
  let ι : LinearMap.ker T →ₗ[k] M := (LinearMap.ker T).subtype.restrictScalars k
  have h₁ : ∀ f m, ι (Φ.coeff f • m) = Φ'.coeff (φ f) • ι m := fun f m => hcoeff f m
  have h₂ : ∀ i m, ι (Φ.op i • m) = Φ'.op (t.succAbove i) • ι m := fun i m => hop i m
  have h₃ : ∀ m, Φ'.op t • ι m = 0 := fun m => (hT m).symm.trans m.2
  exact ((h.hasGrowth hk' hg').of_injective_op (Φ := Φ) (g := g) (φ := ⇑φ) (t := t) x' hx' hk'
    hg' (N := LinearMap.ker T) (ι := ι) (fun _ _ e => Subtype.ext e) h₁ h₂ h₃).hasCharDimLE
      hk x hx hg

/-- **Direct image along a coordinate, cokernel.** The cokernel of `∂ t` on a holonomic module is
holonomic over the remaining coordinates. -/
theorem HasCharDimLE.coker_op : Φ.HasCharDimLE (M ⧸ LinearMap.range T) n := by
  let _ : Module k M := Module.compHom M (algebraMap k D')
  have : IsScalarTower k D' M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k D M := IsScalarTower.of_algebraMap_smul fun c m => by
    rw [← hk, hcoeff, φ.commutes, hk']
    rfl
  let π : M →ₗ[k] M ⧸ LinearMap.range T := (LinearMap.range T).mkQ.restrictScalars k
  have h₁ : ∀ f m, π (Φ'.coeff (φ f) • m) = Φ.coeff f • π m := fun f m =>
    (congrArg π (hcoeff f m)).symm.trans ((LinearMap.range T).mkQ.map_smul _ m)
  have h₂ : ∀ i m, π (Φ'.op (t.succAbove i) • m) = Φ.op i • π m := fun i m =>
    (congrArg π (hop i m)).symm.trans ((LinearMap.range T).mkQ.map_smul _ m)
  have h₃ : ∀ m, π (Φ'.op t • m) = 0 := fun m => (congrArg π (hT m)).symm.trans
    ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self T m))
  have h₀ : Function.Surjective π := fun y => Submodule.mkQ_surjective _ y
  exact ((h.hasGrowth hk' hg').of_surjective_op (Φ := Φ) (g := g) (φ := ⇑φ) (t := t) x' hx' hk'
    hg' (N := M ⧸ LinearMap.range T) (π := π) h₀ h₁ h₂ h₃).hasCharDimLE
      hk x hx hg

end DifferentialFrame
