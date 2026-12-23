import Canon.Algebra.Lie.UniversalEnveloping
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.PiTensorProduct

noncomputable section

open TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

section Symmetrization

variable [Algebra ℚ R]

/-- The symmetrized product `(x₁, …, xₙ) ↦ 1/n! ∑_{σ ∈ Sₙ} x_{σ 1} ⋯ x_{σ n}` in `U(g)`, a
multilinear map; the degree-`n` part of the Poincaré–Birkhoff–Witt map.
The printed mean on tuples; `R` is any commutative ℚ-algebra, wider than the sources; CDM p. 469's
e_{σ(j1)} is read as e_{j_{σ(1)}}.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §6.3.1, p. 193.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
def symmetrizedProduct (n : ℕ) :
    MultilinearMap R (fun _ : Fin n ↦ L) (UniversalEnvelopingAlgebra R L) :=
  algebraMap ℚ R (n.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
    ((MultilinearMap.mkPiAlgebraFin R n _).compLinearMap fun _ ↦ (ι R).toLinearMap).domDomCongr σ

/-- The symmetrization `T(g) → U(g)`, `x₁ ⊗ ⋯ ⊗ xₙ ↦ 1/n! ∑_σ x_{σ 1} ⋯ x_{σ n}`, defined
degreewise on `T(g) = ⨁ₙ g^{⊗ n}`; the Poincaré–Birkhoff–Witt map before passing to `S(g)`.
See more: none.
Auxiliary device of the construction of `symmetrization`; no source prints it.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
def symmetrizationTensor : TensorAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L :=
  DirectSum.toModule R ℕ _ (fun n ↦ PiTensorProduct.lift (symmetrizedProduct R L n)) ∘ₗ
    TensorAlgebra.toDirectSum.toLinearMap

/-- The ring congruence `a ~ b ⟺ ∀ p q, χ(p a q) = χ(p b q)` on `T(g)`, `χ` the
symmetrization; it contains `x y ~ y x`, so its quotient is commutative and receives `S(g)`.
See more: none (not printed); it serves `symmetrization`.
Auxiliary device of the construction of `symmetrization`; no source prints it.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
def symmetrizationCon : RingCon (TensorAlgebra R L) where
  r a b := ∀ p q, symmetrizationTensor R L (p * a * q) = symmetrizationTensor R L (p * b * q)
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h p q ↦ (h p q).symm, fun h h' p q ↦ (h p q).trans (h' p q)⟩
  add' := fun h h' p q ↦ by simp only [mul_add, add_mul, map_add, h p q, h' p q]
  mul' := fun {_ b c _} h h' p q ↦ by
    have e₁ := h p (c * q)
    have e₂ := h' (p * b) q
    simp only [mul_assoc] at e₁ e₂ ⊢
    rw [e₁, e₂]

open TensorAlgebra in
/-- The quotient of `T(g)` by `symmetrizationCon` is commutative: `x y ~ y x` for `x, y ∈ g`,
because the symmetrized product is invariant under permuting its arguments.
See more: none (a helper of this library, not printed); it serves `symmetrization`.
Auxiliary device of the construction of `symmetrization`; no source prints it.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
instance symmetrizationCon.instCommRing : CommRing (symmetrizationCon R L).Quotient :=
  { (inferInstance : Ring (symmetrizationCon R L).Quotient) with
    mul_comm := by
      let χ := symmetrizationTensor R L
      have hkey : ∀ n v, χ (tprod R L n v) = symmetrizedProduct R L n v := fun n v ↦ by
        simp only [χ, symmetrizationTensor, LinearMap.coe_comp, Function.comp_apply,
          AlgHom.toLinearMap_apply, toDirectSum_tensorPower_tprod]
        exact (DirectSum.toModule_lof R n _).trans (PiTensorProduct.lift.tprod _)
      have hperm : ∀ n (v : Fin n → L) (σ : Equiv.Perm (Fin n)),
          symmetrizedProduct R L n (v ∘ σ) = symmetrizedProduct R L n v := fun n v σ ↦ by
        simp only [symmetrizedProduct, _root_.smul_apply, _root_.sum_apply,
          MultilinearMap.domDomCongr_apply]
        exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl)
      have happ : ∀ a b (u : Fin a → L) (w : Fin b → L),
          tprod R L a u * tprod R L b w = tprod R L (a + b) (Fin.append u w) := fun a b u w ↦ by
        simp only [tprod_apply, ← List.prod_append, ← List.ofFn_fin_append]
        congr 2; funext k; refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k <;>
          simp only [Fin.append_left, Fin.append_right]
      have hind : ∀ P : TensorAlgebra R L → Prop, P 0 → (∀ a b, P a → P b → P (a + b)) →
          (∀ (r : R) a, P a → P (r • a)) → (∀ n v, P (tprod R L n v)) → ∀ a, P a := by
        intro P h0 hadd hsmul htp a
        obtain ⟨d, rfl⟩ : ∃ d, ofDirectSum d = a := ⟨_, ofDirectSum_toDirectSum a⟩
        induction d using DirectSum.induction_on with
        | zero => simpa only [map_zero] using h0
        | add d d' hd hd' => simpa only [map_add] using hadd _ _ hd hd'
        | of n t =>
          induction t using PiTensorProduct.induction_on with
          | smul_tprod r f =>
            rw [show DirectSum.of _ n (r • PiTensorProduct.tprod R f) =
              r • DirectSum.of (fun n ↦ ⨂[R]^n L) n (PiTensorProduct.tprod R f) from
              (DirectSum.lof R ℕ (fun n ↦ ⨂[R]^n L) n).map_smul r _, map_smul,
              ofDirectSum_of_tprod]
            exact hsmul r _ (htp n f)
          | add t t' ht ht' => simpa only [map_add] using hadd _ _ ht ht'
      have hinv : ∀ n (t : Fin n → L) (τ : Equiv.Perm (Fin n)) (p q : TensorAlgebra R L),
          χ (p * tprod R L n (t ∘ τ) * q) = χ (p * tprod R L n t * q) := by
        intro n t τ p
        refine hind (fun p ↦ ∀ q, χ (p * tprod R L n (t ∘ τ) * q) = χ (p * tprod R L n t * q))
          (by simp only [zero_mul, map_zero, implies_true])
          (fun a b ha hb q ↦ by simp only [add_mul, map_add, ha q, hb q])
          (fun r a ha q ↦ by simp only [smul_mul_assoc, map_smul, ha q]) (fun i u q ↦ ?_) p
        refine hind (fun q ↦ χ (tprod R L i u * tprod R L n (t ∘ τ) * q) =
          χ (tprod R L i u * tprod R L n t * q)) (by simp only [mul_zero, map_zero])
          (fun a b ha hb ↦ by simp only [mul_add, map_add, ha, hb])
          (fun r a ha ↦ by simp only [mul_smul_comm, map_smul, ha])
          (fun j w ↦ ?_) q
        obtain ⟨σ₁, h₁⟩ : ∃ σ : Equiv.Perm (Fin (i + n)),
            Fin.append u (t ∘ τ) = Fin.append u t ∘ σ :=
          ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) τ).trans finSumFinEquiv),
            by funext k; refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k <;>
              simp only [Fin.append_left, Fin.append_right, Equiv.coe_trans, Function.comp_apply,
                finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
                Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, Sum.map_inr, id_eq,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]⟩
        obtain ⟨σ₂, h₂⟩ : ∃ σ : Equiv.Perm (Fin (i + n + j)),
            Fin.append (Fin.append u t ∘ σ₁) w = Fin.append (Fin.append u t) w ∘ σ :=
          ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ (Equiv.refl _)).trans finSumFinEquiv),
            by funext k; refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k <;>
              simp only [Fin.append_left, Fin.append_right, Equiv.coe_trans, Function.comp_apply,
                finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
                Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, Sum.map_inr, id_eq,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]⟩
        rw [happ, happ, happ, happ, h₁, h₂, hkey, hkey, hperm]
      have hι : ∀ (x : L) b, Commute (RingCon.mkₐ R (symmetrizationCon R L) (TensorAlgebra.ι R x))
          (RingCon.mkₐ R (symmetrizationCon R L) b) := fun x b ↦ by
        induction b using TensorAlgebra.induction with
        | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
        | ι y =>
          have e₁ : TensorAlgebra.ι R x * TensorAlgebra.ι R y = tprod R L 2 ![x, y] := by
            simp only [tprod_apply, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero, List.prod_cons,
              List.prod_nil, mul_one]
          have e₂ : TensorAlgebra.ι R y * TensorAlgebra.ι R x =
              tprod R L 2 (![x, y] ∘ Equiv.swap 0 1) := by
            simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
              Matrix.cons_cons_comp_swap_zero_one, tprod_apply, List.ofFn_succ,
              Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero,
              List.prod_cons, List.prod_nil, mul_one]
          let π := RingCon.mkₐ R (symmetrizationCon R L)
          change π (TensorAlgebra.ι R x) * π (TensorAlgebra.ι R y) =
            π (TensorAlgebra.ι R y) * π (TensorAlgebra.ι R x)
          rw [← map_mul π, ← map_mul π, e₁, e₂]
          exact (RingCon.eq _).mpr fun p q ↦ (hinv 2 ![x, y] (Equiv.swap 0 1) p q).symm
        | add a b ha hb => rw [map_add]; exact ha.add_right hb
        | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
      have hall : ∀ a b, Commute (RingCon.mkₐ R (symmetrizationCon R L) a)
          (RingCon.mkₐ R (symmetrizationCon R L) b) := fun a b ↦ by
        induction a using TensorAlgebra.induction with
        | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
        | ι x => exact hι x b
        | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'
        | mul a a' ha ha' => rw [map_mul]; exact ha.mul_left ha'
      rintro ⟨a⟩ ⟨b⟩
      exact hall a b }

/-- The Poincaré–Birkhoff–Witt symmetrization map `χ : S(g) → U(g)`,
`x₁ ⋯ xₙ ↦ 1/n! ∑_{σ ∈ Sₙ} x_{σ 1} ⋯ x_{σ n}`, a linear map (not an algebra map).
Only the linear map is given; bijectivity and g-equivariance are separate theorems (none in
this file); CDM p. 469 prints e_{σ(j1)}, read as e_{j_{σ(1)}}.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §6.3.1, p. 193.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
def symmetrization : SymmetricAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L :=
  ({ toFun := fun z ↦ Quotient.liftOn' z (symmetrizationTensor R L) fun a b h ↦ by
        simpa only [one_mul, mul_one] using h 1 1
     map_add' := by rintro ⟨a⟩ ⟨b⟩; exact map_add (symmetrizationTensor R L) a b
     map_smul' := by rintro r ⟨a⟩; exact map_smul (symmetrizationTensor R L) r a } :
    (symmetrizationCon R L).Quotient →ₗ[R] UniversalEnvelopingAlgebra R L) ∘ₗ
  (SymmetricAlgebra.lift ((RingCon.mkₐ R (symmetrizationCon R L)).toLinearMap ∘ₗ
    TensorAlgebra.ι R)).toLinearMap

end Symmetrization

/-- The map `δ_p : U(g) → U(g)^{⊗ p}`, the algebra map with
`δ_p(x) = x ⊗ 1 ⊗ ⋯ ⊗ 1 + 1 ⊗ x ⊗ ⋯ ⊗ 1 + ⋯ + 1 ⊗ ⋯ ⊗ 1 ⊗ x` for `x ∈ g`: the `p`-fold
coproduct of `U(g)`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §9.4, unnumbered.
Catalogue: qt-def-diagonal-type-map-p-u-g-u-g-p. -/
def iteratedDiagonal (p : ℕ) :
    UniversalEnvelopingAlgebra R L →ₐ[R] ⨂[R] _ : Fin p, UniversalEnvelopingAlgebra R L :=
  lift R
    { toFun := fun x ↦ ∑ i, PiTensorProduct.singleAlgHom i (ι R x)
      map_add' := fun x y ↦ by simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp only [map_smul, Finset.smul_sum, RingHom.id_apply]
      map_lie' := fun {x y} ↦ by
        simp only [LieHom.map_lie, sum_lie_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by
          simp only [Finset.mem_univ, not_true_eq_false, ι_apply,
            PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, IsEmpty.forall_iff])]
        · rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, map_sub,
            map_mul, map_mul]
        · simp only [LieRing.of_associative_ring_bracket, PiTensorProduct.singleAlgHom_apply,
            MonoidHom.mulSingle_apply, sub_eq_zero]
          exact Commute.tprod (Pi.mulSingle_commute (Ne.symm hji) _ _) }

/-- The multiplication map `μ_p : U(g)^{⊗ p} → U(g)`, `x₁ ⊗ ⋯ ⊗ x_p ↦ x₁ x₂ ⋯ x_p`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §9.4, unnumbered.
Catalogue: qt-def-multiplication-map-p-u-g-p-u-g. -/
def iteratedMul (p : ℕ) :
    (⨂[R] _ : Fin p, UniversalEnvelopingAlgebra R L) →ₗ[R] UniversalEnvelopingAlgebra R L :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R p _)

end UniversalEnvelopingAlgebra

namespace HopfAlgebra

variable (R : Type u) {A : Type v} (V : Type w) [CommRing R] [Ring A] [HopfAlgebra R A]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- The representation of `A` on `V* = Module.Dual R V` through an anti-multiplicative unital
linear map `T : A → A`, `(a · f)(x) = f(T(a) x)`; `T = S` gives the left dual, `T = S⁻¹` the right.
See more: Khovanov, *Functor-valued invariants of tangles*, §6.3, example 1b, unnumbered.
See more: Alekseev–Grosse–Schomerus I, eqs. (3.8)–(3.9).
Catalogue: qt-con-left-and-right-dual-representation-hopf-algebra-antipode-dua. -/
def transposeRep (T : A →ₗ[R] A) (h₁ : T 1 = 1) (hmul : ∀ a b, T (a * b) = T b * T a) :
    A →ₐ[R] Module.End R (Module.Dual R V) :=
  AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ (Algebra.lsmul R R V).toLinearMap ∘ₗ T)
    (by ext f x; simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap,
      Function.comp_apply, h₁, map_one, Module.Dual.transpose_apply, Module.End.one_apply])
    (fun a b ↦ by ext f x; simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap,
      Function.comp_apply, hmul, map_mul, Module.Dual.transpose_apply, Module.End.mul_apply,
      Algebra.lsmul_coe])

/-- The left dual representation `V*` of an `A`-module `V`: `(a · f)(x) = f(S(a) x)`, `S` the
antipode.
See more: Khovanov, *Functor-valued invariants of tangles*, §6.3, example 1b, unnumbered.
See more: Alekseev–Grosse–Schomerus I, eqs. (3.8)–(3.9).
Catalogue: qt-con-left-and-right-dual-representation-hopf-algebra-antipode-dua. -/
def leftDualRep : A →ₐ[R] Module.End R (Module.Dual R V) :=
  transposeRep R V (antipode R) antipode_one antipode_mul_antidistrib

/-- The right dual representation `V°` of an `A`-module `V`, for `A` with bijective antipode `S`:
`(a · f)(x) = f(S⁻¹(a) x)`.
See more: Khovanov, *Functor-valued invariants of tangles*, §6.3, example 1b, unnumbered.
See more: Alekseev–Grosse–Schomerus I, eqs. (3.8)–(3.9).
Catalogue: qt-con-left-and-right-dual-representation-hopf-algebra-antipode-dua. -/
def rightDualRep (hS : Function.Bijective (antipode R (A := A))) :
    A →ₐ[R] Module.End R (Module.Dual R V) :=
  transposeRep R V (LinearEquiv.ofBijective (antipode R) hS).symm.toLinearMap
    (hS.1 <| by
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_ofBijective_symm_apply, antipode_one])
    fun a b ↦ hS.1 <| by
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_ofBijective_symm_apply,
        antipode_mul_antidistrib]

end HopfAlgebra
