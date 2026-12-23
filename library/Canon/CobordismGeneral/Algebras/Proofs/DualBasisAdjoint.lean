import Canon.Lemmas.Morita.Ext
import Canon.Lemmas.Morita.FrobeniusDual
import Canon.Lemmas.Morita.RightAdjointTensor

/-!
# Adjoint bimodules and dual bases

In the Morita bicategory a bimodule has a right adjoint exactly when it has a finite dual basis
over the algebra on the right, and a finite dual basis over the algebra on the left gives a left
adjoint. In both cases the adjoint is the dual bimodule.

## Main definitions

* `CobordismGeneral.Algebras.AdjointPairing M N`: a pairing of two bimodules with finitely many
  elements that split it.
* `CobordismGeneral.Algebras.LeftDualBasis M`: a finite dual basis over the algebra on the left.
* `CobordismGeneral.Algebras.leftDualObj M`: the left dual bimodule.

## Main results

* `CobordismGeneral.Algebras.exists_adjunction_right_iff`
-/

noncomputable section

universe u

open CategoryTheory Bicategory MulOpposite Morita

namespace CobordismGeneral.Algebras

open Morita.Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- An element of a relative tensor product is a finite sum of pure tensors. -/
theorem exists_sum_tmul {C : Alg2.{u} k} {M : A ⟶ B} {N : B ⟶ C} (z : (M ≫ N).carrier) :
    ∃ (r : ℕ) (x : Fin r → M.carrier) (y : Fin r → N.carrier),
      z = ∑ i, tmul M.str N.str (x i) (y i) := by
  induction z using Tensor.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, (Finset.sum_empty).symm⟩
  | tmul x y =>
    exact ⟨1, fun _ => x, fun _ => y, (Fin.sum_univ_one fun _ => tmul M.str N.str x y).symm⟩
  | add z z' hz hz' =>
    obtain ⟨r, x, y, rfl⟩ := hz
    obtain ⟨r', x', y', rfl⟩ := hz'
    refine ⟨r + r', Fin.append x x', Fin.append y y', ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- A pairing `N × M → B` of an `(A, B)`-bimodule `M` with a `(B, A)`-bimodule `N`, balanced
over `A` and linear over `B` on both sides, with finitely many elements of `M` and `N` that
recover every element of either. -/
structure AdjointPairing (M : A ⟶ B) (N : B ⟶ A) where
  /-- The pairing. -/
  pair : N.carrier →ₗ[k] M.carrier →ₗ[k] B.carrier
  /-- The pairing is balanced over `A`. -/
  pair_balanced : ∀ (a : A.carrier) n m,
    pair (N.str.rsmul (op a) n) m = pair n (M.str.lsmul a m)
  /-- The pairing respects the left action of `B`. -/
  pair_lsmul : ∀ (b : B.carrier) n m, pair (N.str.lsmul b n) m = b * pair n m
  /-- The pairing respects the right action of `B`. -/
  pair_rsmul : ∀ (b : B.carrier) n m, pair n (M.str.rsmul (op b) m) = pair n m * b
  /-- The number of elements. -/
  r : ℕ
  /-- The elements of `M`. -/
  x : Fin r → M.carrier
  /-- The elements of `N`. -/
  y : Fin r → N.carrier
  /-- The elements recover every element of `M`. -/
  sum_rsmul : ∀ m, ∑ i, M.str.rsmul (op (pair (y i) m)) (x i) = m
  /-- The elements recover every element of `N`. -/
  sum_lsmul : ∀ n, ∑ i, N.str.lsmul (pair n (x i)) (y i) = n

namespace AdjointPairing

variable {M : A ⟶ B} {N : B ⟶ A} (P : AdjointPairing M N)

/-- The element `∑ xᵢ ⊗ yᵢ` commutes with the algebra on the left. -/
theorem sum_central (a : A.carrier) :
    ∑ i, tmul M.str N.str (M.str.lsmul a (P.x i)) (P.y i) =
      ∑ i, tmul M.str N.str (P.x i) (N.str.rsmul (op a) (P.y i)) := by
  calc ∑ i, tmul M.str N.str (M.str.lsmul a (P.x i)) (P.y i)
      = ∑ i, ∑ j, tmul M.str N.str
          (M.str.rsmul (op (P.pair (P.y j) (M.str.lsmul a (P.x i)))) (P.x j)) (P.y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← P.sum_rsmul (M.str.lsmul a (P.x i)), map_sum, LinearMap.sum_apply]
    _ = ∑ j, ∑ i, tmul M.str N.str (P.x j)
          (N.str.lsmul (P.pair (N.str.rsmul (op a) (P.y j)) (P.x i)) (P.y i)) := by
        rw [Finset.sum_comm]
        simp only [P.pair_balanced, tmul_rsmul]
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [← map_sum, P.sum_lsmul]

/-- The unit `a ↦ ∑ a · xᵢ ⊗ yᵢ`. -/
def unit : 𝟙 A ⟶ M ≫ N :=
  BimoduleCat.Hom.mk'
    (∑ i, ((tmul M.str N.str).flip (P.y i)) ∘ₗ (M.str.lsmul.toLinearMap.flip (P.x i)))
    ⟨fun a (t : A.carrier) => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change tmul M.str N.str (M.str.lsmul (a * t) (P.x i)) (P.y i) =
        tmul M.str N.str (M.str.lsmul a (M.str.lsmul t (P.x i))) (P.y i)
      rw [map_mul, Module.End.mul_apply],
    fun a (t : A.carrier) => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply]
      rw [map_sum]
      change ∑ i, tmul M.str N.str (M.str.lsmul (t * a.unop) (P.x i)) (P.y i) =
        ∑ i, tmul M.str N.str (M.str.lsmul t (P.x i)) (N.str.rsmul a (P.y i))
      rw [P.sum_central (t * a.unop)]
      have h := congrArg ((M ≫ N).str.rsmul a) (P.sum_central t)
      rw [map_sum, map_sum] at h
      refine Eq.trans ?_ h.symm
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = tmul M.str N.str (P.x i) (N.str.rsmul a (N.str.rsmul (op t) (P.y i)))
      rw [op_mul, map_mul, Module.End.mul_apply, op_unop]⟩

/-- The unit on an element. -/
theorem unit_apply (a : A.carrier) :
    P.unit a = ∑ i, tmul M.str N.str (M.str.lsmul a (P.x i)) (P.y i) :=
  LinearMap.sum_apply _ _ _

/-- The counit `n ⊗ m ↦ (n, m)`. -/
def counit : N ≫ M ⟶ 𝟙 B :=
  BimoduleCat.Hom.mk' (Tensor.lift P.pair P.pair_balanced)
    (Tensor.isHom_of_tmul (fun b n m => P.pair_lsmul b n m)
      (fun b n m => P.pair_rsmul b.unop n m))

/-- The counit on pure tensors is the pairing. -/
theorem counit_tmul (n : N.carrier) (m : M.carrier) :
    P.counit (tmul N.str M.str n m) = P.pair n m :=
  rfl

/-- A pairing with splitting elements is an adjunction. -/
def adjunction : M ⊣ N :=
  Alg2.adjunctionOfTriangles k P.unit P.counit
    (Alg2.hom₂_ext₂ fun (a : A.carrier) m => by
      simp only [Alg2.comp₂_apply, Alg2.whiskerRight_tmul, Alg2.leftUnitor_hom_tmul]
      rw [P.unit_apply]
      simp only [map_sum, LinearMap.sum_apply, Alg2.associator_hom_tmul, Alg2.whiskerLeft_tmul,
        P.counit_tmul, Alg2.rightUnitor_hom_tmul, ← M.str.lsmul_rsmul]
      rw [← map_sum, P.sum_rsmul])
    (Alg2.hom₂_ext₂ fun n (a : A.carrier) => by
      simp only [Alg2.comp₂_apply, Alg2.whiskerLeft_tmul, Alg2.rightUnitor_hom_tmul]
      rw [P.unit_apply]
      simp only [map_sum, Alg2.associator_inv_tmul, Alg2.whiskerRight_tmul,
        P.counit_tmul, Alg2.leftUnitor_hom_tmul, ← P.pair_balanced]
      rw [P.sum_lsmul])

end AdjointPairing

/-- The unit and counit of an adjunction are an adjoint pairing. -/
theorem nonempty_adjointPairing {M : A ⟶ B} {N : B ⟶ A} (adj : M ⊣ N) :
    Nonempty (AdjointPairing M N) := by
  obtain ⟨r, x, y, hu⟩ := exists_sum_tmul (adj.unit (1 : A.carrier))
  refine ⟨⟨(tmul N.str M.str).compr₂ (BimoduleCat.Hom.toLinearMap adj.counit),
    fun a n m => congrArg adj.counit (tmul_rsmul a n m),
    fun b n m => Alg2.map_lsmul_tmul adj.counit b n m,
    fun b n m => Alg2.map_tmul_rsmul adj.counit (op b) n m, r, x, y, fun m => ?_, fun n => ?_⟩⟩
  · have h := congrArg (fun f => (ρ_ M).hom (f (tmul (𝟙 A : A ⟶ A).str M.str (1 : A.carrier) m)))
      adj.left_triangle
    simp only [leftZigzag, bicategoricalComp] at h
    simp [hu, map_sum, LinearMap.sum_apply] at h
    exact h
  · have h := congrArg (fun f => (λ_ N).hom (f (tmul N.str (𝟙 A : A ⟶ A).str n (1 : A.carrier))))
      adj.right_triangle
    simp only [rightZigzag, bicategoricalComp] at h
    simp [hu, map_sum] at h
    exact h

/-- A finite dual basis of an `(A, B)`-bimodule over `A`. -/
structure LeftDualBasis (M : A ⟶ B) where
  /-- The number of elements. -/
  r : ℕ
  /-- The elements. -/
  x : Fin r → M.carrier
  /-- The coordinates. -/
  f : Fin r → M.carrier →ₗ[k] A.carrier
  /-- The coordinates are linear over `A`. -/
  f_lsmul : ∀ i (a : A.carrier) m, f i (M.str.lsmul a m) = a * f i m
  /-- The elements and coordinates recover every element. -/
  sum_eq : ∀ m, ∑ i, M.str.lsmul (f i m) (x i) = m

/-- The maps of left `A`-modules from `M` to `A`. -/
def leftDual (M : A ⟶ B) : Submodule k (M.carrier →ₗ[k] A.carrier) where
  carrier := {φ | ∀ (a : A.carrier) m, φ (M.str.lsmul a m) = a * φ m}
  zero_mem' a m := by simp
  add_mem' hf hg a m := by simp [hf a m, hg a m, mul_add]
  smul_mem' c φ hf a m := by simp [hf a m]

/-- The left dual of `M` as a `(B, A)`-bimodule: `(b · φ · a) m = φ (m · b) * a`. -/
abbrev leftDualObj (M : A ⟶ B) : B ⟶ A :=
  BimoduleCat.of (X := leftDual M)
    { lsmul := AlgHom.ofLinearMap
        { toFun := fun b =>
            { toFun := fun φ => ⟨φ.1 ∘ₗ M.str.rsmul (op b), fun a m => by
                simp only [LinearMap.comp_apply, ← M.str.lsmul_rsmul, φ.2 a]⟩
              map_add' := fun φ ψ => Subtype.ext (LinearMap.add_comp _ _ _)
              map_smul' := fun c φ => Subtype.ext (LinearMap.smul_comp _ _ _) }
          map_add' := fun b b' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp)
          map_smul' := fun c b => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp) }
        (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by simp))
        (fun b b' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by simp))
      rsmul := AlgHom.ofLinearMap
        { toFun := fun a =>
            { toFun := fun φ => ⟨LinearMap.mulRight k a.unop ∘ₗ φ.1, fun a' m => by
                simp [φ.2 a' m, mul_assoc]⟩
              map_add' := fun φ ψ => Subtype.ext (LinearMap.comp_add _ _ _)
              map_smul' := fun c φ => Subtype.ext (LinearMap.comp_smul _ _ _) }
          map_add' := fun a a' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp [mul_add])
          map_smul' := fun c a => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp) }
        (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by simp))
        (fun a a' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
          simp [mul_assoc]))
      lsmul_rsmul := fun _ _ _ => rfl }

/-- A dual basis over `B` pairs `M` with its right dual. -/
def rightPairing (M : A ⟶ B) (b : BimoduleCat.DualBasis M) :
    AdjointPairing M (BimoduleCat.rightDualObj M) where
  pair := (BimoduleCat.rightDual M).subtype
  pair_balanced _ _ _ := rfl
  pair_lsmul _ _ _ := rfl
  pair_rsmul r φ m := φ.2 r m
  r := b.n
  x := b.x
  y := b.f
  sum_rsmul := b.sum_eq
  sum_lsmul φ := b.sum_lsmul_eq φ

/-- A dual basis over `A` pairs the left dual of `M` with `M`. -/
def leftPairing (M : A ⟶ B) (b : LeftDualBasis M) : AdjointPairing (leftDualObj M) M where
  pair := LinearMap.flip (leftDual M).subtype
  pair_balanced _ _ _ := rfl
  pair_lsmul a m φ := φ.2 a m
  pair_rsmul _ _ _ := rfl
  r := b.r
  x i := ⟨b.f i, b.f_lsmul i⟩
  y := b.x
  sum_rsmul φ := Subtype.ext (LinearMap.ext fun m => by
    conv_rhs => rw [← b.sum_eq m, map_sum]
    change ((leftDual M).subtype (∑ i, _)) m = _
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (φ.2 (b.f i m) (b.x i)).symm)
  sum_lsmul m := b.sum_eq m

/-- The left end of an adjunction has a dual basis over the algebra on its right. -/
theorem nonempty_dualBasis {M : A ⟶ B} {N : B ⟶ A} (adj : M ⊣ N) :
    Nonempty (BimoduleCat.DualBasis M) :=
  let ⟨P⟩ := nonempty_adjointPairing adj
  ⟨⟨P.r, P.x, fun i => ⟨P.pair (P.y i), fun b m => P.pair_rsmul b (P.y i) m⟩, P.sum_rsmul⟩⟩

/-- A bimodule has a right adjoint exactly when it has a finite dual basis over the algebra on
its right. -/
theorem exists_adjunction_right_iff (M : A ⟶ B) :
    (∃ N : B ⟶ A, Nonempty (M ⊣ N)) ↔ Nonempty (BimoduleCat.DualBasis M) :=
  ⟨fun ⟨_, ⟨adj⟩⟩ => nonempty_dualBasis adj,
    fun ⟨b⟩ => ⟨_, ⟨(rightPairing M b).adjunction⟩⟩⟩

end CobordismGeneral.Algebras
