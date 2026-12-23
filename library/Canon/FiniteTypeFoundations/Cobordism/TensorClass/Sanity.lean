/-
Tests for the tensor product of classes of cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.FiniteTypeFoundations.Cobordism.Tensor.Sanity
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedSum
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorAssoc
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorUnit

/-!
# Tests for the tensor product of cobordisms

Every two cobordisms have a sum, the first on the left: the handle `i` of the first becomes the
handle `i` of the sum and the handle `i` of the second the handle `g + i`.  The Lagrangian of a
sum of surfaces is the sum of the two, and Lagrangian cobordisms are closed under the product;
the product of two cubes is a cube.  The cylinder of the twist of a handle beside a product is the
cylinder of the twist of that handle of the sum, products of stacks are stacks of products, and
the product is associative, with the product over the disc as a unit on the right.
-/

noncomputable section

namespace FiniteTypeFoundations.TensorClassSanity

open CategoryTheory AlgebraicTopology Set SingularHomology


variable {g f h k : ℕ}

/-- The product of the classes is the class of a cobordism made of copies of the two factors, the
first on the left at the top and at the bottom. -/
theorem tensor_pieces (M : Cobordism g f) (N : Cobordism h k) :
    ∃ (P : Cobordism (g + h) (f + k)) (i : C(M.carrier, P.carrier))
      (j : C(N.carrier, P.carrier)),
      Quot.mk _ P = CobordismClass.tensor (Quot.mk _ M) (Quot.mk _ N) ∧
      range i ∪ range j = univ ∧
      (∀ x, P.top (sumLeft g h x) = i (M.top x)) ∧
      (∀ x, P.top (sumRight g h x) = j (N.top x)) ∧
      (∀ x, P.bottom (sumLeft f k x) = i (M.bottom x)) ∧
      ∀ x, P.bottom (sumRight f k x) = j (N.bottom x) := by
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
  have e := (CobordismClass.tensor_mk hP).symm
  obtain ⟨i, j, -, -, hc, -, t1, t2, b1, b2, -, -⟩ := hP
  exact ⟨P, i, j, e, hc, t1, t2, b1, b2⟩

/-- The meridians of the product are those of the factors, the first factor's first. -/
theorem tensor_meridians (M : Cobordism g f) (N : Cobordism h k) :
    ∃ (P : Cobordism (g + h) (f + k)) (i : C(M.carrier, P.carrier))
      (j : C(N.carrier, P.carrier)),
      Quot.mk _ P = CobordismClass.tensor (Quot.mk _ M) (Quot.mk _ N) ∧
      (∀ a : Fin f, integralH1.map P.bottom (meridianClass (a.castAdd k)) =
        integralH1.map i (integralH1.map M.bottom (meridianClass a))) ∧
      ∀ a : Fin k, integralH1.map P.bottom (meridianClass (a.natAdd f)) =
        integralH1.map j (integralH1.map N.bottom (meridianClass a)) := by
  obtain ⟨P, i, j, hP, -, -, -, b1, b2⟩ := tensor_pieces M N
  have comm : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (u : C(X, Y)) (v : C(Y, P.carrier)) (w : C(X, Z)) (i : C(Z, P.carrier)),
      (∀ x, v (u x) = i (w x)) → ∀ a : integralH1 X,
      integralH1.map v (integralH1.map u a) = integralH1.map i (integralH1.map w a) := by
    intro X Y Z _ _ _ u v w i e a
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      show v.comp u = i.comp w from ContinuousMap.ext e]
  refine ⟨P, i, j, hP, fun a => ?_, fun a => ?_⟩
  · rw [← (TensorSanity.sumLeft_classes a).1]
    exact comm _ _ _ _ b1 _
  · rw [← (TensorSanity.sumRight_classes a).1]
    exact comm _ _ _ _ b2 _

/-- At the top as well, the meridians of the first factor come first and those of the second
follow, moved by `g` places. -/
theorem tensor_top_meridians (M : Cobordism g f) (N : Cobordism h k) :
    ∃ (P : Cobordism (g + h) (f + k)) (i : C(M.carrier, P.carrier))
      (j : C(N.carrier, P.carrier)),
      Quot.mk _ P = CobordismClass.tensor (Quot.mk _ M) (Quot.mk _ N) ∧
      (∀ a : Fin g, integralH1.map P.top (meridianClass (a.castAdd h)) =
        integralH1.map i (integralH1.map M.top (meridianClass a))) ∧
      ∀ a : Fin h, integralH1.map P.top (meridianClass (a.natAdd g)) =
        integralH1.map j (integralH1.map N.top (meridianClass a)) := by
  obtain ⟨P, i, j, hP, -, t1, t2, -, -⟩ := tensor_pieces M N
  refine ⟨P, i, j, hP, fun a => ?_, fun a => ?_⟩
  · rw [← (TensorSanity.sumLeft_classes a).1]
    exact (integralH1.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun u => integralH1.map u _)
        (ContinuousMap.ext t1 : P.top.comp (sumLeft g h) = i.comp M.top)).trans
        (integralH1.map_comp_apply _ _ _))
  · rw [← (TensorSanity.sumRight_classes a).1]
    exact (integralH1.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun u => integralH1.map u _)
        (ContinuousMap.ext t2 : P.top.comp (sumRight g h) = j.comp N.top)).trans
        (integralH1.map_comp_apply _ _ _))

/-- The product of the identities is the identity. -/
theorem tensor_identity (g h : ℕ) :
    CobordismClass.tensor (Quot.mk _ (Cobordism.identity g)) (Quot.mk _ (Cobordism.identity h)) =
      Quot.mk _ (Cobordism.identity (g + h)) :=
  CobordismClass.tensor_mk (TensorSanity.isTensor_identity g h)

/-- The product is not commutative. -/
theorem tensor_order :
    ∃ (c : CobordismClass 1 0) (d : CobordismClass 1 1),
      d.tensor c ≠ (c.tensor d : CobordismClass (1 + 1) (1 + 0)) := by
  obtain ⟨M, e, he, hM⟩ := exists_capCobordism_top_meridianClass_eq_zero 1
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M (Cobordism.identity 1)
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isTensor (Cobordism.identity 1) M
  refine ⟨Quot.mk _ M, Quot.mk _ (Cobordism.identity 1), fun heq => ?_⟩
  rw [CobordismClass.tensor_mk hQ, CobordismClass.tensor_mk hP] at heq
  exact top_meridianClass_ne_zero_of_isTensor e he hQ
    ((Cobordism.equivalent_of_mk_eq heq.symm).map_top_eq_zero
      (hP.top_meridianClass_eq_zero (hM (0 : Fin 1))))

/-- `A_(g + h) = A_g ⊕ A_h`. -/
theorem lagrangian_add (g h : ℕ) :
    surfaceLagrangian (g + h) = (surfaceLagrangian g).map (firstHomologyMap (sumLeft g h)) ⊔
      (surfaceLagrangian h).map (firstHomologyMap (sumRight g h)) :=
  surfaceLagrangian_add g h

/-- The product of Lagrangian classes is the product of their classes. -/
theorem lagrangian_tensor_val (c : LagrangianClass g f) (d : LagrangianClass h k) :
    (c.tensor d).1 = c.1.tensor d.1 :=
  rfl

/-- Two cubes side by side are a cube. -/
theorem cube_tensor_cube :
    cubeClass.tensor cubeClass = (cubeClass : LagrangianClass (0 + 0) (0 + 0)) :=
  Subtype.ext (CobordismClass.tensor_mk TensorSanity.isTensor_cube)

/-- **The twist of handle `i`, left of a product**, is the twist of handle `i` of the sum. -/
theorem twist_tensor_identity {i : Fin g} {N : Cobordism g g} {Q : Cobordism (g + h) (g + h)}
    (hN : IsTwistCylinder i N) (hQ : IsTwistCylinder (i.castAdd h) Q) :
    CobordismClass.tensor (CobordismClass.mk N) (CobordismClass.mk (Cobordism.identity h)) =
      CobordismClass.mk Q :=
  CobordismClass.tensor_mk (hN.isTensor_left hQ)

/-- **The twist of handle `i`, right of a product**, is the twist of handle `g + i` of the sum. -/
theorem identity_tensor_twist {i : Fin h} {N : Cobordism h h} {Q : Cobordism (g + h) (g + h)}
    (hN : IsTwistCylinder i N) (hQ : IsTwistCylinder (i.natAdd g) Q) :
    CobordismClass.tensor (CobordismClass.mk (Cobordism.identity g)) (CobordismClass.mk N) =
      CobordismClass.mk Q :=
  CobordismClass.tensor_mk (hN.isTensor_right hQ)

/-- The twist beside a product differs from the product beside the twist. -/
theorem twist_tensor_ne {N : Cobordism 1 1} (hN : IsTwistCylinder 0 N) :
    CobordismClass.tensor (CobordismClass.mk N) (CobordismClass.mk (Cobordism.identity 1)) ≠
      CobordismClass.tensor (CobordismClass.mk (Cobordism.identity 1)) (CobordismClass.mk N) :=
  fun e => by
  obtain ⟨Q, hQ⟩ := exists_isTwistCylinder ((0 : Fin 1).castAdd 1)
  obtain ⟨R, hR⟩ := exists_isTwistCylinder ((0 : Fin 1).natAdd 1)
  rw [twist_tensor_identity hN hQ, identity_tensor_twist hN hR] at e
  exact IsTwistCylinder.not_equivalent (by decide) hQ hR (Cobordism.equivalent_of_mk_eq e)

/-- **The interchange law**: products of stacks are stacks of products. -/
theorem interchange {m n : ℕ} (a : CobordismClass g m) (b : CobordismClass h n)
    (a' : CobordismClass m f) (b' : CobordismClass n k) :
    CobordismClass.tensor (CobordismClass.comp a a') (CobordismClass.comp b b') =
      CobordismClass.comp (a.tensor b) (a'.tensor b') :=
  (CobordismClass.comp_tensor a b a' b').symm

/-- **The product of two twists** is the stack, in either order, of the twists of the two
handles of the sum. -/
theorem twist_tensor_twist {i : Fin g} {j : Fin h} {M : Cobordism g g} {N : Cobordism h h}
    {Q R : Cobordism (g + h) (g + h)} (hM : IsTwistCylinder i M) (hN : IsTwistCylinder j N)
    (hQ : IsTwistCylinder (i.castAdd h) Q) (hR : IsTwistCylinder (j.natAdd g) R) :
    CobordismClass.tensor (CobordismClass.mk M) (CobordismClass.mk N) =
        CobordismClass.comp (CobordismClass.mk Q) (CobordismClass.mk R) ∧
      CobordismClass.tensor (CobordismClass.mk M) (CobordismClass.mk N) =
        CobordismClass.comp (CobordismClass.mk R) (CobordismClass.mk Q) := by
  rw [← twist_tensor_identity hM hQ, ← identity_tensor_twist hN hR, ← interchange,
    ← interchange,
    CobordismClass.comp_identity, CobordismClass.identity_comp, CobordismClass.comp_identity,
    CobordismClass.identity_comp]
  exact ⟨rfl, rfl⟩

/-- **The product is associative**, the genera renamed. -/
theorem tensor_assoc {l m : ℕ} (a : CobordismClass g f) (b : CobordismClass h k)
    (c : CobordismClass l m) :
    cast (congrArg₂ CobordismClass (Nat.add_assoc g h l) (Nat.add_assoc f k m))
        ((a.tensor b).tensor c) =
      a.tensor (b.tensor c) :=
  CobordismClass.tensor_assoc a b c

/-- **The Lagrangian twist of a handle, beside a product**, is the Lagrangian twist of that
handle of the sum. -/
theorem lagrangian_twist_tensor {i : Fin g} {N : Cobordism g g} {Q : Cobordism (g + h) (g + h)}
    (hN : IsTwistCylinder i N) (hQ : IsTwistCylinder (i.castAdd h) Q) :
    (LagrangianClass.mk N hN.isLagrangian).tensor
        (LagrangianClass.mk (Cobordism.identity h) (Cobordism.isLagrangian_identity h)) =
      LagrangianClass.mk Q hQ.isLagrangian :=
  Subtype.ext (twist_tensor_identity hN hQ)

/-- The Lagrangian twist beside a product differs from the product beside the twist. -/
theorem lagrangian_twist_tensor_ne {N : Cobordism 1 1} (hN : IsTwistCylinder 0 N) :
    (LagrangianClass.mk N hN.isLagrangian).tensor
        (LagrangianClass.mk (Cobordism.identity 1) (Cobordism.isLagrangian_identity 1)) ≠
      (LagrangianClass.mk (Cobordism.identity 1) (Cobordism.isLagrangian_identity 1)).tensor
        (LagrangianClass.mk N hN.isLagrangian) :=
  fun e => twist_tensor_ne hN (congrArg Subtype.val e)

/-- Products of Lagrangian classes miss a class of `Cob`: the product with its top parametrised
by the turn of the bands of a handle. -/
theorem lagrangian_tensor_proper :
    ∃ x : CobordismClass (1 + 1) (1 + 1),
      ∀ c d : LagrangianClass 1 1, (c.tensor d).1 ≠ x := by
  obtain ⟨M, -, hM⟩ := exists_turned_not_lagrangian (g := 1 + 1) 0
  refine ⟨CobordismClass.mk M, fun c d e => ?_⟩
  obtain ⟨P, hP, hP'⟩ := (c.tensor d).2
  exact hM (hP'.of_equivalent (Cobordism.equivalent_of_mk_eq (hP.trans e)))

/-- The interchange law for Lagrangian classes. -/
theorem lagrangian_interchange {m n : ℕ} (a : LagrangianClass g m) (b : LagrangianClass h n)
    (a' : LagrangianClass m f) (b' : LagrangianClass n k) :
    (LagrangianClass.comp a a').tensor (LagrangianClass.comp b b') =
      LagrangianClass.comp (a.tensor b) (a'.tensor b') :=
  (LagrangianClass.comp_tensor a b a' b').symm

/-- The product of Lagrangian classes is associative, the genera renamed. -/
theorem lagrangian_tensor_assoc {l m : ℕ} (a : LagrangianClass g f) (b : LagrangianClass h k)
    (c : LagrangianClass l m) :
    cast (congrArg₂ LagrangianClass (Nat.add_assoc g h l) (Nat.add_assoc f k m))
        ((a.tensor b).tensor c) =
      a.tensor (b.tensor c) :=
  LagrangianClass.tensor_assoc a b c

/-- The cube, that is the product over the disc, is a unit on the right. -/
theorem tensor_unit (c : CobordismClass g f) :
    c.tensor (Quot.mk _ cubeCobordism) = c ∧
      c.tensor (Quot.mk _ (Cobordism.identity 0)) = c :=
  ⟨CobordismClass.tensor_cube c, by
    rw [Quot.sound identity_zero_equivalent_cube, CobordismClass.tensor_cube c]⟩

/-- The cube is a unit on the right for Lagrangian classes. -/
theorem lagrangian_tensor_unit (c : LagrangianClass g f) : c.tensor cubeClass = c :=
  LagrangianClass.tensor_cube c

end FiniteTypeFoundations.TensorClassSanity

end
