/-
Graded modules pushed forward from the point of a groupoid.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.EquivariantGraded
import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedKoszulDual

/-!
# Push-forward of a graded module as an equivariant graded module

Let `E` be a bundle on a groupoid nerve.  A graded module at the point with a commuting action of
the sections of `E` of degree `-2` pushes forward to an equivariant graded module: a section acts
by its coordinates at the further point.  A graded module over the polynomials on a chart of the
point gets such an action from linear forms on the sections at the point.

## Main definitions

* `DerivedGeometry.SupportConditions.pushEquivariant`: the push-forward.
* `DerivedGeometry.SupportConditions.pushPoly`: that of a graded module over polynomials.
-/

open CategoryTheory Limits Opposite FintypeCat
open scoped TensorProduct

universe u

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

section Pairing

variable {T X : FintypeCat.{0}} (x : T ⟶ X)

/-- A pure tensor of an extension of scalars. -/
abbrev extTmul {P : ModuleCat.{u} (U.obj T)} (c : U.obj X) (p : P) : Extend x P :=
  c ⊗ₜ[U.obj T,(U.map x).hom] p

theorem extTmul_add {P : ModuleCat.{u} (U.obj T)} (c : U.obj X) (p p' : P) :
    extTmul x c (p + p') = extTmul x c p + extTmul x c p' :=
  let := Module.compHom (U.obj X) (U.map x).hom
  TensorProduct.tmul_add c p p'

theorem smul_extTmul {P : ModuleCat.{u} (U.obj T)} (a c : U.obj X) (p : P) :
    a • extTmul x c p = extTmul x (a * c) p :=
  ExtendScalars.smul_tmul _ a c p

theorem extTmul_smul {P : ModuleCat.{u} (U.obj T)} (r : U.obj T) (c : U.obj X) (p : P) :
    extTmul x c (r • p) = U.map x r • extTmul x c p := by
  have h : ∀ q : P, extTmul x c q = c • extendUnitAddHom (U.map x) P q := fun q =>
    tmul_eq_smul_extendUnitAddHom (U.map x) P c q
  rw [h, h, extendUnitAddHom_smul, smul_comm]

/-- Induction on an extension of scalars. -/
theorem extend_induction {P : ModuleCat.{u} (U.obj T)} {p : Extend x P → Prop} (z : Extend x P)
    (zero : p 0) (tmul : ∀ c v, p (extTmul x c v)) (add : ∀ a b, p a → p b → p (a + b)) : p z :=
  TensorProduct.induction_on z zero tmul add

variable {M N P : ModuleCat.{u} (U.obj T)} (β : M →ₗ[U.obj T] N →ₗ[U.obj T] P)

/-- The action of one element on extensions of scalars. -/
def extendAct (m : M) : Extend x N →ₗ[U.obj X] Extend x P :=
  ((extendScalars (U.map x).hom).map (ModuleCat.ofHom (β m))).hom

theorem extendAct_tmul (m : M) (c : U.obj X) (v : N) :
    extendAct x β m (extTmul x c v) = extTmul x c (β m v) :=
  rfl

/-- An element acting on extensions of scalars. -/
def extendPairingHom : M ⟶ (restrictScalars (U.map x).hom).obj
    (ModuleCat.of (U.obj X) (Extend x N →ₗ[U.obj X] Extend x P)) :=
  ofSemilinearAddHom
    (AddMonoidHom.mk' (extendAct x β) fun m m' => LinearMap.ext fun z => by
      rw [LinearMap.add_apply]
      induction z using extend_induction x with
      | zero =>
        rw [map_zero, map_zero, map_zero, add_zero]
      | tmul c v =>
        rw [extendAct_tmul, extendAct_tmul, extendAct_tmul, map_add, LinearMap.add_apply,
          extTmul_add]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, ha, hb, add_add_add_comm])
    fun r m => LinearMap.ext fun z => by
      change extendAct x β (r • m) z = U.map x r • extendAct x β m z
      induction z using extend_induction x with
      | zero =>
        rw [map_zero, map_zero, smul_zero]
      | tmul c v =>
        rw [extendAct_tmul, extendAct_tmul, map_smul, LinearMap.smul_apply, extTmul_smul]
      | add a b ha hb =>
        rw [map_add, map_add, smul_add, ha, hb]

/-- A pairing of extensions of scalars. -/
def extendPairing : Extend x M →+ (Extend x N →ₗ[U.obj X] Extend x P) :=
  liftAddHom (extendPairingHom x β)

theorem extendPairing_smul (a : U.obj X) (z : Extend x M) :
    extendPairing x β (a • z) = a • extendPairing x β z :=
  liftAddHom_smul (extendPairingHom x β) a z

theorem extendPairing_tmul (a c : U.obj X) (m : M) (v : N) :
    extendPairing x β (extTmul x a m) (extTmul x c v) = extTmul x (a * c) (β m v) :=
  (LinearMap.congr_fun (liftAddHom_tmul (extendPairingHom x β) a m) _).trans
    (smul_extTmul x a c (β m v))

/-- Commuting pairings commute after extension. -/
theorem extendPairing_comm {N' : ModuleCat.{u} (U.obj T)}
    (β' : M →ₗ[U.obj T] P →ₗ[U.obj T] N')
    (h : ∀ m m' v, β' m (β m' v) = β' m' (β m v)) (z z' : Extend x M) (w : Extend x N) :
    extendPairing x β' z (extendPairing x β z' w) =
      extendPairing x β' z' (extendPairing x β z w) := by
  induction z using extend_induction x with
  | zero =>
    rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | tmul a m =>
    induction z' using extend_induction x with
    | zero =>
      rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    | tmul a' m' =>
      induction w using extend_induction x with
      | zero =>
        rw [map_zero, map_zero, map_zero, map_zero]
      | tmul c v =>
        rw [extendPairing_tmul, extendPairing_tmul, extendPairing_tmul, extendPairing_tmul, h,
          ← mul_assoc, ← mul_assoc, mul_comm a a']
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add, ha, hb]
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

end Pairing

section Push

variable {E : NerveModule U} (hE : IsCartesian E) (hU : IsGroupoidNerve U)
  (Q : ℤ → ModuleCat.{u} (U.obj point))
  (β : ∀ m, (eval U point).obj E →ₗ[U.obj point] Q m →ₗ[U.obj point] Q (m - 2))
  (hβ : ∀ m e e' v, β (m - 2) e (β m e' v) = β (m - 2) e' (β m e v))

/-- The coordinates of sections at the further point. -/
def pointCoords (S : FintypeCat.{0}) :
    (eval U S).obj E →+ Extend (inrHom S point) ((eval U point).obj E) :=
  toPushApp hE PUnit.unit (𝟙 _) S

theorem pointCoords_smul (S : FintypeCat.{0}) (r : U.obj S) (e : (eval U S).obj E) :
    pointCoords hE S (r • e) = U.map (inlHom S point) r • pointCoords hE S e :=
  toPushApp_smul hE PUnit.unit (𝟙 _) S r e

theorem pointCoords_transition {S S' : FintypeCat.{0}} (f : S ⟶ S') (e : (eval U S).obj E) :
    pointCoords hE S' (transition E f e) = pushStep _ f (pointCoords hE S e) :=
  toPushApp_naturality hE PUnit.unit (𝟙 _) f e

/-- The transition maps on pure tensors. -/
theorem pushStep_extTmul {M : ModuleCat.{u} (U.obj point)} {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (a : U.obj ((appendRight point).obj S)) (m : M) :
    pushStep M f (extTmul (inrHom S point) a m) =
      extTmul (inrHom S' point) (U.map ((appendRight point).map f) a) m :=
  pushStep_tmul M f a m

/-- The pairing at the sets with a further point is natural. -/
theorem extendPairing_pushStep {M N P : ModuleCat.{u} (U.obj point)}
    (γ : M →ₗ[U.obj point] N →ₗ[U.obj point] P) {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (z : Extend (inrHom S point) M) (w : Extend (inrHom S point) N) :
    pushStep P f (extendPairing (inrHom S point) γ z w) =
      extendPairing (inrHom S' point) γ (pushStep M f z) (pushStep N f w) := by
  induction z using extend_induction _ with
  | zero =>
    rw [map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
  | tmul a m =>
    induction w using extend_induction _ with
    | zero =>
      rw [map_zero, map_zero, map_zero, map_zero]
    | tmul c v =>
      rw [extendPairing_tmul, pushStep_extTmul, pushStep_extTmul, pushStep_extTmul,
        extendPairing_tmul, map_mul]
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, map_add, map_add]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, map_add, LinearMap.add_apply]

/-- The action on one value of the push forwards, as a function. -/
def pushActFun (m : ℤ) (S : FintypeCat.{0}) (e : (eval U S).obj E)
    (v : pushObj U point S (Q m)) : pushObj U point S (Q (m - 2)) :=
  let w : Extend (inrHom S point) (Q m) := v
  extendPairing (inrHom S point) (β m) (pointCoords hE S e) w

/-- The action on one value of the push forwards. -/
def pushAct (m : ℤ) (S : FintypeCat.{0}) :
    (eval U S).obj E →ₗ[U.obj S]
      pushObj U point S (Q m) →ₗ[U.obj S] pushObj U point S (Q (m - 2)) :=
  LinearMap.mk₂ (U.obj S) (pushActFun hE Q β m S)
    (fun e e' (v : Extend (inrHom S point) (Q m)) => by
      change extendPairing (inrHom S point) (β m) (pointCoords hE S (e + e')) v =
        extendPairing (inrHom S point) (β m) (pointCoords hE S e) v +
          extendPairing (inrHom S point) (β m) (pointCoords hE S e') v
      rw [map_add, map_add, LinearMap.add_apply])
    (fun r e (v : Extend (inrHom S point) (Q m)) => by
      change extendPairing (inrHom S point) (β m) (pointCoords hE S (r • e)) v =
        U.map (inlHom S point) r • extendPairing (inrHom S point) (β m) (pointCoords hE S e) v
      rw [pointCoords_smul, extendPairing_smul, LinearMap.smul_apply])
    (fun e (v w : Extend (inrHom S point) (Q m)) =>
      map_add (extendPairing (inrHom S point) (β m) (pointCoords hE S e)) v w)
    fun r e (v : Extend (inrHom S point) (Q m)) =>
      (extendPairing (inrHom S point) (β m) (pointCoords hE S e)).map_smul
        (U.map (inlHom S point) r) v

include hβ in
/-- **The push forward of a graded module from the point.** -/
def pushEquivariant : EquivariantGraded E where
  piece m := push U point (Q m)
  isCartesian m := isCartesian_push point (Q m) hU
  act m S _ := pushAct hE Q β m S
  act_transition m S T f _ _ e v := by
    let v' : Extend (inrHom S point) (Q m) := v
    change pushStep (Q (m - 2)) f
        (extendPairing (inrHom S point) (β m) (pointCoords hE S e) v') =
      extendPairing (inrHom T point) (β m) (pointCoords hE T (transition E f e))
        (pushStep (Q m) f v')
    rw [extendPairing_pushStep, pointCoords_transition]
  act_comm m S _ e e' v :=
    extendPairing_comm (inrHom S point) (β m) (β (m - 2)) (hβ m) _ _ _

end Push

section Polynomial

variable {E : NerveModule U} (hE : IsCartesian E) (hU : IsGroupoidNerve U) {n : ℕ}
  {C : Type u} [CommRing C] [Algebra (U.obj point) C]
  (ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point)
  {M : Type u} [AddCommGroup M] [Module C M] [Module (U.obj point) M]
  [IsScalarTower (U.obj point) C M]
  [Module (MvPolynomial (Fin n) C) M] [IsScalarTower C (MvPolynomial (Fin n) C) M]
  (G : PolyGrading C n M)

variable (U) in
/-- A piece as a module at the point. -/
abbrev pieceModule (m : ℤ) : ModuleCat.{u} (U.obj point) :=
  ModuleCat.of (U.obj point) (G.piece m)

/-- A variable on a piece. -/
def pieceVariable (i : Fin n) (m : ℤ) :
    pieceModule U G m →ₗ[U.obj point] pieceModule U G (m - 2) where
  toFun v := ⟨(MvPolynomial.X i : MvPolynomial (Fin n) C) • v.1, G.X_smul_mem i v.2⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' c v := Subtype.ext (by
    change (MvPolynomial.X i : MvPolynomial (Fin n) C) • (c • v.1) =
      c • ((MvPolynomial.X i : MvPolynomial (Fin n) C) • v.1)
    rw [← algebraMap_smul C c v.1, smul_comm, algebraMap_smul])

/-- The sections acting through the linear forms. -/
def polyPairing (m : ℤ) :
    (eval U point).obj E →ₗ[U.obj point]
      pieceModule U G m →ₗ[U.obj point] pieceModule U G (m - 2) :=
  ∑ j, (ξ j).smulRight (pieceVariable G j m)

theorem polyPairing_apply (m : ℤ) (e : (eval U point).obj E) (v : pieceModule U G m) :
    polyPairing ξ G m e v = ∑ j, ξ j e • pieceVariable G j m v := by
  simp only [polyPairing, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply]

/-- The actions through linear forms commute. -/
theorem polyPairing_comm (m : ℤ) (e e' : (eval U point).obj E) (v : pieceModule U G m) :
    polyPairing ξ G (m - 2) e (polyPairing ξ G m e' v) =
      polyPairing ξ G (m - 2) e' (polyPairing ξ G m e v) := by
  have key : ∀ i j, pieceVariable G i (m - 2) (pieceVariable G j m v) =
      pieceVariable G j (m - 2) (pieceVariable G i m v) := fun i j =>
    Subtype.ext (smul_comm _ _ v.1)
  rw [polyPairing_apply ξ G (m - 2), polyPairing_apply ξ G (m - 2), polyPairing_apply ξ G m,
    polyPairing_apply ξ G m]
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm, key]

/-- The push forward of a graded module over polynomials. -/
def pushPoly : EquivariantGraded E :=
  pushEquivariant hE hU (pieceModule U G) (polyPairing ξ G) (polyPairing_comm ξ G)

end Polynomial

end DerivedGeometry.SupportConditions
