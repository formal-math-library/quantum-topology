/-
The cancellation of the long and the short side of the pentagon, as an interface.
-/
import Canon.Lemmas.DouglasReutter.Moves.Basic

/-!
# Cancellation of the two 10j symbols of a 4-simplex

Corollary 4.3.10 of Douglas and Reutter: the positive and the negative 10j symbol of one
4-simplex, contracted along the long side of the pentagon and summed over complete families
there with the weights of the state sum, give the pairing on the short side divided by the
dimension of the 1-morphism there.

* `DouglasReutter.Moves.longSum`: the weighted contraction along the long side.
* `DouglasReutter.Moves.IsCancelling`: the corollary.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P) {o01 o12 o23 o34 o02 o24 o03 o14 o04 : B}

/-- The sum, over complete families on the edge `13` and on the triangles `013`, `123`, `134`,
of the products of the two symbols of the 4-simplex `01234`, contracted on the long side. -/
noncomputable def longSum (t012 : M.tensorObj o01 o12 ⟶ o02) (t023 : M.tensorObj o02 o23 ⟶ o03)
    (t034 : M.tensorObj o03 o34 ⟶ o04) (t014 : M.tensorObj o01 o14 ⟶ o04)
    (t124 : M.tensorObj o12 o24 ⟶ o14) (t234 : M.tensorObj o23 o34 ⟶ o24)
    (t024 t024' : M.tensorObj o02 o24 ⟶ o04) (E13 : ObjectFamily B)
    (R013 : ∀ i13, HomFamily (M.tensorObj o01 (E13.obj i13)) o03)
    (R123 : ∀ i13, HomFamily (M.tensorObj o12 o23) (E13.obj i13))
    (R134 : ∀ i13, HomFamily (M.tensorObj (E13.obj i13) o34) o14)
    (b3 : assocRight M t124 t014 ⟶ assocLeft M t012 t024)
    (b1 : assocRight M t234 t024 ⟶ assocLeft M t023 t034)
    (a3 : assocLeft M t012 t024' ⟶ assocRight M t124 t014)
    (a1 : assocLeft M t023 t034 ⟶ assocRight M t234 t024') : k :=
  ∑ i13, (h.simpleDim S ⟨E13.obj i13, E13.isSimple i13⟩)⁻¹ *
    ∑ j013, h.dim S ((R013 i13).hom j013) * ∑ j123, h.dim S ((R123 i13).hom j123) *
    ∑ j134, h.dim S ((R134 i13).hom j134) *
    contraction h S (assocLeft M t012 t023)
      (assocRight M ((R123 i13).hom j123) ((R013 i13).hom j013)) fun e4 d4 =>
    contraction h S (assocLeft M ((R013 i13).hom j013) t034)
      (assocRight M ((R134 i13).hom j134) t014) fun e2 d2 =>
    contraction h S (assocLeft M ((R123 i13).hom j123) ((R134 i13).hom j134))
      (assocRight M t234 t124) fun e0 d0 =>
      posValue h S t012 ((R123 i13).hom j123) t234 ((R013 i13).hom j013) t023 t124
          ((R134 i13).hom j134) t014 t024 t034 e4 e2 e0 b3 b1 *
        negValue h S t012 ((R123 i13).hom j123) t234 ((R013 i13).hom j013) t023 t124
          ((R134 i13).hom j134) t014 t024' t034 a1 a3 d0 d2 d4

/-- **Cancellation** (Corollary 4.3.10): the long sum is the pairing on the two short faces
divided by the dimension of the short triangle when that is the same 1-morphism in both symbols,
and zero when the two are not isomorphic. -/
def IsCancelling : Prop :=
  ∀ {o01 o12 o23 o34 o02 o24 o03 o14 o04 : B} (_ : IsSimple o01) (_ : IsSimple o12)
    (_ : IsSimple o23) (_ : IsSimple o34) (_ : IsSimple o02) (_ : IsSimple o24)
    (_ : IsSimple o03) (_ : IsSimple o14) (_ : IsSimple o04)
    (t012 : M.tensorObj o01 o12 ⟶ o02) (_ : Simple t012)
    (t023 : M.tensorObj o02 o23 ⟶ o03) (_ : Simple t023)
    (t034 : M.tensorObj o03 o34 ⟶ o04) (_ : Simple t034)
    (t014 : M.tensorObj o01 o14 ⟶ o04) (_ : Simple t014)
    (t124 : M.tensorObj o12 o24 ⟶ o14) (_ : Simple t124)
    (t234 : M.tensorObj o23 o34 ⟶ o24) (_ : Simple t234)
    (t024 : M.tensorObj o02 o24 ⟶ o04) (_ : Simple t024) (E13 : ObjectFamily B)
    (R013 : ∀ i13, HomFamily (M.tensorObj o01 (E13.obj i13)) o03)
    (R123 : ∀ i13, HomFamily (M.tensorObj o12 o23) (E13.obj i13))
    (R134 : ∀ i13, HomFamily (M.tensorObj (E13.obj i13) o34) o14)
    (b3 : assocRight M t124 t014 ⟶ assocLeft M t012 t024)
    (b1 : assocRight M t234 t024 ⟶ assocLeft M t023 t034),
    (∀ (a3 : assocLeft M t012 t024 ⟶ assocRight M t124 t014)
        (a1 : assocLeft M t023 t034 ⟶ assocRight M t234 t024),
      longSum h S t012 t023 t034 t014 t124 t234 t024 t024 E13 R013 R123 R134 b3 b1 a3 a1 =
        (h.dim S t024)⁻¹ *
          (h.tracePairing S (assocRight M t124 t014) (assocLeft M t012 t024) b3 a3 *
            h.tracePairing S (assocRight M t234 t024) (assocLeft M t023 t034) b1 a1)) ∧
    ∀ (t024' : M.tensorObj o02 o24 ⟶ o04) (_ : Simple t024') (_ : IsEmpty (t024 ≅ t024'))
      (a3 : assocLeft M t012 t024' ⟶ assocRight M t124 t014)
      (a1 : assocLeft M t023 t034 ⟶ assocRight M t234 t024'),
      longSum h S t012 t023 t034 t014 t124 t234 t024 t024' E13 R013 R123 R134 b3 b1 a3 a1 = 0

end DouglasReutter.Moves
