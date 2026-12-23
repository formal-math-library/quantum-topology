import Canon.Lemmas.ClassicalLanglands.Connection.UnitConnection
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame

/-!
# Vector fields relative to a factor

The vector fields on an open of `X × S` that kill the functions of `S` are the vector fields of the
projection to `S`. Those of `X` lift to them, and over a chart of `X` with coordinates they are the
combinations of the lifts of the coordinate vector fields.

## Main results

* `exists_lift`: vector fields of `X` lift.
* `IsRelativeField.ext`: a relative vector field is determined by its values on
  the functions of `X`.
* `IsLiftAlong.act_smul`: the Leibniz rule of a connection on all functions.
* `IsRelativeField.eq_combineFields`: the expansion in coordinates.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands.ConnectionAlongSanity

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

section Ring

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

/-- A vector field on an open of `Z` is relative to `q : Z ⟶ S` if it kills the functions of
`S`. -/
def IsRelativeField (q : Z ⟶ S) {V : Z.left.Opens} (Q : vectorFields Z V) : Prop :=
  ∀ (W : S.left.Opens) (V' : Z.left.Opens) (i : V' ≤ V) (h : V' ≤ q.left ⁻¹ᵁ W)
    (r : Γ(S.left, W)), vectorFieldApply (restrictVectorField i Q) (pullSection q h r) = 0

/-- A vector field on an open of `Z` lifts one of `X` along `p : Z ⟶ X` if it acts by it on the
functions of `X`. -/
def IsLiftAlong (p : Z ⟶ X) {U : X.left.Opens} {V : Z.left.Opens} (P : vectorFields X U)
    (Q : vectorFields Z V) : Prop :=
  ∀ (U' : X.left.Opens) (i : U' ≤ U) (V' : Z.left.Opens) (j : V' ≤ V) (h : V' ≤ p.left ⁻¹ᵁ U')
    (a : Γ(X.left, U')), vectorFieldApply (restrictVectorField j Q) (pullSection p h a) =
      pullSection p h (vectorFieldApply (restrictVectorField i P) a)

/-- The value of a lift on a function from any open of `X`. -/
theorem IsLiftAlong.apply_pullSection {p : Z ⟶ X} {U : X.left.Opens} {V : Z.left.Opens}
    {P : vectorFields X U} {Q : vectorFields Z V} (hQ : IsLiftAlong p P Q)
    (hV : V ≤ p.left ⁻¹ᵁ U) {U' : X.left.Opens} {V' : Z.left.Opens} (i : V' ≤ V)
    (h : V' ≤ p.left ⁻¹ᵁ U') (a : Γ(X.left, U')) :
    vectorFieldApply (restrictVectorField i Q) (pullSection p h a) =
      pullSection p (U := U ⊓ U') (fun _ hz => ⟨hV (i hz), h hz⟩)
        (vectorFieldApply (restrictVectorField (inf_le_left : U ⊓ U' ≤ U) P)
          (restrictSections X (inf_le_right : U ⊓ U' ≤ U') a)) := by
  refine (congrArg (vectorFieldApply (restrictVectorField i Q)) ?_).trans
    (hQ (U ⊓ U') inf_le_left V' i (fun _ hz => ⟨hV (i hz), h hz⟩) _)
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE _ _ (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op) a).symm

/-- The value of a restricted multiple of a vector field. -/
theorem apply_restrict_smul {U U' : X.left.Opens} (i : U' ≤ U) (b : Γ(X.left, U))
    (P : vectorFields X U) (a : Γ(X.left, U')) :
    vectorFieldApply (restrictVectorField i (b • P)) a =
      restrictSections X i b * vectorFieldApply (restrictVectorField i P) a :=
  rfl

/-- The value of a bracket of vector fields. -/
theorem apply_bracket {U : X.left.Opens} (P P' : vectorFields X U) (a : Γ(X.left, U)) :
    vectorFieldApply ⁅P, P'⁆ a =
      vectorFieldApply P (vectorFieldApply P' a) - vectorFieldApply P' (vectorFieldApply P a) :=
  rfl

namespace IsLiftAlong

variable {p : Z ⟶ X} {U : X.left.Opens} {V : Z.left.Opens} {P P' : vectorFields X U}
  {Q Q' : vectorFields Z V}

theorem restrict (hQ : IsLiftAlong p P Q) {V' : Z.left.Opens} (i : V' ≤ V) :
    IsLiftAlong p P (restrictVectorField i Q) :=
  fun U' j V'' l h a => hQ U' j V'' (l.trans i) h a

theorem restrict_field (hQ : IsLiftAlong p P Q) {U' : X.left.Opens} (i : U' ≤ U) :
    IsLiftAlong p (restrictVectorField i P) Q :=
  fun U'' j V' l h a => hQ U'' (j.trans i) V' l h a

theorem add (hQ : IsLiftAlong p P Q) (hQ' : IsLiftAlong p P' Q') :
    IsLiftAlong p (P + P') (Q + Q') := fun U' i V' j h a =>
  (congrArg₂ (· + ·) (hQ U' i V' j h a) (hQ' U' i V' j h a)).trans (map_add _ _ _).symm

theorem smul (hQ : IsLiftAlong p P Q) (hV : V ≤ p.left ⁻¹ᵁ U) (b : Γ(X.left, U)) :
    IsLiftAlong p (b • P) (pullSection p hV b • Q) := fun U' i V' j h a => by
  have e : restrictSections Z j (pullSection p hV b) = pullSection p h (restrictSections X i b) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ hV _) b).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ h _) b).symm
  rw [apply_restrict_smul, apply_restrict_smul, e, hQ U' i V' j h a]
  exact (map_mul (pullSection p h) _ _).symm

theorem lie (hQ : IsLiftAlong p P Q) (hQ' : IsLiftAlong p P' Q') :
    IsLiftAlong p ⁅P, P'⁆ ⁅Q, Q'⁆ := fun U' i V' j h a => by
  rw [restrictVectorField_lie, restrictVectorField_lie, apply_bracket, apply_bracket,
    hQ U' i V' j h, hQ' U' i V' j h, hQ U' i V' j h, hQ' U' i V' j h]
  exact (map_sub (pullSection p h) _ _).symm

end IsLiftAlong

namespace IsRelativeField

variable {q : Z ⟶ S} {V : Z.left.Opens} {Q Q' : vectorFields Z V}

theorem restrict (hQ : IsRelativeField q Q) {V' : Z.left.Opens} (i : V' ≤ V) :
    IsRelativeField q (restrictVectorField i Q) :=
  fun W V'' j h r => hQ W V'' (j.trans i) h r

theorem add (hQ : IsRelativeField q Q) (hQ' : IsRelativeField q Q') :
    IsRelativeField q (Q + Q') := fun W V' i h r =>
  (congrArg₂ (· + ·) (hQ W V' i h r) (hQ' W V' i h r)).trans (add_zero _)

theorem smul (f : Γ(Z.left, V)) (hQ : IsRelativeField q Q) : IsRelativeField q (f • Q) :=
  fun W V' i h r =>
    (congrArg (restrictSections Z i f * ·) (hQ W V' i h r)).trans (mul_zero _)

theorem lie (hQ : IsRelativeField q Q) (hQ' : IsRelativeField q Q') :
    IsRelativeField q ⁅Q, Q'⁆ := fun W V' i h r => by
  change Q.1.1 ⟨V', i⟩ (Q'.1.1 ⟨V', i⟩ (pullSection q h r)) -
    Q'.1.1 ⟨V', i⟩ (Q.1.1 ⟨V', i⟩ (pullSection q h r)) = 0
  rw [show Q'.1.1 ⟨V', i⟩ (pullSection q h r) = 0 from hQ' W V' i h r,
    show Q.1.1 ⟨V', i⟩ (pullSection q h r) = 0 from hQ W V' i h r, map_zero, map_zero, sub_zero]

end IsRelativeField

/-- A combination of vector fields. -/
def combineFields {n : ℕ} {V : Z.left.Opens} (f : Fin n → Γ(Z.left, V))
    (E : Fin n → vectorFields Z V) : vectorFields Z V :=
  ∑ j, f j • E j

theorem combineFields_apply {n : ℕ} {V : Z.left.Opens} (f : Fin n → Γ(Z.left, V))
    (E : Fin n → vectorFields Z V) (W : {W : Z.left.Opens // W ≤ V}) (r : Γ(Z.left, W.1)) :
    (combineFields f E).1.1 W r = ∑ j, restrictSections Z W.2 (f j) * (E j).1.1 W r := by
  simp only [combineFields, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
  rfl

theorem vectorFieldApply_combineFields {n : ℕ} {V : Z.left.Opens} (f : Fin n → Γ(Z.left, V))
    (E : Fin n → vectorFields Z V) (r : Γ(Z.left, V)) :
    vectorFieldApply (combineFields f E) r = ∑ j, f j * vectorFieldApply (E j) r :=
  (combineFields_apply f E ⟨V, le_rfl⟩ r).trans
    (Finset.sum_congr rfl fun j _ => congrArg (· * _) (restrictSections_self Z V (f j)))

theorem IsRelativeField.combineFields {q : Z ⟶ S} {n : ℕ} {V : Z.left.Opens}
    (f : Fin n → Γ(Z.left, V)) {E : Fin n → vectorFields Z V}
    (hE : ∀ j, IsRelativeField q (E j)) : IsRelativeField q (combineFields f E) :=
  fun W V' i h r => (combineFields_apply f E ⟨V', i⟩ _).trans
    (Finset.sum_eq_zero fun j _ => (congrArg (_ * ·) (hE j W V' i h r)).trans (mul_zero _))

end Ring

section Product

variable {k : Type u} [CommRing k] {X S : Over (Spec (CommRingCat.of k))}

/-- Natural derivations on the opens inside `V` agreeing on the functions of both factors are
equal. -/
theorem derivations_ext {V : (X ⊗ S).left.Opens}
    {D D' : ∀ W : (X ⊗ S).left.Opens, W ≤ V → Γ((X ⊗ S).left, W) →+ Γ((X ⊗ S).left, W)}
    (hres : ∀ {W W' : (X ⊗ S).left.Opens} (hW : W ≤ V) (i : W' ≤ W) (r : Γ((X ⊗ S).left, W)),
      (X ⊗ S).left.presheaf.map (homOfLE i).op (D W hW r) =
        D W' (i.trans hW) ((X ⊗ S).left.presheaf.map (homOfLE i).op r))
    (hres' : ∀ {W W' : (X ⊗ S).left.Opens} (hW : W ≤ V) (i : W' ≤ W) (r : Γ((X ⊗ S).left, W)),
      (X ⊗ S).left.presheaf.map (homOfLE i).op (D' W hW r) =
        D' W' (i.trans hW) ((X ⊗ S).left.presheaf.map (homOfLE i).op r))
    (hmul : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ V) (r r' : Γ((X ⊗ S).left, W)),
      D W hW (r * r') = r * D W hW r' + r' * D W hW r)
    (hmul' : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ V) (r r' : Γ((X ⊗ S).left, W)),
      D' W hW (r * r') = r * D' W hW r' + r' * D' W hW r)
    (hfst : ∀ {U : X.left.Opens} {W : (X ⊗ S).left.Opens} (hW : W ≤ V)
      (h : W ≤ (fst X S).left ⁻¹ᵁ U) (a : Γ(X.left, U)),
      D W hW (pullSection (fst X S) h a) = D' W hW (pullSection (fst X S) h a))
    (hsnd : ∀ {R : S.left.Opens} {W : (X ⊗ S).left.Opens} (hW : W ≤ V)
      (h : W ≤ (snd X S).left ⁻¹ᵁ R) (a : Γ(S.left, R)),
      D W hW (pullSection (snd X S) h a) = D' W hW (pullSection (snd X S) h a)) : D = D' := by
  have h := isBalancedFamily_of_pullSection (M₁ := structureModule (X ⊗ S).left)
    (M₂ := structureModule (X ⊗ S).left) (N := structureModule (X ⊗ S).left)
    (F := fun W hW => AddMonoidHom.mul.comp (D W hW - D' W hW))
    (fun {W W'} hW i (f g : Γ((X ⊗ S).left, W)) => by
      change (X ⊗ S).left.presheaf.map (homOfLE i).op ((D W hW f - D' W hW f) * g) =
        (D W' _ _ - D' W' _ _) * _
      rw [map_mul, map_sub, hres, hres']
      rfl)
    (fun {U' W} hW h a (f g : Γ((X ⊗ S).left, W)) => by
      change (D W hW (_ * f) - D' W hW (_ * f)) * g = (D W hW f - D' W hW f) * (_ * g)
      rw [hmul, hmul', hfst]
      ring)
    fun {U' W} hW h a (f g : Γ((X ⊗ S).left, W)) => by
      change (D W hW (_ * f) - D' W hW (_ * f)) * g = (D W hW f - D' W hW f) * (_ * g)
      rw [hmul, hmul', hsnd]
      ring
  funext W hW
  refine AddMonoidHom.ext fun r => ?_
  have e := h.balanced hW r (1 : Γ((X ⊗ S).left, W)) (1 : Γ((X ⊗ S).left, W))
  change (D W hW (r * 1) - D' W hW (r * 1)) * 1 = (D W hW 1 - D' W hW 1) * (r * 1) at e
  have h1 : D W hW 1 = 0 := by simpa using hmul W hW 1 1
  have h1' : D' W hW 1 = 0 := by simpa using hmul' W hW 1 1
  rw [mul_one, mul_one, h1, h1', sub_zero, zero_mul] at e
  exact sub_eq_zero.1 e

/-- Relative vector fields on a product agreeing on the functions of the first factor are equal. -/
theorem IsRelativeField.ext {V : (X ⊗ S).left.Opens} {Q Q' : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) (hQ' : IsRelativeField (snd X S) Q')
    (h : ∀ (U : X.left.Opens) (W : (X ⊗ S).left.Opens) (i : W ≤ V)
      (hW : W ≤ (fst X S).left ⁻¹ᵁ U) (a : Γ(X.left, U)),
      Q.1.1 ⟨W, i⟩ (pullSection (fst X S) hW a) = Q'.1.1 ⟨W, i⟩ (pullSection (fst X S) hW a)) :
    Q = Q' := by
  have e := derivations_ext (V := V) (D := fun W hW => (Q.1.1 ⟨W, hW⟩).toAddMonoidHom)
    (D' := fun W hW => (Q'.1.1 ⟨W, hW⟩).toAddMonoidHom)
    (fun {W W'} hW i r => Q.1.2.1 ⟨W, hW⟩ ⟨W', i.trans hW⟩ i r)
    (fun {W W'} hW i r => Q'.1.2.1 ⟨W, hW⟩ ⟨W', i.trans hW⟩ i r)
    (fun W hW => vectorFields_leibniz Q ⟨W, hW⟩) (fun W hW => vectorFields_leibniz Q' ⟨W, hW⟩)
    (fun {U W} hW hU a => h U W hW hU a)
    fun {R W} hW hR r => (hQ R W hW hR r).trans (hQ' R W hW hR r).symm
  exact Subtype.ext (Subtype.ext (funext fun W => LinearMap.ext fun r =>
    DFunLike.congr_fun (congrFun (congrFun e W.1) W.2) r))

/-- A relative lift of a vector field of the first factor is unique. -/
theorem IsLiftAlong.unique {U : X.left.Opens} {P : vectorFields X U} {V : (X ⊗ S).left.Opens}
    (hV : V ≤ (fst X S).left ⁻¹ᵁ U) {Q Q' : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) (hQ' : IsRelativeField (snd X S) Q')
    (h : IsLiftAlong (fst X S) P Q) (h' : IsLiftAlong (fst X S) P Q') : Q = Q' :=
  hQ.ext hQ' fun _ _ i hW a =>
    (h.apply_pullSection hV i hW a).trans (h'.apply_pullSection hV i hW a).symm

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A vector field of the first factor lifts to a relative one, and every connection obeys the
Leibniz rule of the lift on all functions. -/
theorem exists_lift_act_smul {U : X.left.Opens} (P : vectorFields X U) {V : (X ⊗ S).left.Opens}
    (h : V ≤ (fst X S).left ⁻¹ᵁ U) : ∃ Q : vectorFields (X ⊗ S) V,
      IsRelativeField (snd X S) Q ∧ IsLiftAlong (fst X S) P Q ∧
      ∀ {N : (X ⊗ S).left.Modules} (C : ConnectionAlong (fst X S) (snd X S) N)
        (f : Γ((X ⊗ S).left, V)) (s : Γ(N, V)),
        C.act h P (f • s) = vectorFieldApply Q f • s + f • C.act h P s := by
  obtain ⟨D, hD⟩ := exists_isLiftedAlong (T := S) P
  let d : SectionwiseEnd (X ⊗ S) V := fun W =>
    { toFun := D W.1 (W.2.trans h)
      map_add' := map_add _
      map_smul' := fun c r => by
        rw [Algebra.smul_def, Algebra.smul_def, hD.leibniz]
        have e : algebraMap k Γ((X ⊗ S).left, W.1) c =
            pullSection (snd X S) (U := ⊤) (fun _ _ => trivial) (algebraMap k Γ(S.left, ⊤) c) :=
          ((pullSectionAlgHom (snd X S) (U := ⊤) (V := W.1) fun _ _ => trivial).commutes c).symm
        rw [e, hD.apply_snd, mul_zero, add_zero, ← e]
        rfl }
  have hleib : ∀ (W : {W : (X ⊗ S).left.Opens // W ≤ V}) (a b : Γ((X ⊗ S).left, W.1)),
      d W (a * b) = a * d W b + b * d W a := fun W a b => hD.leibniz W.1 _ a b
  let Q : vectorFields (X ⊗ S) V :=
    ⟨⟨d, fun W W' i r => hD.res _ i r, fun x _ => ⟨⊤, trivial, 1, fun W _ a b m => by
      simp only [scalarCommutator_apply, smul_eq_mul, hleib]
      ring⟩⟩, hleib⟩
  exact ⟨Q, fun R W i hR r => hD.apply_snd (i.trans h) hR r,
    fun U' i W j hU a => hD.apply_fst i hU a, fun C f s => hD.act_smul C h f s⟩

/-- A vector field of the first factor lifts to a relative one. -/
theorem exists_lift {U : X.left.Opens} (P : vectorFields X U) {V : (X ⊗ S).left.Opens}
    (h : V ≤ (fst X S).left ⁻¹ᵁ U) : ∃ Q : vectorFields (X ⊗ S) V,
      IsRelativeField (snd X S) Q ∧ IsLiftAlong (fst X S) P Q :=
  (exists_lift_act_smul P h).imp fun _ hQ => ⟨hQ.1, hQ.2.1⟩

/-- The covariant derivative along a vector field of the first factor obeys the Leibniz rule of its
relative lift on all functions. -/
theorem IsLiftAlong.act_smul {U : X.left.Opens} {P : vectorFields X U} {V : (X ⊗ S).left.Opens}
    (h : V ≤ (fst X S).left ⁻¹ᵁ U) {Q : vectorFields (X ⊗ S) V} (hQ : IsRelativeField (snd X S) Q)
    (hPQ : IsLiftAlong (fst X S) P Q) {N : (X ⊗ S).left.Modules}
    (C : ConnectionAlong (fst X S) (snd X S) N) (f : Γ((X ⊗ S).left, V)) (s : Γ(N, V)) :
    C.act h P (f • s) = vectorFieldApply Q f • s + f • C.act h P s := by
  obtain ⟨Q', h₁, h₂, h₃⟩ := exists_lift_act_smul (S := S) P h
  exact hPQ.unique h hQ h₁ h₂ ▸ h₃ C f s

end Product

section Chart

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))}
  {W : X.left.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : CoordinateSystem k Γ(X.left, W) (Fin n))

include hW in
/-- Over a chart of `X` the values of a vector field of `Z` on the functions of `X` are determined
by those on the coordinates. -/
theorem apply_pullSection_eq_of_coordinates (p : Z ⟶ X) {V : Z.left.Opens}
    (hV : V ≤ p.left ⁻¹ᵁ W) {Q Q' : vectorFields Z V}
    (h : ∀ j, vectorFieldApply Q (pullSection p hV (c.coord j)) =
      vectorFieldApply Q' (pullSection p hV (c.coord j))) {U : X.left.Opens}
    {V' : Z.left.Opens} (i : V' ≤ V) (hU : V' ≤ p.left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    Q.1.1 ⟨V', i⟩ (pullSection p hU a) = Q'.1.1 ⟨V', i⟩ (pullSection p hU a) := by
  refine sections_ext_nhds Z fun z hz => ?_
  obtain ⟨g, hgU, hzg⟩ := hW.exists_basicOpen_le (V := U) ⟨p.left z, hU hz⟩ (hV (i hz))
  let V'' := V' ⊓ p.left ⁻¹ᵁ X.left.basicOpen g
  have hG : V'' ≤ p.left ⁻¹ᵁ X.left.basicOpen g := inf_le_right
  have hi : V'' ≤ V' := inf_le_left
  refine ⟨V'', hi, ⟨hz, hzg⟩, ?_⟩
  have hres : restrictSections Z hi (pullSection p hU a) =
      pullSection p hG (restrictSections X hgU a) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ hU _) a).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ hG (homOfLE hgU).op) a).symm
  refine (Q.1.2.1 ⟨V', i⟩ ⟨V'', hi.trans i⟩ hi _).trans
    (Eq.trans ?_ (Q'.1.2.1 ⟨V', i⟩ ⟨V'', hi.trans i⟩ hi _).symm)
  rw [hres]
  let φ := pullSectionAlgHom p hG
  let : Algebra Γ(X.left, X.left.basicOpen g) Γ(Z.left, V'') := φ.toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, X.left.basicOpen g) Γ(Z.left, V'') :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let der (P : vectorFields Z V) : Derivation k Γ(X.left, X.left.basicOpen g) Γ(Z.left, V'') :=
    Derivation.mk' ((P.1.1 ⟨V'', hi.trans i⟩).comp φ.toLinearMap) fun a b =>
      (congrArg (P.1.1 ⟨V'', hi.trans i⟩) (map_mul φ a b)).trans
        (vectorFields_leibniz P ⟨V'', hi.trans i⟩ (φ a) (φ b))
  refine Derivation.congr_fun (show der Q = der Q' from
    (basicOpenCoordinates X hW g c).derivation_ext fun j => ?_) (restrictSections X hgU a)
  have hx : pullSection p hG ((basicOpenCoordinates X hW g c).coord j) =
      restrictSections Z (hi.trans i) (pullSection p hV (c.coord j)) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ hG _) (c.coord j)).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ hV _) (c.coord j)).symm
  refine (congrArg (Q.1.1 ⟨V'', hi.trans i⟩) hx).trans (Eq.trans ?_
    (congrArg (Q'.1.1 ⟨V'', hi.trans i⟩) hx).symm)
  refine (Q.1.2.1 ⟨V, le_rfl⟩ ⟨V'', hi.trans i⟩ (hi.trans i) _).symm.trans
    (Eq.trans ?_ (Q'.1.2.1 ⟨V, le_rfl⟩ ⟨V'', hi.trans i⟩ (hi.trans i) _))
  exact congrArg _ (h j)

variable [CharZero k]

/-- Over a chart the lifts of the coordinate vector fields have the values of a vector field on the
functions of `X` in their combination. -/
theorem apply_pullSection_eq_combineFields (p : Z ⟶ X) {V : Z.left.Opens}
    (hV : V ≤ p.left ⁻¹ᵁ W) (Q : vectorFields Z V) {E : Fin n → vectorFields Z V}
    (hE : ∀ j, IsLiftAlong p (coordinateField hW c le_rfl j) (E j)) {U : X.left.Opens}
    {V' : Z.left.Opens} (i : V' ≤ V) (hU : V' ≤ p.left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    Q.1.1 ⟨V', i⟩ (pullSection p hU a) =
      (combineFields (fun j => vectorFieldApply Q (pullSection p hV (c.coord j))) E).1.1 ⟨V', i⟩
        (pullSection p hU a) := by
  refine apply_pullSection_eq_of_coordinates hW c p hV (fun l => ?_) i hU a
  have e : ∀ j, vectorFieldApply (E j) (pullSection p hV (c.coord l)) = if j = l then 1 else 0 :=
    fun j => by
    have h := vectorFieldApply_coordinateField_coordinateOn hW c le_rfl j l
    rw [coordinateOn, restrictSections_self] at h
    refine (hE j W le_rfl V le_rfl hV (c.coord l)).trans ((congrArg (pullSection p hV) h).trans ?_)
    split_ifs
    · exact map_one _
    · exact map_zero _
  rw [vectorFieldApply_combineFields]
  simp only [e, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ l)]

/-- A relative vector field over a chart is a combination of the lifts of the coordinate vector
fields. -/
theorem IsRelativeField.eq_combineFields {V : (X ⊗ S).left.Opens}
    (hV : V ≤ (fst X S).left ⁻¹ᵁ W) {Q : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) {E : Fin n → vectorFields (X ⊗ S) V}
    (hE : ∀ j, IsRelativeField (snd X S) (E j))
    (hlift : ∀ j, IsLiftAlong (fst X S) (coordinateField hW c le_rfl j) (E j)) :
    Q = ConnectionAlongSanity.combineFields
      (fun j => vectorFieldApply Q (pullSection (fst X S) hV (c.coord j))) E :=
  hQ.ext (IsRelativeField.combineFields _ hE) fun _ _ i hU a =>
    apply_pullSection_eq_combineFields hW c (fst X S) hV Q hlift i hU a

end Chart

end ClassicalLanglands.ConnectionAlongSanity
