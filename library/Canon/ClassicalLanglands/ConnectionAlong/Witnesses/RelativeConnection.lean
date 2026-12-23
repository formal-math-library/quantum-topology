import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.ClassicalLanglands.ConnectionAlong.Witnesses.RelativeFields

/-!
# Relative connections in the usual form

In an integrable connection relative to `q : Z ⟶ S` all vector fields of `Z` that kill the functions
of `S` act. On a product `X × S` it is determined by the action of the vector fields of `X`, and for
smooth `X` over a field of characteristic zero it can be given by this action.

## Main results

* `RelativeConnection`: a relative connection in the usual form.
* `existsUnique_connectionAlong`: its restriction to the vector fields of `X`.
* `existsUnique_relativeConnection`: the extension of a connection to all relative vector fields.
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

section Structure

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

/-- An integrable connection relative to `q : Z ⟶ S` on an `O_Z`-module in the usual form: the
vector fields that kill the functions of `S` act on the sections, linearly over the functions in the
vector field, by the Leibniz rule on all functions, compatibly with restriction and with the
bracket. -/
structure RelativeConnection (q : Z ⟶ S) (N : Z.left.Modules) where
  /-- The action of the relative vector fields. -/
  act {V : Z.left.Opens} (Q : vectorFields Z V) (hQ : IsRelativeField q Q) : Γ(N, V) →+ Γ(N, V)
  /-- The action commutes with restriction. -/
  act_map {V V' : Z.left.Opens} (i : V' ≤ V) (Q : vectorFields Z V) (hQ : IsRelativeField q Q)
    (s : Γ(N, V)) : restrictModuleSection N i (act Q hQ s) =
      act (restrictVectorField i Q) (hQ.restrict i) (restrictModuleSection N i s)
  /-- The action is additive in the vector field. -/
  act_add {V : Z.left.Opens} (Q Q' : vectorFields Z V) (hQ : IsRelativeField q Q)
    (hQ' : IsRelativeField q Q') (s : Γ(N, V)) :
    act (Q + Q') (hQ.add hQ') s = act Q hQ s + act Q' hQ' s
  /-- The action is linear over functions in the vector field. -/
  act_smul {V : Z.left.Opens} (f : Γ(Z.left, V)) (Q : vectorFields Z V) (hQ : IsRelativeField q Q)
    (s : Γ(N, V)) : act (f • Q) (hQ.smul f) s = f • act Q hQ s
  /-- The Leibniz rule. -/
  act_leibniz {V : Z.left.Opens} (f : Γ(Z.left, V)) (Q : vectorFields Z V)
    (hQ : IsRelativeField q Q) (s : Γ(N, V)) :
    act Q hQ (f • s) = vectorFieldApply Q f • s + f • act Q hQ s
  /-- The curvature vanishes. -/
  act_lie {V : Z.left.Opens} (Q Q' : vectorFields Z V) (hQ : IsRelativeField q Q)
    (hQ' : IsRelativeField q Q') (s : Γ(N, V)) :
    act ⁅Q, Q'⁆ (hQ.lie hQ') s = act Q hQ (act Q' hQ' s) - act Q' hQ' (act Q hQ s)

/-- A connection along `p : Z ⟶ X` is the restriction of a relative one to the vector fields of
`X`: these act like their lifts. -/
def IsRestriction {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules} (D : RelativeConnection q N)
    (C : ConnectionAlong p q N) : Prop :=
  ∀ (U : X.left.Opens) (V : Z.left.Opens) (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields X U)
    (Q : vectorFields Z V) (hQ : IsRelativeField q Q), IsLiftAlong p P Q →
      ∀ s : Γ(N, V), C.act h P s = D.act Q hQ s

theorem act_congr {q : Z ⟶ S} {N : Z.left.Modules} (D : RelativeConnection q N) {V : Z.left.Opens}
    {Q Q' : vectorFields Z V} (e : Q = Q') (hQ : IsRelativeField q Q) (hQ' : IsRelativeField q Q')
    (s : Γ(N, V)) : D.act Q hQ s = D.act Q' hQ' s := by
  subst e; rfl

/-- Connections with the same action are equal. -/
theorem connectionAlong_ext {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules}
    {C C' : ConnectionAlong p q N}
    (h : ∀ (U : X.left.Opens) (V : Z.left.Opens) (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields X U)
      (s : Γ(N, V)), C.act h P s = C'.act h P s) : C = C' := by
  obtain ⟨_, a, _⟩ := C
  obtain ⟨_, a', _⟩ := C'
  have e : @a = @a' := funext fun U => funext fun V => funext fun i => AddMonoidHom.ext fun P =>
    AddMonoidHom.ext fun s => h U V i P s
  subst e
  rfl

/-- Relative connections with the same action are equal. -/
theorem relativeConnection_ext {q : Z ⟶ S} {N : Z.left.Modules}
    {D D' : RelativeConnection q N}
    (h : ∀ (V : Z.left.Opens) (Q : vectorFields Z V) (hQ : IsRelativeField q Q) (s : Γ(N, V)),
      D.act Q hQ s = D'.act Q hQ s) : D = D' := by
  obtain ⟨a, _⟩ := D
  obtain ⟨a', _⟩ := D'
  have e : @a = @a' := funext fun V => funext fun Q => funext fun hQ =>
    AddMonoidHom.ext fun s => h V Q hQ s
  subst e
  rfl

end Structure

section Sum

variable {k : Type u} [CommRing k] {Z S : Over (Spec (CommRingCat.of k))} {q : Z ⟶ S}
  {N : Z.left.Modules} {V : Z.left.Opens} {n : ℕ} (f : Fin n → Γ(Z.left, V))
  {E : Fin n → vectorFields Z V} (hE : ∀ j, IsRelativeField q (E j))

include hE in
theorem isRelativeField_sum (t : Finset (Fin n)) : IsRelativeField q (∑ j ∈ t, f j • E j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact fun _ _ _ _ _ => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hE a).smul (f a)).add ih

/-- The action of a combination of relative vector fields. -/
theorem act_sum (D : RelativeConnection q N) (t : Finset (Fin n)) (s : Γ(N, V)) :
    D.act (∑ j ∈ t, f j • E j) (isRelativeField_sum f hE t) s =
      ∑ j ∈ t, f j • D.act (E j) (hE j) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h : IsRelativeField q (0 : vectorFields Z V) := fun _ _ _ _ _ => rfl
    exact (act_congr D (zero_smul Γ(Z.left, V) (0 : vectorFields Z V)).symm _ (h.smul 0) s).trans
      ((D.act_smul 0 0 h s).trans (zero_smul _ _))
  | insert a t ha ih =>
    have h₁ : IsRelativeField q (f a • E a) := (hE a).smul (f a)
    have h₂ := isRelativeField_sum f hE t
    have h := act_congr D (Finset.sum_insert ha : ∑ j ∈ insert a t, f j • E j = _)
      (isRelativeField_sum f hE _) (h₁.add h₂) s
    rw [h, D.act_add _ _ h₁ h₂, ih, D.act_smul, Finset.sum_insert ha]

end Sum

section Restriction

variable {k : Type u} [CommRing k] {X S : Over (Spec (CommRingCat.of k))}
  {N : (X ⊗ S).left.Modules}

/-- The relative lift of a vector field of `X`. -/
def liftField {U : X.left.Opens} {V : (X ⊗ S).left.Opens} (h : V ≤ (fst X S).left ⁻¹ᵁ U)
    (P : vectorFields X U) : vectorFields (X ⊗ S) V :=
  (exists_lift (S := S) P h).choose

theorem isRelativeField_liftField {U : X.left.Opens} {V : (X ⊗ S).left.Opens}
    (h : V ≤ (fst X S).left ⁻¹ᵁ U) (P : vectorFields X U) :
    IsRelativeField (snd X S) (liftField (S := S) h P) :=
  (exists_lift (S := S) P h).choose_spec.1

theorem isLiftAlong_liftField {U : X.left.Opens} {V : (X ⊗ S).left.Opens}
    (h : V ≤ (fst X S).left ⁻¹ᵁ U) (P : vectorFields X U) :
    IsLiftAlong (fst X S) P (liftField (S := S) h P) :=
  (exists_lift (S := S) P h).choose_spec.2

theorem liftField_eq {U : X.left.Opens} {V : (X ⊗ S).left.Opens}
    (h : V ≤ (fst X S).left ⁻¹ᵁ U) {P : vectorFields X U} {Q : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) (hPQ : IsLiftAlong (fst X S) P Q) : liftField h P = Q :=
  (isLiftAlong_liftField h P).unique h (isRelativeField_liftField h P) hQ hPQ

/-- The restriction of a relative connection to the vector fields of `X`. -/
def restriction (D : RelativeConnection (snd X S) N) :
    ConnectionAlong (fst X S) (snd X S) N where
  isPullback := IsPullback.of_hasPullback _ _
  act h := AddMonoidHom.mk' (fun P => D.act (liftField h P) (isRelativeField_liftField h P))
    fun P P' => AddMonoidHom.ext fun s => (act_congr D (liftField_eq h
      ((isRelativeField_liftField h P).add (isRelativeField_liftField h P'))
      ((isLiftAlong_liftField h P).add (isLiftAlong_liftField h P'))) _ _ s).trans
        (D.act_add _ _ _ _ s)
  act_map h i P s := (D.act_map i _ _ s).trans (act_congr D (liftField_eq _
    ((isRelativeField_liftField h P).restrict i)
    ((isLiftAlong_liftField h P).restrict i)).symm _ _ _)
  act_restrict hU h P s := act_congr D (liftField_eq h (isRelativeField_liftField _ P)
    ((isLiftAlong_liftField _ P).restrict_field hU)) _ _ s
  act_smul h a P s := (act_congr D (liftField_eq h ((isRelativeField_liftField h P).smul _)
    ((isLiftAlong_liftField h P).smul h a)) _ _ s).trans (D.act_smul _ _ _ s)
  act_leibniz {U V} h a P s := (D.act_leibniz _ _ _ s).trans
    (congrArg (· • s + _) (isLiftAlong_liftField h P U le_rfl V le_rfl h a))
  act_const {_ V W} h hW r P s := (D.act_leibniz _ _ _ s).trans
    ((congrArg (· • s + _) (isRelativeField_liftField h P W V le_rfl hW r)).trans
      ((congrArg (· + _) (zero_smul _ s)).trans (zero_add _)))
  act_lie h P P' s := (act_congr D (liftField_eq h
    ((isRelativeField_liftField h P).lie (isRelativeField_liftField h P'))
    ((isLiftAlong_liftField h P).lie (isLiftAlong_liftField h P'))) _ _ s).trans
      (D.act_lie _ _ _ _ s)

/-- A relative connection restricts to exactly one connection along `X`. -/
theorem existsUnique_connectionAlong (D : RelativeConnection (snd X S) N) :
    ∃! C : ConnectionAlong (fst X S) (snd X S) N, IsRestriction D C :=
  ⟨restriction D, fun _ _ h _ _ hQ hPQ s => act_congr D (liftField_eq h hQ hPQ) _ _ s,
    fun _ hC => connectionAlong_ext fun U V h P s =>
      hC U V h P _ (isRelativeField_liftField h P) (isLiftAlong_liftField h P) s⟩

end Restriction


/-- The bracket of two combinations of commuting operators obeying Leibniz rules. -/
theorem sum_sub_smul_eq_lie {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    (A : ι → M → M) (hA : ∀ i j s, A i (A j s) = A j (A i s)) {a b : ι → R} {D D' : R → R}
    (T T' : M →+ M) (hT : ∀ s, T s = ∑ j, a j • A j s) (hT' : ∀ s, T' s = ∑ j, b j • A j s)
    (h : ∀ f s, T (f • s) = D f • s + f • T s) (h' : ∀ f s, T' (f • s) = D' f • s + f • T' s)
    (s : M) : ∑ l, (D (b l) - D' (a l)) • A l s = T (T' s) - T' (T s) := by
  rw [hT', hT s, map_sum, map_sum]
  simp only [h, h', sub_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hT, hT',
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun l j => (a l * b j) • A j (A l s))]
  simp only [hA, mul_comm]
  abel

variable {k : Type u} [Field k] [CharZero k] {X S : Over (Spec (CommRingCat.of k))}

/-- An affine open with coordinates. -/
structure CoordinateChart (X : Over (Spec (CommRingCat.of k))) where
  /-- The open. -/
  dom : X.left.Opens
  /-- It is affine. -/
  isAffineOpen : IsAffineOpen dom
  /-- The number of coordinates. -/
  dim : ℕ
  /-- The coordinates. -/
  coords : CoordinateSystem k Γ(X.left, dom) (Fin dim)

namespace CoordinateChart

variable (c c' : CoordinateChart X)

/-- The coordinate vector fields. -/
abbrev field (j : Fin c.dim) : vectorFields X c.dom :=
  coordinateField c.isAffineOpen c.coords le_rfl j

variable {N : (X ⊗ S).left.Modules} (C : ConnectionAlong (fst X S) (snd X S) N)
  {V : (X ⊗ S).left.Opens}

/-- The covariant derivative along a vector field of `X` in terms of those along the coordinate
vector fields. -/
theorem act_eq_sum (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) {U : X.left.Opens}
    (hU : V ≤ (fst X S).left ⁻¹ᵁ U) (P : vectorFields X U) (s : Γ(N, V)) :
    C.act hU P s = ∑ j, pullSection (fst X S) (U := U ⊓ c.dom) (fun _ hz => ⟨hU hz, hV hz⟩)
      (vectorFieldApply (restrictVectorField (inf_le_left : U ⊓ c.dom ≤ U) P)
        (restrictSections X (inf_le_right : U ⊓ c.dom ≤ c.dom) (c.coords.coord j))) •
          C.act hV (c.field j) s := by
  have h : V ≤ (fst X S).left ⁻¹ᵁ (U ⊓ c.dom) := fun _ hz => ⟨hU hz, hV hz⟩
  refine (C.act_restrict inf_le_left h P s).symm.trans ?_
  have e := eq_sum_coordinateField c.isAffineOpen c.coords
    (inf_le_right : U ⊓ c.dom ≤ c.dom) (restrictVectorField inf_le_left P)
  refine (congrArg (fun P => C.act h P s) e).trans ?_
  simp only [map_sum, AddMonoidHom.finsetSum_apply, C.act_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  exact (congrArg (fun P => C.act h P s)
    (restrictVectorField_coordinateField c.isAffineOpen c.coords le_rfl inf_le_right j)).symm.trans
      (C.act_restrict inf_le_right h _ s)

/-- The action of a vector field of the product on sections over a chart. -/
def relAct (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) :
    Γ(N, V) :=
  ∑ j, vectorFieldApply Q (pullSection (fst X S) hV (c.coords.coord j)) • C.act hV (c.field j) s

/-- A lift of a vector field of `X` acts like it. -/
theorem relAct_of_lift (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) {U : X.left.Opens}
    (hU : V ≤ (fst X S).left ⁻¹ᵁ U) {P : vectorFields X U} {Q : vectorFields (X ⊗ S) V}
    (hQ : IsLiftAlong (fst X S) P Q) (s : Γ(N, V)) : c.relAct C hV Q s = C.act hU P s := by
  rw [c.act_eq_sum C hV hU, relAct]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
  exact hQ.apply_pullSection hU le_rfl hV (c.coords.coord j)

/-- The action does not depend on the chart. -/
theorem relAct_eq (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) (hV' : V ≤ (fst X S).left ⁻¹ᵁ c'.dom)
    (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) : c.relAct C hV Q s = c'.relAct C hV' Q s := by
  choose E _ hlift using fun j => exists_lift (S := S) (c.field j) hV
  have hx : ∀ l, vectorFieldApply Q (pullSection (fst X S) hV' (c'.coords.coord l)) =
      ∑ j, vectorFieldApply Q (pullSection (fst X S) hV (c.coords.coord j)) *
        pullSection (fst X S) (U := c.dom ⊓ c'.dom) (fun _ hz => ⟨hV hz, hV' hz⟩)
          (vectorFieldApply (restrictVectorField (inf_le_left : c.dom ⊓ c'.dom ≤ c.dom) (c.field j))
            (restrictSections X (inf_le_right : c.dom ⊓ c'.dom ≤ c'.dom) (c'.coords.coord l))) :=
    fun l => (apply_pullSection_eq_combineFields c.isAffineOpen c.coords (fst X S) hV Q hlift le_rfl
      hV' _).trans ((combineFields_apply _ E ⟨V, le_rfl⟩ _).trans (Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· * ·) (restrictSections_self _ _ _)
          ((hlift j).apply_pullSection hV le_rfl hV' _)))
  rw [relAct, relAct]
  simp only [hx, c'.act_eq_sum C hV' hV, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

/-- The action commutes with restriction. -/
theorem res_relAct {V' : (X ⊗ S).left.Opens} (i : V' ≤ V) (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom)
    (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) :
    N.res i (c.relAct C hV Q s) =
      c.relAct C (i.trans hV) (restrictVectorField i Q) (N.res i s) := by
  refine (map_sum (restrictModuleSection N i) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine (res_smul i _ _).trans (congrArg₂ (· • ·) ?_ (C.act_map hV i _ s))
  refine (restrictSections_vectorFieldApply i Q _).trans (congrArg _ ?_)
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ hV _) _

theorem relAct_add (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) (Q : vectorFields (X ⊗ S) V)
    (s t : Γ(N, V)) : c.relAct C hV Q (s + t) = c.relAct C hV Q s + c.relAct C hV Q t := by
  simp only [relAct, map_add, smul_add, Finset.sum_add_distrib]

theorem add_relAct (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) (Q Q' : vectorFields (X ⊗ S) V)
    (s : Γ(N, V)) : c.relAct C hV (Q + Q') s = c.relAct C hV Q s + c.relAct C hV Q' s := by
  simp only [relAct, vectorFieldApply_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]

theorem smul_relAct (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) (f : Γ((X ⊗ S).left, V))
    (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) :
    c.relAct C hV (f • Q) s = f • c.relAct C hV Q s := by
  simp only [relAct, vectorFieldApply_smul, mul_smul, Finset.smul_sum]

/-- The action of a relative vector field obeys the Leibniz rule. -/
theorem relAct_smul (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) {Q : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) (f : Γ((X ⊗ S).left, V)) (s : Γ(N, V)) :
    c.relAct C hV Q (f • s) = vectorFieldApply Q f • s + f • c.relAct C hV Q s := by
  choose E hE hlift using fun j => exists_lift (S := S) (c.field j) hV
  have e : vectorFieldApply Q f = ∑ j, vectorFieldApply Q
      (pullSection (fst X S) hV (c.coords.coord j)) * vectorFieldApply (E j) f :=
    (congrArg (vectorFieldApply · f)
      (hQ.eq_combineFields c.isAffineOpen c.coords hV hE hlift)).trans
        (vectorFieldApply_combineFields _ E f)
  simp only [relAct, e, (hlift _).act_smul hV (hE _) C, smul_add, Finset.sum_add_distrib,
    Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm f]

/-- The covariant derivatives along the coordinate vector fields commute. -/
theorem act_field_comm (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) (j l : Fin c.dim) (s : Γ(N, V)) :
    C.act hV (c.field j) (C.act hV (c.field l) s) =
      C.act hV (c.field l) (C.act hV (c.field j) s) := by
  have h : ⁅c.field j, c.field l⁆ = 0 :=
    vectorFieldBracket_coordinateField c.isAffineOpen c.coords le_rfl j l
  exact sub_eq_zero.1 ((C.act_lie hV (c.field j) (c.field l) s).symm.trans
    ((congrArg (fun P => C.act hV P s) h).trans (DFunLike.congr_fun (map_zero (C.act hV)) s)))

/-- The action of relative vector fields is flat. -/
theorem relAct_lie (hV : V ≤ (fst X S).left ⁻¹ᵁ c.dom) {Q Q' : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) (hQ' : IsRelativeField (snd X S) Q') (s : Γ(N, V)) :
    c.relAct C hV ⁅Q, Q'⁆ s =
      c.relAct C hV Q (c.relAct C hV Q' s) - c.relAct C hV Q' (c.relAct C hV Q s) :=
  sum_sub_smul_eq_lie (fun j s => C.act hV (c.field j) s) (c.act_field_comm C hV)
    (AddMonoidHom.mk' (c.relAct C hV Q) (c.relAct_add C hV Q))
    (AddMonoidHom.mk' (c.relAct C hV Q') (c.relAct_add C hV Q')) (fun _ => rfl) (fun _ => rfl)
    (c.relAct_smul C hV hQ) (c.relAct_smul C hV hQ') s

end CoordinateChart

variable {N : (X ⊗ S).left.Modules} (C : ConnectionAlong (fst X S) (snd X S) N)

omit [CharZero k] in
/-- The charts of a smooth scheme cover its products. -/
theorem exists_mem_chart [Smooth X.hom] (z : (X ⊗ S).left) :
    ∃ c : CoordinateChart X, z ∈ (fst X S).left ⁻¹ᵁ c.dom := by
  obtain ⟨m, W, -, hx, hW, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤)
    (x := (fst X S).left z) trivial
  exact ⟨⟨W, hW, m, c⟩, hx⟩

/-- The actions over two charts agree on their overlap. -/
theorem res_relAct_eq (c c' : CoordinateChart X) {V V₁ V₂ V' : (X ⊗ S).left.Opens} (i₁ : V₁ ≤ V)
    (i₂ : V₂ ≤ V) (h₁ : V₁ ≤ (fst X S).left ⁻¹ᵁ c.dom) (h₂ : V₂ ≤ (fst X S).left ⁻¹ᵁ c'.dom)
    (j₁ : V' ≤ V₁) (j₂ : V' ≤ V₂) (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) :
    N.res j₁ (c.relAct C h₁ (restrictVectorField i₁ Q) (N.res i₁ s)) =
      N.res j₂ (c'.relAct C h₂ (restrictVectorField i₂ Q) (N.res i₂ s)) := by
  refine (c.res_relAct C j₁ h₁ _ _).trans (Eq.trans ?_ (c'.res_relAct C j₂ h₂ _ _).symm)
  rw [restrictVectorField_trans, restrictVectorField_trans, res_res, res_res]
  exact c.relAct_eq c' C _ _ _ _

/-- The actions over the charts glue. -/
theorem exists_act [Smooth X.hom] (V : (X ⊗ S).left.Opens) (Q : vectorFields (X ⊗ S) V)
    (s : Γ(N, V)) : ∃ t : Γ(N, V), ∀ c : CoordinateChart X,
      N.res (inf_le_left : V ⊓ (fst X S).left ⁻¹ᵁ c.dom ≤ V) t =
        c.relAct C inf_le_right (restrictVectorField inf_le_left Q) (N.res inf_le_left s) :=
  (TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩
    (fun c : CoordinateChart X => V ⊓ (fst X S).left ⁻¹ᵁ c.dom) V (fun _ => homOfLE inf_le_left)
    (fun z hz => Opens.mem_iSup.2 ((exists_mem_chart z).imp fun _ hc => ⟨hz, hc⟩))
    (fun c => c.relAct C inf_le_right (restrictVectorField inf_le_left Q) (N.res inf_le_left s))
    fun c c' => res_relAct_eq C c c' _ _ _ _ _ _ Q s).exists

omit [CharZero k] in
/-- Sections that agree over the charts are equal. -/
theorem eq_of_charts [Smooth X.hom] {V : (X ⊗ S).left.Opens} {s t : Γ(N, V)}
    (h : ∀ (c : CoordinateChart X) (V' : (X ⊗ S).left.Opens) (i : V' ≤ V),
      V' ≤ (fst X S).left ⁻¹ᵁ c.dom → N.res i s = N.res i t) : s = t :=
  eq_of_res_inf_eq (U := fun c : CoordinateChart X => (fst X S).left ⁻¹ᵁ c.dom)
    (fun z => exists_mem_chart z) fun c => h c _ inf_le_left inf_le_right

variable [Smooth X.hom]

/-- The action of the vector fields of the product. -/
def relativeAct {V : (X ⊗ S).left.Opens} (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) : Γ(N, V) :=
  (exists_act C V Q s).choose

/-- Its values over a chart. -/
theorem res_relativeAct (c : CoordinateChart X) {V V' : (X ⊗ S).left.Opens} (i : V' ≤ V)
    (h : V' ≤ (fst X S).left ⁻¹ᵁ c.dom) (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) :
    N.res i (relativeAct C Q s) = c.relAct C h (restrictVectorField i Q) (N.res i s) := by
  refine eq_of_charts fun c' V'' j h' => ?_
  have hV : V'' ≤ V ⊓ (fst X S).left ⁻¹ᵁ c'.dom := fun z hz => ⟨i (j hz), h' hz⟩
  refine ((res_res i j _).trans (res_res inf_le_left hV _).symm).trans
    ((congrArg (N.res hV) ((exists_act C V Q s).choose_spec c')).trans
      (res_relAct_eq C c' c _ i _ h hV j Q s))

/-- It commutes with restriction. -/
theorem res_relativeAct_eq {V V' : (X ⊗ S).left.Opens} (i : V' ≤ V) (Q : vectorFields (X ⊗ S) V)
    (s : Γ(N, V)) :
    N.res i (relativeAct C Q s) = relativeAct C (restrictVectorField i Q) (N.res i s) :=
  eq_of_charts fun c V'' j h => by
    refine ((res_res i j _).trans (res_relativeAct C c (j.trans i) h Q s)).trans
      (Eq.trans ?_ (res_relativeAct C c j h _ _).symm)
    rw [restrictVectorField_trans, res_res]

theorem relativeAct_add {V : (X ⊗ S).left.Opens} (Q : vectorFields (X ⊗ S) V) (s t : Γ(N, V)) :
    relativeAct C Q (s + t) = relativeAct C Q s + relativeAct C Q t :=
  eq_of_charts fun c V' i h => by
    refine (res_relativeAct C c i h Q _).trans (Eq.trans ?_ ((res_add i _ _).trans
      (congrArg₂ (· + ·) (res_relativeAct C c i h Q s) (res_relativeAct C c i h Q t))).symm)
    rw [res_add]
    exact c.relAct_add C h _ _ _

theorem add_relativeAct {V : (X ⊗ S).left.Opens} (Q Q' : vectorFields (X ⊗ S) V) (s : Γ(N, V)) :
    relativeAct C (Q + Q') s = relativeAct C Q s + relativeAct C Q' s :=
  eq_of_charts fun c V' i h => by
    have e : restrictVectorField i (Q + Q') = restrictVectorField i Q + restrictVectorField i Q' :=
      rfl
    refine (res_relativeAct C c i h (Q + Q') s).trans ((congrArg (c.relAct C h · _) e).trans
      ((c.add_relAct C h _ _ _).trans (Eq.trans ?_ (res_add i _ _).symm)))
    exact (congrArg₂ (· + ·) (res_relativeAct C c i h Q s) (res_relativeAct C c i h Q' s)).symm

theorem smul_relativeAct {V : (X ⊗ S).left.Opens} (f : Γ((X ⊗ S).left, V))
    (Q : vectorFields (X ⊗ S) V) (s : Γ(N, V)) :
    relativeAct C (f • Q) s = f • relativeAct C Q s :=
  eq_of_charts fun c V' i h => by
    have e : restrictVectorField i (f • Q) =
        restrictSections (X ⊗ S) i f • restrictVectorField i Q :=
      Subtype.ext (Subtype.ext (funext fun W => LinearMap.ext fun r =>
        congrArg (· * _) (restrictSections_restrictSections (X ⊗ S) i W.2 f).symm))
    refine (res_relativeAct C c i h (f • Q) s).trans (Eq.trans ?_ (res_smul i _ _).symm)
    rw [res_relativeAct C c i h Q s, e]
    exact c.smul_relAct C h _ _ _

/-- A relative vector field obeys the Leibniz rule. -/
theorem relativeAct_smul {V : (X ⊗ S).left.Opens} {Q : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) (f : Γ((X ⊗ S).left, V)) (s : Γ(N, V)) :
    relativeAct C Q (f • s) = vectorFieldApply Q f • s + f • relativeAct C Q s :=
  eq_of_charts fun c V' i h => by
    refine (res_relativeAct C c i h _ _).trans ((congrArg _ (res_smul i f s)).trans
      ((c.relAct_smul C h (hQ.restrict i) _ _).trans (Eq.trans ?_ (res_add i _ _).symm)))
    rw [res_smul, res_smul, res_relativeAct C c i h]
    exact congrArg (· • _ + _) (restrictSections_vectorFieldApply i Q f).symm

/-- The action of relative vector fields is flat. -/
theorem relativeAct_lie {V : (X ⊗ S).left.Opens} {Q Q' : vectorFields (X ⊗ S) V}
    (hQ : IsRelativeField (snd X S) Q) (hQ' : IsRelativeField (snd X S) Q') (s : Γ(N, V)) :
    relativeAct C ⁅Q, Q'⁆ s =
      relativeAct C Q (relativeAct C Q' s) - relativeAct C Q' (relativeAct C Q s) :=
  eq_of_charts fun c V' i h => by
    refine (res_relativeAct C c i h _ _).trans
      ((c.relAct_lie C h (hQ.restrict i) (hQ'.restrict i) _).trans ?_)
    rw [← res_relativeAct C c i h Q s, ← res_relativeAct C c i h Q' s,
      ← res_relativeAct C c i h Q, ← res_relativeAct C c i h Q']
    exact (map_sub (restrictModuleSection N i) _ _).symm

/-- A lift of a vector field of `X` acts like it. -/
theorem relativeAct_of_lift {U : X.left.Opens} {V : (X ⊗ S).left.Opens}
    (hU : V ≤ (fst X S).left ⁻¹ᵁ U) {P : vectorFields X U} {Q : vectorFields (X ⊗ S) V}
    (h : IsLiftAlong (fst X S) P Q) (s : Γ(N, V)) : relativeAct C Q s = C.act hU P s :=
  eq_of_charts fun c _ i hV => (res_relativeAct C c i hV _ _).trans
    ((c.relAct_of_lift C hV (i.trans hU) (h.restrict i) _).trans (C.act_map hU i P s).symm)

/-- For smooth `X` a connection along `X` is the restriction of exactly one relative connection. -/
theorem existsUnique_relativeConnection :
    ∃! D : RelativeConnection (snd X S) N, IsRestriction D C := by
  refine ⟨{ act := fun Q _ => AddMonoidHom.mk' (relativeAct C Q) (relativeAct_add C Q)
            act_map := fun i Q _ s => res_relativeAct_eq C i Q s
            act_add := fun Q Q' _ _ s => add_relativeAct C Q Q' s
            act_smul := fun f Q _ s => smul_relativeAct C f Q s
            act_leibniz := fun f _ hQ s => relativeAct_smul C hQ f s
            act_lie := fun _ _ hQ hQ' s => relativeAct_lie C hQ hQ' s },
    fun _ _ h _ _ _ hPQ s => (relativeAct_of_lift C h hPQ s).symm, fun D hD => ?_⟩
  refine relativeConnection_ext fun V Q hQ s => eq_of_charts fun c V' i h => ?_
  choose E hE hlift using fun j => exists_lift (S := S) (c.field j) h
  refine (D.act_map i Q hQ s).trans (Eq.trans ?_ (res_relativeAct C c i h Q s).symm)
  have e := (hQ.restrict i).eq_combineFields c.isAffineOpen c.coords h hE hlift
  refine (act_congr D e _ (isRelativeField_sum _ hE _) _).trans ((act_sum _ hE D _ _).trans
    (Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_))
  exact (hD _ _ h (c.field j) (E j) (hE j) (hlift j) _).symm

end ClassicalLanglands.ConnectionAlongSanity
