/-
Tests of Calabi–Yau objects, of the naturality 2-cell of the Serre automorphisms and of the
1-cells compatible with the trivialisations: relations, sign lines and the integer model.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.CategoryTheory.Bicategory.Monoidal.SerreAutomorphism.Sanity
import Canon.Lemmas.Bicategory.CalabiYauHom
import Canon.Lemmas.Bicategory.CalabiYauTransport
import Canon.Lemmas.Bicategory.CompatibleEquivalence
import Canon.Lemmas.Bicategory.IntegerModelPasting
import Canon.Lemmas.Bicategory.RankOneTwoVect
import Canon.Lemmas.Bicategory.SubsingletonRel

/-!
# Tests of Calabi–Yau objects and of the 1-cells compatible with their trivialisations

* In every symmetric monoidal bicategory the identity is compatible with the trivialisation of
  a Calabi–Yau object, and the composite of two compatible 1-cells is compatible; the
  naturality 2-cell `s_f` of the identity, formed with the identity transport, is the coherence
  cell `1 ≫ S ≅ S ≫ 1`, and that of a composite is the pasting of the two 2-cells.  The
  duality data can be transported along a 1-cell `f` exactly when `f` is an equivalence, and
  any two transports give the same 2-cell, the `s_f` of the definition, which is the identity
  coherence cell at an identity and pastes under composition: a 1-cell is compatible with the
  trivialisations exactly when the equation between them holds with some transport along it,
  and an equivalence is exactly when it holds with every one.  Along an equivalence from the object of a Calabi–Yau object to a
  fully dualizable object with duality data, exactly one trivialisation of the target is
  compatible with the given one; for the identity this says that the duality data which a
  Calabi–Yau object carries do not matter.  Compatibility passes to isomorphic equivalences
  and to inverses.
* Relations between sets with at most one element: the empty set has a dual whose evaluation
  has a right adjoint, and its Serre automorphism is the identity, but it is not fully
  dualizable and so is not the object of a Calabi–Yau object; the point is one.  Along the
  empty relation on the point there is no transport of the duality data, so it is not
  compatible with the trivialisation.
* Sign lines with the Koszul symmetry: every line is fully dualizable, and a line is the object
  of a Calabi–Yau object exactly when it is even; the odd lines are fully dualizable objects
  whose Serre automorphism cannot be trivialised.  Without signs every line is one.
* The integer model, where every 2-cell is an integer.  A transport of duality data along a
  1-cell `f` exists for every comparison 2-cell of the evaluations, and the comparison of the
  right adjoints is determined by it through the mate condition.  The naturality 2-cell `s_f`
  has the value of the unit of the adjunction of the source minus that of the target: it does
  not depend on the transport, and it does depend on the chosen adjunctions.  A Calabi–Yau
  object has two integers, the value `n` of the unit of the adjunction of its evaluation and
  the value `t` of its trivialisation, and a 1-cell is compatible with the trivialisations
  exactly when `t + n` is the same for its source and target.  So the identity is not compatible
  with two different trivialisations of one object, and a change of the chosen adjunction is
  made up for by a change of the trivialisation.
* 2-vector spaces of rank at most one over the field with two elements, where a 1-cell is a
  vector space of dimension at most one: the 2-vector space of rank one and the zero 2-vector
  space are the objects of Calabi–Yau objects; a 1-cell of the former to itself is compatible
  with the trivialisation exactly when it is a line, and no 1-cell from the zero 2-vector space
  to it is compatible.
-/

namespace CategoryTheory.Bicategory.CalabiYauObjectSanity

open CategoryTheory Bicategory SymMonBicat SerreAutomorphismSanity

universe w v u

/-! ### Identities and composites -/

section General

open AdjointDualPair

variable {C : SymMonBicat.{w, v, u}}

/-- The identity of the object under a Calabi–Yau object is compatible with its
trivialisation. -/
theorem isCompatible_id (X : C.CalabiYauObject) : X.IsCompatible X (𝟙 X.dual.pair.left) :=
  CalabiYauObject.IsCompatible.id X

/-- The composite of two 1-cells that are compatible with the trivialisations of Calabi–Yau
objects is compatible with them. -/
theorem isCompatible_comp {X Y Z : C.CalabiYauObject} {f : X.dual.pair.left ⟶ Y.dual.pair.left}
    {g : Y.dual.pair.left ⟶ Z.dual.pair.left} (hf : X.IsCompatible Y f)
    (hg : Y.IsCompatible Z g) : X.IsCompatible Z (f ≫ g) :=
  hf.comp hg

/-- The naturality 2-cell of the identity 1-cell of the object of a Calabi–Yau object, formed
with the identity transport of its duality data, is the coherence cell `1 ≫ S ≅ S ≫ 1` of the
unitors. -/
theorem serreNaturality_id_hom (X : C.CalabiYauObject) :
    (TransportAlong.id X.dual).serreNaturality.hom =
      (λ_ X.dual.serre).hom ≫ (ρ_ X.dual.serre).inv := by
  rw [TransportAlong.serreNaturality_id]
  rfl

/-- The naturality 2-cell of a composite `f ≫ k`, formed with the composite of two transports,
is the pasting of the naturality 2-cells of `f` and of `k`. -/
theorem serreNaturality_comp {X Y Z : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} {k : Y.dual.pair.left ⟶ Z.dual.pair.left}
    (T₁ : X.dual.TransportAlong Y.dual f) (T₂ : Y.dual.TransportAlong Z.dual k) :
    (T₁.comp T₂).serreNaturality = sqVPaste T₁.serreNaturality T₂.serreNaturality :=
  TransportAlong.serreNaturality_comp T₁ T₂

/-- The duality data of a Calabi–Yau object can be transported to those of another one along
a 1-cell `f` between their objects exactly when `f` is an equivalence.  So the naturality
2-cell `s_f` of the Serre automorphisms exists for every equivalence, and for equivalences
only: the comparison of the evaluations and the cusp isomorphism of the source give a 1-cell
`p` with `p ∘ f ≅ 1`, and the comparison of the right adjoints and the trivialisation of the
target a 1-cell `q` with `f ∘ q ≅ S_Y ≅ 1`. -/
theorem nonempty_transportAlong_iff_isEquivalence {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} :
    Nonempty (X.dual.TransportAlong Y.dual f) ↔ Bicategory.IsEquivalence f :=
  ⟨fun ⟨T⟩ => T.isEquivalence Y.triv, nonempty_transportAlong⟩

/-- For an equivalence `f` the naturality 2-cell `s_f` does not depend on the transport of the
duality data along `f`: any two transports give the same 2-cell. -/
theorem serreNaturality_eq_of_isEquivalence {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : Bicategory.IsEquivalence f)
    (T T' : X.dual.TransportAlong Y.dual f) : T.serreNaturality = T'.serreNaturality :=
  TransportAlong.serreNaturality_eq hf T T'

/-- The 2-cell `s_f` of an equivalence is the naturality 2-cell of each transport of the
duality data along it. -/
theorem serreNaturalityIso_eq {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : Bicategory.IsEquivalence f)
    (T : X.dual.TransportAlong Y.dual f) :
    serreNaturalityIso X.dual Y.dual hf = T.serreNaturality :=
  (T.serreNaturality_eq_serreNaturalityIso hf).symm

/-- The 2-cell `s_f` of the identity of the object of a Calabi–Yau object is the coherence cell
`1 ≫ S ≅ S ≫ 1` of the unitors. -/
theorem serreNaturalityIso_id_hom (X : C.CalabiYauObject) :
    (serreNaturalityIso X.dual X.dual (IsEquivalence.id X.dual.pair.left)).hom =
      (λ_ X.dual.serre).hom ≫ (ρ_ X.dual.serre).inv := by
  rw [serreNaturalityIso_eq _ (TransportAlong.id X.dual), serreNaturality_id_hom]

/-- The 2-cells `s_f` are pasted under composition of equivalences. -/
theorem serreNaturalityIso_comp {X Y Z : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} {k : Y.dual.pair.left ⟶ Z.dual.pair.left}
    (hf : Bicategory.IsEquivalence f) (hk : Bicategory.IsEquivalence k) :
    serreNaturalityIso X.dual Z.dual (hf.comp hk) =
      sqVPaste (serreNaturalityIso X.dual Y.dual hf) (serreNaturalityIso Y.dual Z.dual hk) := by
  obtain ⟨T₁⟩ := nonempty_transportAlong (D := X.dual) (D' := Y.dual) hf
  obtain ⟨T₂⟩ := nonempty_transportAlong (D := Y.dual) (D' := Z.dual) hk
  rw [serreNaturalityIso_eq hf T₁, serreNaturalityIso_eq hk T₂,
    serreNaturalityIso_eq _ (T₁.comp T₂), TransportAlong.serreNaturality_comp]

/-- A 1-cell is compatible with the trivialisations exactly when the equation between them
holds with some transport of the duality data along it: such a transport makes the 1-cell an
equivalence and its naturality 2-cell is then `s_f`. -/
theorem isCompatible_iff_exists_transport (X Y : C.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) :
    X.IsCompatible Y f ↔ ∃ T : X.dual.TransportAlong Y.dual f,
      f ◁ Y.triv.hom ≫ (ρ_ f).hom = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom :=
  ⟨fun h => (nonempty_transportAlong h.1).elim fun T => ⟨T, h.eq_of_transport T⟩,
    fun ⟨T, h⟩ => .of_transport (T.isEquivalence Y.triv) T h⟩

/-- An equivalence is compatible with the trivialisations of two Calabi–Yau objects exactly
when the equation between the trivialisations holds for every transport of the duality data
along it: a transport exists, and the equation does not depend on it. -/
theorem isCompatible_iff_forall_transport (X Y : C.CalabiYauObject)
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : Bicategory.IsEquivalence f) :
    X.IsCompatible Y f ↔
      ∀ T : X.dual.TransportAlong Y.dual f,
        f ◁ Y.triv.hom ≫ (ρ_ f).hom = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom :=
  CalabiYauObject.isCompatible_iff_forall_transport X Y hf

/-- Along an equivalence `f` from the object of a Calabi–Yau object `(X, λ)` to a fully
dualizable object with duality data `D'`, exactly one trivialisation `λ'` of the Serre
automorphism of `D'` makes `f` compatible with the trivialisations `λ` and `λ'`. -/
theorem existsUnique_triv_isCompatible (X : C.CalabiYauObject) (D' : C.AdjointDualPair)
    (hD' : C.monoidal.IsFullyDualizableObject D'.pair.left)
    {f : X.dual.pair.left ⟶ D'.pair.left} (hf : Bicategory.IsEquivalence f) :
    ∃! t : D'.serre ≅ 𝟙 D'.pair.left, X.IsCompatible ⟨D', hD', t⟩ f :=
  CalabiYauObject.existsUnique_triv_isCompatible X D' hD' hf

/-- The duality data that a Calabi–Yau object carries do not matter: for another right adjoint
of the evaluation of a Calabi–Yau object `(X, λ)`, exactly one trivialisation of the Serre
automorphism formed with it is joined to `λ` by the identity of `X`. -/
theorem existsUnique_triv_isCompatible_id (X : C.CalabiYauObject)
    (evR : C.monoidal.tensorUnit.unit ⟶ C.monoidal.tensorObj X.dual.pair.left X.dual.pair.right)
    (adj : X.dual.pair.ev ⊣ evR) :
    ∃! t : (⟨X.dual.pair, evR, adj⟩ : C.AdjointDualPair).serre ≅ 𝟙 X.dual.pair.left,
      X.IsCompatible ⟨⟨X.dual.pair, evR, adj⟩, X.fullyDualizable, t⟩ (𝟙 X.dual.pair.left) :=
  CalabiYauObject.existsUnique_triv_isCompatible X ⟨X.dual.pair, evR, adj⟩ X.fullyDualizable
    ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

/-- Compatibility with the trivialisations passes along invertible 2-cells: an equivalence that
is isomorphic to a compatible 1-cell is compatible. -/
theorem isCompatible_of_iso {X Y : C.CalabiYauObject}
    {f f₂ : X.dual.pair.left ⟶ Y.dual.pair.left} (h : X.IsCompatible Y f)
    (hf₂ : Bicategory.IsEquivalence f₂) (φ : f ≅ f₂) : X.IsCompatible Y f₂ :=
  h.of_iso hf₂ φ

/-- An inverse of a compatible equivalence is compatible with the trivialisations, from the
target to the source. -/
theorem isCompatible_of_inverse {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : X.IsCompatible Y f)
    {f' : Y.dual.pair.left ⟶ X.dual.pair.left}
    (i : 𝟙 X.dual.pair.left ≅ f ≫ f') (j : f' ≫ f ≅ 𝟙 Y.dual.pair.left) :
    Y.IsCompatible X f' :=
  hf.of_inverse i j

/-- A 1-cell that is compatible with the trivialisations of two Calabi–Yau objects is an
equivalence, so the compatible 1-cells are the 1-morphisms of Calabi–Yau objects. -/
theorem isEquivalence_of_isCompatible {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (h : X.IsCompatible Y f) :
    Bicategory.IsEquivalence f :=
  h.1

end General

/-! ### Relations between sets with at most one element -/

section Relations

open SubsingletonRel

attribute [local instance] rel

/-- The empty set is not the object of a Calabi–Yau object, although it has a dual whose
evaluation has a right adjoint and its Serre automorphism is isomorphic to the identity: it is
not fully dualizable. -/
theorem not_exists_calabiYauObject_empty :
    ¬ ∃ X : relSym.CalabiYauObject, X.dual.pair.left = (0 : ZMod 2) := by
  rintro ⟨X, h⟩
  exact not_isFullyDualizableObject_empty (h ▸ X.fullyDualizable)

/-- The Calabi–Yau object of the point. -/
def pointCY : relSym.CalabiYauObject :=
  ⟨pointDual, isFullyDualizableObject_point,
    isoOf (a := (1 : ZMod 2)) (b := (1 : ZMod 2)) (f := lab pointDual.serre) (g := (1 : ZMod 2))
      (by decide)⟩

/-- The empty relation on the point is not compatible with the trivialisation of the point:
there is no transport of the duality data along it, since the evaluation of the point is not
empty. -/
theorem not_isCompatible_empty_relation : ¬ pointCY.IsCompatible pointCY (0 : ZMod 2) := by
  rintro ⟨hf, -⟩
  obtain ⟨T⟩ :=
    AdjointDualPair.nonempty_transportAlong (D := pointCY.dual) (D' := pointCY.dual) hf
  have h : (0 : ZMod 2) * lab T.right * (1 * 1) * 1 = 1 := T.evIso.hom.down rfl rfl rfl
  rw [zero_mul, zero_mul, zero_mul] at h
  exact zero_ne_one h

end Relations

/-! ### Sign lines -/

section SignLines

open SignLine

/-- With the Koszul symmetry the object of a Calabi–Yau object is an even line: its Serre
automorphism, the sign of its parity, is joined to the identity by a 2-cell. -/
theorem bar_obj_eq_zero (X : koszulLines.CalabiYauObject) : bar X.dual.pair.left.as = 0 :=
  (sgn_serre_koszul X.dual).symm.trans (sgn_eq_of_hom₂ X.triv.hom)

/-- The odd line `1` is fully dualizable, and it is not the object of a Calabi–Yau object. -/
theorem not_exists_calabiYauObject_one :
    koszulLines.monoidal.IsFullyDualizableObject ⟨1⟩ ∧
      ¬ ∃ X : koszulLines.CalabiYauObject, X.dual.pair.left = ⟨1⟩ := by
  refine ⟨isFullyDualizableObject _, ?_⟩
  rintro ⟨X, h⟩
  have h₁ := bar_obj_eq_zero X
  rw [h] at h₁
  revert h₁
  decide

/-- The Calabi–Yau object of an even line, with evaluation of sign `s`. -/
def evenLine (a : SignLine) (h : bar a = 0) (s : ZMod 2) : koszulLines.CalabiYauObject where
  dual := lineDual a s
  fullyDualizable := isFullyDualizableObject _
  triv := eqToIso (hom₁_ext ((sgn_serre_koszul _).trans h))

/-- A sign line is the object of a Calabi–Yau object exactly when it is even. -/
theorem exists_calabiYauObject_iff (a : SignLine) :
    (∃ X : koszulLines.CalabiYauObject, X.dual.pair.left = ⟨a⟩) ↔ bar a = 0 := by
  constructor
  · rintro ⟨X, h⟩
    have h₁ := bar_obj_eq_zero X
    rw [h] at h₁
    exact h₁
  · intro h
    exact ⟨evenLine a h 0, rfl⟩

/-- A Calabi–Yau object of the sign lines has one trivialisation only. -/
theorem triv_eq (X : koszulLines.CalabiYauObject) (e : X.dual.serre ≅ 𝟙 X.dual.pair.left) :
    X.triv = e :=
  Iso.ext (Subsingleton.elim _ _)

/-- Without signs every line is the object of a Calabi–Yau object, the odd line `1` too. -/
theorem exists_calabiYauObject_plain (a : SignLine) :
    ∃ X : plainLines.CalabiYauObject, X.dual.pair.left = ⟨a⟩ := by
  let D : plainLines.AdjointDualPair :=
    ⟨dualPair a 0, ⟨⟨show (0 : SignLine) = a + -a by ring, 0⟩⟩, adjOfSgn _ _ rfl⟩
  exact ⟨⟨D, isFullyDualizableObject _, eqToIso (serre_plain D)⟩, rfl⟩

/-- Between Calabi–Yau objects of the sign lines every 1-cell is an equivalence, and it is
compatible with the trivialisations. -/
theorem isCompatible_koszul (X Y : koszulLines.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) :
    Bicategory.IsEquivalence f ∧ X.IsCompatible Y f := by
  have hf : sgn f + sgn (rev f) = 0 := by
    rw [sgn_rev]
    generalize sgn f = z
    revert z; decide
  have he : Bicategory.IsEquivalence f :=
    ⟨rev f, ⟨eqToIso (hom₁_ext (by rw [sgn_comp, sgn_id, hf]))⟩,
      ⟨eqToIso (hom₁_ext (by rw [sgn_comp, sgn_id, add_comm, hf]))⟩⟩
  exact ⟨he, he, Subsingleton.elim _ _⟩

end SignLines

/-! ### The integer model -/

section Integers

open IntegerModel

/-- The Calabi–Yau object of the integer model on the object `a`: the dual pair
`dualPair a e α β`, the adjunction of the evaluation whose unit has the value `n`, and the
trivialisation of the Serre automorphism of value `t`. -/
def intCY (a e α β n t : ℤ) : intSym.{0}.CalabiYauObject where
  dual := intDual a e α β n
  fullyDualizable := isFullyDualizableObject _
  triv := isoOfInt (deg_serre_int _).2 t

/-- The transport of the duality data of `intCY a e α β n t` to those of
`intCY a e' α' β' n' t'` along the 1-cell of degree `d` whose comparison of the evaluations has
the value `w`: the 1-cell between the duals has the degree `e - e' - d` and the comparison of
the right adjoints has the value `n' - n - w`. -/
def intTransport (a e α β n t e' α' β' n' t' d w : ℤ) :
    (intCY a e α β n t).dual.TransportAlong (intCY a e' α' β' n' t').dual (oneCell ⟨a⟩ d) :=
  ⟨oneCell ⟨-a⟩ (e - e' - d), isoOfInt (show e = (d + (e - e' - d)) + e' by ring) w,
    isoOfInt (show -e + (d + (e - e' - d)) = -e' by ring) (n' - n - w), by
      apply hom₂_ext
      rw [val_mateEquiv]
      show (n' - n - w) + 0 = n' + (-w + 0) + -n
      ring⟩

/-- Along every 1-cell of the integer model, and for every value of the comparison of the
evaluations, there is a transport of the duality data. -/
theorem exists_transport_int (a e α β n t e' α' β' n' t' d w : ℤ) :
    ∃ T : (intCY a e α β n t).dual.TransportAlong (intCY a e' α' β' n' t').dual (oneCell ⟨a⟩ d),
      val T.evIso.hom = w :=
  ⟨intTransport a e α β n t e' α' β' n' t' d w, rfl⟩

/-- In a transport of the integer model the 1-cell between the duals has the degree that the
comparison of the evaluations forces, and the comparison of the right adjoints has the value
that the mate condition forces: the value of the unit of the target minus that of the source
minus the value of the comparison of the evaluations. -/
theorem deg_right_val_evRIso {X Y : intSym.{0}.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (T : X.dual.TransportAlong Y.dual f) :
    deg T.right = deg X.dual.pair.ev - deg Y.dual.pair.ev - deg f ∧
      val T.evRIso.hom = val Y.dual.adj.unit - val X.dual.adj.unit - val T.evIso.hom := by
  have h₀ : deg X.dual.pair.ev = (deg f + deg T.right) + deg Y.dual.pair.ev :=
    GCell₂.eq T.evIso.hom
  have h₁ : val T.evRIso.hom + 0 =
      val Y.dual.adj.unit + (val T.evIso.inv + 0) + val X.dual.adj.counit := by
    have h := congrArg val T.mate
    rw [val_mateEquiv] at h
    exact h
  have h₂ := val_counit X.dual.adj
  have h₃ := val_inv T.evIso
  constructor <;> omega

/-- A comparison of the right adjoints with another value is not part of a transport: the mate
condition of `SymMonBicat.AdjointDualPair.TransportAlong` excludes it. -/
theorem not_exists_transport_val_evRIso (a e α β n t e' α' β' n' t' d w : ℤ) :
    ¬ ∃ T : (intCY a e α β n t).dual.TransportAlong (intCY a e' α' β' n' t').dual
        (oneCell ⟨a⟩ d),
      val T.evIso.hom = w ∧ val T.evRIso.hom = n' - n - w + 1 := by
  rintro ⟨T, h₁, h₂⟩
  have h := (deg_right_val_evRIso T).2
  have h₃ : val (intCY a e' α' β' n' t').dual.adj.unit = n' := rfl
  have h₄ : val (intCY a e α β n t).dual.adj.unit = n := rfl
  omega

/-- The value of the naturality 2-cell `s_f` is minus the values of the two comparison 2-cells
of the transport: both enter the pasting through their inverses. -/
theorem val_serreNaturality_eq_neg {X Y : intSym.{0}.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (T : X.dual.TransportAlong Y.dual f) :
    val T.serreNaturality.hom = -val T.evRIso.hom - val T.evIso.hom := by
  have h₃ := val_inv T.evIso
  have h₄ := val_inv T.evRIso
  unfold AdjointDualPair.TransportAlong.serreNaturality
  refine (val_sqPaste2 _ _).trans ?_
  refine (congrArg (fun z : ℤ => _ + z) ((val_sqPaste2 _ _).trans (congrArg₂ (· + ·)
    (val_tensorNat _ _) ((val_sqPaste5 _ _ _ _ _).trans (congrArg₂
      (fun x y : ℤ => _ + x + _ + y + _) (val_tensorNat _ _) (val_tensorNat _ _)))))).trans ?_
  show 0 + (((0 + 0) + (0 + val T.evRIso.inv)) +
    (0 + (0 + (0 + 0)) + 0 + ((0 + 0) + (val T.evIso.inv + 0)) + 0)) = _
  omega

/-- In the integer model the naturality 2-cell `s_f` of the Serre automorphisms has the value of
the unit of the adjunction of the source minus that of the target, whatever the transport. -/
theorem val_serreNaturality {X Y : intSym.{0}.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (T : X.dual.TransportAlong Y.dual f) :
    val T.serreNaturality.hom = val X.dual.adj.unit - val Y.dual.adj.unit := by
  have h₁ := (deg_right_val_evRIso T).2
  have h₂ := val_serreNaturality_eq_neg T
  omega

/-- The naturality 2-cell `s_f` does not depend on the transport along `f`. -/
theorem serreNaturality_eq {X Y : intSym.{0}.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (T T' : X.dual.TransportAlong Y.dual f) :
    T.serreNaturality.hom = T'.serreNaturality.hom :=
  hom₂_ext ((val_serreNaturality T).trans (val_serreNaturality T').symm)

/-- The value of `s_f` for the transports `intTransport`: the difference `n - n'` of the values
of the units of the two adjunctions, for every degree `d` of `f` and every value `w` of the
comparison of the evaluations. -/
theorem val_serreNaturality_intTransport (a e α β n t e' α' β' n' t' d w : ℤ) :
    val (intTransport a e α β n t e' α' β' n' t' d w).serreNaturality.hom = n - n' :=
  val_serreNaturality _

/-- The naturality 2-cell of the identity 1-cell between two choices of the right adjoint of the
evaluation of one dual pair is not the coherence cell `1 ≫ S ≅ S ≫ 1` when the units of the two
adjunctions differ: `s_f` depends on the chosen adjunctions. -/
theorem val_serreNaturality_ne_zero (a e α β t t' w : ℤ) :
    val (intTransport a e α β 1 t e α β 0 t' 0 w).serreNaturality.hom ≠ 0 := by
  rw [val_serreNaturality_intTransport]
  decide

/-- Along every 1-cell between the objects of two Calabi–Yau objects of the integer model
there is a transport of the duality data. -/
theorem nonempty_transport (X Y : intSym.{0}.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) : Nonempty (X.dual.TransportAlong Y.dual f) := by
  obtain ⟨D, -, -⟩ := X
  obtain ⟨D', -, -⟩ := Y
  have h₁ : D.pair.left.n + D.pair.right.n = 0 := GCell₁.eq D.pair.ev
  have h₂ : D'.pair.left.n + D'.pair.right.n = 0 := GCell₁.eq D'.pair.ev
  have h₃ : D.pair.left.n = D'.pair.left.n := GCell₁.eq f
  have h₄ : D.pair.right.n = D'.pair.right.n := by omega
  have h₅ := (deg_serre_int D).1
  have h₆ := (deg_serre_int D').1
  let g : D.pair.right ⟶ D'.pair.right := GCell₁.mk h₄ (deg D.pair.ev - deg D'.pair.ev - deg f)
  have hg : deg g = deg D.pair.ev - deg D'.pair.ev - deg f := rfl
  have h₇ : deg D.pair.ev = (deg f + deg g) + deg D'.pair.ev := by omega
  have h₈ : deg D.evR + (deg f + deg g) = deg D'.evR := by omega
  refine ⟨⟨g, isoOfInt h₇ 0, isoOfInt h₈ (val D'.adj.unit - val D.adj.unit), ?_⟩⟩
  apply hom₂_ext
  rw [val_mateEquiv]
  have h₉ := val_counit D.adj
  show (val D'.adj.unit - val D.adj.unit) + 0 = val D'.adj.unit + (-0 + 0) + val D.adj.counit
  omega

/-- Every 1-cell between the objects of two Calabi–Yau objects of the integer model is an
equivalence. -/
theorem isEquivalence (X Y : intSym.{0}.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) : Bicategory.IsEquivalence f :=
  ⟨negCell f, ⟨isoOfInt (show (0 : ℤ) = deg f + -deg f by omega) 0⟩,
    ⟨isoOfInt (show -deg f + deg f = (0 : ℤ) by omega) 0⟩⟩

/-- In the integer model the 2-cell `s_f` of a 1-cell `f` has the value of the unit of the
adjunction of the source minus that of the target. -/
theorem val_serreNaturalityIso (X Y : intSym.{0}.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) :
    val (AdjointDualPair.serreNaturalityIso X.dual Y.dual (isEquivalence X Y f)).hom =
      val X.dual.adj.unit - val Y.dual.adj.unit := by
  obtain ⟨T⟩ := nonempty_transport X Y f
  rw [← T.serreNaturality_eq_serreNaturalityIso]
  exact val_serreNaturality T

/-- In the integer model a 1-cell is compatible with the trivialisations of two Calabi–Yau
objects exactly when the value of the trivialisation plus the value of the unit of the
adjunction is the same for its source and its target. -/
theorem isCompatible_iff (X Y : intSym.{0}.CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) :
    X.IsCompatible Y f ↔
      val X.triv.hom + val X.dual.adj.unit = val Y.triv.hom + val Y.dual.adj.unit := by
  have key : ∀ T : X.dual.TransportAlong Y.dual f,
      (f ◁ Y.triv.hom ≫ (ρ_ f).hom = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom) ↔
        val X.triv.hom + val X.dual.adj.unit = val Y.triv.hom + val Y.dual.adj.unit := by
    intro T
    have h₁ := val_serreNaturality T
    constructor
    · intro h
      have h₂ : val Y.triv.hom + 0 = val T.serreNaturality.hom + (val X.triv.hom + 0) :=
        congrArg val h
      omega
    · intro h
      apply hom₂_ext
      show val Y.triv.hom + 0 = val T.serreNaturality.hom + (val X.triv.hom + 0)
      omega
  obtain ⟨T⟩ := nonempty_transport X Y f
  exact ⟨fun h => (key T).1 (h.eq_of_transport T),
    fun h => .of_transport (isEquivalence X Y f) T ((key T).2 h)⟩

/-- Between the Calabi–Yau objects `intCY`, a 1-cell is compatible with the trivialisations
exactly when `t + n` is the same for both, whatever its degree and the other data. -/
theorem isCompatible_intCY_iff (a e α β n t e' α' β' n' t' d : ℤ) :
    (intCY a e α β n t).IsCompatible (intCY a e' α' β' n' t') (oneCell ⟨a⟩ d) ↔
      t + n = t' + n' :=
  isCompatible_iff _ _ _

/-- The identity 1-cell, an equivalence, is not compatible with two different trivialisations
of one object with one choice of duality data. -/
theorem not_isCompatible_id (a e α β n : ℤ) :
    ¬ (intCY a e α β n 0).IsCompatible (intCY a e α β n 1) (𝟙 _) := by
  intro h
  have h₁ : 0 + n = 1 + n := (isCompatible_iff _ _ _).1 h
  omega

/-- A change of the adjunction of the evaluation is made up for by a change of the
trivialisation: the identity 1-cell is compatible with the trivialisation of value `0` and
that of value `1` when the units of the adjunctions have the values `1` and `0`. -/
theorem isCompatible_id_shift (a e α β : ℤ) :
    (intCY a e α β 1 0).IsCompatible (intCY a e α β 0 1) (𝟙 _) :=
  (isCompatible_iff _ _ _).2 rfl

end Integers

/-! ### 2-vector spaces of rank at most one -/

section RankOne

open RankOneTwoVect

/-- The symmetric monoidal bicategory of 2-vector spaces of rank at most one over the field
with two elements, bundled: its 1-cells are vector spaces of dimension at most one and its
2-cells are the scalars `0` and `1`. -/
def rankOneSym : SymMonBicat.{0, 0, 0} :=
  @SymMonBicat.mk Obj bicategory monoidal symmetric.toSyllepticMonoidalBicategory symmetric.symmetric

/-- The Calabi–Yau object of the 2-vector space of rank one: it is its own dual, the transpose
of its evaluation is a right adjoint of the evaluation, and its Serre automorphism is a line,
as the identity is. -/
def unitCY : rankOneSym.CalabiYauObject :=
  ⟨⟨unitPair, transpose unitPair.ev, adjunction unitPair.ev⟩,
    ⟨unitPair, rfl, hasAllAdjoints _, hasAllAdjoints _⟩, isoOfDim (by decide +kernel)⟩

/-- The Calabi–Yau object of the zero 2-vector space: it is its own dual, its evaluation, the
right adjoint of the evaluation, its Serre automorphism and its identity are zero vector
spaces. -/
def zeroCY : rankOneSym.CalabiYauObject :=
  ⟨⟨zeroPair, transpose zeroPair.ev, adjunction zeroPair.ev⟩,
    ⟨zeroPair, rfl, hasAllAdjoints _, hasAllAdjoints _⟩, isoOfDim (by decide +kernel)⟩

/-- A 1-cell from the 2-vector space of rank one to itself is compatible with the
trivialisation of its Calabi–Yau object exactly when its vector space is a line: the zero
vector space, which is not an equivalence, is not compatible. -/
theorem isCompatible_unitCY_iff (f : (⟨true⟩ : Obj) ⟶ ⟨true⟩) :
    unitCY.IsCompatible unitCY f ↔ f.dim = true := by
  have h₁ : (𝟙 (⟨true⟩ : Obj) : (⟨true⟩ : Obj) ⟶ ⟨true⟩).dim = true := by decide +kernel
  constructor
  · intro h
    have key : ∀ g : (⟨true⟩ : Obj) ⟶ ⟨true⟩, (𝟙 (⟨true⟩ : Obj) ≅ f ≫ g) → f.dim = true := by
      intro g η
      have h₂ := dim_eq_of_iso η
      rw [comp_dim, h₁] at h₂
      exact (Bool.and_eq_true_iff.1 h₂.symm).1
    obtain ⟨g, ⟨η⟩, -⟩ := isEquivalence_of_isCompatible h
    exact key g η
  · intro hf
    have h₂ : (f ≫ f).dim = true := by rw [comp_dim, hf]; rfl
    exact isCompatible_of_iso (isCompatible_id unitCY)
      ⟨f, ⟨isoOfDim (h₁.trans h₂.symm)⟩, ⟨isoOfDim (h₂.trans h₁.symm)⟩⟩
      (isoOfDim (h₁.trans hf.symm))

/-- No 1-cell from the zero 2-vector space to the 2-vector space of rank one is compatible with
the trivialisations of their Calabi–Yau objects: none is an equivalence. -/
theorem not_isCompatible_zeroCY_unitCY (f : (⟨false⟩ : Obj) ⟶ ⟨true⟩) :
    ¬ zeroCY.IsCompatible unitCY f := by
  intro h
  have key : ∀ g : (⟨true⟩ : Obj) ⟶ ⟨false⟩, (g ≫ f ≅ 𝟙 (⟨true⟩ : Obj)) → False := by
    intro g ε
    have h₁ := dim_eq_of_iso ε
    have h₂ : (𝟙 (⟨true⟩ : Obj) : (⟨true⟩ : Obj) ⟶ ⟨true⟩).dim = true := by decide +kernel
    have h₃ : f.dim = false := rfl
    rw [comp_dim, h₂, h₃, Bool.and_false] at h₁
    exact Bool.false_ne_true h₁
  obtain ⟨g, -, ⟨ε⟩⟩ := isEquivalence_of_isCompatible h
  exact key g ε

/-- Among the 2-vector spaces of rank at most one over the field with two elements a
Calabi–Yau object is determined by its duality data: two trivialisations of a Serre
automorphism differ by a unit of the field, and the only unit is `1`.  The scalar `0` is a
2-cell from the Serre automorphism of the 2-vector space of rank one to the identity, and it
is not a trivialisation. -/
theorem eq_of_dual_eq (X Y : rankOneSym.CalabiYauObject) (h : X.dual = Y.dual) : X = Y := by
  have key : ∀ {a b : Obj} {f g : a ⟶ b} (e e' : f ≅ g), e = e' :=
    fun e e' => Iso.ext (eq_of_isIso e.hom e'.hom)
  obtain ⟨D, hD, t⟩ := X
  obtain ⟨D', hD', t'⟩ := Y
  obtain rfl : D = D' := h
  obtain rfl : t = t' := key t t'
  rfl

end RankOne

end CategoryTheory.Bicategory.CalabiYauObjectSanity
