/-
Tests for interpretations of autonomous signatures and free autonomous categories.
-/
import Canon.Autonomous.Free
import Canon.CategoryTheory.Monoidal.Graphical.Signature
import Canon.Lemmas.Autonomous.NoLoop
import Canon.Lemmas.Autonomous.WordFree

/-!
# Tests for interpretations and free autonomous categories

The examples live in the word category of an autonomous signature: its objects are the lists of
strands `(A, n)`, an object variable `A` with a winding number `n`, the tensor product is
concatenation, the dual of a strand has the next winding number, and its morphisms are generated
by cups, caps and one box for each morphism variable.

* Values of object terms in the word category: `A**` is the strand `(A, 2)`, `***B` is the
  strand `(B, -3)`, and a dual reverses the order of a tensor product.
* Interpretations: a morphism variable is interpreted by a morphism from the value of its domain
  to the value of its codomain, and not the other way round. Over a signature without duals they
  are the interpretations of the language of monoidal categories.
* Comparisons: the identity functor carries an interpretation to another one with the same
  objects exactly when they agree on the morphism variables; the isomorphisms of a comparison
  are determined on the variables; interpretations have images under strong monoidal functors.
* Free categories: the word category with its strands and boxes is free; it is no longer free
  when the variable is sent to the unit object, nor over a signature with fewer variables; a
  free autonomous category over a signature is unique up to equivalence; in it object terms
  with isomorphic values have the same wires, so that a variable is isomorphic neither to
  another variable, nor to its dual or double dual, nor to the unit object.
-/

namespace Autonomous.FreeSanity

universe u u₁ v₁ u₂ v₂

open CategoryTheory MonoidalCategory

/-- The interpretation of a signature in its word category: an object variable is its strand of
winding number `0`, and a morphism variable is its box. -/
def strandInterp (S : Signature.{u}) : Interpretation S (WordCat.Obj S.wordSig) where
  obj a := WordCat.Obj.mk [(a, 0)]
  hom f := WordCat.homMk (WordCat.Word.gen (WordCat.Gen.box f : WordCat.Gen S.wordSig)
    (eval_wordObj S (S.dom f)) (eval_wordObj S (S.cod f)).symm)

/-- The signature with one object variable and no morphism variable. -/
def oneVar : Signature.{0} := ⟨PUnit, PEmpty, PEmpty.elim, PEmpty.elim⟩

/-- The signature without variables. -/
def noVar : Signature.{0} := ⟨PEmpty, PEmpty, PEmpty.elim, PEmpty.elim⟩

/-- The signature with one object variable `A` and one morphism variable from `A` to the
unit. -/
def counitSig : Signature.{0} := ⟨PUnit, PUnit, fun _ => .var PUnit.unit, fun _ => .unit⟩

/-- The signature with one object variable `A` and one morphism variable from the unit
to `A`. -/
def unitSig : Signature.{0} := ⟨PUnit, PUnit, fun _ => .unit, fun _ => .var PUnit.unit⟩

/-- The weight of a strand: `1` for an even winding number and `-1` for an odd one. -/
def parityWeight (w : PUnit.{1} × ℤ) : ℤ := if w.2 % 2 = 0 then 1 else -1

/-! ### Values of object terms -/

/-- Under the interpretation of a signature in its word category by strands and boxes, the
value of an object term is its list of wires. -/
theorem eval_word (S : Signature.{u}) (t : ObjTerm S.Obj) :
    t.eval (strandInterp S).obj = WordCat.Obj.mk t.wires :=
  eval_wordObj S t

/-- Under the interpretation by strands, the double right dual of a variable is its strand of
winding number `2`. -/
theorem eval_word_rightDual_rightDual (S : Signature.{u}) (a : S.Obj) :
    ObjTerm.eval (strandInterp S).obj (.rightDual (.rightDual (.var a))) =
      WordCat.Obj.mk [(a, 2)] :=
  eval_wordObj S _

/-- Under the interpretation by strands, the triple left dual of a variable is its strand of
winding number `-3`. -/
theorem eval_word_leftDual_leftDual_leftDual (S : Signature.{u}) (a : S.Obj) :
    ObjTerm.eval (strandInterp S).obj (.leftDual (.leftDual (.leftDual (.var a)))) =
      WordCat.Obj.mk [(a, -3)] :=
  eval_wordObj S _

/-- Under the interpretation by strands, the right dual of a tensor product of two variables
consists of the two strands of winding number `1` in the opposite order. -/
theorem eval_word_rightDual_tensor (S : Signature.{u}) (a b : S.Obj) :
    ObjTerm.eval (strandInterp S).obj (.rightDual (.tensor (.var a) (.var b))) =
      WordCat.Obj.mk [(b, 1), (a, 1)] :=
  eval_wordObj S _

/-- Under the interpretation by strands, the left dual of a tensor product of two variables
consists of the two strands of winding number `-1` in the opposite order. -/
theorem eval_word_leftDual_tensor (S : Signature.{u}) (a b : S.Obj) :
    ObjTerm.eval (strandInterp S).obj (.leftDual (.tensor (.var a) (.var b))) =
      WordCat.Obj.mk [(b, -1), (a, -1)] :=
  eval_wordObj S _

/-! ### Interpretations -/

/-- A morphism variable from `A` to the unit is interpreted by a morphism from the value of `A`
to the unit object: in the word category with one box from the strand `(A, 0)` to the empty
list, there is an interpretation sending `A` to this strand. -/
theorem exists_interpretation_counitSig :
    ∃ i : Interpretation counitSig (WordCat.Obj counitSig.wordSig),
      i.obj PUnit.unit = WordCat.Obj.mk [(PUnit.unit, 0)] :=
  ⟨strandInterp counitSig, rfl⟩

/-- A morphism variable from the unit to `A` cannot be interpreted in the word category with one
box from the strand `(A, 0)` to the empty list, with `A` sent to this strand: there is no
morphism from the empty list to this strand. -/
theorem not_exists_interpretation_unitSig :
    ¬ ∃ i : Interpretation unitSig (WordCat.Obj counitSig.wordSig),
      i.obj PUnit.unit = WordCat.Obj.mk [(PUnit.unit, 0)] := by
  rintro ⟨i, hi⟩
  have h := WordCat.weight_le_of_hom (S := counitSig.wordSig) parityWeight
    (fun x => by
      change (if x.2 % 2 = 0 then (1 : ℤ) else -1) + (if (x.2 + 1) % 2 = 0 then 1 else -1) = 0
      split_ifs <;> omega)
    (fun _ => by
      change WordCat.weight (S := counitSig.wordSig) parityWeight [] ≤
        WordCat.weight (S := counitSig.wordSig) parityWeight [(PUnit.unit, 0)]
      decide) (i.hom PUnit.unit)
  change WordCat.weight (S := counitSig.wordSig) parityWeight (i.obj PUnit.unit).as ≤ 0 at h
  rw [hi] at h
  exact absurd h (by decide)

/-- A word of the language of monoidal categories, as an object term without duals. -/
def ofWord {V : Type u} : FreeMonoidalCategory V → ObjTerm V
  | .of v => .var v
  | .unit => .unit
  | .tensor P Q => .tensor (ofWord P) (ofWord Q)

/-- A monoidal signature, as an autonomous signature without duals. -/
def ofMonoidal (S : MonoidalSignature.{u}) : Signature.{u} :=
  ⟨S.Obj, S.Hom, fun f => ofWord (S.dom f), fun f => ofWord (S.cod f)⟩

/-- The value of a word is its value as an object term. -/
theorem eval_ofWord {V : Type u} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] (o : V → C) (P : FreeMonoidalCategory V) :
    (ofWord P).eval o = FreeMonoidalCategory.projectObj o P := by
  induction P with
  | of v => rfl
  | unit => rfl
  | tensor P Q hP hQ => exact congrArg₂ (· ⊗ ·) hP hQ

/-- The interpretations of a monoidal signature in an autonomous category, in the sense of the
language of monoidal categories, are the interpretations of the same signature as an autonomous
signature. -/
def interpretationEquiv (S : MonoidalSignature.{u}) (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [RigidCategory C] :
    Interpretation (ofMonoidal S) C ≃ S.Interpretation C where
  toFun i := ⟨i.obj, fun f => (eqToIso (eval_ofWord i.obj (S.dom f))).homCongr
    (eqToIso (eval_ofWord i.obj (S.cod f))) (i.hom f)⟩
  invFun i := ⟨i.obj, fun f => ((eqToIso (eval_ofWord i.obj (S.dom f))).homCongr
    (eqToIso (eval_ofWord i.obj (S.cod f)))).symm (i.hom f)⟩
  left_inv i := congrArg (Interpretation.mk i.obj) (funext fun _ => Equiv.symm_apply_apply _ _)
  right_inv i := congrArg (MonoidalSignature.Interpretation.mk i.obj)
    (funext fun _ => Equiv.apply_symm_apply _ _)

/-! ### Comparisons -/

/-- The identity functor, with identity isomorphisms, carries an interpretation to another one
with the same objects exactly when the two agree on the morphism variables. -/
theorem isComparison_id_iff {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] (S : Signature.{u}) (o : S.Obj → C)
    (h h' : ∀ f : S.Mor, (S.dom f).eval o ⟶ (S.cod f).eval o) :
    Interpretation.IsComparison (⟨o, h⟩ : Interpretation S C) (𝟭 C) ⟨o, h'⟩
      (fun t => Iso.refl (t.eval o)) ↔ h = h' := by
  constructor
  · rintro ⟨-, -, -, -, h5⟩
    funext f
    simpa using h5 f
  · rintro rfl
    refine ⟨?_, fun s t => ?_, fun t => ?_, fun t => ?_, fun f => ?_⟩
    · ext
      simp
      rfl
    · ext
      simp
      rfl
    · simp
      exact (Category.comp_id _).symm
    · simp
      exact (Category.comp_id _).symm
    · simp

/-- The isomorphisms of a comparison are determined by their values at the variables. -/
theorem isComparison_eq_of_var {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]
    (S : Signature.{u}) (i : Interpretation S C) (F : C ⥤ D) [F.Monoidal]
    (j : Interpretation S D) (φ ψ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj)
    (hφ : i.IsComparison F j φ) (hψ : i.IsComparison F j ψ)
    (h : ∀ a, φ (.var a) = ψ (.var a)) : φ = ψ := by
  funext t
  rw [((i.isComparison_iff F j φ).mp hφ).1 t, ((i.isComparison_iff F j ψ).mp hψ).1 t]
  exact congrArg (fun e => compIso F e t) (funext h)

/-- The image of an interpretation under a strong monoidal functor: there is an interpretation
in the target with the images of the objects, to which the functor carries the given one. -/
theorem exists_isComparison_map {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]
    (S : Signature.{u}) (i : Interpretation S C) (F : C ⥤ D) [F.Monoidal] :
    ∃ (j : Interpretation S D) (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj),
      (∀ a, j.obj a = F.obj (i.obj a)) ∧ i.IsComparison F j φ := by
  refine ⟨⟨fun a => F.obj (i.obj a), fun f =>
      (compIso F (fun a => Iso.refl (F.obj (i.obj a))) (S.dom f)).inv ≫ F.map (i.hom f) ≫
        (compIso F (fun a => Iso.refl (F.obj (i.obj a))) (S.cod f)).hom⟩,
    compIso F (fun a => Iso.refl (F.obj (i.obj a))), fun a => rfl, ?_⟩
  refine (i.isComparison_iff F _ _).mpr ⟨fun t => rfl, fun f => ?_⟩
  simp

/-! ### Free autonomous categories -/

/-- The word category of an autonomous signature, with the variables sent to their strands of
winding number `0` and the morphism variables to their boxes, is free over the signature. -/
theorem isFree_strandInterp (S : Signature.{u}) :
    IsFree.{u, u, u, u₂, v₂} (strandInterp S) :=
  isFree_wordInterp S

/-- The word category on the strands of one variable is not free over that variable when the
variable is sent to the unit object: no strong monoidal functor carries the unit object to a
strand. -/
theorem not_isFree_unit :
    ¬ IsFree.{0, 0, 0, 0, 0}
      (⟨fun _ => 𝟙_ (WordCat.Obj oneVar.wordSig), fun f => f.elim⟩ :
        Interpretation oneVar (WordCat.Obj oneVar.wordSig)) := by
  intro h
  obtain ⟨⟨F, hF, φ, -⟩, -⟩ := h (WordCat.Obj oneVar.wordSig) (strandInterp oneVar)
  have e : 𝟙_ (WordCat.Obj oneVar.wordSig) ≅ WordCat.Obj.mk [(PUnit.unit, 0)] :=
    Functor.Monoidal.εIso F ≪≫ φ (.var PUnit.unit)
  have hB : IsEmpty oneVar.wordSig.Box := inferInstanceAs (IsEmpty PEmpty)
  exact absurd (WordCat.length_mod_two_of_hom e.hom) (by decide)

/-- Over the signature without variables, the word category on the strands of one variable is
not free: the identity functor and a strong monoidal functor sending every strand to the unit
object both carry the empty interpretation to itself, and they are not isomorphic. -/
theorem not_isFree_noVar :
    ¬ IsFree.{0, 0, 0, 0, 0}
      (⟨fun a => a.elim, fun f => f.elim⟩ :
        Interpretation noVar (WordCat.Obj oneVar.wordSig)) := by
  intro h
  obtain ⟨-, huniq⟩ := h (WordCat.Obj oneVar.wordSig) ⟨fun a => a.elim, fun f => f.elim⟩
  let V : WordCat.Valuation oneVar.wordSig (WordCat.Obj oneVar.wordSig) :=
    ⟨fun _ => 𝟙_ _, fun _ => exactPairingUnit, fun b => b.elim⟩
  obtain ⟨θ, -, -⟩ := huniq (𝟭 _) V.functor
    (compIso (𝟭 _) (fun a => a.elim)) (compIso V.functor (fun a => a.elim))
    ((Interpretation.isComparison_iff _ _ _ _).mpr ⟨fun t =>
      congrArg (fun e => compIso (𝟭 _) e t) (funext fun a => a.elim), fun f => f.elim⟩)
    ((Interpretation.isComparison_iff _ _ _ _).mpr ⟨fun t =>
      congrArg (fun e => compIso V.functor e t) (funext fun a => a.elim), fun f => f.elim⟩)
  have hB : IsEmpty oneVar.wordSig.Box := inferInstanceAs (IsEmpty PEmpty)
  have e : (WordCat.Obj.mk [(PUnit.unit, 0)] : WordCat.Obj oneVar.wordSig) ≅
      𝟙_ (WordCat.Obj oneVar.wordSig) :=
    θ.app (WordCat.Obj.mk [(PUnit.unit, 0)])
  exact absurd (WordCat.length_mod_two_of_hom e.hom) (by decide)

/-- A free autonomous category over a signature is unique up to equivalence: a strong monoidal
functor that carries a free interpretation of the signature to another free interpretation, in
a category of the same size, is an equivalence of categories. -/
theorem isEquivalence_of_isFree {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [RigidCategory D]
    (S : Signature.{u}) (i : Interpretation S C) (j : Interpretation S D)
    (hi : IsFree.{u, u₁, v₁, u₁, v₁} i) (hj : IsFree.{u, u₁, v₁, u₁, v₁} j)
    (F : C ⥤ D) [F.Monoidal] (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj)
    (hF : i.IsComparison F j φ) : F.IsEquivalence := by
  obtain ⟨G, _, ψ, hG⟩ := (hj C i).1
  obtain ⟨η, -, -⟩ := (hi C i).2 (𝟭 C) (F ⋙ G) _ _
    ((isComparison_id_iff S i.obj i.hom i.hom).2 rfl) (hF.comp hG)
  obtain ⟨ε, -, -⟩ := (hj D j).2 (G ⋙ F) (𝟭 D) _ _ (hG.comp hF)
    ((isComparison_id_iff S j.obj j.hom j.hom).2 rfl)
  exact (CategoryTheory.Equivalence.mk F G η ε).isEquivalence_functor

/-- Every free autonomous category over a signature, with objects and morphisms in the universe
of the signature, is equivalent to the word category of the signature. -/
theorem nonempty_equivalence_of_isFree {C : Type u} [Category.{u} C] [MonoidalCategory C]
    [RigidCategory C] (S : Signature.{u}) (i : Interpretation S C)
    (hi : IsFree.{u, u, u, u, u} i) : Nonempty (WordCat.Obj S.wordSig ≌ C) := by
  obtain ⟨F, _, φ, hF⟩ := (isFree_strandInterp.{u, u, u} S C i).1
  have := isEquivalence_of_isFree S (strandInterp S) i (isFree_strandInterp S) hi F φ hF
  exact ⟨F.asEquivalence⟩

/-- In a free autonomous category the wires of an object term are determined by the
isomorphism class of its value: object terms with isomorphic values have the same wires. -/
theorem wires_eq_of_iso_of_isFree {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] (S : Signature.{u}) (i : Interpretation S C)
    (hi : IsFree.{u, u₁, v₁, u, u} i) (s t : ObjTerm S.Obj)
    (e : s.eval i.obj ≅ t.eval i.obj) : s.wires = t.wires := by
  obtain ⟨F, _, φ, -⟩ := (hi (WordCat.Obj S.wordSig) (strandInterp S)).1
  have hd : ∀ y : S.wordSig.Label, S.wordSig.dual (S.wordSig.dual y) ≠ y := by
    intro y hy
    have h2 : y.2 + 1 + 1 = y.2 := congrArg Prod.snd hy
    omega
  let e' : s.eval (strandInterp S).obj ≅ t.eval (strandInterp S).obj :=
    (φ s).symm ≪≫ F.mapIso e ≪≫ φ t
  obtain ⟨h, -⟩ := WordCat.eq_eqToHom_of_comp_eq_id hd e'.hom e'.inv e'.hom_inv_id e'.inv_hom_id
  rw [eval_word, eval_word] at h
  exact congrArg WordCat.Obj.as h

/-- In a free autonomous category different object variables have non-isomorphic values. -/
theorem eq_of_iso_of_isFree {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] (S : Signature.{u}) (i : Interpretation S C)
    (hi : IsFree.{u, u₁, v₁, u, u} i) {a b : S.Obj} (e : i.obj a ≅ i.obj b) : a = b := by
  have h := wires_eq_of_iso_of_isFree S i hi (.var a) (.var b) e
  simpa [ObjTerm.wires] using h

/-- In a free autonomous category the value of an object variable is isomorphic neither to its
double dual nor to its dual. -/
theorem not_iso_doubleDual_of_isFree {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] (S : Signature.{u}) (i : Interpretation S C)
    (hi : IsFree.{u, u₁, v₁, u, u} i) (a : S.Obj) :
    IsEmpty (i.obj a ≅ (((i.obj a)ᘁ : C)ᘁ : C)) ∧ IsEmpty (i.obj a ≅ ((i.obj a)ᘁ : C)) := by
  refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · have h := wires_eq_of_iso_of_isFree S i hi (.var a) (.rightDual (.rightDual (.var a))) e
    simp [ObjTerm.wires] at h
  · have h := wires_eq_of_iso_of_isFree S i hi (.var a) (.rightDual (.var a)) e
    simp [ObjTerm.wires] at h

/-- In a free autonomous category the value of an object variable is not isomorphic to the
unit object. -/
theorem not_iso_unit_of_isFree {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] (S : Signature.{u}) (i : Interpretation S C)
    (hi : IsFree.{u, u₁, v₁, u, u} i) (a : S.Obj) : IsEmpty (i.obj a ≅ 𝟙_ C) := by
  refine ⟨fun e => ?_⟩
  have h := wires_eq_of_iso_of_isFree S i hi (.var a) .unit e
  simp [ObjTerm.wires] at h

end Autonomous.FreeSanity
