import Canon.Algebra.Homology.BoundedHomotopyCategory
import Canon.Algebra.Homology.HomotopyCategory.Additive
import Canon.BarNatan.FormalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice

/-!
# Tests for `BoundedHomotopyCategory`

The objects of `K(S)` are the bounded cochain complexes over `S`, one for one: `ofComplex`
makes an object from a bounded complex, and every object arises from a unique complex, whose
objects vanish outside a finite range of degrees.  The morphisms are the classes `classOf` of
the chain maps; two chain maps `f`, `g` have the same class exactly when there are morphisms
`h i` from degree `i` to degree `i - 1` with `f i - g i = h (i + 1) ∘ d + d ∘ h i`, the classes
add, compose and contain the identities as chain maps do, and two bounded complexes are
isomorphic in `K(S)` exactly when they are homotopy equivalent.

Values: for objects `A`, `B` of `S` placed in one degree `n`, the morphisms of `K(S)` between
them are the morphisms from `A` to `B` of `S`, and there is only the zero morphism when `A` and
`B` are placed in different degrees.  The complex `A → A` with the identity as differential is
isomorphic to zero in `K(S)`.

Over the abelian groups: `ℤ` in one degree is not isomorphic to zero in `K(S)`, the complex
`ℤ → ℤ` with the identity as differential is not a zero complex although its identity has the
class zero, and the complexes with `ℤ` in every degree, in every degree `≥ 0` or in every degree
`≤ 0` are not objects of `K(S)`.

Links: every object of `K(S)` lies in Mathlib's class `HomotopyCategory.plus` of complexes
bounded below, which is strictly larger; the objects of `K(S)` are those of the library's class
`HomotopyCategory.bounded`, and `K(S)` is equivalent to the library's
`HomotopyCategory.Bounded S` over Mathlib's homotopy category; the complexes of the objects of
`K(S)` are those of finite length in the sense of `BarNatan.finiteLength`, and `K(S)` is
equivalent to the category `BarNatan.KomH S` of formal complexes modulo homotopy.
-/

namespace BoundedHomotopyCategory

universe v u

open CategoryTheory Limits

section Laws

variable {S : Type u} [Category.{v} S] [Preadditive S]

/-- The object of `K(S)` given by a bounded cochain complex over `S`. -/
def ofComplex (M : CochainComplex S ℤ) (hM : M.IsBounded) : BoundedHomotopyCategory S :=
  ⟨(HomotopyCategory.quotient S (ComplexShape.up ℤ)).obj M, hM⟩

/-- The class in `K(S)` of a chain map between bounded cochain complexes. -/
def classOf {M N : CochainComplex S ℤ} (hM : M.IsBounded) (hN : N.IsBounded) (f : M ⟶ N) :
    ofComplex M hM ⟶ ofComplex N hN :=
  ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map f)

/-- The objects are exactly the bounded complexes: every object of `K(S)` is given by a
bounded complex. -/
theorem exists_ofComplex_eq (X : BoundedHomotopyCategory S) :
    ∃ (M : CochainComplex S ℤ) (hM : M.IsBounded), ofComplex M hM = X :=
  ⟨X.obj.as, X.property, rfl⟩

/-- Different bounded complexes give different objects of `K(S)`, even when they are homotopy
equivalent. -/
theorem ofComplex_injective {M N : CochainComplex S ℤ} (hM : M.IsBounded) (hN : N.IsBounded)
    (h : ofComplex M hM = ofComplex N hN) : M = N :=
  congrArg (fun X : BoundedHomotopyCategory S => X.obj.as) h

/-- The objects of the complex of an object of `K(S)` are zero objects outside a finite range
of degrees. -/
theorem exists_forall_isZero (X : BoundedHomotopyCategory S) :
    ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → IsZero (X.obj.as.X i) := by
  have hX : {i : ℤ | ¬ IsZero (X.obj.as.X i)}.Finite := X.property
  obtain ⟨a, ha⟩ := Set.Finite.bddBelow hX
  obtain ⟨b, hb⟩ := Set.Finite.bddAbove hX
  refine ⟨a, b, fun i hi => by_contra fun h => ?_⟩
  have h1 : a ≤ i := ha h
  have h2 : i ≤ b := hb h
  omega

/-- A complex whose objects are zero objects outside a finite range of degrees is the complex
of an object of `K(S)`. -/
theorem exists_obj_as_eq (M : CochainComplex S ℤ) (a b : ℤ)
    (h : ∀ i : ℤ, i < a ∨ b < i → IsZero (M.X i)) :
    ∃ X : BoundedHomotopyCategory S, X.obj.as = M := by
  have hM : M.IsBounded := (Set.finite_Icc a b).subset fun i hi => by
    by_contra hi'
    simp only [Set.mem_Icc, not_and_or, not_le] at hi'
    exact hi (h i hi')
  exact ⟨ofComplex M hM, rfl⟩

/-- Every morphism of `K(S)` between two bounded complexes is the class of a chain map. -/
theorem classOf_surjective {M N : CochainComplex S ℤ} (hM : M.IsBounded) (hN : N.IsBounded) :
    Function.Surjective (classOf hM hN) := fun φ => by
  obtain ⟨f, hf⟩ := (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map_surjective φ.hom
  exact ⟨f, ObjectProperty.hom_ext _ hf⟩

/-- Two chain maps `f`, `g` have the same class in `K(S)` exactly when their difference is
null-homotopic: there are morphisms `h i (i - 1)` lowering the degree by one such that
`f i - g i` is the differential followed by `h (i + 1) i` plus `h i (i - 1)` followed by the
differential. -/
theorem classOf_eq_iff {M N : CochainComplex S ℤ} (hM : M.IsBounded) (hN : N.IsBounded)
    (f g : M ⟶ N) :
    classOf hM hN f = classOf hM hN g ↔
      ∃ h : ∀ i j : ℤ, M.X i ⟶ N.X j, ∀ i : ℤ,
        f.f i - g.f i = M.d i (i + 1) ≫ h (i + 1) i + h i (i - 1) ≫ N.d (i - 1) i := by
  constructor
  · intro hfg
    have hq : (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map f =
        (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map g :=
      congrArg (fun φ : ofComplex M hM ⟶ ofComplex N hN => φ.hom) hfg
    have H := HomotopyCategory.homotopyOfEq f g hq
    refine ⟨H.hom, fun i => ?_⟩
    have h1 := H.comm i
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)] at h1
    rw [h1]
    abel
  · rintro ⟨h, hh⟩
    refine ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy f g
      { hom := fun i j => if j + 1 = i then h i j else 0
        zero := fun i j hij => if_neg fun h' => hij (by simpa using h')
        comm := fun i => ?_ })
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    have h1 := hh i
    rw [if_pos rfl, if_pos (by omega), ← h1]
    abel

/-- A chain map has the class zero in `K(S)` exactly when it is null-homotopic. -/
theorem classOf_eq_zero_iff {M N : CochainComplex S ℤ} (hM : M.IsBounded) (hN : N.IsBounded)
    (f : M ⟶ N) :
    classOf hM hN f = 0 ↔
      ∃ h : ∀ i j : ℤ, M.X i ⟶ N.X j, ∀ i : ℤ,
        f.f i = M.d i (i + 1) ≫ h (i + 1) i + h i (i - 1) ≫ N.d (i - 1) i := by
  have h0 : classOf hM hN (0 : M ⟶ N) = 0 :=
    ObjectProperty.hom_ext _
      (Functor.map_zero (HomotopyCategory.quotient S (ComplexShape.up ℤ)) M N)
  rw [← h0, classOf_eq_iff]
  simp

/-- The identity of a bounded complex in `K(S)` is the class of the identity chain map. -/
theorem classOf_id {M : CochainComplex S ℤ} (hM : M.IsBounded) :
    classOf hM hM (𝟙 M) = 𝟙 (ofComplex M hM) :=
  ObjectProperty.hom_ext _
    (CategoryTheory.Functor.map_id (HomotopyCategory.quotient S (ComplexShape.up ℤ)) M)

/-- Composition in `K(S)` is induced by the composition of chain maps. -/
theorem classOf_comp {L M N : CochainComplex S ℤ} (hL : L.IsBounded) (hM : M.IsBounded)
    (hN : N.IsBounded) (f : L ⟶ M) (g : M ⟶ N) :
    classOf hL hN (f ≫ g) = classOf hL hM f ≫ classOf hM hN g :=
  ObjectProperty.hom_ext _
    (Functor.map_comp (HomotopyCategory.quotient S (ComplexShape.up ℤ)) f g)

/-- The morphisms of `K(S)` between two bounded complexes form the quotient group of the group
of chain maps: the class of a sum is the sum of the classes. -/
theorem classOf_add {M N : CochainComplex S ℤ} (hM : M.IsBounded) (hN : N.IsBounded)
    (f g : M ⟶ N) : classOf hM hN (f + g) = classOf hM hN f + classOf hM hN g :=
  ObjectProperty.hom_ext _
    (Functor.map_add (F := HomotopyCategory.quotient S (ComplexShape.up ℤ)) (f := f) (g := g))

/-- Two bounded complexes are isomorphic in `K(S)` exactly when they are homotopy equivalent. -/
theorem nonempty_iso_ofComplex_iff {M N : CochainComplex S ℤ} (hM : M.IsBounded)
    (hN : N.IsBounded) :
    Nonempty (ofComplex M hM ≅ ofComplex N hN) ↔ Nonempty (HomotopyEquiv M N) :=
  ⟨fun ⟨e⟩ => ⟨HomotopyCategory.homotopyEquivOfIso
      ((ObjectProperty.ι _).mapIso e)⟩,
    fun ⟨e⟩ => ⟨ObjectProperty.isoMk _ (HomotopyCategory.isoOfHomotopyEquiv e)⟩⟩

end Laws

section Values

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S]

/-- An object of `S` placed in a single degree, with zero objects elsewhere, is a bounded
complex. -/
theorem isBounded_single (A : S) (n : ℤ) :
    ((HomologicalComplex.single S (ComplexShape.up ℤ) n).obj A).IsBounded :=
  (Set.finite_singleton n).subset fun i hi => by
    by_contra h
    exact hi (HomologicalComplex.isZero_single_obj_X _ n A i h)

/-- For objects `A` and `B` of `S` placed in the same degree, the morphisms of `K(S)` between
the two complexes are the morphisms from `A` to `B` of `S`: every morphism of `K(S)` is the
class of the chain map given by exactly one morphism of `S`. -/
theorem classOf_single_map_bijective (A B : S) (n : ℤ) :
    Function.Bijective fun f : A ⟶ B =>
      classOf (isBounded_single A n) (isBounded_single B n)
        ((HomologicalComplex.single S (ComplexShape.up ℤ) n).map f) := by
  constructor
  · intro f g hfg
    obtain ⟨h, hh⟩ := (classOf_eq_iff _ _ _ _).1 hfg
    have h1 := hh n
    simp only [HomologicalComplex.single_obj_d, zero_comp, comp_zero, add_zero] at h1
    have h2 := sub_eq_zero.1 h1
    rw [HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self] at h2
    simpa using h2
  · intro φ
    obtain ⟨f, rfl⟩ := classOf_surjective _ _ φ
    obtain ⟨g, rfl⟩ := (HomologicalComplex.single S (ComplexShape.up ℤ) n).map_surjective f
    exact ⟨g, rfl⟩

/-- For objects `A` and `B` of `S` placed in different degrees, the zero morphism is the only
morphism of `K(S)` between the two complexes. -/
theorem eq_zero_of_single_ne (A B : S) {m n : ℤ} (hmn : m ≠ n)
    (φ : ofComplex _ (isBounded_single A m) ⟶ ofComplex _ (isBounded_single B n)) : φ = 0 := by
  obtain ⟨f, rfl⟩ := classOf_surjective _ _ φ
  have hf : f = 0 := HomologicalComplex.from_single_hom_ext
    ((HomologicalComplex.isZero_single_obj_X _ n B m hmn).eq_of_tgt _ _)
  rw [hf, classOf_eq_zero_iff]
  exact ⟨fun _ _ => 0, fun i => by simp⟩

/-- An object of `S` placed in a single degree is isomorphic to zero in `K(S)` only if it is
a zero object of `S`. -/
theorem isZero_ofComplex_single_iff (A : S) (n : ℤ) :
    IsZero (ofComplex _ (isBounded_single A n)) ↔ IsZero A := by
  constructor
  · intro hZ
    rw [IsZero.iff_id_eq_zero]
    exact (classOf_single_map_bijective A A n).1 (hZ.eq_of_src _ _)
  · intro hA
    rw [IsZero.iff_id_eq_zero, ← classOf_id,
      ← CategoryTheory.Functor.map_id, (IsZero.iff_id_eq_zero A).1 hA, Functor.map_zero,
      classOf_eq_zero_iff]
    exact ⟨fun _ _ => 0, fun i => by simp⟩

/-- The complex with `A` in the degrees `0` and `1`, the identity of `A` as the differential
between them, and zero objects in all other degrees. -/
noncomputable def idComplex (A : S) : CochainComplex S ℤ :=
  HomologicalComplex.double (𝟙 A) (show (ComplexShape.up ℤ).Rel 0 1 by simp)

/-- The complex `A → A` is bounded. -/
theorem isBounded_idComplex (A : S) : (idComplex A).IsBounded :=
  (Set.toFinite {0, 1}).subset fun i hi => by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hi (HomologicalComplex.isZero_double_X _ _ i h.1 h.2)

/-- The identity chain map of the complex `A → A` is null-homotopic: its class in `K(S)` is
zero. -/
theorem classOf_id_idComplex (A : S) :
    classOf (isBounded_idComplex A) (isBounded_idComplex A) (𝟙 (idComplex A)) = 0 := by
  rw [classOf_eq_zero_iff]
  unfold idComplex
  have hrel : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have h01 : (0 : ℤ) ≠ 1 := by decide
  have hd := HomologicalComplex.double_d (𝟙 A) hrel h01
  refine ⟨fun i j => if h : i = 1 ∧ j = 0 then
    eqToHom (by rw [h.1]) ≫ (HomologicalComplex.doubleXIso₁ (𝟙 A) hrel h01).hom ≫
      (HomologicalComplex.doubleXIso₀ (𝟙 A) hrel).inv ≫ eqToHom (by rw [h.2]) else 0,
    fun i => ?_⟩
  by_cases h0 : i = 0
  · subst h0
    simp [hd]
  · by_cases h1 : i = 1
    · subst h1
      simp [hd]
    · exact (HomologicalComplex.isZero_double_X _ _ i h0 h1).eq_of_src _ _

/-- The complex `A → A` is isomorphic to zero in `K(S)`. -/
theorem isZero_ofComplex_idComplex (A : S) :
    IsZero (ofComplex (idComplex A) (isBounded_idComplex A)) := by
  rw [IsZero.iff_id_eq_zero, ← classOf_id]
  exact classOf_id_idComplex A

/-- The complex `A → A` is not a zero complex unless `A` is a zero object, so `K(S)` identifies
chain maps that differ: the identity of this complex and its zero map. -/
theorem not_isZero_idComplex (A : S) (hA : ¬ IsZero A) : ¬ IsZero (idComplex A) := by
  intro hZ
  refine hA (IsZero.of_iso ?_ (HomologicalComplex.doubleXIso₀ (𝟙 A)
    (show (ComplexShape.up ℤ).Rel 0 1 by simp)).symm)
  rw [IsZero.iff_id_eq_zero]
  have h := (IsZero.iff_id_eq_zero _).1 hZ
  exact congrArg (fun f : idComplex A ⟶ idComplex A => f.f 0) h

end Values

section AbelianGroups

/-- The group `ℤ` is not a zero object of the category of abelian groups. -/
theorem not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h =>
  one_ne_zero (congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ))
    (h.eq_of_src (𝟙 _) 0))

/-- The complex with `ℤ` in degree `n` alone is not isomorphic to zero in `K(S)`, for `S` the
category of abelian groups. -/
theorem not_isZero_ofComplex_single_int (n : ℤ) :
    ¬ IsZero (ofComplex _ (isBounded_single (ModuleCat.of ℤ ℤ) n)) := fun h =>
  not_isZero_int ((isZero_ofComplex_single_iff _ n).1 h)

/-- The complex `ℤ → ℤ` with the identity as differential is isomorphic to zero in `K(S)`
without being a zero complex. -/
theorem isZero_ofComplex_idComplex_int :
    IsZero (ofComplex _ (isBounded_idComplex (ModuleCat.of ℤ ℤ))) ∧
      ¬ IsZero (idComplex (ModuleCat.of ℤ ℤ)) :=
  ⟨isZero_ofComplex_idComplex _, not_isZero_idComplex _ not_isZero_int⟩

/-- The complex of abelian groups with `ℤ` in every degree and zero differentials. -/
noncomputable def constComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0) fun _ => zero_comp

/-- The complex of abelian groups with `ℤ` in every degree `≥ 0`, the zero group in every
negative degree, and zero differentials. -/
noncomputable def upperRay : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun i => if 0 ≤ i then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit)
    (fun _ => 0) fun _ => zero_comp

/-- The complex of abelian groups with `ℤ` in every degree `≤ 0`, the zero group in every
positive degree, and zero differentials. -/
noncomputable def lowerRay : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun i => if i ≤ 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit)
    (fun _ => 0) fun _ => zero_comp

/-- The complex with `ℤ` in every degree is not the complex of an object of `K(S)`. -/
theorem obj_as_ne_constComplex (X : BoundedHomotopyCategory (ModuleCat.{0} ℤ)) :
    X.obj.as ≠ constComplex := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_forall_isZero X
  rw [h] at hab
  exact not_isZero_int (hab (b + 1) (Or.inr (by omega)))

/-- A complex that is bounded below, but not above, is not the complex of an object of
`K(S)`. -/
theorem obj_as_ne_upperRay (X : BoundedHomotopyCategory (ModuleCat.{0} ℤ)) :
    X.obj.as ≠ upperRay := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_forall_isZero X
  rw [h] at hab
  have h1 := hab (max b 0 + 1) (Or.inr (by omega))
  have h2 : upperRay.X (max b 0 + 1) = ModuleCat.of ℤ ℤ := if_pos (by omega)
  rw [h2] at h1
  exact not_isZero_int h1

/-- A complex that is bounded above, but not below, is not the complex of an object of
`K(S)`. -/
theorem obj_as_ne_lowerRay (X : BoundedHomotopyCategory (ModuleCat.{0} ℤ)) :
    X.obj.as ≠ lowerRay := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_forall_isZero X
  rw [h] at hab
  have h1 := hab (min a 0 - 1) (Or.inl (by omega))
  have h2 : lowerRay.X (min a 0 - 1) = ModuleCat.of ℤ ℤ := if_pos (by omega)
  rw [h2] at h1
  exact not_isZero_int h1

end AbelianGroups

section Conventions

/-- The differentials raise the degree: some bounded complex of abelian groups has a non-zero
differential from degree `0` to degree `1`. -/
theorem exists_d_zero_one_ne_zero :
    ∃ X : BoundedHomotopyCategory (ModuleCat.{0} ℤ), X.obj.as.d 0 1 ≠ 0 := by
  refine ⟨ofComplex _ (isBounded_idComplex (ModuleCat.of ℤ ℤ)), fun h => not_isZero_int ?_⟩
  have hrel : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have hd : (HomologicalComplex.double (𝟙 (ModuleCat.of ℤ ℤ)) hrel).d 0 1 = 0 := h
  rw [HomologicalComplex.double_d _ hrel (by decide), Category.id_comp] at hd
  rw [IsZero.iff_id_eq_zero,
    ← cancel_epi (HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) hrel).hom,
    ← cancel_mono (HomologicalComplex.doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) hrel (by decide)).inv]
  simpa using hd

/-- The degrees are all the integers: some bounded complex of abelian groups has a non-zero
object in a negative degree. -/
theorem exists_not_isZero_of_lt_zero :
    ∃ (X : BoundedHomotopyCategory (ModuleCat.{0} ℤ)) (i : _), i < 0 ∧
      ¬ IsZero (X.obj.as.X i) := by
  refine ⟨ofComplex _ (isBounded_single (ModuleCat.of ℤ ℤ) (-1)), -1, by decide, fun h => ?_⟩
  exact not_isZero_int (h.of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) (ModuleCat.of ℤ ℤ)).symm)

end Conventions

section Links

variable {S : Type u} [Category.{v} S] [Preadditive S]

/-- **Link with Mathlib.**  Every object of `K(S)` lies in Mathlib's class
`HomotopyCategory.plus` of the complexes that are bounded below, whose full subcategory is
Mathlib's `HomotopyCategory.Plus`. -/
theorem plus_obj (X : BoundedHomotopyCategory S) : HomotopyCategory.plus S X.obj := by
  obtain ⟨a, b, h⟩ := exists_forall_isZero X
  exact (HomotopyCategory.plus_quotient_obj_iff X.obj.as).2
    ⟨a, (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi => h i (Or.inl hi)⟩

/-- The complex with `ℤ` in every degree `≥ 0` lies in Mathlib's class `HomotopyCategory.plus`,
though it is not the complex of an object of `K(S)`: the condition on the objects of `K(S)` is
stronger than being bounded below. -/
theorem plus_quotient_obj_upperRay :
    HomotopyCategory.plus (ModuleCat.{0} ℤ)
        ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj upperRay) ∧
      ∀ X : BoundedHomotopyCategory (ModuleCat.{0} ℤ), X.obj.as ≠ upperRay := by
  refine ⟨(HomotopyCategory.plus_quotient_obj_iff upperRay).2
    ⟨0, (CochainComplex.isStrictlyGE_iff _ 0).2 fun i hi => ?_⟩, obj_as_ne_upperRay⟩
  have h2 : upperRay.X i = ModuleCat.of ℤ PUnit := if_neg (by omega)
  rw [h2]
  exact ModuleCat.isZero_of_subsingleton _

/-- **Link with the library's `HomotopyCategory.bounded`.**  An object of Mathlib's homotopy
category lies in the class `HomotopyCategory.bounded` exactly when it is the underlying object
of an object of `K(S)`. -/
theorem bounded_iff_exists_obj_eq (M : HomotopyCategory S (ComplexShape.up ℤ)) :
    HomotopyCategory.bounded S M ↔ ∃ X : BoundedHomotopyCategory S, X.obj = M := by
  constructor
  · rintro ⟨a, b, ha, hb⟩
    obtain ⟨X, hX⟩ := exists_obj_as_eq M.as a (b := b) fun i hi => hi.elim
      (fun h => (CochainComplex.isStrictlyGE_iff _ a).1 ha i h)
      (fun h => (CochainComplex.isStrictlyLE_iff _ b).1 hb i h)
    exact ⟨X, congrArg (CategoryTheory.Quotient.mk (r := _)) hX⟩
  · rintro ⟨X, rfl⟩
    obtain ⟨a, b, h⟩ := exists_forall_isZero X
    exact ⟨a, b, (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi => h i (Or.inl hi),
      (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi => h i (Or.inr hi)⟩

/-- **Link with the library's `HomotopyCategory.Bounded`.**  The category `K(S)` is equivalent
to the library's `HomotopyCategory.Bounded S`, by a functor that commutes with the inclusions
of the two into Mathlib's homotopy category. -/
theorem exists_isEquivalence_bounded :
    ∃ F : BoundedHomotopyCategory S ⥤ HomotopyCategory.Bounded S, F.IsEquivalence ∧
      F ⋙ (HomotopyCategory.bounded S).ι = ObjectProperty.ι _ := by
  have h1 : ∀ X : BoundedHomotopyCategory S, HomotopyCategory.bounded S X.obj := fun X =>
    (bounded_iff_exists_obj_eq X.obj).2 ⟨X, rfl⟩
  let F : BoundedHomotopyCategory S ⥤ HomotopyCategory.Bounded S :=
    { obj := fun X => ⟨X.obj, h1 X⟩
      map := fun f => ObjectProperty.homMk f.hom }
  have hfaithful : F.Faithful := ⟨fun {X Y} f g hfg =>
    ObjectProperty.hom_ext _ (congrArg (fun φ : F.obj X ⟶ F.obj Y => φ.hom) hfg)⟩
  have hfull : F.Full := ⟨fun {X Y} φ => ⟨ObjectProperty.homMk φ.hom, rfl⟩⟩
  have hess : F.EssSurj := ⟨fun Y => by
    obtain ⟨X, hX⟩ := (bounded_iff_exists_obj_eq Y.obj).1 Y.property
    exact ⟨X, ⟨ObjectProperty.isoMk _ (eqToIso hX)⟩⟩⟩
  exact ⟨F, { }, rfl⟩

/-- **Link with the formal complexes of the library.**  A cochain complex is the complex of an
object of `K(S)` exactly when it has finite length in the sense of `BarNatan.finiteLength`. -/
theorem exists_obj_as_eq_iff_finiteLength (M : CochainComplex S ℤ) :
    (∃ X : BoundedHomotopyCategory S, X.obj.as = M) ↔ BarNatan.finiteLength S M := by
  constructor
  · rintro ⟨X, rfl⟩
    exact exists_forall_isZero X
  · rintro ⟨a, b, h⟩
    exact exists_obj_as_eq M a b h

/-- **Link with the formal complexes modulo homotopy of the library.**  The category
`BarNatan.KomH S` of formal complexes modulo homotopy is equivalent to `K(S)`, by a functor
that keeps the underlying complex. -/
theorem exists_isEquivalence_komH [HasZeroObject S] :
    ∃ F : BarNatan.KomH S ⥤ BoundedHomotopyCategory S, F.IsEquivalence ∧
      ∀ K : BarNatan.Kom S, (F.obj ((BarNatan.KomH.quotient S).obj K)).obj.as = K.obj := by
  have hb : ∀ K : BarNatan.Kom S, (K.obj : CochainComplex S ℤ).IsBounded := fun K =>
    (exists_obj_as_eq_iff_finiteLength K.obj).2 K.property |>.elim fun X hX => hX ▸ X.property
  let G : BarNatan.Kom S ⥤ BoundedHomotopyCategory S :=
    { obj := fun K => ofComplex K.obj (hb K)
      map := fun {K L} f => classOf (hb K) (hb L) f.hom
      map_id := fun K => classOf_id (hb K)
      map_comp := fun {K L N} f g => classOf_comp (hb K) (hb L) (hb N) f.hom g.hom }
  let F : BarNatan.KomH S ⥤ BoundedHomotopyCategory S :=
    CategoryTheory.Quotient.lift (BarNatan.Kom.homotopic S) G fun K L f g hfg => by
      obtain ⟨H⟩ := hfg
      exact ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy f.hom g.hom H)
  have hfaithful : F.Faithful := ⟨fun {X Y} f g hfg => by
    obtain ⟨f, rfl⟩ :=
      (CategoryTheory.Quotient.functor (BarNatan.Kom.homotopic S)).map_surjective f
    obtain ⟨g, rfl⟩ :=
      (CategoryTheory.Quotient.functor (BarNatan.Kom.homotopic S)).map_surjective g
    have h1 : classOf (hb X.as) (hb Y.as) f.hom = classOf (hb X.as) (hb Y.as) g.hom := hfg
    have h2 : (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map f.hom =
        (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map g.hom :=
      congrArg (fun φ : ofComplex _ (hb X.as) ⟶ ofComplex _ (hb Y.as) => φ.hom) h1
    exact CategoryTheory.Quotient.sound _ ⟨HomotopyCategory.homotopyOfEq _ _ h2⟩⟩
  have hfull : F.Full := ⟨fun {X Y} φ => by
    obtain ⟨f, hf⟩ := classOf_surjective (hb X.as) (hb Y.as) φ
    exact ⟨(CategoryTheory.Quotient.functor (BarNatan.Kom.homotopic S)).map
      (ObjectProperty.homMk f), hf⟩⟩
  have hess : F.EssSurj := ⟨fun Y => by
    obtain ⟨a, b, h⟩ := exists_forall_isZero Y
    exact ⟨(BarNatan.KomH.quotient S).obj ⟨Y.obj.as, a, b, h⟩, ⟨Iso.refl _⟩⟩⟩
  exact ⟨F, { }, fun K => rfl⟩

end Links

end BoundedHomotopyCategory
