import Canon.ClassicalLanglands.DModule.BaseChange
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.BaseChange.Maps
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for base-change maps

The square of a base-change map is cartesian, and every cartesian square has base-change maps. Each
of them is an isomorphism, whatever adjunctions and comparison isomorphisms it is made of, so two of
them differ by an automorphism; the mate required to be invertible along a closed immersion always
is. For a point `s` of the affine line, met with itself, this is Kashiwara's `s^! s_* ≅ id`. On the
identity square of a point the zero transformation is not a base-change map.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry

namespace ClassicalLanglands.BaseChangeTests

section Square

open SatakeTheory.BaseChange

/-- The square of a base-change map is cartesian. -/
theorem isPullback_of_isBaseChangeMap {k : Type u} [Field k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [QuasiCompact Y.hom]
    [Smooth Y'.hom] [QuasiCompact Y'.hom] [Smooth Y''.hom] [QuasiCompact Y''.hom] [Smooth Z.hom]
    [QuasiCompact Z.hom] {g' : Z ⟶ Y} {f' : Z ⟶ Y''} {f : Y ⟶ Y'} {g : Y'' ⟶ Y'}
    {e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
      (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f'}
    (h : IsBaseChangeMap g' f' f g e) : IsPullback g'.left f'.left f.left g.left := by
  obtain ⟨P, Q, -, -, -, -, -, -, q, p, γ, p₁, f₁, γ', -, -, hγ, hQ, hZ, hg', -⟩ :=
    isBaseChangeMap_iff.1 h
  rw [← hg', ← hγ]
  exact hZ.paste_horiz hQ

end Square

section Varieties

open ProperComparison LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- On holonomic complexes every mate `f'_* g'^! ⟶ g^! f_*` is invertible, whatever adjunctions
`g_* ⊣ g^!` and `g'_* ⊣ g'^!` and whatever isomorphism `g_* f'_* ≅ f_* g'_*` it is made of. -/
def MatesInvertible {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [QuasiCompact Y.hom]
    [Smooth Y'.hom] [Smooth Y''.hom] [QuasiCompact Y''.hom] [Smooth Z.hom] [QuasiCompact Z.hom]
    (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y') : Prop :=
  ∀ (hf : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M))
    (hf' : ∀ M, holonomicComplexes Z M → holonomicComplexes Y'' ((directImage f').obj M))
    (hc : ∀ M, holonomicComplexes Y'' M → holonomicComplexes Y' ((directImage g).obj M))
    (hc' : ∀ M, holonomicComplexes Z M → holonomicComplexes Y ((directImage g').obj M))
    (hr : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y'' ((shriekPullback g).obj M))
    (hr' : ∀ M, holonomicComplexes Y M → holonomicComplexes Z ((shriekPullback g').obj M))
    (adj : holonomicRestrict hc ⊣ holonomicRestrict hr)
    (adj' : holonomicRestrict hc' ⊣ holonomicRestrict hr')
    (c : holonomicRestrict hf' ⋙ holonomicRestrict hc ≅
      holonomicRestrict hc' ⋙ holonomicRestrict hf),
    IsIso (mateEquiv adj' adj (TwoSquare.mk _ _ _ _ c.hom)).natTrans

/-- In a cartesian square along a closed immersion every mate is invertible. -/
theorem matesInvertible {A B C D : SmoothVariety k} (i' : D ⟶ A) (f' : D ⟶ C) (f : A ⟶ B)
    (i : C ⟶ B) [hi : IsClosedImmersion i.hom.left]
    (h : IsPullback i'.hom.left f'.hom.left f.hom.left i.hom.left) :
    MatesInvertible i'.hom f'.hom f.hom i.hom := fun _ _ _ _ _ _ adj adj' c =>
  have : IsClosedImmersion (toSchemeHom i) := hi
  let P := holonomicPreservation.{w} (k := k)
  (nonempty_holonomicInputs P).elim fun I =>
    P.isIso_holMate (fun f g => I.nonempty_pushComp f g) I.closedAdj i' f' f i h adj' adj c

variable {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsSeparated Y.hom]
  [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom] [Smooth Y''.hom]
  [IsSeparated Y''.hom] [QuasiCompact Y''.hom] [Smooth Z.hom] [IsSeparated Z.hom]
  [QuasiCompact Z.hom] {g' : Z ⟶ Y} {f' : Z ⟶ Y''} {f : Y ⟶ Y'} {g : Y'' ⟶ Y'}

/-- Every cartesian square has a base-change map. -/
theorem exists_isBaseChangeMap (h : IsPullback g'.left f'.left f.left g.left) :
    ∃ e, IsBaseChangeMap g' f' f g e :=
  (nonempty_holonomicInputs holonomicPreservation).elim fun I =>
    SatakeTheory.BaseChange.exists_isBaseChangeMap I g' f' f g h

variable {e e' : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
  (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f'}

omit [IsSeparated Z.hom] in
/-- **Base change**: every base-change map is an isomorphism `g^! f_* ≅ f'_* g'^!`, whatever
adjunctions and comparison isomorphisms it is made of. -/
theorem isIso_of_isBaseChangeMap (h : IsBaseChangeMap g' f' f g e) : IsIso e :=
  (nonempty_holonomicInputs holonomicPreservation).elim fun I =>
    SatakeTheory.BaseChange.isIso_of_isBaseChangeMap I h

omit [IsSeparated Z.hom] in
/-- So the choices are harmless: two base-change maps of a square differ by an automorphism. -/
theorem exists_aut_of_isBaseChangeMap (h : IsBaseChangeMap g' f' f g e)
    (h' : IsBaseChangeMap g' f' f g e') :
    ∃ u : Aut ((holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g), e' = u.hom ≫ e := by
  have := isIso_of_isBaseChangeMap h
  have := isIso_of_isBaseChangeMap h'
  exact ⟨asIso e' ≪≫ (asIso e).symm, by simp⟩

/-- So the mate that a base-change map requires to be invertible along a closed immersion always
is. -/
theorem matesInvertible_of_isBaseChangeMap [IsClosedImmersion g.left]
    (h : IsBaseChangeMap g' f' f g e) : MatesInvertible g' f' f g :=
  matesInvertible (A := ⟨Y, ‹_›, ‹_›, ‹_›⟩) (B := ⟨Y', ‹_›, ‹_›, ‹_›⟩) (C := ⟨Y'', ‹_›, ‹_›, ‹_›⟩)
    (D := ⟨Z, ‹_›, ‹_›, ‹_›⟩) ⟨g'⟩ ⟨f'⟩ ⟨f⟩ ⟨g⟩ (isPullback_of_isBaseChangeMap h)

end Varieties

section Zero

/-- If `F` and `G` compose to the identity on the objects with a property, then zero is an
isomorphism out of `F ⋙ G` there only if all these objects are zero. -/
theorem isZero_of_isIso_zero {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} {G : D ⥤ C}
    {hF : ∀ M : P.FullSubcategory, Q (F.obj M.obj)} {hG : ∀ M : Q.FullSubcategory, P (G.obj M.obj)}
    {T : P.FullSubcategory ⥤ C} (h : IsIso (0 : P.ι ⋙ F ⋙ G ⟶ T))
    (i : Q.lift (P.ι ⋙ F) hF ⋙ P.lift (Q.ι ⋙ G) hG ≅ 𝟭 _) (M : P.FullSubcategory) : IsZero M :=
  have : Mono ((0 : P.ι ⋙ F ⋙ G ⟶ T).app M) := inferInstance
  IsZero.of_full_of_faithful_of_isZero P.ι M
    ((IsZero.of_mono_eq_zero ((0 : P.ι ⋙ F ⋙ G ⟶ T).app M) rfl).of_iso (P.ι.mapIso (i.app M)).symm)

open ProperComparison in
/-- For the identity of `X` zero is an isomorphism `f^! f_* ⟶ f_* f^!` on holonomic complexes only
if all of them are zero. -/
theorem isZero_of_isIso_zero_identity {k : Type u} [Field k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X : SmoothVariety k}
    {f : X.obj ⟶ X.obj} (hf : (𝟙 X : X ⟶ X).hom = f)
    (h : IsIso (0 : (holonomicComplexes X.obj).ι ⋙ directImage f ⋙ shriekPullback f ⟶
      (holonomicComplexes X.obj).ι ⋙ shriekPullback f ⋙ directImage f)) (M : Hol.{w} X) :
    IsZero M := by
  subst hf
  exact isZero_of_isIso_zero h (Functor.isoWhiskerRight
    (P.nonempty_holPush_id (fun g hg => ⟨(I.closedAdj g hg).choose⟩) X).some (P.holPull (𝟙 X)) ≪≫
      Functor.leftUnitor _ ≪≫ (P.nonempty_holPull_id X).some) M

end Zero

section Point

attribute [local instance] HasDerivedCategory.standard

/-- The point over the algebraic numbers. -/
abbrev algebraicPoint : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure ℚ))))

instance smooth_algebraicPoint : Smooth algebraicPoint.hom := inferInstanceAs (Smooth (𝟙 _))

instance isSeparated_algebraicPoint : IsSeparated algebraicPoint.hom :=
  inferInstanceAs (IsSeparated (𝟙 _))

instance quasiCompact_algebraicPoint : QuasiCompact algebraicPoint.hom :=
  inferInstanceAs (QuasiCompact (𝟙 _))

open ProperComparison LanglandsSatake in
/-- On the identity square of a point the zero transformation is not a base-change map. -/
theorem not_isBaseChangeMap_zero :
    ¬ IsBaseChangeMap (𝟙 algebraicPoint) (𝟙 algebraicPoint) (𝟙 algebraicPoint)
      (𝟙 algebraicPoint) 0 := fun h =>
  (nonempty_holonomicInputs (holonomicPreservation (k := AlgebraicClosure ℚ))).elim fun I =>
    not_isZero_holUnit (isZero_of_isIso_zero_identity I (X := point) rfl
      (isIso_of_isBaseChangeMap h) holUnit)

local instance smooth_affineLine : Smooth (affineLineOver (AlgebraicClosure ℚ)).hom :=
  ProperComparison.affineLineVariety.property.1

/-- A point `s` of the affine line, met with itself, has a base-change map `s^! s_* ⟶ id`. -/
theorem exists_isBaseChangeMap_linePoint
    (s : algebraicPoint ⟶ affineLineOver (AlgebraicClosure ℚ)) :
    ∃ e, IsBaseChangeMap (𝟙 algebraicPoint) (𝟙 algebraicPoint) s s e := by
  have : IsSeparated (affineLineOver (AlgebraicClosure ℚ)).hom :=
    ProperComparison.affineLineVariety.property.2.1
  have : QuasiCompact (affineLineOver (AlgebraicClosure ℚ)).hom :=
    ProperComparison.affineLineVariety.property.2.2
  have : Mono (s.left ≫ (affineLineOver (AlgebraicClosure ℚ)).hom) :=
    (Over.w s).symm ▸ inferInstanceAs (Mono (𝟙 _))
  have : Mono s.left := mono_of_mono _ (affineLineOver (AlgebraicClosure ℚ)).hom
  exact exists_isBaseChangeMap (IsKernelPair.id_of_mono s.left)

end Point

end ClassicalLanglands.BaseChangeTests

end
