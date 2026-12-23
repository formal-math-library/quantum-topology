import Canon.Lemmas.RibbonTangleFunctor.Proofs.Fullness
import Canon.Lemmas.RibbonTangleFunctor.Proofs.ReadIsotopic
import Canon.Models.TangleStacking.IsotopicCSOfIsotopic
import Canon.Models.TangleStacking.TangleMonoidalInstanceCS

/-!
# Reading ribbon tangles as expressions

Ribbon tangles in space, up to isotopy, are the morphisms of the category
`TangleStacking.TangObjCS V` of words. Expressions in elementary graphs, up to the moves of
`RibbonDiagramB.IsotopicB`, are the morphisms of the category `RibbonDiagramB.GraphCat V` of rows.
Reading tangles as expressions gives a faithful monoidal functor from the first category to the
second.

## Main definitions

* `Reads f e`: the class `f` of tangles is read as the class `e` of expressions.
* `tangleReading`: the functor, which is monoidal and faithful.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB TangleStacking

universe v u

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The class `f` of ribbon tangles is read as the class `e` of expressions. -/
def Reads {x y : TangObjCS V} {X Y : GraphCat V} (f : x ⟶ y) (e : X ⟶ Y) : Prop :=
  ∃ (K : {K : RibbonTangle V // K.source = x ∧ K.target = y}) (E : RibbonDiagramB V X Y),
    IsReadAs K.1 E ∧ TangHomCS.mk K = f ∧ GraphCat.homMk E = e

/-- Classes of tangles are the same exactly when they are read as the same class. -/
theorem Reads.eq_iff {x y : TangObjCS V} {X Y : GraphCat V} {f f' : x ⟶ y} {e e' : X ⟶ Y}
    (hf : Reads f e) (hf' : Reads f' e') : f = f' ↔ e = e' := by
  obtain ⟨K, E, hR, rfl, rfl⟩ := hf
  obtain ⟨K', E', hR', rfl, rfl⟩ := hf'
  rw [TangHomCS.mk_eq_mk_iff, isotopicCS_iff_isotopic]
  exact (hR.isotopic_iff hR').trans (Quotient.eq (r := GraphCat.isotopy X Y)).symm

/-- Every expression without coupons is read from a class of tangles. -/
theorem exists_reads {x y : TangObjCS V} {X Y : FreeMonoidalCategory (V × Bool)} (hx : word X = x)
    (hy : word Y = y) {E : RibbonDiagramB V X Y} (hE : E.IsTangle) :
    ∃ f : x ⟶ y, Reads f (GraphCat.homMk E) := by
  obtain ⟨K, hK⟩ := exists_tangle_isReadAs hE
  exact ⟨_, ⟨K, hK.source_eq.trans hx, hK.target_eq.trans hy⟩, E, hK, rfl, rfl⟩

/-- Every class of tangles is read as a class of expressions. -/
theorem exists_reads_expression {x y : TangObjCS V} (f : x ⟶ y) :
    ∃ e : @Quiver.Hom (GraphCat V) _ (row x) (row y), Reads f e := by
  obtain ⟨K, rfl⟩ := TangHomCS.exists_mk f
  obtain ⟨E, -, hE⟩ := exists_isReadAs (X := row x) (Y := row y)
    (K.2.1.trans (word_row x).symm) (K.2.2.trans (word_row y).symm)
  exact ⟨_, K, E, hE, rfl, rfl⟩

/-- Composites are read as composites. -/
theorem Reads.comp {x y z : TangObjCS V} {X Y Z : GraphCat V} {f : x ⟶ y} {f' : y ⟶ z}
    {e : X ⟶ Y} {e' : Y ⟶ Z} (hf : Reads f e) (hf' : Reads f' e') :
    Reads (f ≫ f') (e ≫ e') := by
  obtain ⟨K, E, hR, rfl, rfl⟩ := hf
  obtain ⟨K', E', hR', rfl, rfl⟩ := hf'
  exact ⟨stackOnCS K K', E.comp E', hR.stackTangle hR' _, rfl, rfl⟩

/-- Tensor products are read as tensor products. -/
theorem Reads.tensor {x y x' y' : TangObjCS V} {X Y X' Y' : GraphCat V} {f : x ⟶ y}
    {f' : x' ⟶ y'} {e : X ⟶ Y} {e' : X' ⟶ Y'} (hf : Reads f e)
    (hf' : Reads f' e') : Reads (f ⊗ₘ f') (e ⊗ₘ e') := by
  obtain ⟨K, E, hR, rfl, rfl⟩ := hf
  obtain ⟨K', E', hR', rfl, rfl⟩ := hf'
  exact ⟨juxtOnCS K K', E.tensor E', hR.juxt hR', rfl, rfl⟩

/-- An identification of words is read as every rebracketing of their rows. -/
theorem reads_rebracket {x y : TangObjCS V} {X Y : FreeMonoidalCategory (V × Bool)} (s : X ⟶ Y)
    (hx : word X = x) (hxy : x = y) : Reads (eqToHom hxy) (GraphCat.rebracket s) := by
  subst hx hxy
  exact ⟨⟨verticalOn (word X), rfl, rfl⟩, .struct s, isReadAs_verticalOn s,
    (TangHomCS.eqToHom_eq rfl).symm, rfl⟩

/-- Identities are read as identities. -/
theorem reads_id {x : TangObjCS V} {X : GraphCat V} (hx : word X = x) : Reads (𝟙 x) (𝟙 X) := by
  have e : 𝟙 X = GraphCat.rebracket (@CategoryStruct.id (FreeMonoidalCategory (V × Bool)) _ X) :=
    (GraphCat.rebracket_id X).symm
  rw [e]
  exact reads_rebracket _ hx rfl

/-- Tensor products with a word on the right are read as such. -/
theorem Reads.whiskerRight {x y z : TangObjCS V} {X Y Z : GraphCat V} {f : x ⟶ y} {e : X ⟶ Y}
    (hf : Reads f e) (hz : word Z = z) : Reads (f ▷ z) (e ▷ Z) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact hf.tensor (reads_id hz)

/-- Tensor products with a word on the left are read as such. -/
theorem Reads.whiskerLeft {x y z : TangObjCS V} {X Y Z : GraphCat V} {f : x ⟶ y} {e : X ⟶ Y}
    (hf : Reads f e) (hz : word Z = z) : Reads (z ◁ f) (Z ◁ e) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact (reads_id hz).tensor hf

/-- The associators of words are read as those of rows. -/
theorem reads_associator {x y z : TangObjCS V} {X Y Z : GraphCat V} (hx : word X = x)
    (hy : word Y = y) (hz : word Z = z) :
    Reads (α_ x y z).hom (α_ X Y Z).hom ∧ Reads (α_ x y z).inv (α_ X Y Z).inv :=
  ⟨reads_rebracket (@MonoidalCategoryStruct.associator (FreeMonoidalCategory (V × Bool)) _ _
      X Y Z).hom (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hx hy) hz) (tensorObjCS_assoc x y z),
    reads_rebracket (@MonoidalCategoryStruct.associator (FreeMonoidalCategory (V × Bool)) _ _
      X Y Z).inv (congrArg₂ (· ++ ·) hx (congrArg₂ (· ++ ·) hy hz)) (tensorObjCS_assoc x y z).symm⟩

/-- The left unitors of words are read as those of rows. -/
theorem reads_leftUnitor {x : TangObjCS V} {X : GraphCat V} (hx : word X = x) :
    Reads (λ_ x).hom (λ_ X).hom ∧ Reads (λ_ x).inv (λ_ X).inv :=
  ⟨reads_rebracket (@MonoidalCategoryStruct.leftUnitor (FreeMonoidalCategory (V × Bool)) _ _
      X).hom hx (tensorObjCS_nil_left x),
    reads_rebracket (@MonoidalCategoryStruct.leftUnitor (FreeMonoidalCategory (V × Bool)) _ _
      X).inv hx (tensorObjCS_nil_left x).symm⟩

/-- The right unitors of words are read as those of rows. -/
theorem reads_rightUnitor {x : TangObjCS V} {X : GraphCat V} (hx : word X = x) :
    Reads (ρ_ x).hom (ρ_ X).hom ∧ Reads (ρ_ x).inv (ρ_ X).inv :=
  ⟨reads_rebracket (@MonoidalCategoryStruct.rightUnitor (FreeMonoidalCategory (V × Bool)) _ _
      X).hom (congrArg (· ++ []) hx) (tensorObjCS_nil_right x),
    reads_rebracket (@MonoidalCategoryStruct.rightUnitor (FreeMonoidalCategory (V × Bool)) _ _
      X).inv hx (tensorObjCS_nil_right x).symm⟩

/-! ### The functor to expressions -/

/-- The functor that reads a class of ribbon tangles as a class of expressions. -/
def tangleReading : TangObjCS V ⥤ GraphCat V where
  obj x := row x
  map f := (exists_reads_expression f).choose
  map_id x := (Reads.eq_iff (exists_reads_expression (𝟙 x)).choose_spec
    (reads_id (word_row x))).1 rfl
  map_comp f g := (Reads.eq_iff (exists_reads_expression (f ≫ g)).choose_spec
    ((exists_reads_expression f).choose_spec.comp
      (exists_reads_expression g).choose_spec)).1 rfl

/-- A class of tangles is read as its value. -/
theorem reads_map {x y : TangObjCS V} (f : x ⟶ y) : Reads f (tangleReading.map f) :=
  (exists_reads_expression f).choose_spec

instance : (tangleReading (V := V)).Faithful where
  map_injective {_ _ f f'} e := (Reads.eq_iff (reads_map f) (reads_map f')).2 e

/-- A rebracketing, as an isomorphism of rows. -/
def rebracketIso {X Y : FreeMonoidalCategory (V × Bool)} (s : X ⟶ Y) : @Iso (GraphCat V) _ X Y :=
  GraphCat.rebracketIso
    ⟨s, Groupoid.inv s, Subsingleton.elim (s ≫ _) (𝟙 _), Subsingleton.elim (_ ≫ s) (𝟙 _)⟩

/-- A row is isomorphic to the row of its word, by a rebracketing that is read from an identity. -/
theorem exists_iso {x : TangObjCS V} {X : GraphCat V} (hX : word X = x) :
    ∃ i : X ≅ tangleReading.obj x, Reads (𝟙 x) i.hom ∧ Reads (𝟙 x) i.inv := by
  subst hX
  exact ⟨rebracketIso (toRow X), reads_rebracket (toRow X) rfl rfl,
    reads_rebracket (Groupoid.inv (toRow X)) (word_row _) rfl⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The word of the rows of two words side by side is the concatenation. -/
theorem word_row_tensor (x y : TangObjCS V) :
    word (FreeMonoidalCategory.tensor (row x) (row y)) = x ⊗ y :=
  (congrArg₂ (· ++ ·) (word_row x) (word_row y) :)

/-- The comparison of two rows side by side with the row of the concatenation is read from an
identity. -/
theorem reads_rowTensor (x y : TangObjCS V) :
    Reads (𝟙 (x ⊗ y)) (rebracketIso (rowTensor x y)).hom :=
  reads_rebracket (rowTensor x y) (word_row_tensor x y) rfl

instance : (tangleReading (V := V)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (GraphCat V))
      μIso x y := rebracketIso (rowTensor x y)
      μIso_hom_natural_left {x y} f z :=
        (Reads.eq_iff (((reads_map f).whiskerRight (word_row z)).comp
          (reads_rowTensor y z)) ((reads_rowTensor x z).comp (reads_map (f ▷ z)))).1
          (by simp)
      μIso_hom_natural_right {x y} z f :=
        (Reads.eq_iff (((reads_map f).whiskerLeft (word_row z)).comp
          (reads_rowTensor z y)) ((reads_rowTensor z x).comp (reads_map (z ◁ f)))).1
          (by simp)
      associativity x y z :=
        (Reads.eq_iff (((reads_rowTensor x y).whiskerRight (word_row z)).comp
          ((reads_rowTensor (x ⊗ y) z).comp (reads_map (α_ x y z).hom)))
          ((reads_associator (word_row x) (word_row y) (word_row z)).1.comp
            (((reads_rowTensor y z).whiskerLeft (word_row x)).comp
              (reads_rowTensor x (y ⊗ z))))).1 (by simp)
      left_unitality x :=
        (Reads.eq_iff (reads_leftUnitor (word_row x)).1
          (((reads_id (x := 𝟙_ _) (X := 𝟙_ _) rfl).whiskerRight (word_row x)).comp
            ((reads_rowTensor (𝟙_ _) x).comp (reads_map (λ_ x).hom)))).1 (by simp)
      right_unitality x :=
        (Reads.eq_iff (reads_rightUnitor (word_row x)).1
          (((reads_id (x := 𝟙_ _) (X := 𝟙_ _) rfl).whiskerLeft (word_row x)).comp
            ((reads_rowTensor x (𝟙_ _)).comp (reads_map (ρ_ x).hom)))).1 (by simp) }

end ComparisonTheorems.RibbonTangleFunctor

end
