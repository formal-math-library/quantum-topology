/-
Common resolutions of objects of two differential graded categories.
-/
import Canon.Lemmas.CategoryTheory.Enriched.OfChainDGCategory
import Canon.Lemmas.CategoryTheory.Twisted.DensityFunctor
import Canon.Lemmas.CategoryTheory.Twisted.InclusionNatural
import Canon.Lemmas.CategoryTheory.Twisted.Replacement
import Canon.Lemmas.CategoryTheory.Twisted.Transport

/-!
# Common resolutions

Let `F : E ⥤ C` and `G : E ⥤ D` be monoidal functors of differential graded categories that extend
to larger categories, as to twisted complexes.  A common resolution of objects `a` of `C` and `b` of
`D` is an object `X` of the extension of `E` with closed morphisms `F X ⟶ a` and `G X ⟶ b` that
agree with given morphisms on an object `w` of `E`.  Common resolutions have unions, and if the
first morphism induces quasi-isomorphisms, so does the second.

## Main definitions

* `CategoryTheory.FunctorExtension`: a monoidal functor with an extension to larger categories.
* `CategoryTheory.TwistedComplexes.extension`: the extension to twisted complexes.
* `CategoryTheory.CommonResolution`

## Main results

* `CategoryTheory.CommonResolution.isHomologyIso_leftComp`,
  `CategoryTheory.CommonResolution.isHomologyIso_rightComp`
* `CategoryTheory.CommonResolution.exists_fstArrow_eq`
-/

universe t w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory StatementNotions.OpenModuli

variable {R : Type w} [CommRing R]
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear R E] [ChainDGCategory R E]
  [DGSymmetricMonoidalCategory R E]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
  [DGSymmetricMonoidalCategory R C]
  {P : Type u₃} [Category.{v₃} P] [Preadditive P] [Linear R P] [ChainDGCategory R P]
  [DGSymmetricMonoidalCategory R P]
  {Q : Type u₄} [Category.{v₄} Q] [Preadditive Q] [Linear R Q] [ChainDGCategory R Q]
  [DGSymmetricMonoidalCategory R Q]

/-- A functor `E ⥤ C` and an extension `P ⥤ Q` of it to larger categories. -/
structure FunctorExtension (i : DGSymmetricMonoidalFunctor R E P)
    (k : DGSymmetricMonoidalFunctor R C Q) where
  /-- The functor. -/
  base : DGSymmetricMonoidalFunctor R E C
  /-- The extension. -/
  ext : DGSymmetricMonoidalFunctor R P Q
  /-- They agree on objects. -/
  iso w : ext.obj (i.obj w) ≅ k.obj (base.obj w)
  iso_mem w : closedDegZero Q (iso w).hom
  naturality {w w' : E} (f : w ⟶ w') :
    ext.map (i.map f) ≫ (iso w').hom = (iso w).hom ≫ k.map (base.map f)
  μ_iso w w' : ext.μ (i.obj w) (i.obj w') ≫ ext.map (i.μ w w') ≫ (iso (tensorObj w w')).hom =
    tensorHom (iso w).hom (iso w').hom ≫ k.μ _ _ ≫ k.map (base.μ w w')
  [isIso_base : ∀ w w', IsIso (base.μ w w')]
  [isIso_ext : ∀ X X', IsIso (ext.μ X X')]

/-- The extension of a monoidal functor to twisted complexes. -/
@[simps]
def TwistedComplexes.extension (F : DGSymmetricMonoidalFunctor R E C) [∀ X Y, IsIso (F.μ X Y)] :
    FunctorExtension (TwistedComplexes.inclusion.{t} R E) (TwistedComplexes.inclusion R C) where
  base := F
  ext := TwistedComplexes.map F
  iso := TwistedComplexes.inclusionIso F
  iso_mem := TwistedComplexes.inclusionIso_mem F
  naturality := TwistedComplexes.map_comp_inclusionIso F
  μ_iso := TwistedComplexes.μ_inclusionIso F

namespace FunctorExtension

variable {i : DGSymmetricMonoidalFunctor R E P} {k : DGSymmetricMonoidalFunctor R C Q}
  (F : FunctorExtension i k) {w w' : E} {a a' : C} {X X' : P}

instance (w w' : E) : IsIso (F.base.μ w w') := F.isIso_base w w'

instance (X X' : P) : IsIso (F.ext.μ X X') := F.isIso_ext X X'

/-- The closed morphism `A : F X ⟶ a` extends `x : F w ⟶ a` along `t : w ⟶ X`, up to a boundary. -/
def Extends (x : F.base.obj w ⟶ a) (t : i.obj w ⟶ X) (A : F.ext.obj X ⟶ k.obj a) : Prop :=
  AreHomologous (R := R) (F.ext.map t ≫ A) ((F.iso w).hom ≫ k.map x)

variable {F} {x : F.base.obj w ⟶ a} {x' : F.base.obj w' ⟶ a'} {t : i.obj w ⟶ X} {t' : i.obj w' ⟶ X'}
  {A : F.ext.obj X ⟶ k.obj a} {A' : F.ext.obj X' ⟶ k.obj a'}

/-- The union of two morphisms. -/
def unionHom (A : F.ext.obj X ⟶ k.obj a) (A' : F.ext.obj X' ⟶ k.obj a') :
    F.ext.obj (tensorObj X X') ⟶ k.obj (tensorObj a a') :=
  inv (F.ext.μ X X') ≫ tensorHom A A' ≫ k.μ a a'

theorem unionHom_mem (hA : closedDegZero Q A) (hA' : closedDegZero Q A') :
    closedDegZero Q (unionHom A A') :=
  (closedDegZero Q).comp_mem _ _ (closedDegZero_inv _ (F.ext.μ_mem _ _))
    ((closedDegZero Q).comp_mem _ _ (closedDegZero_tensorHom hA hA') (k.μ_mem _ _))

variable (F) in
/-- The comparison of an object with its image, as a closed morphism, is an identity. -/
theorem closedIso_iso (w : E) : ClosedIso (⟨_, _, (F.iso w).hom, F.iso_mem w⟩ : ClosedArrow R Q)
    (.ofObj R (k.obj (F.base.obj w))) := by
  refine ⟨ClosedArrow.isoMk (j := .ofObj R (k.obj (F.base.obj w))) (F.iso w) (Iso.refl _) rfl,
    ⟨(F.iso_mem w).1, id_mem _⟩, ClosedArrow.hom_ext (F.iso_mem w).2 (d_id _)⟩

/-- The union of two closed morphisms is isomorphic to their union as closed morphisms. -/
theorem closedIso_unionHom [IsIso (k.μ a a')] (hA : closedDegZero Q A) (hA' : closedDegZero Q A') :
    ClosedIso (⟨_, _, unionHom A A', unionHom_mem hA hA'⟩ : ClosedArrow R Q)
      (.union ⟨_, _, A, hA⟩ ⟨_, _, A', hA'⟩) := by
  let e₁ := asIso (F.ext.μ X X')
  let e₂ := asIso (k.μ a a')
  let e : ClosedArrow.union (⟨_, _, A, hA⟩ : ClosedArrow R Q) ⟨_, _, A', hA'⟩ ≅
      ⟨_, _, unionHom A A', unionHom_mem hA hA'⟩ :=
    ClosedArrow.isoMk e₁ e₂ (IsIso.hom_inv_id_assoc (F.ext.μ X X') _)
  exact ClosedIso.symm ⟨e, ⟨(F.ext.μ_mem _ _).1, (k.μ_mem _ _).1⟩,
    ClosedArrow.hom_ext (F.ext.μ_mem _ _).2 (k.μ_mem _ _).2⟩

theorem tensorHom_iso_comp_μ : tensorHom (F.iso w).hom (F.iso w').hom ≫ k.μ _ _ =
    F.ext.μ _ _ ≫ F.ext.map (i.μ w w') ≫ (F.iso (tensorObj w w')).hom ≫
      k.map (inv (F.base.μ w w')) := by
  have h : k.map (F.base.μ w w') ≫ k.map (inv (F.base.μ w w')) = 𝟙 _ := by
    rw [← k.map_comp, IsIso.hom_inv_id, k.map_id]
  have h' := congrArg (· ≫ k.map (inv (F.base.μ w w'))) (F.μ_iso w w')
  simp only [Category.assoc, h, Category.comp_id] at h'
  exact h'.symm

variable [∀ w w', IsIso (i.μ w w')]

/-- The union of two morphisms from objects. -/
def unionUnit {v : E} (j : tensorObj w w' ≅ v) (t : i.obj w ⟶ X) (t' : i.obj w' ⟶ X') :
    i.obj v ⟶ tensorObj X X' :=
  i.map j.inv ≫ inv (i.μ w w') ≫ tensorHom t t'

theorem unionUnit_mem {v : E} {j : tensorObj w w' ≅ v} (hj : closedDegZero E j.hom)
    (ht : closedDegZero P t) (ht' : closedDegZero P t') : closedDegZero P (unionUnit j t t') :=
  (closedDegZero P).comp_mem _ _ (i.closedDegZero_map (closedDegZero_iso_inv _ hj))
    ((closedDegZero P).comp_mem _ _ (closedDegZero_inv _ (i.μ_mem _ _))
      (closedDegZero_tensorHom ht ht'))

omit [∀ w w', IsIso (i.μ w w')] in
theorem Extends.comp_map (h : F.Extends x t A) {g : a ⟶ a'} (hg : d a a' g = 0) :
    AreHomologous (R := R) ((F.ext.map t ≫ A) ≫ k.map g) ((F.iso w).hom ≫ k.map (x ≫ g)) := by
  rw [AreHomologous, k.map_comp, ← Category.assoc (F.iso w).hom, ← Preadditive.sub_comp]
  exact comp_mem_range_right h (k.d_map_eq_zero hg)

omit [∀ w w', IsIso (i.μ w w')] in
theorem Extends.comp_map_mem_range_iff (hk : ∀ a a', Function.Bijective (k.map : (a ⟶ a') → _))
    (h : F.Extends x t A) {g : a ⟶ a'} (hg : d a a' g = 0) :
    (F.ext.map t ≫ A) ≫ k.map g ∈ LinearMap.range (d (F.ext.obj (i.obj w)) (k.obj a')) ↔
      x ≫ g ∈ LinearMap.range (d _ _) := by
  rw [← k.mem_range_iff hk (F.iso_mem w) ((closedDegZero Q).id_mem (k.obj a'))
    (x' := (F.iso w).hom ≫ k.map (x ≫ g)) (Category.comp_id _)]
  exact ⟨fun h' => by simpa using sub_mem h' (h.comp_map hg),
    fun h' => by simpa using add_mem (h.comp_map hg) h'⟩

theorem Extends.union (ht : closedDegZero _ t) (ht' : closedDegZero _ t') (hA' : closedDegZero _ A')
    (hx : closedDegZero C x)
    (h : F.Extends x t A) (h' : F.Extends x' t' A') {v : E} {j : tensorObj w w' ≅ v}
    (hj : closedDegZero E j.hom) {x'' : F.base.obj v ⟶ tensorObj a a'}
    (e : F.base.μ w w' ≫ F.base.map j.hom ≫ x'' = tensorHom x x') :
    F.Extends x'' (unionUnit j t t') (unionHom A A') := by
  obtain rfl : F.base.map j.inv ≫ inv (F.base.μ w w') ≫ tensorHom x x' = x'' := by
    rw [← e, IsIso.inv_hom_id_assoc, ← Category.assoc, ← F.base.map_comp, j.inv_hom_id,
      F.base.map_id, Category.id_comp]
  have h₁ : F.ext.map (unionUnit j t t') ≫ unionHom A A' = F.ext.map (i.map j.inv) ≫
      F.ext.map (inv (i.μ w w')) ≫ inv (F.ext.μ _ _) ≫
        tensorHom (F.ext.map t ≫ A) (F.ext.map t' ≫ A') ≫ k.μ a a' := by
    rw [unionUnit, unionHom, F.ext.map_comp, F.ext.map_comp,
      ← tensorHom_comp_of_left _ _ _ (F.ext.map_mem ht.1)]
    simp only [Category.assoc]
    rw [← Category.assoc (F.ext.map (tensorHom t t')), ← F.ext.inv_μ_natural]
    simp only [Category.assoc]
  have h₂ : (F.iso v).hom ≫ k.map (F.base.map j.inv ≫ inv (F.base.μ w w') ≫ tensorHom x x') =
      F.ext.map (i.map j.inv) ≫ F.ext.map (inv (i.μ w w')) ≫ inv (F.ext.μ _ _) ≫
        tensorHom ((F.iso w).hom ≫ k.map x) ((F.iso w').hom ≫ k.map x') ≫ k.μ a a' := by
    rw [← tensorHom_comp_of_left _ _ _ (F.iso_mem w).1, Category.assoc, k.μ_natural,
      ← Category.assoc (tensorHom (F.iso w).hom _), tensorHom_iso_comp_μ]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← Category.assoc (F.ext.map (inv (i.μ w w'))), ← F.ext.map_comp, IsIso.inv_hom_id,
      F.ext.map_id, Category.id_comp, ← Category.assoc (F.ext.map (i.map j.inv)), F.naturality,
      Category.assoc, k.map_comp, k.map_comp]
  have h₃ : AreHomologous (R := R) (tensorHom (F.ext.map t ≫ A) (F.ext.map t' ≫ A'))
      (tensorHom ((F.iso w).hom ≫ k.map x) ((F.iso w').hom ≫ k.map x')) := by
    have e := (closedDegZero _).comp_mem _ _ (F.ext.closedDegZero_map ht') hA'
    have e' := (closedDegZero _).comp_mem _ _ (F.iso_mem w) (k.closedDegZero_map hx)
    exact (h.tensorHom_right e.2).trans (h'.tensorHom_left e'.1 e'.2)
  have hj' := closedDegZero_iso_inv _ hj
  rw [Extends, h₁, h₂]
  exact .comp_left (F.ext.closedDegZero_map (i.closedDegZero_map hj')).2 (.comp_left
    (F.ext.closedDegZero_map (closedDegZero_inv _ (i.μ_mem w w'))).2 (.comp_left
      (closedDegZero_inv _ (F.ext.μ_mem _ _)).2 (h₃.comp_right (k.μ_mem a a').1 (k.μ_mem a a').2)))

end FunctorExtension

section Parts

variable {X Y : Q} {f g : X ⟶ Y}

omit [DGSymmetricMonoidalCategory R Q]

/-- The parts of degree `0` of homologous morphisms are homologous. -/
theorem _root_.StatementNotions.OpenModuli.AreHomologous.decompose (h : AreHomologous (R := R) f g) :
    AreHomologous (R := R) (DirectSum.decompose (homDeg (R := R) X Y) f 0 : X ⟶ Y)
      (DirectSum.decompose (homDeg (R := R) X Y) g 0 : X ⟶ Y) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨DirectSum.decompose (homDeg X Y) k (0 + 1), ?_⟩
  rw [← decompose_d, hk, DirectSum.decompose_sub]
  rfl

theorem ChainDGCategory.closedDegZero_decompose (h : d X Y f = 0) :
    closedDegZero Q (DirectSum.decompose (homDeg (R := R) X Y) f 0 : X ⟶ Y) := by
  refine ⟨Subtype.prop _, ?_⟩
  have e := decompose_d f (-1)
  rw [h, DirectSum.decompose_zero, neg_add_cancel] at e
  exact e.symm

end Parts

variable {D : Type u₅} [Category.{v₅} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  [DGSymmetricMonoidalCategory R D] {Q' : Type u₆} [Category.{v₆} Q'] [Preadditive Q'] [Linear R Q']
  [ChainDGCategory R Q'] [DGSymmetricMonoidalCategory R Q']
  {i : DGSymmetricMonoidalFunctor R E P} {k : DGSymmetricMonoidalFunctor R C Q}
  {k' : DGSymmetricMonoidalFunctor R D Q'}

/-- An object `X` with closed morphisms from its images to `a` and `b` that extend `x` and `y`. -/
structure CommonResolution (F : FunctorExtension i k) (G : FunctorExtension i k') {w : E} {a : C}
    {b : D} (x : F.base.obj w ⟶ a) (y : G.base.obj w ⟶ b) where
  /-- The object. -/
  obj : P
  /-- The morphism to `X`. -/
  unit : i.obj w ⟶ obj
  unit_mem : closedDegZero P unit
  /-- The morphism to `a`. -/
  fst : F.ext.obj obj ⟶ k.obj a
  fst_mem : closedDegZero Q fst
  extends_fst : F.Extends x unit fst
  /-- The morphism to `b`. -/
  snd : G.ext.obj obj ⟶ k'.obj b
  snd_mem : closedDegZero Q' snd
  extends_snd : G.Extends y unit snd

namespace CommonResolution

variable {F : FunctorExtension i k} {G : FunctorExtension i k'}

/-- The object `w` resolves its images. -/
def self (F : FunctorExtension i k) (G : FunctorExtension i k') (w : E) :
    CommonResolution F G (𝟙 (F.base.obj w)) (𝟙 (G.base.obj w)) where
  obj := i.obj w
  unit := 𝟙 _
  unit_mem := (closedDegZero P).id_mem _
  fst := (F.iso w).hom
  fst_mem := F.iso_mem w
  extends_fst := by
    rw [FunctorExtension.Extends, F.ext.map_id, k.map_id, Category.id_comp, Category.comp_id,
      AreHomologous, sub_self]
    exact zero_mem _
  snd := (G.iso w).hom
  snd_mem := G.iso_mem w
  extends_snd := by
    rw [FunctorExtension.Extends, G.ext.map_id, k'.map_id, Category.id_comp, Category.comp_id,
      AreHomologous, sub_self]
    exact zero_mem _

variable {w w' : E} {a a' : C} {b b' : D} {x : F.base.obj w ⟶ a} {y : G.base.obj w ⟶ b}
  {x' : F.base.obj w' ⟶ a'} {y' : G.base.obj w' ⟶ b'}

/-- The union of two resolutions. -/
@[simps]
def union [∀ w w', IsIso (i.μ w w')] (S : CommonResolution F G x y)
    (S' : CommonResolution F G x' y') (hx : closedDegZero C x) (hy : closedDegZero D y) {v : E}
    {j : tensorObj w w' ≅ v} (hj : closedDegZero E j.hom) {x'' : F.base.obj v ⟶ tensorObj a a'}
    (h₁ : F.base.μ w w' ≫ F.base.map j.hom ≫ x'' = tensorHom x x')
    {y'' : G.base.obj v ⟶ tensorObj b b'}
    (h₂ : G.base.μ w w' ≫ G.base.map j.hom ≫ y'' = tensorHom y y') :
    CommonResolution F G x'' y'' where
  obj := tensorObj S.obj S'.obj
  unit := FunctorExtension.unionUnit j S.unit S'.unit
  unit_mem := FunctorExtension.unionUnit_mem hj S.unit_mem S'.unit_mem
  fst := FunctorExtension.unionHom S.fst S'.fst
  fst_mem := FunctorExtension.unionHom_mem S.fst_mem S'.fst_mem
  extends_fst := S.extends_fst.union S.unit_mem S'.unit_mem S'.fst_mem hx S'.extends_fst hj h₁
  snd := FunctorExtension.unionHom S.snd S'.snd
  snd_mem := FunctorExtension.unionHom_mem S.snd_mem S'.snd_mem
  extends_snd := S.extends_snd.union S.unit_mem S'.unit_mem S'.snd_mem hy S'.extends_snd hj h₂

/-- The morphism to `a`. -/
@[simps]
def fstArrow (S : CommonResolution F G x y) : ClosedArrow R Q :=
  ⟨F.ext.obj S.obj, k.obj a, S.fst, S.fst_mem⟩

/-- The morphism to `b`. -/
@[simps]
def sndArrow (S : CommonResolution F G x y) : ClosedArrow R Q' :=
  ⟨G.ext.obj S.obj, k'.obj b, S.snd, S.snd_mem⟩

/-- The object `w` resolves its images. -/
theorem exists_self (F : FunctorExtension i k) (G : FunctorExtension i k') {w : E}
    {x : F.base.obj w ⟶ F.base.obj w} {y : G.base.obj w ⟶ G.base.obj w} (hx : x = 𝟙 _)
    (hy : y = 𝟙 _) : ∃ S : CommonResolution F G x y, S.obj = i.obj w ∧
      ClosedIso S.fstArrow (.ofObj R (k.obj (F.base.obj w))) ∧
        ClosedIso S.sndArrow (.ofObj R (k'.obj (G.base.obj w))) := by
  subst hx hy
  exact ⟨self F G w, rfl, F.closedIso_iso w, G.closedIso_iso w⟩

section Union

variable [∀ w w', IsIso (i.μ w w')] (S : CommonResolution F G x y)
  (S' : CommonResolution F G x' y') (hx : closedDegZero C x) (hy : closedDegZero D y) {v : E}
  {j : tensorObj w w' ≅ v} (hj : closedDegZero E j.hom) {x'' : F.base.obj v ⟶ tensorObj a a'}
  (h₁ : F.base.μ w w' ≫ F.base.map j.hom ≫ x'' = tensorHom x x')
  {y'' : G.base.obj v ⟶ tensorObj b b'}
  (h₂ : G.base.μ w w' ≫ G.base.map j.hom ≫ y'' = tensorHom y y')

theorem closedIso_fstArrow_union [IsIso (k.μ a a')] {A A' : ClosedArrow R Q}
    (hA : ClosedIso S.fstArrow A) (hA' : ClosedIso S'.fstArrow A') :
    ClosedIso (S.union S' hx hy hj h₁ h₂).fstArrow (A.union A') :=
  (FunctorExtension.closedIso_unionHom S.fst_mem S'.fst_mem).trans (hA.tensor hA')

theorem closedIso_sndArrow_union [IsIso (k'.μ b b')] {A A' : ClosedArrow R Q'}
    (hA : ClosedIso S.sndArrow A) (hA' : ClosedIso S'.sndArrow A') :
    ClosedIso (S.union S' hx hy hj h₁ h₂).sndArrow (A.union A') :=
  (FunctorExtension.closedIso_unionHom S.snd_mem S'.snd_mem).trans (hA.tensor hA')

end Union

section Iso

variable (S : CommonResolution F G x y) {A : ClosedArrow R Q} (hA : ClosedIso S.fstArrow A)
  {B : ClosedArrow R Q'} (hB : ClosedIso S.sndArrow B)

include hA in
theorem isHomologyIso_leftComp_fst {Z : Q}
    (h : IsHomologyIso (d A.target Z) (d A.source Z) (Linear.leftComp R Z A.hom)) :
    IsHomologyIso (d (k.obj a) Z) (d (F.ext.obj S.obj) Z) (Linear.leftComp R Z S.fst) :=
  (ClosedArrow.isStable_leftComp Z).iso hA.symm h

include hA in
theorem isHomologyIso_rightComp_fst {W : Q}
    (h : IsHomologyIso (d W A.source) (d W A.target) (Linear.rightComp R W A.hom)) :
    IsHomologyIso (d W (F.ext.obj S.obj)) (d W (k.obj a)) (Linear.rightComp R W S.fst) :=
  (ClosedArrow.isStable_rightComp W).iso hA.symm h

include hB in
theorem isHomologyIso_leftComp_of_snd {Z : Q'}
    (h : IsHomologyIso (d (k'.obj b) Z) (d (G.ext.obj S.obj) Z) (Linear.leftComp R Z S.snd)) :
    IsHomologyIso (d B.target Z) (d B.source Z) (Linear.leftComp R Z B.hom) :=
  (ClosedArrow.isStable_leftComp Z).iso hB h

include hB in
theorem isHomologyIso_rightComp_of_snd {W : Q'}
    (h : IsHomologyIso (d W (G.ext.obj S.obj)) (d W (k'.obj b)) (Linear.rightComp R W S.snd)) :
    IsHomologyIso (d W B.source) (d W B.target) (Linear.rightComp R W B.hom) :=
  (ClosedArrow.isStable_rightComp W).iso hB h

end Iso

section Transport

variable (S : CommonResolution F G x y) {p : P → Prop} (hS : p S.obj) (hw : p (i.obj w))

include hS hw

/-- **Morphisms from a common resolution.** -/
theorem isHomologyIso_leftComp
    {ρ : ∀ X, Submodule R ((F.ext.obj X ⟶ k.obj a') × (G.ext.obj X ⟶ k'.obj b'))}
    (hρ : IsCorrespondence F.ext.toFunctor G.ext.toFunctor p ρ)
    (hk : ∀ a a', Function.Bijective (k.map : (a ⟶ a') → _))
    (hk' : ∀ b b', Function.Bijective (k'.map : (b ⟶ b') → _))
    (h₁ : IsHomologyIso (d (k.obj a) (k.obj a')) (d (F.ext.obj S.obj) (k.obj a'))
      (Linear.leftComp R (k.obj a') S.fst))
    (h₂ : ∀ g : a ⟶ a', d a a' g = 0 → ∃ f : b ⟶ b', d b b' f = 0 ∧
      ((F.iso w).hom ≫ k.map (x ≫ g), (G.iso w).hom ≫ k'.map (y ≫ f)) ∈ ρ (i.obj w))
    (h₃ : ∀ g : a ⟶ a', d a a' g = 0 → x ≫ g ∈ LinearMap.range (d _ _) →
      g ∈ LinearMap.range (d a a'))
    (h₄ : ∀ f : b ⟶ b', d b b' f = 0 → y ≫ f ∈ LinearMap.range (d _ _) →
      f ∈ LinearMap.range (d b b')) :
    IsHomologyIso (d (k'.obj b) (k'.obj b')) (d (G.ext.obj S.obj) (k'.obj b'))
      (Linear.leftComp R (k'.obj b') S.snd) := by
  have hd {g : a ⟶ a'} (hg : d _ _ (k.map g) = 0) : d _ _ g = 0 :=
    (hk _ _).1 ((k.map_d g).trans (hg.trans (map_zero
      (LeftModule.restrictScalarsMonoidalMap k a a')).symm))
  have hd' {f : b ⟶ b'} (hf : d _ _ (k'.map f) = 0) : d _ _ f = 0 :=
    (hk' _ _).1 ((k'.map_d f).trans (hf.trans (map_zero
      (LeftModule.restrictScalarsMonoidalMap k' b b')).symm))
  refine IsCorrespondence.isHomologyIso_leftComp hS S.unit_mem.2 S.fst_mem S.snd_mem hρ hw h₁
    (fun g hg => ?_) (fun g hg h => ?_) fun f hf h => ?_
  · obtain ⟨g, rfl⟩ := (hk _ _).2 g
    obtain ⟨f, hf, h⟩ := h₂ g (hd hg)
    refine ⟨k'.map f, k'.d_map_eq_zero hf, ?_⟩
    simpa using add_mem ((hρ.isHomologyRelation hw).mem (S.extends_fst.comp_map (hd hg))
      (S.extends_snd.comp_map hf)) h
  · obtain ⟨g, rfl⟩ := (hk _ _).2 g
    obtain ⟨u, hu⟩ := h₃ g (hd hg) ((S.extends_fst.comp_map_mem_range_iff hk (hd hg)).1 h)
    exact ⟨k.map u, by rw [← k.map_d, hu]⟩
  · obtain ⟨f, rfl⟩ := (hk' _ _).2 f
    obtain ⟨u, hu⟩ := h₄ f (hd' hf) ((S.extends_snd.comp_map_mem_range_iff hk' (hd' hf)).1 h)
    exact ⟨k'.map u, by rw [← k'.map_d, hu]⟩

/-- **Morphisms to a common resolution.** -/
theorem isHomologyIso_rightComp
    {ρ : ∀ X, Submodule R ((F.ext.obj X ⟶ k.obj a) × (G.ext.obj X ⟶ k'.obj b))}
    (hρ : IsCorrespondence F.ext.toFunctor G.ext.toFunctor p ρ)
    (hk : ∀ a a', Function.Bijective (k.map : (a ⟶ a') → _))
    (h₁ : IsHomologyIso (d (k.obj a) (k.obj a)) (d (F.ext.obj S.obj) (k.obj a))
      (Linear.leftComp R (k.obj a) S.fst))
    (h₂ : ∀ g : a ⟶ a, d a a g = 0 → x ≫ g ∈ LinearMap.range (d _ _) →
      g ∈ LinearMap.range (d a a))
    (h₃ : ((F.iso w).hom ≫ k.map x, (G.iso w).hom ≫ k'.map y) ∈ ρ (i.obj w)) {W : P} (hW : p W)
    (hF : IsHomologyIso (d W S.obj) (d _ _) (LeftModule.restrictScalarsMonoidalMap F.ext W S.obj))
    (hG : IsHomologyIso (d W S.obj) (d _ _) (LeftModule.restrictScalarsMonoidalMap G.ext W S.obj))
    (h₄ : IsHomologyIso (d (F.ext.obj W) (F.ext.obj S.obj)) (d (F.ext.obj W) (k.obj a))
      (Linear.rightComp R (F.ext.obj W) S.fst)) :
    IsHomologyIso (d (G.ext.obj W) (G.ext.obj S.obj)) (d (G.ext.obj W) (k'.obj b))
      (Linear.rightComp R (G.ext.obj W) S.snd) := by
  refine hρ.isHomologyIso_rightComp S.snd_mem hW (hρ.mem_of_comp hS S.unit_mem.2 S.fst_mem S.snd_mem
    hw ?_ h₁ fun g hg h => ?_) hF hG S.fst_mem.2 h₄
  · simpa using add_mem ((hρ.isHomologyRelation hw).mem S.extends_fst S.extends_snd) h₃
  · obtain ⟨g, rfl⟩ := (hk _ _).2 g
    have hg' : d _ _ g = 0 := (hk _ _).1 ((k.map_d g).trans (hg.trans (map_zero
      (LeftModule.restrictScalarsMonoidalMap k a a)).symm))
    obtain ⟨u, hu⟩ := h₂ g hg' ((S.extends_fst.comp_map_mem_range_iff hk hg').1 h)
    exact ⟨k.map u, by rw [← k.map_d, hu]⟩

end Transport

/-- A closed morphism from the image of an object to `a` that induces a quasi-isomorphism on the
morphisms from `w` belongs to a common resolution. -/
theorem exists_fstArrow_eq {X : P} {A : F.ext.obj X ⟶ k.obj a} (hA : closedDegZero Q A)
    {p : P → Prop} (hX : p X) (hw : p (i.obj w)) (hx : closedDegZero C x) (hy : closedDegZero D y)
    {ρ : ∀ X, Submodule R ((F.ext.obj X ⟶ k.obj a) × (G.ext.obj X ⟶ k'.obj b))}
    (hρ : IsCorrespondence F.ext.toFunctor G.ext.toFunctor p ρ)
    (h₁ : IsHomologyIso (d (F.ext.obj (i.obj w)) (F.ext.obj X)) (d (F.ext.obj (i.obj w)) (k.obj a))
      (Linear.rightComp R (F.ext.obj (i.obj w)) A))
    (hF : IsHomologyIso (d (i.obj w) X) (d _ _)
      (LeftModule.restrictScalarsMonoidalMap F.ext (i.obj w) X))
    (h₂ : ((F.iso w).hom ≫ k.map x, (G.iso w).hom ≫ k'.map y) ∈ ρ (i.obj w)) :
    ∃ S : CommonResolution F G x y, S.obj = X ∧ S.fstArrow = ⟨F.ext.obj X, k.obj a, A, hA⟩ := by
  have hx' := (closedDegZero Q).comp_mem _ _ (F.iso_mem w) (k.closedDegZero_map hx)
  have hy' := (closedDegZero Q').comp_mem _ _ (G.iso_mem w) (k'.closedDegZero_map hy)
  obtain ⟨v, hv, hvx⟩ := h₁.2.2 _ hx'.2
  obtain ⟨t, ht, htv⟩ := hF.2.2 v hv
  obtain ⟨B, hB⟩ := (hρ.isHomologyRelation hX).exists_right hA.2
  let t₀ : i.obj w ⟶ X := DirectSum.decompose (homDeg _ _) t 0
  have ht₀ : closedDegZero P t₀ := closedDegZero_decompose ht
  let B₀ : G.ext.obj X ⟶ k'.obj b := DirectSum.decompose (homDeg _ _) B 0
  have hB₀ : closedDegZero Q' B₀ := closedDegZero_decompose ((hρ.isHomologyRelation hX).closed hB).2
  have hA₀ : F.Extends x t₀ A := by
    have e : F.ext.map t₀ ≫ A = DirectSum.decompose (homDeg (R := R) _ _) (F.ext.map t ≫ A) 0 :=
      decompose_map (Linear.rightComp R _ A ∘ₗ LeftModule.restrictScalarsMonoidalMap F.ext _ _)
        (fun h => comp_mem_of_right (F.ext.map_mem h) hA.1) t 0
    rw [FunctorExtension.Extends, e, ← DirectSum.decompose_of_mem_same (homDeg (R := R) _ _) hx'.1]
    exact .decompose (.symm (AreHomologous.trans (g := v ≫ A) hvx
      (AreHomologous.comp_right (f' := F.ext.map t) htv hA.1 hA.2)))
  refine ⟨⟨X, t₀, ht₀, A, hA, hA₀, B₀, hB₀, ?_⟩, rfl, rfl⟩
  have e : G.ext.map t₀ ≫ B₀ = DirectSum.decompose (homDeg (R := R) _ _) (G.ext.map t₀ ≫ B) 0 :=
    decompose_map (Linear.leftComp R _ (G.ext.map t₀))
      (fun h => comp_mem_of_left (G.ext.closedDegZero_map ht₀).1 h) B 0
  rw [FunctorExtension.Extends, e, ← DirectSum.decompose_of_mem_same (homDeg (R := R) _ _) hy'.1]
  exact AreHomologous.decompose
    (((hρ.isHomologyRelation hw).sub_mem_range_iff (hρ.comp ht₀.2 hB) h₂).1 hA₀)

end CommonResolution

end CategoryTheory
