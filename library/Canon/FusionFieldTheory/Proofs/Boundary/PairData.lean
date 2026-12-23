/-
Readings of tensor categories with labelled pairs for their products.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingConj
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Readings with labelled pairs

A reading with an object over two labels for every Deligne product of tensor categories, joined
to the three read categories by invertible 1-morphisms along which the external products of
bimodule categories and the exchanges of factors are images of 1-morphisms, keeps these data when
it is pushed along a map of targets and when it is conjugated by equivalences of its objects.

## Main definitions and results

* `FusionFieldTheory.Boundary.ProductPairs`: the data.
* `FusionFieldTheory.Boundary.nonempty_productPairs`: those of a presentation.
* `FusionFieldTheory.Boundary.ProductPairs.map`, `FusionFieldTheory.Boundary.ProductPairs.conj`.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe u

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hT : IsSymmetricMonoidalComplete T}
  {k : Type} [Field k]

/-- Labelled pairs of the Deligne products read by `R`: objects over two labels with invertible
1-morphisms to the read categories, along which external products and exchanges are images. -/
structure ProductPairs (R : TCReading k (LabelBicat hT oneLabel)) where
  /-- The object over two labels of a product. -/
  pair {C D E : FinTensorCat.{0, 0, 1} k} : FinTensorCat.Product C D E → LabelBicat hT twoLabel
  /-- The connection of the first factor. -/
  fst {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E) :
    (labelMap hT fstLabel).obj (pair P) ⟶ R.pt C
  /-- The connection of the second factor. -/
  snd {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E) :
    (labelMap hT sndLabel).obj (pair P) ⟶ R.pt D
  /-- The connection of the product. -/
  fold {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E) :
    (labelMap hT gammaFold).obj (pair P) ⟶ R.pt E
  /-- The connections are invertible. -/
  invertible {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E) :
    IsInvertible (fst P) ∧ IsInvertible (snd P) ∧ IsInvertible (fold P)
  /-- External products are images of 1-morphisms of pairs. -/
  squares {C C' D D' E E' : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C C'}
    {N : FinBimodCat k D D'} {P : FinTensorCat.Product C D E}
    {P' : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'} :
    FinBimodCat.ExternalProduct M N P P' Q → ∃ f : pair P ⟶ pair P',
      Nonempty ((labelHom hT fstLabel rfl rfl).obj f ≫ fst P' ≅ fst P ≫ R.one M) ∧
      Nonempty ((labelHom hT sndLabel rfl rfl).obj f ≫ snd P' ≅ snd P ≫ R.one N) ∧
      Nonempty ((labelHom hT gammaFold rfl rfl).obj f ≫ fold P' ≅ fold P ≫ R.one Q)
  /-- Exchanges of factors are images of 1-morphisms out of exchanged pairs. -/
  flips {C D E : FinTensorCat.{0, 0, 1} k} {P : FinTensorCat.Product C D E}
    {P' : FinTensorCat.Product D C E} : P.IsFlip P' →
    ∃ e : (labelMap hT TensorObj.swapLabel).obj (pair P) ⟶ pair P',
      Nonempty ((labelHom hT fstLabel (labelMap_obj_comp hT (h := sndLabel)
        (SegalGamma.hom_ext (by decide +revert)) (pair P)).symm rfl).obj e ≫ fst P' ≅ snd P) ∧
      Nonempty ((labelHom hT sndLabel (labelMap_obj_comp hT (h := fstLabel)
        (SegalGamma.hom_ext (by decide +revert)) (pair P)).symm rfl).obj e ≫ snd P' ≅ fst P) ∧
      Nonempty ((labelHom hT gammaFold (labelMap_obj_comp hT (h := gammaFold)
        (SegalGamma.hom_ext (by decide +revert)) (pair P)).symm rfl).obj e ≫ fold P' ≅ fold P)

/-- A presentation has labelled pairs of products. -/
theorem nonempty_productPairs {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} [PerfectField k]
    (P : TCPresentation k A) (hC : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)) :
    Nonempty (ProductPairs (labelReading P hC)) := by
  obtain ⟨p, a, b, c, hinv, hS, hB⟩ := exists_productPairs P hC
  exact ⟨⟨p, a, b, c, hinv, hS, hB⟩⟩

namespace ProductPairs

variable {R : TCReading k (LabelBicat hT oneLabel)} (p : ProductPairs R)

section Conj

variable {x : FinTensorCat.{0, 0, 1} k → LabelBicat hT oneLabel}
  (e : ∀ C : FinTensorCat.{0, 0, 1} k, Bicategory.Equivalence (R.pt C) (x C))

/-- A square of connections keeps commuting after the conjugation. -/
theorem nonempty_conj_square {C D : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C D}
    {a b : LabelBicat hT oneLabel} {f : a ⟶ b} {α : a ⟶ R.pt C} {β : b ⟶ R.pt D}
    (h : Nonempty (f ≫ β ≅ α ≫ R.one M)) :
    Nonempty (f ≫ β ≫ (e D).hom ≅ (α ≫ (e C).hom) ≫ (R.conj e).one M) :=
  h.map fun i => (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso α (TCReading.cancelIso (e C) _).symm ≪≫ (α_ _ _ _).symm

/-- The labelled pairs of the conjugated reading. -/
def conj : ProductPairs (R.conj e) where
  pair := p.pair
  fst P := p.fst P ≫ (e _).hom
  snd P := p.snd P ≫ (e _).hom
  fold P := p.fold P ≫ (e _).hom
  invertible P :=
    have h := fun C => isInvertible_iff_exists_equivalence.2 ⟨e C, rfl⟩
    ⟨(p.invertible P).1.comp (h _), (p.invertible P).2.1.comp (h _),
      (p.invertible P).2.2.comp (h _)⟩
  squares Z := by
    obtain ⟨f, h₀, h₁, h₂⟩ := p.squares Z
    exact ⟨f, nonempty_conj_square e h₀, nonempty_conj_square e h₁, nonempty_conj_square e h₂⟩
  flips hP := by
    obtain ⟨f, ⟨i₀⟩, ⟨i₁⟩, ⟨i₂⟩⟩ := p.flips hP
    exact ⟨f, ⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i₀ _⟩,
      ⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i₁ _⟩,
      ⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i₂ _⟩⟩

end Conj

section Map

variable {T' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hT' : IsSymmetricMonoidalComplete T'}
  (F : T ⟶ T')

/-- The image of a connection. Its ends are free, so that unfolding it compares no two objects. -/
def mapConn {a c : LabelBicat hT oneLabel} {a' : LabelBicat hT' oneLabel}
    (ha : (targetMap hT hT' F oneLabel).obj a = a') (β : a ⟶ c) :
    a' ⟶ (targetMap hT hT' F oneLabel).obj c :=
  (targetHom F ha rfl).obj β

/-- The image of an invertible connection is invertible. -/
theorem isInvertible_mapConn {a c : LabelBicat hT oneLabel} {a' : LabelBicat hT' oneLabel}
    (ha : (targetMap hT hT' F oneLabel).obj a = a') {β : a ⟶ c} (h : IsInvertible β) :
    IsInvertible (mapConn F ha β) :=
  isInvertible_targetHom F ha rfl h

/-- A composite with an image of a 1-morphism of pairs, in the image of the target. The objects
are free, so that no two labelled images of a pair are compared. -/
theorem nonempty_map_image (g : twoLabel ⟶ oneLabel) {x y : LabelBicat hT twoLabel}
    {a b c : LabelBicat hT oneLabel} (hx : (labelMap hT g).obj x = a)
    (hy : (labelMap hT g).obj y = b) (f : x ⟶ y) {β : b ⟶ c} {γ : a ⟶ c}
    (h : Nonempty ((labelHom hT g hx hy).obj f ≫ β ≅ γ))
    {x' y' : LabelBicat hT' twoLabel} (hx' : (targetMap hT hT' F twoLabel).obj x = x')
    (hy' : (targetMap hT hT' F twoLabel).obj y = y') {a' b' : LabelBicat hT' oneLabel}
    (ha : (targetMap hT hT' F oneLabel).obj a = a') (hb : (targetMap hT hT' F oneLabel).obj b = b')
    (hxa : (labelMap hT' g).obj x' = a') (hyb : (labelMap hT' g).obj y' = b') :
    Nonempty ((labelHom hT' g hxa hyb).obj ((targetHom F hx' hy').obj f) ≫
        mapConn F hb β ≅
      mapConn F ha γ) :=
  h.map fun i =>
    Bicategory.whiskerRightIso
        ((targetHomLabel F g hx' hy' hx hy ha hb hxa hyb).app f).symm _ ≪≫
      ((targetHomCompNat F ha hb rfl).app (_, β)).symm ≪≫
      (targetHom F ha rfl).mapIso i

/-- The image of a labelled image of an object over two labels is that of its image. -/
theorem targetMap_labelMap_obj (g : twoLabel ⟶ oneLabel) {x : LabelBicat hT twoLabel}
    {x' : LabelBicat hT' twoLabel} (h : (targetMap hT hT' F twoLabel).obj x = x') :
    (targetMap hT hT' F oneLabel).obj ((labelMap hT g).obj x) = (labelMap hT' g).obj x' :=
  (labelMap_obj_targetMap F g x).symm.trans (congrArg (labelMap hT' g).obj h)

variable [∀ a b, ((targetMap hT hT' F oneLabel).mapFunctor a b).Full]
  [∀ a b, ((targetMap hT hT' F oneLabel).mapFunctor a b).Faithful]

/-- A map of targets carries a square of connections. -/
theorem nonempty_map_square (g : twoLabel ⟶ oneLabel) {x y : LabelBicat hT twoLabel}
    {a b : LabelBicat hT oneLabel} (hx : (labelMap hT g).obj x = a)
    (hy : (labelMap hT g).obj y = b) {f : x ⟶ y} {C D : FinTensorCat.{0, 0, 1} k}
    {M : FinBimodCat k C D} {α : a ⟶ R.pt C} {β : b ⟶ R.pt D}
    (h : Nonempty ((labelHom hT g hx hy).obj f ≫ β ≅ α ≫ R.one M))
    {x' y' : LabelBicat hT' twoLabel} (hx' : (targetMap hT hT' F twoLabel).obj x = x')
    (hy' : (targetMap hT hT' F twoLabel).obj y = y') {a' b' : LabelBicat hT' oneLabel}
    (ha : (targetMap hT hT' F oneLabel).obj a = a') (hb : (targetMap hT hT' F oneLabel).obj b = b')
    (hxa : (labelMap hT' g).obj x' = a') (hyb : (labelMap hT' g).obj y' = b') :
    Nonempty ((labelHom hT' g hxa hyb).obj ((targetHom F hx' hy').obj f) ≫
        mapConn F hb β ≅
      mapConn F ha α ≫ (R.push (targetMap hT hT' F oneLabel)).one M) :=
  (nonempty_map_image F g hx hy f h hx' hy' ha hb hxa hyb).map
    fun i => i ≪≫ (targetHomCompNat F ha rfl rfl).app (α, R.one M)

section
variable (q : ∀ {C D E : FinTensorCat.{0, 0, 1} k},
      FinTensorCat.Product C D E → LabelBicat hT' twoLabel)
    (hq : ∀ {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E),
      (targetMap hT hT' F twoLabel).obj (p.pair P) = q P)

/-- The pushed connection of the first factor. -/
def mapFst {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E) :
    (labelMap hT' fstLabel).obj (q P) ⟶ (R.push (targetMap hT hT' F oneLabel)).pt C :=
  mapConn F (targetMap_labelMap_obj F fstLabel (hq P)) (p.fst P)

/-- The pushed connection of the second factor. -/
def mapSnd {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E) :
    (labelMap hT' sndLabel).obj (q P) ⟶ (R.push (targetMap hT hT' F oneLabel)).pt D :=
  mapConn F (targetMap_labelMap_obj F sndLabel (hq P)) (p.snd P)

/-- The pushed connection of the product. -/
def mapFold {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E) :
    (labelMap hT' gammaFold).obj (q P) ⟶ (R.push (targetMap hT hT' F oneLabel)).pt E :=
  mapConn F (targetMap_labelMap_obj F gammaFold (hq P)) (p.fold P)
end

/-- The labelled pairs pushed along a map of targets, with images `q` of the pairs; as `q` is
abstract, no two labelled images of a pair are compared. The `@` keep the fields free of
redexes, which the kernel would unfold to the cells. -/
def mapOf (q : ∀ {C D E : FinTensorCat.{0, 0, 1} k},
      FinTensorCat.Product C D E → LabelBicat hT' twoLabel)
    (hq : ∀ {C D E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C D E),
      (targetMap hT hT' F twoLabel).obj (p.pair P) = q P) :
    ProductPairs (R.push (targetMap hT hT' F oneLabel)) where
  pair := @q
  fst := @(@mapFst _ _ _ _ _ p _ _ F _ _ @q @hq)
  snd := @(@mapSnd _ _ _ _ _ p _ _ F _ _ @q @hq)
  fold := @(@mapFold _ _ _ _ _ p _ _ F _ _ @q @hq)
  invertible P := ⟨isInvertible_mapConn F _ (p.invertible P).1,
    isInvertible_mapConn F _ (p.invertible P).2.1,
    isInvertible_mapConn F _ (p.invertible P).2.2⟩
  squares Z := by
    obtain ⟨f, h₀, h₁, h₂⟩ := p.squares Z
    exact ⟨_, nonempty_map_square F fstLabel rfl rfl h₀ (hq _) (hq _) _ _ _ _,
      nonempty_map_square F sndLabel rfl rfl h₁ (hq _) (hq _) _ _ _ _,
      nonempty_map_square F gammaFold rfl rfl h₂ (hq _) (hq _) _ _ _ _⟩
  flips {C D E P P'} hP := by
    obtain ⟨f, h₀, h₁, h₂⟩ := p.flips hP
    have he := (labelMap_obj_targetMap F TensorObj.swapLabel (p.pair P)).symm.trans
      (congrArg (labelMap hT' TensorObj.swapLabel).obj (hq P))
    exact ⟨(targetHom F he (hq P')).obj f,
      nonempty_map_image F fstLabel _ rfl f h₀ he (hq P') _ _ _ _,
      nonempty_map_image F sndLabel _ rfl f h₁ he (hq P') _ _ _ _,
      nonempty_map_image F gammaFold _ rfl f h₂ he (hq P') _ _ _ _⟩

/-- The labelled pairs pushed along a map of targets. -/
def map : ProductPairs (R.push (targetMap hT hT' F oneLabel)) :=
  p.mapOf F (fun P => (targetMap hT hT' F twoLabel).obj (p.pair P)) fun _ => rfl

end Map

end ProductPairs

end FusionFieldTheory.Boundary
