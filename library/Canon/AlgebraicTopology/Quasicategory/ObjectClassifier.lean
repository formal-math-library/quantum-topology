import Canon.AlgebraicTopology.Quasicategory.ProperSmooth
import Canon.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.AlgebraicTopology.Quasicategory.Cocartesian
/-!
# The object classifier

The simplicial set that classifies maps with small fibres, its pointed form, the part that
classifies left fibrations with the universal left fibration over it, and small and locally small
quasi-categories.
-/

universe v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplexCategory

namespace SSet

namespace ObjectClassifier

/-- An `n`-simplex of the object classifier: a `U`-small `X = fam id → Δⁿ` with a chosen pullback
`fam f → Δᵐ` along every `f : Δᵐ → Δⁿ` and the comparison maps between them.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-object-classifier. -/
structure Simplex (n : SimplexCategory) : Type (v + 1) where
  /-- The chosen pullback `f^*X`; `fam OrderHom.id` is `X`. -/
  fam : ∀ {m : ℕ}, (Fin (m + 1) →o Fin (n.len + 1)) → SSet.{v}
  /-- The structure map `f^*X → Δᵐ`. -/
  hom : ∀ {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)), fam f ⟶ Δ[m]
  /-- The comparison map `(f ∘ h)^*X → f^*X`. -/
  cmp : ∀ {k m : ℕ} (h : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (n.len + 1)),
    fam (f.comp h) ⟶ fam f
  /-- Each comparison square is Cartesian. -/
  isPullback : ∀ {k m : ℕ} (h : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (n.len + 1)),
    IsPullback (cmp h f) (hom (f.comp h)) (hom f) (SSet.stdSimplex.map (mkHom h))
  /-- The pullback along an identity is the identity square. -/
  cmp_id : ∀ {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)), cmp OrderHom.id f = 𝟙 (fam f)
  /-- The comparison maps compose. -/
  cmp_comp : ∀ {j k m : ℕ} (h' : Fin (j + 1) →o Fin (k + 1)) (h : Fin (k + 1) →o Fin (m + 1))
    (f : Fin (m + 1) →o Fin (n.len + 1)), cmp h' (f.comp h) ≫ cmp h f = cmp (h.comp h') f

/-- The face or degeneracy `g^*` of `U`: it reindexes the chosen pullbacks by `f ↦ g ∘ f`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-object-classifier. -/
def Simplex.restrict {k n : SimplexCategory} (g : k ⟶ n) (σ : Simplex.{v} n) : Simplex.{v} k where
  fam f := σ.fam (g.toOrderHom.comp f)
  hom f := σ.hom (g.toOrderHom.comp f)
  cmp h f := σ.cmp h (g.toOrderHom.comp f)
  isPullback h f := σ.isPullback h (g.toOrderHom.comp f)
  cmp_id _ := σ.cmp_id _
  cmp_comp h' h _ := σ.cmp_comp h' h _

/-- An `n`-simplex of the pointed object classifier: an `n`-simplex of `U` with a section
`s : Δⁿ → X`, which is recorded through its pullbacks `Δᵐ → f^*X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-pointed-object-classifier. -/
structure PointedSimplex (n : SimplexCategory) extends Simplex.{v} n where
  /-- The pulled-back section `Δᵐ → f^*X`. -/
  sec : ∀ {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)), Δ[m] ⟶ fam f
  /-- It is a section of `f^*X → Δᵐ`. -/
  sec_hom : ∀ {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)), sec f ≫ hom f = 𝟙 _
  /-- The sections are compatible with the comparison maps. -/
  sec_cmp : ∀ {k m : ℕ} (h : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (n.len + 1)),
    sec (f.comp h) ≫ cmp h f = SSet.stdSimplex.map (mkHom h) ≫ sec f

/-- The face or degeneracy `g^*` of `U•`, which reindexes by `f ↦ g ∘ f`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-pointed-object-classifier. -/
def PointedSimplex.restrict {k n : SimplexCategory} (g : k ⟶ n) (σ : PointedSimplex.{v} n) :
    PointedSimplex.{v} k where
  toSimplex := σ.toSimplex.restrict g
  sec f := σ.sec (g.toOrderHom.comp f)
  sec_hom _ := σ.sec_hom _
  sec_cmp h _ := σ.sec_cmp h _

end ObjectClassifier

open ObjectClassifier

/-- The object classifier `U`: its `n`-simplices are the maps `X → Δⁿ` with `U`-small fibres,
together with chosen `U`-small pullbacks along every `Δᵐ → Δⁿ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-object-classifier. -/
def objectClassifier : SSet.{v + 1} where
  obj n := Simplex.{v} n.unop
  map g := TypeCat.ofHom (Simplex.restrict g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pointed object classifier `U•`: the `n`-simplices of `U` with a section of `X → Δⁿ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-pointed-object-classifier. -/
def pointedObjectClassifier : SSet.{v + 1} where
  obj n := PointedSimplex.{v} n.unop
  map g := TypeCat.ofHom (PointedSimplex.restrict g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map `π : U• → U` that forgets the section.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-pointed-object-classifier. -/
def pointedObjectClassifier.forget : pointedObjectClassifier.{v} ⟶ objectClassifier.{v} where
  app _ := TypeCat.ofHom PointedSimplex.toSimplex
  naturality _ _ _ := rfl

/-- The classifying object `S ⊆ U` for left fibrations: the simplices of `U` whose chosen pullbacks
are left fibrations (equivalently, whose `X → Δⁿ` is one).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ); Kapulkin–Lumsdaine, The simplicial model of univalent foundations,
arXiv:1211.2851, 2.1; Cisinski–Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 3.2.
Catalogue: ht-con-classifying-object-for-left-fibrations. -/
def leftFibrationClassifier : objectClassifier.{v}.Subcomplex where
  obj n := Set.ofPred fun σ : Simplex.{v} n.unop ↦
    ∀ {m : ℕ} (f : Fin (m + 1) →o Fin (n.unop.len + 1)), IsLeftFibration (σ.hom f)
  map _ _ hσ := fun _ ↦ hσ _

/-- The universal left fibration `p^univ : S• → S`, the pullback of `π : U• → U` along `S ⊆ U`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.2.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition 3.1; Proposition 3.4.
Catalogue: ht-con-universal-left-fibration. -/
noncomputable def universalLeftFibration :
    pullback pointedObjectClassifier.forget.{v} leftFibrationClassifier.{v}.ι ⟶
      (leftFibrationClassifier.{v} : SSet.{v + 1}) :=
  pullback.snd _ _

/-- `F : Y → U` classifies `f : X → Y`: there is a Cartesian square with `π : U• → U`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.5.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, Lemma
3.9 and the sentence after it.
Catalogue: ht-def-classifying-map. -/
def IsClassifyingMap {X Y : SSet.{v + 1}} (F : Y ⟶ objectClassifier.{v}) (f : X ⟶ Y) : Prop :=
  ∃ g : X ⟶ pointedObjectClassifier.{v}, IsPullback g f pointedObjectClassifier.forget F

/-- `f : X → Y` has `U`-small fibres: some `F : Y → U` classifies it.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.5.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, Lemma
3.9 and the sentence after it.
Catalogue: ht-def-morphism-with-small-fibres. -/
def HasSmallFibres {X Y : SSet.{v + 1}} (f : X ⟶ Y) : Prop :=
  ∃ F : Y ⟶ objectClassifier.{v}, IsClassifyingMap F f

/-- An ∞-category `A` is locally `U`-small if its twisted diagonal is isomorphic in
`LFib(Aᵒᵖ × A)` to a left fibration with `U`-small fibres.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.7.1.
See more: Lurie, Kerodon, Definition 4.7.8.1 (Tag 03TP); Definition 8.3.3.1, Proposition 8.3.3.2 (Tag
03N2).
Catalogue: ht-def-locally-small-category. -/
def IsLocallySmallCategory (A : SSet.{v + 1}) : Prop :=
  A.Quasicategory ∧ ∃ Y : Over (A.op ⊗ A), IsLeftFibration Y.hom ∧ HasSmallFibres.{v} Y.hom ∧
    Nonempty ((weakEquivalencesOver leftFibrationClass (A.op ⊗ A)).Q.obj
      (Over.mk A.twistedDiagonal) ≅ (weakEquivalencesOver leftFibrationClass (A.op ⊗ A)).Q.obj Y)

/-- An ∞-category is `U`-small if its underlying simplicial set is: each `Aₙ` is `U`-small.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 5.7.2.
See more: Lurie, Kerodon, Definition 4.7.4.1 (Tag 03S2); Proposition 4.7.4.9 (Tag 03SA).
Catalogue: ht-def-u-small-category. -/
def IsSmallCategory (A : SSet.{w}) : Prop :=
  A.Quasicategory ∧ ∀ n : SimplexCategoryᵒᵖ, Small.{v} (A.obj n)

/-- A simplicial set `A` is locally `U`-small if it admits a weak categorical equivalence `A → B`
to a locally `U`-small ∞-category.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.1.18.
See more: Lurie, Kerodon, Definition 4.7.8.1 (Tag 03TP).
Catalogue: ht-def-locally-u-small-simplicial-set. -/
def IsLocallySmall (A : SSet.{v + 1}) : Prop :=
  ∃ (B : SSet.{v + 1}) (f : A ⟶ B), IsWeakCategoricalEquivalence f ∧ B.IsLocallySmallCategory

end SSet
