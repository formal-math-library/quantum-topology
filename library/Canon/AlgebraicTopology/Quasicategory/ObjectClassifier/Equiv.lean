import Canon.AlgebraicTopology.Quasicategory.Joyal
import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.AlgebraicTopology.Quasicategory.Cocartesian

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

variable {A : SSet.{u}}

/-- The relative internal Hom `π_{X,Y} : Hom_A(X, Y) → A`, that is `p_* p^* (Y, q)` for `p : X → A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.7.
See more: Kapulkin and Lumsdaine, The simplicial model of univalent foundations (after Voevodsky),
arXiv:1211.2851, Definition 3.2.1.
Catalogue: ht-con-relative-internal-hom-of-two-objects-over-a. -/
noncomputable def overInternalHom (X Y : Over A) : Over A :=
  (pushforward X.hom).obj ((Over.pullback X.hom).obj Y)

/-- The map `c → Hom_A(X, Y) = p_* p^* Y` over `A` that classifies a map `c^* X → c^* Y` over `K`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.7.
See more: Kapulkin and Lumsdaine, The simplicial model of univalent foundations (after Voevodsky),
arXiv:1211.2851, Definition 3.2.1.
Catalogue: ht-con-relative-internal-hom-of-two-objects-over-a. -/
noncomputable def overInternalHom.transpose {K : SSet.{u}} (c : K ⟶ A) {X Y : Over A}
    (φ : (Over.pullback c).obj X ⟶ (Over.pullback c).obj Y) :
    Over.mk c ⟶ (pushforward X.hom).obj ((Over.pullback X.hom).obj Y) :=
  (pullbackPushforwardAdj X.hom).homEquiv _ _ <| Over.homMk
    (pullback.lift ((pullbackSymmetry c X.hom).hom ≫ φ.left ≫ pullback.fst Y.hom c)
      (pullback.snd c X.hom) (by
        have hw : φ.left ≫ pullback.snd Y.hom c = pullback.snd X.hom c := Over.w φ
        erw [Category.assoc, Category.assoc, pullback.condition (f := Y.hom), reassoc_of% hw,
          pullbackSymmetry_hom_comp_snd_assoc, pullback.condition]))
    (pullback.lift_snd _ _ _)

/-- `f : X → Y` over `A` is locally a weak categorical equivalence over `A` if its base change
along every `Δⁿ → A` is a weak categorical equivalence.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.3.10.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-locally-a-weak-categorical-equivalence-over-a. -/
def IsLocallyWeakCategoricalEquivalence {X Y : Over A} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (a : Δ[n] ⟶ A),
    modelCategoryJoyal.weakCategoricalEquivalences ((Over.pullback a).map f).left

/-- The map `K ×_A X → K ×_A Y` over `K` of a section `x` of `Hom_A(X, Y)` over `x.1 : K → A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Kapulkin–Lumsdaine, The simplicial model of univalent foundations, arXiv:1211.2851, 3.2.
Catalogue: ht-con-subobject-of-fibrewise-equivalence-sections-inside-the-relat. -/
noncomputable def overInternalHom.totalMap {X Y : Over A} {K : SSet.{u}}
    (x : OverPushforward.Sect X.hom ((Over.pullback X.hom).obj Y) K) :
    Over.mk (pullback.fst x.1 X.hom) ⟶ Over.mk (pullback.fst x.1 Y.hom) :=
  Over.homMk (pullback.lift (pullback.fst _ _) (x.2.left ≫ pullback.fst _ _) (by
    have hw : x.2.left ≫ pullback.snd Y.hom X.hom = pullback.snd x.1 X.hom := Over.w x.2
    erw [Category.assoc, pullback.condition (f := Y.hom), reassoc_of% hw, pullback.condition]))
    (pullback.lift_fst _ _ _)

/-- `Eq_A(X, Y) ⊆ Hom_A(X, Y)`: a simplex `x` over `Δⁿ → A` lies in it if, for every `Δᵐ → Δⁿ`,
the restriction of `x` has a weak categorical equivalence `Δᵐ ×_A X → Δᵐ ×_A Y` as total map.
Equivalently, the map `Δⁿ ×_A X → Δⁿ ×_A Y` is locally a weak categorical equivalence over `Δⁿ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Kapulkin–Lumsdaine, The simplicial model of univalent foundations, arXiv:1211.2851, 3.2.
Catalogue: ht-con-subobject-of-fibrewise-equivalence-sections-inside-the-relat. -/
noncomputable def fiberwiseEquivalenceSubcomplex (X Y : Over A) :
    ((pushforward X.hom).obj ((Over.pullback X.hom).obj Y)).left.Subcomplex where
  obj n := {x | ∀ (m : SimplexCategory) (θ : m ⟶ n.unop),
    modelCategoryJoyal.weakCategoricalEquivalences
      (overInternalHom.totalMap (X := X) (Y := Y) (K := stdSimplex.obj m)
        (((pushforward X.hom).obj ((Over.pullback X.hom).obj Y)).left.map θ.op x)).left}
  map θ x hx := fun m θ' ↦ by
    have h := hx m (θ' ≫ θ.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp, ConcreteCategory.comp_apply] at h

/-- `π_{X,Y} : Eq_A(X, Y) → A`, the structure map over `A` of the subcomplex of fibrewise
equivalences, obtained by restricting the structure map of `Hom_A(X, Y)` to it.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Kapulkin–Lumsdaine, The simplicial model of univalent foundations, arXiv:1211.2851, 3.2.
Catalogue: ht-con-subobject-of-fibrewise-equivalence-sections-inside-the-relat. -/
noncomputable def fiberwiseEquivalenceOver (X Y : Over A) : Over A :=
  Over.mk ((fiberwiseEquivalenceSubcomplex X Y).ι ≫
    ((pushforward X.hom).obj ((Over.pullback X.hom).obj Y)).hom)

/-- `Equiv_A(X, Y) ⊆ Map_A(X, Y)`: the simplices all of whose vertices are maps `φ : X → Y` over
`A` that are fibrewise equivalences, i.e. the fibre maps `X_a → Y_a` are weak equivalences.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.19.
See more: Blumberg–Cohen–Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, 3.2.
Catalogue: ht-con-equiv-a-x-y-the-union-of-components-of-fibrewise-equivalence. -/
noncomputable def fiberwiseEquivalenceComponents (X Y : Over A) :
    (relativeMappingSpaceOver X Y).Subcomplex where
  obj n := {x | ∀ w : ⦋0⦌ ⟶ n.unop, ∃ φ : X ⟶ Y,
    lift (𝟙 X.left) (stdSimplex.isTerminalObj₀.from X.left) ≫ uncurry (yonedaEquiv.symm
      ((pullback.fst ((ihom X.left).map Y.hom) (curry (fst X.left (𝟙_ _) ≫ X.hom))).app _
        ((relativeMappingSpaceOver X Y).map w.op x))) = φ.left ∧
    ∀ a : A _⦋0⦌, IsWeakEquivalence (overFiberMap φ a)}
  map θ x hx := fun w ↦ by
    have h := hx (w ≫ θ.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp, ConcreteCategory.comp_apply] at h

/-- `S•⁽⁰⁾ → S × S`, the universal left fibration pulled back along the first projection.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.12.
See more: Cisinski and Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 4.5, Definition
4.6, 4.9; Shulman, Univalence for inverse diagrams and homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-universal-morphism-of-left-fibrations-with-u-small-fibres-cl. -/
noncomputable def universalSourceFibration :
    Over ((leftFibrationClassifier.{v} : SSet.{v + 1}) ⊗ leftFibrationClassifier.{v}) :=
  (Over.pullback (fst _ _)).obj (Over.mk universalLeftFibration)

/-- `S•⁽¹⁾ → S × S`, the universal left fibration pulled back along the second projection.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.12.
See more: Cisinski and Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 4.5, Definition
4.6, 4.9; Shulman, Univalence for inverse diagrams and homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-universal-morphism-of-left-fibrations-with-u-small-fibres-cl. -/
noncomputable def universalTargetFibration :
    Over ((leftFibrationClassifier.{v} : SSet.{v + 1}) ⊗ leftFibrationClassifier.{v}) :=
  (Over.pullback (snd _ _)).obj (Over.mk universalLeftFibration)

/-- `(s, t) : Hom_{S×S}(S•⁽⁰⁾, S•⁽¹⁾) → S × S` (that is `p_* p^* S•⁽¹⁾` for `p : S•⁽⁰⁾ → S × S`),
which classifies morphisms of left fibrations.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.12.
See more: Cisinski and Nguyen, The universal coCartesian fibration, arXiv:2210.08945, 4.5, Definition
4.6, 4.9; Shulman, Univalence for inverse diagrams and homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-universal-morphism-of-left-fibrations-with-u-small-fibres-cl. -/
noncomputable def universalMorphismClassifier :
    Over ((leftFibrationClassifier.{v} : SSet.{v + 1}) ⊗ leftFibrationClassifier.{v}) :=
  (pushforward universalSourceFibration.hom).obj
    ((Over.pullback universalSourceFibration.hom).obj universalTargetFibration)

/-- The map `S → Hom_{S×S}(S•⁽⁰⁾, S•⁽¹⁾)` over the diagonal, corresponding to the identity of `S•`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.12.
See more: Cisinski and Nguyen, The universal coCartesian fibration, arXiv:2210.08945, §4 (4.9) and §7.
Catalogue: ht-con-universal-morphism-of-left-fibrations-with-u-small-fibres-cl. -/
noncomputable def universalIdentitySection :
    Over.mk (lift (𝟙 (leftFibrationClassifier.{v} : SSet.{v + 1})) (𝟙 _)) ⟶
      universalMorphismClassifier.{v} :=
  overInternalHom.transpose (X := universalSourceFibration) (Y := universalTargetFibration)
    (lift (𝟙 _) (𝟙 _)) <| Over.homMk (pullback.lift (pullback.lift
    (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ lift (𝟙 _) (𝟙 _)) (by
      have h₀ : pullback.fst universalSourceFibration.{v}.hom (lift (𝟙 _) (𝟙 _)) ≫
          universalSourceFibration.hom =
          pullback.snd universalSourceFibration.hom (lift (𝟙 _) (𝟙 _)) ≫ lift (𝟙 _) (𝟙 _) :=
        pullback.condition
      have h₁ : pullback.fst (Over.mk universalLeftFibration.{v}).hom
          (fst (leftFibrationClassifier.{v} : SSet.{v + 1}) leftFibrationClassifier) ≫
          (Over.mk universalLeftFibration).hom = universalSourceFibration.hom ≫ fst _ _ :=
        pullback.condition
      calc _ = pullback.fst universalSourceFibration.hom (lift (𝟙 _) (𝟙 _)) ≫
            (pullback.fst (Over.mk universalLeftFibration).hom (fst _ _) ≫
              (Over.mk universalLeftFibration).hom) := Category.assoc _ _ _
        _ = (pullback.fst universalSourceFibration.hom (lift (𝟙 _) (𝟙 _)) ≫
            universalSourceFibration.hom) ≫ fst _ _ :=
          (congrArg (pullback.fst universalSourceFibration.hom (lift (𝟙 _) (𝟙 _)) ≫ ·) h₁).trans
            (Category.assoc _ _ _).symm
        _ = _ := (eq_whisker h₀ _).trans (by
          simp only [comp_lift, Category.comp_id, lift_fst, Over.pullback_obj_left, lift_snd])))
    (pullback.snd _ _) (pullback.lift_snd _ _ _)) (pullback.lift_snd _ _ _)

/-- The data of 5.3.14 for a morphism `F → G` in `Hom(A, S)`: a left fibration `W → Δ¹ × A`,
isomorphisms `X ≅ W₀` and `Y ≅ W₁` over `A`, and a filler `φ : Δ¹ × X → W`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.14.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition 3.3.
Catalogue: ht-con-morphism-between-classified-left-fibrations-induced-by-a-mor. -/
structure ClassifiedMorphismData (X Y : Over A) where
  /-- The left fibration `π : W → Δ¹ × A`. -/
  W : Over (Δ[1] ⊗ A)
  /-- `π` is a left fibration. -/
  isLeftFibration : IsLeftFibration W.hom
  /-- `X ≅ W₀`, the fibre of `W` over `{0} × A`. -/
  e₀ : X ≅ (Over.pullback (lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ 1) (𝟙 A))).obj W
  /-- `Y ≅ W₁`, the fibre of `W` over `{1} × A`. -/
  e₁ : Y ≅ (Over.pullback (lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ 0) (𝟙 A))).obj W
  /-- The filler `φ : Δ¹ × X → W`. -/
  filler : Δ[1] ⊗ X.left ⟶ W.left
  /-- The filler lies over `Δ¹ × A`. -/
  filler_hom : filler ≫ W.hom = Δ[1] ◁ X.hom
  /-- The filler restricts to `X ≅ W₀ → W` on `{0} × X`. -/
  filler_zero : lift (stdSimplex.isTerminalObj₀.from X.left ≫ stdSimplex.δ 1) (𝟙 X.left) ≫ filler =
    e₀.hom.left ≫ pullback.fst _ _

/-- The induced morphism `φ₁ : X ≃ (Δ¹ × X)₁ → W₁ ≃ Y` of left fibrations over `A` (5.3.14.2).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.14.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition 3.3.
Catalogue: ht-con-morphism-between-classified-left-fibrations-induced-by-a-mor. -/
noncomputable def ClassifiedMorphismData.fiberMap {X Y : Over A}
    (d : ClassifiedMorphismData X Y) : X ⟶ Y :=
  Over.homMk (pullback.lift (lift (stdSimplex.isTerminalObj₀.from X.left ≫ stdSimplex.δ 0)
    (𝟙 X.left) ≫ d.filler) X.hom (by
      rw [Category.assoc, d.filler_hom]
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Nat.reduceAdd, Fin.isValue, lift_whiskerLeft, Category.id_comp, lift_fst,
          lift_snd, comp_lift, Category.comp_id]
      rw [← Category.assoc]; congr 1))
    (pullback.lift_snd _ _ _) ≫ d.e₁.inv

/-- The universal morphism `E : Δ¹ → Hom(Hom(Δ¹, S), S)`, the transpose of `ev`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.17.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-universal-invertible-morphism-in-an-category-of-the-form-hom. -/
noncomputable def universalMorphism : Δ[1] ⟶ (ihom ((ihom Δ[1]).obj
    (leftFibrationClassifier.{v} : SSet.{v + 1}))).obj leftFibrationClassifier.{v} :=
  curry (lift (snd _ _) (fst _ _) ≫ (ihom.ev Δ[1]).app _)

/-- The universal invertible morphism `Eʰ : Δ¹ → Hom(h(Δ¹, S), S)`, the image of `E`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.17.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-universal-invertible-morphism-in-an-category-of-the-form-hom. -/
noncomputable def universalInvertibleMorphism : Δ[1] ⟶ (ihom (invertingFunctors Δ[1]
    (leftFibrationClassifier.{v} : SSet.{v + 1}) : SSet.{v + 1})).obj leftFibrationClassifier.{v} :=
  universalMorphism ≫
    (pre (invertingFunctors Δ[1] (leftFibrationClassifier.{v} : SSet.{v + 1})).ι).app _

/-- The left fibration `π : W → Δ¹ × Hom(Δ¹, S)`, the pull-back of `p^univ` along `ev` (5.3.17.1).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.17.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-universal-invertible-morphism-in-an-category-of-the-form-hom. -/
noncomputable def universalMorphismFibration :
    Over (Δ[1] ⊗ (ihom Δ[1]).obj (leftFibrationClassifier.{v} : SSet.{v + 1})) :=
  (Over.pullback ((ihom.ev Δ[1]).app (leftFibrationClassifier.{v} : SSet.{v + 1}))).obj
    (Over.mk universalLeftFibration.{v})

/-- The left fibration `πʰ : Wʰ → Δ¹ × h(Δ¹, S)`, the restriction of `π` (5.3.17.1).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.17.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-universal-invertible-morphism-in-an-category-of-the-form-hom. -/
noncomputable def universalInvertibleMorphismFibration :
    Over (Δ[1] ⊗ (invertingFunctors Δ[1] (leftFibrationClassifier.{v} : SSet.{v + 1}) : SSet)) :=
  (Over.pullback
    (Δ[1] ◁ (invertingFunctors Δ[1] (leftFibrationClassifier.{v} : SSet.{v + 1})).ι)).obj
      universalMorphismFibration

/-- The left fibration `V → Δ¹ × A` classified by `f : F → G` in `Hom(A, S)` (5.3.17.2).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.17.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-universal-invertible-morphism-in-an-category-of-the-form-hom. -/
noncomputable def morphismFibration {B : SSet.{v + 1}}
    (f : B ⟶ (ihom Δ[1]).obj (leftFibrationClassifier.{v} : SSet.{v + 1})) : Over (Δ[1] ⊗ B) :=
  (Over.pullback (Δ[1] ◁ f)).obj universalMorphismFibration.{v}

namespace ObjectClassifier

/-- Definition obligation of `Simplex.prod`: the fibre product of two Cartesian squares over the
same base change is Cartesian.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
private lemma prod_isPullback {n : SimplexCategory} (σ τ : Simplex.{v} n) {k m : ℕ}
    (h : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (n.len + 1)) :
    IsPullback (pullback.map _ _ _ _ (σ.cmp h f) (τ.cmp h f)
      (SSet.stdSimplex.map (SimplexCategory.mkHom h)) (σ.isPullback h f).w.symm
      (τ.isPullback h f).w.symm)
      (pullback.fst _ _ ≫ σ.hom (f.comp h)) (pullback.fst _ _ ≫ σ.hom f)
      (SSet.stdSimplex.map (SimplexCategory.mkHom h)) := by
  refine IsPullback.paste_vert (IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (σ.hom f) (τ.hom f)).flip) (σ.isPullback h f)
  convert (IsPullback.of_hasPullback _ _).flip.paste_horiz (τ.isPullback h f) using 1
  · exact pullback.lift_snd _ _ _
  · exact (σ.isPullback h f).w

/-- Definition obligation of `leftFibrationClassifier.prod`: a fibre product of left fibrations
over `Δᵐ` is a left fibration over `Δᵐ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
private lemma prod_isLeftFibration {n : SimplexCategory} {σ τ : Simplex.{v} n} {m : ℕ}
    (f : Fin (m + 1) →o Fin (n.len + 1)) (hσ : IsLeftFibration (σ.hom f))
    (hτ : IsLeftFibration (τ.hom f)) :
    IsLeftFibration (pullback.fst (σ.hom f) (τ.hom f) ≫ σ.hom f) := fun k i hi ↦ by
  have := hσ k i hi
  have := hτ k i hi
  have := (IsPullback.of_hasPullback (σ.hom f) (τ.hom f)).flip.hasLiftingProperty Λ[k + 1, i].ι
  infer_instance

/-- Definition obligation of `Simplex.pi`: the comparison maps of the factors commute with the
structure maps to `Δᵐ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
private lemma pi_cmp_w {I : Type v} {n : SimplexCategory} (σ : I → Simplex.{v} n) {k m : ℕ}
    (h : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (n.len + 1)) (i : I) :
    (WidePullback.π (fun j ↦ (σ j).hom (f.comp h)) i ≫ (σ i).cmp h f) ≫ (σ i).hom f =
      WidePullback.base (fun j ↦ (σ j).hom (f.comp h)) ≫
        SSet.stdSimplex.{v}.map (SimplexCategory.mkHom h) := by
  rw [Category.assoc, ((σ i).isPullback h f).w, ← Category.assoc, WidePullback.π_arrow]

/-- Definition obligation of `Simplex.pi`: the wide fibre product of Cartesian squares over the
same base change is Cartesian.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
private lemma pi_isPullback {I : Type v} {n : SimplexCategory} (σ : I → Simplex.{v} n) {k m : ℕ}
    (h : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (n.len + 1)) :
    IsPullback
      (WidePullback.lift (WidePullback.base _ ≫ SSet.stdSimplex.{v}.map (SimplexCategory.mkHom h))
        (fun i ↦ WidePullback.π _ i ≫ (σ i).cmp h f) (pi_cmp_w σ h f))
      (WidePullback.base fun i ↦ (σ i).hom (f.comp h)) (WidePullback.base fun i ↦ (σ i).hom f)
      (SSet.stdSimplex.{v}.map (SimplexCategory.mkHom h)) := by
  refine ⟨⟨WidePullback.lift_base _ _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ WidePullback.lift s.snd (fun i ↦ ((σ i).isPullback h f).lift
      (s.fst ≫ WidePullback.π _ i) s.snd (by
        rw [Category.assoc, WidePullback.π_arrow, s.condition]))
      (fun i ↦ IsPullback.lift_snd _ _ _ _)) (fun s ↦ ?_) (fun s ↦ WidePullback.lift_base _ _ _ _)
    (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
    · rw [Category.assoc, WidePullback.lift_π, ← Category.assoc, WidePullback.lift_π]
      exact IsPullback.lift_fst _ _ _ _
    · rw [Category.assoc, WidePullback.lift_base, ← Category.assoc, WidePullback.lift_base,
        s.condition]
  · refine WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
    · rw [WidePullback.lift_π]
      refine ((σ i).isPullback h f).hom_ext ?_ ?_
      · rw [IsPullback.lift_fst, Category.assoc, ← WidePullback.lift_π _
          (WidePullback.base _ ≫ SSet.stdSimplex.{v}.map (SimplexCategory.mkHom h))
          (fun i ↦ WidePullback.π _ i ≫ (σ i).cmp h f) (pi_cmp_w σ h f), ← Category.assoc, h₁]
      · rw [IsPullback.lift_snd, Category.assoc, WidePullback.π_arrow, h₂]
    · rw [WidePullback.lift_base, h₂]

/-- Definition obligation of `leftFibrationClassifier.pi`: a wide fibre product of left
fibrations over `Δᵐ` is a left fibration over `Δᵐ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
private lemma pi_isLeftFibration {I : Type v} {n : SimplexCategory} {σ : I → Simplex.{v} n}
    {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)) (hσ : ∀ i, IsLeftFibration ((σ i).hom f)) :
    IsLeftFibration (WidePullback.base fun i ↦ (σ i).hom f) := fun k j hj ↦ by
  refine ⟨fun {t b} sq ↦ ⟨⟨{
    l := WidePullback.lift b (fun i ↦ haveI := hσ i k j hj
      (CommSq.mk (f := t ≫ WidePullback.π _ i) (g := Λ[k + 1, j].ι) (h := (σ i).hom f) (i := b)
        (by rw [Category.assoc, WidePullback.π_arrow, sq.w])).lift)
      (fun i ↦ haveI := hσ i k j hj; CommSq.fac_right _)
    fac_left := WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
    fac_right := WidePullback.lift_base _ _ _ _ }⟩⟩⟩
  · have := hσ i k j hj
    rw [Category.assoc, WidePullback.lift_π]
    exact CommSq.fac_left _
  · rw [Category.assoc, WidePullback.lift_base, sq.w]

/-- The product of two `n`-simplices of `U`: the specified pullbacks are the fibre products
`f^*X ×_{Δᵐ} f^*Y`, with the induced comparison maps (6.5.1.2).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
noncomputable def Simplex.prod {n : SimplexCategory} (σ τ : Simplex.{v} n) : Simplex.{v} n where
  fam f := pullback (σ.hom f) (τ.hom f)
  hom f := pullback.fst _ _ ≫ σ.hom f
  cmp h f := pullback.map _ _ _ _ (σ.cmp h f) (τ.cmp h f)
    (SSet.stdSimplex.{v}.map (SimplexCategory.mkHom h)) (σ.isPullback h f).w.symm
    (τ.isPullback h f).w.symm
  isPullback h f := prod_isPullback σ τ h f
  cmp_id f := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans ((whisker_eq _ (σ.cmp_id f)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact (pullback.lift_snd _ _ _).trans ((whisker_eq _ (τ.cmp_id f)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  cmp_comp h' h f := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((whisker_eq _ (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
          ((whisker_eq _ (σ.cmp_comp h' h f)).trans (pullback.lift_fst _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((whisker_eq _ (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
          ((whisker_eq _ (τ.cmp_comp h' h f)).trans (pullback.lift_snd _ _ _).symm))))

/-- The product of a family `(σᵢ)_{i ∈ I}` of `n`-simplices of `U`, `I` a `U`-small set: the
specified pullbacks are the wide fibre products `∏_{Δᵐ} f^*Xᵢ`, with the induced comparison maps
(6.5.1.4).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
noncomputable def Simplex.pi {I : Type v} {n : SimplexCategory} (σ : I → Simplex.{v} n) :
    Simplex.{v} n where
  fam f := widePullback _ (fun i ↦ (σ i).fam f) (fun i ↦ (σ i).hom f)
  hom f := WidePullback.base _
  cmp h f := WidePullback.lift
    (WidePullback.base _ ≫ SSet.stdSimplex.{v}.map (SimplexCategory.mkHom h))
    (fun i ↦ WidePullback.π _ i ≫ (σ i).cmp h f) (pi_cmp_w σ h f)
  isPullback h f := pi_isPullback σ h f
  cmp_id f := WidePullback.hom_ext _ _ _
    (fun i ↦ (WidePullback.lift_π _ _ _ _ i).trans ((whisker_eq _ ((σ i).cmp_id f)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
    ((WidePullback.lift_base _ _ _ _).trans
      ((whisker_eq _ (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  cmp_comp h' h f := WidePullback.hom_ext _ _ _
    (fun i ↦ by
      erw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π_assoc, WidePullback.lift_π]
      exact whisker_eq _ ((σ i).cmp_comp h' h f))
    ((Category.assoc _ _ _).trans ((whisker_eq _ (WidePullback.lift_base _ _ _ _)).trans
      ((WidePullback.lift_base_assoc _ _ _ _ _).trans ((Category.assoc _ _ _).trans
        ((whisker_eq _ (CategoryTheory.Functor.map_comp _ _ _).symm).trans
          (WidePullback.lift_base _ _ _ _).symm)))))

end ObjectClassifier

open ObjectClassifier in
/-- The product `× : S × S → S` of `U`-small ∞-groupoids: `(F, G)` goes to the functor classifying
the pull-back of `p × q` along the diagonal of `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
noncomputable def leftFibrationClassifier.prod :
    (leftFibrationClassifier.{v} : SSet.{v + 1}) ⊗ leftFibrationClassifier.{v} ⟶
      leftFibrationClassifier.{v} where
  app n := TypeCat.ofHom fun x ↦
    ⟨((fst (leftFibrationClassifier.{v} : SSet.{v + 1})
        (leftFibrationClassifier.{v} : SSet.{v + 1})).app n x).1.prod
      ((snd (leftFibrationClassifier.{v} : SSet.{v + 1})
        (leftFibrationClassifier.{v} : SSet.{v + 1})).app n x).1,
    fun f ↦ prod_isLeftFibration f
      (((fst (leftFibrationClassifier.{v} : SSet.{v + 1})
        (leftFibrationClassifier.{v} : SSet.{v + 1})).app n x).2 f)
      (((snd (leftFibrationClassifier.{v} : SSet.{v + 1})
        (leftFibrationClassifier.{v} : SSet.{v + 1})).app n x).2 f)⟩
  naturality _ _ _ := rfl

open ObjectClassifier in
/-- The product `∏_{i ∈ I} : S^I → S` of `U`-small ∞-groupoids, `I` a `U`-small set: `(Fᵢ)`
goes to the functor classifying the pull-back of `∏ pᵢ` along the diagonal of `A` (6.5.1.4–6.5.1.6).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.5.1.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-con-cartesian-product-of-spaces-infinity-groupoids. -/
noncomputable def leftFibrationClassifier.pi (I : Type v) :
    (∏ᶜ fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})) ⟶
      leftFibrationClassifier.{v} where
  app n := TypeCat.ofHom fun x ↦
    ⟨Simplex.pi fun i ↦ ((Pi.π (fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})) i).app
      n x).1, fun f ↦ pi_isLeftFibration f fun i ↦
        ((Pi.π (fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})) i).app n x).2 f⟩
  naturality n n' θ := by
    ext x
    have e : ∀ i, (Pi.π (fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})) i).app n'
        ((∏ᶜ fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})).map θ x) =
        (leftFibrationClassifier.{v} : SSet.{v + 1}).map θ
          ((Pi.π (fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})) i).app n x) :=
      fun i ↦ NatTrans.naturality_apply _ _ _
    apply Subtype.ext
    change Simplex.pi (fun i ↦
      ((Pi.π (fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})) i).app n'
        ((∏ᶜ fun _ : I ↦ (leftFibrationClassifier.{v} : SSet.{v + 1})).map θ x)).1) = _
    simp only [e]
    rfl

end SSet
