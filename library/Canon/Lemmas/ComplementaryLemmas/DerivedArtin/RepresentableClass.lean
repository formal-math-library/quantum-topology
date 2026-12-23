import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.BaseChangeSquares
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Levels

/-!
# Maps representable by a class of prestacks

Let `P` be a class of prestacks that contains the affine schemes, is stable under equivalences, and
contains the source of every map to a member whose base changes to affine schemes are members.  The
maps whose base changes to affine schemes are members are then stable under composition.  If the
diagonal of `Z` is such a map, and those of the base changes of `f : Y ⟶ Z` to affine schemes are,
then so is the diagonal of `Y`.  This is the step from one level of Artin stacks to the next.

## Main results

* `ComplementaryLemmas.DerivedArtin.forall_baseChange_comp`: composites.
* `ComplementaryLemmas.DerivedArtin.forall_baseChange_diagonal`: diagonals.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

/-- Vertices of a fibre product agree if their projections do. -/
theorem eq_of_pullback {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {v w : (pullback f g : SSet.{u}) _⦋0⦌}
    (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;> refine yonedaEquiv.injective ?_ <;>
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable {k : Type u} [CommRing k] {P : Prestack k → Prop} {X Y Z : Prestack k}

/-- The product of two affine schemes has affine diagonal. -/
theorem hasAffineDiagonal_prod_affine (y z : AffineOver Y.obj) :
    HasAffineDiagonal (prod (affine y) (affine z)).proj := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have h (y : AffineOver Y.obj) : HasAffineDiagonal (affine y).proj :=
    hasAffineDiagonal_of_exists_isStronglyInitial (affine y).property
      ⟨_, HomInitial.isStronglyInitial_identity y⟩
  have := HasAffineDiagonal.pullback (affine y).property (affine z).property (h y) (h z)
  rwa [pullback.condition] at this

variable (he : ∀ {Y Y' : Prestack k} (F : Y ⟶ Y'), InfinityCat.IsEquivalence (Hom.points F) →
    (P Y ↔ P Y'))

include he

/-- The base changes of the diagonal to affine schemes may be formed in the simplicial set of pairs
of points. -/
theorem forall_diagonalFibre_iff :
    (∀ p, P ⟨diagonalFibre Y.obj p, leftFibrations_diagonalFibre Y.property p⟩) ↔
      ∀ p, P (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) p) := by
  have key : ∀ p, P ⟨diagonalFibre Y.obj p, leftFibrations_diagonalFibre Y.property p⟩ ↔
      P (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) ((pairsIso Y).hom.app _ p)) := fun p => by
    obtain ⟨Φ, hΦ⟩ := exists_isEquivalence_baseChange_diagonal Y p
    exact he (ObjectProperty.homMk Φ) hΦ
  refine ⟨fun h p => ?_, fun h p => (key p).2 (h _)⟩
  obtain ⟨p, rfl⟩ : ∃ q, (pairsIso Y).hom.app _ q = p :=
    ⟨(pairsIso Y).inv.app _ p, ConcreteCategory.congr_hom
      (NatTrans.congr_app (pairsIso Y).inv_hom_id (op ⦋0⦌)) p⟩
  exact (key p).1 (h p)

/-- If the diagonal is representable by `P`, then so are the maps from affine schemes. -/
theorem baseChange_affineMap_of_diagonal (h : ∀ p, P (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) p))
    (y z : AffineOver Y.obj) : P (baseChange (affineMap y) z) := by
  obtain ⟨p, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre_fibreProduct Y.property y z
  let F : (⟨diagonalFibre Y.obj p, leftFibrations_diagonalFibre Y.property p⟩ : Prestack k) ⟶
    baseChange (affineMap y) z := ObjectProperty.homMk Φ
  exact (he F hΦ).1 ((forall_diagonalFibre_iff he).2 h p)

variable (hc : ∀ {Y Z : Prestack k} (f : Y ⟶ Z), P Z → (∀ x, P (baseChange f x)) → P Y)

include hc

/-- **Composites** of maps representable by `P` are representable by `P`. -/
theorem forall_baseChange_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ∀ y, P (baseChange f y))
    (hg : ∀ z, P (baseChange g z)) (z : AffineOver Z.obj) : P (baseChange (f ≫ g) z) := by
  obtain ⟨φ, sq, -⟩ := exists_baseChange_comp f g z
  refine hc φ (hg z) fun t => ?_
  obtain ⟨Φ, hΦ, -⟩ := exists_isEquivalence_baseChange_of_isPullback sq
    (.inl (leftFibrations_toSource g z)) t
  exact (he Φ hΦ).2 (hf _)

/-- Maps from affine schemes to `Y` are representable by `P` if this holds for `Z` and for the base
changes of a map `Y ⟶ Z` to affine schemes. -/
theorem baseChange_affineMap {f : Y ⟶ Z}
    (hZ : ∀ x z : AffineOver Z.obj, P (baseChange (affineMap x) z))
    (hY : ∀ x, ∀ w t : AffineOver (baseChange f x).obj, P (baseChange (affineMap w) t))
    (y t : AffineOver Y.obj) : P (baseChange (affineMap y) t) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Z.property
  let x : AffineOver Z.obj := (Hom.points f).app _ y
  let w : AffineOver (baseChange f x).obj := ⟨(y, sliceIdentity x), (SSet.yonedaEquiv_const x).symm⟩
  obtain ⟨a, ha, h⟩ := exists_isEquivalence_affine (toSource f x) w
  obtain ⟨Φ, hΦ, -⟩ := exists_isEquivalence_baseChange_of_isEquivalence ha h t
  refine (he Φ hΦ).1 (forall_baseChange_comp he hc (hY x w) (fun z => ?_) t)
  obtain ⟨Φ, hΦ, -⟩ := exists_isEquivalence_baseChange_toSource f x z
  exact (he Φ hΦ).2 (hZ x _)

variable (ha : ∀ {Y : Prestack k} {c : AffineOver Y.obj}, IsStronglyInitial c → P Y)

include ha

/-- If the maps from affine schemes to `Y` are representable by `P`, then so is the diagonal. -/
theorem baseChange_diagonal_of_affineMap
    (hY : ∀ y t : AffineOver Y.obj, P (baseChange (affineMap y) t)) (p) :
    P (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) p) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  let y₁ : AffineOver Y.obj := (pullback.fst Y.proj Y.proj).app _ p
  let y₂ : AffineOver Y.obj := (pullback.snd Y.proj Y.proj).app _ p
  have sq₀ := isPullback_fibreProduct y₁.toStack y₂.toStack
  -- the diagonal restricts to the map from the fibre product of `y₁` and `y₂` to their product
  let b : baseChange (affineMap y₁) y₂ ⟶ affine y₂ := ObjectProperty.homMk
    (Over.homMk ((pointFibreProduct y₁.toStack y₂).ι ≫ snd _ _) (by
      have h := congrArg (· ≫ Y.proj) sq₀.w
      simp only [Category.assoc] at h
      exact (Category.assoc _ _ _).trans h.symm))
  let δ : baseChange (affineMap y₁) y₂ ⟶ prod (affine y₁) (affine y₂) := prod.lift (toSource _ _) b
  let l := prod.map (affineMap y₁) (affineMap y₂)
  have hl₁ : Hom.points l ≫ pullback.fst Y.proj Y.proj =
    pullback.fst (affine y₁).proj (affine y₂).proj ≫ y₁.toStack := pullback.lift_fst _ _ _
  have hl₂ : Hom.points l ≫ pullback.snd Y.proj Y.proj =
    pullback.snd (affine y₁).proj (affine y₂).proj ≫ y₂.toStack := pullback.lift_snd _ _ _
  have sq : IsPullback (Hom.points (toSource _ _ ≫ affineMap y₁)) (Hom.points δ)
      (Hom.points (prod.lift (𝟙 Y) (𝟙 Y))) (Hom.points l) := by
    refine IsPullback.of_iso (pullback_map_diagonal_isPullback y₁.toStack y₂.toStack Y.proj)
      sq₀.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (sq₀.isoPullback_inv_fst_assoc _).symm)
      ((Category.comp_id _).trans (pullback.hom_ext ?_ ?_))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans
          sq₀.isoPullback_inv_fst).symm)
    · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
          sq₀.isoPullback_inv_snd).symm)
  have hl : leftFibrations (Hom.points l) := MorphismProperty.pullbackMap
    (P := leftHornInclusions.rlp) (altSlice.leftFibrations_forget _)
    (altSlice.leftFibrations_forget _) rfl rfl
  -- the pair `p` comes from the identities of `y₁` and `y₂`
  obtain ⟨q, hq⟩ : ∃ q, (Hom.points l).app _ q = p := by
    have e₁ : y₁.toStack.app _ (sliceIdentity y₁) = y₁ := SSet.yonedaEquiv_const y₁
    have e₂ : y₂.toStack.app _ (sliceIdentity y₂) = y₂ := SSet.yonedaEquiv_const y₂
    have hp : Y.proj.app _ y₁ = Y.proj.app _ y₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := Y.proj) (g := Y.proj)) (op ⦋0⦌)) p
    obtain ⟨q, h₁, h₂⟩ := exists_pullback_vertex (affine y₁).proj (affine y₂).proj
      (sliceIdentity y₁) (sliceIdentity y₂) ((congrArg (Y.proj.app _) e₁).trans
        (hp.trans (congrArg (Y.proj.app _) e₂).symm))
    refine ⟨q, eq_of_pullback (Eq.trans ?_ e₁) (Eq.trans ?_ e₂)⟩
    · rw [← h₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ (op ⦋0⦌)) q
    · rw [← h₂]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₂ (op ⦋0⦌)) q
  obtain ⟨Φ, hΦ, -⟩ := exists_isEquivalence_baseChange_of_isPullback sq (.inl hl) q
  refine hq ▸ (he Φ hΦ).1 (hc (toSource δ q) (hY y₁ y₂) fun t => ?_)
  obtain ⟨Ψ, hΨ, -⟩ := exists_isEquivalence_baseChange_toSource δ q t
  obtain ⟨c, hc⟩ := FurtherNotions.isAffineMorphism_forget (X := prod (affine y₁) (affine y₂))
    (hasAffineDiagonal_prod_affine y₁ y₂) q ((Hom.points δ).app _ t)
  exact (he Ψ hΨ).2 (ha (Y := baseChange (affineMap q) _) hc)

/-- **Diagonals.**  If the diagonals of `Z` and of the base changes of a map `Y ⟶ Z` to affine
schemes are representable by `P`, then so is the diagonal of `Y`. -/
theorem forall_baseChange_diagonal {f : Y ⟶ Z}
    (hZ : ∀ p, P (baseChange (prod.lift (𝟙 Z) (𝟙 Z)) p))
    (hY : ∀ x p, P (baseChange (prod.lift (𝟙 (baseChange f x)) (𝟙 (baseChange f x))) p)) (p) :
    P (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) p) :=
  baseChange_diagonal_of_affineMap he hc ha (baseChange_affineMap he hc
    (baseChange_affineMap_of_diagonal he hZ) fun x => baseChange_affineMap_of_diagonal he (hY x)) p

end ComplementaryLemmas.DerivedArtin
