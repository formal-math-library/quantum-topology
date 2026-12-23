import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.IndProper.SectionBaseChange
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.LeftStraighten.TrivialOfFibrewise

/-!
# Pointwise equivalences of prestacks

A map of prestacks that is a weak equivalence on the points over every animated algebra and a
left fibration on points is a trivial fibration.  So the fibre product by paths with such a map
projects to the other factor by a trivial fibration, every pointwise equivalence is a section of a
trivial fibration followed by one, and its base changes along left fibrations give equivalences of
quasi-coherent sheaves.

## Main results

* `DerivedGeometry.Prestack.IsPointwiseEquivalence.rlp_monomorphisms`: trivial fibrations.
* `DerivedGeometry.Prestack.IsPointwiseEquivalence.rlp_monomorphisms_fst`: fibre products.
* `DerivedGeometry.Prestack.IsPointwiseEquivalence.isEquivalence_qcohHo_map_of_isPullback`:
  base changes on sheaves.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite
open SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X X' Y Y' U V W : Prestack k}

/-- A map of prestacks that is a weak equivalence on the points over every animated algebra. -/
abbrev IsPointwiseEquivalence (a : X ⟶ Y) : Prop :=
  ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
    (SSet.pullbackFibreMap (Hom.points a) (Hom.points_proj a) (SSet.const (X := Δ[0]) A))

/-- The map of fibres of a composite. -/
theorem pullbackFibreMap_comp (a : X ⟶ Y) (b : Y ⟶ W) {T : SSet.{u + 1}}
    (c : T ⟶ animatedAlgebras k) :
    SSet.pullbackFibreMap (Hom.points (a ≫ b)) (Hom.points_proj (a ≫ b)) c =
      SSet.pullbackFibreMap (Hom.points a) (Hom.points_proj a) c ≫
        SSet.pullbackFibreMap (Hom.points b) (Hom.points_proj b) c := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rfl
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]

/-- A trivial fibration on points is a pointwise equivalence. -/
theorem isPointwiseEquivalence_of_rlp {a : X ⟶ Y}
    (ha : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points a)) :
    IsPointwiseEquivalence a := fun A => by
  let s := SSet.const (X := Δ[0]) A
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
    (f' := pullback.fst X.proj s) (f := pullback.fst Y.proj s) ?_ ha)
  refine IsPullback.of_bot ?_ (SSet.pullbackFibreMap_fst _ _ _).symm
    (IsPullback.of_hasPullback Y.proj s)
  rw [SSet.pullbackFibreMap_snd, Hom.points_proj]
  exact IsPullback.of_hasPullback X.proj s

/-- Pointwise equivalences compose. -/
theorem IsPointwiseEquivalence.comp {a : X ⟶ Y} {b : Y ⟶ W} (ha : IsPointwiseEquivalence a)
    (hb : IsPointwiseEquivalence b) : IsPointwiseEquivalence (a ≫ b) := fun A => by
  rw [pullbackFibreMap_comp]
  exact (ha A).comp (hb A)

/-- Cancellation on the right. -/
theorem IsPointwiseEquivalence.of_comp_right {a : X ⟶ Y} {b : Y ⟶ W}
    (hb : IsPointwiseEquivalence b) (h : IsPointwiseEquivalence (a ≫ b)) :
    IsPointwiseEquivalence a := fun A =>
  HigherCat.IsWeakEquivalence.of_comp_right (hb A) (pullbackFibreMap_comp a b _ ▸ h A)

/-- Cancellation on the left. -/
theorem IsPointwiseEquivalence.of_comp_left {a : X ⟶ Y} {b : Y ⟶ W}
    (ha : IsPointwiseEquivalence a) (h : IsPointwiseEquivalence (a ≫ b)) :
    IsPointwiseEquivalence b := fun A =>
  HigherCat.IsWeakEquivalence.of_comp_left (ha A) (pullbackFibreMap_comp a b _ ▸ h A)

/-- The identity is a pointwise equivalence. -/
theorem isPointwiseEquivalence_id (X : Prestack k) : IsPointwiseEquivalence (𝟙 X) := fun A => by
  have : SSet.pullbackFibreMap (Hom.points (𝟙 X)) (Hom.points_proj (𝟙 X))
      (SSet.const (X := Δ[0]) A) = 𝟙 _ :=
    pullback.hom_ext ((SSet.pullbackFibreMap_fst _ _ _).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
      ((SSet.pullbackFibreMap_snd _ _ _).trans (Category.id_comp _).symm)
  rw [this]
  exact HigherCat.isWeakEquivalence_id _

/-- A section of a trivial fibration is a pointwise equivalence. -/
theorem isPointwiseEquivalence_of_section {s : X ⟶ Y} {p : Y ⟶ X} (hs : s ≫ p = 𝟙 X)
    (hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points p)) :
    IsPointwiseEquivalence s :=
  (isPointwiseEquivalence_of_rlp hp).of_comp_right (hs ▸ isPointwiseEquivalence_id X)

/-- A pointwise equivalence that is a left fibration on points is a trivial fibration. -/
theorem IsPointwiseEquivalence.rlp_monomorphisms {a : X ⟶ Y} (ha : IsPointwiseEquivalence a)
    (hl : SSet.leftFibrations (Hom.points a)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points a) :=
  hl.rlp_monomorphisms_of_fibrewise_isWeakEquivalence Y.property (Hom.points_proj a) ha

/-- The start of the paths ending in the image of a pointwise equivalence is a trivial
fibration. -/
theorem IsPointwiseEquivalence.rlp_monomorphisms_proj {b : U ⟶ V}
    (hb : IsPointwiseEquivalence b) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (pathReplacement.proj b)) := by
  refine IsPointwiseEquivalence.rlp_monomorphisms ?_ (pathReplacement.leftFibrations_points b)
  refine (isPointwiseEquivalence_of_section (pathReplacement.incl_snd b)
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id b.hom V.property)).of_comp_left ?_
  rw [show pathReplacement.incl b = fibreProduct.lift b (𝟙 U)
    ((Category.comp_id b).trans (Category.id_comp b).symm) from rfl, pathReplacement.proj,
    fibreProduct.lift_fst]
  exact hb

/-- **The fibre product with a pointwise equivalence projects by a trivial fibration.** -/
theorem IsPointwiseEquivalence.rlp_monomorphisms_fst {b : U ⟶ V} (hb : IsPointwiseEquivalence b)
    (f : X ⟶ V) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (fibreProduct.fst f b)) :=
  MorphismProperty.of_isPullback (isPullback_points_toPathReplacement f b) hb.rlp_monomorphisms_proj

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- Pullback along a pointwise equivalence is an equivalence of sheaves. -/
theorem IsPointwiseEquivalence.isEquivalence_qcohHo_map {a : X ⟶ Y}
    (ha : IsPointwiseEquivalence a) : (qcohHo.map a.op).toFunctor.IsEquivalence :=
  InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_underlying_pullback_of_fibrewise a ha)

/-- **Base changes of a pointwise equivalence along left fibrations** are equivalences of
sheaves. -/
theorem IsPointwiseEquivalence.isEquivalence_qcohHo_map_of_isPullback {a : X ⟶ X'}
    (ha : IsPointwiseEquivalence a) {κ : Y ⟶ Y'} {β : Y ⟶ X} {φ : Y' ⟶ X'}
    (hφ : SSet.leftFibrations φ.hom.left)
    (h : IsPullback κ.hom.left β.hom.left φ.hom.left a.hom.left) :
    (qcohHo.map κ.op).toFunctor.IsEquivalence := by
  -- a section of a trivial fibration followed by a trivial fibration
  let Q := fibreProduct a (𝟙 X')
  let r : X ⟶ Q := fibreProduct.lift (𝟙 X) a ((Category.id_comp a).trans (Category.comp_id a).symm)
  let σ : Q ⟶ X := fibreProduct.fst a (𝟙 X')
  let π : Q ⟶ X' := fibreProduct.snd a (𝟙 X')
  have hσ := (isPointwiseEquivalence_id X').rlp_monomorphisms_fst a
  have hr : r ≫ σ = 𝟙 X := fibreProduct.lift_fst _ _ _
  have hrπ : r ≫ π = a := fibreProduct.lift_snd _ _ _
  have hπ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points π) :=
    ((isPointwiseEquivalence_of_section hr hσ).of_comp_left (hrπ ▸ ha)).rlp_monomorphisms
      (fibreProduct.leftFibrations_snd a (𝟙 X'))
  have hl : SSet.leftFibrations (pullback.fst φ.hom.left π.hom.left) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback φ.hom.left π.hom.left).flip
      (fibreProduct.leftFibrations_snd a (𝟙 X'))
  let L : Prestack k := ⟨Over.mk (pullback.fst φ.hom.left π.hom.left ≫ Y'.obj.hom),
    leftHornInclusions.rlp.comp_mem _ _ hl Y'.property⟩
  let κ₂ : L ⟶ Y' := ObjectProperty.homMk (Over.homMk (pullback.fst _ _) rfl)
  let φ₂ : L ⟶ Q := ObjectProperty.homMk (Over.homMk (pullback.snd _ _) (by
    change pullback.snd φ.hom.left π.hom.left ≫ Q.obj.hom = pullback.fst _ _ ≫ Y'.obj.hom
    rw [← Over.w π.hom, ← Over.w φ.hom, pullback.condition_assoc]))
  have w₁ : κ.hom.left ≫ φ.hom.left = (β.hom.left ≫ r.hom.left) ≫ π.hom.left := by
    rw [h.w, Category.assoc, ← fibreProduct.left_congr hrπ]
    rfl
  let κ₁ : Y ⟶ L := ObjectProperty.homMk (Over.homMk (pullback.lift _ _ w₁) (by
    change pullback.lift κ.hom.left (β.hom.left ≫ r.hom.left) w₁ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc, Over.w κ.hom]))
  have hκ : κ = κ₁ ≫ κ₂ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _).symm)
  have hφ₂ : SSet.leftFibrations φ₂.hom.left := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback φ.hom.left π.hom.left) hφ
  have sq₁ : IsPullback κ₁.hom.left β.hom.left φ₂.hom.left r.hom.left := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback φ.hom.left π.hom.left)
    rw [show κ₁.hom.left ≫ pullback.fst φ.hom.left π.hom.left = κ.hom.left from
      pullback.lift_fst _ _ _, show r.hom.left ≫ π.hom.left = a.hom.left from
      fibreProduct.left_congr hrπ]
    exact h
  have := isEquivalence_qcohHo_map_of_isPullback_section κ₁ β φ₂ r σ hr hσ hφ₂ sq₁
  have := isEquivalence_qcohHo_map_of_rlp κ₂
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback φ.hom.left π.hom.left).flip hπ)
  rw [hκ, op_comp, qcohHo.map_comp, Cat.Hom.comp_toFunctor]
  infer_instance

/-- A pointwise equivalence of first factors gives an equivalence of sheaves on fibre products. -/
theorem IsPointwiseEquivalence.isEquivalence_qcohHo_map_mapLeft {a : X ⟶ W}
    (ha : IsPointwiseEquivalence a) (g : W ⟶ V) {S : Prestack k} (t : S ⟶ V) :
    (qcohHo.map (fibreProduct.mapLeft (g := t) (f := a ≫ g) a rfl).op).toFunctor.IsEquivalence :=
  ha.isEquivalence_qcohHo_map_of_isPullback (fibreProduct.leftFibrations_fst g t)
    (fibreProduct.isPullback_fst_mapLeft a g t).flip

end DerivedGeometry.Prestack

end
