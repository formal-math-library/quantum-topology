import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.FlatPullback
import Canon.Lemmas.ClassicalLanglands.Mukai.LineComplex
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelObjects
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Inverse images and tensor products of sheaves placed in a degree

In a family of derived categories the derived inverse image along a flat morphism sends a sheaf
in a degree to its inverse image in that degree, and so does any derived inverse image on line
bundles.  The derived tensor product of line bundles in degrees `n` and `m` is their tensor
product in degree `n + m`.  A line bundle in a degree is a K-flat complex, which computes both.

## Main definitions and results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isSheafInDegree_single`: the value at a line
  bundle placed in a degree.
* `AlgebraicGeometry.Scheme.IsFamilyPullback.isSheafInDegree_of_flat` and
  `AlgebraicGeometry.Scheme.IsFamilyPullback.isSheafInDegree_of_isInvertible`.
* `AlgebraicGeometry.Scheme.IsFamilyTensor.isSheafInDegree_of_isInvertible`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

open Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} {X Y : P.FullSubcategory}

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily P L q)
include h

/-- Being a sheaf in a degree is invariant under invertible edges. -/
theorem isSheafInDegree_of_edge {M : X.obj.left.Modules} {n : ℤ}
    {x y : (familyValue q X : SSet.{u + 1}) _⦋0⦌} {e : Edge x y}
    (he : InfinityCat.IsInvertibleEdge e) (hy : IsPlacedSheaf q L M n y) :
    IsPlacedSheaf q L M n x := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨K, hK, hK'⟩ := hy
  obtain ⟨e', he'⟩ := (h.isRepresentedBy_iff y K).1 hK
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at he he'
  refine ⟨K, (h.isRepresentedBy_iff x K).2 (exists_isInvertibleEdge_of_iso ?_), hK'⟩
  exact asIso (Truncated.HomotopyCategory.homMk e.toTruncated) ≪≫
    asIso (Truncated.HomotopyCategory.homMk e'.toTruncated)

/-- The value at a complex with cohomology in one degree is that sheaf in that degree. -/
theorem isSheafInDegree_modelLocalization {M : X.obj.left.Modules} {n : ℤ}
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (h₀ : ∀ p : ℤ, p ≠ n → IsZero (K.obj.homology p)) (e : K.obj.homology n ≅ M) :
    IsPlacedSheaf q L M n ((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K)) :=
  ⟨K, (h.isRepresentedBy_iff _ K).2 ⟨Edge.id _, isInvertibleEdge_id _⟩, h₀, ⟨e⟩⟩

/-- The value at a line bundle placed in a degree. -/
theorem isSheafInDegree_single {M : X.obj.left.Modules} (hM : M.IsInvertible) (n : ℤ) :
    IsPlacedSheaf q L M n ((h.modelLocalization X).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨_, isKFlatQuasicoherent_single hM n⟩)) :=
  h.isSheafInDegree_modelLocalization ⟨_, isKFlatQuasicoherent_single hM n⟩
    (fun _ hp ↦ isZero_single_obj_homology _ _ _ _ hp)
    (singleObjHomologySelfIso _ n M)

end IsDerivedQCohFamily

variable {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} {f : Y ⟶ X}

/-- The value of a derived inverse image at a represented object is the inverse image of the
complex. -/
theorem IsFamilyPullback.exists_edge_modelLocalization (hF : IsFamilyPullback q f F)
    (h : IsDerivedQCohFamily P L q) {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (hK : IsModelledOn q L x K) :
    ∃ e : Edge (F.app _ x) ((h.modelLocalization Y).app (op ⦋0⦌)
        (nerveEquiv.symm ((kFlatPullback f.hom.left).obj K))),
      InfinityCat.IsInvertibleEdge e := by
  have := h.quasicategory_derivedQCoh X
  have := h.quasicategory_derivedQCoh Y
  obtain ⟨e, he⟩ := (h.isRepresentedBy_iff x K).1 hK
  have he₁ := he.map F
  obtain ⟨e₂, he₂⟩ := (hF.areNaturallyEquivalent_modelLocalization h).exists_edge
    (nerveEquiv.symm K)
  have hv : (nerveMap (kFlatPullback f.hom.left) ≫ h.modelLocalization Y).app (op ⦋0⦌)
      (nerveEquiv.symm K) = (h.modelLocalization Y).app (op ⦋0⦌)
        (nerveEquiv.symm ((kFlatPullback f.hom.left).obj K)) :=
    congrArg ((h.modelLocalization Y).app (op ⦋0⦌)) (nerveEquiv.injective rfl)
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at he₁ he₂
  exact exists_isInvertibleEdge_of_iso
    (asIso (Truncated.HomotopyCategory.homMk (e.map F).toTruncated) ≪≫
      asIso (Truncated.HomotopyCategory.homMk e₂.toTruncated) ≪≫
      eqToIso (congrArg (fun v => Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (familyValue q Y : SSet.{u + 1})) v) hv))

/-- **Derived inverse image along a flat morphism of a sheaf in a degree.** -/
theorem IsFamilyPullback.isSheafInDegree_of_flat (hF : IsFamilyPullback q f F)
    (h : IsDerivedQCohFamily P L q) [Flat f.hom.left] [QuasiCompact f.hom.left]
    [QuasiSeparated f.hom.left] {M : X.obj.left.Modules} {n : ℤ}
    {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M n c) :
    IsPlacedSheaf q L ((Modules.pullback f.hom.left).obj M) n (F.app _ c) := by
  obtain ⟨K, hK, h₀, ⟨eM⟩⟩ := hc
  obtain ⟨e, he⟩ := hF.exists_edge_modelLocalization h hK
  refine h.isSheafInDegree_of_edge he ?_
  have := preservesHomology_qcPullback f.hom.left
  let i (p : ℤ) : ((kFlatPullback f.hom.left).obj K).obj.homology p ≅
      (Modules.pullback f.hom.left).obj (K.obj.homology p) :=
    ((((qcPullback f.hom.left).mapHomologicalComplex (.up ℤ)).obj
        (Scheme.liftQuasicoherent K.obj K.property.1)).sc p).mapHomologyIso
          (qcProp Y.obj.left).ι ≪≫
      (qcProp Y.obj.left).ι.mapIso
        (((Scheme.liftQuasicoherent K.obj K.property.1).sc p).mapHomologyIso
          (qcPullback f.hom.left)) ≪≫
      (Modules.pullback f.hom.left).mapIso (homologyLiftIso K.obj K.property.1 p)
  have : (Modules.pullback f.hom.left).Additive :=
    (pullbackPushforwardAdjunction f.hom.left).left_adjoint_additive
  exact h.isSheafInDegree_modelLocalization _
    (fun p hp ↦ ((Modules.pullback f.hom.left).map_isZero (h₀ p hp)).of_iso (i p))
    (i n ≪≫ (Modules.pullback f.hom.left).mapIso eM)

/-- **Derived inverse image of a line bundle in a degree.** -/
theorem IsFamilyPullback.isSheafInDegree_of_isInvertible (hF : IsFamilyPullback q f F)
    (h : IsDerivedQCohFamily P L q) [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
    {M : X.obj.left.Modules} (hM : M.IsInvertible) {n : ℤ}
    {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M n c) :
    IsPlacedSheaf q L ((Modules.pullback f.hom.left).obj M) n (F.app _ c) := by
  obtain ⟨a, ha⟩ := h.exists_edge_of_isSheafInDegree (Iso.refl M) hc
    (h.isSheafInDegree_single hM n)
  obtain ⟨e, he⟩ := hF.exists_edge_modelLocalization h
    ((h.isRepresentedBy_iff c ⟨_, isKFlatQuasicoherent_single hM n⟩).2 ⟨a, ha⟩)
  refine h.isSheafInDegree_of_edge he ?_
  have : (Modules.pullback f.hom.left).Additive :=
    (pullbackPushforwardAdjunction f.hom.left).left_adjoint_additive
  let i : ((kFlatPullback f.hom.left).obj ⟨_, isKFlatQuasicoherent_single hM n⟩).obj ≅
      (HomologicalComplex.single Y.obj.left.Modules (.up ℤ) n).obj
        ((Modules.pullback f.hom.left).obj M) :=
    (singleMapHomologicalComplex (Modules.pullback f.hom.left) (.up ℤ) n).app M
  exact h.isSheafInDegree_modelLocalization _
    (fun p hp ↦ (isZero_single_obj_homology _ _ _ _ hp).of_iso
      ((homologyFunctor _ _ p).mapIso i))
    ((homologyFunctor _ _ n).mapIso i ≪≫ singleObjHomologySelfIso _ n _)

/-- The value of a derived tensor product at represented objects is the tensor product of the
complexes. -/
theorem IsFamilyTensor.exists_edge_modelLocalization
    {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hT : IsFamilyTensor q X T) (h : IsDerivedQCohFamily P L q)
    {x y : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (hK : IsModelledOn q L x K) (hK' : IsModelledOn q L y K') :
    ∃ e : Edge (T.app (op ⦋0⦌) (x, y)) ((h.modelLocalization X).app (op ⦋0⦌)
        (nerveEquiv.symm ((kFlatTensor X.obj.left).obj (K, K')))),
      InfinityCat.IsInvertibleEdge e := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨e, he⟩ := (h.isRepresentedBy_iff x K).1 hK
  obtain ⟨e', he'⟩ := (h.isRepresentedBy_iff y K').1 hK'
  obtain ⟨e₂, he₂⟩ := (hT.areNaturallyEquivalent_modelLocalization h).exists_edge
    (nerveEquiv.symm (K, K'))
  let d : Edge (X := (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1})) (x, y)
      ((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K),
        (h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K')) :=
    Edge.mk (e.edge, e'.edge) (Prod.ext e.src_eq e'.src_eq) (Prod.ext e.tgt_eq e'.tgt_eq)
  have hd := IsInvertibleEdge.map (IsInvertibleEdge.of_prod (e := d) he he') T
  have hp : T.app (op ⦋0⦌) ((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K),
      (h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K')) =
      (h.pairLocalization X ≫ T).app (op ⦋0⦌) (nerveEquiv.symm (K, K')) :=
    congrArg (T.app (op ⦋0⦌)) (Prod.ext
      (congrArg ((h.modelLocalization X).app (op ⦋0⦌)) (nerveEquiv.injective rfl))
      (congrArg ((h.modelLocalization X).app (op ⦋0⦌)) (nerveEquiv.injective rfl)))
  have hv : (nerveMap (kFlatTensor X.obj.left) ≫ h.modelLocalization X).app (op ⦋0⦌)
      (nerveEquiv.symm (K, K')) = (h.modelLocalization X).app (op ⦋0⦌)
        (nerveEquiv.symm ((kFlatTensor X.obj.left).obj (K, K'))) :=
    congrArg ((h.modelLocalization X).app (op ⦋0⦌)) (nerveEquiv.injective rfl)
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at hd he₂
  exact exists_isInvertibleEdge_of_iso
    (asIso (Truncated.HomotopyCategory.homMk (d.map T).toTruncated) ≪≫
      eqToIso (congrArg (fun v => Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (familyValue q X : SSet.{u + 1})) v) hp) ≪≫
      asIso (Truncated.HomotopyCategory.homMk e₂.toTruncated) ≪≫
      eqToIso (congrArg (fun v => Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (familyValue q X : SSet.{u + 1})) v) hv))

/-- **Derived tensor product of line bundles in degrees.** -/
theorem IsFamilyTensor.isSheafInDegree_of_isInvertible
    {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hT : IsFamilyTensor q X T) (h : IsDerivedQCohFamily P L q)
    [X.obj.left.IsSeparated] [CompactSpace X.obj.left] {M N : X.obj.left.Modules}
    (hM : M.IsInvertible) (hN : N.IsInvertible) {n m : ℤ}
    {c d : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M n c)
    (hd : IsPlacedSheaf q L N m d) :
    IsPlacedSheaf q L (Modules.tensorObj M N) (n + m) (T.app (op ⦋0⦌) (c, d)) := by
  obtain ⟨a, ha⟩ := h.exists_edge_of_isSheafInDegree (Iso.refl M) hc
    (h.isSheafInDegree_single hM n)
  obtain ⟨b, hb⟩ := h.exists_edge_of_isSheafInDegree (Iso.refl N) hd
    (h.isSheafInDegree_single hN m)
  obtain ⟨e, he⟩ := hT.exists_edge_modelLocalization h
    ((h.isRepresentedBy_iff c ⟨_, isKFlatQuasicoherent_single hM n⟩).2 ⟨a, ha⟩)
    ((h.isRepresentedBy_iff d ⟨_, isKFlatQuasicoherent_single hN m⟩).2 ⟨b, hb⟩)
  refine h.isSheafInDegree_of_edge he ?_
  obtain ⟨i⟩ := Modules.nonempty_tensorComplex_single_iso M N (p := n) (q := m) (n := n + m) rfl
  exact h.isSheafInDegree_modelLocalization _
    (fun p hp ↦ (isZero_single_obj_homology _ _ _ _ hp).of_iso
      ((homologyFunctor _ _ p).mapIso i))
    ((homologyFunctor _ _ (n + m)).mapIso i ≪≫ singleObjHomologySelfIso _ (n + m) _)

end AlgebraicGeometry.Scheme
