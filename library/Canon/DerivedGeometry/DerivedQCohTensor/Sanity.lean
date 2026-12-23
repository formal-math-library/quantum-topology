import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Segal
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.SymMonPullback
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Transports
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelTransport
import Canon.Lemmas.ClassicalLanglands.PointedSetPoints
import Canon.Lemmas.DerivedGeometry.SchemeFibreFunctors
import Canon.Lemmas.DerivedGeometry.SchemeFibreSlice
import Canon.Lemmas.DerivedGeometry.SkyscraperNotQuasicoherent
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.FurtherNotions.KFlatTuples.QuasicoherentTerms
import Canon.Lemmas.FurtherNotions.KFlatTuples.Single

/-!
# Tests for the symmetric monoidal derived category of quasi-coherent sheaves

* A sheaf in any degree is a complex of quasi-coherent sheaves exactly when it is quasi-coherent:
  the structure sheaf is one, the skyscraper at the point `(2)` of `Spec ℤ` with value the local
  ring is not.  Shifts and mapping cones keep the condition.  It concerns the terms, which may be
  any quasi-coherent sheaves in all degrees: some acyclic complex fails it.
* Maps of tuples of one K-flat complex over identities are maps of complexes, which are read off
  on homogeneous sections.
* For every map to the base the structure map over a scheme is its base change.  In the trivial
  family the fibre over a scheme holds the vertices of that scheme and of no other, with their
  number of points, and is the nerve of the pointed finite sets.
* In the trivial family changing the scheme is a pullback along any morphism; in particular the
  identity is a pullback along the identity; a map over pointed sets that moves along a
  non-invertible direction of the fibres is not.
* In the family of points of pointed sets, following the zero maps of pointed sets is no pullback.
* In a coCartesian family a pullback is a symmetric monoidal functor.
* In every family of derived categories of quasi-coherent sheaves the simplices over a scheme are a
  symmetric monoidal infinity-category with underlying infinity-category `D(X)`, the tensor
  product of K-flat complexes and the structure sheaf as unit, and a pullback is the inverse image
  of K-flat complexes.
* A family of derived categories of quasi-coherent sheaves exists; over each scheme it is a
  symmetric monoidal infinity-category, along each morphism it has a pullback, and the image of
  a K-flat complex lies over its scheme, as one point.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.DerivedQCohTensorSanity

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

/-- **Sheaves in one degree.**  A sheaf placed in degree `n` is a complex of quasi-coherent sheaves
exactly when it is quasi-coherent. -/
theorem isQuasicoherentComplex_single_iff {X : Scheme.{u}} (M : X.Modules) (n : ℤ) :
    isQuasicoherentComplex X ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M) ↔
      SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M :=
  FurtherNotions.KFlatTuples.isQuasicoherentComplex_single_iff M n

/-- The structure sheaf in degree zero is a complex of quasi-coherent sheaves. -/
theorem isQuasicoherentComplex_unitComplex (X : Scheme.{u}) :
    isQuasicoherentComplex X (unitComplex X) :=
  isKFlatQuasicoherent_le X _ (isKFlatQuasicoherent_single_unit (X := X))

/-- The skyscraper at the point `(2)` of `Spec ℤ` with value the local ring is no complex of
quasi-coherent sheaves, in whichever degree it stands. -/
theorem not_isQuasicoherentComplex_skyscraper (n : ℤ) :
    ¬ isQuasicoherentComplex (Spec (CommRingCat.of ℤ))
      ((HomologicalComplex.single (Spec (CommRingCat.of ℤ)).Modules (ComplexShape.up ℤ) n).obj
        (Modules.skyscraper Modules.pointTwoInt)) := fun h =>
  Modules.not_isQuasicoherent_skyscraper_pointTwoInt
    ((isQuasicoherentComplex_single_iff _ n).1 h)

/-- The condition does not change under shifts, in either direction. -/
theorem isQuasicoherentComplex_shift_iff {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ)
    (n : ℤ) : isQuasicoherentComplex X (K⟦n⟧) ↔ isQuasicoherentComplex X K :=
  FurtherNotions.KFlatTuples.isQuasicoherentComplex_shift_iff K n

/-- The mapping cone of a map of complexes of quasi-coherent sheaves is one. -/
theorem isQuasicoherentComplex_mappingCone {X : Scheme.{u}} {K L : CochainComplex X.Modules ℤ}
    (φ : K ⟶ L) (hK : isQuasicoherentComplex X K) (hL : isQuasicoherentComplex X L) :
    isQuasicoherentComplex X (CochainComplex.mappingCone φ) :=
  FurtherNotions.KFlatTuples.isQuasicoherentComplex_mappingCone φ hK hL

/-- The degrees are not bounded: every family of quasi-coherent sheaves, one for each degree, is the
family of terms of a complex of quasi-coherent sheaves. -/
theorem exists_isQuasicoherentComplex_terms {X : Scheme.{u}} (M : ℤ → X.Modules)
    (hM : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (M n)) :
    ∃ K : CochainComplex X.Modules ℤ, isQuasicoherentComplex X K ∧ K.X = M :=
  ⟨{ X := M, d := fun _ _ => 0 }, hM, rfl⟩

open CochainComplex CochainComplex.mappingCone in
/-- The terms count and not the cohomology sheaves: some acyclic complex, the mapping cone of the
identity of the skyscraper, is no complex of quasi-coherent sheaves. -/
theorem exists_acyclic_not_isQuasicoherentComplex :
    ∃ K : CochainComplex (Spec (CommRingCat.of ℤ)).Modules ℤ,
      K.Acyclic ∧ ¬ isQuasicoherentComplex _ K := by
  let K := (HomologicalComplex.single (Spec (CommRingCat.of ℤ)).Modules (ComplexShape.up ℤ) 0).obj
    (Modules.skyscraper Modules.pointTwoInt)
  have e : (mappingCone (𝟙 K)).X (-1) ≅ K.X 0 :=
    { hom := (fst (𝟙 K)).1.v (-1) 0 rfl
      inv := (inl (𝟙 K)).v 0 (-1) rfl
      hom_inv_id := by
        rw [← id_X (𝟙 K) (-1) 0 rfl, (HomologicalComplex.isZero_single_obj_X _ _ _ _
          (by decide)).eq_zero_of_tgt ((snd (𝟙 K)).v (-1) (-1) _), zero_comp, add_zero]
      inv_hom_id := inl_v_fst_v _ _ _ rfl }
  refine ⟨mappingCone (𝟙 K), fun n => ?_, fun h => not_isQuasicoherentComplex_skyscraper 0
    ((isQuasicoherentComplex_single_iff _ 0).2 ((Modules.qcProp _).prop_of_iso
      (e ≪≫ HomologicalComplex.singleObjXSelf _ 0 _) (h (-1))))⟩
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, (homotopyToZeroOfId K).homologyMap_eq n,
    HomologicalComplex.homologyMap_zero]

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- The morphism of tuples of a map of complexes lies over the identity of the scheme and of the
pointed set. -/
theorem single_map_proj (X : P.FullSubcategory)
    {K L : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (φ : K ⟶ L) :
    ((KFlatTuple.single X).map φ).base = 𝟙 X.obj ∧ ∀ i, ((KFlatTuple.single X).map φ).index i =
      some i :=
  ⟨rfl, fun _ => rfl⟩

/-- A map of complexes is read off from its morphism of tuples on homogeneous sections. -/
theorem single_map_value (X : P.FullSubcategory)
    {K L : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (φ : K ⟶ L) (U : X.obj.left.Opens)
    (n : ℤ) (s : Γ(K.obj.X n, U)) :
    (((KFlatTuple.single X).map φ).map ⟨0, Nat.one_pos⟩).app U (fun _ => ⟨n, s⟩) n =
      (φ.hom.f n).app U s := by
  refine congrArg ((φ.hom.f n).app U) ?_
  exact GradedSection.component_self (⟨n, s⟩ : GradedSection K.obj U)

/-- **Tuples of one complex.**  Every morphism between tuples of one complex over the identity of
the scheme and of the pointed set comes from exactly one map of complexes. -/
theorem existsUnique_single_map (X : P.FullSubcategory)
    {K L : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (KFlatTuple.single X).obj K ⟶ (KFlatTuple.single X).obj L) (hb : g.base = 𝟙 X.obj)
    (hi : g.index = some) : ∃! φ : K ⟶ L, (KFlatTuple.single X).map φ = g :=
  FurtherNotions.KFlatTuples.existsUnique_single_map X g hb hi

/-- In the trivial family, the vertex of `X` and `n` points lies over `X`, with `n` points. -/
theorem schemeFibreProj_pt (X : P.FullSubcategory) (n : ℕ)
    (h : operatorBase.pt X n ∈ (schemeFibre (𝟙 (operatorBase P)) X).obj (op ⦋0⦌)) :
    (schemeFibreProj (𝟙 (operatorBase P)) X).app (op ⦋0⦌) ⟨operatorBase.pt X n, h⟩ =
      NFin.pt n :=
  ComposableArrows.ext₀ rfl

/-- In the trivial family the vertices over `X` are those with scheme `X`. -/
theorem mem_schemeFibre_iff (X Y : P.FullSubcategory) (n : ℕ) :
    operatorBase.pt Y n ∈ (schemeFibre (𝟙 (operatorBase P)) X).obj (op ⦋0⦌) ↔ Y = X := by
  constructor
  · rintro ⟨⟨g⟩, hg⟩
    have h := congrArg (fun c : ComposableArrows P.FullSubcategoryᵒᵖ 0 => (c.obj 0).unop) hg
    exact h.symm
  · rintro rfl
    exact ⟨⟨𝟙 _⟩, ComposableArrows.ext₀ rfl⟩

/-- For every map `q` to the base, the structure map over `X` is the base change of `q` along the
map that sends a pointed finite set to itself and the scheme `X`. -/
theorem isPullback_schemeFibreProj_slice {E : SSet.{u + 1}} (q : E ⟶ operatorBase P)
    (X : P.FullSubcategory) :
    IsPullback (schemeFibre q X).ι (schemeFibreProj q X) q (operatorSlice X) :=
  isPullback_schemeFibreProj q X

/-- The trivial family has no sheaves: over every scheme its structure map is an isomorphism to the
nerve of the pointed finite sets. -/
theorem isIso_schemeFibreProj_id (X : P.FullSubcategory) :
    IsIso (schemeFibreProj (𝟙 (operatorBase P)) X) :=
  (isPullback_schemeFibreProj (𝟙 _) X).isIso_snd_of_isIso

/-- In the trivial family the identity is a pullback along the identity. -/
theorem isSymMonPullback_id (X : P.FullSubcategory) :
    IsSymMonPullback (𝟙 (operatorBase P)) (𝟙 X) (𝟙 _) := by
  refine ⟨Category.id_comp _, fst _ _ ≫ (schemeFibre (𝟙 (operatorBase P)) X).ι, ?_, ?_, ?_, ?_,
    fun _ => isCoCartesianEdge_id _⟩
  · rw [← Category.assoc, ι₀_fst, Category.id_comp]
  · rw [← Category.assoc, ι₁_fst]
  · have hv : yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) (𝟙 X).op).edge =
        (SSet.const (nerveEquiv.symm (op X)) : (Δ[1] : SSet.{u + 1}) ⟶ _) := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    rw [hv, Category.assoc,
      fibre_ι_comp (𝟙 (operatorBase P) ≫ operatorBase.toSchemes) (nerveEquiv.symm (op X))]
    rfl
  · rfl

/-- Changing the scheme to `Y`, keeping the pointed set. -/
def changeScheme (Y : P.FullSubcategory) :
    P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} ⥤ P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} :=
  ((Functor.const _).obj (op Y)).prod' (CategoryTheory.Prod.snd _ _)

/-- Changing the scheme, between the fibres of the trivial family. -/
def changeSchemeFibre (X Y : P.FullSubcategory) :
    (schemeFibre (𝟙 (operatorBase P)) X : SSet.{u + 1}) ⟶ schemeFibre (𝟙 (operatorBase P)) Y :=
  Subcomplex.lift ((schemeFibre (𝟙 (operatorBase P)) X).ι ≫ nerveMap (changeScheme Y))
    (range_le_fibre _ _ _ <| by
      ext d x
      exact Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

/-- Simplices of the two factors as a simplex of the base. -/
def toPair : nerve P.FullSubcategoryᵒᵖ ⊗ NFin.{u + 1} ⟶ operatorBase P where
  app _ := ↾fun xy => Functor.prod' xy.1 xy.2
  naturality _ _ _ := rfl

/-- In the trivial family changing the scheme is a pullback along every morphism. -/
theorem isSymMonPullback_changeScheme {X Y : P.FullSubcategory} (f : Y ⟶ X) :
    IsSymMonPullback (𝟙 (operatorBase P)) f (changeSchemeFibre X Y) := by
  let e : (Δ[1] : SSet.{u + 1}) ⟶ nerve P.FullSubcategoryᵒᵖ :=
    yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge
  have hX := fibre_ι_comp (𝟙 (operatorBase P) ≫ operatorBase.toSchemes) (nerveEquiv.symm (op X))
  refine ⟨rfl, lift (snd _ _ ≫ e) (fst _ _ ≫ schemeFibreProj _ X) ≫ toPair, ?_, ?_, rfl, rfl,
    fun _ => isCoCartesianEdge_id _⟩
  · have h₀ : ι₀ ≫ snd (schemeFibre (𝟙 (operatorBase P)) X : SSet.{u + 1}) Δ[1] ≫ e =
        SSet.const (nerveEquiv.symm (op X)) := by
      rw [ι₀_snd_assoc, SSet.const_comp]
      exact congrArg SSet.const ((InfinityCat.yonedaEquiv_symm_app_zero _).trans
        (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).src_eq)
    rw [← Category.assoc, comp_lift, h₀, ι₀_fst_assoc, ← hX]
    rfl
  · have h₁ : ι₁ ≫ snd (schemeFibre (𝟙 (operatorBase P)) X : SSet.{u + 1}) Δ[1] ≫ e =
        SSet.const (nerveEquiv.symm (op Y)) := by
      rw [ι₁_snd_assoc, SSet.const_comp]
      exact congrArg SSet.const ((InfinityCat.yonedaEquiv_symm_app_one _).trans
        (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).tgt_eq)
    rw [← Category.assoc, comp_lift, h₁, ι₁_fst_assoc]
    ext d x
    exact Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The trivial family times the arrow `0 ⟶ 1`. -/
def withArrow : nerve ((P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) × Fin 2) ⟶ operatorBase P :=
  nerveMap (CategoryTheory.Prod.fst _ _)

/-- The functor to the top of the arrow. -/
def toTop : (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) × Fin 2 ⥤
    (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) × Fin 2 :=
  (CategoryTheory.Prod.fst _ _).prod' ((Functor.const _).obj 1)

/-- Moving to the top of the arrow, as a map of the fibres over a scheme. -/
def toTopFibre (X : P.FullSubcategory) :
    (schemeFibre (withArrow (P := P)) X : SSet.{u + 1}) ⟶ schemeFibre (withArrow (P := P)) X :=
  Subcomplex.lift ((schemeFibre (withArrow (P := P)) X).ι ≫ nerveMap (toTop (P := P)))
    (range_le_fibre _ _ _ <| by
    rw [Category.assoc]
    exact fibre_ι_comp (withArrow (P := P) ≫ operatorBase.toSchemes) _)

/-- Moving to the top of the arrow keeps pointed sets but is no pullback: its edges are not
coCartesian. -/
theorem not_isSymMonPullback_toTop (X : P.FullSubcategory) :
    toTopFibre X ≫ schemeFibreProj withArrow X = schemeFibreProj withArrow X ∧
      ¬ IsSymMonPullback withArrow (𝟙 X) (toTopFibre X) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨-, h, h₀, h₁, -, -, hc⟩
  let x : nerve ((P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) × Fin 2) _⦋0⦌ :=
    ComposableArrows.mk₀ ((op X, FinPtd.of 1), (0 : Fin 2))
  have hx : x ∈ (schemeFibre (withArrow (P := P)) X).obj (op ⦋0⦌) :=
    ⟨⟨𝟙 _⟩, ComposableArrows.ext₀ rfl⟩
  let e := yonedaEquiv (lift (SSet.const
    (⟨x, hx⟩ : (schemeFibre (withArrow (P := P)) X : SSet.{u + 1}) _⦋0⦌)) (𝟙 Δ[1]) ≫ h)
  obtain ⟨a, b, m, he⟩ := ComposableArrows.mk₁_surjective e
  have hs := δ_one_component h ⟨x, hx⟩
  have ht := δ_zero_component h ⟨x, hx⟩
  rw [h₀] at hs
  rw [h₁] at ht
  have ha : a.2 = 0 := by
    have := congrArg (fun c : ComposableArrows _ 0 => (c.obj 0).2) hs
    rw [show yonedaEquiv _ = ComposableArrows.mk₁ m from he] at this
    exact this
  have hb : b.2 = 1 := by
    have := congrArg (fun c : ComposableArrows _ 0 => (c.obj 0).2) ht
    rw [show yonedaEquiv _ = ComposableArrows.mk₁ m from he] at this
    exact this
  have hm := (isCoCartesianEdge_nerveMap_mk₁_iff (CategoryTheory.Prod.fst _ _) m).1
    (he ▸ hc ⟨x, hx⟩)
  obtain ⟨k, -, -⟩ := hm (z := (b.1, a.2)) (m.1, 𝟙 a.2) (𝟙 _) (Category.comp_id _)
  have hle : b.2 ≤ a.2 := leOfHom k.2
  rw [ha, hb] at hle
  exact absurd hle (by decide)

/-- Replacing points by the base point follows the zero maps of pointed sets and is no pullback:
a pullback keeps the pointed sets fixed. -/
theorem not_isSymMonPullback_toBase (X : P.FullSubcategory) :
    PointedSetPoints.toBaseFibre X ≫ schemeFibreProj (PointedSetPoints.family P) X =
        schemeFibreProj (PointedSetPoints.family P) X ∧
      ¬ IsSymMonPullback (PointedSetPoints.family P) (𝟙 X) (PointedSetPoints.toBaseFibre X) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨-, h, h₀, h₁, -, hp, -⟩
  let x : (nerve (PointedSetPoints.points P).Elements) _⦋0⦌ :=
    ComposableArrows.mk₀ ⟨(op X, FinPtd.of 1), ULift.up (some 0)⟩
  have hx : x ∈ (schemeFibre (PointedSetPoints.family P) X).obj (op ⦋0⦌) :=
    ⟨⟨𝟙 _⟩, ComposableArrows.ext₀ rfl⟩
  let e := yonedaEquiv (lift (SSet.const
    (⟨x, hx⟩ : (schemeFibre (PointedSetPoints.family P) X : SSet.{u + 1}) _⦋0⦌)) (𝟙 Δ[1]) ≫ h)
  obtain ⟨a, b, m, he⟩ := ComposableArrows.mk₁_surjective e
  have hs := δ_one_component h ⟨x, hx⟩
  have ht := δ_zero_component h ⟨x, hx⟩
  rw [h₀] at hs
  rw [h₁] at ht
  have ha : a = ⟨(op X, FinPtd.of 1), ULift.up (some 0)⟩ := by
    have := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) hs
    rw [show yonedaEquiv _ = ComposableArrows.mk₁ m from he] at this
    exact this
  have hb : b = ⟨(op X, FinPtd.of 1), ULift.up none⟩ := by
    have := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) ht
    rw [show yonedaEquiv _ = ComposableArrows.mk₁ m from he] at this
    exact this
  subst ha hb
  let v : (schemeFibre (PointedSetPoints.family P) X : SSet.{u + 1}) _⦋0⦌ := ⟨x, hx⟩
  have hh : (PointedSetPoints.family P ≫ operatorBase.toFinPointed).app (op ⦋1⦌)
      (yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)) =
      yonedaEquiv (SSet.const ((schemeFibreProj (PointedSetPoints.family P) X).app (op ⦋0⦌) v) :
        (Δ[1] : SSet.{u + 1}) ⟶ NFin.{u + 1}) := by
    rw [← yonedaEquiv_comp, Category.assoc, hp, lift_fst_assoc, SSet.const_comp]
  rw [show yonedaEquiv _ = ComposableArrows.mk₁ m from he] at hh
  have hm : m.val.2 = 𝟙 (FinPtd.of.{u + 1} 1) := by
    have := congr_arg_heq (fun c : ComposableArrows FinPtd.{u + 1} 1 => c.hom) hh
    exact eq_of_heq this
  have hv := congrArg ULift.down m.2
  change (some 0 : Option (Fin 1)).bind m.val.2 = none at hv
  rw [hm] at hv
  exact Option.some_ne_none _ hv

/-- A pullback carries every vertex to the target of a coCartesian edge out of it. -/
theorem exists_isCoCartesianEdge_of_isSymMonPullback {E : SSet.{u + 1}} (q : E ⟶ operatorBase P)
    {X Y : P.FullSubcategory} (f : Y ⟶ X)
    (G : (schemeFibre q X : SSet.{u + 1}) ⟶ schemeFibre q Y) (hG : IsSymMonPullback q f G)
    (v : (schemeFibre q X : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : E _⦋1⦌, IsCoCartesianEdge q e ∧ E.δ 1 e = v.1 ∧
      E.δ 0 e = (G.app (op ⦋0⦌) v).1 := by
  obtain ⟨-, h, h₀, h₁, -, -, hc⟩ := hG
  exact ⟨_, hc v, by rw [δ_one_component, h₀]; rfl, by rw [δ_zero_component, h₁]; rfl⟩

/-- **Symmetric monoidal.**  In a coCartesian family, a pullback carries coCartesian edges to
coCartesian edges: it is a symmetric monoidal functor. -/
theorem isSymMonFunctor_of_isSymMonPullback {E : SSet.{u + 1}} {q : E ⟶ operatorBase P}
    (hq : IsCoCartesianFibration q) {X Y : P.FullSubcategory} {f : Y ⟶ X}
    {G : (schemeFibre q X : SSet.{u + 1}) ⟶ schemeFibre q Y} (hG : IsSymMonPullback q f G) :
    IsSymMonFunctor (schemeFibreProj q X) (schemeFibreProj q Y) G := by
  refine ⟨hG.1, fun e he => ?_⟩
  obtain ⟨-, h, h₀, h₁, -, -, hc⟩ := hG
  have : Quasicategory (operatorBase P) := inferInstanceAs (Quasicategory (nerve _))
  refine IsCoCartesianEdge.of_isPullback (isPullback_schemeFibreProj q Y) ?_
  rw [← NatTrans.comp_app_apply, ← h₁]
  refine isCoCartesianEdge_app_end hq.1 h e ?_ hc
  rw [h₀]
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
    (isPullback_schemeFibreProj q X) e).2 he

section Family

variable {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}

/-- **The derived category of a scheme.**  In every family of derived categories the simplices over
a quasi-compact separated scheme `X` are a symmetric monoidal infinity-category, whose underlying
infinity-category is `D(X)`. -/
theorem isSymmetricMonoidal_schemeFibreProj (h : IsDerivedQCohFamily P L q)
    (X : P.FullSubcategory) : IsSymmetricMonoidal (schemeFibreProj q X) ∧
      ∃ c : (familyValue q X : SSet.{u + 1}) ≅ underlying (schemeFibreProj q X),
        c.hom ≫ (underlying (schemeFibreProj q X)).ι ≫ (schemeFibre q X).ι =
          (familyValue q X).ι := by
  obtain ⟨c, hc', hc⟩ := exists_isIso_toPointsFibre q X 1
  exact ⟨h.isSymmetricMonoidal_schemeFibreProj X, @asIso _ _ _ _ c hc', hc⟩

/-- The ends of the edge of a morphism of tuples are the objects of its ends. -/
theorem δ_app_mk₁ (L : nerve (KFlatTuple P) ⟶ E) {A B : KFlatTuple P} (t : A ⟶ B) :
    E.δ 1 (L.app (op ⦋1⦌) (ComposableArrows.mk₁ t)) = L.app (op ⦋0⦌) (ComposableArrows.mk₀ A) ∧
      E.δ 0 (L.app (op ⦋1⦌) (ComposableArrows.mk₁ t)) = L.app (op ⦋0⦌) (ComposableArrows.mk₀ B) :=
  ⟨(δ_naturality_apply L 1 _).symm.trans (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)),
    (δ_naturality_apply L 0 _).symm.trans (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))⟩

open RelativeLocalization in
/-- In a family of derived categories, the edge of a strongly coCartesian morphism of tuples over a
scheme is coCartesian over the pointed finite sets. -/
theorem exists_isCoCartesianEdge_mk₁ (h : IsDerivedQCohFamily P L q) {X : P.FullSubcategory}
    {m n : ℕ} {K : Fin m → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {K' : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n) (t : (⟨X, m, K⟩ : KFlatTuple P) ⟶ ⟨X, n, K'⟩)
    (ht : (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((𝟙 (op X), α) : ((op X, FinPtd.of m) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of n)) t) :
    ∃ e : (schemeFibre q X : SSet.{u + 1}) _⦋1⦌, e.1 = L.app (op ⦋1⦌) (ComposableArrows.mk₁ t) ∧
      (schemeFibreProj q X).app (op ⦋1⦌) e = (nerve.edgeMk α).edge ∧
      IsCoCartesianEdge (schemeFibreProj q X) e := by
  have : Quasicategory E := h.isLocalization.1
  let φ : ((op X, FinPtd.of m) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of n) :=
    (𝟙 (op X), α)
  have sq := isPullback_schemeFibreProj q X
  have hq : q.app (op ⦋1⦌) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ t)) =
      (operatorSlice X).app (op ⦋1⦌) (nerve.edgeMk α).edge := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h.comp_proj _) _).trans ?_
    have hm : (KFlatTuple.proj.{u} (P := P)).map t = φ :=
      (IsHomLift.fac' (KFlatTuple.proj.{u} (P := P)) φ t).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    exact ComposableArrows.ext₁ rfl rfl
      (hm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨e, he, hp⟩ := exists_app_of_isPullback sq _ _ hq
  exact ⟨e, he, hp, IsCoCartesianEdge.of_isPullback sq (he ▸ isCoCartesianEdge_app_mk₁
    (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
    KFlatTuple.isStableVertical_verticalQuasiIso h.comp_proj
    h.isLocalizationAt_verticalQuasiIso _ (InfinityCat.isStronglyCocartesian_map_self φ t))⟩

/-- In a family of derived categories, a strongly coCartesian morphism of tuples over a scheme is a
coCartesian edge over it. -/
theorem exists_isCoCartesianEdge (h : IsDerivedQCohFamily P L q) {X : P.FullSubcategory} {m n : ℕ}
    {K : Fin m → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {K' : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n) (t : (⟨X, m, K⟩ : KFlatTuple P) ⟶ ⟨X, n, K'⟩)
    (ht : (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((𝟙 (op X), α) : ((op X, FinPtd.of m) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of n)) t) :
    ∃ e : (schemeFibre q X : SSet.{u + 1}) _⦋1⦌, IsCoCartesianEdge (schemeFibreProj q X) e ∧
      (schemeFibreProj q X).app (op ⦋1⦌) e = (nerve.edgeMk α).edge ∧
      E.δ 1 e.1 = L.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨X, m, K⟩ : KFlatTuple P)) ∧
      E.δ 0 e.1 = L.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨X, n, K'⟩ : KFlatTuple P)) :=
  let ⟨e, he, hp, hc⟩ := exists_isCoCartesianEdge_mk₁ h α t ht
  ⟨e, hc, hp, he ▸ δ_app_mk₁ L t⟩

/-- **The derived tensor product.**  In every family of derived categories the tensor product of
`D(X)^⊗` is, on K-flat complexes, their tensor product: it is reached from the pair by a
coCartesian edge that folds two points to one. -/
theorem exists_isCoCartesianEdge_tensor (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory)
    (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    ∃ e : (schemeFibre q X : SSet.{u + 1}) _⦋1⦌, IsCoCartesianEdge (schemeFibreProj q X) e ∧
      (schemeFibreProj q X).app (op ⦋1⦌) e = (NFin.fold 2).edge ∧
      E.δ 1 e.1 = L.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨X, 2, K⟩ : KFlatTuple P)) ∧
      E.δ 0 e.1 = L.app (op ⦋0⦌) (ComposableArrows.mk₀
        ((KFlatTuple.single X).obj ((kFlatTensor X.obj.left).obj (K 0, K 1)))) :=
  exists_isCoCartesianEdge h _ _ (KFlatTuple.isStronglyCocartesian_tensorHom K)

/-- **The unit.**  In every family of derived categories the unit of `D(X)^⊗` is the structure
sheaf: it is reached from no complex at all by a coCartesian edge. -/
theorem exists_isCoCartesianEdge_unit (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory) :
    ∃ e : (schemeFibre q X : SSet.{u + 1}) _⦋1⦌, IsCoCartesianEdge (schemeFibreProj q X) e ∧
      (schemeFibreProj q X).app (op ⦋1⦌) e = (NFin.fold 0).edge ∧
      E.δ 1 e.1 = L.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨X, 0, Fin.elim0⟩ : KFlatTuple P)) ∧
      E.δ 0 e.1 = L.app (op ⦋0⦌) (ComposableArrows.mk₀ ((KFlatTuple.single X).obj
        ⟨unitComplex X.obj.left, isKFlatQuasicoherent_single_unit (X := X.obj.left)⟩)) :=
  let t : (⟨X, 0, Fin.elim0⟩ : KFlatTuple P) ⟶ (KFlatTuple.single X).obj
      ⟨unitComplex X.obj.left, isKFlatQuasicoherent_single_unit (X := X.obj.left)⟩ :=
    { base := 𝟙 X.obj
      index := fun _ => some (0 : Fin 1)
      map _ := ComplexMultilinearMap.toUnit _ _ }
  exists_isCoCartesianEdge h _ t (KFlatTuple.isStronglyCocartesian_of_isUniversal t fun _ =>
    ComplexMultilinearMap.isUniversal_toUnit _ _)

/-- **Inverse image.**  In every family of derived categories a pullback along `f` is, on K-flat
complexes, their inverse image. -/
theorem exists_areNaturallyEquivalent_kFlatPullback (h : IsDerivedQCohFamily P L q)
    {X Y : P.FullSubcategory} {f : Y ⟶ X}
    {G : (schemeFibre q X : SSet.{u + 1}) ⟶ schemeFibre q Y} (hG : IsSymMonPullback q f G) :
    ∃ (l : ∀ Z : P.FullSubcategory, nerve (isKFlatQuasicoherent Z.obj.left).FullSubcategory ⟶
        (underlying (schemeFibreProj q Z) : SSet.{u + 1})),
      (∀ Z, l Z ≫ (underlying (schemeFibreProj q Z)).ι ≫ (schemeFibre q Z).ι =
        nerveMap (KFlatTuple.single Z) ≫ L) ∧
      AreNaturallyEquivalent (l X ≫ underlyingMap G hG.1)
        (nerveMap (kFlatPullback f.hom.left) ≫ l Y) := by
  choose j hj using exists_schemeUnderlyingIso q
  refine ⟨fun Z => h.modelLocalization Z ≫ (j Z).inv, fun Z => ?_, ?_⟩
  · rw [Category.assoc, ← hj, Iso.inv_hom_id_assoc, h.modelLocalization_ι]
  · have e := ((hG.isDerivedPullback (hj X) (hj Y)).areNaturallyEquivalent_modelLocalization
      h).comp_right (j Y).inv
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using e

end Family

/-- The derived categories of quasi-coherent sheaves themselves: they form a family in which the
simplices over every scheme are a symmetric monoidal infinity-category, every morphism of schemes
has a symmetric monoidal pullback, and every K-flat complex on a scheme is an object over it. -/
theorem exists_isDerivedQCohFamily_symMon (P : ObjectProperty (Over S)) :
    ∃ (E : SSet.{u + 1}) (L : nerve (KFlatTuple P) ⟶ E) (q : E ⟶ operatorBase P),
      IsDerivedQCohFamily P L q ∧ (∀ X, IsSymmetricMonoidal (schemeFibreProj q X)) ∧
      (∀ {X Y : P.FullSubcategory} (f : Y ⟶ X), ∃ G, IsSymMonPullback q f G) ∧
      ∀ (X : P.FullSubcategory) (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory),
        ∃ v : (schemeFibre q X : SSet.{u + 1}) _⦋0⦌,
          v.1 = L.app (op ⦋0⦌) (ComposableArrows.mk₀ ((KFlatTuple.single X).obj K)) ∧
            (schemeFibreProj q X).app (op ⦋0⦌) v = NFin.pt 1 := by
  obtain ⟨E, L, q, h, hq⟩ := exists_isDerivedQCohFamily P
  refine ⟨E, L, q, h, h.isSymmetricMonoidal_schemeFibreProj,
    fun f => exists_isSymMonPullback hq f, fun X K => ?_⟩
  have hp := congrArg (fun g : nerve (KFlatTuple P) ⟶ operatorBase P =>
    g.app (op ⦋0⦌) (ComposableArrows.mk₀ ((KFlatTuple.single X).obj K))) h.comp_proj
  refine ⟨⟨L.app (op ⦋0⦌) (ComposableArrows.mk₀ ((KFlatTuple.single X).obj K)), ⟨⟨𝟙 _⟩, ?_⟩⟩,
    rfl, ?_⟩
  · refine Eq.trans ?_ (congrArg (operatorBase.toSchemes.app (op ⦋0⦌)) hp).symm
    exact ComposableArrows.ext₀ rfl
  · refine (congrArg (operatorBase.toFinPointed.app (op ⦋0⦌)) hp).trans ?_
    exact ComposableArrows.ext₀ rfl

end AlgebraicGeometry.Scheme.DerivedQCohTensorSanity

end
