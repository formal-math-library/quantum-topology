import Canon.AlgebraicGeometry.Stack.Artin
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RingHom.Smooth

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry.ArtinSanity

variable {S : Scheme.{u}}

/-- A scheme `X` over `S` as an Artin stack: the trivial groupoid `X ⇉ X`. -/
def ofScheme {X : Scheme.{u}} (p : X ⟶ S) : ArtinStack S where
  obj := X
  arr := X
  toBase := p
  src := 𝟙 X
  tgt := 𝟙 X
  unit := 𝟙 X
  inv := 𝟙 X
  comp := pullback.fst (𝟙 X) (𝟙 X)
  src_toBase := rfl
  unit_src := Category.id_comp _
  unit_tgt := Category.id_comp _
  inv_src := Category.id_comp _
  inv_tgt := Category.id_comp _
  comp_src := pullback.condition
  comp_tgt := rfl
  unit_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _)
  comp_unit := pullback.lift_fst _ _ _
  inv_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  comp_inv := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  assoc := (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  smooth_src := inferInstance
  smooth_tgt := inferInstance

/-- The Čech groupoid `U ×_S U ⇉ U` of a smooth morphism `p : U → S`: an arrow `(a, b)` goes from
`b` to `a`, and `(a, b) ∘ (b, d) = (a, d)`. -/
def cech {U : Scheme.{u}} (p : U ⟶ S) [Smooth p] : ArtinStack S where
  obj := U
  arr := pullback p p
  toBase := p
  src := pullback.snd p p
  tgt := pullback.fst p p
  unit := pullback.diagonal p
  inv := pullback.lift (pullback.snd p p) (pullback.fst p p) pullback.condition.symm
  comp := pullback.lift (pullback.fst (pullback.snd p p) (pullback.fst p p) ≫ pullback.fst p p)
    (pullback.snd (pullback.snd p p) (pullback.fst p p) ≫ pullback.snd p p)
    (by simp only [Category.assoc, pullback.condition, pullback.condition_assoc])
  src_toBase := pullback.condition.symm
  unit_src := by
    simp only [pullback.diagonal_snd]
  unit_tgt := by
    simp only [pullback.diagonal_fst]
  inv_src := by
    simp only [pullback.lift_snd]
  inv_tgt := by
    simp only [pullback.lift_fst]
  comp_src := by
    simp only [pullback.lift_snd]
  comp_tgt := by
    simp only [pullback.lift_fst]
  unit_comp := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst]
  comp_unit := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_snd]
  inv_comp := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst,
      pullback.diagonal_snd]
  comp_inv := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst,
      pullback.diagonal_snd]
  assoc := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc]
  smooth_src := inferInstance
  smooth_tgt := inferInstance

/-- Every scheme over `S` is an Artin stack over `S` (atlas and arrows both `X`). -/
theorem exists_artinStack_ofScheme {X : Scheme.{u}} (p : X ⟶ S) :
    ∃ 𝒳 : ArtinStack S, 𝒳.obj = X ∧ 𝒳.arr = X :=
  ⟨ofScheme p, rfl, rfl⟩

/-- The Čech groupoid of a smooth morphism `U → S`, whose source and target are smooth but in
general not étale, presents an Artin stack. -/
theorem exists_artinStack_cech {U : Scheme.{u}} (p : U ⟶ S) [Smooth p] :
    ∃ 𝒳 : ArtinStack S, 𝒳.obj = U ∧ 𝒳.arr = pullback p p :=
  ⟨cech p, rfl, rfl⟩

/-- A separated scheme, regarded as a stack, has affine diagonal (it is a closed
immersion). -/
theorem hasAffineDiagonal_ofScheme {X : Scheme.{u}} (p : X ⟶ S) [IsSeparated p] :
    (ofScheme p).HasAffineDiagonal := by
  show IsAffineHom (pullback.diagonal p)
  infer_instance

/-- The Čech groupoid of any smooth `U → S` (even with `U` non-separated) has affine diagonal:
its diagonal `(tgt, src)` is the identity of `U ×_S U`. -/
theorem hasAffineDiagonal_cech {U : Scheme.{u}} (p : U ⟶ S) [Smooth p] :
    (cech p).HasAffineDiagonal := by
  have h : pullback.lift (pullback.fst p p) (pullback.snd p p) pullback.condition = 𝟙 _ := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd, Category.id_comp]
  show IsAffineHom (pullback.lift (pullback.fst p p) (pullback.snd p p) pullback.condition)
  rw [h]
  infer_instance

/-- A smooth separated quasi-compact scheme over `S` (a smooth variety), regarded as a
stack, satisfies condition (310). -/
theorem isSmoothQuasiCompactAffineDiagonal_ofScheme {X : Scheme.{u}} (p : X ⟶ S) [Smooth p]
    [IsSeparated p] [CompactSpace X] : (ofScheme p).IsSmoothQuasiCompactAffineDiagonal where
  smooth := ‹Smooth p›
  quasiCompact := ⟨⊤, by
    rw [TopologicalSpace.Opens.coe_top]
    exact (isCompact_univ : IsCompact (Set.univ : Set X)), fun x => ⟨x, trivial, rfl⟩⟩
  affineDiagonal := hasAffineDiagonal_ofScheme p

/-- Non-instance: a scheme over `S` satisfying the standing hypotheses of (310) is smooth over
`S`. -/
theorem smooth_of_ofScheme {X : Scheme.{u}} (p : X ⟶ S)
    (h : (ofScheme p).IsSmoothQuasiCompactAffineDiagonal) : Smooth p :=
  h.smooth

/-- Non-instance: a scheme satisfying the standing hypotheses of (310) is quasi-compact. -/
theorem compactSpace_of_ofScheme {X : Scheme.{u}} (p : X ⟶ S)
    (h : (ofScheme p).IsSmoothQuasiCompactAffineDiagonal) : CompactSpace X := by
  obtain ⟨V, hV, hcov⟩ := h.quasiCompact
  have hV' : (V : Set (ofScheme p).obj) = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨r, hr, hrx⟩ := hcov x
    have hrx' : r = x := hrx
    subst hrx'
    exact hr
  have hU : IsCompact (Set.univ : Set (ofScheme p).obj) := hV' ▸ hV
  exact ⟨hU⟩

/-- The identity morphism of a presentation. -/
def homId (𝒳 : ArtinStack S) : 𝒳.Hom 𝒳 where
  obj := 𝟙 _
  arr := 𝟙 _
  obj_toBase := Category.id_comp _
  src_obj := by rw [Category.comp_id, Category.id_comp]
  tgt_obj := by rw [Category.comp_id, Category.id_comp]
  unit_arr := by rw [Category.comp_id, Category.id_comp]
  comp_arr := by
    rw [Category.comp_id, pullback.map_id, Category.id_comp]

/-- The identity of a presentation is a weak equivalence. -/
theorem isWeakEquivalence_homId (𝒳 : ArtinStack S) : (homId 𝒳).IsWeakEquivalence where
  isPullback := by
    have : pullback.map 𝒳.toBase 𝒳.toBase 𝒳.toBase 𝒳.toBase (homId 𝒳).obj (homId 𝒳).obj (𝟙 S)
        (by rw [Category.comp_id, (homId 𝒳).obj_toBase])
        (by rw [Category.comp_id, (homId 𝒳).obj_toBase]) = 𝟙 _ := pullback.map_id
    rw [this]
    have : IsIso (homId 𝒳).arr := inferInstanceAs (IsIso (𝟙 _))
    exact IsPullback.of_horiz_isIso ⟨by simp only [homId, Category.id_comp, Category.comp_id]⟩
  smooth := by
    show Smooth (pullback.snd (𝟙 𝒳.obj) 𝒳.src ≫ 𝒳.tgt)
    have := 𝒳.smooth_tgt
    infer_instance
  surjective := by
    show Surjective (pullback.snd (𝟙 𝒳.obj) 𝒳.src ≫ 𝒳.tgt)
    have : Surjective 𝒳.tgt := ⟨fun x => ⟨𝒳.unit x, by
      rw [← Scheme.Hom.comp_apply, 𝒳.unit_tgt]; rfl⟩⟩
    infer_instance

/-- Morita equivalence is reflexive. -/
theorem moritaEquiv_refl (𝒳 : ArtinStack S) : 𝒳.MoritaEquiv 𝒳 :=
  ⟨𝒳, homId 𝒳, homId 𝒳, isWeakEquivalence_homId 𝒳, isWeakEquivalence_homId 𝒳⟩

/-- Weak equivalences reflect affine diagonal. -/
theorem hasAffineDiagonal_of_isWeakEquivalence {𝒳 𝒴 : ArtinStack S} {φ : 𝒳.Hom 𝒴}
    (hφ : φ.IsWeakEquivalence) (h𝒴 : 𝒴.HasAffineDiagonal) : 𝒳.HasAffineDiagonal :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) hφ.isPullback h𝒴

/-- No weak equivalence from a presentation with no objects to one with objects. -/
theorem not_isWeakEquivalence_of_isEmpty {𝒳 𝒴 : ArtinStack S} [IsEmpty 𝒳.obj] (y : 𝒴.obj)
    (φ : 𝒳.Hom 𝒴) : ¬ φ.IsWeakEquivalence := fun hφ => by
  obtain ⟨z, -⟩ := hφ.surjective.surj y
  exact isEmptyElim (pullback.fst φ.obj 𝒴.src z)

/-- A presentation with no objects is not Morita equivalent to one with objects. -/
theorem not_moritaEquiv_of_isEmpty {𝒳 𝒴 : ArtinStack S} [IsEmpty 𝒳.obj] (y : 𝒴.obj) :
    ¬ 𝒳.MoritaEquiv 𝒴 := by
  rintro ⟨𝒵, f, g, -, hg⟩
  have : IsEmpty 𝒵.obj := ⟨fun z => isEmptyElim (f.obj z)⟩
  exact not_isWeakEquivalence_of_isEmpty y g hg

/-- The morphism from the Čech groupoid of `p : U → S` to the trivial groupoid `S ⇉ S`. -/
def cechHom {U : Scheme.{u}} (p : U ⟶ S) [Smooth p] : (cech p).Hom (ofScheme (𝟙 S)) where
  obj := p
  arr := pullback.fst p p ≫ p
  obj_toBase := Category.comp_id _
  src_obj := by
    show pullback.snd p p ≫ p = (pullback.fst p p ≫ p) ≫ 𝟙 S
    rw [Category.comp_id, pullback.condition]
  tgt_obj := (Category.comp_id _).symm
  unit_arr := by
    show pullback.diagonal p ≫ pullback.fst p p ≫ p = p ≫ 𝟙 S
    rw [pullback.diagonal_fst_assoc, Category.comp_id]
  comp_arr := by
    show pullback.lift (pullback.fst (pullback.snd p p) (pullback.fst p p) ≫ pullback.fst p p)
        (pullback.snd (pullback.snd p p) (pullback.fst p p) ≫ pullback.snd p p) _ ≫
          pullback.fst p p ≫ p =
      pullback.map (pullback.snd p p) (pullback.fst p p) (𝟙 S) (𝟙 S) (pullback.fst p p ≫ p)
        (pullback.fst p p ≫ p) p _ _ ≫ pullback.fst (𝟙 S) (𝟙 S)
    simp only [pullback.map, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]

/-- The diagonal `S → S ×_S S` of `𝟙 S` is an isomorphism. -/
theorem isIso_lift_id : IsIso (pullback.lift (f := 𝟙 S) (g := 𝟙 S) (𝟙 S) (𝟙 S) rfl) := by
  refine ⟨⟨pullback.fst _ _, pullback.lift_fst _ _ _, ?_⟩⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
    simpa only [Category.comp_id] using pullback.condition (f := 𝟙 S) (g := 𝟙 S)

/-- The Čech groupoid of a smooth surjective cover `U → S` maps to `S ⇉ S` by a weak
equivalence. -/
theorem isWeakEquivalence_cechHom {U : Scheme.{u}} (p : U ⟶ S) [Smooth p] [Surjective p] :
    (cechHom p).IsWeakEquivalence where
  isPullback := by
    have e₁ : pullback.lift (pullback.fst p p) (pullback.snd p p) pullback.condition = 𝟙 _ := by
      apply pullback.hom_ext <;>
        simp only [pullback.lift_fst, pullback.lift_snd, Category.id_comp]
    have h₁ : IsIso (pullback.lift (cech p).tgt (cech p).src (cech p).src_toBase.symm) := by
      have : IsIso (pullback.lift (pullback.fst p p) (pullback.snd p p) pullback.condition) := by
        rw [e₁]; exact IsIso.id _
      exact this
    have h₂ : IsIso (pullback.lift (ofScheme (𝟙 S)).tgt (ofScheme (𝟙 S)).src
        (ofScheme (𝟙 S)).src_toBase.symm) := isIso_lift_id
    refine IsPullback.of_vert_isIso ⟨?_⟩
    show (pullback.fst p p ≫ p) ≫ pullback.lift (f := 𝟙 S) (g := 𝟙 S) (𝟙 S) (𝟙 S) rfl =
      pullback.lift (pullback.fst p p) (pullback.snd p p) pullback.condition ≫
        pullback.map p p (𝟙 S) (𝟙 S) p p (𝟙 S) rfl rfl
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.comp_id, pullback.condition]
  smooth := by
    show Smooth (pullback.snd p (𝟙 S) ≫ 𝟙 S)
    infer_instance
  surjective := by
    show Surjective (pullback.snd p (𝟙 S) ≫ 𝟙 S)
    infer_instance

/-- The Čech groupoid of a smooth surjective cover `U → S` and the trivial groupoid `S ⇉ S`
present the same stack. -/
theorem moritaEquiv_cech {U : Scheme.{u}} (p : U ⟶ S) [Smooth p] [Surjective p] :
    (cech p).MoritaEquiv (ofScheme (𝟙 S)) :=
  ⟨cech p, homId _, cechHom p, isWeakEquivalence_homId _, isWeakEquivalence_cechHom p⟩

/-- The trivial action of a monoid object `G` on `Z`: the action map is `pr₂ : G ×_S Z → Z`. -/
abbrev trivialAction (G Z : Over S) [MonObj G] : ModObj G Z where
  smul := snd G Z
  one_smul := by
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft, whiskerRight_snd,
      selfLeftAction_actionUnitIso, leftUnitor_hom]
  mul_smul := by
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft, whiskerRight_snd,
      selfLeftAction_actionAssocIso, selfLeftAction_actionHomRight, whiskerLeft_snd,
      associator_hom_snd_snd]

/-- The translation action of any group scheme on itself is proper: `Ψ(g, h) = (g h, h)` is an
isomorphism with inverse `(a, h) ↦ (a h⁻¹, h)`. -/
theorem isProperAction_regular (G : Over S) [GrpObj G] :
    letI := ModObj.regular G; IsProperAction G G := by
  let := ModObj.regular G
  have hμ : μ[G] = fst G G * snd G G := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  have h₁ : lift (fst G G * (snd G G)⁻¹) (snd G G) ≫ lift μ[G] (snd G G) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      rw [← Hom.mul_def, inv_mul_cancel_right]
    · simp only [comp_lift, lift_snd, Category.id_comp]
  have h₂ : lift μ[G] (snd G G) ≫ lift (fst G G * (snd G G)⁻¹) (snd G G) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp, MonObj.comp_mul, GrpObj.comp_inv,
        lift_snd]
      rw [hμ, mul_inv_cancel_right]
    · simp only [comp_lift, lift_snd, Category.id_comp]
  have : IsIso (lift μ[G] (snd G G)).left :=
    ⟨⟨(lift (fst G G * (snd G G)⁻¹) (snd G G)).left,
      by rw [← Over.comp_left, h₂, Over.id_left], by rw [← Over.comp_left, h₁, Over.id_left]⟩⟩
  show IsProper (lift μ[G] (snd G G)).left
  infer_instance

/-- The trivial action of a proper group scheme on a separated scheme is proper: `Ψ` is
`pr₂ : G ×_S Z → Z` followed by the diagonal of `Z`. -/
theorem isProperAction_trivialAction (G Z : Over S) [GrpObj G] [IsProper G.hom]
    [IsSeparated Z.hom] : letI := trivialAction G Z; IsProperAction G Z := by
  let := trivialAction G Z
  show IsProper (lift (snd G Z) (snd G Z)).left
  have h : (lift (snd G Z) (snd G Z)).left =
      pullback.snd G.hom Z.hom ≫ pullback.diagonal Z.hom := by
    apply pullback.hom_ext <;>
    simp only [Over.lift_left, Over.snd_left, pullback.lift_fst, pullback.lift_snd, Category.assoc,
      pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id]
  rw [h]
  have : IsProper (pullback.snd G.hom Z.hom) := by
    infer_instance
  infer_instance

namespace PrepWitness

/-- The presentation `G ⇉ S` of the classifying stack `BG = [S/G]` of a smooth group
scheme `G` over `S`: source and target the structure map, composition the multiplication. -/
def classifying (G : Over S) [GrpObj G] (hG : Smooth G.hom) : ArtinStack S where
  obj := S
  arr := G.left
  toBase := 𝟙 S
  src := G.hom
  tgt := G.hom
  unit := η[G].left
  inv := ι[G].left
  comp := μ[G].left
  src_toBase := rfl
  unit_src := Over.w η[G]
  unit_tgt := Over.w η[G]
  inv_src := Over.w ι[G]
  inv_tgt := Over.w ι[G]
  comp_src := (Over.w μ[G]).trans pullback.condition
  comp_tgt := Over.w μ[G]
  unit_comp := by
    exact congrArg CommaMorphism.left (one_mul (𝟙 G))
  comp_unit := by
    exact congrArg CommaMorphism.left (mul_one (𝟙 G))
  inv_comp := by
    exact (congrArg CommaMorphism.left (inv_mul_cancel (𝟙 G)) :)
  comp_inv := by
    exact (congrArg CommaMorphism.left (mul_inv_cancel (𝟙 G)) :)
  assoc := by
    let t : pullback (pullback.snd G.hom G.hom ≫ G.hom) G.hom ⟶ S := pullback.snd _ _ ≫ G.hom
    have hb : (pullback.fst _ _ ≫ pullback.snd G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc]; exact pullback.condition
    have ha : (pullback.fst _ _ ≫ pullback.fst G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc, pullback.condition (f := G.hom), ← Category.assoc]; exact hb
    let a : Over.mk t ⟶ G := Over.homMk _ ha
    let b : Over.mk t ⟶ G := Over.homMk _ hb
    let c : Over.mk t ⟶ G := Over.homMk (pullback.snd _ _) rfl
    have hP : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom =
        pullback.lift a.left b.left (ha.trans hb.symm) := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).symm
    have hL : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom ≫ μ[G].left =
        (a * b).left := by
      rw [hP]; rfl
    simp only [hL]
    exact congrArg CommaMorphism.left (mul_assoc a b c)
  smooth_src := hG
  smooth_tgt := hG

open LaurentPolynomial Polynomial

/-- The base `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹] = Spec ℤ[ℤ]` over `Spec ℤ`. -/
abbrev gm : Over specZ := (Spec (CommRingCat.of ℤ[T;T⁻¹])).asOver specZ

/-- `𝔾ₘ → Spec ℤ` is smooth (`ℤ[T, T⁻¹]` is a localisation of `ℤ[X]`). -/
theorem smooth_gm : Smooth gm.hom := by
  have : Algebra.Smooth ℤ ℤ[X] := {}
  have : Algebra.Smooth ℤ[X] ℤ[T;T⁻¹] := Algebra.Smooth.of_isLocalization_Away (X : ℤ[X])
  have : Algebra.Smooth ℤ ℤ[T;T⁻¹] := Algebra.Smooth.comp ℤ ℤ[X] ℤ[T;T⁻¹]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact this

/-- `𝔾ₘ → Spec ℤ` is surjective (the unit section `Spec ℤ → 𝔾ₘ` splits it). -/
theorem surjective_gm : Surjective gm.hom :=
  ⟨fun x => ⟨η[gm].left x, by rw [← Scheme.Hom.comp_apply, Over.w η[gm]]; rfl⟩⟩

end PrepWitness

section Gm

open PrepWitness LaurentPolynomial

/-- The classifying stack `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]`, presented by the groupoid `𝔾ₘ ⇉ Spec ℤ`: one
object, automorphism group `𝔾ₘ` — the Artin, not Deligne–Mumford, stack of Frenkel, Lectures on
the Langlands program and conformal field theory, §3.3, p. 39 (line bundles have continuous
automorphism group the multiplicative group); its arrow scheme `𝔾ₘ` is not the object scheme.
Catalogue: rt-def-artin-stack. -/
def bGm_prepWitness : ArtinStack specZ := classifying gm smooth_gm

/-- `B𝔾ₘ` has affine diagonal: `𝔾ₘ → Spec ℤ ×_ℤ Spec ℤ` is a morphism of affine schemes. -/
theorem hasAffineDiagonal_bGm_prepWitness : bGm_prepWitness.HasAffineDiagonal := by
  change IsAffineHom (pullback.lift gm.hom gm.hom _ : gm.left ⟶ pullback (𝟙 specZ) (𝟙 specZ))
  have e : (pullback.lift gm.hom gm.hom rfl : gm.left ⟶ pullback (𝟙 specZ) (𝟙 specZ)) =
      gm.hom ≫ inv (pullback.fst (𝟙 specZ) (𝟙 specZ)) := by
    rw [IsIso.eq_comp_inv, pullback.lift_fst]
  rw [e]
  have : IsAffineHom gm.hom := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
    infer_instance
  infer_instance

/-- `B𝔾ₘ` satisfies the standing hypotheses of Beilinson–Drinfeld §7.3.1: smooth over `Spec ℤ`,
quasi-compact (the whole atlas `Spec ℤ` is quasi-compact), and condition (310) (affine
diagonal; `𝔾ₘ` is affine), for a stack with positive-dimensional automorphism group.
Catalogue: rt-def-algebraic-stack-affine-diagonal. -/
theorem smoothQCAffineDiag_bGm_prepWitness :
    bGm_prepWitness.IsSmoothQuasiCompactAffineDiagonal where
  smooth := by change Smooth (𝟙 specZ); infer_instance
  quasiCompact := ⟨⊤, by
    rw [TopologicalSpace.Opens.coe_top]
    exact (isCompact_univ : IsCompact (Set.univ : Set specZ)), fun x =>
      ⟨bGm_prepWitness.unit x, trivial, by
        rw [← Scheme.Hom.comp_apply, bGm_prepWitness.unit_tgt]; rfl⟩⟩
  affineDiagonal := hasAffineDiagonal_bGm_prepWitness

attribute [local instance] smooth_gm surjective_gm in
/-- The morphism of presentations from the Čech groupoid `𝔾ₘ ×_ℤ 𝔾ₘ ⇉ 𝔾ₘ` of the smooth cover
`𝔾ₘ → Spec ℤ` to the trivial groupoid `Spec ℤ ⇉ Spec ℤ` (Moerdijk, Orbifolds as groupoids: the
Čech groupoid of a cover maps to the base); not an identity, not an isomorphism on objects.
Catalogue: rt-def-artin-stack. -/
def cechGmHom_prepWitness : (cech gm.hom).Hom (ofScheme (𝟙 specZ)) :=
  cechHom gm.hom

attribute [local instance] smooth_gm surjective_gm in
/-- The Čech groupoid of the smooth surjective cover `𝔾ₘ → Spec ℤ` is weakly (Morita) equivalent
to `Spec ℤ ⇉ Spec ℤ`: both present the stack `Spec ℤ`, by a weak equivalence which is not an
isomorphism of presentations.
Catalogue: rt-def-artin-stack. -/
theorem isWeakEquivalence_cechGmHom_prepWitness : cechGmHom_prepWitness.IsWeakEquivalence :=
  isWeakEquivalence_cechHom gm.hom

end Gm

end AlgebraicGeometry.ArtinSanity

