import Canon.AlgebraicGeometry.Stack.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Lemmas

universe u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Pseudofunctor.StackSanity

/-- The point stack over `Y`: every fibre is the one-object discrete category. -/
abbrev pointStack (Y : Scheme.{u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  ((Functor.const (Over Y)ᵒᵖ).obj (Cat.of (Discrete PUnit.{u + 1}))).toPseudofunctor'

/-- The unique object of a fibre of the point stack. -/
def pointStackPt {Y : Scheme.{u}} (T : Over Y) : (pointStack Y).obj (.mk (op T)) :=
  Discrete.mk PUnit.unit

/-- The unique morphism between two objects of a fibre of the point stack. -/
def pointStackHom {Y : Scheme.{u}} {T : Over Y} (a b : (pointStack Y).obj (.mk (op T))) :
    a ⟶ b :=
  eqToHom (Discrete.ext (Subsingleton.elim _ _))

/-- Morphisms in a fibre of the point stack are unique. -/
theorem pointStackHom_ext {Y : Scheme.{u}} {T : Over Y} {a b : (pointStack Y).obj (.mk (op T))}
    (f g : a ⟶ b) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- Every Hom-sheaf of the point stack is represented by the terminal object `S → S`. -/
noncomputable def pointStackRepresentableBy {Y : Scheme.{u}} {S : Over Y}
    (a b : (pointStack Y).obj (.mk (op S))) :
    ((pointStack Y).presheafHom a b).RepresentableBy (Over.mk (𝟙 S)) where
  homEquiv {W} :=
    { toFun := fun _ => pointStackHom _ _
      invFun := fun _ => Over.mkIdTerminal.from W
      left_inv := fun _ => Over.mkIdTerminal.hom_ext _ _
      right_inv := fun _ => pointStackHom_ext _ _ }
  homEquiv_comp _ _ := pointStackHom_ext _ _

/-- In a binary product whose first factor is terminal, the second projection is invertible. -/
theorem isIso_prod_snd_of_isTerminal {C : Type*} [Category C] {X T : C} [HasBinaryProduct X T]
    (hX : IsTerminal X) : IsIso (prod.snd : X ⨯ T ⟶ T) :=
  (BinaryFan.isLimit_iff_isIso_snd hX (BinaryFan.mk prod.fst prod.snd)).1 ⟨prodIsProd X T⟩

/-- In a binary product whose second factor is terminal, the first projection is invertible. -/
theorem isIso_prod_fst_of_isTerminal {C : Type*} [Category C] {X T : C} [HasBinaryProduct X T]
    (hT : IsTerminal T) : IsIso (prod.fst : X ⨯ T ⟶ X) :=
  (BinaryFan.isLimit_iff_isIso_fst hT (BinaryFan.mk prod.fst prod.snd)).1 ⟨prodIsProd X T⟩

/-- An isomorphism of schemes is surjective, flat and quasi-compact. -/
theorem fpqc_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) f :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- An isomorphism of schemes is separated and quasi-compact. -/
theorem sepQC_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] :
    (@IsSeparated ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) f :=
  ⟨inferInstance, inferInstance⟩

/-- The point stack satisfies descent for every topology. -/
theorem pointStack_isStack (Y : Scheme.{u}) (J : GrothendieckTopology (Over Y)) :
    (pointStack Y).IsStack J where
  isSheaf M N := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro T R _ x _
    refine ⟨pointStackHom _ _, ?_, ?_⟩
    · intro _ _ _
      exact pointStackHom_ext _ _
    · intro _ _
      exact pointStackHom_ext _ _
  essSurj_of_sieve R _ := ⟨fun D => ⟨pointStackPt _, ⟨DescentData.isoMk
    (fun _ => ⟨pointStackHom _ _, pointStackHom _ _, pointStackHom_ext _ _, pointStackHom_ext _ _⟩)
    (by intros; exact pointStackHom_ext _ _)⟩⟩⟩

/-- The identity `Y → Y` presents the point stack. -/
noncomputable def pointStackPresentation (Y : Scheme.{u}) : (pointStack Y).Presentation where
  X := Over.mk (𝟙 Y)
  x := pointStackPt _
  isRepresentableWith T _ := by
    have hsnd := isIso_prod_snd_of_isTerminal (T := T) (Over.mkIdTerminal (X := Y))
    have hg : IsIso (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T).left :=
      ((Over.forget Y).mapIso (@asIso _ _ _ _ _ hsnd)).isIso_hom
    refine ⟨Over.mk (𝟙 _), pointStackRepresentableBy _ _, ?_⟩
    have h : IsIso (𝟙 _ ≫ (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T).left) := by
      rw [Category.id_comp]; exact hg
    exact @fpqc_of_isIso _ _ _ h

/-- `Y`, as a stack over itself, is an fpqc-algebraic stack, presented by `Y → Y`. -/
theorem pointStack_isFpqcAlgebraicStack (Y : Scheme.{u}) : (pointStack Y).IsFpqcAlgebraicStack where
  toIsStack := pointStack_isStack Y _
  isGroupoid _ := ⟨fun _ => ⟨⟨pointStackHom _ _, pointStackHom_ext _ _, pointStackHom_ext _ _⟩⟩⟩
  diagonal T a b :=
    ⟨Over.mk (𝟙 T), pointStackRepresentableBy a b, @sepQC_of_isIso _ _ _ (IsIso.id T.left)⟩
  nonempty_presentation := ⟨pointStackPresentation Y⟩

/-- Non-instance: a presentation by the empty scheme forces every object of `M` to live over the
empty scheme (a presentation must be surjective). -/
theorem isEmpty_of_presentation_isEmpty {Y : Scheme.{u}}
    {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}} (P : F.Presentation) [IsEmpty P.X.left]
    (T : Over Y) (t : F.obj (.mk (op T))) : IsEmpty T.left := by
  obtain ⟨W, -, hW⟩ := P.isRepresentableWith T t
  obtain ⟨⟨hS, -⟩, -⟩ := hW
  refine ⟨fun z => ?_⟩
  obtain ⟨w, -⟩ := hS.surj z
  exact isEmptyElim ((prod.fst : P.X ⨯ T ⟶ P.X).left (W.hom.left w))

/-- Over an affine `Y`, the identity `Y → Y` rigidifies the point stack. -/
noncomputable def pointStackRigidification (Y : Scheme.{u}) [IsAffine Y] :
    (pointStack Y).Rigidification where
  toPresentation := pointStackPresentation Y
  isAffine_X := inferInstanceAs (IsAffine Y)
  isAffine_fibre := by
    have hsnd := isIso_prod_snd_of_isTerminal (X := Over.mk (𝟙 Y)) (T := Over.mk (𝟙 Y))
      (Over.mkIdTerminal (X := Y))
    have hg : IsIso (prod.snd : Over.mk (𝟙 Y) ⨯ Over.mk (𝟙 Y) ⟶ Over.mk (𝟙 Y)).left :=
      ((Over.forget Y).mapIso (@asIso _ _ _ _ _ hsnd)).isIso_hom
    exact ⟨Over.mk (𝟙 _), pointStackRepresentableBy _ _,
      @IsAffine.of_isIso _ _ (prod.snd : Over.mk (𝟙 Y) ⨯ Over.mk (𝟙 Y) ⟶ Over.mk (𝟙 Y)).left hg
        (inferInstanceAs (IsAffine Y))⟩

/-- Non-instance: the point stack over a non-quasi-compact `Y` has no rigidification, since an
affine scheme cannot map surjectively onto `Y`. -/
theorem compactSpace_of_rigidification {Y : Scheme.{u}} (R : (pointStack Y).Rigidification) :
    CompactSpace Y := by
  obtain ⟨W, -, hW⟩ := R.isRepresentableWith (Over.mk (𝟙 Y)) (pointStackPt _)
  obtain ⟨⟨hS, -⟩, -⟩ := hW
  have hfst := isIso_prod_fst_of_isTerminal (X := R.X) (Over.mkIdTerminal (X := Y))
  have hg : IsIso (prod.fst : R.X ⨯ Over.mk (𝟙 Y) ⟶ R.X).left :=
    ((Over.forget Y).mapIso (@asIso _ _ _ _ _ hfst)).isIso_hom
  have haff : IsAffine (R.X ⨯ Over.mk (𝟙 Y)).left :=
    @IsAffine.of_isIso _ _ (prod.fst : R.X ⨯ Over.mk (𝟙 Y) ⟶ R.X).left hg R.isAffine_X
  have hsurj : Function.Surjective (prod.snd : R.X ⨯ Over.mk (𝟙 Y) ⟶ Over.mk (𝟙 Y)).left :=
    fun y => by
      obtain ⟨w, hw⟩ := hS.surj y
      exact ⟨W.hom.left w, by rwa [Scheme.Hom.comp_apply] at hw⟩
  have := (@isCompact_univ _ _ (@Scheme.compactSpace_of_isAffine _ haff)).image
    (Scheme.Hom.continuous (prod.snd : R.X ⨯ Over.mk (𝟙 Y) ⟶ Over.mk (𝟙 Y)).left)
  rw [Set.image_univ, hsurj.range_eq] at this
  exact ⟨this⟩

/-- Extending a field point along a field extension does not move its image in `Y`. -/
theorem range_comp_spec_map {Y : Scheme.{u}} {K L : Type u} [Field K] [Field L] (i : K →+* L)
    (s : Spec (CommRingCat.of K) ⟶ Y) :
    Set.range (Spec.map (CommRingCat.ofHom i) ≫ s) = Set.range s := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨default, ?_⟩
    rw [Scheme.Hom.comp_apply]
    exact congrArg (fun z => s z) (Subsingleton.elim _ _)

/-- A field point and its extension to a larger field are the same geometric point. -/
theorem geometricPoint_eq_of_extension {Y : Scheme.{u}} (K L : Type u) [Field K] [Field L]
    (i : K →+* L) (s : Spec (CommRingCat.of K) ⟶ Y) :
    (Quot.mk (FieldPoint.Rel (pointStack Y)) (FieldPoint.mk K s (pointStackPt _)) :
      (pointStack Y).GeometricPoint) =
      Quot.mk _ (FieldPoint.mk L (Spec.map (CommRingCat.ofHom i) ≫ s) (pointStackPt _)) :=
  Quot.sound ⟨L, inferInstance, i, RingHom.id L, by simp,
    ⟨⟨pointStackHom _ _, pointStackHom _ _, pointStackHom_ext _ _, pointStackHom_ext _ _⟩⟩⟩

/-- Field points with different images in `Y` are different geometric points. -/
theorem geometricPoint_ne_of_range_ne {Y : Scheme.{u}}
    {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}} (p q : F.FieldPoint)
    (h : Set.range p.s ≠ Set.range q.s) :
    (Quot.mk _ p : F.GeometricPoint) ≠ Quot.mk _ q := fun e =>
  h (congrArg (Quot.lift (r := FieldPoint.Rel F) (fun x : F.FieldPoint => Set.range x.s) (by
      rintro a b ⟨L, _, i, j, hij, -⟩
      rw [← range_comp_spec_map i a.s, ← range_comp_spec_map j b.s, hij])) e)

/-- Base change of an open substack along `Spec R' → Spec R`, when the structure morphism of
`Spec R'` is only propositionally the composite. -/
theorem opens_pull_of_eq {Y : Scheme.{u}} {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}
    (U : F.OpenSubstack) {R R' : CommRingCat.{u}} {s : Spec R ⟶ Y} {s' : Spec R' ⟶ Y}
    (φ : R ⟶ R') (h : Spec.map φ ≫ s = s') (t : F.obj (.mk (op (Over.mk s)))) :
    U.opens ((F.map (Over.homMk (U := Over.mk s') (V := Over.mk s) (Spec.map φ)
      h).op.toLoc).toFunctor.obj t) = Spec.map φ ⁻¹ᵁ U.opens t := by
  subst h
  exact U.opens_pull φ t

/-- An open of the one-point space `Spec K` is everything iff it contains a given point. -/
theorem opens_eq_top_iff_mem {K : Type u} [Field K] (O : (Spec (CommRingCat.of K)).Opens)
    (z : Spec (CommRingCat.of K)) : O = ⊤ ↔ z ∈ O := by
  refine ⟨fun h => h ▸ trivial, fun h => eq_top_iff.2 fun w _ => ?_⟩
  rwa [Subsingleton.elim w z]

/-- Along a field extension, an open of `Spec K` is everything iff its preimage in `Spec L` is. -/
theorem preimage_eq_top_iff {K L : Type u} [Field K] [Field L] (i : K →+* L)
    (O : (Spec (CommRingCat.of K)).Opens) :
    Spec.map (CommRingCat.ofHom i) ⁻¹ᵁ O = ⊤ ↔ O = ⊤ := by
  rw [opens_eq_top_iff_mem _ default,
    opens_eq_top_iff_mem O (Spec.map (CommRingCat.ofHom i) default), Scheme.Hom.mem_preimage]

/-- Related field points lie in an open substack `U` together. -/
theorem opens_eq_top_iff_of_rel {Y : Scheme.{u}} {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}
    (U : F.OpenSubstack) {p q : F.FieldPoint} (h : FieldPoint.Rel F p q) :
    U.opens p.x = ⊤ ↔ U.opens q.x = ⊤ := by
  obtain ⟨L, _, i, j, hij, ⟨e⟩⟩ := h
  rw [← preimage_eq_top_iff i, ← preimage_eq_top_iff j, ← opens_pull_of_eq U _ rfl p.x,
    ← opens_pull_of_eq U _ hij q.x, U.opens_iso e]

/-- Membership in `|U|` does not depend on the representative: the class of a field point `x`
lies in `|U|` iff `U_x` is all of `Spec K`. -/
theorem mem_points_iff {Y : Scheme.{u}} {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}
    (U : F.OpenSubstack) (x : F.FieldPoint) :
    (Quot.mk _ x : F.GeometricPoint) ∈ U.points ↔ U.opens x.x = ⊤ := by
  refine ⟨fun ⟨y, hy, hU⟩ => ?_, fun h => ⟨x, rfl, h⟩⟩
  have key : ∀ a b, Relation.EqvGen (FieldPoint.Rel F) a b →
      (U.opens a.x = ⊤ ↔ U.opens b.x = ⊤) := by
    intro a b hab
    induction hab with
    | rel a b h => exact opens_eq_top_iff_of_rel U h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key y x (Quot.eqvGen_exact hy)).1 hU

/-- The image in `Y` of a geometric point: the image of the point of `Spec K` under `Spec K → Y`.
It is well defined by the argument of `geometricPoint_ne_of_range_ne`. -/
noncomputable def geometricPointToScheme {Y : Scheme.{u}}
    {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}} : F.GeometricPoint → Y :=
  Quot.lift (fun x : F.FieldPoint => x.s default) (by
    rintro a b ⟨L, _, i, j, hij, -⟩
    have h := congrArg (fun f : Spec (CommRingCat.of L) ⟶ Y => f default) hij
    simp only [Scheme.Hom.comp_apply] at h
    rw [Subsingleton.elim (Spec.map (CommRingCat.ofHom i) default) default,
      Subsingleton.elim (Spec.map (CommRingCat.ofHom j) default) default] at h
    exact h.symm)

/-- The geometric point of the point stack at `y ∈ Y`, given by `Spec κ(y) → Y`. -/
noncomputable def residuePoint {Y : Scheme.{u}} (y : Y) : (pointStack Y).GeometricPoint :=
  Quot.mk _ (FieldPoint.mk (Y.residueField y) (Y.fromSpecResidueField y) (pointStackPt _))

/-- Field points of the point stack with equal structure morphisms are equal. -/
theorem fieldPoint_mk_congr {Y : Scheme.{u}} {K : Type u} [Field K]
    {s s' : Spec (CommRingCat.of K) ⟶ Y} (h : s = s') :
    (FieldPoint.mk K s (pointStackPt _) : (pointStack Y).FieldPoint) =
      FieldPoint.mk K s' (pointStackPt _) := by
  subst h; rfl

/-- The geometric points of `Y` as a stack over itself are the points of `Y`. -/
noncomputable def geometricPointEquiv (Y : Scheme.{u}) : (pointStack Y).GeometricPoint ≃ Y where
  toFun := geometricPointToScheme
  invFun := residuePoint
  left_inv p := by
    induction p using Quot.ind with
    | mk x =>
    obtain ⟨K, s, t⟩ := x
    change residuePoint (s default) = Quot.mk _ (FieldPoint.mk K s (pointStackPt _))
    rw [Subsingleton.elim (default : Spec (CommRingCat.of K)) (IsLocalRing.closedPoint K)]
    exact (geometricPoint_eq_of_extension _ K
      (Scheme.descResidueField (Scheme.stalkClosedPointTo s)).hom _).trans
      (congrArg (Quot.mk _) (fieldPoint_mk_congr
        (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y s)))
  right_inv y := Y.fromSpecResidueField_apply y default

/-- The open substack of the point stack cut out by an open `V ⊆ Y`: `U_t = s⁻¹ V` for `t` over
`s : Spec R → Y`. -/
noncomputable def openSubstackOf {Y : Scheme.{u}} (V : Y.Opens) : (pointStack Y).OpenSubstack where
  opens {_ s} _ := s ⁻¹ᵁ V
  opens_pull _ _ := rfl
  opens_iso _ := rfl

/-- For `Spec B` as a stack over itself, a field point `x` lies in an open substack `U` iff its
image in `Spec B` lies in `U` at the identity point. -/
theorem opens_eq_top_iff_spec {B : CommRingCat.{u}} (U : (pointStack (Spec B)).OpenSubstack)
    (x : (pointStack (Spec B)).FieldPoint) :
    U.opens x.x = ⊤ ↔ x.s default ∈ U.opens (s := 𝟙 (Spec B)) (pointStackPt _) := by
  have h : Spec.map (Spec.preimage x.s) ≫ 𝟙 _ = x.s := by
    rw [Category.comp_id, Spec.map_preimage]
  have e := U.opens_iso (t := x.x) (t' := ((pointStack (Spec B)).map (Over.homMk
    (U := Over.mk x.s) (V := Over.mk (𝟙 (Spec B))) (Spec.map (Spec.preimage x.s)) h).op.toLoc
      ).toFunctor.obj (pointStackPt _))
    ⟨pointStackHom _ _, pointStackHom _ _, pointStackHom_ext _ _, pointStackHom_ext _ _⟩
  rw [e, opens_pull_of_eq U _ h, opens_eq_top_iff_mem _ default, Scheme.Hom.mem_preimage,
    Spec.map_preimage]

/-- For `Spec B` as a stack over itself, `|M|` is homeomorphic to the prime spectrum of `B`. -/
noncomputable def geometricPointHomeomorph (B : CommRingCat.{u}) :
    (pointStack (Spec B)).GeometricPoint ≃ₜ PrimeSpectrum B where
  toEquiv := geometricPointEquiv (Spec B)
  continuous_toFun := by
    refine continuous_def.2 fun V hV => TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨openSubstackOf (Y := Spec B) ⟨V, hV⟩, ?_⟩
    ext p
    induction p using Quot.ind with
    | mk x =>
    exact (mem_points_iff _ x).trans (opens_eq_top_iff_mem _ default)
  continuous_invFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, rfl⟩
    have : residuePoint ⁻¹' U.points =
        (U.opens (s := 𝟙 (Spec B)) (pointStackPt _) : Set (Spec B)) := by
      ext y
      refine (mem_points_iff U _).trans ((opens_eq_top_iff_spec U _).trans ?_)
      exact iff_of_eq (congrArg (· ∈ _) (Scheme.fromSpecResidueField_apply _ _))
    exact this ▸ (U.opens _).isOpen

/-- For `Spec B` as a stack over itself, `|M|` is homeomorphic to the prime spectrum of
`B`, by the map sending the class of `Spec K → Spec B` to the image of the point of `Spec K`. -/
theorem exists_homeomorph_primeSpectrum (B : CommRingCat.{u}) :
    ∃ e : (pointStack (Spec B)).GeometricPoint ≃ₜ PrimeSpectrum B,
      ∀ x : (pointStack (Spec B)).FieldPoint, e (Quot.mk _ x) = x.s default :=
  ⟨geometricPointHomeomorph B, fun _ => rfl⟩

/-- The closed substack of the point stack over `Spec B` cut out by the nilradical of `B`. -/
noncomputable def nilSubstack (B : CommRingCat.{u}) : (pointStack (Spec B)).ClosedSubstack where
  ideal {R s} t := (nilradical B).map (Spec.preimage s).hom
  ideal_pull {R R' s} φ t := by
    have : Spec.preimage (Spec.map φ ≫ s) = Spec.preimage s ≫ φ :=
      Spec.map_injective (by rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage])
    rw [this, CommRingCat.hom_comp, Ideal.map_map]
  ideal_iso _ := rfl

/-- The closed substack with zero ideal (the whole stack). -/
def botSubstack {Y : Scheme.{u}} (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) :
    F.ClosedSubstack where
  ideal _ := ⊥
  ideal_pull _ _ := (Ideal.map_bot).symm
  ideal_iso _ := rfl

/-- The nilradical substack contains every geometric point. -/
theorem nilSubstack_hasAllPoints (B : CommRingCat.{u}) : (nilSubstack B).HasAllPoints := fun x => by
  show (nilradical B).map (Spec.preimage x.s).hom = ⊥
  refine eq_bot_iff.2 (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
  exact Ideal.mem_comap.2 ((Ideal.mem_bot).2 ((mem_nilradical.1 hb).map _).eq_zero)

/-- For `Spec B` as a stack over itself, `I_red` at the identity is the nilradical. -/
theorem reduction_ideal_pointStack (B : CommRingCat.{u}) :
    (ClosedSubstack.reduction (pointStack (Spec B))).ideal (s := 𝟙 (Spec B))
      (pointStackPt _) = nilradical B := by
  dsimp only [ClosedSubstack.reduction]
  apply le_antisymm
  · refine iSup₂_le fun N hN => ?_
    rw [nilradical_eq_sInf]
    refine le_sInf fun p (hp : p.IsPrime) => ?_
    let φ : B ⟶ CommRingCat.of (FractionRing (B ⧸ p)) := CommRingCat.ofHom
      ((algebraMap (B ⧸ p) (FractionRing (B ⧸ p))).comp (Ideal.Quotient.mk p))
    have h := (N.ideal_pull φ (pointStackPt (Over.mk (𝟙 (Spec B))))).symm.trans
      (hN ⟨FractionRing (B ⧸ p), Spec.map φ ≫ 𝟙 _, _⟩)
    intro b hb
    have hb' : φ.hom b = 0 := (RingHom.mem_ker).1 ((Ideal.map_eq_bot_iff_le_ker _).1 h hb)
    have : Ideal.Quotient.mk p b = 0 :=
      IsFractionRing.injective (B ⧸ p) (FractionRing (B ⧸ p)) (by simpa [φ] using hb')
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · have : Spec.preimage (𝟙 (Spec B)) = 𝟙 B := by rw [← Spec.map_id, Spec.preimage_map]
    refine le_iSup₂_of_le (nilSubstack B) (nilSubstack_hasAllPoints B) ?_
    show nilradical B ≤ (nilradical B).map (Spec.preimage (𝟙 (Spec B))).hom
    rw [this, CommRingCat.hom_id, Ideal.map_id]

/-- `|M_red| = |M|`: the reduction contains every geometric point. -/
theorem reduction_hasAllPoints {Y : Scheme.{u}} (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) :
    (ClosedSubstack.reduction F).HasAllPoints := fun x => by
  dsimp only [ClosedSubstack.reduction]
  exact iSup₂_eq_bot.2 fun N hN => hN x

/-- Non-instance: `Spec B` with `B` not reduced is not a reduced stack. -/
theorem not_isReduced_pointStack (B : CommRingCat.{u}) (h : nilradical B ≠ ⊥) :
    ¬ (pointStack (Spec B)).IsReduced := fun hB =>
  h ((reduction_ideal_pointStack B).symm.trans (@hB B (𝟙 _) (pointStackPt _)))

/-- For `B` reduced, `Nil` of `Spec B` (as a stack over itself) is the zero ideal. -/
theorem botSubstack_isSheafOfNilpotents (B : CommRingCat.{u}) [_root_.IsReduced B] :
    (botSubstack _).IsSheafOfNilpotents (pointStackPresentation (Spec B)) := by
  intro R g hg
  have hB : AlgebraicGeometry.IsReduced (Spec B) := (affine_isReduced_iff B).2 inferInstance
  have hR : AlgebraicGeometry.IsReduced (Spec R) :=
    @isReduced_of_isOpenImmersion _ (Spec B) g hg hB
  exact (@nilradical_eq_zero R _ ((affine_isReduced_iff R).1 hR)).symm

/-- Non-instance: for `B` not reduced, the zero ideal is not `Nil` of `Spec B`. -/
theorem botSubstack_not_isSheafOfNilpotents (B : CommRingCat.{u}) (h : nilradical B ≠ ⊥) :
    ¬ (botSubstack _).IsSheafOfNilpotents (pointStackPresentation (Spec B)) := fun hN =>
  h (@hN B (𝟙 (Spec B)) (IsOpenImmersion.of_isIso (𝟙 (Spec B)))).symm

open TensorProduct in
/-- `Nil` of `Spec B` (as a stack over itself, presented by the identity) is the usual
sheaf of nilpotents, cut out by the nilradical of `B`. For an open immersion `Spec R → Spec B`,
`R ⧸ nil(B) R ≅ R ⊗[B] B_red` is reduced, being affine open in the reduced `Spec B_red`. -/
theorem nilSubstack_isSheafOfNilpotents (B : CommRingCat.{u}) :
    (nilSubstack B).IsSheafOfNilpotents (pointStackPresentation (Spec B)) := by
  intro R g hg
  change (nilradical B).map (Spec.preimage (g ≫ 𝟙 _)).hom = nilradical R
  set φ := Spec.preimage (g ≫ 𝟙 (Spec B))
  have hφ : Spec.map φ = g := by rw [Spec.map_preimage]; exact Category.comp_id g
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun b hb => (mem_nilradical.1 hb).map _) ?_
  let := φ.hom.toAlgebra
  change nilradical R ≤ (nilradical B).map (algebraMap B R)
  let B' := CommRingCat.of (B ⧸ nilradical B)
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B R))) := hφ ▸ hg
  have : _root_.IsReduced B' :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have : AlgebraicGeometry.IsReduced (Spec B') := (affine_isReduced_iff B').2 inferInstance
  have : AlgebraicGeometry.IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap B R)))
      (Spec.map (CommRingCat.ofHom (algebraMap B B')))) :=
    isReduced_of_isOpenImmersion (pullback.snd _ _)
  have hT : _root_.IsReduced (R ⊗[B] B') := (affine_isReduced_iff (CommRingCat.of _)).1
    (isReduced_of_isOpenImmersion (pullbackSpecIso B R B').inv)
  have hQ : _root_.IsReduced (R ⧸ (nilradical B).map (algebraMap B R)) :=
    isReduced_of_injective _
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (nilradical B)).injective
  intro r hr
  exact Ideal.Quotient.eq_zero_iff_mem.1
    (hQ.eq_zero _ ((mem_nilradical.1 hr).map (Ideal.Quotient.mk _)))

end CategoryTheory.Pseudofunctor.StackSanity
