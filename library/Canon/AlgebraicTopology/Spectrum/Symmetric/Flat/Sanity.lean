import Canon.AlgebraicTopology.Spectrum.Symmetric.Flat

universe w v u u' v'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra DirectSum

namespace Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {G : Type w} [Group G]
  [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
  [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C]

/-- Degenerate case: if `C` has no weak equivalences there are no strong `G`-acyclic fibrations,
so every based `G`-map is a `G`-cofibration.
Catalogue: ht-def-g-cofibration-4. -/
theorem basedEquivariantCofibrations_of_not_weakEquivalence
    (h : ∀ {A B : C} (g : A ⟶ B), ¬ weakEquivalences C g)
    {X Y : Under (𝟙_ (Action C G))} (f : X ⟶ Y) : basedEquivariantCofibrations C G f := by
  intro E B g hg
  exact absurd (hg.2 ⊥) (h _)

/-- If every map of `C` is a fibration and a weak equivalence, every based map is a strong
`G`-acyclic fibration, so a `G`-cofibration lifts against itself and is an isomorphism.
Catalogue: ht-def-g-cofibration-4. -/
theorem isIso_of_basedEquivariantCofibrations
    (hf : ∀ {A B : C} (g : A ⟶ B), fibrations C g)
    (hw : ∀ {A B : C} (g : A ⟶ B), weakEquivalences C g)
    {X Y : Under (𝟙_ (Action C G))} (f : X ⟶ Y) (h : basedEquivariantCofibrations C G f) :
    IsIso f := by
  have := h f ⟨fun _ => hf _, fun _ => hw _⟩
  have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

end Action

namespace Action

section Trivial

variable {C : Type u} [Category.{v} C] {G : Type w} [Group G] [Subsingleton G]

/-- For trivial `G` the fixed-point map `f^H` is the underlying map `f`, as an arrow
(the object of `SingleObj H` is initial, so `limit.π` is an isomorphism).
Catalogue: ht-def-g-cofibration-4. -/
noncomputable def fixedPointsMapArrowIsoOfSubsingleton (H : Subgroup G)
    [HasLimitsOfShape (SingleObj H) C] {X Y : Action C G} (f : X ⟶ Y) :
    Arrow.mk ((fixedPointsFunctor C H).map f) ≅ Arrow.mk f.hom := by
  have I : IsInitial (SingleObj.star H) :=
    IsInitial.ofUniqueHom (fun _ => 𝟙 _) (fun _ m => Subsingleton.elim (α := H) m 1)
  exact Arrow.isoMk
    (@asIso _ _ _ _ _ (isIso_π_of_isInitial I ((fixedPointDiagram C H).obj X)))
    (@asIso _ _ _ _ _ (isIso_π_of_isInitial I ((fixedPointDiagram C H).obj Y)))
    (limMap_π ((fixedPointDiagram C H).map f) (SingleObj.star H)).symm

/-- For `G` trivial, a based `G`-cofibration is an ordinary based cofibration, a based
map with the left lifting property against the based maps whose underlying map is an acyclic
fibration of `C` (fibrations and weak equivalences of `C` respecting isomorphisms).
Catalogue: ht-def-g-cofibration-4. -/
theorem basedEquivariantCofibrations_iff_llp_of_subsingleton (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (G : Type w) [Group G] [Subsingleton G]
    [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C]
    [(fibrations C).RespectsIso] [(weakEquivalences C).RespectsIso]
    {X Y : Under (𝟙_ (Action C G))} (f : X ⟶ Y) :
    basedEquivariantCofibrations C G f ↔
      ((fibrations C ⊓ weakEquivalences C).inverseImage
        (Under.forget _ ⋙ Action.forget C G)).llp f := by
  suffices e : (strongFibrations C G ⊓ strongWeakEquivalences C G).inverseImage (Under.forget _) =
      (fibrations C ⊓ weakEquivalences C).inverseImage (Under.forget _ ⋙ Action.forget C G) by
    unfold basedEquivariantCofibrations
    rw [e]
  ext A B g
  change (∀ H, _) ∧ (∀ H, _) ↔ _ ∧ _
  constructor
  · rintro ⟨hf, hw⟩
    exact ⟨((fibrations C).arrow_mk_iso_iff
        (fixedPointsMapArrowIsoOfSubsingleton ⊥ g.right)).1 (hf ⊥),
      ((weakEquivalences C).arrow_mk_iso_iff
        (fixedPointsMapArrowIsoOfSubsingleton ⊥ g.right)).1 (hw ⊥)⟩
  · rintro ⟨hf, hw⟩
    exact ⟨fun H => ((fibrations C).arrow_mk_iso_iff
        (fixedPointsMapArrowIsoOfSubsingleton H g.right)).2 hf,
      fun H => ((weakEquivalences C).arrow_mk_iso_iff
        (fixedPointsMapArrowIsoOfSubsingleton H g.right)).2 hw⟩

end Trivial

end Action

namespace SSet.SymmetricSpectrum

section PointSpectrum

/-- The one-point symmetric spectrum `∗`, every level the point.
Catalogue: ht-def-flat-cofibration-4. -/
def pointSpectrum : SSet.SymmetricSpectrum.{u} where
  X _ := 𝟙_ SSet.{u}
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- The map `X → ∗`.
Catalogue: ht-def-flat-cofibration-4. -/
def toPointSpectrum (X : SSet.SymmetricSpectrum.{u}) : X ⟶ pointSpectrum.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- The basepoint map `∗ → X`.
Catalogue: ht-def-flat-cofibration-4. -/
def fromPointSpectrum (X : SSet.SymmetricSpectrum.{u}) : pointSpectrum.{u} ⟶ X where
  app n := X.base n
  base _ := Category.id_comp _
  act n γ := (Category.id_comp _).trans (X.act_base n γ).symm
  σ n := (X.σ_base n).symm

/-- The only endomorphism of `∗` is the identity.
Catalogue: ht-def-flat-cofibration-4. -/
theorem fromPointSpectrum_toPointSpectrum (X : SSet.SymmetricSpectrum.{u}) :
    fromPointSpectrum X ≫ toPointSpectrum X = 𝟙 pointSpectrum.{u} :=
  Hom.ext (funext fun _ => toUnit_unique _ _)

/-- The discrete two-point simplicial set `{∗, x}`, based at `∗ = false`.
Catalogue: ht-def-flat-cofibration-4. -/
def twoPointSSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The constant symmetric spectrum with every level `{∗, x}`, trivial actions and the
structure maps constant at the basepoint.
Catalogue: ht-def-flat-cofibration-4. -/
def twoPointSpectrum : SSet.SymmetricSpectrum.{u} where
  X _ := twoPointSSet.{u}
  base _ := { app := fun _ => TypeCat.ofHom fun _ => ULift.up false }
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toUnit _ ≫ { app := fun _ => TypeCat.ofHom fun _ => ULift.up false }
  σ_base _ := by rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  σ_boundary _ := by rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  equivariant _ m _ _ _ _ _ := by
    cases m <;> rfl

end PointSpectrum

section Latching

variable [∀ n, (truncation.{u} n).IsRightAdjoint]

/-- Non-instance: the map `{∗, x} → ∗` of constant spectra is not a flat cofibration, since its
level-`0` component (its relative latching map `ν₀`) is not injective.
Catalogue: ht-def-flat-cofibration-4. -/
theorem not_flatCofibrations_toPointSpectrum :
    ¬ flatCofibrations (toPointSpectrum twoPointSpectrum.{u}) := by
  intro hf
  have := hf.1
  have e : 𝟙 ((evaluation 0).obj twoPointSpectrum.{u}) =
      (evaluation 0).map (toPointSpectrum _ ≫ fromPointSpectrum _) := by
    rw [← cancel_mono ((evaluation 0).map (toPointSpectrum twoPointSpectrum.{u})),
      ← Functor.map_comp, Category.assoc, fromPointSpectrum_toPointSpectrum, Category.comp_id,
      Category.id_comp]
  have h := congrArg (fun φ => (φ.right.hom.app (Opposite.op (SimplexCategory.mk 0)))
    (ULift.up true)) e
  exact absurd (congrArg ULift.down h) Bool.noConfusion

/-- Degenerate case: identities are flat cofibrations (each `νₙ(𝟙)` is an isomorphism, the
pushout being along the identity of the latching object).
Catalogue: ht-def-flat-cofibration-4. -/
theorem flatCofibrations_id (X : SSet.SymmetricSpectrum.{u}) : flatCofibrations (𝟙 X) := by
  refine ⟨by rw [CategoryTheory.Functor.map_id]; infer_instance, fun n => ?_⟩
  have h : pushout.inl _ _ ≫ relativeLatchingMap (𝟙 X) n = 𝟙 _ := by
    simp only [relativeLatchingMap, pushout.inl_desc, CategoryTheory.Functor.map_id,
      Functor.id_obj]
  have : IsIso (pushout.inl _ _ ≫ relativeLatchingMap (𝟙 X) n) := by
    rw [h]
    infer_instance
  have : IsIso (relativeLatchingMap (𝟙 X) n) := IsIso.of_isIso_comp_left (pushout.inl _ _) _
  infer_instance

end Latching

section Suspension

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- The one-point pointed simplicial set `∗`.
Catalogue: ht-def-suspension-spectrum-3. -/
def pointSSet : PointedSSet.{u} := Under.mk (𝟙 (𝟙_ SSet.{u}))

/-- `Σ^∞K = F₀K` is free on `K` in level `0`: maps `Σ^∞K → X` are the based maps `K → X₀`.
Catalogue: ht-def-suspension-spectrum-3. -/
theorem nonempty_freeSuspensionSpectrum_homEquiv (K : PointedSSet.{u})
    (X : SSet.SymmetricSpectrum.{u}) :
    Nonempty ((freeSuspensionSpectrum K ⟶ X) ≃ (K ⟶ (ev 0).obj X)) :=
  ⟨(freeAdjunction 0).homEquiv K X⟩

/-- Degenerate case: `Σ^∞∗` is the initial symmetric spectrum.
Catalogue: ht-def-suspension-spectrum-3. -/
theorem isInitial_freeSuspensionSpectrum_point :
    Nonempty (IsInitial (freeSuspensionSpectrum pointSSet.{u})) := by
  have key : ∀ (X : SSet.SymmetricSpectrum.{u}) (a b : pointSSet.{u} ⟶ (ev 0).obj X), a = b :=
    fun X a b => Under.UnderMorphism.ext ((Category.id_comp _).symm.trans
      (((Under.w a).trans (Under.w b).symm).trans (Category.id_comp _)))
  exact ⟨IsInitial.ofUniqueHom
    (fun X => ((freeAdjunction 0).homEquiv pointSSet.{u} X).symm
      (Under.homMk ((ev 0).obj X).hom))
    (fun X m => ((freeAdjunction 0).homEquiv pointSSet.{u} X).injective (key X _ _))⟩

end Suspension

section Smash

/-- `∗ ∧ X` is initial: every bimorphism `(∗, X) → Z` is the constant one.
Catalogue: ht-con-derived-smash-product-2. -/
theorem smash_pointSpectrum_hom_subsingleton (X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms pointSpectrum.{u} X).IsCorepresentable] (Z : SSet.SymmetricSpectrum.{u}) :
    Subsingleton (smash pointSpectrum.{u} X ⟶ Z) := by
  have hb : ∀ b b' : Bimorphism pointSpectrum.{u} X Z, b = b' := by
    rintro ⟨b, hb, -, -, -, -⟩ ⟨b', hb', -, -, -, -⟩
    congr 1
    funext p q k h
    have e1 : b p q k h = toUnit _ ≫ Z.base k := (Category.id_comp _).symm.trans
      ((eq_whisker (id_whiskerRight (pointSpectrum.{u}.X p) (X.X q)).symm _).trans (hb p q k h))
    have e2 : b' p q k h = toUnit _ ≫ Z.base k := (Category.id_comp _).symm.trans
      ((eq_whisker (id_whiskerRight (pointSpectrum.{u}.X p) (X.X q)).symm _).trans
        (hb' p q k h))
    rw [e1, e2]
  exact ⟨fun f g => (bimorphisms pointSpectrum.{u} X).corepresentableBy.homEquiv.injective
    (hb _ _)⟩

/-- `∗ ∧ X ≅ ∗` for the point-set smash product.
Catalogue: ht-con-derived-smash-product-2. -/
noncomputable def smashPointSpectrumIso (X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms pointSpectrum.{u} X).IsCorepresentable] :
    smash pointSpectrum.{u} X ≅ pointSpectrum.{u} where
  hom := toPointSpectrum _
  inv := fromPointSpectrum _
  hom_inv_id := (smash_pointSpectrum_hom_subsingleton X _).elim _ _
  inv_hom_id := fromPointSpectrum_toPointSpectrum _

/-- The one-point spectrum `∗` is flat (every map out of a level of `∗ ∧ X` is a
monomorphism, the levels being points).
Catalogue: ht-con-derived-smash-product-2. -/
theorem isFlat_pointSpectrum : IsFlat pointSpectrum.{u} := by
  intro X Y f _ _ _ n
  refine ⟨fun g h _ => ?_⟩
  have e : Hom.app (toPointSpectrum (smash pointSpectrum.{u} X)) n ≫
      Hom.app (fromPointSpectrum (smash pointSpectrum.{u} X)) n = 𝟙 _ :=
    congrArg (fun φ => Hom.app φ n) (smashPointSpectrumIso X).hom_inv_id
  rw [← Category.comp_id g, ← Category.comp_id h, ← e, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun φ => φ ≫ Hom.app (fromPointSpectrum (smash pointSpectrum.{u} X)) n)
    (toUnit_unique (C := SSet.{u}) (g ≫ Hom.app (toPointSpectrum _) n)
      (h ≫ Hom.app (toPointSpectrum _) n))

end Smash

namespace InjectiveOmegaReplacement

variable (ω : InjectiveOmegaReplacement.{u})
  (res : {F : ω.StableHomotopyCategory ⥤ ω.FlatStableHomotopyCategory //
    Nonempty (F ⋙ ObjectProperty.ι _ ≅ 𝟭 _) ∧ Nonempty (ObjectProperty.ι _ ⋙ F ≅ 𝟭 _)})
  (smash : {F : ω.FlatStableHomotopyCategory × ω.FlatStableHomotopyCategory ⥤
    ω.FlatStableHomotopyCategory // ∀ (A B : ω.FlatStableHomotopyCategory)
      [(bimorphisms A.obj B.obj).IsCorepresentable], Nonempty ((F.obj (A, B)).obj ≅
        ω.localizationFunctor.obj (SSet.SymmetricSpectrum.smash A.obj B.obj))})

/-- If the flat smash product is the restriction of a bifunctor `T` on `SHC`, then `∧^L` on `SHC`
is `T` (the flat resolution followed by the inclusion being isomorphic to the identity).
Catalogue: ht-con-derived-smash-product-2. -/
theorem nonempty_derivedSmash_iso
    (T : ω.StableHomotopyCategory × ω.StableHomotopyCategory ⥤ ω.StableHomotopyCategory)
    (s : smash.1 ⋙ ObjectProperty.ι _ ≅ (ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙ T) :
    Nonempty (ω.derivedSmash res smash ≅ T) := by
  obtain ⟨e⟩ := res.2.1
  exact ⟨Functor.isoWhiskerLeft (res.1.prod res.1) s ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod e e :
      (res.1 ⋙ ObjectProperty.ι _).prod (res.1 ⋙ ObjectProperty.ι _) ≅ (𝟭 _).prod (𝟭 _)) T ≪≫
    Functor.leftUnitor T⟩

/-- On flat spectra `∧^L` on `SHC` is the smash product of `SHC^♭` (the flat resolution
restricting to a functor isomorphic to the identity of `SHC^♭`).
Catalogue: ht-con-derived-smash-product-2. -/
theorem nonempty_derivedSmash_flat_iso :
    Nonempty ((ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙ ω.derivedSmash res smash ≅
      smash.1 ⋙ ObjectProperty.ι _) := by
  obtain ⟨e⟩ := res.2.2
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod e e :
      (ObjectProperty.ι _ ⋙ res.1).prod (ObjectProperty.ι _ ⋙ res.1) ≅ (𝟭 _).prod (𝟭 _))
      (smash.1 ⋙ ObjectProperty.ι _) ≪≫ Functor.leftUnitor _⟩

/-- Degenerate case: the derived smash product of the one-point spectrum `∗` with any `Y` is `∗`.
Catalogue: ht-con-derived-smash-product-2. -/
theorem nonempty_derivedSmash_pointSpectrum_iso
    [∀ B : SSet.SymmetricSpectrum.{u}, (bimorphisms pointSpectrum.{u} B).IsCorepresentable]
    (Y : ω.StableHomotopyCategory) :
    Nonempty ((ω.derivedSmash res smash).obj (ω.localizationFunctor.obj pointSpectrum.{u}, Y) ≅
      ω.localizationFunctor.obj pointSpectrum.{u}) := by
  let P : ω.FlatStableHomotopyCategory := ⟨pointSpectrum.{u}, isFlat_pointSpectrum⟩
  obtain ⟨e⟩ := res.2.2
  have hB : ∀ B : SSet.SymmetricSpectrum.{u}, (bimorphisms pointSpectrum.{u} B).IsCorepresentable :=
    fun _ => inferInstance
  have : (bimorphisms P.obj (res.1.obj Y).obj).IsCorepresentable := hB (res.1.obj Y).obj
  obtain ⟨s⟩ := smash.2 P (res.1.obj Y)
  exact ⟨(ObjectProperty.ι _).mapIso (smash.1.mapIso (Iso.prod (e.app P) (Iso.refl _))) ≪≫ s ≪≫
    ω.localizationFunctor.mapIso (smashPointSpectrumIso _)⟩

end InjectiveOmegaReplacement

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- Degenerate case: a zero object is a finite spectrum.
Catalogue: ht-def-finite-spectrum-2. -/
theorem isFiniteSpectrum_of_isZero {X : D} (hX : IsZero X) : IsFiniteSpectrum X := by
  intro ι _ Y _
  have : ∀ Z : D, Subsingleton (X ⟶ Z) := fun Z => ⟨hX.eq_of_src⟩
  exact ⟨fun a b _ => DFinsupp.ext fun i => Subsingleton.elim _ _,
    fun g => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Non-instance: a coproduct `∐ Y` is finite only if all but finitely many `Y i` are zero (the
identity of `∐ Y` factors through a finite subsum).
Catalogue: ht-def-finite-spectrum-2. -/
theorem finite_nonzero_of_isFiniteSpectrum_sigma {ι : Type v'} [DecidableEq ι] (Y : ι → D)
    [HasCoproduct Y] (h : IsFiniteSpectrum (∐ Y)) : Set.Finite {i | ¬ IsZero (Y i)} := by
  obtain ⟨x, hx⟩ := (h ι Y).2 (𝟙 (∐ Y))
  classical
  refine (DFinsupp.support x).finite_toSet.subset fun j hj => ?_
  by_contra hjs
  apply hj
  rw [IsZero.iff_id_eq_zero]
  let p : ∐ Y ⟶ Y j := Sigma.desc fun i => if hi : i = j then eqToHom (congrArg Y hi) else 0
  have hp : ∀ i, Sigma.ι Y i ≫ p = if hi : i = j then eqToHom (congrArg Y hi) else 0 :=
    fun i => Sigma.ι_desc _ _
  have e0 : 𝟙 (Y j) = Sigma.ι Y j ≫ p := by rw [hp, dif_pos rfl, eqToHom_refl]
  rw [e0, ← Category.id_comp p, ← hx, ← DirectSum.sum_support_of x, map_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [DirectSum.toAddMonoid_of]
  change Sigma.ι Y j ≫ (x i ≫ Sigma.ι Y i) ≫ p = 0
  rw [Category.assoc, hp, dif_neg (fun hij : i = j => hjs (hij ▸ hi)), comp_zero, comp_zero]

end SymmetricSpectrum
