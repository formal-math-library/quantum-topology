import Canon.Lemmas.ComplementaryLemmas.PowersetExtension.KanExtension
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Power sets: from finite sets to all sets

The functor `Φ` on correspondences of finite sets that sends `X` to its power set and `X ←l Z →r Y`
to `A ↦ r(l⁻¹ A)` takes values in complete lattices. Along the inclusion of finite sets into sets
its left Kan extension is the power set with direct images, and its right Kan extension is the power
set with inverse images. All conditions of `BivariantExtensionCompatibility` hold, for every class
of admissible maps that contains the points (`bivariantExtensionCompatibility`): the injections, the
maps with finite fibres, or all maps. They fail when only the bijections are admissible.
-/

universe u

open CategoryTheory Bicategory Pseudofunctor Pseudofunctor.StrongTrans Limits Opposite

namespace ComplementaryLemmas.PowersetExtension

open SupLattice

section PullPush

variable {X Y Z : Type u}

/-- Direct image is left adjoint to inverse image. -/
def imageAdjunction (f : X ⟶ Y) : image f ⊣ preimage f where
  unit := homOfApplyLE fun A : Set X => Set.subset_preimage_image f A
  counit := homOfApplyLE fun A : Set Y => Set.image_preimage_subset f A
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- Right adjoints of a map of complete lattices are equal. -/
theorem rightAdjoint_eq {L M : SupLattice.{u}} {l : L ⟶ M} {r r' : M ⟶ L} (adj : l ⊣ r)
    (adj' : l ⊣ r') : r = r' :=
  hom_ext (apply_eq_of_iso (conjugateIsoEquiv adj adj' (Iso.refl l)))

/-- Left adjoints of a map of complete lattices are equal. -/
theorem leftAdjoint_eq {L M : SupLattice.{u}} {l l' : L ⟶ M} {r : M ⟶ L} (adj : l ⊣ r)
    (adj' : l' ⊣ r) : l = l' :=
  hom_ext (apply_eq_of_iso ((conjugateIsoEquiv adj' adj).symm (Iso.refl r)))

/-- Base change for sets: `l(t⁻¹ A) = b⁻¹(r A)` for a pullback square. -/
theorem preimage_comp_image {P : Type u} {t : P ⟶ X} {l : P ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback t l r b) : preimage t ≫ image l = image r ≫ preimage b :=
  hom_ext fun A : Set X => Set.ext fun y => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨t p, hp, ConcreteCategory.congr_hom h.w p⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨p, rfl, rfl⟩ := Types.exists_of_isPullback h x y hxy
      exact ⟨p, hx, rfl⟩

end PullPush

/-- The functor on correspondences of sets that sends `X` to its power set and `X ←l Z →r Y` to
`A ↦ r(l⁻¹ A)`. -/
noncomputable def pullPush (K : CorrespondenceClasses (Type u)) : Corr K ⥤ᵖ SupLattice.{u} where
  obj X := powerset X.obj
  map s := preimage s.of.l ≫ image s.of.r
  map₂ {X Y s t} η := homOfApplyLE fun A : Set X.obj => by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(CoreHom.iso η).hom.hom z, (congrArg (fun x => x ∈ A)
      (ConcreteCategory.congr_hom (CoreHom.iso η).hom.hom_l z)).mpr hz,
        ConcreteCategory.congr_hom (CoreHom.iso η).hom.hom_r z⟩
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId X := eqToIso (image_id _)
  mapComp s t :=
    haveI := hasPullback_ofHasPullbacksAgainst (P := K.horiz) (P' := K.vert) t.of.wl s.of.wr
    haveI := hasPullback_symmetry t.of.l s.of.r
    eqToIso ((congrArg (fun g => _ ≫ g) (image_comp _ _)).trans
      (congrArg (fun g => preimage s.of.l ≫ g ≫ image t.of.r)
        (preimage_comp_image (IsPullback.of_hasPullback s.of.r t.of.l))))
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

section Classes

variable (A : MorphismProperty (Type u)) [A.IsMultiplicative] [A.IsStableUnderBaseChange]
  [A.HasOfPostcompProperty A]

/-- Sets, with all maps vertical and horizontal, and the maps in `A` admissible. -/
def setTriple : AdmissibleTriple (Type u) where
  vert := ⊤
  horiz := ⊤
  adm := A
  adm_le_vert := le_top
  adm_le_horiz := le_top

omit [A.IsMultiplicative] [A.HasOfPostcompProperty A] in
/-- The maps of finite sets in `A` are stable under base change. -/
theorem isStableUnderBaseChange_finite :
    (A.inverseImage FintypeCat.incl.{u}).IsStableUnderBaseChange where
  of_isPullback h hg := A.of_isPullback (h.map FintypeCat.incl) hg

omit [A.IsMultiplicative] [A.IsStableUnderBaseChange] in
/-- If `f ≫ g` and `g` are maps of finite sets in `A`, so is `f`. -/
theorem hasOfPostcompProperty_finite :
    (A.inverseImage FintypeCat.incl.{u}).HasOfPostcompProperty
      (A.inverseImage FintypeCat.incl) where
  of_postcomp f g hg hfg := A.of_postcomp (W' := A) _ (FintypeCat.incl.map g) hg
    (by rw [← Functor.map_comp]; exact hfg)

/-- Finite sets, with all maps vertical and horizontal, and the maps in `A` admissible. -/
def finiteTriple : AdmissibleTriple FintypeCat.{u} :=
  haveI := isStableUnderBaseChange_finite A
  haveI := hasOfPostcompProperty_finite A
  { vert := ⊤
    horiz := ⊤
    adm := A.inverseImage FintypeCat.incl
    adm_le_vert := le_top
    adm_le_horiz := le_top }

/-- The inclusion of finite sets into sets preserves the classes. -/
theorem preserves_incl :
    (finiteTriple A).Preserves (setTriple A).toCorrespondenceClasses FintypeCat.incl where
  map_vert _ := trivial
  map_horiz _ := trivial
  map_isPullback h _ _ := h.map FintypeCat.incl

/-- The functor on correspondences of finite sets that sends `X` to its power set and `X ←l Z →r Y`
to `A ↦ r(l⁻¹ A)`. -/
noncomputable def finitePullPush :
    Corr (finiteTriple A).toCorrespondenceClasses ⥤ᵖ SupLattice.{u} :=
  (Corr.map FintypeCat.incl (preserves_incl A)).comp (pullPush _)

/-- The admissible maps of finite sets are admissible maps of sets. -/
theorem adm_le : (finiteTriple A).adm ≤ (setTriple A).adm.inverseImage FintypeCat.incl := le_rfl

/-- The power sets of all sets, with direct images. -/
noncomputable abbrev psiVert :
    LocallyDiscrete (WideSubcategory (setTriple A).vert) ⥤ᵖ SupLattice.{u} :=
  directImage (wideSubcategoryInclusion _)

/-- The power sets of all sets, with inverse images. -/
noncomputable abbrev psiShriek :
    LocallyDiscrete (WideSubcategory (setTriple A).horiz)ᵒᵖ ⥤ᵖ SupLattice.{u} :=
  inverseImage (wideSubcategoryInclusion _)

/-- The identities `Φ(X) = Ψ_vert(X)` for finite `X`. -/
noncomputable def psiUnit : Corr.restrictVert (finitePullPush A) ⟶
    (wideMap (P := (finiteTriple A).vert) FintypeCat.incl
      fun _ _ _ => (preserves_incl A).map_vert).toPseudofunctor.comp (psiVert A) :=
  transMk (fun X => 𝟙 (powerset X.as.obj.obj)) fun _ _ => rfl

/-- The identities `Ψ^!(X) = Φ^!(X)` for finite `X`. -/
noncomputable def psiCounit : (wideMap (P := (finiteTriple A).horiz) FintypeCat.incl
      fun _ _ _ => (preserves_incl A).map_horiz).op.toPseudofunctor.comp (psiShriek A) ⟶
    Corr.restrictShriek (finitePullPush A) :=
  transMk (fun X => 𝟙 (powerset X.as.unop.obj.obj)) fun _ _ => (Set.image_id _).symm

end Classes

section Points

/-- A point of a set, as a map from the one-point set. -/
def point {X : Type u} (x : X) : PUnit.{u + 1} ⟶ X := TypeCat.ofHom fun _ => x

/-- A point of a finite set, as a map from the one-point set. -/
def finitePoint {X : FintypeCat.{u}} (x : X.obj) : FintypeCat.of PUnit.{u + 1} ⟶ X := ⟨point x⟩

/-- Every element of a set is a point: it has a first origin over the finite sets. -/
theorem hasFirstOrigins_wideMap {P : MorphismProperty FintypeCat.{u}}
    {Q : MorphismProperty (Type u)} [P.IsMultiplicative] [Q.IsMultiplicative]
    (h : P ≤ Q.inverseImage FintypeCat.incl)
    (hP : ∀ {X : FintypeCat.{u}} (x : X.obj), P (finitePoint x))
    (hQ : ∀ {X : Type u} (x : X), Q (point x)) :
    HasFirstOrigins (wideMap FintypeCat.incl h) (wideSubcategoryInclusion Q) := fun X x =>
  ⟨⟨FintypeCat.of PUnit.{u + 1}⟩, PUnit.unit, ⟨point x, hQ x⟩, rfl, fun Y y f hf =>
    ⟨⟨finitePoint y, hP y⟩, rfl, WideSubcategory.hom_ext _ (by
      ext
      exact hf)⟩⟩

end Points

section Colimit

variable (A : MorphismProperty (Type u)) [A.IsMultiplicative] [A.IsStableUnderBaseChange]
  [A.HasOfPostcompProperty A]

/-- For a map `g : d' → d` of sets, every element of `d'` has a first origin over the fibre products
`d' ×_d c` with finite sets `c → d`: the fibre over its image. -/
theorem hasFirstOrigins_admOverCocone (hA : ∀ {X : Type u} (x : X), A (point x)) {d' d : Type u}
    (g : d' ⟶ d) [(setTriple A).adm.IsStableUnderBaseChangeAlong g] :
    HasFirstOrigins WithTerminal.incl (admOverCocone (adm_le A) g ⋙
      wideMap (𝟭 (Type u)) (setTriple A).adm_le_vert ⋙ wideSubcategoryInclusion _) :=
  hasFirstOrigins_incl _ fun (z : d') => by
    let j₀ : AdmOver (adm_le A) d := CostructuredArrow.mk (S := wideMap FintypeCat.incl (adm_le A))
      (Y := ⟨FintypeCat.of PUnit.{u + 1}⟩) ⟨point (g z), hA _⟩
    obtain ⟨y₀, h₁, -⟩ := Types.exists_of_isPullback (IsPullback.of_hasPullback g j₀.arrow) z
      PUnit.unit rfl
    refine ⟨j₀, y₀, h₁, fun j (y : (pullback g j.arrow : Type u)) hy => ?_⟩
    have hfst (u : j₀ ⟶ j) : ((admOverPullback (adm_le A) g).map u).1 ≫ pullback.fst g j.arrow =
        pullback.fst g j₀.arrow := pullback.lift_fst _ _ _
    have hsnd (u : j₀ ⟶ j) : ((admOverPullback (adm_le A) g).map u).1 ≫ pullback.snd g j.arrow =
        pullback.snd g j₀.arrow ≫ FintypeCat.incl.map u.left.1 := pullback.lift_snd _ _ _
    have hy' : g (pullback.fst g j.arrow y) = j.arrow (pullback.snd g j.arrow y) :=
      ConcreteCategory.congr_hom (pullback.condition (f := g) (g := j.arrow)) y
    let v : j₀ ⟶ j := CostructuredArrow.homMk ⟨finitePoint (pullback.snd g j.arrow y), hA _⟩
      (WideSubcategory.hom_ext _ (by
        ext
        exact hy'.symm.trans (congrArg g hy)))
    refine ⟨v, Types.ext_of_isPullback (IsPullback.of_hasPullback g j.arrow)
      ((ConcreteCategory.congr_hom (hfst v) y₀).trans (h₁.trans hy.symm))
      (ConcreteCategory.congr_hom (hsnd v) y₀), fun u hu => ?_⟩
    have hu' : ((admOverPullback (adm_le A) g).map u).1 y₀ = y := hu
    exact CostructuredArrow.hom_ext _ _ (WideSubcategory.hom_ext _ (FintypeCat.hom_ext _ _ fun _ =>
      (ConcreteCategory.congr_hom (hsnd u) y₀).symm.trans
        (congrArg (pullback.snd g j.arrow) hu')))

/-- The compatibility conditions hold for power sets and the inclusion of finite sets into sets,
when the points are admissible. -/
theorem bivariantExtensionCompatibility (hA : ∀ {X : Type u} (x : X), A (point x)) :
    BivariantExtensionCompatibility FintypeCat.incl (preserves_incl A) (adm_le A)
      (finitePullPush A) (psiUnit A) (psiCounit A) where
  isLeftKanExtension := (hasFirstOrigins_wideMap _ (fun _ => trivial)
    (fun _ => trivial)).isLeftKanExtension _ fun _ => Function.bijective_id
  isRightKanExtension := (hasFirstOrigins_wideMap _ (fun _ => trivial)
    (fun _ => trivial)).isRightKanExtension _ fun _ => Function.bijective_id
  isLeftBeckChevalley :=
    { isLeftAdjoint := fun α _ => IsLeftAdjoint.mk (imageAdjunction α)
      isBeckChevalley := fun {_ _ _ _ α₀ β₁ β₀ α₁} h _ _ _ _ r₁ r₂ adj₁ adj₂ =>
        isIso_of_apply_le _ fun S => by
          obtain rfl := rightAdjoint_eq adj₁ (imageAdjunction α₀)
          obtain rfl := rightAdjoint_eq adj₂ (imageAdjunction α₁)
          exact (congrArg (fun f => apply f S) (preimage_comp_image h)).ge }
  isLeftKanExtension_adm := (hasFirstOrigins_wideMap (adm_le A) (fun _ => hA _)
    (fun _ => hA _)).isLeftKanExtension _ fun _ => Function.bijective_id
  isRightAdjoint α _ := IsRightAdjoint.mk (imageAdjunction α)
  isBeckChevalley_shriek {_ _ _ _ α₀ β₁ β₀ α₁} h _ _ _ _ l₀ l₁ adj₀ adj₁ :=
    isIso_of_apply_le _ fun S => by
      obtain rfl := leftAdjoint_eq adj₀ (imageAdjunction α₀)
      obtain rfl := leftAdjoint_eq adj₁ (imageAdjunction α₁)
      exact (congrArg (fun f => apply f S) (preimage_comp_image h.flip)).ge
  isRightKanExtension_adm := (hasFirstOrigins_wideMap (adm_le A) (fun _ => hA _)
    (fun _ => hA _)).isRightKanExtension _ fun _ => Function.bijective_id
  isColimit g := (hasFirstOrigins_admOverCocone A hA g).isLeftKanExtension _
    fun _ => Function.bijective_id

end Colimit

section Examples

/-- The conditions hold when the injections are admissible. -/
theorem bivariantExtensionCompatibility_monomorphisms :
    BivariantExtensionCompatibility FintypeCat.incl.{u} (preserves_incl (.monomorphisms _))
      (adm_le (.monomorphisms _)) (finitePullPush (.monomorphisms _)) (psiUnit (.monomorphisms _))
      (psiCounit (.monomorphisms _)) :=
  bivariantExtensionCompatibility _ fun _ => (mono_iff_injective _).2 fun _ _ _ => rfl

/-- The map of the power set of `X` that is the identity if `X` is finite, and `∅` otherwise. -/
def finitePart (X : Type u) : powerset X ⟶ powerset X where
  toFun A := {x | x ∈ A ∧ Finite X}
  map_sSup' s := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, hx⟩, hX⟩
      exact ⟨_, ⟨t, ht, rfl⟩, hx, hX⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx, hX⟩
      exact ⟨⟨t, ht, hx⟩, hX⟩

/-- The conditions fail when only the bijections are admissible: then no finite set has an
admissible map to an infinite set, and condition (2) would make the power set of an infinite set
zero. -/
theorem not_bivariantExtensionCompatibility_isomorphisms :
    ¬ BivariantExtensionCompatibility FintypeCat.incl.{u} (preserves_incl (.isomorphisms _))
      (adm_le (.isomorphisms _)) (finitePullPush (.isomorphisms _)) (psiUnit (.isomorphisms _))
      (psiCounit (.isomorphisms _)) := fun h => by
  let β : (wideMap (𝟭 (Type u)) (setTriple (.isomorphisms _)).adm_le_vert).toPseudofunctor.comp
      (psiVert (.isomorphisms _)) ⟶ (wideMap (𝟭 (Type u))
        (setTriple (.isomorphisms _)).adm_le_vert).toPseudofunctor.comp
          (psiVert (.isomorphisms _)) :=
    transMk (fun X => finitePart X.as.obj) fun {X Y} f (A : Set X.as.obj) => by
      have : IsIso f.as.1 := f.as.2
      have hf : Finite X.as.obj ↔ Finite Y.as.obj := (asIso f.as.1).toEquiv.finite_iff
      refine Set.ext fun y : Y.as.obj => ⟨?_, ?_⟩
      · rintro ⟨⟨x, hx, rfl⟩, hY⟩
        exact ⟨x, ⟨hx, hf.2 hY⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hX⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hf.1 hX⟩
  obtain ⟨e⟩ := h.isLeftKanExtension_adm.nonempty_iso (α := 𝟙 _) (β := β)
    (transIso fun X (A : Set X.as.obj.obj) => Set.ext fun _ => (and_iff_left X.as.obj.2).symm)
  have he := Set.ext_iff.1 (apply_eq_of_iso (isoApp e ⟨⟨ULift.{u} ℕ⟩⟩)
    (Set.univ : Set (ULift.{u} ℕ))) ⟨0⟩
  exact not_finite_iff_infinite.2 inferInstance (he.1 trivial).2

end Examples

end ComplementaryLemmas.PowersetExtension
