/-
Paths between the fibre functors of the finite étale covers of a connected scheme.
-/
import Canon.AlgebraicGeometry.FundamentalGroup.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Change of base point for finite étale covers

For a connected scheme `X` and any two geometric points `x̄`, `ȳ` of it, the fibre functors
`Y ↦ Hom_X(x̄, Y)` and `Y ↦ Hom_X(ȳ, Y)` on finite étale covers are isomorphic.  So the étale
fundamental groups at `x̄` and `ȳ` are isomorphic, and the isomorphism is unique up to an inner
automorphism.

The proof does not use Galois covers.  The connected covers with a point in the fibre over `x̄` form
a cofiltered category with at most one map between two objects, every point of a fibre comes from
such a cover, and the fibres over `ȳ` are finite and nonempty, so a compatible system of points over
`ȳ` exists.  It gives a natural map of fibres, which is injective; by symmetry it is bijective.

## Main results

All names are in `ComplementaryLemmas.FibrePaths`.

* `hom_ext_of_connected`, `hom_ext_of_fib`: uniqueness of lifting.
* `finite_fib`, `nonempty_fib`: fibres are finite, and nonempty for nonempty covers.
* `exists_connected`: every point of a fibre comes from a connected cover.
* `nonempty_path`: the fibre functors at two geometric points of a connected scheme are isomorphic.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

noncomputable section

namespace ComplementaryLemmas.FibrePaths

variable {X : Scheme.{u}}

/-! ### Uniqueness of lifting -/

set_option backward.isDefEq.respectTransparency false in
/-- The locus where two maps to an unramified scheme of finite type over `X` agree is open. -/
theorem isOpenImmersion_equalizer_ι_left {P Y : Over X} [FormallyUnramified Y.hom]
    [LocallyOfFiniteType Y.hom] (f g : P ⟶ Y) : IsOpenImmersion (equalizer.ι f g).left := by
  refine MorphismProperty.of_isPullback
    ((Limits.isPullback_equalizer_prod f g).map (Over.forget _)).flip ?_
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion _
    (Over.prodLeftIsoPullback Y Y).hom]
  convert! (inferInstance : IsOpenImmersion (pullback.diagonal Y.hom))
  ext1 <;> simp [← Over.comp_left]

/-- Uniqueness of lifting: two maps from a connected `P` to a separated unramified `Y` over `X`
that agree on some nonempty `Q ⟶ P` are equal. -/
theorem hom_ext_of_connected {P Y Q : Over X} [PreconnectedSpace P.left] [FormallyUnramified Y.hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] [Nonempty Q.left] (f g : P ⟶ Y) (q : Q ⟶ P)
    (h : q ≫ f = q ≫ g) : f = g := by
  let ι := (equalizer.ι f g).left
  have : IsOpenImmersion ι := isOpenImmersion_equalizer_ι_left f g
  have hne : (Set.range ι).Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty Q.left›
    exact ⟨ι ((equalizer.lift q h).left a), ⟨_, rfl⟩⟩
  have hclopen : IsClopen (Set.range ι) :=
    ⟨(Scheme.Hom.isClosedEmbedding ι).isClosed_range, (Scheme.Hom.isOpenEmbedding ι).isOpen_range⟩
  have huniv : Set.range ι = Set.univ := hclopen.eq_univ hne
  have : IsIso ι := isIso_of_isOpenImmersion_of_opensRange_eq_top ι (by ext1; exact huniv)
  ext1
  rw [← cancel_epi ι]
  exact congr($(equalizer.condition f g).left)

/-! ### Covers and their fibres -/

/-- The projection `Y ⟶ X` of a finite étale cover. -/
abbrev proj (Y : X.FiniteEtale) : Y.left ⟶ X := Y.hom

/-- The projection of a finite étale cover is finite. -/
instance isFinite_proj (Y : X.FiniteEtale) : IsFinite (proj Y) := Y.prop.1

/-- The projection of a finite étale cover is étale. -/
instance etale_proj (Y : X.FiniteEtale) : Etale (proj Y) := Y.prop.2

/-- A nonempty finite étale cover of a connected scheme is surjective. -/
theorem surjective_proj [PreconnectedSpace X] (Y : X.FiniteEtale) [Nonempty Y.left] :
    Function.Surjective (proj Y) := by
  have hopen : IsOpen (Set.range (proj Y)) := (Scheme.Hom.isOpenMap (proj Y)).isOpen_range
  have hclosed : IsClosed (Set.range (proj Y)) := (Scheme.Hom.isClosedMap (proj Y)).isClosed_range
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hclosed, hopen⟩ (Set.range_nonempty _))

/-- The fibre `F_x̄(Y) = Hom_X(x̄, Y)` of a finite étale cover. -/
abbrev Fib (x : X.GeometricPoint) (Y : X.FiniteEtale) : Type u :=
  (Scheme.FiniteEtale.fiberFunctor x).obj Y

/-- The action of a map of covers on fibres. -/
abbrev fib (x : X.GeometricPoint) {Y Z : X.FiniteEtale} (f : Y ⟶ Z) : Fib x Y → Fib x Z :=
  (Scheme.FiniteEtale.fiberFunctor x).map f

/-- The morphism `Spec Ω ⟶ Y` that a point of the fibre `F_x̄(Y)` is. -/
def toHom {x : X.GeometricPoint} {Y : X.FiniteEtale} (t : Fib x Y) : Spec (.of x.field) ⟶ Y.left :=
  t.left

/-- A point of the fibre lies over the geometric point. -/
@[reassoc (attr := simp)]
lemma toHom_proj {x : X.GeometricPoint} {Y : X.FiniteEtale} (t : Fib x Y) :
    toHom t ≫ proj Y = x.hom :=
  Over.w t

/-- A point of the fibre is determined by its morphism. -/
lemma toHom_injective {x : X.GeometricPoint} {Y : X.FiniteEtale} :
    Function.Injective (toHom : Fib x Y → _) := fun _ _ h ↦ Over.OverMorphism.ext h

/-- The identity acts trivially on fibres. -/
lemma fib_id (x : X.GeometricPoint) (Y : X.FiniteEtale) (t : Fib x Y) : fib x (𝟙 Y) t = t :=
  congr($((Scheme.FiniteEtale.fiberFunctor x).map_id Y) t)

/-- A composite acts on fibres by the composite of the actions. -/
lemma fib_comp (x : X.GeometricPoint) {Y Z W : X.FiniteEtale} (f : Y ⟶ Z) (g : Z ⟶ W)
    (t : Fib x Y) : fib x (f ≫ g) t = fib x g (fib x f t) :=
  congr($((Scheme.FiniteEtale.fiberFunctor x).map_comp f g) t)

/-- A map of covers acts on fibres by composition. -/
@[simp]
lemma toHom_fib {x : X.GeometricPoint} {Y Z : X.FiniteEtale} (f : Y ⟶ Z) (t : Fib x Y) :
    toHom (fib x f t) = toHom t ≫ f.left := rfl

/-- The point of the fibre `F_x̄(Y)` given by a morphism `Spec Ω ⟶ Y` over `x̄`. -/
def ofHom {x : X.GeometricPoint} {Y : X.FiniteEtale} (t : Spec (.of x.field) ⟶ Y.left)
    (h : t ≫ proj Y = x.hom) : Fib x Y :=
  Over.homMk t h

/-- The morphism of the point given by a morphism. -/
@[simp]
lemma toHom_ofHom {x : X.GeometricPoint} {Y : X.FiniteEtale} (t : Spec (.of x.field) ⟶ Y.left)
    (h : t ≫ proj Y = x.hom) : toHom (ofHom t h) = t := rfl

/-- Every point of a finite étale cover over the image of the geometric point `x̄` is the image of a
point of the fibre. -/
theorem exists_toHom_default_eq (x : X.GeometricPoint) (Y : X.FiniteEtale) (y : Y.left)
    (hy : proj Y y = x.hom default) : ∃ t : Fib x Y, toHom t default = y := by
  obtain ⟨l, hl, hl'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (proj Y) x.hom y hy
  exact ⟨ofHom l hl, hl'⟩

/-- The fibre of a nonempty finite étale cover of a connected scheme is nonempty. -/
theorem nonempty_fib [PreconnectedSpace X] (x : X.GeometricPoint) (Y : X.FiniteEtale)
    [Nonempty Y.left] : Nonempty (Fib x Y) := by
  obtain ⟨y, hy⟩ := surjective_proj Y (x.hom default)
  obtain ⟨t, -⟩ := exists_toHom_default_eq x Y y hy
  exact ⟨t⟩

/-- A finite scheme over a field `Ω` has finitely many `Ω`-points. -/
theorem finite_sections {Ω : Type u} [Field Ω] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of Ω))
    [IsFinite f] : Finite {s : Spec (.of Ω) ⟶ Z // s ≫ f = 𝟙 _} := by
  have : IsAffine Z := isAffine_of_isAffineHom f
  let e := Scheme.ΓSpecIso (.of Ω)
  let φ : Ω →+* Γ(Z, ⊤) := (e.inv ≫ f.appTop).hom
  have hφ : φ.Finite := f.finite_appTop.comp
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso e.inv).2)
  algebraize [φ]
  let g (s : {s : Spec (.of Ω) ⟶ Z // s ≫ f = 𝟙 _}) : Γ(Z, ⊤) →ₐ[Ω] Ω :=
    { (s.1.appTop ≫ e.hom).hom with
      commutes' := fun r ↦ by
        have h : f.appTop ≫ s.1.appTop = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop, s.2, Scheme.Hom.id_appTop]
        have h2 : (e.inv ≫ f.appTop) ≫ (s.1.appTop ≫ e.hom) = 𝟙 _ := by
          simp [reassoc_of% h]
        exact congr($h2 r) }
  refine Finite.of_injective g fun s t h ↦ ?_
  apply Subtype.ext
  apply ext_of_isAffine
  rw [← cancel_mono e.hom]
  ext a
  exact congr($h a)

/-- The fibres of a finite étale cover are finite. -/
theorem finite_fib (x : X.GeometricPoint) (Y : X.FiniteEtale) : Finite (Fib x Y) := by
  have := finite_sections (pullback.snd (proj Y) x.hom)
  refine Finite.of_injective (β := {s : Spec (.of x.field) ⟶ pullback (proj Y) x.hom //
    s ≫ pullback.snd (proj Y) x.hom = 𝟙 _})
    (fun t ↦ ⟨pullback.lift (toHom t) (𝟙 _) (by rw [toHom_proj, Category.id_comp]),
      pullback.lift_snd _ _ _⟩) fun s t h ↦ toHom_injective ?_
  have h' := congrArg (· ≫ pullback.fst (proj Y) x.hom) (Subtype.ext_iff.mp h)
  exact (pullback.lift_fst _ _ _).symm.trans (h'.trans (pullback.lift_fst _ _ _))

/-! ### Connected covers -/

/-- An open and closed subscheme of a finite étale cover, as a finite étale cover. -/
def clopen (Y : X.FiniteEtale) (U : Y.left.Opens) (hU : IsClosed (U : Set Y.left)) :
    X.FiniteEtale :=
  MorphismProperty.Over.mk ⊤ (U.ι ≫ proj Y) (by
    have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by simpa using hU)
    exact ⟨inferInstance, inferInstance⟩)

/-- The inclusion of an open and closed subscheme of a finite étale cover. -/
def clopenι (Y : X.FiniteEtale) (U : Y.left.Opens) (hU : IsClosed (U : Set Y.left)) :
    clopen Y U hU ⟶ Y :=
  MorphismProperty.Over.homMk U.ι rfl trivial

/-- A point of the fibre of `Y` that lands in an open and closed subscheme `U` comes from the fibre
of `U`. -/
theorem exists_fib_clopenι {x : X.GeometricPoint} {Y : X.FiniteEtale} {U : Y.left.Opens}
    {hU : IsClosed (U : Set Y.left)} (t : Fib x Y) (ht : toHom t default ∈ U) :
    ∃ s : Fib x (clopen Y U hU), fib x (clopenι Y U hU) s = t := by
  have hr : Set.range (toHom t) ⊆ Set.range U.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a default]
    simpa using ht
  let l : Spec (.of x.field) ⟶ U := IsOpenImmersion.lift U.ι (toHom t) hr
  have hl : l ≫ U.ι = toHom t := IsOpenImmersion.lift_fac U.ι (toHom t) hr
  exact ⟨ofHom l (((reassoc_of% hl) (proj Y)).trans (toHom_proj t)), toHom_injective hl⟩

/-- The fibre of an open and closed subscheme is a subset of the fibre of the cover. -/
theorem fib_clopenι_injective {x : X.GeometricPoint} {Y : X.FiniteEtale} {U : Y.left.Opens}
    {hU : IsClosed (U : Set Y.left)} : Function.Injective (fib x (clopenι Y U hU)) := by
  intro s t h
  apply toHom_injective
  have : IsOpenImmersion (clopenι Y U hU).left := inferInstanceAs (IsOpenImmersion U.ι)
  exact (cancel_mono (clopenι Y U hU).left).mp (congrArg toHom h)

/-- A point of the fibre of an open and closed subscheme `U` lands in `U`. -/
theorem toHom_fib_clopenι_mem {x : X.GeometricPoint} {Y : X.FiniteEtale} {U : Y.left.Opens}
    {hU : IsClosed (U : Set Y.left)} (s : Fib x (clopen Y U hU)) :
    toHom (fib x (clopenι Y U hU) s) default ∈ U := by
  have : toHom (fib x (clopenι Y U hU) s) default = U.ι (toHom s default) := rfl
  rw [this]
  exact (toHom s default).2

/-- Every point of a fibre of a finite étale cover of a connected scheme comes from a connected
cover. -/
theorem exists_connected [PreconnectedSpace X] (x : X.GeometricPoint) (Y : X.FiniteEtale)
    (t : Fib x Y) : ∃ (P : X.FiniteEtale) (_ : ConnectedSpace P.left) (p : Fib x P) (f : P ⟶ Y),
      fib x f p = t := by
  induction h : Nat.card (Fib x Y) using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
  subst h
  have : Nonempty Y.left := ⟨toHom t default⟩
  by_cases hY : PreconnectedSpace Y.left
  · exact ⟨Y, ⟨inferInstance⟩, t, 𝟙 Y, fib_id x Y t⟩
  rw [preconnectedSpace_iff_clopen] at hY
  push Not at hY
  obtain ⟨s, hs, hne, hu⟩ := hY
  obtain ⟨U, hUc, htU, hUne⟩ : ∃ (U : Y.left.Opens) (hU : IsClosed (U : Set Y.left)),
      toHom t default ∈ U ∧ ∃ y, y ∉ U := by
    by_cases ht : toHom t default ∈ s
    · exact ⟨⟨s, hs.isOpen⟩, hs.isClosed, ht, (Set.ne_univ_iff_exists_notMem _).mp hu⟩
    · refine ⟨⟨sᶜ, hs.compl.isOpen⟩, hs.compl.isClosed, ht, ?_⟩
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, fun h ↦ h hy⟩
  obtain ⟨s', rfl⟩ := exists_fib_clopenι (hU := hUc) t htU
  have hlt : Nat.card (Fib x (clopen Y U hUc)) < Nat.card (Fib x Y) := by
    obtain ⟨y, hy⟩ := hUne
    let V : Y.left.Opens := ⟨(U : Set Y.left)ᶜ, hUc.isOpen_compl⟩
    have hV : IsClosed (V : Set Y.left) := U.isOpen.isClosed_compl
    have : Nonempty (clopen Y V hV).left := ⟨(⟨y, hy⟩ : V)⟩
    obtain ⟨v⟩ := nonempty_fib x (clopen Y V hV)
    have hv := toHom_fib_clopenι_mem v
    have := finite_fib x Y
    have := finite_fib x (clopen Y U hUc)
    have := Fintype.ofFinite (Fib x Y)
    have := Fintype.ofFinite (Fib x (clopen Y U hUc))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_of_notMem _ fib_clopenι_injective
      (b := fib x (clopenι Y V hV) v) ?_
    rintro ⟨s, hs⟩
    exact hv (hs ▸ toHom_fib_clopenι_mem s)
  obtain ⟨P, hP, p, f, hf⟩ := ih _ hlt _ s' rfl
  exact ⟨P, hP, p, f ≫ clopenι Y U hUc, by rw [fib_comp, hf]⟩

/-- The fibre product `P ×_X Q` of two finite étale covers. -/
def prod (P Q : X.FiniteEtale) : X.FiniteEtale :=
  MorphismProperty.Over.mk ⊤ (pullback.fst (proj P) (proj Q) ≫ proj P)
    ⟨inferInstance, inferInstance⟩

/-- The first projection of `P ×_X Q`. -/
def prodFst (P Q : X.FiniteEtale) : prod P Q ⟶ P :=
  MorphismProperty.Over.homMk (pullback.fst (proj P) (proj Q)) rfl trivial

/-- The second projection of `P ×_X Q`. -/
def prodSnd (P Q : X.FiniteEtale) : prod P Q ⟶ Q :=
  MorphismProperty.Over.homMk (pullback.snd (proj P) (proj Q)) pullback.condition.symm trivial

/-- Two points of the fibres of `P` and `Q` come from a point of the fibre of `P ×_X Q`. -/
theorem exists_fib_prod {x : X.GeometricPoint} {P Q : X.FiniteEtale} (p : Fib x P) (q : Fib x Q) :
    ∃ r : Fib x (prod P Q), fib x (prodFst P Q) r = p ∧ fib x (prodSnd P Q) r = q := by
  have h : toHom p ≫ proj P = toHom q ≫ proj Q := by rw [toHom_proj, toHom_proj]
  have h₁ : pullback.lift (toHom p) (toHom q) h ≫ pullback.fst (proj P) (proj Q) = toHom p :=
    pullback.lift_fst _ _ _
  exact ⟨ofHom (pullback.lift (toHom p) (toHom q) h)
    (((reassoc_of% h₁) (proj P)).trans (toHom_proj p)), toHom_injective h₁,
    toHom_injective (pullback.lift_snd _ _ _)⟩

/-- Uniqueness of lifting for finite étale covers: two maps out of a connected cover that agree at
one point of one fibre are equal. -/
theorem hom_ext_of_fib {x : X.GeometricPoint} {P Y : X.FiniteEtale} [PreconnectedSpace P.left]
    {f g : P ⟶ Y} (p : Fib x P) (h : fib x f p = fib x g p) : f = g := by
  have : PreconnectedSpace P.toComma.left := ‹_›
  have : IsFinite Y.toComma.hom := Y.prop.1
  have : Etale Y.toComma.hom := Y.prop.2
  have : Nonempty (Over.mk x.hom).left := ⟨(default : Spec (.of x.field))⟩
  exact (MorphismProperty.Over.forget _ ⊤ X).map_injective
    (hom_ext_of_connected (Q := Over.mk x.hom) f.hom g.hom p h)

/-! ### Pointed connected covers -/

/-- The category of connected finite étale covers with a point in the fibre over `x̄`. -/
abbrev PointedCover (x : X.GeometricPoint) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun e : (Scheme.FiniteEtale.fiberFunctor x).Elements ↦
    ConnectedSpace e.1.left

namespace PointedCover

variable {x : X.GeometricPoint}

/-- A connected cover with a point in its fibre. -/
def mk (P : X.FiniteEtale) (hP : ConnectedSpace P.left) (p : Fib x P) : PointedCover x :=
  ⟨Functor.elementsMk _ P p, hP⟩

/-- The connected cover. -/
abbrev cover (P : PointedCover x) : X.FiniteEtale := P.obj.1

/-- The point in its fibre. -/
abbrev pt (P : PointedCover x) : Fib x P.cover := P.obj.2

/-- The cover is connected. -/
instance connectedSpace_cover (P : PointedCover x) : ConnectedSpace P.cover.left := P.property

/-- A map of pointed connected covers. -/
def homMk {P Q : PointedCover x} (f : P.cover ⟶ Q.cover) (h : fib x f P.pt = Q.pt) : P ⟶ Q :=
  ObjectProperty.homMk (CategoryOfElements.homMk _ _ f h)

/-- The map of covers under a map of pointed connected covers. -/
abbrev toCover {P Q : PointedCover x} (f : P ⟶ Q) : P.cover ⟶ Q.cover := f.hom.1

/-- A map of pointed connected covers keeps the points. -/
lemma fib_toCover {P Q : PointedCover x} (f : P ⟶ Q) : fib x (toCover f) P.pt = Q.pt := f.hom.2

/-- There is at most one map between two pointed connected covers. -/
instance subsingleton_hom (P Q : PointedCover x) : Subsingleton (P ⟶ Q) where
  allEq f g := by
    apply ObjectProperty.hom_ext
    apply CategoryOfElements.ext
    exact hom_ext_of_fib P.pt ((fib_toCover f).trans (fib_toCover g).symm)

/-- Two pointed connected covers are dominated by a third. -/
theorem exists_dominating [PreconnectedSpace X] (P Q : PointedCover x) :
    ∃ R : PointedCover x, Nonempty (R ⟶ P) ∧ Nonempty (R ⟶ Q) := by
  obtain ⟨r, h₁, h₂⟩ := exists_fib_prod P.pt Q.pt
  obtain ⟨R, hR, r', f, rfl⟩ := exists_connected x _ r
  exact ⟨mk R hR r', ⟨homMk (f ≫ prodFst _ _) ((fib_comp x _ _ _).trans h₁)⟩,
    ⟨homMk (f ≫ prodSnd _ _) ((fib_comp x _ _ _).trans h₂)⟩⟩

/-- The pointed connected covers of a connected scheme form a cofiltered category. -/
instance isCofilteredOrEmpty [PreconnectedSpace X] : IsCofilteredOrEmpty (PointedCover x) where
  cone_objs P Q := by
    obtain ⟨R, ⟨f⟩, ⟨g⟩⟩ := exists_dominating P Q
    exact ⟨R, f, g, trivial⟩
  cone_maps P Q f g := ⟨P, 𝟙 P, by rw [Subsingleton.elim f g]⟩

end PointedCover

open PointedCover

/-! ### Transport along a compatible system of points -/

section Transport

variable [PreconnectedSpace X] {x y : X.GeometricPoint}

/-- A choice of a point over `ȳ` on each pointed connected cover over `x̄` is compatible if the maps
of pointed covers keep the chosen points. -/
def IsCompatible (s : ∀ P : PointedCover x, Fib y P.cover) : Prop :=
  ∀ {P Q : PointedCover x} (f : P ⟶ Q), fib y (toCover f) (s P) = s Q

variable (x y) in
/-- A compatible system of points over `ȳ` exists. -/
theorem exists_isCompatible : ∃ s : ∀ P : PointedCover x, Fib y P.cover, IsCompatible s := by
  let F : PointedCover x ⥤ Type u :=
    ObjectProperty.ι _ ⋙ CategoryOfElements.π _ ⋙ Scheme.FiniteEtale.fiberFunctor y
  have (P : PointedCover x) : Finite (F.obj P) := finite_fib y P.cover
  have (P : PointedCover x) : Nonempty (F.obj P) := nonempty_fib y P.cover
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system F
  exact ⟨s, fun f ↦ hs f⟩

/-- Two maps to `Y` from pointed covers that agree at the points over `x̄` agree at the chosen
points over `ȳ`. -/
theorem IsCompatible.fib_eq {s : ∀ P : PointedCover x, Fib y P.cover} (hs : IsCompatible s)
    {Y : X.FiniteEtale} {P Q : PointedCover x} (f : P.cover ⟶ Y) (g : Q.cover ⟶ Y)
    (h : fib x f P.pt = fib x g Q.pt) : fib y f (s P) = fib y g (s Q) := by
  obtain ⟨R, ⟨a⟩, ⟨b⟩⟩ := exists_dominating P Q
  have hab : toCover a ≫ f = toCover b ≫ g :=
    hom_ext_of_fib R.pt (by rw [fib_comp, fib_comp, fib_toCover, fib_toCover, h])
  rw [← hs a, ← hs b, ← fib_comp, ← fib_comp, hab]

/-- Every point of the fibre of `Y` is the image of the point of a pointed connected cover. -/
theorem exists_pointedCover {Y : X.FiniteEtale} (t : Fib x Y) :
    ∃ (P : PointedCover x) (f : P.cover ⟶ Y), fib x f P.pt = t := by
  obtain ⟨P, hP, p, f, h⟩ := exists_connected x Y t
  exact ⟨PointedCover.mk P hP p, f, h⟩

/-- The map of fibres given by a compatible system of points. -/
def transport (s : ∀ P : PointedCover x, Fib y P.cover) (Y : X.FiniteEtale) (t : Fib x Y) :
    Fib y Y :=
  fib y (exists_pointedCover t).choose_spec.choose (s (exists_pointedCover t).choose)

/-- The map of fibres on the image of the point of a pointed connected cover. -/
theorem transport_fib {s : ∀ P : PointedCover x, Fib y P.cover} (hs : IsCompatible s)
    {Y : X.FiniteEtale} {P : PointedCover x} (f : P.cover ⟶ Y) :
    transport s Y (fib x f P.pt) = fib y f (s P) :=
  hs.fib_eq _ _ (exists_pointedCover (fib x f P.pt)).choose_spec.choose_spec

/-- The map of fibres is injective. -/
theorem transport_injective {s : ∀ P : PointedCover x, Fib y P.cover} (hs : IsCompatible s)
    (Y : X.FiniteEtale) : Function.Injective (transport s Y) := by
  intro t₁ t₂ h
  obtain ⟨P, f, rfl⟩ := exists_pointedCover t₁
  obtain ⟨Q, g, rfl⟩ := exists_pointedCover t₂
  rw [transport_fib hs, transport_fib hs] at h
  obtain ⟨R, ⟨a⟩, ⟨b⟩⟩ := exists_dominating P Q
  have hab : toCover a ≫ f = toCover b ≫ g :=
    hom_ext_of_fib (s R) (by rw [fib_comp, fib_comp, hs, hs, h])
  rw [← fib_toCover a, ← fib_toCover b, ← fib_comp, ← fib_comp, hab]

/-- The natural map of fibre functors given by a compatible system of points. -/
def transportNat (s : ∀ P : PointedCover x, Fib y P.cover) (hs : IsCompatible s) :
    Scheme.FiniteEtale.fiberFunctor x ⟶ Scheme.FiniteEtale.fiberFunctor y where
  app Y := ↾(transport s Y)
  naturality Y Z g := by
    ext t
    obtain ⟨P, f, rfl⟩ := exists_pointedCover t
    change transport s Z (fib x g (fib x f P.pt)) = fib y g (transport s Y (fib x f P.pt))
    rw [← fib_comp, transport_fib hs, transport_fib hs, fib_comp]

end Transport

/-- A compatible system of points is the effect of a path on the points of the connected covers. -/
theorem IsCompatible.exists_path [PreconnectedSpace X] {x y : X.GeometricPoint}
    {s : ∀ P : PointedCover x, Fib y P.cover} (hs : IsCompatible s) :
    ∃ γ : Scheme.FiniteEtale.fiberFunctor x ≅ Scheme.FiniteEtale.fiberFunctor y,
      ∀ P : PointedCover x, γ.hom.app P.cover P.pt = s P := by
  obtain ⟨s', hs'⟩ := exists_isCompatible y x
  have hbij (Y : X.FiniteEtale) : Function.Bijective (transport s Y) := by
    have h₁ := transport_injective hs Y
    have h₂ := transport_injective hs' Y
    have := finite_fib x Y
    have := finite_fib y Y
    exact (Nat.bijective_iff_injective_and_card _).mpr
      ⟨h₁, le_antisymm (Nat.card_le_card_of_injective _ h₁) (Nat.card_le_card_of_injective _ h₂)⟩
  have (Y : X.FiniteEtale) : IsIso ((transportNat s hs).app Y) :=
    (isIso_iff_bijective _).mpr (hbij Y)
  have := NatIso.isIso_of_isIso_app (transportNat s hs)
  refine ⟨asIso (transportNat s hs), fun P ↦ ?_⟩
  have h := transport_fib hs (𝟙 P.cover)
  rwa [fib_id, fib_id] at h

/-- **Change of base point**: for a connected scheme `X`, the fibre functors at any two geometric
points are isomorphic, that is, there is a path from one to the other. -/
theorem nonempty_path [PreconnectedSpace X] (x y : X.GeometricPoint) :
    Nonempty (Scheme.FiniteEtale.fiberFunctor x ≅ Scheme.FiniteEtale.fiberFunctor y) := by
  obtain ⟨s, hs⟩ := exists_isCompatible x y
  obtain ⟨γ, -⟩ := hs.exists_path
  exact ⟨γ⟩

end ComplementaryLemmas.FibrePaths
