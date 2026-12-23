import Canon.CategoryTheory.Sites.SGA4
import Canon.Lemmas.CategoryTheory.Sites.SeparatingPrecoverages
import Mathlib.CategoryTheory.Sites.JointlySurjective
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Compactness.Compact
import Canon.CategoryTheory.Sites.Grothendieck
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.UnitInterval

namespace SitesSGA4Sanity

open CategoryTheory Limits TopologicalSpace

universe u v

/-- The objects of the category with one object and one morphism form a `u`-small
collection, while the objects of the category of sets `Type u` do not. -/
theorem smallCategory_point_and_not_small_type :
    Small.{u} (Discrete PUnit.{u + 1}) ∧ ¬ Small.{u} (Type u) :=
  ⟨small_of_injective (f := fun _ : Discrete PUnit.{u + 1} => PUnit.unit.{u + 1})
    fun _ _ _ => Subsingleton.elim _ _, not_small_type.{u, u}⟩

/-- Test (Milne §5, Poonen §6.2.1): the open coverings of a topological space, as families of
inclusions of open sets, satisfy the axioms of a Grothendieck topology. -/
theorem isPretopology_opens (T : Type u) [TopologicalSpace T] :
    (Opens.pretopology T).toPrecoverage.IsPretopology := by
  refine ⟨inferInstance, ⟨?_⟩, ⟨?_⟩, fun U V f _ x hx =>
    ⟨V, f, Presieve.singleton_self _, (inv f).le hx⟩⟩
  · intro ι S X f hR Y g P p₁ p₂ h x hx
    obtain ⟨U, k, ⟨i⟩, hxU⟩ := hR x (g.le hx)
    exact ⟨P i, p₁ i, Presieve.ofArrows.mk i,
      ((h i).lift (homOfLE inf_le_left) (homOfLE inf_le_right) rfl).le ⟨hx, hxU⟩⟩
  · intro ι S X f hf σ Y g hg x hx
    obtain ⟨U, k, ⟨i⟩, hxU⟩ := hf x hx
    obtain ⟨V, l, ⟨j⟩, hxV⟩ := hg i x hxU
    exact ⟨_, _, Presieve.ofArrows.mk ⟨i, j⟩, hxV⟩

/-- The jointly surjective families of maps of sets satisfy the axioms of a Grothendieck
topology. -/
theorem isPretopology_jointlySurjective :
    Types.jointlySurjectivePrecoverage.{u}.IsPretopology :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ f _ =>
    Precoverage.mem_coverings_of_isIso f⟩

/-- Non-instance: on a category with an object, the precoverage with no coverings at all is not a
Grothendieck topology (the identity must cover). -/
theorem not_isPretopology_bot (C : Type u) [Category.{v} C] [Nonempty C] :
    ¬ (⊥ : Precoverage C).IsPretopology := fun h =>
  Set.notMem_empty _ (h.singleton_mem_of_isIso (𝟙 (Classical.arbitrary C)))

/-- Agreement with Mathlib: the coverings of a Grothendieck topology given by covering families
contain the isomorphisms in the sense of `Precoverage.HasIsos`. -/
theorem hasIsos_of_isPretopology {C : Type u} [Category.{v} C] {K : Precoverage C}
    (hK : K.IsPretopology) : K.HasIsos :=
  ⟨fun φ _ => hK.singleton_mem_of_isIso φ⟩

/-- Link with Mathlib: on a category with fibre products, the coverings of a Grothendieck
topology given by covering families are the coverings of a `CategoryTheory.Pretopology`. The
converse is not stated, since Mathlib's structure asks stability for the chosen fibre products
only. -/
theorem isPretopology_exists_pretopology_toPrecoverage_eq {C : Type u} [Category.{v} C]
    [HasPullbacks C] {K : Precoverage C} (hK : K.IsPretopology) :
    ∃ P : Pretopology C, P.toPrecoverage = K :=
  haveI := hK.isStableUnderBaseChange
  haveI := hK.isStableUnderComposition
  haveI : K.HasIsos := ⟨fun φ _ => hK.singleton_mem_of_isIso φ⟩
  ⟨K.toPretopology, K.toPretopology_toPrecoverage⟩

/-- Characterisation (Milne's form of the axiom on isomorphisms): axiom (i) may be asked for the
identities alone. The square with an isomorphism `φ` on two opposite sides and identities on the
other two is a pullback square, so `φ` is a base change of an identity and covers by axiom
(iii). -/
theorem isPretopology_iff_id_mem {C : Type u} [Category.{v} C] (K : Precoverage C) :
    K.IsPretopology ↔ K.HasPullbacks ∧ K.IsStableUnderBaseChange ∧ K.IsStableUnderComposition ∧
      ∀ X : C, Presieve.singleton (𝟙 X) ∈ K X := by
  refine ⟨fun hK => ⟨hK.hasPullbacks, hK.isStableUnderBaseChange, hK.isStableUnderComposition,
    fun X => hK.singleton_mem_of_isIso (𝟙 X)⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, ?_⟩⟩
  intro X Y φ _
  have h1 : Presieve.ofArrows (fun _ : PUnit.{1} => X) (fun _ => 𝟙 X) ∈ K X := by
    rw [Presieve.ofArrows_pUnit]
    exact h₄ X
  have h2 := Precoverage.mem_coverings_of_isPullback (fun _ : PUnit.{1} => 𝟙 X) h1 (𝟙 X)
    (fun _ => φ) (fun _ => φ) (fun _ => IsPullback.of_vert_isIso ⟨rfl⟩)
  rwa [Presieve.ofArrows_pUnit] at h2

/-- Characterisation (the three axioms as printed, for families indexed by a set): the coverings
of `K` form a Grothendieck topology exactly when (i) every isomorphism alone is a covering;
(ii) for a covering `(Uᵢ ⟶ U)` and coverings `(Vᵢⱼ ⟶ Uᵢ)` of its members, the composites
`(Vᵢⱼ ⟶ U)`, indexed by the pairs `(i, j)`, form a covering; (iii) for a covering `(Uᵢ ⟶ U)`
and a morphism `V ⟶ U`, the fibre products `V ×_U Uᵢ` exist and the projections
`(V ×_U Uᵢ ⟶ V)` form a covering. The family of the chosen fibre products suffices in (iii):
any other choice is a composite of it with isomorphisms. -/
theorem isPretopology_iff_axioms {C : Type u} [Category.{v} C] (K : Precoverage C) :
    K.IsPretopology ↔
      (∀ ⦃U U' : C⦄ (f : U' ⟶ U), IsIso f → Presieve.singleton f ∈ K U) ∧
      (∀ {I : Type (max u v)} {U : C} {X : I → C} (f : ∀ i, X i ⟶ U),
        Presieve.ofArrows X f ∈ K U → ∀ {J : I → Type (max u v)} {V : ∀ i, J i → C}
          (g : ∀ i j, V i j ⟶ X i), (∀ i, Presieve.ofArrows (V i) (g i) ∈ K (X i)) →
            Presieve.ofArrows (fun p : Σ i, J i => V p.1 p.2) (fun p => g p.1 p.2 ≫ f p.1) ∈
              K U) ∧
      (∀ {I : Type (max u v)} {U : C} {X : I → C} (f : ∀ i, X i ⟶ U),
        Presieve.ofArrows X f ∈ K U → ∀ {V : C} (g : V ⟶ U), ∃ _ : ∀ i, HasPullback g (f i),
          Presieve.ofArrows (fun i => pullback g (f i)) (fun i => pullback.fst g (f i)) ∈ K V) := by
  constructor
  · intro hK
    have := hK.hasPullbacks
    have := hK.isStableUnderBaseChange
    have := hK.isStableUnderComposition
    refine ⟨fun U U' f _ => hK.singleton_mem_of_isIso f, fun f hf _ _ g hg =>
      Precoverage.comp_mem_coverings f hf g hg, fun {I U X} f hf V g => ?_⟩
    have hp : ∀ i, HasPullback g (f i) := fun i => by
      have := K.hasPullbacks_of_mem g hf
      have := Presieve.hasPullback g (Presieve.ofArrows.mk (f := f) i)
      exact hasPullback_symmetry (f i) g
    exact ⟨hp, Precoverage.mem_coverings_of_isPullback f hf g _ _ fun i =>
      IsPullback.of_hasPullback g (f i)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨fun {X Y R} f hR => ⟨fun {Z h} hh => ?_⟩⟩, ⟨?_⟩, ⟨fun f hf _ _ g hg => h₂ f hf g hg⟩,
      fun X Y f _ => h₁ f inferInstance⟩
    · obtain ⟨I, Z', g, rfl⟩ := R.exists_eq_ofArrows
      obtain ⟨i⟩ := hh
      obtain ⟨hp, -⟩ := h₃ g hR f
      have := hp i
      exact hasPullback_symmetry f (g i)
    · intro I S X f hR Y g P p₁ p₂ h
      obtain ⟨hp, hmem⟩ := h₃ f hR g
      have e : ∀ i, Presieve.ofArrows (fun _ : PUnit.{max u v + 1} => P i)
          (fun _ => (h i).isoPullback.hom) ∈ K (pullback g (f i)) := fun i => by
        rw [Presieve.ofArrows_pUnit]
        exact h₁ _ inferInstance
      have h' := h₂ _ hmem _ e
      have hfun : (fun p : Σ _ : I, PUnit.{max u v + 1} =>
          (h p.1).isoPullback.hom ≫ pullback.fst g (f p.1)) =
          fun p : Σ _ : I, PUnit.{max u v + 1} => p₁ p.1 :=
        funext fun p => (h p.1).isoPullback_hom_fst
      rw [hfun] at h'
      have hR' : Presieve.ofArrows (fun p : Σ _ : I, PUnit.{max u v + 1} => P p.1)
          (fun p => p₁ p.1) = Presieve.ofArrows P p₁ := by
        refine le_antisymm ?_ ?_
        · rintro _ _ ⟨p⟩
          exact Presieve.ofArrows.mk p.1
        · rintro _ _ ⟨i⟩
          exact Presieve.ofArrows.mk (Y := fun p : Σ _ : I, PUnit.{max u v + 1} => P p.1)
            (f := fun p => p₁ p.1) ⟨i, ⟨⟩⟩
      rwa [hR'] at h'

/-- Separating example for the stability half of axiom (iii): on the chain `false ≤ true`, let every
family cover `true` and let a family cover `false` when it contains an isomorphism. Fibre
products exist, composites of coverings are coverings and isomorphisms are coverings, but this
is not a Grothendieck topology: the empty covering of `true` has an empty base change to
`false`. -/
theorem not_isPretopology_allOverTrue :
    Precoverage.allOverTrue.HasPullbacks ∧ Precoverage.allOverTrue.IsStableUnderComposition ∧
      (∀ ⦃X Y : Bool⦄ (f : Y ⟶ X) [IsIso f], Presieve.singleton f ∈ Precoverage.allOverTrue X) ∧
      ¬ Precoverage.allOverTrue.IsPretopology :=
  ⟨inferInstance, Precoverage.allOverTrue_isStableUnderComposition,
    Precoverage.singleton_mem_allOverTrue, fun h =>
      Precoverage.not_allOverTrue_isStableUnderBaseChange h.isStableUnderBaseChange⟩

/-- Separating example for axiom (ii): on the chain `false ≤ true`, let a family be a covering
unless it consists of all the morphisms into `true`. Fibre products exist, base changes of
coverings are coverings and isomorphisms are coverings, but this is not a Grothendieck topology:
the identity of `true` taken twice is a covering, its two members are covered by `false ⟶ true`
and by the identity, and the composite family consists of all the morphisms into `true`. -/
theorem not_isPretopology_notAllArrows :
    Precoverage.notAllArrows.HasPullbacks ∧ Precoverage.notAllArrows.IsStableUnderBaseChange ∧
      (∀ ⦃X Y : Bool⦄ (f : Y ⟶ X) [IsIso f], Presieve.singleton f ∈ Precoverage.notAllArrows X) ∧
      ¬ Precoverage.notAllArrows.IsPretopology :=
  ⟨inferInstance, Precoverage.notAllArrows_isStableUnderBaseChange,
    Precoverage.singleton_mem_notAllArrows, fun h =>
      Precoverage.not_notAllArrows_isStableUnderComposition h.isStableUnderComposition⟩

/-- Separating example for the existence half of axiom (iii): on the category with two parallel
morphisms, let every family be a covering. Base changes and composites of coverings are
coverings and isomorphisms are coverings, but this is not a Grothendieck topology: the two
parallel morphisms have no fibre product. -/
theorem not_isPretopology_top_walkingParallelPair :
    (⊤ : Precoverage WalkingParallelPair).IsStableUnderBaseChange ∧
      (⊤ : Precoverage WalkingParallelPair).IsStableUnderComposition ∧
      (∀ ⦃X Y : WalkingParallelPair⦄ (f : Y ⟶ X) [IsIso f],
        Presieve.singleton f ∈ (⊤ : Precoverage WalkingParallelPair) X) ∧
      ¬ (⊤ : Precoverage WalkingParallelPair).IsPretopology :=
  ⟨⟨fun _ _ _ _ _ _ _ _ => trivial⟩, ⟨fun _ _ _ _ _ _ => trivial⟩, fun _ _ _ _ => trivial, fun h =>
    Precoverage.not_hasPullbacks_top_walkingParallelPair h.hasPullbacks⟩

/-- The site of open subsets of a topological space, with open coverings. -/
def opensSite (T : Type u) [TopologicalSpace T] : Site (Opens T) :=
  ⟨(Opens.pretopology T).toPrecoverage, isPretopology_opens T⟩

/-- Characterisation: in every site, isomorphisms (alone) are coverings. -/
theorem site_hasIsos {C : Type u} [Category.{v} C] (T : Site C) : T.coverings.HasIsos :=
  hasIsos_of_isPretopology T.isPretopology

/-- Non-instance: no site on a category with an object has no coverings at all. -/
theorem site_coverings_ne_bot {C : Type u} [Category.{v} C] [Nonempty C] (T : Site C) :
    T.coverings ≠ ⊥ := fun h =>
  not_isPretopology_bot C (h ▸ T.isPretopology)

/-- Test (Milne §5): in the site of a topological space, the empty family covers the empty
open set, and does not cover the whole space when the space is nonempty. -/
theorem opensSite_bot_mem (T : Type u) [TopologicalSpace T] :
    ⊥ ∈ (opensSite T).coverings ⊥ ∧ (Nonempty T → ⊥ ∉ (opensSite T).coverings ⊤) := by
  refine ⟨fun x hx => (Opens.mem_bot.1 hx).elim, ?_⟩
  rintro ⟨x⟩ h
  obtain ⟨U, f, hf, -⟩ := h x (Opens.mem_top x)
  exact hf

/-- Degenerate case: the identity functor is a continuous map from a site to itself. -/
theorem isContinuousMapOfSites_id {C : Type u} [Category.{v} C] (K : Precoverage C) :
    (𝟭 C).IsContinuousMapOfSites K K where
  map_isPullback _ _ _ _ _ _ _ _ _ _ _ h := h
  map_mem X R hR := by
    have hmap : R.map (𝟭 C) = R := by
      funext Y f
      apply propext
      constructor
      · rintro ⟨h⟩
        exact h
      · intro h
        exact Presieve.map_map h
    rw [hmap]
    exact hR

/-- Non-instance: the identity of the open sets of a nonempty space is not a continuous map from
the site of open coverings to the site in which every family covers: the empty family covers the
whole space in the second and must be sent to a covering of the first. -/
theorem not_isContinuousMapOfSites_top (T : Type u) [TopologicalSpace T] [Nonempty T] :
    ¬ (𝟭 (Opens T)).IsContinuousMapOfSites ⊤ (Opens.pretopology T).toPrecoverage := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty T›
  obtain ⟨U, f, ⟨hf⟩, -⟩ := h.map_mem (X := ⊤) ⊥ (Set.mem_univ _) x (Opens.mem_top x)
  exact hf

/-- The monotone map `S ↦ (S is nonempty)` from subsets of `Bool` to propositions, as a
functor of preorder categories. -/
abbrev nonemptyFunctor : Set Bool ⥤ Prop :=
  Monotone.functor (f := fun S : Set Bool => S.Nonempty) fun _ _ hST hS => hS.mono hST

/-- `∅ = {true} ∩ {false}` is a pullback in the preorder category of subsets of `Bool`. -/
theorem isPullback_singletons :
    IsPullback (homOfLE (Set.empty_subset {true}) : (∅ : Set Bool) ⟶ {true})
      (homOfLE (Set.empty_subset {false}))
      (homOfLE (Set.subset_univ {true})) (homOfLE (Set.subset_univ {false})) :=
  IsPullback.of_isLimit' ⟨rfl⟩ <| PullbackCone.IsLimit.mk _
    (fun s => homOfLE fun b hb =>
      absurd ((s.fst.le hb : b = true).symm.trans (s.snd.le hb : b = false)) (by decide))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)

/-- The coverings of the discrete space `Bool`, on subsets of `Bool`: a family covers `X`
when every point of `X` lies in one of its members. -/
def boolCoverings : Precoverage (Set Bool) :=
  ⟨fun X => {R | ∀ b ∈ X, ∃ (Y : Set Bool) (f : Y ⟶ X), R f ∧ b ∈ Y}⟩

/-- The family `({true} → Bool, {false} → Bool)` is a covering of `Bool`. -/
def singletonsPresieve : Presieve (Set.univ : Set Bool) :=
  fun Y _ => Y = {true} ∨ Y = {false}

theorem singletonsPresieve_mem : singletonsPresieve ∈ boolCoverings Set.univ := by
  intro b _
  cases b
  · exact ⟨{false}, homOfLE (Set.subset_univ _), Or.inr rfl, rfl⟩
  · exact ⟨{true}, homOfLE (Set.subset_univ _), Or.inl rfl, rfl⟩

/-- Non-instance: a functor that does not preserve the fibre product of a covering family is not
a continuous map of sites, whatever the target: `{true} → Bool, {false} → Bool` covers `Bool`,
and `S ↦ (S nonempty)` sends the fibre product `∅ = {true} ×_Bool {false}` to `False`, while the
fibre product `True ∧ True` of the images is `True`. -/
theorem not_isContinuousMapOfSites_nonempty (L : Precoverage Prop) :
    ¬ nonemptyFunctor.IsContinuousMapOfSites boolCoverings L := by
  rintro ⟨hp, -⟩
  have hP := hp singletonsPresieve singletonsPresieve_mem
    (homOfLE (Set.subset_univ {false})) (Or.inr rfl) _ _ _ isPullback_singletons
  have hl := hP.lift (𝟙 _)
    (homOfLE (show ({true} : Set Bool).Nonempty → ({false} : Set Bool).Nonempty from
      fun _ => ⟨false, rfl⟩)) rfl
  exact Set.not_nonempty_empty (hl.le (⟨true, rfl⟩ : ({true} : Set Bool).Nonempty))

/-- On a category with finitely many objects and morphisms every covering family is finite, so
every precoverage is Noetherian (e.g. the site of a finite topological space). -/
theorem isNoetherian_of_finite (C : Type) [SmallCategory C] [Finite C]
    [∀ X Y : C, Finite (X ⟶ Y)] (K : Precoverage C) : K.IsNoetherian :=
  fun _ R hR => ⟨R, le_rfl, Set.toFinite _, hR⟩

/-- Non-instance: the site of sets with jointly surjective families is not Noetherian. The maps
`g : Y → ℕ` with finite image jointly cover `ℕ` (the points do), but finitely many of them have
finite union of images, which is not all of `ℕ`. -/
theorem not_isNoetherian_jointlySurjective :
    ¬ Types.jointlySurjectivePrecoverage.{0}.IsNoetherian := by
  intro h
  let R : Presieve ℕ := fun _ g => (Set.range g).Finite
  have hR : R ∈ Types.jointlySurjectivePrecoverage ℕ := fun n =>
    ⟨PUnit, TypeCat.ofHom fun _ => n, Set.finite_range _, ⟨PUnit.unit, rfl⟩⟩
  obtain ⟨R', hle, hfin, hcov⟩ := h R hR
  have hsub : (Set.univ : Set ℕ) ⊆ ⋃ p ∈ R'.uncurry, Set.range p.2 := fun n _ => by
    obtain ⟨Y, g, hg, hn⟩ := hcov n
    exact Set.mem_biUnion (x := ⟨Y, g⟩) hg hn
  exact Set.infinite_univ ((hfin.biUnion fun p hp => hle p.1 p.2 hp).subset hsub)

/-- Test (Milne p. 57): the site of open sets of a topological space is Noetherian iff every
open subset is compact. Milne states it for Hausdorff spaces; the hypothesis is not needed. -/
theorem opensSite_isNoetherian_iff (T : Type u) [TopologicalSpace T] :
    (Opens.pretopology T).toPrecoverage.IsNoetherian ↔
      ∀ U : Opens T, IsCompact (U : Set T) := by
  classical
  refine ⟨fun h U => ?_, fun h X R hR => ?_⟩
  · apply isCompact_of_finite_subcover
    intro ι V hV hUV
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨∅, fun x hx => by simpa using hUV hx⟩
    let R : Presieve U := fun W _ => ∃ i, (W : Set T) ⊆ V i
    have hR : R ∈ (Opens.pretopology T).toPrecoverage U := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hUV hx)
      exact ⟨U ⊓ ⟨V i, hV i⟩, homOfLE inf_le_left, ⟨i, fun y hy => hy.2⟩, hx, hi⟩
    obtain ⟨R', hle, hfin, hR'⟩ := h R hR
    have hex : ∀ p ∈ R'.uncurry, ∃ i, (p.1 : Set T) ⊆ V i := fun p hp => hle _ _ hp
    choose! idx hidx using hex
    refine ⟨hfin.toFinset.image idx, fun x hx => ?_⟩
    obtain ⟨W, f, hf, hxW⟩ := hR' x hx
    exact Set.mem_iUnion₂.2 ⟨idx ⟨W, f⟩,
      Finset.mem_image.2 ⟨⟨W, f⟩, hfin.mem_toFinset.2 hf, rfl⟩, hidx ⟨W, f⟩ hf hxW⟩
  · obtain ⟨t, ht⟩ := (h X).elim_finite_subcover (fun p : R.uncurry => (p.1.1 : Set T))
      (fun p => p.1.1.isOpen) (fun x hx => by
        obtain ⟨V, f, hf, hxV⟩ := hR x hx
        exact Set.mem_iUnion.2 ⟨⟨⟨V, f⟩, hf⟩, hxV⟩)
    refine ⟨fun V f => R f ∧ ∃ p ∈ t, p.1 = ⟨V, f⟩, fun V f hf => hf.1, ?_, ?_⟩
    · refine (t.finite_toSet.image (fun p => p.1)).subset ?_
      rintro ⟨V, f⟩ ⟨-, p, hp, hpe⟩
      exact ⟨p, hp, hpe⟩
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact ⟨p.1.1, p.1.2, ⟨p.2, p, hp, rfl⟩, hxp⟩

/-- The site of open subsets of the real line `ℝ`, with open coverings (Milne §5, p. 38).
Catalogue: nt-def-site. -/
def realLineSite_prepWitness : Site (Opens ℝ) :=
  opensSite ℝ

/-- A continuous map `f : X → Y` of spaces gives a continuous map of sites from the site
of open sets of `X` to that of `Y`, the functor being `U ↦ f⁻¹ U` (Milne §5, p. 39). -/
theorem isContinuousMapOfSites_opensMap_prep {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (Opens.map f).IsContinuousMapOfSites (Opens.pretopology Y).toPrecoverage
      (Opens.pretopology X).toPrecoverage where
  map_isPullback := by
    intro U R _ V Z W i _ g p₁ p₂ h
    refine IsPullback.of_isLimit' ⟨Subsingleton.elim _ _⟩ <| PullbackCone.IsLimit.mk _
      (fun s => homOfLE fun x hx =>
        (h.lift (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _)).le
          (show f x ∈ Z ⊓ V from ⟨s.fst.le hx, s.snd.le hx⟩))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ _ => Subsingleton.elim _ _)
  map_mem := by
    intro U R hR x hx
    obtain ⟨V, g, hg, hxV⟩ := hR (f x) hx
    exact ⟨(Opens.map f).obj V, (Opens.map f).map g, Presieve.map.of hg, hxV⟩

/-- The inclusion of the unit interval `[0, 1]` into the real line, as a map of spaces. -/
def unitIntervalIncl_prep : TopCat.of unitInterval ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The continuous map of sites from the open sets of `[0, 1]` to the open sets of `ℝ` given by
`U ↦ U ∩ [0, 1]`, the preimage under the inclusion (Milne §5, p. 39).
Catalogue: nt-def-morphism-of-sites. -/
theorem iccSites_prepWitness :
    (Opens.map unitIntervalIncl_prep).IsContinuousMapOfSites
      (Opens.pretopology (TopCat.of ℝ)).toPrecoverage
      (Opens.pretopology (TopCat.of unitInterval)).toPrecoverage :=
  isContinuousMapOfSites_opensMap_prep unitIntervalIncl_prep

/-- Agreement (Poonen p. x): `Category` has composition associative and `𝟙` a two-sided identity,
the Hom-sets being indexed by source and target.
Catalogue: nt-def-category. -/
theorem category_agreement {C : Type u} [Category.{v} C] {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) : (f ≫ g) ≫ h = f ≫ g ≫ h ∧ 𝟙 W ≫ f = f ∧ f ≫ 𝟙 X = f :=
  ⟨Category.assoc f g h, Category.id_comp f, Category.comp_id f⟩

/-- Agreement (Poonen p. x): in `types` the morphisms `X ⟶ Y` are the functions `X → Y`, composed
as functions; the morphisms of `GrpCat` are the group homomorphisms; and `CommGrpCat` is a full
subcategory of `GrpCat`: `forget₂` is bijective on each Hom-set.
Catalogue: nt-def-category-of-sets-category-of-groups-category-of-abelian-grou. -/
theorem types_agreement (X Y Z : Type u) (G H : GrpCat.{u}) (A B : CommGrpCat.{u}) :
    Function.Bijective (TypeCat.homEquiv : @Quiver.Hom (Type u) types.toQuiver X Y → (X → Y)) ∧
    (∀ (f : X ⟶ Y) (g : Y ⟶ Z), TypeCat.homEquiv
      (@CategoryStruct.comp (Type u) types.toCategoryStruct X Y Z f g) =
        TypeCat.homEquiv g ∘ TypeCat.homEquiv f) ∧
    Function.Bijective (fun f : G ⟶ H => (f.hom : G →* H)) ∧
    Function.Bijective ((forget₂ CommGrpCat GrpCat).map : (A ⟶ B) → _) :=
  ⟨TypeCat.homEquiv.bijective, fun _ _ => rfl,
    ⟨fun _ _ h => GrpCat.hom_ext h, fun φ => ⟨GrpCat.ofHom φ, rfl⟩⟩,
    CommGrpCat.fullyFaithfulForget₂ToGrp.map_bijective A B⟩

/-- Agreement (Poonen §5.1.2): `HasFiniteProducts C` holds iff every family `G : Fin n → C`,
`n ≥ 0`, has a product (for `n = 0`, a terminal object).
Catalogue: nt-def-category-with-finite-products. -/
theorem hasFiniteProducts_agreement (C : Type u) [Category.{v} C] :
    HasFiniteProducts C ↔ ∀ (n : ℕ) (G : Fin n → C), HasProduct G := by
  refine ⟨fun _ n G => inferInstance, fun h => ⟨fun n => ⟨fun K => ?_⟩⟩⟩
  have := h n (K.obj ∘ Discrete.mk)
  exact hasLimit_of_iso Discrete.natIsoFunctor.symm

/-- Agreement (SGA 4 II.1, via Milne p. 40): a `GrothendieckTopology` gives for each object a set
of sieves, containing the maximal sieve, stable under pullback, and local (transitivity).
Catalogue: nt-def-grothendieck-topology-sieve-theoretic-definition. -/
theorem grothendieckTopology_agreement {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    (∀ X : C, ⊤ ∈ J X) ∧
    (∀ ⦃X Y : C⦄ ⦃S : Sieve X⦄ (f : Y ⟶ X), S ∈ J X → S.pullback f ∈ J Y) ∧
    (∀ ⦃X : C⦄ ⦃S : Sieve X⦄, S ∈ J X → ∀ R : Sieve X,
      (∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S.arrows f → R.pullback f ∈ J Y) → R ∈ J X) :=
  ⟨J.top_mem, fun _ _ _ f hS => J.pullback_stable f hS,
    fun _ _ hS R hR => J.transitive hS R hR⟩

/-- Agreement (Milne §7): a morphism `F₁ ⟶ F₂` of presheaves of abelian groups on a small
category, `Functor Cᵒᵖ AddCommGrpCat`, is exactly a family of homomorphisms
`α U : F₁ U ⟶ F₂ U` making every naturality square commute (`φ : U ⟶ V` in `Cᵒᵖ` is a morphism
`V → U` of `C`).
Catalogue: nt-def-presheaf-category-functor-category. -/
theorem presheaf_functor_agreement {C : Type u} [SmallCategory C]
    (F₁ F₂ : CategoryTheory.Functor Cᵒᵖ AddCommGrpCat.{v}) :
    Nonempty ((F₁ ⟶ F₂) ≃ {α : ∀ U : Cᵒᵖ, F₁.obj U ⟶ F₂.obj U //
      ∀ ⦃U V : Cᵒᵖ⦄ (φ : U ⟶ V), F₁.map φ ≫ α V = α U ≫ F₂.map φ}) :=
  ⟨{ toFun := fun α => ⟨α.app, α.naturality⟩
     invFun := fun α => ⟨α.1, α.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- Agreement (SGA 4, via Milne p. 40): a sieve `S` on `U` gives the full subcategory of `C/U` on
the arrows of `S`, and its inclusion is a sieve in the sense of `Functor.IsSieve`: with an object
it contains every object of `C/U` mapping to it, and it is injective on objects.
Catalogue: nt-def-sieve. -/
theorem sieve_isSieve_agreement {C : Type u} [Category.{v} C] {U : C} (S : Sieve U) :
    (ObjectProperty.ι (P := fun f : Over U => S.arrows f.hom)).IsSieve := by
  refine ⟨fun x' f => ?_, fun a b h => ObjectProperty.FullSubcategory.ext h⟩
  have hS : S.arrows f.left.hom := by
    rw [← Over.w f.hom]
    exact S.downward_closed x'.property f.hom.left
  refine ⟨Over.mk (Y := ⟨f.left, hS⟩) (ObjectProperty.homMk f.hom), rfl, fun g hg => ?_⟩
  subst hg
  rfl

/-- Agreement (Milne p. 38): the objects of the slice category `Over X` are the morphisms
`U ⟶ X`, and its morphisms `f ⟶ g` are the commutative triangles over `X`.
Catalogue: nt-def-slice-category. -/
theorem over_agreement {C : Type u} [Category.{v} C] (X : C) :
    Nonempty (Over X ≃ Σ U : C, U ⟶ X) ∧
    ∀ f g : Over X, Nonempty ((f ⟶ g) ≃ {k : f.left ⟶ g.left // k ≫ g.hom = f.hom}) := by
  refine ⟨⟨Equiv.mk (fun f => ⟨f.left, f.hom⟩) (fun p => Over.mk p.2) (fun _ => rfl)
    (fun _ => rfl)⟩, fun _ _ => ⟨?_⟩⟩
  exact Equiv.mk (fun k => ⟨k.left, Over.w k⟩) (fun p => Over.homMk p.1 p.2)
    (fun _ => Over.OverMorphism.ext rfl) (fun _ => rfl)

/-- Agreement (Poonen A.4.1): a `SmallCategory C` is a category whose objects `C : Type u` and
morphisms both lie in the universe `u`, so that its objects form a `u`-small collection.
Catalogue: nt-def-small-category. -/
theorem smallCategory_agreement (C : Type u) : SmallCategory C = Category.{u} C ∧ Small.{u} C :=
  ⟨rfl, small_self C⟩

/-- Agreement (Milne p. 39): a family `(φ_i : U_i → X)` of morphisms of schemes lies in
`Scheme.jointlySurjectivePrecoverage` iff `X = ⋃ i, φ_i(U_i)` on underlying points.
Catalogue: nt-def-surjective-family-of-morphisms. -/
theorem jointlySurjectivePrecoverage_agreement {X : AlgebraicGeometry.Scheme.{u}} {ι : Type v}
    {U : ι → AlgebraicGeometry.Scheme.{u}} (φ : ∀ i, U i ⟶ X) :
    Presieve.ofArrows U φ ∈ AlgebraicGeometry.Scheme.jointlySurjectivePrecoverage X ↔
      ⋃ i, Set.range (φ i) = Set.univ := by
  refine (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff
    (F := AlgebraicGeometry.Scheme.forget)).trans ?_
  exact Set.iUnion_eq_univ_iff.symm

universe w

/-- The precoverage whose coverings are the nonempty families of isomorphisms. -/
def isoCoverings (C : Type u) [Category.{v} C] : Precoverage C :=
  ⟨fun X => {R | (∃ (Y : C) (f : Y ⟶ X), R f) ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ X), R f → IsIso f}⟩

/-- The nonempty families of isomorphisms satisfy the axioms of a Grothendieck
topology. -/
theorem isPretopology_isoCoverings (C : Type u) [Category.{v} C] :
    (isoCoverings C).IsPretopology := by
  refine ⟨⟨fun f hR => ⟨fun hg => ?_⟩⟩, ⟨?_⟩, ⟨?_⟩, fun X Y f _ =>
    ⟨⟨Y, f, Presieve.singleton_self _⟩, ?_⟩⟩
  · have := hR.2 _ hg
    exact hasPullback_of_left_iso _ f
  · intro ι S X f hR Y g P p₁ p₂ h
    obtain ⟨-, -, ⟨i⟩⟩ := hR.1
    refine ⟨⟨_, _, Presieve.ofArrows.mk i⟩, ?_⟩
    rintro _ _ ⟨j⟩
    have := hR.2 _ (Presieve.ofArrows.mk j)
    exact (h j).isIso_fst_of_isIso
  · intro ι S X f hf σ Y g hg
    obtain ⟨-, -, ⟨i⟩⟩ := hf.1
    obtain ⟨-, -, ⟨j⟩⟩ := (hg i).1
    refine ⟨⟨_, _, Presieve.ofArrows.mk (⟨i, j⟩ : Σ i, σ i)⟩, ?_⟩
    rintro _ _ ⟨p⟩
    have := hf.2 _ (Presieve.ofArrows.mk p.1)
    have := (hg p.1).2 _ (Presieve.ofArrows.mk p.2)
    infer_instance
  · rintro _ _ ⟨⟩
    infer_instance

/-- Every functor is a continuous map of sites between the sites of nonempty families of
isomorphisms: the fibre products of such a family are taken along isomorphisms, and any functor
keeps a square whose two parallel sides are isomorphisms a pullback square. -/
theorem isContinuousMapOfSites_isoCoverings {C : Type u} [Category.{v} C] {D : Type u}
    [Category.{v} D] (F : C ⥤ D) :
    F.IsContinuousMapOfSites (isoCoverings C) (isoCoverings D) where
  map_isPullback := by
    intro X R hR Y Z W f hf g p₁ p₂ h
    have := hR.2 _ hf
    have := h.isIso_fst_of_isIso
    exact IsPullback.of_horiz_isIso ⟨by rw [← F.map_comp, ← F.map_comp, h.w]⟩
  map_mem := by
    intro X R hR
    obtain ⟨Y, f, hf⟩ := hR.1
    refine ⟨⟨_, _, Presieve.map.of hf⟩, ?_⟩
    rintro _ _ ⟨hg⟩
    have := hR.2 _ hg
    infer_instance

/-- The families of subsets of `ℕ` with finitely many members that cover a subset, the
finite open coverings of the discrete space `ℕ`. -/
def finiteCoverings : Precoverage (Set ℕ) :=
  ⟨fun X => {R | R.uncurry.Finite ∧ ∀ n ∈ X, ∃ (Y : Set ℕ) (f : Y ⟶ X), R f ∧ n ∈ Y}⟩

/-- The family `(ℕ → ℕ, {n} → ℕ)` of the whole of `ℕ` and one point. -/
def pointAndWhole (n : ℕ) : Presieve (Set.univ : Set ℕ) :=
  fun Y _ => Y = Set.univ ∨ Y = {n}

/-- The family of the whole of `ℕ` and one point is a finite covering of `ℕ`. -/
theorem pointAndWhole_mem (n : ℕ) : pointAndWhole n ∈ finiteCoverings Set.univ := by
  refine ⟨(Set.finite_range fun b : Bool => if b then
      (⟨Set.univ, homOfLE le_rfl⟩ : Σ Y : Set ℕ, Y ⟶ Set.univ)
    else ⟨{n}, homOfLE (Set.subset_univ _)⟩).subset ?_, fun m _ =>
      ⟨Set.univ, 𝟙 _, Or.inl rfl, trivial⟩⟩
  rintro ⟨Y, f⟩ (rfl | rfl)
  · exact ⟨true, Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩
  · exact ⟨false, Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩

/-- Every presieve is the presieve of the family indexed by its own set of arrows, so the
coverings of a precoverage speak of every covering family, up to repetition of members. -/
theorem presieve_eq_ofArrows_uncurry {C : Type u} [Category.{v} C] {X : C} (R : Presieve X) :
    Presieve.ofArrows (fun p : R.uncurry => p.1.1) (fun p => p.1.2) = R := by
  refine le_antisymm ?_ fun Z g hg => ?_
  · rintro _ _ ⟨p⟩
    exact p.2
  · exact Presieve.ofArrows.mk (⟨⟨Z, g⟩, hg⟩ : R.uncurry)

/-- Consequence: in a Grothendieck topology given by covering families, the union of a
nonempty collection of coverings of an object is a covering. Composition is asked for every
indexing, and the family of copies of the identity indexed by the collection is the identity
covering, so the composite family is the union. The empty union need not cover. -/
theorem isPretopology_iUnion_mem {C : Type u} [Category.{v} C] {K : Precoverage C}
    (hK : K.IsPretopology) {X : C} {ι : Type w} [Nonempty ι] (R : ι → Presieve X)
    (hR : ∀ i, R i ∈ K X) : (fun Y (f : Y ⟶ X) => ∃ i, R i f : Presieve X) ∈ K X := by
  have := hK.isStableUnderComposition
  have h1 : Presieve.ofArrows (fun _ : ι => X) (fun _ => 𝟙 X) ∈ K X := by
    have he : Presieve.ofArrows (fun _ : ι => X) (fun _ => 𝟙 X) = Presieve.singleton (𝟙 X) := by
      refine le_antisymm ?_ fun _ _ h => ?_
      · rintro _ _ ⟨i⟩
        exact Presieve.singleton_self _
      · cases h
        exact Presieve.ofArrows.mk (Classical.arbitrary ι)
    rw [he]
    exact hK.singleton_mem_of_isIso (𝟙 X)
  have h2 := Precoverage.comp_mem_coverings (J := K) (fun _ : ι => 𝟙 X) h1
    (σ := fun i => (R i).uncurry) (Y := fun _ p => p.1.1) (fun _ p => p.1.2)
    fun i => (presieve_eq_ofArrows_uncurry (R i)).symm ▸ hR i
  have e : (fun Y (f : Y ⟶ X) => ∃ i, R i f : Presieve X) =
      Presieve.ofArrows (fun p : Σ i, (R i).uncurry => p.2.1.1) (fun p => p.2.1.2 ≫ 𝟙 X) := by
    refine le_antisymm ?_ ?_
    · rintro Z g ⟨i, hg⟩
      have := Presieve.ofArrows.mk (Y := fun p : Σ i, (R i).uncurry => p.2.1.1)
        (f := fun p => p.2.1.2 ≫ 𝟙 X) (⟨i, ⟨⟨Z, g⟩, hg⟩⟩ : Σ i, (R i).uncurry)
      simpa using this
    · rintro _ _ ⟨p⟩
      exact ⟨p.1, by rw [Category.comp_id]; exact p.2.2⟩
  rw [e]
  exact h2

/-- Non-instance (narrower than print): the finite open coverings of the discrete space `ℕ` are
not a Grothendieck topology in the sense of `Precoverage.IsPretopology`.
Catalogue: nt-def-grothendieck-topology. -/
theorem not_isPretopology_finiteCoverings : ¬ finiteCoverings.IsPretopology := by
  intro h
  have hU := isPretopology_iUnion_mem h (ι := ℕ) pointAndWhole pointAndWhole_mem
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ =>
    (⟨{n}, homOfLE (Set.subset_univ _)⟩ : Σ Y : Set ℕ, Y ⟶ Set.univ)) ?_ ?_ hU.1
  · intro n m hnm
    exact Set.singleton_injective (congrArg Sigma.fst hnm)
  · intro n
    exact ⟨n, Or.inr rfl⟩

/-- Separating example: a continuous map of sites need not preserve every fibre product. With the
nonempty families of isomorphisms as coverings on both sides, the functor `S ↦ (S nonempty)`
from subsets of `Bool` to propositions is a continuous map of sites, yet it sends the pullback
square `∅ = {true} ×_Bool {false}` to a square that is not a pullback: the clause ⸢preserving fibre products⸣, read literally for every pullback square, fails.
Catalogue: nt-def-morphism-of-sites. -/
theorem isContinuousMapOfSites_not_map_all_isPullback :
    (isoCoverings (Set Bool)).IsPretopology ∧ (isoCoverings Prop).IsPretopology ∧
      nonemptyFunctor.IsContinuousMapOfSites (isoCoverings (Set Bool)) (isoCoverings Prop) ∧
      ¬ ∀ ⦃X Y Z W : Set Bool⦄ (f : Y ⟶ X) (g : Z ⟶ X) (p₁ : W ⟶ Z) (p₂ : W ⟶ Y),
        IsPullback p₁ p₂ g f → IsPullback (nonemptyFunctor.map p₁) (nonemptyFunctor.map p₂)
          (nonemptyFunctor.map g) (nonemptyFunctor.map f) := by
  refine ⟨isPretopology_isoCoverings _, isPretopology_isoCoverings _,
    isContinuousMapOfSites_isoCoverings _, fun h => ?_⟩
  have hP := h (homOfLE (Set.subset_univ {false})) _ _ _ isPullback_singletons
  have hl := hP.lift (𝟙 _)
    (homOfLE (show ({true} : Set Bool).Nonempty → ({false} : Set Bool).Nonempty from
      fun _ => ⟨false, rfl⟩)) rfl
  exact Set.not_nonempty_empty (hl.le (⟨true, rfl⟩ : ({true} : Set Bool).Nonempty))

/-- The map of sites `U ↦ f⁻¹ U` given by a continuous map `f` of spaces preserves every pullback
square of open sets, not only those of covering families: it meets Milne's printed clause
⸢preserving fibre products⸣ as well as `Functor.IsContinuousMapOfSites` (Milne §5).
Catalogue: nt-def-morphism-of-sites. -/
theorem opensMap_map_isPullback {X Y : TopCat.{u}} (f : X ⟶ Y) ⦃U V Z W : Opens Y⦄ (i : V ⟶ U)
    (g : Z ⟶ U) (p₁ : W ⟶ Z) (p₂ : W ⟶ V) (h : IsPullback p₁ p₂ g i) :
    IsPullback ((Opens.map f).map p₁) ((Opens.map f).map p₂) ((Opens.map f).map g)
      ((Opens.map f).map i) :=
  IsPullback.of_isLimit' ⟨Subsingleton.elim _ _⟩ <| PullbackCone.IsLimit.mk _
    (fun s => homOfLE fun x hx =>
      (h.lift (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _)).le
        (show f x ∈ Z ⊓ V from ⟨s.fst.le hx, s.snd.le hx⟩))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)

/-- A small category may have infinitely many objects: the natural numbers, ordered by `≤`, form
a category whose objects and morphisms lie in `Type`, and it has infinitely many objects.
Smallness bounds the universe of the objects and morphisms; it does not ask finiteness.
Catalogue: nt-def-small-category. -/
theorem smallCategory_infinite_nat : ∃ (C : Type) (_ : SmallCategory C), Infinite C :=
  ⟨ℕ, inferInstance, inferInstance⟩

/-- Every small category of universe `u` is equivalent to a category whose objects and morphisms
lie in `Type u` (itself), while the category of all types of universe `u`, whose hom-sets are
`u`-small, is equivalent to no such category: from an equivalence with a small model `S`, the
type of all elements of all the types `e⁻¹ s`, `s ∈ S`, would receive an injection from its own
power set.
Catalogue: nt-def-small-category. -/
theorem smallCategory_essentiallySmall_not_types :
    (∀ (C : Type u) [SmallCategory C], EssentiallySmall.{u} C) ∧
      ¬ EssentiallySmall.{u} (Type u) := by
  refine ⟨fun C _ => EssentiallySmall.mk' (CategoryTheory.Equivalence.refl : C ≌ C), ?_⟩
  rintro ⟨S, _, ⟨e⟩⟩
  let T : Type u := Σ s : S, e.inverse.obj s
  let i := (e.unitIso.app (Set T)).toEquiv
  exact Function.cantor_injective (fun A : Set T => (⟨e.functor.obj (Set T), i A⟩ : T))
    fun A B h => i.injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- The category with no objects has binary products (there is no pair of objects to take the
product of) but not finite products: the product of the empty family, a terminal object, is
missing. Finite products include the empty product.
Catalogue: nt-def-category-with-finite-products. -/
theorem hasBinaryProducts_not_hasFiniteProducts_empty :
    HasBinaryProducts (Discrete PEmpty.{1}) ∧ ¬ HasFiniteProducts (Discrete PEmpty.{1}) := by
  refine ⟨⟨fun F => (F.obj ⟨WalkingPair.left⟩).as.elim⟩, fun _ => ?_⟩
  exact (⊤_ (Discrete PEmpty.{1})).as.elim

/-- The natural numbers ordered by `≥` (the order dual of `ℕ`) have finite products but not all
products indexed by a type in `Type`: the family of all natural numbers has no product, since no
number bounds them all. Finite products are not all small products.
Catalogue: nt-def-category-with-finite-products. -/
theorem hasFiniteProducts_not_hasProducts_natDual :
    HasFiniteProducts ℕᵒᵈ ∧ ¬ HasProducts.{0} ℕᵒᵈ := by
  refine ⟨inferInstance, fun h => ?_⟩
  have : HasLimitsOfShape (Discrete ℕ) ℕᵒᵈ := h ℕ
  have hP := (Pi.π (OrderDual.toDual : ℕ → ℕᵒᵈ)
    (OrderDual.ofDual (∏ᶜ (OrderDual.toDual : ℕ → ℕᵒᵈ)) + 1)).le
  have := OrderDual.le_toDual.1 hP
  omega

/-- In the slice category of types over `Bool`, the object `𝟙 Bool` has exactly one
endomorphism, since a morphism over `Bool` commutes with the structure maps, while the type `Bool`
has an endomorphism other than the identity (negation): the morphisms of the slice are not all
the morphisms of the underlying objects.
Catalogue: nt-def-slice-category. -/
theorem over_id_endomorphisms_bool :
    (∀ k l : Over.mk (𝟙 (Bool : Type)) ⟶ Over.mk (𝟙 (Bool : Type)), k = l) ∧
      ∃ g : (Bool : Type) ⟶ Bool, g ≠ 𝟙 Bool := by
  refine ⟨fun k l => Over.OverMorphism.ext ?_, ⟨TypeCat.ofHom not, fun h => ?_⟩⟩
  · simpa using (Over.w k).trans (Over.w l).symm
  · have := congrArg (fun g => TypeCat.homEquiv g true) h
    simp at this

/-- An object of the slice category of types over the empty type has an empty source, since it
is a map into the empty type; in the coslice category under the empty type, whose objects are the
maps out of it, there is an object with a nonempty target.
Catalogue: nt-def-slice-category. -/
theorem over_pempty_left_isEmpty :
    (∀ f : Over (PEmpty.{1} : Type), IsEmpty f.left) ∧
      ∃ g : Under (PEmpty.{1} : Type), Nonempty g.right :=
  ⟨fun f => ⟨fun x => (TypeCat.homEquiv f.hom x).elim⟩,
    ⟨Under.mk (TypeCat.ofHom fun x : PEmpty.{1} => (x.elim : PUnit.{1})), ⟨PUnit.unit⟩⟩⟩

/-- On the category `0 ≤ 1` (the order `Fin 2`), with both presheaves constant at `ℤ`, the family
of homomorphisms that is the identity at `1` and zero at `0` is no morphism of presheaves: the
square of the restriction along `0 ≤ 1` does not commute.
Catalogue: nt-def-presheaf-category-functor-category. -/
theorem presheaf_family_not_natural :
    ¬ ∃ η : (Functor.const (Fin 2)ᵒᵖ).obj (AddCommGrpCat.of ℤ) ⟶
        (Functor.const (Fin 2)ᵒᵖ).obj (AddCommGrpCat.of ℤ),
      ∀ U : (Fin 2)ᵒᵖ, η.app U = if U.unop = 1 then 𝟙 _ else 0 := by
  rintro ⟨η, hη⟩
  have h := η.naturality (homOfLE (Fin.zero_le (1 : Fin 2))).op
  rw [hη, hη] at h
  simp at h
  have h1 := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f.hom (1 : ℤ)) h
  simp at h1

/-- Morphisms of presheaves of abelian groups on a small category can be added objectwise: for
`α β : F₁ ⟶ F₂` the family `U ↦ α U + β U` is again natural, the restriction maps being
homomorphisms of groups.
Catalogue: nt-def-presheaf-category-functor-category. -/
theorem presheaf_hom_add {C : Type u} [SmallCategory C] (F₁ F₂ : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (α β : F₁ ⟶ F₂) : ∃ γ : F₁ ⟶ F₂, ∀ U : Cᵒᵖ, γ.app U = α.app U + β.app U :=
  ⟨α + β, fun U => NatTrans.app_add U α β⟩

/-- A morphism of `GrpCat` is a homomorphism of groups: the constant map of the multiplicative
group of `ℤ` to itself at its generator is no morphism, since a morphism sends `1` to `1`.
Catalogue: nt-def-category-of-sets-category-of-groups-category-of-abelian-grou. -/
theorem grpCat_const_not_hom :
    ¬ ∃ f : GrpCat.of (Multiplicative ℤ) ⟶ GrpCat.of (Multiplicative ℤ),
      ∀ x, f.hom x = Multiplicative.ofAdd (1 : ℤ) := by
  rintro ⟨f, hf⟩
  have h := hf 1
  rw [map_one] at h
  exact one_ne_zero (ofAdd_eq_one.1 h.symm)

/-- The objects of `AddCommGrpCat` are commutative groups: the group of permutations of three
letters, which is not commutative, is isomorphic to the additively written group of no object of
`AddCommGrpCat`.
Catalogue: nt-def-category-of-sets-category-of-groups-category-of-abelian-grou. -/
theorem addCommGrpCat_not_perm_three :
    ¬ ∃ (A : AddCommGrpCat.{0}) (e : A ≃ Equiv.Perm (Fin 3)),
      ∀ a b : A, e (a + b) = e a * e b := by
  rintro ⟨A, e, he⟩
  have h : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    rw [← e.apply_symm_apply (Equiv.swap (0 : Fin 3) 1),
      ← e.apply_symm_apply (Equiv.swap (1 : Fin 3) 2), ← he, ← he, add_comm]
  exact absurd h (by decide)

/-- The empty family of morphisms of schemes into `X` is jointly surjective exactly when `X` has
no points.
Catalogue: nt-def-surjective-family-of-morphisms. -/
theorem scheme_bot_mem_jointlySurjective_iff (X : AlgebraicGeometry.Scheme.{u}) :
    (⊥ : Presieve X) ∈ AlgebraicGeometry.Scheme.jointlySurjectivePrecoverage X ↔ IsEmpty X := by
  rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
  refine ⟨fun h => ⟨fun x => ?_⟩, fun h x => (h.false x).elim⟩
  obtain ⟨Y, f, hf, -⟩ := h x
  exact hf

/-- A single morphism of schemes `f : Y ⟶ X` forms a jointly surjective family onto `X` exactly
when it is surjective on underlying points.
Catalogue: nt-def-surjective-family-of-morphisms. -/
theorem scheme_singleton_mem_jointlySurjective_iff {X Y : AlgebraicGeometry.Scheme.{u}}
    (f : Y ⟶ X) :
    Presieve.singleton f ∈ AlgebraicGeometry.Scheme.jointlySurjectivePrecoverage X ↔
      Function.Surjective f := by
  rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
  refine ⟨fun h x => ?_, fun h x => ⟨Y, f, Presieve.singleton_self f, h x⟩⟩
  obtain ⟨_, _, ⟨⟩, hx⟩ := h x
  exact hx

/-- In a Grothendieck topology the covering sieves of an object are closed under intersection:
if `R` and `S` cover `X`, so does `R ⊓ S`. This follows from stability under pullback together
with the local character (transitivity).
Catalogue: nt-def-grothendieck-topology-sieve-theoretic-definition. -/
theorem grothendieckTopology_inf_mem {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {X : C} {R S : Sieve X} (hR : R ∈ J X) (hS : S ∈ J X) : R ⊓ S ∈ J X :=
  J.intersection_covering hR hS

/-- In a Grothendieck topology a sieve that contains a covering sieve is itself covering: the
covering sieves of an object are closed upward. This follows from the local character
(transitivity) and the maximal sieve being covering.
Catalogue: nt-def-grothendieck-topology-sieve-theoretic-definition. -/
theorem grothendieckTopology_superset_mem {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {X : C} {R S : Sieve X} (hS : S ∈ J X) (hle : S ≤ R) :
    R ∈ J X :=
  J.superset_covering hle hS

end SitesSGA4Sanity

