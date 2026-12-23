import Canon.Lemmas.EtaleDuality.Coefficients.RestrictScalars
import Canon.Lemmas.EtaleDuality.Engine.AcyclicClass
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived

/-!
# Restriction of scalars, direct and inverse images

Let `A → B` be a homomorphism of commutative rings. An injective étale sheaf of `B`-modules has
natural retractions for all étale covers. So it has no higher cohomology on étale schemes as a sheaf
of `A`-modules. The restriction of scalars thus commutes with derived direct images. It also
commutes with inverse images.

## Main definitions

* `EtaleDuality.EtaleSheaf.restrictScalarsPullIso`: inverse images of sheaves.

## Main results

* `EtaleDuality.isPushAcyclic_restrictScalars`: injective sheaves of `B`-modules.
* `EtaleDuality.EtaleComplex.nonempty_restrictScalars_push_iso`: derived direct images.
* `EtaleDuality.EtaleComplex.nonempty_restrictScalars_pull_iso`: inverse images of complexes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {X Y : Scheme.{u}}

section Covers

variable {U : X.Etale}

/-- The base changes of a family of étale schemes over `U`. -/
def pullbackCover {ι : Type u} (V : ι → Over U) : CoverFunctor U where
  ι := ι
  functor i := Over.pullback (V i).hom ⋙ Over.forget _
  hom i :=
    { app E := pullback.fst E.hom (V i).hom
      naturality _ _ _ := pullback.lift_fst _ _ _ }

variable (U) in
/-- The étale covers of `U`. -/
def allCovers : Set (CoverFunctor U) :=
  {T | ∃ (ι : Type u) (V : ι → Over U),
    Sieve.ofArrows _ (fun i ↦ (V i).hom) ∈ X.smallEtaleTopology U ∧ T = pullbackCover V}

variable (X) in
/-- There are enough étale covers. -/
theorem enoughCovers_allCovers (R : Type u) [Ring R] :
    EnoughCovers X.smallEtaleTopology R allCovers where
  generate_mem {U T} hT E := by
    obtain ⟨ι, V, hV, rfl⟩ := hT
    refine GrothendieckTopology.superset_covering _ ?_
      (X.smallEtaleTopology.pullback_stable E.hom hV)
    rintro W g ⟨_, a, _, ⟨i⟩, h⟩
    exact ⟨_, pullback.lift g a h.symm, _, ⟨i⟩, pullback.lift_fst _ _ _⟩
  exists_lift g _ U s := by
    have : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
    choose V f hf hx using (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1
      (Presheaf.imageSieve_mem X.smallEtaleTopology g.hom s)
    refine ⟨pullbackCover fun x ↦ Over.mk (f x), ⟨_, _, ?_, rfl⟩, fun x ↦ ?_⟩
    · exact (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun x ↦
        ⟨_, _, Sieve.ofArrows_mk _ _ x, hx x⟩
    · have h := pullback.condition (f := 𝟙 U) (g := f x)
      have := (Presheaf.imageSieve g.hom s).downward_closed (hf x) (pullback.snd (𝟙 U) (f x))
      rw [← h, Category.comp_id] at this
      exact this

end Covers

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (f : Y ⟶ X)

open EtaleSheaf

/-- The free sheaves of étale schemes separate the morphisms of sheaves. -/
theorem isSeparating_freeSheaf : ObjectProperty.IsSeparating (.ofObj (freeSheaf A (X := X))) := by
  refine fun F G g h H ↦ Sheaf.hom_ext (NatTrans.ext (funext fun ⟨U⟩ ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
  have := H _ (.mk U) (sectionHom s)
  rw [← sectionHom_app_freeSection s]
  exact congr(($this).hom.app (op U) (freeSection U))

/-- An injective étale sheaf of `B`-modules has no higher direct images as a sheaf of `A`-modules.
-/
theorem isPushAcyclic_restrictScalars (I : EtaleSheaf B Y) [Injective I] :
    IsPushAcyclic (pull A f) (.ofObj (freeSheaf A)) 0 ((restrictScalars Y φ).obj I) := by
  refine .of_eq_zero ?_
  rintro _ ⟨U⟩ n x
  refine ext_eq_zero (enoughCovers_allCovers Y A) (𝟭 _) (fun {G H} g hg a ↦ ?_)
    (F := (restrictScalars Y φ).obj I)
    (hasRetractions_restrictScalars φ (hasRetractions_of_injective (enoughCovers_allCovers Y B) I))
    x
  let b := (pullPushAdj A f).homEquiv _ _ a
  obtain ⟨t, ht⟩ := hg _ (b.hom.app _ (freeSection U))
  let t' : ((push A f).obj G).obj.obj (op U) := t
  refine ⟨((pullPushAdj A f).homEquiv _ _).symm (sectionHom t'), ?_⟩
  refine ((pullPushAdj A f).homEquiv_naturality_right_symm _ _).symm.trans
    ((Equiv.symm_apply_eq _).2 (freeSheaf_hom_ext ?_))
  exact (congrArg (((push A f).map g).hom.app _) (sectionHom_app_freeSection t')).trans ht

/-- The restriction of scalars commutes with derived direct images. -/
theorem EtaleComplex.nonempty_restrictScalars_push_iso :
    Nonempty ((restrictScalars Y φ).mapDerivedPlus ⋙ push A f ≅
      push B f ⋙ (restrictScalars X φ).mapDerivedPlus) := by
  obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass
    (G := EtaleSheaf.push B f) (T' := restrictScalars X φ) (T := restrictScalars Y φ)
    (G' := EtaleSheaf.push A f) (Iso.refl _)
    (isAcyclicClass_isPushAcyclic (EtaleSheaf.pullPushAdj A f) isSeparating_freeSheaf)
    fun I _ ↦ isPushAcyclic_restrictScalars φ f I
  exact ⟨e.symm⟩

/-- The restriction of scalars commutes with inverse images of sheaves. -/
def EtaleSheaf.restrictScalarsPullIso :
    restrictScalars X φ ⋙ pull A f ≅ pull B f ⋙ restrictScalars Y φ :=
  let adj (Z : Scheme.{u}) := sheafComposeAdjunction Z.smallEtaleTopology
    (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ)
  ((adj X).comp (pullPushAdj A f)).leftAdjointUniq ((pullPushAdj B f).comp (adj Y))

/-- The restriction of scalars commutes with inverse images of complexes. -/
theorem EtaleComplex.nonempty_restrictScalars_pull_iso :
    Nonempty ((restrictScalars X φ).mapDerivedPlus ⋙ pull A f ≅
      pull B f ⋙ (restrictScalars Y φ).mapDerivedPlus) :=
  ⟨((restrictScalars X φ).mapDerivedPlusComp (EtaleSheaf.pull A f)).symm ≪≫
    NatIso.mapDerivedPlus (restrictScalarsPullIso φ f) ≪≫
      (EtaleSheaf.pull B f).mapDerivedPlusComp (restrictScalars Y φ)⟩

end EtaleDuality
