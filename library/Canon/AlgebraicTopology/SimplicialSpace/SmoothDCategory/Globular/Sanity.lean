import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.AlgebraicTopology.SimplicialSet.Smooth.Sanity
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Sanity
import Canon.Lemmas.CategoryTheory.DiscreteCoreprIso
import Canon.Lemmas.SimplicialPresheaf.CoverLocal
import Canon.Lemmas.SimplicialPresheaf.DayRepresentable
import Canon.Lemmas.SimplicialPresheaf.GammaLocal
import Canon.Lemmas.SimplicialPresheaf.IndiscreteSubsets
import Canon.Lemmas.SimplicialPresheaf.OneDirection
import Canon.Lemmas.Manifold.StructuredSiteManifolds
import Canon.Lemmas.SimplicialPresheaf.SegalLocal
import Canon.Lemmas.SimplicialPresheaf.SmoothGammaDay
import Canon.Models.Given_02e04457

namespace Given_02e04457

namespace GivenExample

def target : Prop :=
    ∃ (d : Nat),
      LE.le.{0} 2 d ∧
      Nonempty.{2} (CategoryTheory.SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)

end GivenExample

namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism

variable {n : ℕ}

end Prism
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism2

variable {n : ℕ}

end Prism2
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism3

variable {n : ℕ} {K : SSet.{0}}

end Prism3
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism4

variable {n : ℕ} {K : SSet.{0}}

end Prism4
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism5

variable {n : ℕ} {K : SSet.{0}}

end Prism5
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section OpDual

variable {K : SSet.{0}}

end OpDual
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism0

variable {n : ℕ} {K : SSet.{0}}

end Prism0
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section HEP

variable {K : SSet.{0}}

end HEP

section Htpy

variable {X Y Z : SSet.{0}}

end Htpy
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Square

variable {X K : SSet.{0}}

end Square
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Hwe

variable {X Y Z : SSet.{0}}

end Hwe
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section DR

variable {X Y C K : SSet.{0}}

end DR
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Mix

variable {n : ℕ}

end Mix
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section SDR

variable {X K : SSet.{0}}

end SDR
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section LemF

variable {X E B : SSet.{0}}

end LemF
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory

section ZornExt

variable {K : Type} [SmallCategory K] {F Z : K ⥤ Type}

end ZornExt
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory

section NFsec

variable {K : Type} [SmallCategory K]

variable {G : Gen K} {Y Y' : K ⥤ Type}

end NFsec
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory

section LLP

variable {K : Type} [SmallCategory K]

variable {G : Gen K} {Y P Z : K ⥤ Type}

end LLP
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Interface

variable {J : Type} [SmallCategory J]

end Interface
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Bridge

variable {J : Type} [SmallCategory J]

end Bridge
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Dict

variable {J : Type} [SmallCategory J]

variable {X Z : J ⥤ SSet.{0}} {L : SSet.{0}}

end Dict
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Dict2

variable {J : Type} [SmallCategory J] {Z : J ⥤ SSet.{0}} {L : SSet.{0}}

end Dict2
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Dict3

variable {J : Type} [SmallCategory J]

end Dict3
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Local

variable {J : Type} [SmallCategory J]

end Local
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Cofree

variable {J : Type} [SmallCategory J]

end Cofree
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section HweExt

variable {X : SSet.{0}}

end HweExt
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Good

variable {J : Type} [SmallCategory J]

end Good
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Alpha1

variable {K : Type} [SmallCategory K] {Z F F' : K ⥤ Type}

end Alpha1

section Alpha2

variable {J : Type} [SmallCategory J]

end Alpha2
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Alpha3

variable {J : Type} [SmallCategory J]

end Alpha3
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Alpha4

variable {J : Type} [SmallCategory J]

end Alpha4
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Cyl

variable {J : Type} [SmallCategory J]

variable {F G' : KJ J ⥤ Type}

end Cyl
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Cyl2

variable {J : Type} [SmallCategory J] {F G' : KJ J ⥤ Type}

end Cyl2

section PreS

variable {J : Type} [SmallCategory J]

end PreS
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section SPart

variable {J : Type} [SmallCategory J]

variable {A B : J ⥤ SSet.{0}} (s : A ⟶ B)

end SPart
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Final

variable {J : Type} [SmallCategory J]

end Final
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Small

universe v u

variable {C : Type u} [Category.{v} C]

end Small

section SmallS

attribute [local instance] small_ofHoms small_sup small_iSup

/-- The localising maps of the globular structure on `S × Γ × Δ^{×d}` form a small set. -/
lemma small_globular_of_cover {S : Type} [SmallCategory S] (K : Precoverage S) (d : ℕ) :
    Small.{0} {g : Arrow ((Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) //
      (MultisimplicialPresheaf.globularLocalizingSet K d) g.hom} := by
  have : Small.{0} {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) //
      SimplicialPresheaf.completeSegalMaps f.hom} := by
    unfold SimplicialPresheaf.completeSegalMaps
    infer_instance
  have : Small.{0} {f : Arrow (GammaObject SSet.{0}) // GammaObject.localizingMaps f.hom} := by
    unfold GammaObject.localizingMaps
    infer_instance
  unfold MultisimplicialPresheaf.globularLocalizingSet MultisimplicialPresheaf.deltaGenerators
    MultisimplicialPresheaf.gammaGenerators MultisimplicialPresheaf.coverGenerators
    SimplicialPresheaf.cechMaps Multisimplex.globularGenerators MorphismProperty.externalProducts
  infer_instance

end SmallS

/-- The small object argument: every globular structure on `S × Γ × Δ^{×d}` has a fibrant
replacement functor. -/
theorem nonempty_globularFibrantReplacement {S : Type} [SmallCategory S] (K : Precoverage S)
    (d : ℕ) : Nonempty.{2} (SmoothMultisimplicialPresheaf.GlobularFibrantReplacement K d) := by
  have hs := small_globular_of_cover K d
  let e := equivShrink {g : Arrow ((Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) //
    MultisimplicialPresheaf.globularLocalizingSet K d g.hom}
  obtain ⟨R, η, h⟩ := main (MultisimplicialPresheaf.globularLocalizingSet K d)
    (fun a => (e.symm a).1.hom) (fun a => (e.symm a).2)
    (fun {A B} f hf => ⟨e ⟨Arrow.mk f, hf⟩, by
      rw [Equiv.symm_apply_apply]
      rfl⟩)
  exact ⟨⟨R, η, fun Y => (h Y).1, fun Y => (h Y).2⟩⟩

end GivenExampleProof

theorem GivenExample.solution : GivenExample.target :=
  ⟨2, le_rfl, GivenExampleProof.nonempty_globularFibrantReplacement _ 2⟩

/-- Example of the source's kind: for the site of smooth manifolds, the structured cartesian
spaces with their good open covers have a globular fibrant replacement functor, for every `d`. -/
theorem exists_globularFibrantReplacement_stCart (d : ℕ) :
    Nonempty.{2} (CategoryTheory.SmoothMultisimplicialPresheaf.GlobularFibrantReplacement
      Manifold.StructuredSite.manifolds.goodOpenCovers d) :=
  GivenExampleProof.nonempty_globularFibrantReplacement _ d

/-- The closed term that `GivenExample.solution` above gives for `GlobularFibrantReplacement`, read
off its proof term and written out explicitly (this is not taken from the source text). -/
theorem example_GlobularFibrantReplacement : type_of% (And.right (Exists.choose_spec (GivenExample.solution))) :=
  And.right (Exists.choose_spec (GivenExample.solution))

end Given_02e04457

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory

namespace SmoothDCategoryGlobularSanity

/-- The bisimplex `([a], [b])`. -/
def bi (a b : ℕ) : Multisimplex 2 := fun i => if i = 0 then ⦋a⦌ else ⦋b⦌

/-- Localising at more maps gives more local weak equivalences. -/
theorem localWeakEquivalences_mono {J : Type} [SmallCategory J]
    {S T : MorphismProperty (J ⥤ SSet.{0})} (h : S ≤ T) :
    SimplicialPresheaf.localWeakEquivalences S ≤ SimplicialPresheaf.localWeakEquivalences T :=
  fun _ _ _ hf Z hZ => hf Z ⟨hZ.1, fun _ _ s hs => hZ.2 s (h s hs)⟩

/-- The maps localised at are local weak equivalences. -/
theorem le_localWeakEquivalences {J : Type} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{0})) : S ≤ SimplicialPresheaf.localWeakEquivalences S :=
  fun _ _ s hs _ hZ => hZ.2 s hs

/-- A homotopy precomposed with a map. -/
def homotopyPrecomp {X X' Y : SSet.{0}} (e : X' ⟶ X) {a b : X ⟶ Y} (H : SSet.Homotopy a b) :
    SSet.Homotopy (e ≫ a) (e ≫ b) where
  h := e ▷ Δ[1] ≫ H.h
  h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
  h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- Weak equivalences of simplicial sets are closed under retracts of arrows. -/
theorem weakEquivalences_of_retract {X Y X' Y' : SSet.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : SSet.weakEquivalences f) (i : X' ⟶ X) (r : X ⟶ X') (j : Y' ⟶ Y) (s : Y ⟶ Y')
    (hi : i ≫ r = 𝟙 _) (hj : j ≫ s = 𝟙 _) (h₁ : f' ≫ j = i ≫ f) (h₂ : f ≫ s = r ≫ f') :
    SSet.weakEquivalences f' := by
  intro Z hZ
  refine ⟨fun g => ?_, fun h h' ⟨H⟩ => ?_⟩
  · obtain ⟨h, ⟨H⟩⟩ := (hf Z hZ).1 (r ≫ g)
    refine ⟨j ≫ h, ⟨?_⟩⟩
    have H' := homotopyPrecomp i H
    rwa [← Category.assoc, ← h₁, Category.assoc, ← Category.assoc i, hi, Category.id_comp]
      at H'
  · have H' := homotopyPrecomp r H
    rw [← Category.assoc r, ← Category.assoc r, ← h₂, Category.assoc, Category.assoc] at H'
    obtain ⟨K⟩ := (hf Z hZ).2 (s ≫ h) (s ≫ h') ⟨H'⟩
    have K' := homotopyPrecomp j K
    rw [← Category.assoc, ← Category.assoc, hj, Category.id_comp, Category.id_comp] at K'
    exact ⟨K'⟩

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem weakEquivalences_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · simpa only [IsIso.inv_hom_id_assoc] using (⟨homotopyPrecomp (inv f) H⟩ : Nonempty _)

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory in
/-- `Map(f, Z)` is an isomorphism when `f` is. -/
theorem isIso_mappingSpacePrecomp {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{0}}
    (f : A ⟶ B) [IsIso f] (Z : J ⥤ SSet.{0}) :
    IsIso (SimplicialPresheaf.mappingSpacePrecomp f Z) := by
  refine ⟨⟨SimplicialPresheaf.mappingSpacePrecomp (inv f) Z, ?_, ?_⟩⟩ <;>
    erw [← eHomWhiskerRight_comp] <;> simp <;> rfl

/-- Localising additionally at isomorphisms does not change the weak equivalences. -/
theorem localWeakEquivalences_sup_of_le_isomorphisms {J : Type} [SmallCategory J]
    {S T : MorphismProperty (J ⥤ SSet.{0})} (h : T ≤ MorphismProperty.isomorphisms _) :
    SimplicialPresheaf.localWeakEquivalences (S ⊔ T) =
      SimplicialPresheaf.localWeakEquivalences S := by
  ext X Y f
  refine ⟨fun hf Z hZ => hf Z ⟨hZ.1, fun A B s hs => hs.elim (hZ.2 s) fun hT => ?_⟩,
    fun hf Z hZ => hf Z ⟨hZ.1, fun _ _ s hs => hZ.2 s (Or.inl hs)⟩⟩
  have : IsIso s := h s hT
  have := isIso_mappingSpacePrecomp s Z
  exact weakEquivalences_of_isIso _

section Yoneda

variable {J : Type} [SmallCategory J]

/-- Evaluation `Hom(K, B) → B` of the simplicial hom out of a discrete `K` at `t ∈ K`. -/
def evalAt {K : Type} (t : K) (B : SSet.{0}) :
    (EnrichedCategory.Hom (V := SSet.{0}) ((Functor.const SimplexCategoryᵒᵖ).obj K) B) ⟶ B where
  app n := TypeCat.ofHom fun g => g.app n (𝟙 n) t
  naturality n n' f := by
    ext g
    have := ConcreteCategory.congr_hom (g.naturality f (𝟙 n)) t
    simp at this
    exact (congrArg (fun a => g.app n' a t) (Category.comp_id f)).trans this

/-- The component `Z(x) → Hom(Y_x(j), Z(j))`, `z ↦ (e ↦ Z(e) z)`. -/
def coevComp (x j : J) (Z : J ⥤ SSet.{0}) :
    Z.obj x ⟶ EnrichedCategory.Hom (V := SSet.{0}) ((discreteCorepr x).obj j) (Z.obj j) where
  app n := TypeCat.ofHom fun z =>
    { app := fun k a => TypeCat.ofHom fun e => (Z.map e).app k ((Z.obj x).map a z)
      naturality := fun {k k'} f a => by
        ext e
        simp }
  naturality n n' f := by
    ext z
    refine Functor.functorHom_ext fun k a => ?_
    ext (e : x ⟶ j)
    show (Z.map e).app k ((Z.obj x).map a ((Z.obj x).map f z)) =
      (Z.map e).app k ((Z.obj x).map (f ≫ a) z)
    simp

/-- The components `coevComp` form a wedge. -/
theorem coevComp_wedge (x : J) (Z : J ⥤ SSet.{0}) ⦃i j : J⦄ (g : i ⟶ j) :
    coevComp x i Z ≫
        ((Enriched.FunctorCategory.diagram SSet.{0} (discreteCorepr x) Z).obj (op i)).map g =
      coevComp x j Z ≫
        ((Enriched.FunctorCategory.diagram SSet.{0} (discreteCorepr x) Z).map g.op).app j := by
  ext n z
  refine Functor.functorHom_ext fun k a => ?_
  ext (e : x ⟶ i)
  show (Z.map g).app k ((Z.map e).app k ((Z.obj x).map a z)) =
    (Z.map (e ≫ g)).app k ((Z.obj x).map a z)
  simp

/-- Coevaluation `Z(x) → Map(Y_x, Z)`. -/
def coev (x : J) (Z : J ⥤ SSet.{0}) :
    Z.obj x ⟶ SimplicialPresheaf.mappingSpace (discreteCorepr x) Z :=
  end_.lift (fun j => coevComp x j Z) (coevComp_wedge x Z)

/-- The components of `coev`. -/
theorem coev_π (x j : J) (Z : J ⥤ SSet.{0}) : coev x Z ≫ end_.π _ j = coevComp x j Z :=
  end_.lift_π _ _ j

/-- Evaluation `Map(Y_x, Z) → Z(x)` at `𝟙_x`. -/
def evalMap (x : J) (Z : J ⥤ SSet.{0}) :
    SimplicialPresheaf.mappingSpace (discreteCorepr x) Z ⟶ Z.obj x :=
  end_.π _ x ≫ evalAt (𝟙 x) (Z.obj x)

/-- `Z(x)` is a retract of `Map(Y_x, Z)`. -/
theorem coev_evalMap (x : J) (Z : J ⥤ SSet.{0}) : coev x Z ≫ evalMap x Z = 𝟙 _ := by
  rw [evalMap]
  erw [← Category.assoc, coev_π]
  ext n z
  show (Z.map (𝟙 x)).app n ((Z.obj x).map (𝟙 n) z) = z
  simp

/-- The components of `Map(f, Z)` are precomposition with `f_j`. -/
theorem mappingSpacePrecomp_π {A B : J ⥤ SSet.{0}} (f : A ⟶ B) (Z : J ⥤ SSet.{0}) (j : J) :
    SimplicialPresheaf.mappingSpacePrecomp f Z ≫ end_.π _ j =
      end_.π _ j ≫ eHomWhiskerRight SSet.{0} (f.app j) (Z.obj j) := by
  rw [SimplicialPresheaf.mappingSpacePrecomp]
  erw [Category.assoc, Category.assoc, Enriched.FunctorCategory.enrichedComp_π]
  erw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    Enriched.FunctorCategory.homEquiv_apply_π, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- Evaluation after precomposition. -/
theorem evalAt_whiskerRight {K K' : Type} (φ : K ⟶ K') (t : K) (B : SSet.{0}) :
    eHomWhiskerRight SSet.{0} ((Functor.const SimplexCategoryᵒᵖ).map φ) B ≫ evalAt t B =
      evalAt (φ t) B := rfl

/-- Evaluation after postcomposition. -/
theorem evalAt_whiskerLeft {K : Type} (t : K) {B B' : SSet.{0}} (h : B ⟶ B') :
    eHomWhiskerLeft SSet.{0} ((Functor.const SimplexCategoryᵒᵖ).obj K) h ≫ evalAt t B' =
      evalAt t B ≫ h := rfl

/-- The map `Y_u : Y_x ⟶ Y_{x'}` of levelwise discrete representables. -/
abbrev reprMap {x' x : J} (u : x' ⟶ x) : discreteCorepr x ⟶ discreteCorepr x' :=
  Functor.whiskerRight (coyoneda.map u.op) (Functor.const SimplexCategoryᵒᵖ)

/-- Evaluation is natural. -/
theorem evalMap_naturality {x' x : J} (u : x' ⟶ x) (Z : J ⥤ SSet.{0}) :
    SimplicialPresheaf.mappingSpacePrecomp (reprMap u) Z ≫ evalMap x Z =
      evalMap x' Z ≫ Z.map u := by
  rw [evalMap, evalMap]
  erw [← Category.assoc, mappingSpacePrecomp_π, Category.assoc, evalAt_whiskerRight,
    Category.assoc, ← evalAt_whiskerLeft, ← Category.assoc,
    Enriched.FunctorCategory.enrichedHom_condition, Category.assoc, evalAt_whiskerRight]
  congr 2
  simp

/-- Coevaluation is natural. -/
theorem coev_naturality {x' x : J} (u : x' ⟶ x) (Z : J ⥤ SSet.{0}) :
    Z.map u ≫ coev x Z = coev x' Z ≫ SimplicialPresheaf.mappingSpacePrecomp (reprMap u) Z := by
  refine end_.hom_ext fun j => ?_
  erw [Category.assoc, coev_π, Category.assoc, mappingSpacePrecomp_π, ← Category.assoc, coev_π]
  ext n z
  refine Functor.functorHom_ext fun k a => ?_
  ext (e : x ⟶ j)
  show (Z.map e).app k ((Z.obj x).map a ((Z.map u).app n z)) =
    (Z.map (u ≫ e)).app k ((Z.obj x').map a z)
  simp

/-- If `Map(Y_u, Z)` is a weak equivalence then so is `Z(u)` (a retract of it). -/
theorem weakEquivalences_map_of_precomp {x' x : J} (u : x' ⟶ x) (Z : J ⥤ SSet.{0})
    (h : SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp (reprMap u) Z)) :
    SSet.weakEquivalences (Z.map u) :=
  weakEquivalences_of_retract h (coev x' Z) (evalMap x' Z) (coev x Z) (evalMap x Z)
    (coev_evalMap x' Z) (coev_evalMap x Z) (coev_naturality u Z) (evalMap_naturality u Z)

end Yoneda

/-- Test (`d = 2`): `([0], [1])^ = ([0], [0])`, the vertical direction over a degenerate
horizontal one collapses. -/
theorem globularize_zero_one : Multisimplex.globularize (bi 0 1) = bi 0 0 := by
  funext j
  simp only [Multisimplex.globularize]
  split_ifs with h
  · fin_cases j <;> rfl
  · fin_cases j
    · rfl
    · exact absurd ⟨0, by decide, rfl⟩ h

/-- Only EARLIER directions count: `([1], [0])^ = ([1], [0])`. -/
theorem globularize_one_zero : Multisimplex.globularize (bi 1 0) = bi 1 0 := by
  funext j
  simp only [Multisimplex.globularize]
  rw [if_neg]
  rintro ⟨i, hi, h0⟩
  fin_cases j <;> fin_cases i <;> revert hi h0 <;> decide

/-- Degenerate case `d = 1`: there is no globular condition, `m̂ = m`. -/
theorem globularize_fin_one (m : Multisimplex 1) : Multisimplex.globularize m = m := by
  funext j
  simp only [Multisimplex.globularize]
  rw [if_neg]
  rintro ⟨i, hi, -⟩
  exact absurd hi (by fin_cases i; fin_cases j; decide)

/-- For `d = 1` the canonical map `m → m̂` is an isomorphism. -/
theorem isIso_toGlobularize_fin_one (m : Multisimplex 1) :
    IsIso (Multisimplex.toGlobularize m) := by
  rw [isIso_pi_iff]
  intro j
  have h : ¬ ∃ i < j, (m i).len = 0 := fun ⟨i, hi, _⟩ => absurd hi (by
    fin_cases i; fin_cases j; decide)
  simp only [Multisimplex.toGlobularize, dif_neg h]
  exact ⟨⟨eqToHom (if_neg h), (eqToHom_trans _ _).trans (eqToHom_refl _ _),
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)⟩⟩

/-- The canonical map `m → m̂` is an isomorphism iff `m̂ = m`. -/
theorem isIso_toGlobularize_iff {d : ℕ} (m : Multisimplex d) :
    IsIso (Multisimplex.toGlobularize m) ↔ Multisimplex.globularize m = m := by
  rw [isIso_pi_iff]
  constructor
  · intro h
    funext j
    have := h j
    exact (SimplexCategory.skeletal ⟨asIso (Multisimplex.toGlobularize m j)⟩).symm
  · intro h j
    by_cases hj : ∃ i < j, (m i).len = 0
    · have h1 : (m j).len = 0 := by
        have h2 := congrFun h j
        simp only [Multisimplex.globularize, if_pos hj] at h2
        rw [← h2]
      have h3 := (SimplexCategory.isIso_const_zero_iff (m j)).2 h1
      have e : Multisimplex.toGlobularize m j =
          SimplexCategory.const (m j) ⦋0⦌ 0 ≫ eqToHom (if_pos hj).symm := dif_pos hj
      rw [e]
      exact IsIso.comp_isIso' h3 ⟨⟨eqToHom (if_pos hj), (eqToHom_trans _ _).trans (eqToHom_refl _ _),
        (eqToHom_trans _ _).trans (eqToHom_refl _ _)⟩⟩
    · have e : Multisimplex.toGlobularize m j = eqToHom (if_neg hj).symm := dif_neg hj
      rw [e]
      exact ⟨⟨eqToHom (if_neg hj), (eqToHom_trans _ _).trans (eqToHom_refl _ _),
        (eqToHom_trans _ _).trans (eqToHom_refl _ _)⟩⟩

/-- Characterisation: the globular map `ψ_m` is an isomorphism exactly when `m` is already
globular, `m̂ = m`. -/
theorem isIso_globularMap_iff {d : ℕ} (m : Multisimplex d) :
    IsIso (Multisimplex.globularMap m) ↔ Multisimplex.globularize m = m := by
  rw [← isIso_toGlobularize_iff]
  refine (isIso_whiskerRight_coyoneda_map_const_iff (Multisimplex.toGlobularize m).op.op).trans ?_
  rw [isIso_op_iff, isIso_op_iff]

/-- Value: on points, `ψ_m` is composition with the canonical map `m → m̂`; a point of `Y_m`
over `k` is a map `k → m`, written here as a map `op m ⟶ op k` of the opposite site. -/
theorem globularMap_app_app {d : ℕ} (m k : Multisimplex d) (n : SimplexCategoryᵒᵖ)
    (g : op m ⟶ op k) :
    ((Multisimplex.globularMap m).app (op k)).app n g = (Multisimplex.toGlobularize m).op ≫ g :=
  rfl

/-- `m̂` is globular, `(m̂)^ = m̂`. -/
theorem globularize_globularize {d : ℕ} (m : Multisimplex d) :
    Multisimplex.globularize (Multisimplex.globularize m) = Multisimplex.globularize m := by
  funext j
  by_cases hj : ∃ i < j, (m i).len = 0
  · simp only [Multisimplex.globularize, if_pos hj, ite_self]
  · have h2 : ¬ ∃ i < j, (Multisimplex.globularize m i).len = 0 := by
      rintro ⟨i, hi, h0⟩
      by_cases h' : ∃ i' < i, (m i').len = 0
      · obtain ⟨i', hi', h0'⟩ := h'
        exact hj ⟨i', hi'.trans hi, h0'⟩
      · rw [show Multisimplex.globularize m i = m i from if_neg h'] at h0
        exact hj ⟨i, hi, h0⟩
    exact if_neg h2

/-- The target of a globular map is globular: `ψ_{m̂}` is an isomorphism. -/
theorem isIso_globularMap_globularize {d : ℕ} (m : Multisimplex d) :
    IsIso (Multisimplex.globularMap (Multisimplex.globularize m)) :=
  (isIso_globularMap_iff _).2 (globularize_globularize m)

/-- Test (`d = 2`, all bisimplices): `ψ_{([a], [b])}` is an isomorphism iff `a ≠ 0` or `b = 0`.
Only a degenerate FIRST direction collapses the second one. -/
theorem isIso_globularMap_bi_iff (a b : ℕ) :
    IsIso (Multisimplex.globularMap (bi a b)) ↔ a ≠ 0 ∨ b = 0 := by
  rw [isIso_globularMap_iff]
  constructor
  · intro h
    by_contra hab
    simp only [not_or, ne_eq, not_not] at hab
    have h1 : Multisimplex.globularize (bi a b) 1 = ⦋0⦌ := if_pos ⟨0, by decide, hab.1⟩
    rw [h] at h1
    exact hab.2 (congrArg SimplexCategory.len h1)
  · intro h
    funext j
    by_cases hj : ∃ i < j, ((bi a b) i).len = 0
    · obtain ⟨i, hi, h0⟩ := hj
      have hj1 : j = 1 := by fin_cases j <;> fin_cases i <;> first | rfl | exact absurd hi (by decide)
      have hi0 : i = 0 := by fin_cases i <;> first | rfl | (subst hj1; exact absurd hi (by decide))
      subst hj1 hi0
      have ha : a = 0 := h0
      have hb : b = 0 := h.resolve_left (fun h' => h' ha)
      subst hb
      exact if_pos ⟨0, hi, h0⟩
    · exact if_neg hj

/-- Test (`d = 2`): `ψ_{([0], [1])} : Y_{([0], [1])} → Y_{([0], [0])}` is not an isomorphism, it
collapses the second direction. -/
theorem not_isIso_globularMap_zero_one : ¬ IsIso (Multisimplex.globularMap (bi 0 1)) := by
  rw [isIso_globularMap_bi_iff]
  decide

/-- Only EARLIER directions count: `ψ_{([1], [0])}` is an isomorphism. -/
theorem isIso_globularMap_one_zero : IsIso (Multisimplex.globularMap (bi 1 0)) :=
  (isIso_globularMap_bi_iff 1 0).2 (Or.inl one_ne_zero)

/-- `S_glob` contains a map `Y_c ⊠ Y_m → Y_c ⊠ Y_m̂` (namely `Y_c ⊠ ψ_m`) for every `c`, `m`. -/
theorem globularMap_mem_globularLocalizers (A : Type) [SmallCategory A] {d : ℕ} (c : A)
    (m : Multisimplex d) :
    ∃ f : Functor.prod' (Prod.fst A (Multisimplex d)ᵒᵖ) (Prod.snd A (Multisimplex d)ᵒᵖ) ⋙
        (externalProductBifunctor A (Multisimplex d)ᵒᵖ SSet.{0}).obj
          (discreteCorepr c, discreteCorepr (op m)) ⟶
      Functor.prod' (Prod.fst A (Multisimplex d)ᵒᵖ) (Prod.snd A (Multisimplex d)ᵒᵖ) ⋙
        (externalProductBifunctor A (Multisimplex d)ᵒᵖ SSet.{0}).obj
          (discreteCorepr c, discreteCorepr (op (Multisimplex.globularize m))),
      Multisimplex.globularGenerators A d f :=
  ⟨_, MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (Multisimplex.globularMap m), MorphismProperty.ofHoms.mk m⟩⟩ :
      A × {f : Arrow ((Multisimplex d)ᵒᵖ ⥤ SSet.{0}) //
        (MorphismProperty.ofHoms fun m : Multisimplex d => Multisimplex.globularMap m) f.hom})⟩

/-- Degenerate case `d = 1`: every map of `S_glob` is an endomorphism (`ψ_m : Y_m → Y_m`). -/
theorem globularLocalizers_fin_one (A : Type) [SmallCategory A]
    ⦃X Y : A × (Multisimplex 1)ᵒᵖ ⥤ SSet.{0}⦄ (f : X ⟶ Y)
    (hf : Multisimplex.globularGenerators A 1 f) : X = Y := by
  obtain ⟨⟨c, ⟨⟨_, _, _⟩, hg⟩⟩⟩ := hf
  obtain ⟨m⟩ := hg
  show Functor.prod' (Prod.fst A (Multisimplex 1)ᵒᵖ) (Prod.snd A (Multisimplex 1)ᵒᵖ) ⋙
      (externalProductBifunctor A (Multisimplex 1)ᵒᵖ SSet.{0}).obj
        (discreteCorepr c, discreteCorepr (op m)) =
    Functor.prod' (Prod.fst A (Multisimplex 1)ᵒᵖ) (Prod.snd A (Multisimplex 1)ᵒᵖ) ⋙
      (externalProductBifunctor A (Multisimplex 1)ᵒᵖ SSet.{0}).obj
        (discreteCorepr c, discreteCorepr (op (Multisimplex.globularize m)))
  rw [globularize_fin_one]

/-- `Y_c ⊠ ψ_m` is the map of representables `Y_{(c, m)} → Y_{(c, m̂)}` induced by
`(𝟙_c, m → m̂)`. -/
theorem externalProduct_globularMap_eq (A : Type) [SmallCategory A] {d : ℕ} (c : A)
    (m : Multisimplex d) :
    (Functor.prod' (Prod.fst A (Multisimplex d)ᵒᵖ) (Prod.snd A (Multisimplex d)ᵒᵖ)).whiskerLeft
      ((externalProductBifunctor A (Multisimplex d)ᵒᵖ SSet.{0}).map
        (Prod.mkHom (𝟙 (discreteCorepr c)) (Multisimplex.globularMap m))) =
    reprMap (Prod.mkHom (𝟙 c) (Multisimplex.toGlobularize m).op :
        ((c, op (Multisimplex.globularize m)) : A × (Multisimplex d)ᵒᵖ) ⟶ (c, op m)) := by
  ext j n ⟨e1, e2⟩
  simp [Multisimplex.globularMap]; rfl

/-- The representable map `Y_{(𝟙_c, m → m̂)}` lies in `S_glob`. -/
theorem reprMap_mem_globularLocalizers (A : Type) [SmallCategory A] {d : ℕ} (c : A)
    (m : Multisimplex d) :
    Multisimplex.globularGenerators A d (reprMap (Prod.mkHom (𝟙 c)
      (Multisimplex.toGlobularize m).op :
        ((c, op (Multisimplex.globularize m)) : A × (Multisimplex d)ᵒᵖ) ⟶ (c, op m))) := by
  rw [← externalProduct_globularMap_eq]
  exact MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (Multisimplex.globularMap m), MorphismProperty.ofHoms.mk m⟩⟩ :
      A × {f : Arrow ((Multisimplex d)ᵒᵖ ⥤ SSet.{0}) //
        (MorphismProperty.ofHoms fun m : Multisimplex d => Multisimplex.globularMap m) f.hom})

/-- Degenerate case `d = 1`: `S_glob` consists of isomorphisms. -/
theorem globularLocalizers_le_isomorphisms (A : Type) [SmallCategory A] :
    Multisimplex.globularGenerators A 1 ≤ MorphismProperty.isomorphisms _ := by
  rintro X Y f ⟨⟨c, ⟨⟨_, _, _⟩, ⟨m⟩⟩⟩⟩
  erw [externalProduct_globularMap_eq A c m]
  have := isIso_toGlobularize_fin_one m
  have : IsIso (Prod.mkHom (𝟙 c) (Multisimplex.toGlobularize m).op :
      ((c, op (Multisimplex.globularize m)) : A × (Multisimplex 1)ᵒᵖ) ⟶ (c, op m)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso (coyoneda.map (Prod.mkHom (𝟙 c) (Multisimplex.toGlobularize m).op :
      ((c, op (Multisimplex.globularize m)) : A × (Multisimplex 1)ᵒᵖ) ⟶ (c, op m)).op) :=
    Functor.map_isIso _ _
  exact (MorphismProperty.isomorphisms.iff _).2 (Functor.isIso_whiskerRight _ _)

/-- Over `StCart × Γ`, the map of representables induced by `(𝟙_c, m → m̂)` lies in `S_glob`. -/
theorem reprMap_mem_globularLocalizers_stCart (S : Manifold.StructuredSite) {d : ℕ}
    (c : S.StCartᵒᵖ × FinPointed) (m : Multisimplex d) :
    Multisimplex.globularLocalizers S d (reprMap (Prod.mkHom (𝟙 c)
      (Multisimplex.toGlobularize m).op :
        ((c, op (Multisimplex.globularize m)) : (S.StCartᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ) ⟶
          (c, op m))) :=
  reprMap_mem_globularLocalizers _ c m

/-- `S_glob` holds no further maps: each member is one of these maps of representables, for some
object `c` of `StCart × Γ` and some `m`. -/
theorem exists_eq_reprMap_of_mem_globularLocalizers (S : Manifold.StructuredSite) {d : ℕ}
    {X Y : (S.StCartᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ ⥤ SSet.{0}} (f : X ⟶ Y)
    (hf : Multisimplex.globularLocalizers S d f) :
    ∃ (c : S.StCartᵒᵖ × FinPointed) (m : Multisimplex d),
      Arrow.mk f = Arrow.mk (reprMap (Prod.mkHom (𝟙 c) (Multisimplex.toGlobularize m).op :
        ((c, op (Multisimplex.globularize m)) : (S.StCartᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ) ⟶
          (c, op m))) := by
  obtain ⟨⟨c, ⟨⟨_, _, _⟩, ⟨m⟩⟩⟩⟩ := hf
  refine ⟨c, m, ?_⟩
  erw [externalProduct_globularMap_eq]
  rfl

/-- For `d = 1` every member of `S_glob` is an isomorphism. -/
theorem globularLocalizers_one_le_isomorphisms (S : Manifold.StructuredSite) :
    Multisimplex.globularLocalizers S 1 ≤ MorphismProperty.isomorphisms _ :=
  globularLocalizers_le_isomorphisms _

/-- Example: over the site of the manifolds themselves, with the point as structured cartesian
space, `S_glob` has for `d = 2` a member that is no isomorphism, namely the collapse of the
second direction over a degenerate first one. -/
theorem exists_mem_globularLocalizers_manifolds_not_isIso :
    ∃ (X Y : (Manifold.StructuredSite.manifolds.StCartᵒᵖ × FinPointed) × (Multisimplex 2)ᵒᵖ ⥤
      SSet.{0}) (f : X ⟶ Y),
      Multisimplex.globularLocalizers Manifold.StructuredSite.manifolds 2 f ∧ ¬ IsIso f := by
  let c : Manifold.StructuredSite.manifolds.StCartᵒᵖ × FinPointed :=
    (op ⟨SmallSmoothManifoldCat.Sanity.point,
      ⟨0, StructuredManifoldSite.Sanity.point_isDiffeomorphicEuclidean_zero⟩⟩, FinPointed.of 1)
  refine ⟨_, _, _, reprMap_mem_globularLocalizers_stCart _ c (bi 0 1), fun h => ?_⟩
  have h1 := (isIso_whiskerRight_coyoneda_map_const_iff _).1 h
  rw [isIso_op_iff] at h1
  have h2 := ((isIso_prod_iff _ _).1 h1).2
  rw [isIso_op_iff] at h2
  exact not_isIso_globularMap_zero_one
    ((isIso_globularMap_iff _).2 ((isIso_toGlobularize_iff _).1 h2))

/-- `S_glob` consists of globular weak equivalences. -/
theorem globularLocalizers_le_globularWeakEquivalences (d : ℕ) :
    Multisimplex.globularGenerators (CartesianSpaceᵒᵖ × FinPointed) d ≤
      SmoothMultisimplicialPresheaf.globularWeakEquivalences d :=
  (show _ ≤ SmoothMultisimplicialPresheaf.globularLocalizingSet d from le_sup_right).trans
    (le_localWeakEquivalences _)

/-- The globular structure localises the uple one: uple weak equivalences are globular. -/
theorem upleWeakEquivalences_le_globularWeakEquivalences (d : ℕ) :
    SmoothMultisimplicialPresheaf.upleWeakEquivalences (Fin d) ≤
      SmoothMultisimplicialPresheaf.globularWeakEquivalences d :=
  localWeakEquivalences_mono le_sup_left

/-- Globular fibrations are uple fibrations (fewer fibrations after localising). -/
theorem globularFibrations_le_upleFibrations (d : ℕ) :
    SmoothMultisimplicialPresheaf.globularFibrations d ≤
      SmoothMultisimplicialPresheaf.upleFibrations (Fin d) :=
  fun _ _ _ hp _ _ i hi => hp i ⟨hi.1, upleWeakEquivalences_le_globularWeakEquivalences d i hi.2⟩

/-- Test (`d = 2`): for a local `Z`, the degeneracy `Z(c, ([0], [0])) → Z(c, ([0], [b]))`
induced by `ψ_{([0],[b])}` is a weak equivalence (vertical morphisms become invertible). -/
theorem globular_local_degeneracy_weq (Z : SmoothMultisimplicialPresheaf (Fin 2))
    (hZ : SimplicialPresheaf.IsLocal (SmoothMultisimplicialPresheaf.globularLocalizingSet 2) Z)
    (c : CartesianSpaceᵒᵖ × FinPointed) (b : ℕ) :
    SSet.weakEquivalences
      (Z.map ((𝟙 c, (Multisimplex.toGlobularize (bi 0 b)).op) :
        (c, op (Multisimplex.globularize (bi 0 b))) ⟶ (c, op (bi 0 b)))) :=
  weakEquivalences_map_of_precomp _ Z
    (hZ.2 _ (Or.inr (reprMap_mem_globularLocalizers _ c (bi 0 b))))

/-- Degenerate case `d = 1`: `S_glob` consists of isomorphisms, so `C∞Cat⊗_{∞,1}` and
`C∞Cat⊗,uple_{∞,1}` have the same weak equivalences. -/
theorem globularWeakEquivalences_fin_one :
    SmoothMultisimplicialPresheaf.globularWeakEquivalences 1 =
      SmoothMultisimplicialPresheaf.upleWeakEquivalences (Fin 1) :=
  localWeakEquivalences_sup_of_le_isomorphisms (globularLocalizers_le_isomorphisms _)

/-- Non-smooth `S_glob` consists of weak equivalences of `Cat⊗_{∞,d}`. -/
theorem nonSmooth_globularLocalizers_le (d : ℕ) :
    Multisimplex.globularGenerators FinPointed d ≤
      GammaMultisimplicialPresheaf.globularWeakEquivalences d :=
  (show _ ≤ GammaMultisimplicialPresheaf.upleLocalizingSet (Fin d) ⊔
      Multisimplex.globularGenerators FinPointed d from le_sup_right).trans
    (le_localWeakEquivalences _)

/-- Weak equivalences of `Cat⊗,uple_{∞,d}` are weak equivalences of `Cat⊗_{∞,d}`. -/
theorem nonSmooth_uple_le_globular (d : ℕ) :
    GammaMultisimplicialPresheaf.upleWeakEquivalences (Fin d) ≤
      GammaMultisimplicialPresheaf.globularWeakEquivalences d :=
  localWeakEquivalences_mono le_sup_left

/-- Segal's Γ-maps `Y_n ⊠ t_{κ,ℓ}`, `Y_n ⊠ τ` are weak equivalences of `Cat⊗,uple_{∞,d}`. -/
theorem nonSmooth_gammaLocalizers_le (ι : Type) :
    MorphismProperty.externalProducts (J := FinPointed × (ι → SimplexCategory)ᵒᵖ)
      (Prod.snd _ _) (Prod.fst _ _) discreteCorepr GammaObject.localizingMaps ≤
      GammaMultisimplicialPresheaf.upleWeakEquivalences ι :=
  (show _ ≤ GammaMultisimplicialPresheaf.upleLocalizingSet ι from le_sup_right).trans
    (le_localWeakEquivalences _)

/-- Degenerate case `d = 1`: `Cat⊗_{∞,1}` and `Cat⊗,uple_{∞,1}` have the same weak
equivalences. -/
theorem nonSmooth_globularWeakEquivalences_fin_one :
    GammaMultisimplicialPresheaf.globularWeakEquivalences 1 =
      GammaMultisimplicialPresheaf.upleWeakEquivalences (Fin 1) :=
  localWeakEquivalences_sup_of_le_isomorphisms (globularLocalizers_le_isomorphisms _)

/-- Positive: Rezk's maps in the `k`th direction, `Y_c ⊠ φ_{a,b}` and `Y_c ⊠ (N(J) → Y_[0])`, are
weak equivalences of `Cat⊗,uple_{∞,d}`. -/
theorem nonSmooth_rezkLocalizers_le (ι : Type) (k : ι) :
    MorphismProperty.externalProducts
        ((𝟭 FinPointed).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
        (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)
        discreteCorepr SimplicialPresheaf.rezkLocalizingMaps ≤
      GammaMultisimplicialPresheaf.upleWeakEquivalences ι :=
  (show _ ≤ GammaMultisimplicialPresheaf.upleLocalizingSet ι from
    (le_iSup (fun k : ι => MorphismProperty.externalProducts
      ((𝟭 FinPointed).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
      (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)
      discreteCorepr SimplicialPresheaf.rezkLocalizingMaps) k).trans le_sup_left).trans
    (le_localWeakEquivalences _)

/-- Positive: Segal's Γ-maps `Y_n ⊠ t_{κ,ℓ}`, `Y_n ⊠ τ` are weak equivalences of `Cat⊗_{∞,d}`. -/
theorem nonSmooth_gammaLocalizers_le_globular (d : ℕ) :
    MorphismProperty.externalProducts (J := FinPointed × (Multisimplex d)ᵒᵖ)
      (Prod.snd _ _) (Prod.fst _ _) discreteCorepr GammaObject.localizingMaps ≤
      GammaMultisimplicialPresheaf.globularWeakEquivalences d :=
  (nonSmooth_gammaLocalizers_le (Fin d)).trans (nonSmooth_uple_le_globular d)

/-- At `ι = Fin d` the carrier is `PSh_Δ(Γ × Δ^{×d})`: simplicial presheaves on `Γ` times the
multisimplex category. -/
theorem gammaMultisimplicialPresheaf_fin (d : ℕ) :
    GammaMultisimplicialPresheaf (Fin d) = (FinPointed × (Multisimplex d)ᵒᵖ ⥤ SSet.{0}) :=
  rfl

/-- Example: the Γ-set of subsets `⟨k⟩ ↦ 𝒫{1, …, k}` (the Γ-set of the commutative monoid of
truth values under `or`), constant in the simplicial directions and levelwise discrete, as an
object of `PSh_Δ(Γ × Δ^ι)`. -/
def subsetGammaMultisimplicial (ι : Type) : GammaMultisimplicialPresheaf ι :=
  (Prod.fst FinPointed (ι → SimplexCategory)ᵒᵖ ⋙ DiscretePresheaf.subsetGamma) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- Value: at `(⟨k⟩, m)` the example is the discrete simplicial set on `𝒫{1, …, k}`. -/
theorem subsetGammaMultisimplicial_obj (ι : Type) (k : ℕ) (m : (ι → SimplexCategory)ᵒᵖ) :
    (subsetGammaMultisimplicial ι).obj (FinPointed.of k, m) =
      (Functor.const SimplexCategoryᵒᵖ).obj (Set (Fin k)) :=
  rfl

/-- Value (variance in `Γ`): an object of `PSh_Δ(Γ × Δ^ι)` is covariant in the finite pointed
set; in the example the fold map `⟨2⟩ → ⟨1⟩` acts by direct image, and sends either singleton
to the whole of `{1}`. -/
theorem subsetGammaMultisimplicial_map_fold (ι : Type) (m : (ι → SimplexCategory)ᵒᵖ)
    (n : SimplexCategoryᵒᵖ) (i : Fin 2) :
    (((subsetGammaMultisimplicial ι).map
      ((FinPointed.fold 2, 𝟙 m) : ((FinPointed.of 2, m) : FinPointed × (ι → SimplexCategory)ᵒᵖ) ⟶
        (FinPointed.of 1, m))).app n) ({i} : Set (Fin 2)) = (Set.univ : Set (Fin 1)) :=
  DiscretePresheaf.subsetPush_fold_singleton i

/-- Value (variance in `Δ^ι`): an object of `PSh_Δ(Γ × Δ^ι)` is contravariant in the
multisimplex; the simplices of the representable of `(⟨k⟩, m)` at `(⟨l⟩, m')` are the pairs of a
pointed map `⟨k⟩ → ⟨l⟩` and a map of multisimplices `m' → m`. -/
theorem gammaMultisimplicialPresheaf_representable (ι : Type) (k l : ℕ)
    (m m' : ι → SimplexCategory) (n : SimplexCategoryᵒᵖ) :
    (((discreteCorepr ((FinPointed.of k, op m) : FinPointed × (ι → SimplexCategory)ᵒᵖ) :
        GammaMultisimplicialPresheaf ι).obj (FinPointed.of l, op m')).obj n) =
      ((FinPointed.of k ⟶ FinPointed.of l) × (op m ⟶ op m')) :=
  rfl

/-- Example: the Γ-set of subsets is a fibrant local object of `Cat⊗,uple_{∞,d}`, for every index
set of directions: it is local for Segal's Γ-maps (a subset of a disjoint union is a pair of
subsets) and, being constant in the simplicial directions, for Rezk's maps in each direction. -/
theorem isLocal_subsetGammaMultisimplicial (ι : Type) :
    SimplicialPresheaf.IsLocal (GammaMultisimplicialPresheaf.upleLocalizingSet ι)
      (subsetGammaMultisimplicial ι) := by
  refine ⟨DiscretePresheaf.injectiveFibrations_disc _, ?_⟩
  rintro A B s (hs | hs)
  · obtain ⟨k, hk⟩ := (MorphismProperty.iSup_iff _ _).1 hs
    exact DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_of_rezkProducts k
      DiscretePresheaf.subsetGamma s hk
  · exact DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_of_gammaProducts
      DiscretePresheaf.subsetGamma DiscretePresheaf.bijective_subsetGamma_collapse
      DiscretePresheaf.nonempty_unique_subsetGamma_zero s hs

/-- Example: the Γ-set of subsets is a fibrant local object of `Cat⊗_{∞,d}`: being constant in
the simplicial directions, it is also local for the globular maps `Y_c ⊠ ψ_m`. -/
theorem isLocal_globular_subsetGammaMultisimplicial (d : ℕ) :
    SimplicialPresheaf.IsLocal (GammaMultisimplicialPresheaf.upleLocalizingSet (Fin d) ⊔
      Multisimplex.globularGenerators FinPointed d) (subsetGammaMultisimplicial (Fin d)) := by
  refine ⟨DiscretePresheaf.injectiveFibrations_disc _, ?_⟩
  rintro A B s (hs | ⟨⟨c, ⟨⟨_, _, _⟩, ⟨m⟩⟩⟩⟩)
  · exact (isLocal_subsetGammaMultisimplicial (Fin d)).2 s hs
  · erw [externalProduct_globularMap_eq FinPointed c m]
    refine (DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_coyoneda_iff _ _).2 ?_
    change Function.Bijective (DiscretePresheaf.subsetGamma.map (𝟙 c))
    rw [DiscretePresheaf.subsetGamma.map_id]
    exact Function.bijective_id

/-- Non-example: the map of representables `Y_(⟨1⟩, m) → Y_(⟨2⟩, m)` of the fold map
`⟨2⟩ → ⟨1⟩` is not a weak equivalence of `Cat⊗,uple_{∞,d}`: the multiplication of the local
object of subsets is not a bijection. -/
theorem not_upleWeakEquivalences_reprMap_fold (ι : Type) (m : (ι → SimplexCategory)ᵒᵖ) :
    ¬ GammaMultisimplicialPresheaf.upleWeakEquivalences ι
      (reprMap ((FinPointed.fold 2, 𝟙 m) :
        ((FinPointed.of 2, m) : FinPointed × (ι → SimplexCategory)ᵒᵖ) ⟶ (FinPointed.of 1, m))) :=
  fun h => DiscretePresheaf.not_injective_subsetGamma_map_fold
    ((DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_coyoneda_iff _ _).1
      (h _ (isLocal_subsetGammaMultisimplicial ι))).1

/-- Non-example: the same map `Y_(⟨1⟩, m) → Y_(⟨2⟩, m)` is not a weak equivalence of
`Cat⊗_{∞,d}` either. -/
theorem not_globularWeakEquivalences_reprMap_fold (d : ℕ) (m : (Multisimplex d)ᵒᵖ) :
    ¬ GammaMultisimplicialPresheaf.globularWeakEquivalences d
      (reprMap ((FinPointed.fold 2, 𝟙 m) :
        ((FinPointed.of 2, m) : FinPointed × (Multisimplex d)ᵒᵖ) ⟶ (FinPointed.of 1, m))) :=
  fun h => DiscretePresheaf.not_injective_subsetGamma_map_fold
    ((DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_coyoneda_iff _ _).1
      (h _ (isLocal_globular_subsetGammaMultisimplicial d))).1

/-- Non-example: the map `∅ → Y_(⟨1⟩, m)` is not a weak equivalence of `Cat⊗,uple_{∞,d}` (only
`τ ⊠ Y_m : ∅ → Y_(⟨0⟩, m)` is localised at): the local object of subsets has two elements at
`⟨1⟩`. -/
theorem not_upleWeakEquivalences_initial_to (ι : Type) (m : (ι → SimplexCategory)ᵒᵖ) :
    ¬ GammaMultisimplicialPresheaf.upleWeakEquivalences ι
      (initial.to (discreteCorepr ((FinPointed.of 1, m) : FinPointed × (ι → SimplexCategory)ᵒᵖ))) :=
  fun h => DiscretePresheaf.not_injective_initial_to_comp_repr
    ((FinPointed.of 1, m) : FinPointed × (ι → SimplexCategory)ᵒᵖ)
    (Prod.fst FinPointed (ι → SimplexCategory)ᵒᵖ ⋙ DiscretePresheaf.subsetGamma)
    (z := (∅ : Set (Fin 1))) (z' := Set.univ) (fun e => (Set.ext_iff.1 e 0).2 trivial)
    ((DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_iff _ _).1
      (h _ (isLocal_subsetGammaMultisimplicial ι))).1

/-- Non-example: the constant presheaf at a two-element set is not a local object of
`Cat⊗,uple_{∞,d}`: its value at `⟨0⟩` is not a point, so `τ ⊠ Y_m` is not inverted. -/
theorem not_isLocal_const_bool (ι : Type) :
    ¬ SimplicialPresheaf.IsLocal (GammaMultisimplicialPresheaf.upleLocalizingSet ι)
      ((Functor.const (FinPointed × (ι → SimplexCategory)ᵒᵖ)).obj Bool ⋙
        Functor.const SimplexCategoryᵒᵖ) := by
  intro h
  refine DiscretePresheaf.not_weakEquivalences_mappingSpacePrecomp_of_isEmpty _ ?_
    (j₀ := (FinPointed.of 0, op fun _ => ⦋0⦌)) (𝟙 _, 𝟙 _) Bool.false_ne_true
    (h.2 _ (Or.inr (MorphismProperty.ofHoms.mk
      (⟨op fun _ => ⦋0⦌, ⟨Arrow.mk (initial.to (GammaObject.representable.obj
        (op (FinPointed.of 0)))), Or.inr (MorphismProperty.ofHoms.mk ())⟩⟩ :
        (ι → SimplexCategory)ᵒᵖ × {f : Arrow (GammaObject SSet.{0}) //
          GammaObject.localizingMaps f.hom}))))
  rintro ⟨x, y⟩ n
  exact ⟨fun p => (DiscretePresheaf.isEmpty_initial_obj x n).elim (_root_.Prod.snd p)⟩

section Theta

open SmoothMultisimplicialPresheaf

variable {d : ℕ} {S : Type} [SmallCategory S] {K : Precoverage S}

/-- For `S` the cartesian spaces with their good open covers, the maps localised at are those of
the smooth globular structure. -/
theorem globularLocalizingSet_cartesianSpace (d : ℕ) :
    MultisimplicialPresheaf.globularLocalizingSet CartesianSpace.goodOpenCover d =
      SmoothMultisimplicialPresheaf.globularLocalizingSet d :=
  rfl

/-- For the structured cartesian spaces of a site of structured manifolds, the maps localised at
are `S_Δ`, `S_Γ`, `S_StCart` and `S_glob` together. -/
theorem globularLocalizingSet_stCart (T : Manifold.StructuredSite) (d : ℕ) :
    MultisimplicialPresheaf.globularLocalizingSet T.goodOpenCovers d =
      (T.generatingSets d).1 ⊔ (T.generatingSets d).2.1 ⊔ (T.generatingSets d).2.2 ⊔
        Multisimplex.globularLocalizers T d :=
  rfl

/-- `g̃^* ⊣ g̃_*`: restriction along `g̃` is left adjoint to `thetaPushforward`. -/
theorem thetaRestrict_adjunction :
    Nonempty ((Functor.whiskeringLeft _ _ SSet.{0}).obj (thetaComparison (d := d) (S := S)) ⊣
      thetaPushforward (d := d) (S := S)) :=
  ⟨Functor.ranAdjunction (L := thetaComparison (d := d) (S := S)) (H := SSet.{0})⟩

/-- `g̃` is the identity on `S × Γ`. -/
theorem thetaComparison_obj_fst (x : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ) :
    (thetaComparison.obj x).1 = x.1 :=
  rfl

/-- `g̃` is the identity on the morphisms of `S × Γ`. -/
theorem thetaComparison_map_fst
    {x y : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ} (f : x ⟶ y) :
    (thetaComparison.map f).1 = f.1 :=
  rfl

/-- At `d = 1` the comparison `g̃` is `[m] ↦ [m](c₀)` on the simplicial coordinate. -/
theorem thetaComparison_obj_one (c : Sᵒᵖ × FinPointed) (m : Multisimplex 1) :
    thetaComparison.obj (c, op m) = (c, op ((Theta.horizontal 0).obj (m 0))) :=
  rfl

/-- At `d = 2` the first coordinate is the outer one: `g(m)` has outer simplex `m 0`, and each of
its fibres has simplex `m 1`. -/
theorem thetaComparison_two (c : Sᵒᵖ × FinPointed) (m : Multisimplex 2) :
    (thetaComparison.obj (c, op m)).2.unop.unop.base = op (m 0) ∧
      ∀ j, ((thetaComparison.obj (c, op m)).2.unop.unop.fiber j).base = op (m 1) :=
  ⟨rfl, fun _ => rfl⟩

/-- The comparison is not constant on maps: at `d = 1` the two faces `[0] → [1]` stay distinct. -/
theorem thetaComparison_map_δ_ne (c : Sᵒᵖ × FinPointed) :
    thetaComparison.map (Prod.mkHom (𝟙 c) (Quiver.Hom.op (fun _ => SimplexCategory.δ 0 :
        (fun _ => ⦋0⦌ : Multisimplex 1) ⟶ fun _ => ⦋1⦌))) ≠
      thetaComparison.map (Prod.mkHom (𝟙 c) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
        (fun _ => ⦋0⦌ : Multisimplex 1) ⟶ fun _ => ⦋1⦌))) := fun h => by
  have h' : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.δ 1 :=
    Quiver.Hom.op_inj (congrArg (fun φ => φ.2.unop.unop.base) h)
  exact absurd h' (by decide)

/-- The recursion `g([m₁], …, [m_{d+1}]) = [m₁](g([m₂], …), …, g([m₂], …))`: the outer simplex is
the first one, and every label is the value of `g` at the others. -/
theorem thetaComparison_succ (c : Sᵒᵖ × FinPointed) (m : Multisimplex (d + 1)) :
    (thetaComparison.obj (c, op m)).2.unop.unop.base = op (m 0) ∧
      ∀ j, (thetaComparison.obj (c, op m)).2.unop.unop.fiber j =
        (thetaComparison.obj (c, op fun i : Fin d => m i.succ)).2.unop.unop :=
  ⟨rfl, fun _ => rfl⟩

/-- On a map `f` of multisimplices, `g(f)` is `f₁` on the outer simplices, and the value of `g` at
the other components between any two labels. -/
theorem thetaComparison_map_succ (c : Sᵒᵖ × FinPointed) {m m' : Multisimplex (d + 1)}
    (f : m ⟶ m') :
    (thetaComparison.map (Prod.mkHom (𝟙 c) f.op)).2.unop.unop.base = (f 0).op ∧
      ∀ i j h, (thetaComparison.map (Prod.mkHom (𝟙 c) f.op)).2.unop.unop.fiber i j h =
        (thetaComparison.map (Prod.mkHom (𝟙 c) (Quiver.Hom.op (fun i => f i.succ :
          (fun i => m i.succ : Multisimplex d) ⟶ fun i => m' i.succ)))).2.unop.unop :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-- At `d = 1` the comparison `g̃` is an equivalence, `Θ₁` being `Δ`. -/
theorem isEquivalence_thetaComparison_one :
    (thetaComparison (d := 1) (S := S)).IsEquivalence :=
  inferInstanceAs (SmoothGammaPresheaf.reshape (Theta.fromMultisimplex 1).op).IsEquivalence

/-- At `d = 2` the comparison `g̃` is not faithful: it sends the two vertices `([0], [0]) → ([0],
[1])` to the same map, as an object of `Θ₂` with outer simplex `[0]` has no labels. -/
theorem not_faithful_thetaComparison_two [Nonempty S] :
    ¬ (thetaComparison (d := 2) (S := S)).Faithful := by
  intro h
  let c : Sᵒᵖ × FinPointed := (op (Classical.arbitrary S), FinPointed.of 0)
  let v (k : Fin 2) : bi 0 0 ⟶ bi 0 1 := fun i => SimplexCategory.const _ _
    ⟨min k.val ((bi 0 1 i).len), by omega⟩
  have e : Prod.mkHom (𝟙 c) (v 0).op = Prod.mkHom (𝟙 c) (v 1).op :=
    h.map_injective (_root_.Prod.ext rfl (Quiver.Hom.unop_inj (Quiver.Hom.unop_inj
      (Wreath.Hom.ext' (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
        fun ⟨j, hj⟩ _ _ _ => by
          rcases j with _ | ⟨g, hg⟩
          exacts [(hj rfl).elim, absurd (Fintype.card_le_of_surjective (β := Fin 2) _ hg)
            (fun h => by
              rw [Fintype.card_fin, Fintype.card_fin] at h
              exact Nat.not_succ_le_self 1 h)]))))
  exact Nat.zero_ne_one (congrArg (fun f => ((f.2.unop 1).toOrderHom 0).val) e)

/-- On `Cart × Γ × Δ^ι` the Day convolution over shapes is that of smooth multisimplicial
presheaves. -/
theorem dayTensor_multisimplex (ι : Type) :
    SmoothGammaPresheaf.dayTensor (ι → SimplexCategory)ᵒᵖ =
      SmoothMultisimplicialPresheaf.dayTensor ι :=
  rfl

/-- On `Cart × Γ × Δ^ι` the internal hom is that of smooth multisimplicial presheaves. -/
theorem internalHom_multisimplex (ι : Type) :
    SmoothGammaPresheaf.internalHom (ι → SimplexCategory)ᵒᵖ =
      SmoothMultisimplicialPresheaf.internalHom ι :=
  rfl

/-- `Hom_Θ(B, -)` is right adjoint to the Day convolution with `B` on `S × Γ × Θ_d`. -/
theorem internalHom_adjunction
    (B : (Sᵒᵖ × FinPointed) × (Theta d)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty ((SmoothGammaPresheaf.dayTensor (Theta d)ᵒᵖ).obj B ⊣
      (SmoothGammaPresheaf.internalHom (Theta d)ᵒᵖ).obj (op B)) :=
  ⟨SmoothGammaPresheaf.dayAdjunction B⟩

/-- The Day convolution of representables: for `T` terminal in `S` and `O` terminal in `Θ_d`, the
product `Y(T, i, O) ⊗ Y(U, j, θ)` is `Y(U, i ∧ j, θ)`. -/
theorem nonempty_dayTensor_representable_iso {T : S} (hT : IsTerminal T) {O : Theta d}
    (hO : IsTerminal O) (i j : FinPointed) (U : S) (θ : Theta d) :
    Nonempty (((SmoothGammaPresheaf.dayTensor (Theta d)ᵒᵖ).obj
      (discreteCorepr ((op T, i), op O))).obj (discreteCorepr ((op U, j), op θ)) ≅
        discreteCorepr ((op U, FinPointed.smash.obj (i, j)), op θ)) :=
  ⟨SmoothGammaPresheaf.dayTensorReprIso (initialOpOfTerminal hT) i (initialOpOfTerminal hO) _⟩

/-- The internal hom out of a representable: for `T` terminal in `S` and `O` terminal in `Θ_d`, its
value at `(U, j, θ)`, out of `Y(T, i, O)` and into `Z`, is `Z(U, i ∧ j, θ)`. -/
theorem nonempty_internalHom_representable_iso {T : S} (hT : IsTerminal T) {O : Theta d}
    (hO : IsTerminal O) (i j : FinPointed) (U : S) (θ : Theta d)
    (Z : (Sᵒᵖ × FinPointed) × (Theta d)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty ((((SmoothGammaPresheaf.internalHom (Theta d)ᵒᵖ).obj
      (op (discreteCorepr ((op T, i), op O)))).obj Z).obj ((op U, j), op θ) ≅
        Z.obj ((op U, FinPointed.smash.obj (i, j)), op θ)) :=
  ⟨(SmoothGammaPresheaf.internalHomReprIso (initialOpOfTerminal hT) i
    (initialOpOfTerminal hO) Z).app _⟩

/-- `⊗_glob` sees its arguments only through their fibrant replacements. -/
theorem globularProduct_congr (R : GlobularFibrantReplacement K d)
    {Y Y' Z Z' : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (hY : R.obj.obj Y = R.obj.obj Y')
    (hZ : R.obj.obj Z = R.obj.obj Z') :
    globularProduct R Y Z = globularProduct R Y' Z' := by
  unfold globularProduct
  rw [hY, hZ]

/-- `Fun⊗(Y, Z)` is a hom object from `Y` to `Z`: a map `g̃_* RY ⊗ B → g̃_* RZ` induces
`g̃^* B → Fun⊗(Y, Z)`. -/
theorem globularFunctorObject_of_hom (R : GlobularFibrantReplacement K d)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (B : (Sᵒᵖ × FinPointed) × (Theta d)ᵒᵖ ⥤ SSet.{0})
    (φ : ((SmoothGammaPresheaf.dayTensor (Theta d)ᵒᵖ).obj
      (thetaPushforward.obj (R.obj.obj Y))).obj B ⟶ thetaPushforward.obj (R.obj.obj Z)) :
    Nonempty (thetaComparison ⋙ B ⟶ globularFunctorObject R Y Z) :=
  ⟨Functor.whiskerLeft _ ((SmoothGammaPresheaf.dayAdjunction _).homEquiv _ _ φ)⟩

/-- A map `B → g̃_* RY ⊗ g̃_* RZ` restricts to a map into the globular product, the restriction of
the Day convolution. -/
theorem globularProduct_of_hom (R : GlobularFibrantReplacement K d)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (B : (Sᵒᵖ × FinPointed) × (Theta d)ᵒᵖ ⥤ SSet.{0})
    (φ : B ⟶ ((SmoothGammaPresheaf.dayTensor (Theta d)ᵒᵖ).obj
      (thetaPushforward.obj (R.obj.obj Y))).obj (thetaPushforward.obj (R.obj.obj Z))) :
    Nonempty (thetaComparison ⋙ B ⟶ globularProduct R Y Z) :=
  ⟨Functor.whiskerLeft _ φ⟩

/-- At `d = 1`, where `g̃` is an equivalence, the globular product is the Day convolution of the
fibrant replacements. -/
theorem nonempty_globularProduct_one_iso (R : GlobularFibrantReplacement K 1)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty (globularProduct R Y Z ≅
      ((SmoothGammaPresheaf.dayTensor _).obj (R.obj.obj Y)).obj (R.obj.obj Z)) :=
  ⟨globularProductOneIso R Y Z⟩

/-- At `d = 1` the globular functor object is the internal hom of the fibrant replacements. -/
theorem nonempty_globularFunctorObject_one_iso (R : GlobularFibrantReplacement K 1)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty (globularFunctorObject R Y Z ≅
      ((SmoothGammaPresheaf.internalHom _).obj (op (R.obj.obj Y))).obj (R.obj.obj Z)) :=
  ⟨globularFunctorObjectOneIso R Y Z⟩

/-- Example: `Fun⊗(Y, ∗)` has a global point, from `∗ → R∗` through the two adjunctions. -/
theorem nonempty_point_globularFunctorObject_terminal (R : GlobularFibrantReplacement K d)
    (Y : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty ((Functor.const _).obj Δ[0] ⟶ globularFunctorObject R Y (⊤_ _)) :=
  ⟨Functor.whiskerLeft thetaComparison
    ((SmoothGammaPresheaf.dayAdjunction (thetaPushforward.obj (R.obj.obj Y))).homEquiv
      ((Functor.const _).obj Δ[0]) _ ((thetaComparison.ranAdjunction _).homEquiv
        (((SmoothGammaPresheaf.dayTensor (Theta d)ᵒᵖ).obj
          (thetaPushforward.obj (R.obj.obj Y))).obj ((Functor.const _).obj Δ[0])) _
          (terminal.from _ ≫ R.unit.app (⊤_ _))))⟩

end Theta

/-- `C×(U, ⟨k⟩) = (RC)(U, ⟨k⟩, [0], …, [0])`: evaluation at `[0]` in every direction. -/
theorem core_obj {d : ℕ} (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)
    (C : SmoothMultisimplicialPresheaf (Fin d)) (c : CartesianSpaceᵒᵖ × FinPointed) :
    (SmoothMultisimplicialPresheaf.core R C).obj c = (R.obj.obj C).obj (c, op fun _ => ⦋0⦌) :=
  rfl

/-- The core is derived: it sees `C` only through its fibrant replacement. -/
theorem core_congr {d : ℕ} (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)
    {C C' : SmoothMultisimplicialPresheaf (Fin d)} (h : R.obj.obj C = R.obj.obj C') :
    SmoothMultisimplicialPresheaf.core R C = SmoothMultisimplicialPresheaf.core R C' := by
  unfold SmoothMultisimplicialPresheaf.core
  rw [h]

/-- Degenerate case `d = 0`: the core is `RC` itself, `C×(c) = (RC)(c, x)` for the unique
`x ∈ Δ^{×0}`. -/
theorem core_obj_zero (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover 0)
    (C : SmoothMultisimplicialPresheaf (Fin 0)) (c : CartesianSpaceᵒᵖ × FinPointed)
    (x : (Multisimplex 0)ᵒᵖ) :
    (SmoothMultisimplicialPresheaf.core R C).obj c = (R.obj.obj C).obj (c, x) := by
  obtain ⟨x⟩ := x
  obtain rfl : x = fun _ => ⦋0⦌ := funext fun i => i.elim0
  rfl

/-- The unit of `R` at `([0], …, [0])` is a monomorphism `C(c, [0], …, [0]) ⟶ C×(c)`
(from `R.trivialCofibration`). -/
theorem mono_unit_core {d : ℕ} (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)
    (C : SmoothMultisimplicialPresheaf (Fin d)) (c : CartesianSpaceᵒᵖ × FinPointed) :
    Mono (show C.obj (c, op fun _ => ⦋0⦌) ⟶ (SmoothMultisimplicialPresheaf.core R C).obj c from
      (R.unit.app C).app (c, op fun _ => ⦋0⦌)) :=
  (R.trivialCofibration C).1 _

section Nerve

variable (C : Type) [SmallCategory C] [SimplicialCategory C]

/-- The vertical degeneracy `([0], [b]) → ([0], [0])`. -/
def vdeg (b : ℕ) : bi 0 b ⟶ fun _ => ⦋0⦌ := fun _ => SimplexCategory.const _ _ 0

/-- Test (`d = 2`, globularity): `N(C)_{(0,0)} → N(C)_{(0,b)}` is a bijection; the objects do
not vary in the simplicial direction. -/
theorem levelwiseNerve_vertical_bijective (b : ℕ) :
    Function.Bijective (ConcreteCategory.hom
      (((SimplicialCategory.levelwiseNerve C).map (vdeg b).op).app (op ⦋0⦌))) := by
  constructor
  · intro x y h
    exact ComposableArrows.ext₀
      (congrArg (fun F : ComposableArrows (SimplicialCategory.Level C b) 0 => F.obj 0) h)
  · intro y
    exact ⟨ComposableArrows.mk₀ (C := SimplicialCategory.Level C 0) (y.obj 0),
      ComposableArrows.ext₀ rfl⟩

/-- Degenerate case: the nerve of the empty simplicial category is empty in every degree. -/
theorem levelwiseNerve_isEmpty [IsEmpty C] (m : (Multisimplex 2)ᵒᵖ) (k : SimplexCategoryᵒᵖ) :
    IsEmpty (((SimplicialCategory.levelwiseNerve C).obj m).obj k) :=
  ⟨fun F => isEmptyElim (α := C)
    ((show ComposableArrows (SimplicialCategory.Level C (m.unop 1).len) (m.unop 0).len
      from F).obj 0 : C)⟩

/-- The levelwise nerve preserves identities: `N(id_C) = id_{N C}`. -/
theorem levelwiseNerveMap_id :
    SimplicialCategory.levelwiseNerveMap (EnrichedFunctor.id SSet.{0} C) =
      𝟙 (SimplicialCategory.levelwiseNerve C) :=
  rfl

/-- The levelwise nerve preserves composition: `N(G ∘ F) = N G ∘ N F`. -/
theorem levelwiseNerveMap_comp {D E : Type} [SmallCategory D] [SimplicialCategory D]
    [SmallCategory E] [SimplicialCategory E] (F : EnrichedFunctor SSet.{0} C D)
    (G : EnrichedFunctor SSet.{0} D E) :
    SimplicialCategory.levelwiseNerveMap (F.comp SSet G) =
      SimplicialCategory.levelwiseNerveMap F ≫ SimplicialCategory.levelwiseNerveMap G :=
  rfl

end Nerve

/-- Degenerate case `k = 0`: `kMorphisms C U 0 m` is `C` at `(U, ⟨1⟩)` in all `d` directions. -/
theorem kMorphisms_zero {d : ℕ} (C : SmoothMultisimplicialPresheaf (Fin d))
    (U : CartesianSpace) (m : {i | ((i : Fin d) : ℕ) < 0} → SimplexCategory)
    (n : ↥{i | ((i : Fin d) : ℕ) < 0}ᶜ → SimplexCategory) :
    (SmoothMultisimplicialPresheaf.kMorphisms C U 0 m).obj (op n) =
      C.obj ((op U, FinPointed.of 1), op fun i => n ⟨i, Nat.not_lt_zero _⟩) := by
  show C.obj ((op U, FinPointed.of 1), op ((Multisimplex.insert _ m).obj n)) = _
  congr 3

/-- `kMorphisms C U k m` at `n` is `C(U, ⟨1⟩, m ⊔ n)`: `m` in the first `min(k, d)` directions,
`n` in the others. -/
theorem kMorphisms_obj {d : ℕ} (C : SmoothMultisimplicialPresheaf (Fin d)) (U : CartesianSpace)
    (k : ℕ) (m : {i | ((i : Fin d) : ℕ) < k} → SimplexCategory)
    (n : ↥{i | ((i : Fin d) : ℕ) < k}ᶜ → SimplexCategory) :
    (SmoothMultisimplicialPresheaf.kMorphisms C U k m).obj (op n) =
      C.obj ((op U, FinPointed.of 1),
        op fun i => if h : (i : ℕ) < k then m ⟨i, h⟩ else n ⟨i, h⟩) := by
  show C.obj ((op U, FinPointed.of 1), op ((Multisimplex.insert _ m).obj n)) = _
  congr 3
  funext i
  by_cases h : (i : ℕ) < k
  · simp [Multisimplex.insert, h]
  · simp [Multisimplex.insert, h]

section FibrantReplacement

variable {d : ℕ}

/-- Identities of simplicial presheaves are injective cofibrations (monomorphisms). -/
theorem injectiveCofibrations_id {J : Type} [SmallCategory J] (X : J ⥤ SSet.{0}) :
    SimplicialPresheaf.injectiveCofibrations J (𝟙 X) := by
  rw [SimplicialPresheaf.injectiveCofibrations, MorphismProperty.functorCategory_monomorphisms]
  exact (MorphismProperty.monomorphisms.iff _).2 inferInstance

/-- Identities are local weak equivalences (`Map(𝟙, Z)` is an isomorphism). -/
theorem localWeakEquivalences_id {J : Type} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{0})) (X : J ⥤ SSet.{0}) :
    SimplicialPresheaf.localWeakEquivalences S (𝟙 X) := by
  intro Z _
  have := isIso_mappingSpacePrecomp (𝟙 X) Z
  exact weakEquivalences_of_isIso _

/-- Conditional construction (NOT an inhabitant: it takes a hypothesis): if every object were
already globularly fibrant, the identity would be a fibrant replacement. The hypothesis is false
in general (not every simplicial presheaf is injectively fibrant); the fields `obj`, `unit`,
`trivialCofibration` are satisfiable by the identity, so `fibrant` is the whole gap. -/
def fibrantReplacementOfFibrant
    (h : ∀ Y : SmoothMultisimplicialPresheaf (Fin d),
      SmoothMultisimplicialPresheaf.globularFibrations d (terminal.from Y)) :
    SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d where
  obj := 𝟭 _
  unit := 𝟙 _
  trivialCofibration Y := ⟨injectiveCofibrations_id Y, localWeakEquivalences_id _ Y⟩
  fibrant := h

/-- Every value `RY` of a globular fibrant replacement is uple fibrant. -/
theorem fibrantReplacement_obj_upleFibrant
    (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)
    (Y : SmoothMultisimplicialPresheaf (Fin d)) :
    SmoothMultisimplicialPresheaf.upleFibrations (Fin d) (terminal.from (R.obj.obj Y)) :=
  globularFibrations_le_upleFibrations d _ (R.fibrant Y)

/-- Every globularly local `Z` sees the unit `Y → RY` as a weak equivalence
`Map(RY, Z) → Map(Y, Z)`. -/
theorem fibrantReplacement_unit_weq
    (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)
    (Y Z : SmoothMultisimplicialPresheaf (Fin d))
    (hZ : SimplicialPresheaf.IsLocal (SmoothMultisimplicialPresheaf.globularLocalizingSet d) Z) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp (R.unit.app Y) Z) :=
  (R.trivialCofibration Y).2 Z hZ

/-- An object fixed by `R` is globularly fibrant: the identity can only be a fibrant replacement
when every object is fibrant (the converse of `fibrantReplacementOfFibrant`). -/
theorem fibrant_of_obj_eq (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)
    {Y : SmoothMultisimplicialPresheaf (Fin d)} (h : R.obj.obj Y = Y) :
    SmoothMultisimplicialPresheaf.globularFibrations d (terminal.from Y) := by
  rw [← h]
  exact R.fibrant Y

end FibrantReplacement

section Gluing

open CategoryTheory.Presheaf CategoryTheory.Presheaf.CechSanity DiscretePresheaf

variable {S : Type} [SmallCategory S] {I : Type} {U : I → S} {V : S} {f : ∀ i, U i ⟶ V}
  {F : Sᵒᵖ ⥤ Type}

/-- The vertex over `W` of the Čech nerve of the family `f` given by a member `i` and a
map `g : W ⟶ U i`, as a one-entry tuple. -/
def cechPoint (f : ∀ i, U i ⟶ V) {W : S} (i : I) (g : W ⟶ U i) : Tuple f W 0 :=
  ⟨fun _ => ⟨i, g⟩, fun _ _ => rfl⟩

/-- The family of a map `φ` from the Čech nerve to a levelwise discrete presheaf: its
value at the vertex of the member `i` over `U i` itself. -/
def cechFam (φ : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ) (i : I) :
    F.obj (op (U i)) :=
  (φ.app (op (U i))).app (op ⦋0⦌) (simplex f (cechPoint f i (𝟙 (U i))))

/-- A map from the Čech nerve to a levelwise discrete presheaf sends the vertex of
`g : W ⟶ U i` to the restriction along `g` of the element of its family at `i`. -/
theorem app_simplex_cechPoint (φ : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ) {W : S}
    (i : I) (g : W ⟶ U i) :
    (φ.app (op W)).app (op ⦋0⦌) (simplex f (cechPoint f i g)) = F.map g.op (cechFam φ i) := by
  have h := congrArg (fun τ => τ.app (op ⦋0⦌) (simplex f (cechPoint f i (𝟙 (U i)))))
    (φ.naturality g.op)
  have e : ((cechNerve f).map g.op).app (op ⦋0⦌) (simplex f (cechPoint f i (𝟙 (U i)))) =
      simplex f (cechPoint f i g) := by
    rw [map_simplex]
    exact congrArg (simplex f) (Subtype.ext (funext fun _ => by simp [cechPoint]))
  rw [← e]
  exact h

/-- A map from the Čech nerve to a levelwise discrete presheaf is determined by its
family. -/
theorem cechHom_ext_of_cechFam {φ φ' : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ}
    (h : ∀ i, cechFam φ i = cechFam φ' i) : φ = φ' := by
  ext W : 2
  refine hom_ext_vertices fun y => ?_
  obtain ⟨p, rfl⟩ := (simplex_bijective f W.unop 0).2 y
  have hp : p = cechPoint f (p.1 0).1 (p.1 0).2 :=
    Subtype.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl)
  rw [hp]
  exact (app_simplex_cechPoint φ _ _).trans
    ((congrArg _ (h _)).trans (app_simplex_cechPoint φ' _ _).symm)

/-- The family of a map from the Čech nerve to a levelwise discrete presheaf agrees on
overlaps: its elements at `i` and at `j` have the same restriction along maps `g : W ⟶ U i` and
`h : W ⟶ U j` that agree over `V`. -/
theorem cechFam_agree (φ : cechNerve f ⟶ F ⋙ Functor.const SimplexCategoryᵒᵖ)
    {W : S} {i j : I} (g : W ⟶ U i) (h : W ⟶ U j) (hgh : g ≫ f i = h ≫ f j) :
    F.map g.op (cechFam φ i) = F.map h.op (cechFam φ j) := by
  have hp : ∀ k l : Fin 2, ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) k).2 ≫
      f ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) k).1 =
      ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) l).2 ≫
        f ((![⟨i, g⟩, ⟨j, h⟩] : Fin 2 → Σ i, (W ⟶ U i)) l).1 := by
    intro k l
    fin_cases k <;> fin_cases l
    · rfl
    · exact hgh
    · exact hgh.symm
    · rfl
  have h1 : ((cechNerve f).obj (op W)).δ 1 (simplex f ⟨![⟨i, g⟩, ⟨j, h⟩], hp⟩) =
      simplex f (cechPoint f i g) := by
    rw [δ_simplex]
    exact congrArg (simplex f) (Subtype.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl))
  have h0 : ((cechNerve f).obj (op W)).δ 0 (simplex f ⟨![⟨i, g⟩, ⟨j, h⟩], hp⟩) =
      simplex f (cechPoint f j h) := by
    rw [δ_simplex]
    exact congrArg (simplex f) (Subtype.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl))
  rw [← app_simplex_cechPoint φ i g, ← app_simplex_cechPoint φ j h, ← h1, ← h0]
  exact (app_map (φ.app (op W)) (SimplexCategory.δ 1).op _).trans
    (app_map (φ.app (op W)) (SimplexCategory.δ 0).op _).symm

/-- The Yoneda lemma for the levelwise discrete representable presheaf `Y_V`: its maps
to a presheaf of sets `F`, made levelwise discrete, are the elements of `F(V)`. -/
def discYonedaBase (F : Sᵒᵖ ⥤ Type) (V : S) :
    (((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶
      F ⋙ Functor.const SimplexCategoryᵒᵖ) ≃ F.obj (op V) :=
  (discHomEquiv (yoneda.obj V) F).trans yonedaEquiv

/-- The family of the composite of `i_{U,V}` with the map of an element `t ∈ F(V)`
consists of the restrictions of `t` to the members. -/
theorem cechFam_augmentation_comp
    (ψ : ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶
      F ⋙ Functor.const SimplexCategoryᵒᵖ) (i : I) :
    cechFam (cechNerveAugmentation f ≫ ψ) i = F.map (f i).op (discYonedaBase F V ψ) := by
  have h1 : ((cechNerveAugmentation f).app (op (U i))).app (op ⦋0⦌)
      (simplex f (cechPoint f i (𝟙 (U i)))) = 𝟙 (U i) ≫ f i :=
    cechNerveAugmentation_simplex f _ 0
  have h2 := NatTrans.naturality_apply (discHomEquiv (yoneda.obj V) F ψ) (f i).op (𝟙 V)
  change (ψ.app (op (U i))).app (op ⦋0⦌)
    (((cechNerveAugmentation f).app (op (U i))).app (op ⦋0⦌)
      (simplex f (cechPoint f i (𝟙 (U i))))) = _
  rw [h1, Category.id_comp]
  refine Eq.trans ?_ h2
  change _ = (ψ.app (op (U i))).app (op ⦋0⦌) (f i ≫ 𝟙 V)
  rw [Category.comp_id]

/-- Helper (gluing): if every family of elements of `F` on the members of `f` that agrees on
overlaps is the family of restrictions of exactly one element of `F(V)`, then precomposition with
the map `i_{U,V} : c_U ⟶ Y_V` from the Čech nerve is a bijection on maps into `F`, made levelwise
discrete. -/
theorem bijective_cechNerveAugmentation_comp_of_gluing
    (hF : ∀ x : ∀ i, F.obj (op (U i)),
      (∀ (W : S) (i j : I) (g : W ⟶ U i) (h : W ⟶ U j), g ≫ f i = h ≫ f j →
        F.map g.op (x i) = F.map h.op (x j)) →
      ∃! t : F.obj (op V), ∀ i, F.map (f i).op t = x i) :
    Function.Bijective (fun ψ : ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶
        F ⋙ Functor.const SimplexCategoryᵒᵖ => cechNerveAugmentation f ≫ ψ) := by
  constructor
  · intro ψ ψ' h
    have h' : cechNerveAugmentation f ≫ ψ = cechNerveAugmentation f ≫ ψ' := h
    obtain ⟨t, -, ht⟩ := hF (cechFam (cechNerveAugmentation f ≫ ψ))
      fun W i j g h hgh => cechFam_agree _ g h hgh
    apply (discYonedaBase F V).injective
    rw [ht _ fun i => (cechFam_augmentation_comp ψ i).symm,
      ht _ fun i => (cechFam_augmentation_comp ψ' i).symm.trans (by rw [h'])]
  · intro φ
    obtain ⟨t, ht, -⟩ := hF (cechFam φ) fun W i j g h hgh => cechFam_agree _ g h hgh
    refine ⟨(discYonedaBase F V).symm t, cechHom_ext_of_cechFam fun i => ?_⟩
    rw [cechFam_augmentation_comp, Equiv.apply_symm_apply, ht]

end Gluing

section SmoothLocal

open DiscretePresheaf FinPointed

/-- The presheaf on Cartesian spaces of all functions from the points of the space to a
set `T`; a smooth map acts by composition. -/
def pointFunctions (T : Type) : CartesianSpaceᵒᵖ ⥤ Type where
  obj V := V.unop.carrier → T
  map g := TypeCat.ofHom fun t w => t (g.unop w)

/-- Functions on points are glued along a good open cover: a family of functions on the
members that agrees on overlaps is the family of restrictions of exactly one function, because
the members cover every point. -/
theorem existsUnique_pointFunctions (T : Type) {V : CartesianSpace} {R : Presieve V}
    (hR : R ∈ CartesianSpace.goodOpenCover.coverings V)
    (x : ∀ i : R.uncurry, (pointFunctions T).obj (op i.1.1))
    (hx : ∀ (W : CartesianSpace) (i j : R.uncurry) (g : W ⟶ i.1.1) (h : W ⟶ j.1.1),
      g ≫ i.1.2 = h ≫ j.1.2 →
        (pointFunctions T).map g.op (x i) = (pointFunctions T).map h.op (x j)) :
    ∃! t : (pointFunctions T).obj (op V),
      ∀ i : R.uncurry, (pointFunctions T).map i.1.2.op t = x i := by
  have key : ∀ (i j : R.uncurry) (u : i.1.1.carrier) (u' : j.1.1.carrier),
      i.1.2 u = j.1.2 u' → x i u = x j u' := by
    intro i j u u' huu'
    have h := hx i.1.1 i j ⟨fun _ => u, contMDiff_const⟩ ⟨fun _ => u', contMDiff_const⟩
      (DFunLike.ext _ _ fun _ => huu')
    exact congrFun h u
  choose V' f hf hv using hR.2.1
  choose u hu using hv
  refine ⟨fun v => x ⟨⟨V' v, f v⟩, hf v⟩ (u v), fun i => ?_, fun t' ht' => ?_⟩
  · funext w
    exact key _ i _ w (hu _)
  · funext v
    have h := congrFun (ht' ⟨⟨V' v, f v⟩, hf v⟩) (u v)
    refine Eq.trans ?_ h
    change t' v = t' (f v (u v))
    rw [hu]

/-- Postcomposition with a bijection to a product is a bijection from functions to pairs
of functions. -/
theorem bijective_comp_pair (X : Type) {A B C : Type} (b₁ : A → B) (b₂ : A → C)
    (hb : Function.Bijective fun a => (b₁ a, b₂ a)) :
    Function.Bijective fun t : X → A => ((fun w => b₁ (t w)), fun w => b₂ (t w)) := by
  refine ⟨fun t t' h => funext fun w => hb.1 (Prod.ext (congrFun (Prod.mk.inj h).1 w)
    (congrFun (Prod.mk.inj h).2 w)), fun pq => ?_⟩
  choose t ht using fun w => hb.2 (pq.1 w, pq.2 w)
  exact ⟨t, Prod.ext (funext fun w => (Prod.mk.inj (ht w)).1)
    (funext fun w => (Prod.mk.inj (ht w)).2)⟩

/-- Example (smooth): the presheaf of sets on `Cart × Γ` of subset-valued functions. A Cartesian
space `V` and `⟨k⟩` go to the set of all functions from the points of `V` to the subsets of
`{1, …, k}`; a smooth map acts by composition and a pointed map by direct image of subsets. -/
def subsetFunctions : CartesianSpaceᵒᵖ × FinPointed ⥤ Type where
  obj p := p.1.unop.carrier → subsetGamma.obj p.2
  map a := TypeCat.ofHom fun t w => subsetGamma.map a.2 (t (a.1.unop w))
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun t => funext fun w => ?_
    change subsetGamma.map (𝟙 p.2) (t w) = t w
    rw [subsetGamma.map_id]
    rfl
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun t => funext fun w => ?_
    change subsetGamma.map (a.2 ≫ b.2) (t _) = subsetGamma.map b.2 (subsetGamma.map a.2 (t _))
    rw [subsetGamma.map_comp]
    rfl

/-- Example (smooth): the subset-valued functions as an object of `PSh_Δ(Cart × Γ × Δ^ι)`,
constant in the simplicial directions and levelwise discrete. -/
def subsetFunctionsSmooth (ι : Type) : SmoothMultisimplicialPresheaf ι :=
  (Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙ subsetFunctions) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- Example (smooth): the subset-valued functions are a fibrant local object of
`C∞Cat⊗,uple_{∞,d}`, for every index set of directions: local for Rezk's maps in each direction
(constant there), for Segal's Γ-maps (a function to the subsets of a disjoint union is a pair of
functions) and for the Čech maps of good open covers (functions on points are glued). -/
theorem isLocal_subsetFunctionsSmooth (ι : Type) :
    SimplicialPresheaf.IsLocal (SmoothMultisimplicialPresheaf.localizingSet ι)
      (subsetFunctionsSmooth ι) := by
  refine ⟨injectiveFibrations_disc _, ?_⟩
  rintro A B s ((hs | hs) | hs)
  · obtain ⟨k, hk⟩ := (MorphismProperty.iSup_iff _ _).1 hs
    exact weakEquivalences_mappingSpacePrecomp_of_rezkProducts k subsetFunctions s hk
  · have := full_splitMiddle CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    have := essSurj_splitMiddle CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.snd _ _)
      ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _) ⋙ subsetFunctions)
      GammaObject.localizingMaps
      (fun c _ _ s hs => bijective_comp_of_gammaLocalizingMaps _
        (fun k l => bijective_comp_pair c.1.unop.carrier _ _ (bijective_subsetGamma_collapse k l))
        ⟨(@Pi.unique c.1.unop.carrier (fun _ => Set (Fin 0)) fun _ => Set.uniqueEmpty :
          Unique (c.1.unop.carrier → Set (Fin 0)))⟩ s hs) s hs
  · have := full_splitFirst CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    have := essSurj_splitFirst CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.fst _ _)
      ((Prod.snd _ _).prod' (Prod.fst _ _ ⋙ Prod.fst _ _) ⋙ subsetFunctions)
      (MorphismProperty.ofHoms
        fun p : Σ V : CartesianSpace, {S // S ∈ CartesianSpace.goodOpenCover.coverings V} =>
          Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2)
      (fun c _ _ s hs => by
        obtain ⟨⟨V, R, hR⟩⟩ := hs
        have e : Prod.sectR c CartesianSpaceᵒᵖ ⋙
            (Prod.snd _ _).prod' (Prod.fst _ _ ⋙ Prod.fst _ _) ⋙ subsetFunctions =
            pointFunctions (subsetGamma.obj c.1) :=
          Functor.ext (fun _ => rfl) fun _ _ g => by
            refine ConcreteCategory.hom_ext _ _ fun t => funext fun w => ?_
            change subsetGamma.map (𝟙 c.1) (t _) = t _
            rw [subsetGamma.map_id]
            rfl
        rw [e]
        exact bijective_cechNerveAugmentation_comp_of_gluing
          (existsUnique_pointFunctions _ hR)) s hs

/-- Example (smooth): the subset-valued functions are a fibrant local object of `C∞Cat⊗_{∞,d}`:
being constant in the simplicial directions, they are also local for the globular maps
`Y_c ⊠ ψ_m`. -/
theorem isLocal_globular_subsetFunctionsSmooth (d : ℕ) :
    SimplicialPresheaf.IsLocal (SmoothMultisimplicialPresheaf.globularLocalizingSet d)
      (subsetFunctionsSmooth (Fin d)) := by
  refine ⟨injectiveFibrations_disc _, ?_⟩
  rintro A B s (hs | ⟨⟨c, ⟨⟨_, _, _⟩, ⟨m⟩⟩⟩⟩)
  · exact (isLocal_subsetFunctionsSmooth (Fin d)).2 s hs
  · erw [externalProduct_globularMap_eq (CartesianSpaceᵒᵖ × FinPointed) c m]
    refine (weakEquivalences_mappingSpacePrecomp_coyoneda_iff _ _).2 ?_
    change Function.Bijective (subsetFunctions.map (𝟙 c))
    rw [subsetFunctions.map_id]
    exact Function.bijective_id

/-- Non-example (smooth): the map of representables `Y_(V, ⟨1⟩, m) → Y_(V, ⟨2⟩, m)` of the fold
map `⟨2⟩ → ⟨1⟩` is not a weak equivalence of `C∞Cat⊗_{∞,d}`: on the local object of
subset-valued functions it induces the union of two subsets at every point, which is not
injective. -/
theorem not_smooth_globularWeakEquivalences_reprMap_fold (d : ℕ) (V : CartesianSpaceᵒᵖ)
    (m : (Multisimplex d)ᵒᵖ) :
    ¬ SmoothMultisimplicialPresheaf.globularWeakEquivalences d
      (reprMap (((𝟙 V, FinPointed.fold 2), 𝟙 m) :
        (((V, FinPointed.of 2), m) : SmoothMultisimplicialIndex (Fin d)) ⟶
          ((V, FinPointed.of 1), m))) := by
  intro h
  have hinj : Function.Injective (subsetFunctions.map
      ((𝟙 V, FinPointed.fold 2) : ((V, FinPointed.of 2) : CartesianSpaceᵒᵖ × FinPointed) ⟶
        (V, FinPointed.of 1))) :=
    ((weakEquivalences_mappingSpacePrecomp_coyoneda_iff _ _).1
      (h _ (isLocal_globular_subsetFunctionsSmooth d))).1
  obtain ⟨φ⟩ := V.unop.diffeomorphic
  refine not_injective_subsetGamma_map_fold fun a b hab => ?_
  exact congrFun (hinj (a₁ := fun _ => a) (a₂ := fun _ => b) (funext fun _ => hab)) (φ.symm 0)

/-- Non-example (smooth): the map `∅ → Y_(V, ⟨1⟩, m)` is not a weak equivalence of
`C∞Cat⊗_{∞,d}` (only `Y_c ⊠ τ : ∅ → Y_(V, ⟨0⟩, m)` is localised at): the local object of
subset-valued functions has more than one element at `(V, ⟨1⟩, m)`. -/
theorem not_smooth_globularWeakEquivalences_initial_to (d : ℕ) (V : CartesianSpaceᵒᵖ)
    (m : (Multisimplex d)ᵒᵖ) :
    ¬ SmoothMultisimplicialPresheaf.globularWeakEquivalences d
      (initial.to (discreteCorepr
        (((V, FinPointed.of 1), m) : SmoothMultisimplicialIndex (Fin d)))) :=
  fun h => not_injective_initial_to_comp_repr
    (((V, FinPointed.of 1), m) : SmoothMultisimplicialIndex (Fin d))
    (Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex d)ᵒᵖ ⋙ subsetFunctions)
    (z := fun _ => (∅ : Set (Fin 1))) (z' := fun _ => Set.univ)
    (fun e => by
      obtain ⟨φ⟩ := V.unop.diffeomorphic
      exact (Set.ext_iff.1 (congrFun e (φ.symm 0)) 0).2 trivial)
    ((weakEquivalences_mappingSpacePrecomp_iff _ _).1
      (h _ (isLocal_globular_subsetFunctionsSmooth d))).1

/-- A levelwise discrete local object is fibrant in the localisation: a local weak
equivalence induces a bijection on maps into it, so every map extends. -/
theorem localFibrations_terminal_from_disc {J : Type} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{0})) (Z₀ : J ⥤ Type)
    (hZ : SimplicialPresheaf.IsLocal S (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) :
    SimplicialPresheaf.localFibrations S
      (terminal.from (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  intro A B i hi
  refine ⟨fun {a b} _ => ?_⟩
  obtain ⟨l, hl⟩ := ((weakEquivalences_mappingSpacePrecomp_iff i Z₀).1 (hi.2 _ hZ)).2 a
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := Subsingleton.elim _ _ }⟩⟩

/-- Example (smooth): the object of subset-valued functions is fibrant in `C∞Cat⊗_{∞,d}`: its
map to the terminal object is a globular fibration. -/
theorem globularFibrations_terminal_from_subsetFunctionsSmooth (d : ℕ) :
    SmoothMultisimplicialPresheaf.globularFibrations d
      (terminal.from (subsetFunctionsSmooth (Fin d))) :=
  localFibrations_terminal_from_disc _ _ (isLocal_globular_subsetFunctionsSmooth d)

/-- An object that is fibrant in the localisation receives a map from the target of
every map localised at whose source has no simplices: such a map is a trivial cofibration. -/
theorem nonempty_hom_of_localFibrations {J : Type} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{0})) {A B : J ⥤ SSet.{0}} (s : A ⟶ B) (hs : S s)
    (hA : ∀ j n, IsEmpty ((A.obj j).obj n)) (X : J ⥤ SSet.{0})
    (hX : SimplicialPresheaf.localFibrations S (terminal.from X)) : Nonempty (B ⟶ X) := by
  have hmono : SimplicialPresheaf.injectiveCofibrations J s := by
    rw [SimplicialPresheaf.injectiveCofibrations, MorphismProperty.functorCategory_monomorphisms]
    have h1 : ∀ j, Mono (s.app j) := fun j => by
      have h2 : ∀ n, Mono ((s.app j).app n) := fun n =>
        (mono_iff_injective _).2 fun x => (hA j n).elim x
      exact NatTrans.mono_of_mono_app _
    exact (MorphismProperty.monomorphisms.iff _).2 (NatTrans.mono_of_mono_app s)
  have := hX s ⟨hmono, le_localWeakEquivalences S s hs⟩
  let a : A ⟶ X :=
    { app := fun j =>
        { app := fun n => TypeCat.ofHom fun x => (hA j n).elim x
          naturality := fun _ _ _ => by
            ext x
            exact (hA _ _).elim x }
      naturality := fun _ _ _ => by
        ext n x
        exact (hA _ _).elim x }
  have sq : CommSq a s (terminal.from X) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift⟩

/-- Property (smooth): an object that is fibrant in `C∞Cat⊗_{∞,d}` has a vertex over every
`(V, ⟨0⟩, m)`: Segal's map `Y_c ⊠ τ : ∅ → Y_(V, ⟨0⟩, m)` is a trivial cofibration, so it
lifts. -/
theorem nonempty_obj_zero_of_globularFibrations (d : ℕ)
    (X : SmoothMultisimplicialPresheaf (Fin d))
    (hX : SmoothMultisimplicialPresheaf.globularFibrations d (terminal.from X))
    (V : CartesianSpaceᵒᵖ) (m : (Multisimplex d)ᵒᵖ) :
    Nonempty ((X.obj (((V, FinPointed.of 0), m) : SmoothMultisimplicialIndex (Fin d))) _⦋0⦌) := by
  obtain ⟨l⟩ := nonempty_hom_of_localFibrations
    (SmoothMultisimplicialPresheaf.globularLocalizingSet d) _
    (Or.inl (Or.inl (Or.inr (MorphismProperty.ofHoms.mk
      (⟨(V, m), ⟨Arrow.mk (initial.to (GammaObject.representable.obj
        (op (FinPointed.of 0)))), Or.inr (MorphismProperty.ofHoms.mk ())⟩⟩ :
        (CartesianSpaceᵒᵖ × (Multisimplex d)ᵒᵖ) × {f : Arrow (GammaObject SSet.{0}) //
          GammaObject.localizingMaps f.hom})))))
    (fun x n => ⟨fun p => (isEmpty_initial_obj x.1.2 n).elim (_root_.Prod.snd p)⟩) X hX
  exact ⟨(l.app (((V, FinPointed.of 0), m) : SmoothMultisimplicialIndex (Fin d))).app
    (op ⦋0⦌) (𝟙 _, 𝟙 _)⟩

/-- Non-example (smooth): the empty presheaf is not fibrant in `C∞Cat⊗_{∞,d}`, although it is
fibrant in the injective structure that is localised: it has no vertex over `(V, ⟨0⟩, m)`. -/
theorem not_globularFibrations_terminal_from_empty (d : ℕ) :
    SimplicialPresheaf.injectiveFibrations (SmoothMultisimplicialIndex (Fin d))
        (terminal.from ((Functor.const (SmoothMultisimplicialIndex (Fin d))).obj PEmpty.{1} ⋙
          Functor.const SimplexCategoryᵒᵖ)) ∧
      ¬ SmoothMultisimplicialPresheaf.globularFibrations d
        (terminal.from ((Functor.const (SmoothMultisimplicialIndex (Fin d))).obj PEmpty.{1} ⋙
          Functor.const SimplexCategoryᵒᵖ)) := by
  refine ⟨injectiveFibrations_disc _, fun h => ?_⟩
  obtain ⟨x⟩ := nonempty_obj_zero_of_globularFibrations d _ h
    (op (ExtendedSimplex.cartesianSpace 0)) (op fun _ => ⦋0⦌)
  exact PEmpty.elim x

/-- Property: every value `RY` of a globular fibrant replacement has a vertex over every
`(V, ⟨0⟩, m)`, as every fibrant object of `C∞Cat⊗_{∞,d}` has. -/
theorem nonempty_obj_zero_fibrantReplacement (d : ℕ)
    (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d)
    (Y : SmoothMultisimplicialPresheaf (Fin d)) (V : CartesianSpaceᵒᵖ)
    (m : (Multisimplex d)ᵒᵖ) :
    Nonempty (((R.obj.obj Y).obj
      (((V, FinPointed.of 0), m) : SmoothMultisimplicialIndex (Fin d))) _⦋0⦌) :=
  nonempty_obj_zero_of_globularFibrations d _ (R.fibrant Y) V m

/-- Non-example: the identity functor is the functor of no globular fibrant replacement, for
any `d`: its value on the empty presheaf has no vertex over `(V, ⟨0⟩, m)`. -/
theorem not_exists_fibrantReplacement_obj_eq_id (d : ℕ) :
    ¬ ∃ R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover d, R.obj = 𝟭 _ := by
  rintro ⟨R, hR⟩
  obtain ⟨x⟩ := nonempty_obj_zero_fibrantReplacement d R
    ((Functor.const (SmoothMultisimplicialIndex (Fin d))).obj PEmpty.{1} ⋙
      Functor.const SimplexCategoryᵒᵖ)
    (op (ExtendedSimplex.cartesianSpace 0)) (op fun _ => ⦋0⦌)
  rw [hR] at x
  exact PEmpty.elim x

end SmoothLocal

section ThetaValues

open SmoothMultisimplicialPresheaf

variable {d : ℕ} {S : Type} [SmallCategory S] {K : Precoverage S}

/-- An object of `S × Γ × Δ^{×d}` over a terminal object of `S`, at `⟨0⟩` and at
`([0], …, [0])`, maps uniquely to every other on the opposite sites. -/
theorem basePoint_hom_ext {T : S} (hT : IsTerminal T)
    {x : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ}
    (f g : ((op T, FinPointed.of 0), op fun _ => ⦋0⦌) ⟶ x) : f = g := by
  refine _root_.Prod.ext (_root_.Prod.ext ?_ (Subsingleton.elim _ _)) ?_
  · exact Quiver.Hom.unop_inj (hT.hom_ext _ _)
  · exact Quiver.Hom.unop_inj (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The map to every object of `S × Γ × Δ^{×d}` from the one over a terminal object of
`S`. -/
def fromBasePoint {T : S} (hT : IsTerminal T)
    (x : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ) :
    ((op T, FinPointed.of 0), op fun _ => ⦋0⦌) ⟶ x :=
  Prod.mkHom (Prod.mkHom (hT.from _).op (SmoothGammaPresheaf.fromZero _))
    (Quiver.Hom.op (show x.2.unop ⟶ fun _ => ⦋0⦌ from
      fun _ => SimplexCategory.isTerminalZero.from _))

/-- Every value `RY` of a fibrant replacement has a global point, when `S` has a terminal object,
as `StCart` has: the point at `⟨0⟩` that fibrancy gives. -/
theorem exists_point_fibrantReplacement {T : S} (hT : IsTerminal T)
    (R : GlobularFibrantReplacement K d)
    (Y : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty ((Functor.const _).obj Δ[0] ⟶ R.obj.obj Y) := by
  obtain ⟨l⟩ := nonempty_hom_of_localFibrations
    (MultisimplicialPresheaf.globularLocalizingSet K d) _
    (Or.inl (Or.inl (Or.inr (MorphismProperty.ofHoms.mk
      (⟨(op T, op fun _ => ⦋0⦌),
        ⟨Arrow.mk (initial.to (GammaObject.representable.obj (op (FinPointed.of 0)))),
          Or.inr (MorphismProperty.ofHoms.mk ())⟩⟩ :
        (Sᵒᵖ × (Multisimplex d)ᵒᵖ) × {f : Arrow (GammaObject SSet.{0}) //
          GammaObject.localizingMaps f.hom})))))
    (fun x n => ⟨fun p =>
      (DiscretePresheaf.isEmpty_initial_obj x.1.2 n).elim (_root_.Prod.snd p)⟩) _
    (R.fibrant Y)
  let v : ((R.obj.obj Y).obj ((op T, FinPointed.of 0), op fun _ => ⦋0⦌)) _⦋0⦌ :=
    (l.app ((op T, FinPointed.of 0), op fun _ => ⦋0⦌)).app (op ⦋0⦌) (𝟙 _, 𝟙 _)
  refine ⟨{ app := fun x => SSet.yonedaEquiv.symm v ≫ (R.obj.obj Y).map (fromBasePoint hT x),
            naturality := fun x y f => ?_ }⟩
  rw [Category.assoc, ← Functor.map_comp, basePoint_hom_ext hT (fromBasePoint hT x ≫ f)]
  exact Category.id_comp _

/-- The fibrant replacement is taken before the product: `Y ⊗_glob Z` has a vertex over every
`(V, ⟨0⟩, m)`, also for the empty `Y` and `Z`, when `S` has a terminal object. -/
theorem nonempty_vertex_globularProduct {T : S} (hT : IsTerminal T)
    (R : GlobularFibrantReplacement K d)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (V : Sᵒᵖ) (m : (Multisimplex d)ᵒᵖ) :
    Nonempty (((globularProduct R Y Z).obj ((V, FinPointed.of 0), m)) _⦋0⦌) := by
  obtain ⟨p⟩ := exists_point_fibrantReplacement hT R Y
  obtain ⟨q⟩ := exists_point_fibrantReplacement hT R Z
  let p' := (thetaComparison.ranAdjunction _).homEquiv ((Functor.const _).obj Δ[0]) _ p
  let q' := (thetaComparison.ranAdjunction _).homEquiv ((Functor.const _).obj Δ[0]) _ q
  let θ := (thetaComparison.obj ((V, FinPointed.of 0), m))
  let a := (p'.app θ).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))
  let b := (q'.app θ).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))
  exact ⟨((((SmoothGammaPresheaf.smashPairs (Theta d)ᵒᵖ).lanAdjunction SSet.{0}).unit.app
    (SmoothGammaPresheaf.pairs (thetaPushforward.obj (R.obj.obj Y))
      (thetaPushforward.obj (R.obj.obj Z)))).app ((V, (FinPointed.of 0, FinPointed.of 0)), θ.2)).app
        (op ⦋0⦌) (SmoothGammaPresheaf.pairElt V _ _ θ.2 a b)⟩

/-- The fibrant replacement of the target is taken: `Fun⊗(Y, Z)` has a global point for all `Y`
and `Z`, also for an empty `Z`, when `S` has a terminal object. -/
theorem nonempty_point_globularFunctorObject {T : S} (hT : IsTerminal T)
    (R : GlobularFibrantReplacement K d)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty ((Functor.const _).obj Δ[0] ⟶ globularFunctorObject R Y Z) := by
  obtain ⟨q⟩ := exists_point_fibrantReplacement hT R Z
  exact ⟨Functor.whiskerLeft thetaComparison
    ((SmoothGammaPresheaf.dayAdjunction (thetaPushforward.obj (R.obj.obj Y))).homEquiv
      ((Functor.const _).obj Δ[0]) _
      ({ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
         naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ } ≫
        (thetaComparison.ranAdjunction _).homEquiv ((Functor.const _).obj Δ[0]) _ q))⟩

/-- For some fibrant replacement, and in fact for each, the globular product of any `Y` and `Z`
has a vertex over `(V, ⟨0⟩, m)` when `S` has a terminal object. -/
theorem exists_vertex_globularProduct {T : S} (hT : IsTerminal T)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (V : Sᵒᵖ) (m : (Multisimplex d)ᵒᵖ) :
    ∃ R : GlobularFibrantReplacement K d,
      Nonempty (((globularProduct R Y Z).obj ((V, FinPointed.of 0), m)) _⦋0⦌) :=
  (Given_02e04457.GivenExampleProof.nonempty_globularFibrantReplacement K d).elim fun R =>
    ⟨R, nonempty_vertex_globularProduct hT R Y Z V m⟩

/-- For some fibrant replacement, and in fact for each, the globular functor object of any `Y` and
`Z` has a global point when `S` has a terminal object. -/
theorem exists_point_globularFunctorObject {T : S} (hT : IsTerminal T)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    ∃ R : GlobularFibrantReplacement K d,
      Nonempty ((Functor.const _).obj Δ[0] ⟶ globularFunctorObject R Y Z) :=
  (Given_02e04457.GivenExampleProof.nonempty_globularFibrantReplacement K d).elim fun R =>
    ⟨R, nonempty_point_globularFunctorObject hT R Y Z⟩

/-- `g̃_*` is not the left Kan extension: at `d = 2`, over `c = (T, ⟨0⟩)` with `T` terminal, the
value on the representable of `x = (c, [0], [1])` receives two different maps from the
representable of `g̃(x)`, one for each vertex of `[1]`, while `g̃(x)` has only one endomorphism. -/
theorem not_subsingleton_hom_thetaPushforward_repr {T : S} (hT : IsTerminal T) :
    Subsingleton (thetaComparison.obj (((op T, FinPointed.of 0), op (bi 0 1)) :
        (Sᵒᵖ × FinPointed) × (Fin 2 → SimplexCategory)ᵒᵖ) ⟶
      thetaComparison.obj (((op T, FinPointed.of 0), op (bi 0 1)) :
        (Sᵒᵖ × FinPointed) × (Fin 2 → SimplexCategory)ᵒᵖ)) ∧
    ¬ Subsingleton
      (discreteCorepr (thetaComparison.obj
          (((op T, FinPointed.of 0), op (bi 0 1)) :
            (Sᵒᵖ × FinPointed) × (Fin 2 → SimplexCategory)ᵒᵖ)) ⟶
        thetaPushforward.obj (discreteCorepr
          (((op T, FinPointed.of 0), op (bi 0 1)) :
            (Sᵒᵖ × FinPointed) × (Fin 2 → SimplexCategory)ᵒᵖ))) := by
  refine ⟨⟨fun f g => _root_.Prod.ext (_root_.Prod.ext (Quiver.Hom.unop_inj (hT.hom_ext _ _))
    (@Subsingleton.elim (FinPointed.of 0 ⟶ FinPointed.of 0) inferInstance _ _)) ?_⟩, fun hs => ?_⟩
  · exact Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (Wreath.Hom.ext' (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _)) fun ⟨j, hj⟩ _ _ _ => by
        rcases j with _ | ⟨g, hg⟩
        exacts [(hj rfl).elim, absurd (Fintype.card_le_of_surjective (β := Fin 2) _ hg) (fun h => by
          rw [Fintype.card_fin, Fintype.card_fin] at h; exact Nat.not_succ_le_self 1 h)]))
  let x : (Sᵒᵖ × FinPointed) × (Fin 2 → SimplexCategory)ᵒᵖ :=
    ((op T, FinPointed.of 0), op (bi 0 1))
  let vert : Fin 2 → (thetaComparison ⋙ discreteCorepr (thetaComparison.obj x) ⟶
      discreteCorepr x) := fun k =>
    { app := fun y =>
        { app := fun _ => TypeCat.ofHom fun f => Prod.mkHom f.1
            (Quiver.Hom.op (show y.2.unop ⟶ bi 0 1 from fun i =>
              SimplexCategory.const _ _ ⟨min k.val ((bi 0 1 i).len), by omega⟩))
          naturality := fun _ _ _ => rfl }
      naturality := fun y z g => by
        ext n f
        exact _root_.Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i =>
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))) }
  have hv := ((thetaComparison.ranAdjunction SSet.{0}).homEquiv _ _).injective
    (@Subsingleton.elim _ hs ((thetaComparison.ranAdjunction _).homEquiv _ _ (vert 0))
      ((thetaComparison.ranAdjunction _).homEquiv _ _ (vert 1)))
  have h₁ := congrArg (fun ν => (ν.app x).app (op ⦋0⦌) (𝟙 (thetaComparison.obj x))) hv
  have h₂ := congrArg (fun f => ((f.2 : op (bi 0 1) ⟶ x.2).unop 1).toOrderHom 0) h₁
  exact Nat.zero_ne_one (congrArg Fin.val h₂)

/-- The product on `A × Γ × Q` is the Day convolution along the smash product and not the
cartesian one: of any three maps `Y⟨1⟩ ⊗ Y⟨1⟩ → Y⟨1⟩` two agree, while the cartesian product has
the two projections and the zero map. -/
theorem dayTensor_representable_one (φ ψ χ :
    ((SmoothGammaPresheaf.dayTensor (A := Discrete PUnit.{1}) (Discrete PUnit.{1})).obj
      (discreteCorepr ((⟨⟨⟩⟩, FinPointed.of 1), ⟨⟨⟩⟩))).obj
      (discreteCorepr ((⟨⟨⟩⟩, FinPointed.of 1), ⟨⟨⟩⟩)) ⟶
    discreteCorepr ((⟨⟨⟩⟩, FinPointed.of 1), ⟨⟨⟩⟩)) : φ = ψ ∨ φ = χ ∨ ψ = χ := by
  let e := ((SmoothGammaPresheaf.smashPairs (A := Discrete PUnit.{1})
    (Discrete PUnit.{1})).lanAdjunction SSet.{0}).homEquiv
      (SmoothGammaPresheaf.pairs (discreteCorepr ((⟨⟨⟩⟩, FinPointed.of 1), ⟨⟨⟩⟩))
        (discreteCorepr ((⟨⟨⟩⟩, FinPointed.of 1), ⟨⟨⟩⟩)))
      (discreteCorepr ((⟨⟨⟩⟩, FinPointed.of 1), ⟨⟨⟩⟩))
  let value := fun β => (SmoothGammaPresheaf.pairValue (e β) (⟨⟨⟩⟩) (FinPointed.of 1)
    (FinPointed.of 1) ⟨⟨⟩⟩ (m := op ⦋0⦌) (𝟙 _) (𝟙 _)).1.2
  have hinj : Function.Injective value := fun β β' h => e.injective <| by
    ext p m ⟨b, ξ⟩
    obtain ⟨⟨⟨⟨⟩⟩, i, j⟩, ⟨⟨⟩⟩⟩ := p
    have key : ∀ γ, SmoothGammaPresheaf.pairValue (e γ) (⟨⟨⟩⟩) i j ⟨⟨⟩⟩ (m := m) b ξ =
        Prod.mkHom (Prod.mkHom (𝟙 _) (value γ ≫ FinPointed.smash.map (Prod.mkHom b.1.2 ξ.1.2)))
          (𝟙 _) := fun γ => by
      have h₁ := SmoothGammaPresheaf.pairValue_natural (e γ) (𝟙 _) b.1.2 ξ.1.2 (𝟙 _)
        (m := m) (𝟙 _) (𝟙 _)
      have h₂ := SmoothGammaPresheaf.pairValue_simplicial (e γ) (⟨⟨⟩⟩) (FinPointed.of 1)
        (FinPointed.of 1) ⟨⟨⟩⟩ (m := op ⦋0⦌) (m' := m)
        (SimplexCategory.isTerminalZero.from m.unop).op (𝟙 _) (𝟙 _)
      erw [h₂] at h₁
      have hb : Prod.mkHom (Prod.mkHom (𝟙 _) b.1.2) (𝟙 _) = b :=
        _root_.Prod.ext (_root_.Prod.ext (Subsingleton.elim _ _) rfl) (Subsingleton.elim _ _)
      have hξ : Prod.mkHom (Prod.mkHom (𝟙 _) ξ.1.2) (𝟙 _) = ξ :=
        _root_.Prod.ext (_root_.Prod.ext (Subsingleton.elim _ _) rfl) (Subsingleton.elim _ _)
      refine Eq.trans ?_ (h₁.trans ?_)
      · congr 1
      · exact _root_.Prod.ext (_root_.Prod.ext (Subsingleton.elim _ _) rfl) (Subsingleton.elim _ _)
    exact (key β).trans (by rw [h]; exact (key β').symm)
  have hdet : ∀ f g : FinPointed.of 1 ⟶ FinPointed.smash.obj (FinPointed.of 1, FinPointed.of 1),
      f.hom.toFun (some 0) = g.hom.toFun (some 0) → f = g := fun f g h =>
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      rcases o with _ | i
      · exact f.hom.map_point.trans g.hom.map_point.symm
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact h))
  have h3 : ∀ a b c : Option (Fin (Nat.mul 1 1)), a = b ∨ a = c ∨ b = c := by decide
  exact (h3 ((value φ).hom.toFun (some 0)) ((value ψ).hom.toFun (some 0))
    ((value χ).hom.toFun (some 0))).imp (fun h => hinj (hdet _ _ h))
      (Or.imp (fun h => hinj (hdet _ _ h)) fun h => hinj (hdet _ _ h))

end ThetaValues

section Chains

open DiscretePresheaf FinPointed

/-- The pointwise inclusion of subset-valued functions on the points of a Cartesian
space. -/
def SubsetLE (p : CartesianSpaceᵒᵖ × FinPointed) (t t' : subsetFunctions.obj p) : Prop :=
  ∀ w, @LE.le (Set (Fin p.2)) _ (t w) (t' w)

/-- Pointwise inclusion is transitive. -/
theorem subsetLE_trans (p : CartesianSpaceᵒᵖ × FinPointed) (x y z : subsetFunctions.obj p)
    (h : SubsetLE p x y) (h' : SubsetLE p y z) : SubsetLE p x z :=
  fun w => (h w).trans (h' w)

/-- Pointwise inclusion is antisymmetric. -/
theorem subsetLE_antisymm (p : CartesianSpaceᵒᵖ × FinPointed) (x y : subsetFunctions.obj p)
    (h : SubsetLE p x y) (h' : SubsetLE p y x) : x = y :=
  funext fun w => Set.Subset.antisymm (h w) (h' w)

/-- The direct image of subsets along a pointed map is monotone. -/
theorem subsetPush_mono {a b : FinPointed} (f : a ⟶ b) {S S' : Set (Fin a)} (h : S ⊆ S') :
    subsetPush f S ⊆ subsetPush f S' :=
  fun _ ⟨i, hi, e⟩ => ⟨i, h hi, e⟩

/-- Example (smooth): chains of subset-valued functions. A Cartesian space `V`, `⟨k⟩` and `[n]`
go to the set of chains `t₀ ⊆ t₁ ⊆ ⋯ ⊆ tₙ` of functions from the points of `V` to the subsets of
`{1, …, k}`, ordered pointwise: the nerve of a partial order in the simplicial direction. -/
def chainFunctions : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ ⥤ Type where
  obj p := (relNerve (SubsetLE p.1)).obj p.2
  map {p q} a := TypeCat.ofHom fun z =>
    ⟨fun i => subsetFunctions.map a.1 (z.1 (a.2.unop.toOrderHom i)), fun i i' hii' w =>
      subsetPush_mono a.1.2 (z.2 _ _ (a.2.unop.toOrderHom.monotone hii') (a.1.1.unop w))⟩
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun i => ?_)
    change subsetFunctions.map (𝟙 p.1) (z.1 i) = z.1 i
    rw [subsetFunctions.map_id]
    rfl
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun i => ?_)
    change subsetFunctions.map (a.1 ≫ b.1) (z.1 _) =
      subsetFunctions.map b.1 (subsetFunctions.map a.1 (z.1 _))
    rw [subsetFunctions.map_comp]
    rfl

/-- The value of a transported chain: the direct image, at the preimage point, of the
reindexed member. -/
theorem chainFunctions_map_apply {p q : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ}
    (a : p ⟶ q) (z : chainFunctions.obj p) (i : Fin (q.2.unop.len + 1))
    (w : q.1.1.unop.carrier) :
    (chainFunctions.map a z).1 i w =
      subsetPush a.1.2 (z.1 (a.2.unop.toOrderHom i) (a.1.1.unop w)) :=
  rfl

/-- The direct image along the identity is the subset itself. -/
theorem subsetPush_id (k : FinPointed) (S : Set (Fin k)) : subsetPush (𝟙 k) S = S := by
  change subsetGamma.map (𝟙 k) S = S
  rw [subsetGamma.map_id]
  rfl


/-- The chains of a transitive and antisymmetric relation, made a levelwise discrete
Δ-space, see Rezk's maps as bijections on maps: chains compose uniquely, and a map from the nerve
of the walking isomorphism is constant, so it factors through the point in exactly one way. -/
theorem bijective_comp_relNerve_of_rezkLocalizingMaps {T : Type} {r : T → T → Prop}
    (htrans : ∀ x y z, r x y → r y z → r x z) (hanti : ∀ x y, r x y → r y x → x = y)
    ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B)
    (hs : SimplicialPresheaf.rezkLocalizingMaps s) :
    Function.Bijective fun ψ : B ⟶ relNerve r ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  rcases hs with ⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩
  · exact (bijective_comp_deltaSegalLocalizer_iff (relNerve r) a b).2
      (relNerve_existsUnique_filler htrans a b)
  · exact (bijective_whiskerRight_comp_iff
      (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (relNerve r)).2
      (bijective_from_coherentIso_comp_relNerve hanti)

/-- A chain of subset-valued functions with values in the subsets of a disjoint union
is a pair of chains: the two traces determine it and can be prescribed. -/
theorem bijective_chainFunctions_collapse (V : CartesianSpaceᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (k l : ℕ) :
    Function.Bijective fun z : chainFunctions.obj ((V, of (k + l)), n) =>
      (chainFunctions.map (((𝟙 V, collapseLeft k l), 𝟙 n) :
          (((V, of (k + l)), n) : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ) ⟶
            ((V, of k), n)) z,
        chainFunctions.map (((𝟙 V, collapseRight k l), 𝟙 n) :
          (((V, of (k + l)), n) : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ) ⟶
            ((V, of l), n)) z) := by
  have key : ∀ S S' : Set (Fin (k + l)),
      subsetPush (collapseLeft k l) S ⊆ subsetPush (collapseLeft k l) S' →
      subsetPush (collapseRight k l) S ⊆ subsetPush (collapseRight k l) S' → S ⊆ S' := by
    intro S S' h1 h2 i hi
    rw [subsetPush_collapseLeft, subsetPush_collapseLeft] at h1
    rw [subsetPush_collapseRight, subsetPush_collapseRight] at h2
    induction i using Fin.addCases with
    | left i => exact h1 hi
    | right i => exact h2 hi
  constructor
  · intro z z' h
    refine Subtype.ext (funext fun i => funext fun w => ?_)
    have h1 := congrFun (congrFun (congrArg Subtype.val (Prod.mk.inj h).1) i) w
    have h2 := congrFun (congrFun (congrArg Subtype.val (Prod.mk.inj h).2) i) w
    exact (bijective_subsetPush_collapse k l).1 (Prod.ext h1 h2)
  · rintro ⟨p, q⟩
    choose S hS using fun (i : Fin (n.unop.len + 1)) (w : V.unop.carrier) =>
      (bijective_subsetPush_collapse k l).2 (p.1 i w, q.1 i w)
    refine ⟨⟨S, fun i i' hii' w => key _ _ ?_ ?_⟩,
      Prod.ext (Subtype.ext (funext fun i => funext fun w => ?_))
        (Subtype.ext (funext fun i => funext fun w => ?_))⟩
    · rw [(Prod.mk.inj (hS i w)).1, (Prod.mk.inj (hS i' w)).1]
      exact p.2 i i' hii' w
    · rw [(Prod.mk.inj (hS i w)).2, (Prod.mk.inj (hS i' w)).2]
      exact q.2 i i' hii' w
    · exact (Prod.mk.inj (hS i w)).1
    · exact (Prod.mk.inj (hS i w)).2

/-- There is exactly one chain of functions to the subsets of the empty set. -/
theorem nonempty_unique_chainFunctions_zero (V : CartesianSpaceᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (chainFunctions.obj ((V, of 0), n))) :=
  ⟨{ default := ⟨fun _ _ => (∅ : Set (Fin 0)), fun _ _ _ _ => le_rfl⟩
     uniq := fun _ => Subtype.ext (funext fun _ => funext fun _ =>
      Subsingleton.elim (α := Set (Fin 0)) _ _) }⟩


/-- Chains of functions on points are glued along a good open cover: a family of chains
on the members that agrees on overlaps is the family of restrictions of exactly one chain. -/
theorem existsUnique_chainFunctions (k : FinPointed) (n : SimplexCategoryᵒᵖ)
    {V : CartesianSpace} {R : Presieve V}
    (hR : R ∈ CartesianSpace.goodOpenCover.coverings V)
    (x : ∀ i : R.uncurry, chainFunctions.obj ((op i.1.1, k), n))
    (hx : ∀ (W : CartesianSpace) (i j : R.uncurry) (g : W ⟶ i.1.1) (h : W ⟶ j.1.1),
      g ≫ i.1.2 = h ≫ j.1.2 →
        chainFunctions.map (((g.op, 𝟙 k), 𝟙 n) :
          (((op i.1.1, k), n) : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ) ⟶
            ((op W, k), n)) (x i) =
        chainFunctions.map (((h.op, 𝟙 k), 𝟙 n) :
          (((op j.1.1, k), n) : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ) ⟶
            ((op W, k), n)) (x j)) :
    ∃! t : chainFunctions.obj ((op V, k), n), ∀ i : R.uncurry,
      chainFunctions.map (((i.1.2.op, 𝟙 k), 𝟙 n) :
        (((op V, k), n) : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ) ⟶
          ((op i.1.1, k), n)) t = x i := by
  have hval : ∀ {V' V'' : CartesianSpace} (g : V'' ⟶ V')
      (z : chainFunctions.obj ((op V', k), n)) (q : Fin (n.unop.len + 1)) (w : V''.carrier),
      (chainFunctions.map (((g.op, 𝟙 k), 𝟙 n) :
        (((op V', k), n) : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ) ⟶
          ((op V'', k), n)) z).1 q w = z.1 q (g w) := fun g z q w =>
    subsetPush_id k (z.1 q (g w))
  have hglue := fun q : Fin (n.unop.len + 1) =>
    existsUnique_pointFunctions (Set (Fin k)) hR (fun i => (x i).1 q)
      fun W i j g h hgh => funext fun w => by
        have e := congrFun (congrFun (congrArg Subtype.val (hx W i j g h hgh)) q) w
        rw [hval, hval] at e
        exact e
  choose t ht using hglue
  choose V' f hf hv using hR.2.1
  choose u hu using hv
  have htv : ∀ q v, t q v = (x ⟨⟨V' v, f v⟩, hf v⟩).1 q (u v) := fun q v => by
    have e := congrFun ((ht q).1 ⟨⟨V' v, f v⟩, hf v⟩) (u v)
    refine Eq.trans ?_ e
    change t q v = t q (f v (u v))
    rw [hu]
  refine ⟨⟨t, fun q q' hqq' v => ?_⟩, fun i => Subtype.ext (funext fun q => funext fun w => ?_),
    fun t' ht' => Subtype.ext (funext fun q => ?_)⟩
  · rw [htv q v, htv q' v]
    exact (x ⟨⟨V' v, f v⟩, hf v⟩).2 q q' hqq' (u v)
  · exact (hval i.1.2 _ q w).trans (congrFun ((ht q).1 i) w)
  · refine (ht q).2 (t'.1 q) fun i => funext fun w => ?_
    have e := congrFun (congrFun (congrArg Subtype.val (ht' i)) q) w
    rw [hval] at e
    exact e


/-- Example (smooth): the chains of subset-valued functions, placed in the `j`th simplicial
direction, as an object of `PSh_Δ(Cart × Γ × Δ^ι)`: levelwise discrete, constant in the other
simplicial directions. At `(V, ⟨k⟩, m)` its vertices are the chains of length `m_j`. -/
def chainFunctionsSmooth (ι : Type) (j : ι) : SmoothMultisimplicialPresheaf ι :=
  (((Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ).prod'
      (Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
        (Pi.eval (fun _ : ι => SimplexCategory) j).op)) ⋙ chainFunctions) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- Example (smooth): the chains of subset-valued functions in the `j`th direction are a fibrant
local object of `C∞Cat⊗,uple_{∞,d}`: in the `j`th direction they are the nerve of a partial
order (chains compose uniquely, and its isomorphisms are identities), in the other directions
they are constant, a chain with values in the subsets of a disjoint union is a pair of chains,
and chains of functions on points are glued along good open covers. -/
theorem isLocal_chainFunctionsSmooth (ι : Type) (j : ι) :
    SimplicialPresheaf.IsLocal (SmoothMultisimplicialPresheaf.localizingSet ι)
      (chainFunctionsSmooth ι j) := by
  refine ⟨injectiveFibrations_disc _, ?_⟩
  rintro A B s ((hs | hs) | hs)
  · obtain ⟨k, hk⟩ := (MorphismProperty.iSup_iff _ _).1 hs
    have := full_splitDirection (C := CartesianSpaceᵒᵖ × FinPointed) k
    have := essSurj_splitDirection (C := CartesianSpaceᵒᵖ × FinPointed) k
    by_cases e : j = k
    · subst e
      refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
        ((𝟭 (CartesianSpaceᵒᵖ × FinPointed)).prod (Multisimplex.restrict ({j}ᶜ : Set ι)).op)
        (Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
          (Pi.eval (fun _ => SimplexCategory) j).op)
        (((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ chainFunctions)
        SimplicialPresheaf.rezkLocalizingMaps (fun c A B s hs => ?_) s hk
      have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙
          ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ chainFunctions =
          relNerve (SubsetLE c.1) :=
        Functor.ext (fun _ => rfl) fun _ _ θ => by
          refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun i => ?_)
          change subsetFunctions.map (𝟙 c.1) (z.1 _) = z.1 _
          rw [subsetFunctions.map_id]
          rfl
      rw [e']
      exact bijective_comp_relNerve_of_rezkLocalizingMaps (subsetLE_trans c.1)
        (subsetLE_antisymm c.1) s hs
    · refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
        ((𝟭 (CartesianSpaceᵒᵖ × FinPointed)).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
        (Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
          (Pi.eval (fun _ => SimplexCategory) k).op)
        (Prod.fst _ _ ⋙ ((Prod.fst _ _).prod' (Prod.snd _ _ ⋙
          (Pi.eval (fun _ : ↥({k}ᶜ : Set ι) => SimplexCategory) ⟨j, e⟩).op)) ⋙ chainFunctions)
        SimplicialPresheaf.rezkLocalizingMaps (fun c A B s hs => ?_) s hk
      have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙ Prod.fst _ _ ⋙ ((Prod.fst _ _).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ : ↥({k}ᶜ : Set ι) => SimplexCategory) ⟨j, e⟩).op)) ⋙
            chainFunctions =
          (Functor.const SimplexCategoryᵒᵖ).obj
            (chainFunctions.obj (c.1, op (c.2.unop ⟨j, e⟩))) :=
        Functor.ext (fun _ => rfl) fun _ _ _ => by
          simp only [Functor.const_obj_obj, Functor.const_obj_map]
          exact chainFunctions.map_id _
      rw [e']
      exact bijective_comp_of_rezkLocalizingMaps _ s hs
  · have := full_splitMiddle CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    have := essSurj_splitMiddle CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.snd _ _)
      ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
        (Prod.fst _ _ ⋙ Prod.snd _ _ ⋙ (Pi.eval (fun _ : ι => SimplexCategory) j).op)) ⋙
          chainFunctions)
      GammaObject.localizingMaps
      (fun c _ _ s hs => bijective_comp_of_gammaLocalizingMaps _
        (fun k l => bijective_chainFunctions_collapse c.1 (op (c.2.unop j)) k l)
        (nonempty_unique_chainFunctions_zero c.1 (op (c.2.unop j))) s hs) s hs
  · have := full_splitFirst CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    have := essSurj_splitFirst CartesianSpaceᵒᵖ FinPointed (ι → SimplexCategory)ᵒᵖ
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)) (Prod.fst _ _ ⋙ Prod.fst _ _)
      ((((Prod.snd _ _).prod' (Prod.fst _ _ ⋙ Prod.fst _ _)).prod'
        (Prod.fst _ _ ⋙ Prod.snd _ _ ⋙ (Pi.eval (fun _ : ι => SimplexCategory) j).op)) ⋙
          chainFunctions)
      (MorphismProperty.ofHoms
        fun p : Σ V : CartesianSpace, {S // S ∈ CartesianSpace.goodOpenCover.coverings V} =>
          Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2)
      (fun c _ _ s hs => by
        obtain ⟨⟨V, R, hR⟩⟩ := hs
        exact bijective_cechNerveAugmentation_comp_of_gluing fun x hx =>
          existsUnique_chainFunctions c.1 (op (c.2.unop j)) hR x hx) s hs

/-- Example (smooth): the chains of subset-valued functions in the `j`th direction are fibrant
in `C∞Cat⊗,uple_{∞,d}`. -/
theorem upleFibrations_terminal_from_chainFunctionsSmooth (ι : Type) (j : ι) :
    SmoothMultisimplicialPresheaf.upleFibrations ι (terminal.from (chainFunctionsSmooth ι j)) :=
  localFibrations_terminal_from_disc _ _ (isLocal_chainFunctionsSmooth ι j)


/-- A chain transported from a chain of length zero is constant: all its members are
equal. -/
theorem chainFunctions_map_eq_of_len_eq_zero
    {p q : (CartesianSpaceᵒᵖ × FinPointed) × SimplexCategoryᵒᵖ} (a : p ⟶ q)
    (hp : p.2.unop.len = 0) (z : chainFunctions.obj p) (i i' : Fin (q.2.unop.len + 1))
    (w : q.1.1.unop.carrier) :
    (chainFunctions.map a z).1 i w = (chainFunctions.map a z).1 i' w := by
  have hsub : Subsingleton (Fin (p.2.unop.len + 1)) := by
    rw [hp]
    exact (inferInstance : Subsingleton (Fin 1))
  rw [chainFunctions_map_apply, chainFunctions_map_apply,
    Subsingleton.elim (a.2.unop.toOrderHom i) (a.2.unop.toOrderHom i')]

/-- The chains in the second direction do not see the globular map
`Y_c ⊠ ψ_([0], [1])` as a weak equivalence: over `([0], [1])` there is the chain `∅ ⊆ {1}` of
constant functions, which does not come from a chain of length zero. -/
theorem not_weakEquivalences_mappingSpacePrecomp_chainFunctionsSmooth (V : CartesianSpaceᵒᵖ) :
    ¬ SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
      (reprMap (Prod.mkHom (𝟙 ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed))
        (Multisimplex.toGlobularize (bi 0 1)).op :
          (((V, FinPointed.of 1), op (Multisimplex.globularize (bi 0 1))) :
            SmoothMultisimplicialIndex (Fin 2)) ⟶ ((V, FinPointed.of 1), op (bi 0 1))))
      (chainFunctionsSmooth (Fin 2) 1)) := by
  intro h
  obtain ⟨φ⟩ := V.unop.diffeomorphic
  have hsurj := ((weakEquivalences_mappingSpacePrecomp_coyoneda_iff _ _).1 h).2
  obtain ⟨z₀, hz₀⟩ := hsurj
    (⟨fun i _ => ({_x | i ≠ 0} : Set (Fin 1)), fun i i' hii' _ x hx hi' =>
      hx (le_antisymm (hi' ▸ hii') (Fin.zero_le i))⟩ :
      chainFunctions.obj ((V, FinPointed.of 1), op (bi 0 1 1)))
  have e := chainFunctions_map_eq_of_len_eq_zero
    (((Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex 2)ᵒᵖ).prod'
      (Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex 2)ᵒᵖ ⋙
        (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op)).map
      (Prod.mkHom (𝟙 ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed))
        (Multisimplex.toGlobularize (bi 0 1)).op :
          (((V, FinPointed.of 1), op (Multisimplex.globularize (bi 0 1))) :
            SmoothMultisimplicialIndex (Fin 2)) ⟶ ((V, FinPointed.of 1), op (bi 0 1))))
    (by
      change (Multisimplex.globularize (bi 0 1) 1).len = 0
      rw [globularize_zero_one]
      rfl) z₀ (0 : Fin 2) (1 : Fin 2) (φ.symm 0)
  have e' : ({_x | (0 : Fin 2) ≠ 0} : Set (Fin 1)) = {_x | (1 : Fin 2) ≠ 0} :=
    ((congrFun (congrFun (congrArg Subtype.val hz₀) (0 : Fin 2)) (φ.symm 0)).symm.trans
      e).trans (congrFun (congrFun (congrArg Subtype.val hz₀) (1 : Fin 2)) (φ.symm 0))
  exact (Set.ext_iff.1 e' 0).2 (by decide) rfl

/-- Non-example (smooth): the chains of subset-valued functions in the second direction are a
fibrant local object of the uple structure but not of the globular one: over a degenerate first
direction, a globular local object has only constant chains. -/
theorem not_isLocal_globular_chainFunctionsSmooth :
    SimplicialPresheaf.IsLocal (SmoothMultisimplicialPresheaf.localizingSet (Fin 2))
        (chainFunctionsSmooth (Fin 2) 1) ∧
      ¬ SimplicialPresheaf.IsLocal (SmoothMultisimplicialPresheaf.globularLocalizingSet 2)
        (chainFunctionsSmooth (Fin 2) 1) := by
  refine ⟨isLocal_chainFunctionsSmooth (Fin 2) 1, fun h => ?_⟩
  exact not_weakEquivalences_mappingSpacePrecomp_chainFunctionsSmooth
    (op (ExtendedSimplex.cartesianSpace 0))
    (h.2 _ (Or.inr (reprMap_mem_globularLocalizers _ _ (bi 0 1))))

/-- Non-example (smooth): the globular map `Y_(V, ⟨1⟩) ⊠ ψ_([0], [1])` is a weak equivalence
of `C∞Cat⊗_{∞,2}` but not of the uple structure: the globular structure inverts strictly more
maps. -/
theorem globularWeakEquivalences_and_not_upleWeakEquivalences_reprMap (V : CartesianSpaceᵒᵖ) :
    SmoothMultisimplicialPresheaf.globularWeakEquivalences 2
        (reprMap (Prod.mkHom (𝟙 ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed))
          (Multisimplex.toGlobularize (bi 0 1)).op :
            (((V, FinPointed.of 1), op (Multisimplex.globularize (bi 0 1))) :
              SmoothMultisimplicialIndex (Fin 2)) ⟶ ((V, FinPointed.of 1), op (bi 0 1)))) ∧
      ¬ SmoothMultisimplicialPresheaf.upleWeakEquivalences (Fin 2)
        (reprMap (Prod.mkHom (𝟙 ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed))
          (Multisimplex.toGlobularize (bi 0 1)).op :
            (((V, FinPointed.of 1), op (Multisimplex.globularize (bi 0 1))) :
              SmoothMultisimplicialIndex (Fin 2)) ⟶ ((V, FinPointed.of 1), op (bi 0 1)))) :=
  ⟨globularLocalizers_le_globularWeakEquivalences 2 _
      (reprMap_mem_globularLocalizers _ _ (bi 0 1)),
    fun h => not_weakEquivalences_mappingSpacePrecomp_chainFunctionsSmooth V
      (h _ (isLocal_chainFunctionsSmooth (Fin 2) 1))⟩

end Chains

section NotFibrant

open DiscretePresheaf FinPointed

/-- Maps into a family of simplices that are all points are unique. -/
theorem subsingleton_hom_of_len_eq_zero {ι : Type} (m m' : ι → SimplexCategory)
    (h : ∀ j, (m' j).len = 0) : Subsingleton (m ⟶ m') :=
  ⟨fun f g => funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    Fin.ext (by
      have h1 := ((f j).toOrderHom i).isLt
      have h2 := ((g j).toOrderHom i).isLt
      have := h j
      omega)))⟩

/-- The simplicial set `Δ[0]` has one simplex in every degree. -/
theorem subsingleton_stdSimplex_zero (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{0}).obj n) :=
  ⟨fun a b => SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => Fin.ext (by
      have h1 := ((SSet.stdSimplex.objEquiv a).toOrderHom i).isLt
      have h2 := ((SSet.stdSimplex.objEquiv b).toOrderHom i).isLt
      have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      omega))))⟩

/-- Two maps into the bisimplex `([0], [b])` agree once they agree in the second
direction. -/
theorem hom_bi_zero_ext {m : Multisimplex 2} {b : ℕ} (f g : m ⟶ bi 0 b) (h : f 1 = g 1) :
    f = g := by
  funext j
  by_cases hj : j = 0
  · subst hj
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (by
      have h1 := ((f 0).toOrderHom i).isLt
      have h2 := ((g 0).toOrderHom i).isLt
      have h0 : (bi 0 b 0).len = 0 := rfl
      omega)))
  · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    exact h

/-- The indices `(V, ⟨k⟩, [m₁])` that remain when the second simplicial direction of
`Cart × Γ × Δ^{×2}` is split off. -/
abbrev FirstIndex : Type :=
  (CartesianSpaceᵒᵖ × FinPointed) × (↥({1}ᶜ : Set (Fin 2)) → SimplexCategory)ᵒᵖ

/-- The restriction to the first simplicial direction. -/
abbrev dirP : SmoothMultisimplicialIndex (Fin 2) ⥤ FirstIndex :=
  (𝟭 (CartesianSpaceᵒᵖ × FinPointed)).prod (Multisimplex.restrict ({1}ᶜ : Set (Fin 2))).op

/-- The second simplicial direction. -/
abbrev dirQ : SmoothMultisimplicialIndex (Fin 2) ⥤ SimplexCategoryᵒᵖ :=
  Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex 2)ᵒᵖ ⋙
    (Pi.eval (fun _ => SimplexCategory) 1).op

/-- The presheaf of sets `Y_c ⊠ K`, for a simplicial set `K` placed in the second
direction. Made levelwise discrete, it is the external product of `Y_c` with the levelwise
discrete Δ-space of `K`. -/
abbrev extSet (c : FirstIndex) (K : SSet.{0}) : SmoothMultisimplicialIndex (Fin 2) ⥤ Type :=
  dirP.prod' dirQ ⋙
    (externalProductBifunctor FirstIndex SimplexCategoryᵒᵖ Type).obj (coyoneda.obj (op c), K)

/-- The map `Y_c ⊠ K → Y_c ⊠ L` of presheaves of sets induced by `K → L`. -/
abbrev extSetMap (c : FirstIndex) {K L : SSet.{0}} (f : K ⟶ L) : extSet c K ⟶ extSet c L :=
  Functor.whiskerLeft (dirP.prod' dirQ)
    ((externalProductBifunctor FirstIndex SimplexCategoryᵒᵖ Type).map
      (Prod.mkHom (𝟙 (coyoneda.obj (op c))) f))

/-- Rezk's completeness map in the second direction, `Y_c ⊠ (E → Y_[0])` for the
walking isomorphism `E`, is one of the maps that `C∞Cat⊗_{∞,2}` is localised at. -/
theorem globularLocalizingSet_whiskerRight_extSetMap (c : FirstIndex) :
    SmoothMultisimplicialPresheaf.globularLocalizingSet 2
      (Functor.whiskerRight
        (extSetMap c (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0}))
        (Functor.const SimplexCategoryᵒᵖ)) :=
  Or.inl (Or.inl (Or.inl ((MorphismProperty.iSup_iff _ _).2 ⟨1, MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (SimplicialPresheaf.discrete.map
      (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0})),
      Or.inr (MorphismProperty.ofHoms.mk ())⟩⟩ :
      FirstIndex × {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) //
        SimplicialPresheaf.rezkLocalizingMaps f.hom})⟩)))

variable (V : CartesianSpaceᵒᵖ)

/-- The index `(V, ⟨1⟩, ([0], [1]))`. -/
abbrev idxEdge : SmoothMultisimplicialIndex (Fin 2) := ((V, FinPointed.of 1), op (bi 0 1))

/-- The index `(V, ⟨1⟩, m̂)` of the globular collapse of `m = ([0], [1])`. -/
abbrev idxPoint : SmoothMultisimplicialIndex (Fin 2) :=
  ((V, FinPointed.of 1), op (Multisimplex.globularize (bi 0 1)))

/-- The map of indices given by the canonical map `m → m̂`, `m = ([0], [1])`. -/
abbrev idxGlob : idxPoint V ⟶ idxEdge V :=
  Prod.mkHom (𝟙 ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed))
    (Multisimplex.toGlobularize (bi 0 1)).op

/-- The map of indices given by the initial vertex `m̂ → m`, `m = ([0], [1])`. -/
def idxVertex : idxEdge V ⟶ idxPoint V :=
  Prod.mkHom (𝟙 ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed))
    (Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0 :
      Multisimplex.globularize (bi 0 1) ⟶ bi 0 1))

/-- The endomorphism of `(V, ⟨1⟩, ([0], [1]))` that collapses the second direction to
its vertex `i`. -/
def idxCollapse (i : ℕ) : idxEdge V ⟶ idxEdge V :=
  Prod.mkHom (𝟙 ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed))
    (Quiver.Hom.op (fun j => SimplexCategory.const _ _
      ⟨min i (bi 0 1 j).len, Nat.lt_succ_of_le (min_le_right _ _)⟩ : bi 0 1 ⟶ bi 0 1))

/-- All simplices of `([0], [1])` outside the second direction are points. -/
theorem len_restrict_bi (j : ↥({1}ᶜ : Set (Fin 2))) :
    ((Multisimplex.restrict ({1}ᶜ : Set (Fin 2))).obj (bi 0 1) j).len = 0 := by
  obtain ⟨j, hj⟩ := j
  have : j = 0 := by
    by_contra h
    exact hj (Fin.eq_one_of_ne_zero j h)
  subst this
  rfl

/-- All simplices of the globular collapse of `([0], [1])` are points. -/
theorem len_globularize_bi (j : Fin 2) : (Multisimplex.globularize (bi 0 1) j).len = 0 := by
  rw [globularize_zero_one]
  unfold bi
  split <;> rfl

/-- The forward edge of the walking isomorphism `E`, over `(V, ⟨1⟩, ([0], [1]))`: the
map `Y_(V, ⟨1⟩, ([0], [1])) → Y_c ⊠ E` of presheaves of sets, `c = (V, ⟨1⟩, [0])`. -/
def edgeHom : coyoneda.obj (op (idxEdge V)) ⟶ extSet (dirP.obj (idxEdge V)) SSet.coherentIso :=
  coyonedaEquiv.symm ((𝟙 (dirP.obj (idxEdge V)), SSet.coherentIso.hom.edge) :
    (dirP.obj (idxEdge V) ⟶ dirP.obj (idxEdge V)) × SSet.coherentIso.{0}.obj (op ⦋1⦌))

/-- The value of the edge map on a map of indices. -/
theorem edgeHom_app (x : SmoothMultisimplicialIndex (Fin 2)) (u : idxEdge V ⟶ x) :
    (edgeHom V).app x u =
      ((𝟙 (dirP.obj (idxEdge V)) ≫ dirP.map u,
        SSet.coherentIso.map (dirQ.map u) SSet.coherentIso.hom.edge) :
        (dirP.obj (idxEdge V) ⟶ dirP.obj x) × SSet.coherentIso.{0}.obj (dirQ.obj x)) :=
  rfl

/-- The point over the globular collapse: the map `Y_(V, ⟨1⟩, m̂) → Y_c ⊠ Y_[0]` of
presheaves of sets. -/
def pointHom : coyoneda.obj (op (idxPoint V)) ⟶ extSet (dirP.obj (idxEdge V)) Δ[0] :=
  coyonedaEquiv.symm ((dirP.map (idxVertex V),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)) :
    (dirP.obj (idxEdge V) ⟶ dirP.obj (idxPoint V)) ×
      (Δ[0] : SSet.{0}).obj (dirQ.obj (idxPoint V)))

/-- The value of the point map on a map of indices. -/
theorem pointHom_app (x : SmoothMultisimplicialIndex (Fin 2)) (u : idxPoint V ⟶ x) :
    (pointHom V).app x u =
      ((dirP.map (idxVertex V) ≫ dirP.map u,
        (Δ[0] : SSet.{0}).map (dirQ.map u)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0))) :
        (dirP.obj (idxEdge V) ⟶ dirP.obj x) × (Δ[0] : SSet.{0}).obj (dirQ.obj x)) :=
  rfl

/-- The forward edge of the walking isomorphism has two different vertices. -/
theorem coherentIsoToChains_hom_injective :
    Function.Injective fun i : Fin 2 =>
      (coherentIsoToChains.app (op ⦋1⦌) SSet.coherentIso.hom.edge).1 i := by
  intro a b h
  have h0 : (coherentIsoToChains.app (op ⦋1⦌) SSet.coherentIso.hom.edge).1 (0 : Fin 2) =
      false := rfl
  have h1 : (coherentIsoToChains.app (op ⦋1⦌) SSet.coherentIso.hom.edge).1 (1 : Fin 2) =
      true := rfl
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · rw [ha, Fin.eq_one_of_ne_zero b hb] at h
    exact absurd (h0.symm.trans (h.trans h1)) (by decide)
  · rw [Fin.eq_one_of_ne_zero a ha, hb] at h
    exact absurd (h0.symm.trans (h.symm.trans h1)) (by decide)
  · rw [Fin.eq_one_of_ne_zero a ha, Fin.eq_one_of_ne_zero b hb]

/-- The edge map is injective: a map into `([0], [1])` is determined by its second
component, and this by the edge that it cuts out of the walking isomorphism. -/
theorem injective_edgeHom_app (x : SmoothMultisimplicialIndex (Fin 2)) :
    Function.Injective ((edgeHom V).app x) := by
  intro u u' h
  rw [edgeHom_app, edgeHom_app] at h
  have h1 : dirP.map u = dirP.map u' := by
    have := congrArg _root_.Prod.fst h
    simpa using this
  have h2 : SSet.coherentIso.map (dirQ.map u) SSet.coherentIso.hom.edge =
      SSet.coherentIso.map (dirQ.map u') SSet.coherentIso.hom.edge := congrArg _root_.Prod.snd h
  have h3 : u.1 = u'.1 := congrArg (fun f : dirP.obj (idxEdge V) ⟶ dirP.obj x => f.1) h1
  refine Prod.ext h3 (Quiver.Hom.unop_inj (hom_bi_zero_ext _ _ ?_))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have e1 : (coherentIsoToChains.app _
      (SSet.coherentIso.map (dirQ.map u) SSet.coherentIso.hom.edge)).1 i =
      (coherentIsoToChains.app (op ⦋1⦌) SSet.coherentIso.hom.edge).1
        ((u.2.unop 1).toOrderHom i) :=
    congrFun (congrArg Subtype.val (NatTrans.naturality_apply coherentIsoToChains (dirQ.map u)
      SSet.coherentIso.hom.edge)) i
  have e2 : (coherentIsoToChains.app _
      (SSet.coherentIso.map (dirQ.map u') SSet.coherentIso.hom.edge)).1 i =
      (coherentIsoToChains.app (op ⦋1⦌) SSet.coherentIso.hom.edge).1
        ((u'.2.unop 1).toOrderHom i) :=
    congrFun (congrArg Subtype.val (NatTrans.naturality_apply coherentIsoToChains (dirQ.map u')
      SSet.coherentIso.hom.edge)) i
  exact coherentIsoToChains_hom_injective (e1.symm.trans
    ((congrArg (fun e => (coherentIsoToChains.app _ e).1 i) h2).trans e2))

/-- The point map is bijective: maps into a family of points are unique. -/
theorem bijective_pointHom_app (x : SmoothMultisimplicialIndex (Fin 2)) :
    Function.Bijective ((pointHom V).app x) := by
  constructor
  · intro u u' h
    rw [pointHom_app, pointHom_app] at h
    have h1 : (dirP.map (idxVertex V) ≫ dirP.map u).1 =
        (dirP.map (idxVertex V) ≫ dirP.map u').1 :=
      congrArg (fun p : (dirP.obj (idxEdge V) ⟶ dirP.obj x) ×
        (Δ[0] : SSet.{0}).obj (dirQ.obj x) => p.1.1) h
    have h3 : u.1 = u'.1 := (Category.id_comp u.1).symm.trans (h1.trans (Category.id_comp u'.1))
    exact Prod.ext h3 (Quiver.Hom.unop_inj
      ((subsingleton_hom_of_len_eq_zero _ _ len_globularize_bi).elim _ _))
  · intro p
    have := subsingleton_stdSimplex_zero (dirQ.obj x)
    refine ⟨((p.1.1, Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0 :
      x.2.unop ⟶ Multisimplex.globularize (bi 0 1))) : idxPoint V ⟶ x), ?_⟩
    rw [pointHom_app]
    refine Prod.ext (Prod.ext (Category.id_comp p.1.1) (Quiver.Hom.unop_inj
      ((subsingleton_hom_of_len_eq_zero _ _ len_restrict_bi).elim _ _))) (Subsingleton.elim _ _)

/-- The vertex followed by the collapse is the identity outside the second
direction. -/
theorem dirP_map_idxVertex_comp :
    dirP.map (idxVertex V) ≫ dirP.map (idxGlob V) = 𝟙 (dirP.obj (idxEdge V)) :=
  Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj
    ((subsingleton_hom_of_len_eq_zero _ _ len_restrict_bi).elim _ _))

/-- The edge followed by the projection of the walking isomorphism to the point is the
globular collapse followed by the point map. -/
theorem edgeHom_comp_extSetMap :
    edgeHom V ≫ extSetMap (dirP.obj (idxEdge V))
        (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0}) =
      coyoneda.map (idxGlob V).op ≫ pointHom V := by
  ext x u
  refine Prod.ext ?_ ((subsingleton_stdSimplex_zero (dirQ.obj x)).elim _ _)
  change 𝟙 (dirP.obj (idxEdge V)) ≫ dirP.map u =
    dirP.map (idxVertex V) ≫ dirP.map (idxGlob V ≫ u)
  rw [dirP.map_comp, ← Category.assoc, dirP_map_idxVertex_comp]

/-- A map of levelwise discrete presheaves that is injective on sets is a cofibration
of the injective structure. -/
theorem injectiveCofibrations_whiskerRight_of_injective {J : Type} [SmallCategory J]
    {A₀ B₀ : J ⥤ Type} (σ : A₀ ⟶ B₀) (h : ∀ j, Function.Injective (σ.app j)) :
    SimplicialPresheaf.injectiveCofibrations J
      (Functor.whiskerRight σ (Functor.const SimplexCategoryᵒᵖ)) := by
  rw [SimplicialPresheaf.injectiveCofibrations, MorphismProperty.functorCategory_monomorphisms]
  have h1 : ∀ j, Mono ((Functor.whiskerRight σ (Functor.const SimplexCategoryᵒᵖ)).app j) :=
    fun j => by
      have h2 : ∀ n, Mono (((Functor.whiskerRight σ (Functor.const SimplexCategoryᵒᵖ)).app j).app
          n) := fun n => (mono_iff_injective _).2 (h j)
      exact NatTrans.mono_of_mono_app _
  exact (MorphismProperty.monomorphisms.iff _).2 (NatTrans.mono_of_mono_app _)

/-- The edge map `Y_(V, ⟨1⟩, ([0], [1])) → Y_c ⊠ E` is a weak equivalence of
`C∞Cat⊗_{∞,2}`: the projection `Y_c ⊠ E → Y_c ⊠ Y_[0]` is one, being Rezk's completeness map in
the second direction, and the composite is the globular map `ψ_([0], [1])` followed by an
isomorphism. -/
theorem globularWeakEquivalences_whiskerRight_edgeHom :
    SmoothMultisimplicialPresheaf.globularWeakEquivalences 2
      (Functor.whiskerRight (edgeHom V) (Functor.const SimplexCategoryᵒᵖ)) := by
  have hp : SimplicialPresheaf.localWeakEquivalences
      (SmoothMultisimplicialPresheaf.globularLocalizingSet 2)
      (Functor.whiskerRight (extSetMap (dirP.obj (idxEdge V))
        (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0}))
        (Functor.const SimplexCategoryᵒᵖ)) :=
    le_localWeakEquivalences _ _
      (globularLocalizingSet_whiskerRight_extSetMap (dirP.obj (idxEdge V)))
  have hβ : IsIso (pointHom V) := by
    have : ∀ x, IsIso ((pointHom V).app x) := fun x =>
      (isIso_iff_bijective _).2 (bijective_pointHom_app V x)
    exact NatIso.isIso_of_isIso_app _
  have hψ := globularLocalizers_le_globularWeakEquivalences 2 _
    (reprMap_mem_globularLocalizers (CartesianSpaceᵒᵖ × FinPointed)
      ((V, FinPointed.of 1) : CartesianSpaceᵒᵖ × FinPointed) (bi 0 1))
  refine SimplicialPresheaf.localWeakEquivalences_of_comp_of_right hp ?_
  rw [← Functor.whiskerRight_comp, edgeHom_comp_extSetMap, Functor.whiskerRight_comp]
  exact SimplicialPresheaf.localWeakEquivalences_comp hψ
    (SimplicialPresheaf.localWeakEquivalences_of_isIso _ _)

/-- The chains in the second direction, as a presheaf of sets: made levelwise discrete,
it is `chainFunctionsSmooth (Fin 2) 1`. -/
abbrev chainSet : SmoothMultisimplicialIndex (Fin 2) ⥤ Type :=
  ((Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex 2)ᵒᵖ).prod'
    (Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex 2)ᵒᵖ ⋙
      (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op)) ⋙ chainFunctions

/-- Collapsing the second direction to its vertex `i` turns a chain `t₀ ⊆ t₁` into the
constant chain at `tᵢ`. -/
theorem chainSet_map_idxCollapse (i : ℕ) (z : chainSet.obj (idxEdge V)) (i' : Fin 2)
    (w : V.unop.carrier) :
    (chainSet.map (idxCollapse V i) z).1 i' w =
      z.1 (⟨min i 1, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin 2) w := by
  have h := chainFunctions_map_apply
    (((Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex 2)ᵒᵖ).prod'
      (Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (Multisimplex 2)ᵒᵖ ⋙
        (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op)).map (idxCollapse V i)) z i' w
  exact h.trans (subsetPush_id (FinPointed.of 1)
    (z.1 (⟨min i 1, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin 2) w))

/-- The two collapses agree outside the second direction. -/
theorem dirP_map_idxCollapse (i i' : ℕ) :
    dirP.map (idxCollapse V i) = dirP.map (idxCollapse V i') :=
  Prod.ext rfl (Quiver.Hom.unop_inj
    ((subsingleton_hom_of_len_eq_zero _ _ len_restrict_bi).elim _ _))

/-- The chain `∅ ⊆ {1}` of constant functions over `(V, ⟨1⟩, ([0], [1]))`. -/
def strictChain : chainSet.obj (idxEdge V) :=
  ⟨fun i _ => ({_x | i ≠ 0} : Set (Fin 1)), fun i _ hii' _ _ hx hi' =>
    hx (le_antisymm (hi' ▸ hii') (Fin.zero_le i))⟩

/-- An element of `Y_c ⊠ E` over `(V, ⟨1⟩, ([0], [1]))`: an endomorphism of `c` and an
edge of the walking isomorphism `E`. -/
abbrev edgeElement (f : dirP.obj (idxEdge V) ⟶ dirP.obj (idxEdge V))
    (e : SSet.coherentIso.{0}.obj (op ⦋1⦌)) :
    (extSet (dirP.obj (idxEdge V)) SSet.coherentIso).obj (idxEdge V) :=
  ((f, e) : (dirP.obj (idxEdge V) ⟶ dirP.obj (idxEdge V)) × SSet.coherentIso.{0}.obj (op ⦋1⦌))

/-- The chain `∅ ⊆ {1}` does not extend along the edge map to `Y_c ⊠ E`: the backward
edge of the walking isomorphism would go to a chain from `{1}` to `∅`. -/
theorem edgeHom_comp_ne (l : extSet (dirP.obj (idxEdge V)) SSet.coherentIso ⟶ chainSet) :
    edgeHom V ≫ l ≠ coyonedaEquiv.symm (strictChain V) := by
  intro hl
  obtain ⟨φ⟩ := V.unop.diffeomorphic
  have hhom : l.app _ (edgeElement V (𝟙 _) SSet.coherentIso.hom.edge) = strictChain V := by
    have h := congrArg (fun α : coyoneda.obj (op (idxEdge V)) ⟶ chainSet => coyonedaEquiv α) hl
    simp only [Equiv.apply_symm_apply] at h
    exact h
  have hnat : ∀ (i : ℕ) (e : SSet.coherentIso.{0}.obj (op ⦋1⦌)),
      l.app _ (edgeElement V (dirP.map (idxCollapse V 0))
        (SSet.coherentIso.map (dirQ.map (idxCollapse V i)) e)) =
      chainSet.map (idxCollapse V i) (l.app _ (edgeElement V (𝟙 _) e)) := by
    intro i e
    refine Eq.trans (congrArg (fun f => l.app _ (edgeElement V f
      (SSet.coherentIso.map (dirQ.map (idxCollapse V i)) e))) ?_)
      (NatTrans.naturality_apply l (idxCollapse V i) (edgeElement V (𝟙 _) e))
    exact (dirP_map_idxCollapse V 0 i).trans (Category.id_comp _).symm
  have hE1 : SSet.coherentIso.{0}.map (dirQ.map (idxCollapse V 0)) SSet.coherentIso.hom.edge =
      SSet.coherentIso.{0}.map (dirQ.map (idxCollapse V 1)) SSet.coherentIso.inv.edge := rfl
  have hE2 : SSet.coherentIso.{0}.map (dirQ.map (idxCollapse V 1)) SSet.coherentIso.hom.edge =
      SSet.coherentIso.{0}.map (dirQ.map (idxCollapse V 0)) SSet.coherentIso.inv.edge := rfl
  have e1 := (hnat 0 SSet.coherentIso.hom.edge).symm.trans
    ((congrArg (fun e => l.app _ (edgeElement V (dirP.map (idxCollapse V 0)) e)) hE1).trans
      (hnat 1 SSet.coherentIso.inv.edge))
  have e2 := (hnat 1 SSet.coherentIso.hom.edge).symm.trans
    ((congrArg (fun e => l.app _ (edgeElement V (dirP.map (idxCollapse V 0)) e)) hE2).trans
      (hnat 0 SSet.coherentIso.inv.edge))
  rw [hhom] at e1 e2
  have v1 := congrArg (fun ζ : chainSet.obj (idxEdge V) => ζ.1 (0 : Fin 2) (φ.symm 0)) e1
  have v2 := congrArg (fun ζ : chainSet.obj (idxEdge V) => ζ.1 (0 : Fin 2) (φ.symm 0)) e2
  simp only [chainSet_map_idxCollapse] at v1 v2
  obtain ⟨z', hz'⟩ : ∃ z', z' = l.app _ (edgeElement V (𝟙 _) SSet.coherentIso.inv.edge) :=
    ⟨_, rfl⟩
  rw [← hz'] at v1 v2
  have hmem := z'.2 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) (φ.symm 0)
    (Eq.mp (congrArg (fun S : Set (Fin 1) => (0 : Fin 1) ∈ S) v2)
      (show (0 : Fin 1) ∈ ({_x | (1 : Fin 2) ≠ 0} : Set (Fin 1)) from by decide))
  exact Eq.mpr (congrArg (fun S : Set (Fin 1) => (0 : Fin 1) ∈ S) v1) hmem rfl

/-- Non-example (smooth): the chains of subset-valued functions in the second direction are
fibrant in the uple structure but not in `C∞Cat⊗_{∞,2}`. The edge `Y_(V, ⟨1⟩, ([0], [1])) →
Y_c ⊠ E` into the walking isomorphism `E` in the second direction is a monomorphism and a
globular weak equivalence, and the chain `∅ ⊆ {1}` does not extend along it. -/
theorem upleFibrations_and_not_globularFibrations_terminal_from_chainFunctionsSmooth :
    SmoothMultisimplicialPresheaf.upleFibrations (Fin 2)
        (terminal.from (chainFunctionsSmooth (Fin 2) 1)) ∧
      ¬ SmoothMultisimplicialPresheaf.globularFibrations 2
        (terminal.from (chainFunctionsSmooth (Fin 2) 1)) := by
  refine ⟨upleFibrations_terminal_from_chainFunctionsSmooth (Fin 2) 1, fun hfib => ?_⟩
  have hlift := hfib _ ⟨injectiveCofibrations_whiskerRight_of_injective _
      (injective_edgeHom_app (op (ExtendedSimplex.cartesianSpace 0))),
    globularWeakEquivalences_whiskerRight_edgeHom (op (ExtendedSimplex.cartesianSpace 0))⟩
  have sq : CommSq
      (Functor.whiskerRight
        (coyonedaEquiv.symm (strictChain (op (ExtendedSimplex.cartesianSpace 0))))
        (Functor.const SimplexCategoryᵒᵖ))
      (Functor.whiskerRight (edgeHom (op (ExtendedSimplex.cartesianSpace 0)))
        (Functor.const SimplexCategoryᵒᵖ))
      (terminal.from (chainFunctionsSmooth (Fin 2) 1)) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨⟨l⟩⟩ := hlift.sq_hasLift sq
  exact edgeHom_comp_ne _ (discHomEquiv _ chainSet l.l)
    ((discHomEquiv_comp _ _).symm.trans (congrArg (discHomEquiv _ chainSet) l.fac_left))

/-- Property (`d = 2`): no globular fibrant replacement fixes the chains of subset-valued
functions in the second direction, although they are fibrant in the uple structure: a value
`RY` is fibrant in `C∞Cat⊗_{∞,2}`, and the chains are not. -/
theorem fibrantReplacement_obj_chainFunctionsSmooth_ne
    (R : SmoothMultisimplicialPresheaf.GlobularFibrantReplacement CartesianSpace.goodOpenCover 2) :
    R.obj.obj (chainFunctionsSmooth (Fin 2) 1) ≠ chainFunctionsSmooth (Fin 2) 1 := fun h =>
  upleFibrations_and_not_globularFibrations_terminal_from_chainFunctionsSmooth.2
    (fibrant_of_obj_eq R h)

end NotFibrant

section NonSmoothChains

open DiscretePresheaf FinPointed

/-- Chains of subsets `S₀ ⊆ S₁ ⊆ ⋯ ⊆ Sₙ` of `{1, …, k}`, as a presheaf of sets on
`Γ × Δ`: the chains of subset-valued functions on the one-point Cartesian space. -/
abbrev chainGamma : FinPointed × SimplexCategoryᵒᵖ ⥤ Type :=
  (Prod.sectR (op (ExtendedSimplex.cartesianSpace 0)) FinPointed).prod (𝟭 SimplexCategoryᵒᵖ) ⋙
    chainFunctions

/-- Example: the chains of subsets, placed in the `j`th simplicial direction, as an object of
`PSh_Δ(Γ × Δ^ι)`: levelwise discrete, constant in the other simplicial directions. -/
def chainGammaMultisimplicial (ι : Type) (j : ι) : GammaMultisimplicialPresheaf ι :=
  (((Prod.fst FinPointed (ι → SimplexCategory)ᵒᵖ).prod'
      (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙
        (Pi.eval (fun _ : ι => SimplexCategory) j).op)) ⋙ chainGamma) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- Example: the chains of subsets in the `j`th direction are a fibrant local object of
`Cat⊗,uple_{∞,d}`: in the `j`th direction they are the nerve of a partial order, in the other
directions they are constant, and a chain of subsets of a disjoint union is a pair of
chains. -/
theorem isLocal_chainGammaMultisimplicial (ι : Type) (j : ι) :
    SimplicialPresheaf.IsLocal (GammaMultisimplicialPresheaf.upleLocalizingSet ι)
      (chainGammaMultisimplicial ι j) := by
  refine ⟨injectiveFibrations_disc _, ?_⟩
  rintro A B s (hs | hs)
  · obtain ⟨k, hk⟩ := (MorphismProperty.iSup_iff _ _).1 hs
    have := full_splitDirection (C := FinPointed) k
    have := essSurj_splitDirection (C := FinPointed) k
    by_cases e : j = k
    · subst e
      refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
        ((𝟭 FinPointed).prod (Multisimplex.restrict ({j}ᶜ : Set ι)).op)
        (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙
          (Pi.eval (fun _ => SimplexCategory) j).op)
        (((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ chainGamma)
        SimplicialPresheaf.rezkLocalizingMaps (fun c A B s hs => ?_) s hk
      have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙
          ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ chainGamma =
          relNerve (SubsetLE (op (ExtendedSimplex.cartesianSpace 0), c.1)) :=
        Functor.ext (fun _ => rfl) fun _ _ θ => by
          refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun i => ?_)
          change subsetFunctions.map (𝟙 (op (ExtendedSimplex.cartesianSpace 0), c.1)) (z.1 _) =
            z.1 _
          rw [subsetFunctions.map_id]
          rfl
      rw [e']
      exact bijective_comp_relNerve_of_rezkLocalizingMaps (subsetLE_trans _)
        (subsetLE_antisymm _) s hs
    · refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
        ((𝟭 FinPointed).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
        (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙
          (Pi.eval (fun _ => SimplexCategory) k).op)
        (Prod.fst _ _ ⋙ ((Prod.fst _ _).prod' (Prod.snd _ _ ⋙
          (Pi.eval (fun _ : ↥({k}ᶜ : Set ι) => SimplexCategory) ⟨j, e⟩).op)) ⋙ chainGamma)
        SimplicialPresheaf.rezkLocalizingMaps (fun c A B s hs => ?_) s hk
      have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙ Prod.fst _ _ ⋙ ((Prod.fst _ _).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ : ↥({k}ᶜ : Set ι) => SimplexCategory) ⟨j, e⟩).op)) ⋙
            chainGamma =
          (Functor.const SimplexCategoryᵒᵖ).obj
            (chainGamma.obj (c.1, op (c.2.unop ⟨j, e⟩))) :=
        Functor.ext (fun _ => rfl) fun _ _ _ => by
          simp only [Functor.const_obj_obj, Functor.const_obj_map]
          exact chainGamma.map_id _
      rw [e']
      exact bijective_comp_of_rezkLocalizingMaps _ s hs
  · have := full_snd_prod'_fst FinPointed (ι → SimplexCategory)ᵒᵖ
    have := essSurj_snd_prod'_fst FinPointed (ι → SimplexCategory)ᵒᵖ
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ) (Prod.fst FinPointed (ι → SimplexCategory)ᵒᵖ)
      (((Prod.snd _ _).prod' (Prod.fst _ _ ⋙ (Pi.eval (fun _ : ι => SimplexCategory) j).op)) ⋙
        chainGamma)
      GammaObject.localizingMaps
      (fun c _ _ s hs => bijective_comp_of_gammaLocalizingMaps _
        (fun k l => bijective_chainFunctions_collapse (op (ExtendedSimplex.cartesianSpace 0))
          (op (c.unop j)) k l)
        (nonempty_unique_chainFunctions_zero (op (ExtendedSimplex.cartesianSpace 0))
          (op (c.unop j))) s hs) s hs

/-- The chains of subsets in the second direction do not see the non-smooth globular
map `Y_⟨1⟩ ⊠ ψ_([0], [1])` as a weak equivalence: the chain `∅ ⊆ {1}` over `([0], [1])` does
not come from a chain of length zero. -/
theorem not_weakEquivalences_mappingSpacePrecomp_chainGammaMultisimplicial :
    ¬ SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
      (reprMap (Prod.mkHom (𝟙 (FinPointed.of 1)) (Multisimplex.toGlobularize (bi 0 1)).op :
        ((FinPointed.of 1, op (Multisimplex.globularize (bi 0 1))) :
          FinPointed × (Multisimplex 2)ᵒᵖ) ⟶ (FinPointed.of 1, op (bi 0 1))))
      (chainGammaMultisimplicial (Fin 2) 1)) := by
  intro h
  obtain ⟨φ⟩ := (ExtendedSimplex.cartesianSpace 0).diffeomorphic
  have hsurj := ((weakEquivalences_mappingSpacePrecomp_coyoneda_iff _ _).1 h).2
  obtain ⟨z₀, hz₀⟩ := hsurj
    (⟨fun i _ => ({_x | i ≠ 0} : Set (Fin 1)), fun i i' hii' _ x hx hi' =>
      hx (le_antisymm (hi' ▸ hii') (Fin.zero_le i))⟩ :
      chainFunctions.obj ((op (ExtendedSimplex.cartesianSpace 0), FinPointed.of 1),
        op (bi 0 1 1)))
  have e := chainFunctions_map_eq_of_len_eq_zero
    (((Prod.sectR (op (ExtendedSimplex.cartesianSpace 0)) FinPointed).prod
      (𝟭 SimplexCategoryᵒᵖ)).map
      (((Prod.fst FinPointed (Multisimplex 2)ᵒᵖ).prod'
        (Prod.snd FinPointed (Multisimplex 2)ᵒᵖ ⋙
          (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op)).map
        (Prod.mkHom (𝟙 (FinPointed.of 1)) (Multisimplex.toGlobularize (bi 0 1)).op :
          ((FinPointed.of 1, op (Multisimplex.globularize (bi 0 1))) :
            FinPointed × (Multisimplex 2)ᵒᵖ) ⟶ (FinPointed.of 1, op (bi 0 1)))))
    (by
      change (Multisimplex.globularize (bi 0 1) 1).len = 0
      rw [globularize_zero_one]
      rfl) z₀ (0 : Fin 2) (1 : Fin 2) (φ.symm 0)
  have e' : ({_x | (0 : Fin 2) ≠ 0} : Set (Fin 1)) = {_x | (1 : Fin 2) ≠ 0} :=
    ((congrFun (congrFun (congrArg Subtype.val hz₀) (0 : Fin 2)) (φ.symm 0)).symm.trans
      e).trans (congrFun (congrFun (congrArg Subtype.val hz₀) (1 : Fin 2)) (φ.symm 0))
  exact (Set.ext_iff.1 e' 0).2 (by decide) rfl

/-- Non-example: the non-smooth globular map `Y_⟨1⟩ ⊠ ψ_([0], [1])` is a weak equivalence of
`Cat⊗_{∞,2}` but not of `Cat⊗,uple_{∞,2}`: also without the site of Cartesian spaces, the
globular structure inverts strictly more maps than the uple one. -/
theorem nonSmooth_globularWeakEquivalences_and_not_upleWeakEquivalences_reprMap :
    GammaMultisimplicialPresheaf.globularWeakEquivalences 2
        (reprMap (Prod.mkHom (𝟙 (FinPointed.of 1)) (Multisimplex.toGlobularize (bi 0 1)).op :
          ((FinPointed.of 1, op (Multisimplex.globularize (bi 0 1))) :
            FinPointed × (Multisimplex 2)ᵒᵖ) ⟶ (FinPointed.of 1, op (bi 0 1)))) ∧
      ¬ GammaMultisimplicialPresheaf.upleWeakEquivalences (Fin 2)
        (reprMap (Prod.mkHom (𝟙 (FinPointed.of 1)) (Multisimplex.toGlobularize (bi 0 1)).op :
          ((FinPointed.of 1, op (Multisimplex.globularize (bi 0 1))) :
            FinPointed × (Multisimplex 2)ᵒᵖ) ⟶ (FinPointed.of 1, op (bi 0 1)))) :=
  ⟨nonSmooth_globularLocalizers_le 2 _ (reprMap_mem_globularLocalizers _ _ (bi 0 1)),
    fun h => not_weakEquivalences_mappingSpacePrecomp_chainGammaMultisimplicial
      (h _ (isLocal_chainGammaMultisimplicial (Fin 2) 1))⟩

end NonSmoothChains

section NonSmoothCompleteness

/-- Non-example (completeness): in the `j`th direction the nerve of the indiscrete groupoid on
the subsets of `{1, …, k}` is a special Segal Γ-space that is not complete, and so it is not a
local object of `Cat⊗,uple_{∞,d}`: two different subsets are isomorphic, and the map
`N(J) → Y_[0]` does not see it. -/
theorem not_isLocal_indiscreteSubsetsIn (ι : Type) (j : ι) :
    ¬ SimplicialPresheaf.IsLocal (GammaMultisimplicialPresheaf.upleLocalizingSet ι)
      (DiscretePresheaf.indiscreteSubsetsIn ι j) := by
  intro h
  obtain ⟨A, B, s, hs, hns⟩ :=
    DiscretePresheaf.not_weakEquivalences_mappingSpacePrecomp_indiscreteSubsets ι j
  refine hns (h.2 s (Or.inl ?_))
  exact (MorphismProperty.iSup_iff _ _).2 ⟨j, hs⟩

/-- The same object is not a local object of `Cat⊗_{∞,d}` either. -/
theorem not_isLocal_globular_indiscreteSubsetsIn (d : ℕ) (j : Fin d) :
    ¬ SimplicialPresheaf.IsLocal (GammaMultisimplicialPresheaf.upleLocalizingSet (Fin d) ⊔
      Multisimplex.globularGenerators FinPointed d)
      (DiscretePresheaf.indiscreteSubsetsIn (Fin d) j) :=
  fun h => not_isLocal_indiscreteSubsetsIn (Fin d) j ⟨h.1, fun _ _ s hs => h.2 s (Or.inl hs)⟩

/-- It fails, as we formalise it, for completeness alone: it sees Segal's maps in every direction, and Segal's
Γ-maps, as weak equivalences of mapping spaces. -/
theorem segal_special_indiscreteSubsetsIn (ι : Type) (j : ι)
    ⦃A B : GammaMultisimplicialPresheaf ι⦄ (s : A ⟶ B)
    (hs : ((⨆ k : ι, MorphismProperty.externalProducts
      ((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
      (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op) discreteCorepr
      (MorphismProperty.ofHoms fun p : ℕ × ℕ =>
        SimplicialPresheaf.deltaSegalLocalizer p.1 p.2)) ⊔
      MorphismProperty.externalProducts (Prod.snd _ _) (Prod.fst _ _) discreteCorepr
        GammaObject.localizingMaps) s) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp s
      (DiscretePresheaf.indiscreteSubsetsIn ι j)) :=
  DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_indiscreteSubsets ι j s hs

end NonSmoothCompleteness

end SmoothDCategoryGlobularSanity

end CategoryTheory

