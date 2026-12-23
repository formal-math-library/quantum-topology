import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.MonoidalTransports
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.InfinityCat.SiftedColimitPreservation
import Canon.InfinityCat.SiftedColimits
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Sifted colimits of algebras

When the fibres of a monoidal infinity-category have colimits of a shape and the functors
associated to its edges preserve them, algebra objects have these colimits, computed on the
underlying objects; in a presentably symmetric monoidal infinity-category this applies to small
sifted shapes, for associative and for commutative algebras (Lurie, *Higher algebra*,
Corollary 3.2.3.2).

## Main results

* `InfinityCat.algebraObjects_colimits`, `InfinityCat.commutativeAlgebras_colimits`
* `InfinityCat.preservesSiftedColimits_associativeAlgebraForget`
* `InfinityCat.preservesSiftedColimits_commutativeAlgebraForget`
* `InfinityCat.hasSiftedColimits_commutativeAlgebras`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {L : SSet.{u}}

open relativeCones in
/-- Sections cut out by coCartesian edges have the colimits of a shape which the fibres have and
some associated functors preserve, and evaluation at each vertex preserves them. -/
theorem fullSections_colimits {K X : SSet.{u}} {D : Type u} [Category.{0} D] {q : X ⟶ nerve D}
    {u : K ⟶ nerve D} {P : Set (((ihom K).obj X) _⦋0⦌)} {E : Set (K _⦋1⦌)}
    (hq : IsCoCartesianFibration q) (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : (nerve D) _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e))) :
    HasColimitsOfShape L (fullSections q u P : SSet.{u}) ∧
      ∀ k, PreservesColimitsOfShape L (fullSectionsValue q u P k) := by
  have hT := fun c hc h₀ => isColimitInFibre_of_isCoCartesianPath (L := L) hq hF c hc h₀
  refine ⟨fun d => ?_, preservesColimitsOfShape_fullSectionsValue hq hT
    (exists_isColimitInFibre hcol) hP⟩
  obtain ⟨h, x, hd, hh, -⟩ :=
    exists_isColimitCocone_fullSections hq hT (exists_isColimitInFibre hcol) hP d
  exact ⟨h, x, hd, hh⟩

/-- Colimits of algebras in a monoidal infinity-category are computed on underlying objects. -/
theorem algebraObjects_colimits {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    (hp : IsCoCartesianFibration p) (hcol : ∀ s, HasColimitsOfShape L (fibre p s : SSet.{u}))
    (hF : ∀ {s t : (NDelta.{u} 1) _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape L F) :
    HasColimitsOfShape L (algebraObjects p) ∧ PreservesColimitsOfShape L (algebraForget p) := by
  let q : C ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  obtain ⟨h₁, h₂⟩ := fullSections_colimits (q := q) (u := 𝟙 _)
    (P := {x | IsDeltaAlg (𝟙 (NDelta.{u} 1)) p ((homVertexEquiv (NDelta.{u} 1) C).symm x)})
    (E := {e | IsCoCartesianEdge (𝟙 (NDelta.{u} 1)) e ∧ NDelta.IsInertEdge e}) hp hcol hF
    (fun v hv => ⟨fun h e he => h.2 e he.1 he.2, fun h =>
      ⟨(homVertexEquiv _ _).injective ((congrArg (((ihom _).map q).app _)
        ((homVertexEquiv _ C).apply_symm_apply v)).trans ((vertex_mem_fibre_iff _ _ _).1 hv)),
        fun e he he' => h e ⟨he, he'⟩⟩⟩)
  refine ⟨h₁, ?_⟩
  have e : algebraForget p = fullSectionsValue q (𝟙 _)
      {x | IsDeltaAlg (𝟙 (NDelta.{u} 1)) p ((homVertexEquiv (NDelta.{u} 1) C).symm x)}
      (NDelta.corolla 1) := by
    ext m x
    rfl
  rw [e]
  exact h₂ (NDelta.corolla 1)

/-- Colimits of commutative algebras are computed on underlying objects. -/
theorem commutativeAlgebras_colimits {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : NFin.{u} _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F) :
    HasColimitsOfShape L (commutativeAlgebras q) ∧
      PreservesColimitsOfShape L (commutativeAlgebraForget q) := by
  let q' : V ⟶ nerve FinPtd.{u} := q
  have hsec : ∀ v ∈ (sections q' (𝟙 _)).obj (op ⦋0⦌),
      (homVertexEquiv _ V).symm v ≫ q = 𝟙 NFin.{u} := fun v hv =>
    (homVertexEquiv _ _).injective ((congrArg (((ihom _).map q').app _)
      ((homVertexEquiv _ V).apply_symm_apply v)).trans ((vertex_mem_fibre_iff _ _ _).1 hv))
  obtain ⟨h₁, h₂⟩ := fullSections_colimits (q := q') (u := 𝟙 _)
    (P := {x | IsOperadMap (𝟙 NFin.{u}) q ((homVertexEquiv NFin.{u} V).symm x)})
    (E := {e | IsInertEdgeOver (𝟙 NFin.{u}) e}) hq hcol hF
    (fun v hv => ⟨fun h e he => (h.2 e he).2, fun h => ⟨hsec v hv, fun e he =>
      ⟨(congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => NFin.IsInertEdge (φ.app _ e)) (hsec v hv)).mpr he.1,
        h e he⟩⟩⟩)
  refine ⟨h₁, ?_⟩
  have e : commutativeAlgebraForget q = fullSectionsValue q' (𝟙 _)
      {x | IsOperadMap (𝟙 NFin.{u}) q ((homVertexEquiv NFin.{u} V).symm x)} (NFin.pt 1) := by
    ext m x
    rfl
  rw [e]
  exact h₂ (NFin.pt 1)

variable {C : SymmetricMonoidalInfinityCategory.{u}} (hC : C.IsPresentablySymmetricMonoidal.{w})

include hC

/-- Associative algebras in a presentably symmetric monoidal infinity-category have small sifted
colimits, and the forgetful map preserves them. -/
theorem associativeAlgebras_siftedColimits (hKs : ∀ n, Small.{w} (L.obj n)) (hK : IsSifted L) :
    HasColimitsOfShape L (algebraObjects (associativeMonoidal C.proj)) ∧
      PreservesColimitsOfShape L (associativeAlgebraForget C.proj) := by
  obtain ⟨hcol, hF⟩ := hC.associative hKs hK
  have hp := (@isDeltaMonoidal_associativeMonoidal _ C.proj
    C.isSymmetricMonoidal).isCoCartesianFibration
  obtain ⟨h₁, h₂⟩ := algebraObjects_colimits hp hcol hF
  have := isIso_associativeUnderlying C.proj
  refine ⟨h₁, fun h x hh => ?_⟩
  have e := preservesColimitsOfShape_of_isIso (associativeUnderlying C.proj) _ _ (h₂ h x hh)
  rw [Category.assoc] at e
  exact e

/-- Commutative algebras in a presentably symmetric monoidal infinity-category have small sifted
colimits, and the forgetful map preserves them. -/
theorem commutativeAlgebras_siftedColimits (hKs : ∀ n, Small.{w} (L.obj n)) (hK : IsSifted L) :
    HasColimitsOfShape L (commutativeAlgebras C.proj) ∧
      PreservesColimitsOfShape L (commutativeAlgebraForget C.proj) :=
  commutativeAlgebras_colimits C.isSymmetricMonoidal.isCoCartesianFibration
    (hC.fibre_colimits hKs) fun f => by
      obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor f
      exact ⟨F, hF, hC.preservesColimitsOfShape hKs hK f hF⟩

omit hC in
/-- A map of quasicategories preserves small sifted colimits when it carries their colimit
cylinders to colimit cylinders. -/
theorem preservesSiftedColimits_of_cylinders {X Y : SSet.{u}} [Quasicategory Y] {F : X ⟶ Y}
    (hX : X.Quasicategory)
    (h : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K → PreservesColimitsOfShape K F) :
    PreservesSiftedColimits.{w} F := fun K hKs hK _ c hc =>
  (mapsToColimit_iff_isColimitCocone F c).2 (h K hKs hK _ _ (isColimitCocone_of_sset hc))

/-- The forgetful map of associative algebras preserves small sifted colimits. -/
theorem preservesSiftedColimits_associativeAlgebraForget
    (hX : Quasicategory (algebraObjects (associativeMonoidal C.proj))) :
    PreservesSiftedColimits.{w} (associativeAlgebraForget C.proj) := by
  obtain ⟨_, -⟩ := hC.1
  exact preservesSiftedColimits_of_cylinders hX fun K hKs hK =>
    (associativeAlgebras_siftedColimits hC hKs hK).2

/-- The forgetful map of commutative algebras preserves small sifted colimits. -/
theorem preservesSiftedColimits_commutativeAlgebraForget
    (hX : Quasicategory (commutativeAlgebras C.proj)) :
    PreservesSiftedColimits.{w} (commutativeAlgebraForget C.proj) := by
  obtain ⟨_, -⟩ := hC.1
  exact preservesSiftedColimits_of_cylinders hX fun K hKs hK =>
    (commutativeAlgebras_siftedColimits hC hKs hK).2

/-- Commutative algebras in a presentably symmetric monoidal infinity-category have all small
sifted colimits. -/
theorem hasSiftedColimits_commutativeAlgebras [Quasicategory (commutativeAlgebras C.proj)] :
    HasSiftedColimits.{w} (commutativeAlgebras C.proj : SSet.{u}) := fun K hKs hK p => by
  obtain ⟨h, x, hp, hh⟩ := (commutativeAlgebras_siftedColimits hC hKs hK).1 p
  obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq h x hp hh.choose
  exact ⟨c, hh.sset⟩

end InfinityCat
