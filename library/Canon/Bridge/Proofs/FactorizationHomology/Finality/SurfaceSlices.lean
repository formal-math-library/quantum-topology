import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Bridge.Proofs.FactorizationHomology.Finality.PartFibration
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SingularCover
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageMonoidal
import Canon.FactorizationHomology.SurfaceDisks

/-!
# Slices of the coherent nerve of surfaces

Composition with an embedding identifies the embeddings into its source, as spaces, with those
into its target landing in its image.  So in the slice over a surface the simplices whose maps
to the last vertex land in the image of an embedding are those factoring through it.

## Main definitions

* `FactorizationHomology.Surface.Cat`, `FactorizationHomology.Surface.nerveVertex`
* `FactorizationHomology.Surface.embeddingArrow`, `FactorizationHomology.Surface.rangePart`

## Main results

* `FactorizationHomology.Surface.continuous_of_continuous_comp`
* `FactorizationHomology.Surface.rangePart_eq_factorPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory Topology
open InfinityCat.OperadicNerve (Objects)
open SSet.coneSlice (Arrow point factorPart)

universe u

noncomputable section

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- The simplicial category of surfaces and spaces of embeddings. -/
abbrev Cat (s : Bool) : Type (u + 1) :=
  Objects (Surface.continuous_comp.{u} s)

/-- A surface as an object of the simplicial category of surfaces. -/
def toCat (M : Surface.{u} s) : Cat.{u} s := M

/-- A surface as a vertex of the coherent nerve. -/
def nerveVertex (M : Surface.{u} s) : (SimplicialNerve (Cat.{u} s)) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Cat.{u} s)).app _ (nerveEquiv.symm (toCat M))

/-- The vertices at disjoint unions of planes. -/
def IsDiskVertex (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) : Prop :=
  IsDiskUnion (s := s) false (point (C := Cat.{u} s) z)

/-- A family of embeddings is continuous once its composite with an embedding is. -/
theorem continuous_of_continuous_comp {D N M : Surface.{u} s} (g : N ⟶ M)
    {T : Type*} [TopologicalSpace T] (x : T → (D ⟶ N))
    (h : Continuous fun t => x t ≫ g) : Continuous x := by
  cases s with
  | true =>
    have he : Continuous fun q : T × D => Hom.toContinuousMap (x q.1 ≫ g) q.2 :=
      continuous_eval.comp ((((FramedEmbedding.continuous_toContinuousMap D M).comp h).comp
        continuous_fst).prodMk continuous_snd)
    have hm : Continuous fun q : T × D => FramedEmbedding.toContinuousMap (x q.1) q.2 :=
      (Hom.isOpenEmbedding g).isInducing.continuous_iff.2 he
    refine Continuous.subtype_mk (Continuous.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ hm)
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) fun t => (x t).2
    have h₁ : Continuous fun q : T × (D × unitInterval) =>
        FramedEmbedding.homotopy (x q.1 ≫ g) q.2 :=
      continuous_eval.comp ((((FramedEmbedding.continuous_homotopy D M).comp h).comp
        continuous_fst).prodMk continuous_snd)
    have h₂ : Continuous fun q : T × (D × unitInterval) =>
        (FramedEmbedding.homotopy g
          (FramedEmbedding.toContinuousMap (x q.1) q.2.1, q.2.2))⁻¹ :=
      ((FramedEmbedding.homotopy g).continuous.comp ((hm.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))).inv
    exact (h₂.mul h₁).congr fun q => inv_mul_cancel_left _ _
  | false =>
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
      fun t => (x t).2
    refine (Hom.isOpenEmbedding g).isInducing.continuous_iff.2 ?_
    exact continuous_eval.comp
      (((continuous_subtype_val.comp h).comp continuous_fst).prodMk continuous_snd)

/-- An embedding as an arrow that cancels. -/
def embeddingArrow {N M : Surface.{u} s} (g : N ⟶ M) : Arrow (toCat M) where
  obj := toCat N
  hom := g
  injective X L f f' h := by
    refine Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)
    have h' := congrArg (fun z => Objects.simplexMap z t) h
    simp only [Objects.simplexMap_sComp] at h'
    have := mono_of_hom g
    exact (cancel_mono g).1 h'

/-- The embeddings landing in a set. -/
def rangeSet (D : Surface.{u} s) {M : Surface.{u} s} (U : Set M) : Set (D ⟶ M) :=
  {f | Set.range (Hom.toContinuousMap f) ⊆ U}

/-- The simplices of maps landing in a set. -/
def rangePart {M : Surface.{u} s} (U : Set M) (A : Cat.{u} s) :
    (sHom A (toCat M)).Subcomplex :=
  TopCat.singPart (TopCat.of (A ⟶ toCat M)) (rangeSet (A : Surface.{u} s) U)

theorem rangePart_mono {M : Surface.{u} s} {U V : Set M} (h : U ⊆ V) (A : Cat.{u} s) :
    rangePart U A ≤ rangePart V A :=
  TopCat.singPart_mono fun _ hf => Set.Subset.trans hf h

/-- Landing in the image of an embedding is factoring through it. -/
theorem rangePart_eq_factorPart {N M : Surface.{u} s} (g : N ⟶ M) {U : Set M}
    (hg : Set.range (Hom.toContinuousMap g) = U) :
    rangePart U = factorPart (embeddingArrow g) := by
  subst hg
  suffices key : ∀ A : Surface.{u} s, rangePart (Set.range (Hom.toContinuousMap g)) (toCat A) =
      factorPart (embeddingArrow g) (toCat A) from funext key
  intro A
  refine Subfunctor.ext (funext fun L => Set.ext fun f => ⟨fun hf => ?_, ?_⟩)
  · let F : C(stdSimplex ℝ (Fin (L.unop.len + 1)), A ⟶ M) := Objects.simplexMap f
    choose j hj using fun t => exists_comp_eq_of_range_subset g (F t) (hf t)
    have hc : Continuous j := continuous_of_continuous_comp g j <| by
      simp only [hj]
      exact F.continuous
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (toCat A ⟶ toCat N)) L).symm ⟨j, hc⟩,
      Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)⟩
    refine (Objects.simplexMap_sComp _ _ t).trans ?_
    rw [Objects.simplexMap_constSimplex]
    refine Eq.trans ?_ (hj t)
    exact congrArg (fun k => k ≫ g) (congrArg (fun z : C(_, _) => z t)
      ((TopCat.toSSetObjEquiv (TopCat.of (toCat A ⟶ toCat N)) L).apply_symm_apply ⟨j, hc⟩))
  · rintro ⟨f', rfl⟩ t
    refine Set.mem_of_eq_of_mem ((Objects.simplexMap_sComp _ _ t).trans
      (congrArg (Objects.simplexMap f' t ≫ ·) (Objects.simplexMap_constSimplex _ L t))) ?_
    let j : A ⟶ N := Objects.simplexMap f' t
    show Set.range (Hom.toContinuousMap (j ≫ g)) ⊆ _
    rw [Hom.toContinuousMap_comp]
    rw [ContinuousMap.coe_comp]
    exact Set.range_comp_subset_range _ _

end FactorizationHomology.Surface
