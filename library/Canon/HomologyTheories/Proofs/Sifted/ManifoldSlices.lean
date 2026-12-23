import Canon.HomologyTheories.Proofs.Model.Category
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Bridge.Proofs.FactorizationHomology.Finality.PartFibration
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SingularCover

/-!
# Slices of the coherent nerve of finitary manifolds

Composition with a topological embedding is an embedding of spaces of embeddings, whose image
consists of the embeddings that land in its image.  Hence, in the slice over a manifold, landing
in the image of an embedding is the same as factoring through it.

## Main definitions

* `HomologyTheories.MfldCat.Objs`, `HomologyTheories.MfldCat.nerveVertex`,
  `HomologyTheories.MfldCat.IsNerveDiskVertex`
* `HomologyTheories.MfldCat.embeddingArrow`, `HomologyTheories.MfldCat.rangePart`

## Main results

* `HomologyTheories.MfldCat.rangePart_eq_factorPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory Topology
open InfinityCat.OperadicNerve (Objects)
open SSet.coneSlice (Arrow point factorPart)

universe u

noncomputable section

namespace HomologyTheories

namespace MfldCat

variable {n : ℕ}

/-- A family of embeddings is continuous once its composite with an embedding is. -/
theorem continuous_of_continuous_comp {D N M : MfldCat.{u} n} (g : N ⟶ M) {T : Type*}
    [TopologicalSpace T] (x : T → (D ⟶ N)) (h : Continuous fun t => x t ≫ g) : Continuous x :=
  continuous_iff.2 <| ((ContinuousMap.isInducing_postcomp g.1 g.2.isInducing).continuous_iff).2
    (continuous_iff.1 h)

/-- The simplicial category of manifolds of dimension `n` and spaces of embeddings. -/
abbrev Objs (n : ℕ) : Type (u + 1) :=
  Objects (C := MfldCat.{u} n) MfldCat.continuous_comp

/-- A manifold as an object of the simplicial category of manifolds. -/
def toObjs (M : MfldCat.{u} n) : Objs.{u} n := M

/-- A manifold as a vertex of the coherent nerve. -/
def nerveVertex (M : MfldCat.{u} n) : (SimplicialNerve (Objs.{u} n)) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Objs.{u} n)).app _ (nerveEquiv.symm (toObjs M))

/-- The manifold at a vertex of the coherent nerve. -/
abbrev manifoldAt (z : (SimplicialNerve (Objs.{u} n)) _⦋0⦌) : MfldCat.{u} n :=
  point (C := Objs.{u} n) z

/-- The vertices at disjoint unions of finitely many copies of `ℝ^n`. -/
def IsNerveDiskVertex (z : (SimplicialNerve (Objs.{u} n)) _⦋0⦌) : Prop :=
  IsDiskUnion (manifoldAt z)

/-- An embedding as an arrow that cancels. -/
def embeddingArrow {N M : MfldCat.{u} n} (g : N ⟶ M) : Arrow (toObjs M) where
  obj := toObjs N
  hom := g
  injective X L f f' h := by
    refine Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)
    have h' := congrArg (fun z => Objects.simplexMap z t) h
    simp only [Objects.simplexMap_sComp] at h'
    exact Subtype.ext ((ContinuousMap.cancel_left g.2.injective).1 (congrArg Subtype.val h'))

/-- The simplices of maps landing in a set. -/
def rangePart {M : MfldCat.{u} n} (U : Set M) (A : Objs.{u} n) :
    (sHom A (toObjs M)).Subcomplex :=
  TopCat.singPart (TopCat.of (A ⟶ toObjs M)) {f | Set.range f.1 ⊆ U}

/-- The maps landing in a set land in every larger one. -/
theorem rangePart_mono {M : MfldCat.{u} n} {U V : Set M} (h : U ⊆ V) (A : Objs.{u} n) :
    rangePart U A ≤ rangePart V A :=
  TopCat.singPart_mono fun _ hf => Set.Subset.trans hf h

/-- Landing in the image of an embedding is factoring through it. -/
theorem rangePart_eq_factorPart {N M : MfldCat.{u} n} (g : N ⟶ M) {U : Set M}
    (hg : Set.range g.1 = U) :
    rangePart U = factorPart (embeddingArrow g) := by
  subst hg
  suffices key : ∀ A : MfldCat.{u} n, rangePart (Set.range g.1) (toObjs A) =
      factorPart (embeddingArrow g) (toObjs A) from funext key
  intro A
  refine Subfunctor.ext (funext fun L => Set.ext fun f => ⟨fun hf => ?_, ?_⟩)
  · let F : C(stdSimplex ℝ (Fin (L.unop.len + 1)), A ⟶ M) := Objects.simplexMap f
    choose j hj using fun t => exists_comp_eq_of_range_subset g (F t) (hf t)
    have hc : Continuous j := continuous_of_continuous_comp g j <| by
      simp only [hj]
      exact F.continuous
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (toObjs A ⟶ toObjs N)) L).symm ⟨j, hc⟩,
      Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)⟩
    refine (Objects.simplexMap_sComp _ _ t).trans ?_
    rw [Objects.simplexMap_constSimplex]
    refine Eq.trans ?_ (hj t)
    exact congrArg (· ≫ g) (congrArg (fun z : C(_, _) => z t)
      ((TopCat.toSSetObjEquiv (TopCat.of (toObjs A ⟶ toObjs N)) L).apply_symm_apply ⟨j, hc⟩))
  · rintro ⟨f', rfl⟩ t
    refine Set.mem_of_eq_of_mem ((Objects.simplexMap_sComp _ _ t).trans
      (congrArg (Objects.simplexMap f' t ≫ ·) (Objects.simplexMap_constSimplex _ L t))) ?_
    exact Set.range_comp_subset_range _ g.1

end MfldCat

end HomologyTheories
