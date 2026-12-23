/-
The spaces of embedded bordisms are the classifying spaces of the groupoids of bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Contraction
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.StrImage
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.ArrowRows

/-!
# The spaces of embedded bordisms are classifying spaces

The bordisms of a level of the `d`-uple simplicial space of structured bordisms form, in families
over simplices, a simplicial groupoid: its morphisms are the diffeomorphisms that keep the structure
and the parts over the intervals.  The level is weakly equivalent to the classifying space of this
groupoid.

## Main definitions

* `HigherBord.strKind F E n d k`: the kind of families of bordisms with an `(X, E)`-structure.
* `HigherBord.PBordStr.toClassifying`: the map from a level to the classifying space.

## Main results

* `HigherBord.PBordStr.isWeakEquivalence_toClassifying`
-/

open Bundle CategoryTheory Opposite Simplicial Set
open AdditionalLemmas.SegalCompletion (toDiag isWeakEquivalence_toDiag)

noncomputable section

namespace HigherBord

namespace GraphInf

variable {d l : ℕ} {X F : Type} {E : X → Type}

/-- The graphs of structured families among the graphs of chains of isomorphisms. -/
def chainEquiv (d l : ℕ) : GraphInf F E d l ≃ ChainPoint Unit (TotalSpace F E) d 0 l where
  toFun z := ((fun _ => ((z.1.1.1, z.1.1.2.1), fun _ => z.1.2), z.1.1.2.2), z.2)
  invFun w := ((((w.1.1 0).1.1, (w.1.1 0).1.2, w.1.2), (w.1.1 0).2 ()), w.2)
  left_inv _ := rfl
  right_inv w := Prod.ext (Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]) rfl) rfl

theorem mem_image_chainEquiv (S : Set (GraphInf F E d l))
    (z : ChainPoint Unit (TotalSpace F E) d 0 l) :
    z ∈ chainEquiv d l '' S ↔ (chainEquiv d l).symm z ∈ S := by
  rw [Equiv.image_eq_preimage_symm, mem_preimage]

end GraphInf

variable {r d l : ℕ} {X : Type} [TopologicalSpace X] (F : Type)
  [NormedAddCommGroup F] [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] (n : ℕ)

/-- The families of bordisms with an `(X, E)`-structure, as a function of the vertical vectors. -/
def strKind (d : ℕ) (k : Fin d → ℕ) : FamilyKind n d k Unit (TotalSpace F E) where
  Mem {r l} σ f := ∃ (τ : StrSimplex F E r n d k l) (h : τ.toPBordSimplex = σ),
    ∀ q, f q = τ.total ⟨(q.1.1, q.1.2 ()), h ▸ q.2.1, h ▸ q.2.2 ()⟩
  spatial := by
    rintro r l m _ f ⟨τ, rfl, hf⟩ e
    exact ⟨τ.spatial e, rfl, fun q => hf _⟩

namespace StableStrSimplex

variable {F E n}

/-- A family of structured bordisms as a chain of no isomorphisms. -/
def toChain {k : Fin d → ℕ} (p : StableStrSimplex F E n d k l) : (strKind F E n d k).Chain 0 l :=
  ⟨(p.1.1, GraphInf.chainEquiv d l '' p.1.2), by
    obtain ⟨r, σ, hI, hG⟩ := p.2
    refine ⟨r, σ.toPBordSimplex, fun q => σ.total ⟨(q.1.1, q.1.2 ()), q.2.1, q.2.2 ()⟩, _, _,
      ⟨σ, rfl, fun _ => rfl⟩, fun _ => isReembedding_extend σ.toPBordSimplex, hI, ?_⟩
    rw [← hG]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨⟨(q.1.1, q.1.2 ()), q.2.1, q.2.2 ()⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨⟨(q.1.1, fun _ => q.1.2), q.2.1, fun _ => q.2.2⟩, rfl⟩⟩

/-- Every chain of no isomorphisms is a family of structured bordisms. -/
theorem bijective_toChain (k : Fin d → ℕ) :
    Function.Bijective (toChain : StableStrSimplex F E n d k l → _) := by
  refine ⟨fun p q h => Subtype.ext (Prod.ext (congrArg (fun c => c.1.1) h)
    ((GraphInf.chainEquiv d l).injective.image_injective (congrArg (fun c => c.1.2) h))),
    fun c => ?_⟩
  obtain ⟨r, _, f, φ, φ', ⟨σ, rfl, hf⟩, hφ, hI, hG⟩ := c.2
  obtain ⟨R, τ, hτI, hτ⟩ := σ.exists_graphInf_image (hφ 0)
  refine ⟨⟨(τ.I, τ.graphInf), R, τ, rfl, rfl⟩, Subtype.ext (Prod.ext (hτI.trans hI) ?_)⟩
  rw [← hG]
  change GraphInf.chainEquiv d l '' τ.graphInf = _
  rw [hτ]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨⟨(q.1.1, fun _ => q.1.2), q.2.1, fun _ => q.2.2⟩, Prod.ext (Prod.ext ?_ rfl) (hf _)⟩
    exact funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  · rintro ⟨q, rfl⟩
    refine ⟨_, ⟨⟨(q.1.1, q.1.2 ()), q.2.1, q.2.2 ()⟩, rfl⟩, Prod.ext (Prod.ext ?_ rfl) (hf _).symm⟩
    exact funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

end StableStrSimplex

namespace PBordStr

variable (K : (Fin d → SimplexCategory)ᵒᵖ)

/-- The families of structured bordisms of a level are the objects of the groupoid. -/
def toObjects : (PBordStr F E n d).obj K ⟶
    (strKind F E n d fun i => (K.unop i).len).nerve.obj (op ⦋0⦌) where
  app l := TypeCat.ofHom StableStrSimplex.toChain
  naturality l m e := by
    ext p : 3
    refine Subtype.ext (Prod.ext rfl (Set.ext fun z => ?_))
    exact (GraphInf.mem_image_chainEquiv _ z).trans (GraphInf.mem_image_chainEquiv p.1.2
      ((z.1.1, ExtSimplex.map e.unop.toOrderHom z.1.2), z.2)).symm

/-- The map from a level of the space of structured bordisms to the classifying space of the
groupoid of its bordisms. -/
def toClassifying : (PBordStr F E n d).obj K ⟶
    CobordismProgram.Bisimplicial.diag.obj (strKind F E n d fun i => (K.unop i).len).nerve :=
  toObjects F E n K ≫ toDiag.app (strKind F E n d fun i => (K.unop i).len).nerve

/-- **The spaces of embedded bordisms are classifying spaces**: every level of the `d`-uple
simplicial space of bordisms with an `(X, E)`-structure is weakly equivalent to the classifying
space of the groupoid of these bordisms and of the diffeomorphisms that keep the structure and the
parts over the intervals. -/
theorem isWeakEquivalence_toClassifying : HigherCat.IsWeakEquivalence (toClassifying F E n K) := by
  have : IsIso (toObjects F E n K) := by
    have : ∀ l, IsIso ((toObjects F E n K).app l) := fun l =>
      (isIso_iff_bijective _).2 (StableStrSimplex.bijective_toChain _)
    exact NatIso.isIso_of_isIso_app _
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_toDiag fun N => (strKind F E n d _).isWeakEquivalence_nerve_map N)

end PBordStr

end HigherBord

end
