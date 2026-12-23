/-
Spaces of topological embeddings and the parts landing in given subsets.
-/
import Canon.FactorizationHomology.Manifold
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiscCover
import Mathlib.Topology.UnitInterval

/-!
# Spaces of embeddings landing in subsets

For topological spaces `D` and `M`, the space of embeddings of `D` in `M` is lifted one universe,
to the universe of the coherent nerve of manifolds.  The embeddings with image in an open subset
are compared with those sending a finite set of points into it.

## Main definitions

* `HomologyTheories.embTop D M`: the lifted space of embeddings.
* `HomologyTheories.rangeUp D U`: the embeddings with image in `U`.
* `HomologyTheories.embsMapping D C U`: the embeddings sending `C` into `U`.

## Main results

* `HomologyTheories.isWeakEquivalence_toUnion_of_map`: a weak equivalence of monotone families
  carries the models of unions.
* `HomologyTheories.exists_deformation_of_shrinking`: compact families of embeddings are moved
  into an open subset by shrinkings of the source.
* `HomologyTheories.isWeakEquivalence_singPart_rangeUp`: the embeddings with image in an open
  subset model those sending the centres of a shrinking into it.
-/

universe u w

open CategoryTheory Set Topology FactorizationHomology

noncomputable section

namespace HomologyTheories

open Simplicial in
/-- If two monotone families correspond under a map that is a weak equivalence on each member
and on the two subcomplexes covered, and the mapping simplex of the second family models the
subcomplex it covers, then so does that of the first. -/
theorem isWeakEquivalence_toUnion_of_map {T K K' : SSet.{w}} {F : T _⦋0⦌ → K.Subcomplex}
    {F' : T _⦋0⦌ → K'.Subcomplex} {g : K' ⟶ K} (hle : ∀ t, F' t ≤ (F t).preimage g)
    (hF' : ∀ e : T _⦋1⦌, F' (T.δ 1 e) ≤ F' (T.δ 0 e))
    (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    {L : K.Subcomplex} {L' : K'.Subcomplex} (hL' : ∀ t, F' t ≤ L') (hL : ∀ t, F t ≤ L)
    (l : (L' : SSet.{w}) ⟶ (L : SSet.{w})) (hl : l ≫ L.ι = L'.ι ≫ g)
    (h : ∀ t, Canon.IsWeakEquivalence (SSet.mappingSimplex.fibreMap hle t))
    (hlw : Canon.IsWeakEquivalence l)
    (hU : Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion F L hL)) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion F' L' hL') := by
  refine hlw.comp_iff_left.1 ?_
  have e : SSet.mappingSimplex.toUnion F' L' hL' ≫ l =
      SSet.mappingSimplex.map hle ≫ SSet.mappingSimplex.toUnion F L hL :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app hl m) _)
  rw [e]
  exact (SSet.mappingSimplex.isWeakEquivalence_map hle hF' hF h).comp hU

variable {D M N : Type u} [TopologicalSpace D] [TopologicalSpace M] [TopologicalSpace N]

/-- The map underlying an embedding depends continuously on the embedding. -/
theorem continuous_emb_val : Continuous fun e : Emb D M => e.1 :=
  continuous_subtype_val

/-- Composition of embeddings is continuous in both of them. -/
theorem continuous_emb_comp [LocallyCompactSpace M] :
    Continuous fun p : Emb D M × Emb M N => Emb.comp p.2 p.1 :=
  continuous_induced_rng.2 (ContinuousMap.continuous_comp'.comp
    ((continuous_emb_val.comp continuous_fst).prodMk (continuous_emb_val.comp continuous_snd)))

/-- Evaluation is continuous in the embedding and the point. -/
theorem continuous_emb_eval [LocallyCompactSpace D] :
    Continuous fun p : Emb D M × D => p.1 p.2 :=
  (ContinuousEval.continuous_eval (F := C(D, M))).comp
    ((continuous_emb_val.comp continuous_fst).prodMk continuous_snd)

/-- The space of embeddings, in the universe of the nerve of manifolds. -/
abbrev embTop (D M : Type u) [TopologicalSpace D] [TopologicalSpace M] : TopCat.{u + 1} :=
  TopCat.of (ULift.{u + 1} (Emb D M))

/-- The embeddings landing in a set, in the universe of the nerve of manifolds. -/
abbrev rangeUp (D : Type u) [TopologicalSpace D] (U : Set M) : Set (embTop D M) :=
  {e | range (e.down : D → M) ⊆ U}

/-- The embeddings sending given points into a subset. -/
def embsMapping (D : Type u) [TopologicalSpace D] (C : Set D) (U : Set M) : Set (embTop D M) :=
  {e | MapsTo (e.down : D → M) C U}

/-- Larger subsets receive more embeddings. -/
theorem rangeUp_mono {U W : Set M} (h : U ⊆ W) : rangeUp D U ⊆ rangeUp D W :=
  fun _ he => he.trans h

/-- Larger subsets receive the given points under more embeddings. -/
theorem embsMapping_mono {C : Set D} {U W : Set M} (h : U ⊆ W) :
    embsMapping D C U ⊆ embsMapping D C W :=
  fun _ he => he.mono_right h

/-- An embedding with image in a subset sends every given point into it. -/
theorem rangeUp_subset_embsMapping (C : Set D) (U : Set M) :
    rangeUp D U ⊆ embsMapping D C U :=
  fun _ he x _ => he (mem_range_self x)

/-- The embeddings sending finitely many points into an open subset form an open set. -/
theorem isOpen_embsMapping {C : Set D} (hC : C.Finite) {U : Set M} (hU : IsOpen U) :
    IsOpen (embsMapping D C U) := by
  have h : embsMapping D C U =
      ⋂ x ∈ C, (fun e : embTop D M => e.down.1 x) ⁻¹' U := by
    ext e
    simp only [embsMapping, MapsTo, mem_ofPred_eq, mem_iInter, mem_preimage]
    rfl
  rw [h]
  exact hC.isOpen_biInter fun x _ => hU.preimage
    ((continuous_eval_const x).comp (continuous_emb_val.comp continuous_uliftDown))

/-- If a space shrinks into the neighbourhoods of a subset, then a compact family of embeddings
that send the subset into an open subset is moved into it by such a shrinking. -/
theorem exists_deformation_of_shrinking [LocallyCompactSpace D] {C : Set D}
    (hC : ∀ W : Set D, IsOpen W → C ⊆ W →
      ∃ φ : C(unitInterval, Emb D D), φ 0 = Emb.id D ∧
        (∀ t, ∀ x ∈ C, φ t x = x) ∧ range (φ 1 : D → D) ⊆ W)
    {U : Set M} (hU : IsOpen U) {K : Set (Emb D M)} (hK : IsCompact K)
    (h : ∀ e ∈ K, MapsTo (e : D → M) C U) :
    ∃ φ : C(unitInterval, Emb D D), φ 0 = Emb.id D ∧
      (∀ t, ∀ x ∈ C, φ t x = x) ∧ ∀ e ∈ K, range (Emb.comp e (φ 1) : D → M) ⊆ U := by
  have hW : IsOpen {x : D | ∀ e ∈ K, e x ∈ U} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    exact hK.eventually_forall_of_forall_eventually fun e he =>
      (hU.preimage (continuous_emb_eval.comp continuous_swap)).mem_nhds (hx e he)
  obtain ⟨φ, h₀, hfix, h₁⟩ := hC _ hW fun x hx e he => h e he hx
  exact ⟨φ, h₀, hfix, fun e he => range_subset_iff.2 fun x => h₁ ⟨x, rfl⟩ e he⟩

/-- The embeddings with image in an open subset model those sending the centres into it. -/
theorem isWeakEquivalence_singPart_rangeUp [LocallyCompactSpace D] {C : Set D}
    (hC : ∀ W : Set D, IsOpen W → C ⊆ W →
      ∃ φ : C(unitInterval, Emb D D), φ 0 = Emb.id D ∧
        (∀ t, ∀ x ∈ C, φ t x = x) ∧ range (φ 1 : D → D) ⊆ W)
    {U : Set M} (hU : IsOpen U) :
    Canon.IsWeakEquivalence (Subfunctor.homOfLe
      (TopCat.singPart_mono (X := embTop D M) (rangeUp_subset_embsMapping C U))) := by
  refine TopCat.isWeakEquivalence_singPart_of_deformations
    (rangeUp_subset_embsMapping C U) fun K hK hKU => ?_
  obtain ⟨φ, h₀, hfix, h₁⟩ := exists_deformation_of_shrinking hC hU
    (hK.image continuous_uliftDown) (by rintro _ ⟨e, he, rfl⟩; exact hKU he)
  refine ⟨⟨fun p => ⟨Emb.comp p.2.down (φ p.1)⟩, continuous_uliftUp.comp
    (continuous_emb_comp.comp ((φ.continuous.comp continuous_fst).prodMk
      (continuous_uliftDown.comp continuous_snd)))⟩, fun e => ?_, ?_, ?_, ?_⟩
  · exact congrArg ULift.up (congrArg (Emb.comp e.down) h₀)
  · exact fun a e he => range_subset_iff.2 fun x => he ⟨φ a x, rfl⟩
  · intro a e he x hx
    show e.down (φ a x) ∈ U
    rw [hfix a x hx]
    exact he hx
  · exact fun e he => h₁ _ ⟨e, he, rfl⟩

end HomologyTheories
