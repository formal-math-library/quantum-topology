import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.Rooted
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory.Model

/-!
# The morphisms of the category of graphs

Every morphism of the category of graphs is a combination of graphs. Without colours, the only
endomorphisms of the unit are the polynomials.

## Main results

* `ComplementaryLemmas.GraphModel.isSpannedByGraphs`
* `ComplementaryLemmas.GraphModel.box_bijective`
-/

universe u v w

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- A property of morphisms that is linear and holds for graphs holds for all morphisms. -/
theorem induction_graph {X Y : GraphCategory P cs} (N : Submodule k (X ⟶ Y))
    (hN : ∀ (ls : List P.Layer) (n : ℤ) (φ : X ⟶ Y), IsGraph ls X.word Y.word n →
      IsClass φ n (word ls) → φ ∈ N) (φ : X ⟶ Y) : φ ∈ N := by
  obtain ⟨c, hc, rfl⟩ := exists_graph φ
  induction hc using Submodule.iSup_induction' with
  | zero => exact Set.mem_of_eq_of_mem (graph_zero X Y) N.zero_mem
  | add a b ha hb iha ihb =>
    exact Set.mem_of_eq_of_mem (graph_add a b ha hb).symm (N.add_mem iha ihb)
  | mem n c hc =>
    induction hc using Submodule.span_induction with
    | zero => exact Set.mem_of_eq_of_mem (graph_zero X Y) N.zero_mem
    | add a b ha hb iha ihb =>
      exact Set.mem_of_eq_of_mem (graph_add a b (mem_combinations ha) (mem_combinations hb)).symm
        (N.add_mem iha ihb)
    | smul t a ha iha =>
      exact Set.mem_of_eq_of_mem (smul_graph t a (mem_combinations ha)).symm (N.smul_mem t iha)
    | mem a ha =>
      obtain ⟨ls, hls, rfl⟩ := ha
      exact hN ls n _ hls (IsClass.of_mem (word_mem hls))

variable (cs) in
/-- Every morphism between Bott–Samelson objects is a combination of graphs. -/
theorem isSpannedByGraphs (hd : P.IsDemazureSurjective) :
    SoergelCalculus.IsSpannedByGraphs (model P cs hd) := by
  refine fun x y => eq_top_iff.2 fun φ _ => ?_
  refine induction_graph (X := (generators P cs).wordObj x) (Y := (generators P cs).wordObj y) _
    (fun ls n φ hls hφ => Submodule.subset_span ?_) φ
  rw [wordObj_word, wordObj_word] at hls
  exact ⟨ls, n, hls, hφ.congr (isClass_evalWord hls) rfl⟩

/-- Without colours, a graph is a polynomial. -/
theorem exists_box_eq [IsEmpty B] {ls : List P.Layer} {x y : List B} {n : ℤ}
    (hls : IsGraph ls x y n) :
    ∃ f, IsClass ((generators P cs).box f : 𝟙_ (GraphCategory P cs) ⟶ 𝟙_ _) n (word ls) := by
  have hx : ∀ x : List B, x = [] := fun x => List.eq_nil_iff_forall_not_mem.2 fun s => isEmptyElim s
  induction hls using IsGraph.induction with
  | nil x => exact ⟨1, word_nil (P := P) ▸ (map_one (generators P cs).box ▸ IsClass.id _)⟩
  | cons a _ ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨l, g, r⟩ := a
    obtain rfl := hx l
    obtain rfl := hx r
    cases g with
    | box i g =>
      refine ⟨f * g, ?_⟩
      have hfg := ((isClass_box (cs := cs) g).comp hf).of_eq rfl
        (word_append [(⟨[], .box i g, []⟩ : P.Layer)] _).symm
      exact (map_mul (generators P cs).box f (g : SymmetricAlgebra k (Dual k h))) ▸ hfg
    | startDot s | endDot s | merge s | split s | vertex s => exact (IsEmpty.false s).elim

variable (cs) in
/-- Without colours, the endomorphisms of the unit are the polynomials. -/
theorem box_bijective [IsEmpty B] (hd : P.IsDemazureSurjective) :
    Function.Bijective (generators P cs).box := by
  refine ⟨box_injective hd, fun φ => ?_⟩
  refine induction_graph (X := 𝟙_ (GraphCategory P cs)) (Y := 𝟙_ (GraphCategory P cs))
    (LinearMap.range (show SymmetricAlgebra k (Dual k h) →ₗ[k]
      (𝟙_ (GraphCategory P cs) ⟶ 𝟙_ (GraphCategory P cs)) from
        (generators P cs).box.toLinearMap)) ?_ φ
  intro ls n φ hls hφ
  obtain ⟨f, hf⟩ := exists_box_eq (cs := cs) hls
  exact ⟨f, hf.congr hφ rfl⟩

end ComplementaryLemmas.GraphModel
