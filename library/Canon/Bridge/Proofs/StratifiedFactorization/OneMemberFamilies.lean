/-
One-member families of singular manifolds.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.ModelsOver
import Canon.Bridge.Proofs.StratifiedFactorization.MemberRightFibration
import Canon.Lemmas.Topology.Conical.NerveEdge

/-!
# One-member families of singular manifolds

Singular manifolds are the families over `⟨1⟩`.  An edge between two such families gives an open
embedding, and open embeddings with one image in a manifold have isomorphic sources.

## Main definitions and results

* `Topology.singleNerve`: their nerve among the one-member families.
* `Topology.eq_singleNerve_fibreMember`, `Topology.nonempty_hom_of_edge`.
* `Topology.nonempty_iso_of_range_eq`.
-/

open CategoryTheory Opposite Simplicial SSet InfinityCat Topology.SnglrFam

noncomputable section

namespace Topology

/-- The one-member family, on manifolds and open embeddings. -/
def singleFunctor : SnglrInfty ⥤ SnglrFam where
  obj M := single M
  map f :=
    (⟨⟨fun _ => some (0 : Fin 1), fun _ _ _ => f⟩,
      fun i i' _ _ _ hne => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩ :
        HomSimplex (single _) (single _) (op ⦋0⦌))
  map_id M := HomSimplex.ext' (funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    fun i j e e' => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  map_comp {L M N} f g := HomSimplex.ext' rfl fun i j e e' => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (compMap_eq (X := single L) (Y := single M) (Z := single N)
      ⟨⟨fun _ => some (0 : Fin 1), fun _ _ _ => f⟩,
        fun i i' _ _ _ hne => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩
      ⟨⟨fun _ => some (0 : Fin 1), fun _ _ _ => g⟩,
        fun i i' _ _ _ hne => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩
      (i := (0 : Fin 1)) (l := (0 : Fin 1)) e' (j := (0 : Fin 1)) rfl rfl).symm

/-- A simplex of the nerve of manifolds is one of families over `⟨1⟩`. -/
theorem isOverPt_ofNerve_singleFunctor {d : SimplexCategoryᵒᵖ}
    (F : (nerve SnglrInfty).obj d) :
    IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app d ((nerveMap singleFunctor).app d F)) := by
  refine ⟨fun _ => rfl, fun a b e v i => ?_⟩
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  let x := CoherentNerve.down d.unop.len ⋙ (nerveMap singleFunctor).app d F
  change HomSimplex.index ((CoherentNerve.constMap x ⟨a⟩ ⟨b⟩).app e v) i = _
  rw [CoherentNerve.constMap_app x ⟨a⟩ ⟨b⟩ hab]
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- The nerve of singular manifolds among the families over `⟨1⟩`. -/
def singleNerve :
    nerve SnglrInfty ⟶ (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) :=
  Subcomplex.lift (nerveMap singleFunctor ≫ CoherentNerve.ofNerve SnglrFam) (by
    rintro d _ ⟨F, rfl⟩
    exact mem_of_isOverPt (isOverPt_ofNerve_singleFunctor F))

/-- The manifold of a family over `⟨1⟩`. -/
def fibreMember (v : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌) :
    SnglrInfty :=
  ((fibreMark.app _ v).obj ⟨⟨0⟩⟩).fam.mem ((fibreMark.app _ v).obj ⟨⟨0⟩⟩).idx

/-- A vertex over `⟨1⟩` is the family of its manifold. -/
theorem eq_singleNerve_fibreMember
    (v : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌) :
    v = singleNerve.app (op ⦋0⦌) (nerveEquiv.symm (fibreMember v)) :=
  Subtype.ext (SSet.coneSlice.vertex_ext
    (eq_single_of_card_eq_one _ ((isOverPt_of_mem v.2).card _)))

/-- An edge over `⟨1⟩` gives an open embedding of the manifold of its source in that of its
target. -/
theorem nonempty_hom_of_edge {v w : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌}
    (e : SSet.Edge v w) : Nonempty (fibreMember v ⟶ fibreMember w) := by
  let q := fibreMark ≫ snglrMarkedNerve.member
  obtain ⟨f⟩ := snglrNerve.nonempty_hom (q.app _ e.edge)
    (v := SimplexCategory.δ 1) (w := SimplexCategory.δ 0) (by decide)
  have hs := congrArg snglrNerve.space ((δ_naturality_apply q (1 : Fin 2) e.edge).symm.trans
    (congrArg (q.app _) e.src_eq))
  have ht := congrArg snglrNerve.space ((δ_naturality_apply q (0 : Fin 2) e.edge).symm.trans
    (congrArg (q.app _) e.tgt_eq))
  exact ⟨cast (congrArg₂ (Quiver.Hom (V := SnglrInfty)) hs ht) f⟩

/-- The open embeddings of two manifolds with one image have isomorphic sources. -/
theorem nonempty_iso_of_range_eq {L M N : SnglrInfty} (f : L ⟶ N) (g : M ⟶ N)
    (h : Set.range f.1 = Set.range g.1) : Nonempty (L ≅ M) := by
  have key : ∀ {A A' : SnglrInfty} (a : A ⟶ N) (b : A' ⟶ N), Set.range a.1 = Set.range b.1 →
      (⟨A, a⟩ : Model N) ≤ ⟨A', b⟩ := by
    rintro A A' a b hab _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hab.le ⟨(0, x), rfl⟩
    exact ⟨z.2, ((⟨A', b⟩ : Model N).hom_apply z).symm.trans hz⟩
  have h₁ := key f g h
  have h₂ := key g f h.symm
  exact ⟨⟨Model.lift h₁, Model.lift h₂,
    (⟨L, f⟩ : Model N).hom_cancel (by
      rw [Category.assoc, Model.lift_hom h₂, Model.lift_hom h₁, Category.id_comp]),
    (⟨M, g⟩ : Model N).hom_cancel (by
      rw [Category.assoc, Model.lift_hom h₁, Model.lift_hom h₂, Category.id_comp])⟩⟩

end Topology

end
