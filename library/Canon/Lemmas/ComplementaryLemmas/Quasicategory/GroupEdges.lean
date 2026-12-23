import Canon.Lemmas.ComplementaryLemmas.Quasicategory.StrictGroup
import Canon.Lemmas.FurtherNotions.YonedaRigid.ValueUniversal

/-!
# Maps of commutative group objects

A homotopy between the functors of two commutative group objects of a simplicial set is an edge
between them, whose value at `⟨n⟩` is the component of the homotopy at `⟨n⟩`. A homotopy between
maps to a full subcomplex stays in it.

## Main definitions and results

* `ComplementaryLemmas.GroupEdges.liftHomotopy`: a homotopy between maps to a full subcomplex.
* `ComplementaryLemmas.GroupEdges.groupEdge`: the edge between commutative group objects of a homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.GroupEdges

section Full

variable {K X : SSet.{u}} {S : X _⦋0⦌ → Prop} {f g : K ⟶ (SSet.fullSubcomplex X S : SSet.{u})}
  (h : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = f ≫ (SSet.fullSubcomplex X S).ι)
  (h₁ : ι₁ ≫ h = g ≫ (SSet.fullSubcomplex X S).ι)

/-- A homotopy between maps to a full subcomplex stays in it. -/
def liftHomotopy : K ⊗ Δ[1] ⟶ (SSet.fullSubcomplex X S : SSet.{u}) :=
  Subcomplex.lift h <| InfinityCat.range_le_fullSubcomplex (P := {x | S x}) _ <| by
    rintro ⟨k, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · exact (congrArg S (app_vertex_zero h₀ k)).mpr
        ((vertex_mem_fullSubcomplex_iff_pred _ _).1 (f.app _ k).2)
    · exact (congrArg S (app_vertex_one h₁ k)).mpr
        ((vertex_mem_fullSubcomplex_iff_pred _ _).1 (g.app _ k).2)

/-- The start of a homotopy in a full subcomplex. -/
theorem ι₀_liftHomotopy : ι₀ ≫ liftHomotopy h h₀ h₁ = f :=
  (cancel_mono (SSet.fullSubcomplex X S).ι).1 h₀

/-- The end of a homotopy in a full subcomplex. -/
theorem ι₁_liftHomotopy : ι₁ ≫ liftHomotopy h h₀ h₁ = g :=
  (cancel_mono (SSet.fullSubcomplex X S).ι).1 h₁

end Full

section Group

variable {X : SSet.{u}} {M N : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X} (hM : IsSegalCommGroup M)
  (hN : IsSegalCommGroup N) (h : nerve (AsSmall.{u} FinBasedSet.Skel) ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = M)
  (h₁ : ι₁ ≫ h = N)

/-- **The map of commutative group objects** given by a homotopy between their functors. -/
def groupEdge : Edge (groupVertex M hM) (groupVertex N hN) :=
  let e := FurtherNotions.YonedaRigid.homotopyEdge h h₀ h₁
  .mk ⟨e.edge, mem_fullSubcomplex_of_edge (P := {F | IsSegalCommGroup (homOfVertex F)}) e
    ((vertex_mem_fullSubcomplex_iff_pred _ _).1 (groupVertex M hM).2)
    ((vertex_mem_fullSubcomplex_iff_pred _ _).1 (groupVertex N hN).2)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

end Group

end ComplementaryLemmas.GroupEdges
