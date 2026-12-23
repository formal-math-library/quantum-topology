/-
The morphisms of two cut cells with one common side.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutMorphism
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutZero

/-!
# Two cut cells as morphisms

Two cut cells with one common side give morphisms `u` and `v` of the cut surfaces at the two ends
of a step, with isomorphisms of the common sides carrying one to the other.  When the outer sides
are joined to degenerate edges, the two outer morphisms are invertible, so the step is carried by
the middle one.

## Main results

* `FusionFieldTheory.Handles.isIso_map_homOfEdge_of_path`: a side joined to a degenerate edge.
* `FusionFieldTheory.Handles.exists_edgeMorphisms`: **the morphisms of a step.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace

/-- The image of the morphism of an edge is invertible when that of the edge is joined by a path
of edges to a degenerate one. -/
theorem isIso_map_homOfEdge_of_path {Y Y' : NUpleSimplicialSpace.{0} 1} (f : Y ⟶ Y') {x y : Y.Obj}
    (d : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource Y.zeroSlice d = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice d = Y.objZero y) (γ : Δ[1] ⟶ Y'.zeroSlice _⦋1⦌)
    (hγ₀ : intervalVertex 0 ≫ γ = SSet.const ((f.app (op intervalIndex)).app (op ⦋0⦌) d))
    {c : (Y'.zeroSlice _⦋0⦌) _⦋0⦌}
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const ((Y'.zeroSlice.σ 0).app (op ⦋0⦌) c)) :
    IsIso ((hoCat.map f).map (hoCat.homOfEdge d hs ht)) := by
  obtain ⟨hs', ht', h⟩ := exists_map_homOfEdge f d hs ht rfl
  rw [h]
  exact isIso_homOfEdge_of_path γ hγ₀ hγ₁ hs' ht'

/-- Morphisms of two edges with equal images differ by the isomorphisms of their ends. -/
theorem exists_iso_map_homOfEdge {Y Z Y' : NUpleSimplicialSpace.{0} 1} (f : Y ⟶ Y') (g : Z ⟶ Y')
    {a a' : Y.Obj} (d : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (ha : edgeSource Y.zeroSlice d = Y.objZero a)
    (ha' : edgeTarget Y.zeroSlice d = Y.objZero a') {b b' : Z.Obj}
    (e : (Z.zeroSlice _⦋1⦌) _⦋0⦌) (hb : edgeSource Z.zeroSlice e = Z.objZero b)
    (hb' : edgeTarget Z.zeroSlice e = Z.objZero b')
    (h : (f.app (op intervalIndex)).app (op ⦋0⦌) d = (g.app (op intervalIndex)).app (op ⦋0⦌) e) :
    ∃ (ε : (hoCat.map f).obj (hoCat.mk a) ≅ (hoCat.map g).obj (hoCat.mk b))
      (ε' : (hoCat.map f).obj (hoCat.mk a') ≅ (hoCat.map g).obj (hoCat.mk b')),
      (hoCat.map f).map (hoCat.homOfEdge d ha ha') ≫ ε'.hom =
        ε.hom ≫ (hoCat.map g).map (hoCat.homOfEdge e hb hb') := by
  obtain ⟨hs, ht, h₁⟩ := exists_map_homOfEdge f d ha ha' rfl
  obtain ⟨hs', ht', h₂⟩ := exists_map_homOfEdge g e hb hb' h.symm
  have e₁ := objZero_bijective.1 (hs.symm.trans hs')
  have e₂ := objZero_bijective.1 (ht.symm.trans ht')
  refine ⟨eqToIso (congrArg hoCat.mk e₁), eqToIso (congrArg hoCat.mk e₂), ?_⟩
  rw [h₁, h₂]
  have key : ∀ {x y x' y' : Y'.Obj} (hx : x = x') (hy : y = y') {q : (Y'.zeroSlice _⦋1⦌) _⦋0⦌}
      (h₀ : edgeSource Y'.zeroSlice q = Y'.objZero x)
      (h₀' : edgeTarget Y'.zeroSlice q = Y'.objZero y)
      (h₁ : edgeSource Y'.zeroSlice q = Y'.objZero x')
      (h₁' : edgeTarget Y'.zeroSlice q = Y'.objZero y'),
      hoCat.homOfEdge q h₀ h₀' ≫ eqToHom (congrArg hoCat.mk hy) =
        eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homOfEdge q h₁ h₁' := by
    intro x y x' y' hx hy q h₀ h₀' h₁ h₁'
    subst hx hy
    simp
  exact key e₁ e₂ hs ht hs' ht'

/-- **Two edges with one common side.** Edges with a common image, whose other images are joined
by paths of edges to degenerate ones, give morphisms compatible over the common image and with
invertible other images. -/
theorem exists_edgeMorphisms {Y Z Y₁ Y₂ Y₃ : NUpleSimplicialSpace.{0} 1} (p : Y ⟶ Y₁)
    (q : Y ⟶ Y₂) (r : Z ⟶ Y₂) (s : Z ⟶ Y₃) (t : (Y.obj (op intervalIndex)) _⦋0⦌)
    (t' : (Z.obj (op intervalIndex)) _⦋0⦌)
    (hm : (q.app (op intervalIndex)).app (op ⦋0⦌) t = (r.app (op intervalIndex)).app (op ⦋0⦌) t')
    (hfirst : ∃ γ : Δ[1] ⟶ Y₁.zeroSlice _⦋1⦌,
      intervalVertex 0 ≫ γ = SSet.const ((p.app (op intervalIndex)).app (op ⦋0⦌) t) ∧
      ∃ c, intervalVertex 1 ≫ γ = SSet.const ((Y₁.zeroSlice.σ 0).app (op ⦋0⦌) c))
    (hsecond : ∃ γ : Δ[1] ⟶ Y₃.zeroSlice _⦋1⦌,
      intervalVertex 0 ≫ γ = SSet.const ((s.app (op intervalIndex)).app (op ⦋0⦌) t') ∧
      ∃ c, intervalVertex 1 ≫ γ = SSet.const ((Y₃.zeroSlice.σ 0).app (op ⦋0⦌) c)) :
    ∃ (a a' : Y.Obj) (b b' : Z.Obj) (ha : edgeSource Y.zeroSlice t = Y.objZero a)
      (ha' : edgeTarget Y.zeroSlice t = Y.objZero a') (hb : edgeSource Z.zeroSlice t' = Z.objZero b)
      (hb' : edgeTarget Z.zeroSlice t' = Z.objZero b')
      (ε : (hoCat.map q).obj (hoCat.mk a) ≅ (hoCat.map r).obj (hoCat.mk b))
      (ε' : (hoCat.map q).obj (hoCat.mk a') ≅ (hoCat.map r).obj (hoCat.mk b')),
      IsIso ((hoCat.map p).map (hoCat.homOfEdge t ha ha')) ∧
      IsIso ((hoCat.map s).map (hoCat.homOfEdge t' hb hb')) ∧
      (hoCat.map q).map (hoCat.homOfEdge t ha ha') ≫ ε'.hom =
        ε.hom ≫ (hoCat.map r).map (hoCat.homOfEdge t' hb hb') := by
  obtain ⟨a, a', ha, ha'⟩ := exists_edgeEnds (X := Y) t
  obtain ⟨b, b', hb, hb'⟩ := exists_edgeEnds (X := Z) t'
  obtain ⟨γ, hγ₀, c, hγ₁⟩ := hfirst
  obtain ⟨γ', hγ₀', c', hγ₁'⟩ := hsecond
  obtain ⟨ε, ε', hε⟩ := exists_iso_map_homOfEdge q r t ha ha' t' hb hb' hm
  exact ⟨a, a', b, b', ha, ha', hb, hb', ε, ε',
    isIso_map_homOfEdge_of_path p t ha ha' γ hγ₀ hγ₁,
    isIso_map_homOfEdge_of_path s t' hb hb' γ' hγ₀' hγ₁', hε⟩

end FusionFieldTheory.Handles
