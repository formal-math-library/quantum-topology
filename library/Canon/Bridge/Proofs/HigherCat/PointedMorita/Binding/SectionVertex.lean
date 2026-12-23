import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.FamilyStable
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge

/-!
# Vertices of the higher Morita category from sections

A composite algebra over the maps into the first indices of `v`, repeated at every vertex of the
last index, is a vertex of the space of composite algebras at `v` when relative tensor products
are good. Maps of the indices and of finite pointed sets carry it to the vertex of the restricted
and pushed section, exactly.

## Main definitions and results

* `Canon.NerveSection.constFamily`, `Canon.SymmetricMonoidalQuasicategory.sectionVertex`
* `Canon.SymmetricMonoidalQuasicategory.map_sectionVertex`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ}

namespace NerveSection

variable {F F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v v' : MultiSimplex (n + 1)}
  {q q' : SimplexCategory}

/-- A section over the maps into the first indices of `v` as a family constant in the
parameters. -/
noncomputable def constFamily (v : MultiSimplex (n + 1)) (q : SimplexCategory)
    (s : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op) F) :
    NerveSection (moritaProjection v q) F :=
  s.pullback (fst _ _)

theorem atVertex_constFamily
    (s : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op) F)
    (i : Fin ((v (Fin.last n)).len + 1)) (r : Fin (q.len + 1)) :
    (constFamily v q s).atVertex i r = s :=
  rfl

/-- The pushforward of an algebra is an algebra. -/
theorem PreservesCocartesian.push_map {k : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) F}
    (hs : s.PreservesCocartesian (inert n)) (φ : F ⟶ F') :
    (s.push φ).PreservesCocartesian (inert n) :=
  fun e h he ↦ SSet.isEquivalenceEdge_mk'_app (hs e h he) _

end NerveSection

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u}) {p p' : SegalGamma}

/-- A section at `⟨p⟩` is composite exactly when its projections to `⟨1⟩` are. -/
theorem isCompositeAlgebra_gridDiagram_iff {k : MultiSimplex n}
    (t : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj p)) :
    IsCompositeAlgebra t ↔ ∀ c : Fin p.card,
      IsCompositeAlgebra (t.push ((S.gridDiagram n).map (SegalGamma.proj p.card c))) := by
  have := fun q : SegalGamma ↦ S.isQuasicategory q
  have : SSet.Quasicategory (((S.gridDiagram n).obj p).obj (op (one n))) := S.isQuasicategory _
  have : SSet.Quasicategory
      (((S.gridDiagram n).obj (SegalGamma.mk 1)).obj (op (one n))) := S.isQuasicategory _
  simp only [isCompositeAlgebra_iff_cylinder]
  constructor
  · intro h c φ y hy
    obtain ⟨x, hx⟩ := exists_ι₁_barMap t φ
    rw [barMap_push] at hy ⊢
    obtain rfl := const_barIndex_injective (hy.symm.trans (by
      rw [reassoc_of% hx, SSet.const_comp]))
    exact (SSet.isColimitCylinder_iff_pi (S.segal_gridDiagram p.card _) hx).1 (h φ x hx) c
  · intro h φ x hx
    refine (SSet.isColimitCylinder_iff_pi (S.segal_gridDiagram p.card _) hx).2 fun c ↦ ?_
    have hc := h c φ
    rw [barMap_push] at hc
    exact hc _ (by rw [reassoc_of% hx, SSet.const_comp])

variable (hn : 1 ≤ n) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn n))

include hn hgood

/-- With good relative tensor products a composite algebra at any `⟨p⟩` restricts to composite
algebras. -/
theorem isCompositeAlgebra_pullback_of_good {k k' : MultiSimplex n}
    {t : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj p)}
    (halg : t.PreservesCocartesian (inert n)) (ht : IsCompositeAlgebra t) (g : k' ⟶ k) :
    IsCompositeAlgebra (k := k') (t.pullback (nerveMap (Over.map g).op)) := by
  refine (S.isCompositeAlgebra_gridDiagram_iff _).2 fun c ↦ ?_
  exact IsCompositeAlgebra.pullback (C := S.underlyingEn n)
    (EnMonoidalQuasicategory.hasStableLineColimits_of_hasBarColimits hn _ hgood)
    (fun _ h ξ hξ ↦ h.isTensorStable_activeCylinder ξ hξ)
    ((S.isCompositeAlgebra_gridDiagram_iff t).1 ht c) (halg.push_map _) g

/-- A composite algebra, repeated over the parameters, is a family of composite algebras. -/
theorem isMoritaFamily_constFamily {v : MultiSimplex (n + 1)} (q : SimplexCategory)
    {s : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op)
      ((S.gridDiagram n).obj p)}
    (halg : s.PreservesCocartesian (inert n)) (hs : IsCompositeAlgebra s) :
    IsMoritaFamily (S.gridDiagram n) (s.constFamily v q) := by
  refine S.hasStableFamilies_gridDiagram_of_good hn hgood p _
    ⟨fun _ _ ↦ halg, fun e ⟨a, ha⟩ _ ↦ ?_, fun j f v' g i r ↦ ?_⟩
  · change SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e.1))
    rw [ha]
    exact s.isEquivalenceEdge_app_degenerate a
  · exact S.isCompositeAlgebra_pullback_of_good hn hgood halg hs _

/-- Composite algebras stay composite when pushed along a map of finite pointed sets. -/
theorem isCompositeAlgebra_push_of_good {v : MultiSimplex (n + 1)}
    {s : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op)
      ((S.gridDiagram n).obj p)}
    (halg : s.PreservesCocartesian (inert n)) (hs : IsCompositeAlgebra s) (f : p ⟶ p') :
    IsCompositeAlgebra (s.push ((S.gridDiagram n).map f)) := by
  have h := (S.isMoritaFamily_constFamily hn hgood ⦋0⦌ halg hs).2.2 f (𝟙 v) 0 0
  rw [NerveSection.transport_id_id] at h
  exact h

/-- The vertex of the higher Morita category of a composite algebra, at an index with the given
first indices. -/
noncomputable def sectionVertex (v : MultiSimplex (n + 1))
    (s : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op)
      ((S.gridDiagram n).obj p))
    (halg : s.PreservesCocartesian (inert n)) (hs : IsCompositeAlgebra s) :
    ((S.moritaGamma n).obj (p, op v)) _⦋0⦌ :=
  ⟨s.constFamily v ⦋0⦌, S.isMoritaFamily_constFamily hn hgood _ halg hs⟩

/-- Maps of finite pointed sets and of indices carry vertices of composite algebras to the vertex
of the pushed and restricted section. -/
theorem map_sectionVertex {v v' : MultiSimplex (n + 1)}
    (s : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op)
      ((S.gridDiagram n).obj p))
    (halg : s.PreservesCocartesian (inert n)) (hs : IsCompositeAlgebra s) (f : p ⟶ p')
    (g : v' ⟶ v)
    (s' : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v')).op)
      ((S.gridDiagram n).obj p'))
    (halg' : s'.PreservesCocartesian (inert n)) (hs' : IsCompositeAlgebra s')
    (e : (s.push ((S.gridDiagram n).map f)).pullback
      (nerveMap (Over.map ((firstIndices n).map g)).op) = s') :
    ((S.moritaGamma n).map (Prod.mkHom f g.op :
        (p, op v) ⟶ (p', op v'))).app _ (S.sectionVertex hn hgood v s halg hs) =
      S.sectionVertex hn hgood v' s' halg' hs' := by
  subst e
  rfl

end SymmetricMonoidalQuasicategory

end Canon
