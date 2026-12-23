import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.LeadingComposite
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex

/-!
# Stably composite algebras beside a leading block

When the leading indices have length at most one and relative tensor products are good, an algebra
over the maps into a joined multi-simplex is stably composite exactly when the section of algebras
of the shape of the maps into the leading block that it gives is.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isStablyComposite_leadingJoin_iff`
* `Canon.SymmetricMonoidalQuasicategory.isEquivalenceEdge_of_leadingJoin`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

/-- Moving the maps into a multi-simplex along an equality keeps stably composite algebras. -/
theorem NerveSection.isStablyComposite_pullback_eqToHom_iff {n : ℕ}
    {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k k' : MultiSimplex n} {f : k' ⟶ k} (e : k' = k)
    (hf : f = eqToHom e) (s : NerveSection (nerveMap (Over.forget k).op) F) :
    NerveSection.IsStablyComposite (k := k') (s.pullback (nerveMap (Over.map f).op)) ↔
      s.IsStablyComposite := by
  subst e hf
  have h : NerveSection.pullback s (nerveMap (Over.map (eqToHom (rfl : k' = k'))).op) = s := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s ?_))
    show x ⋙ (Over.map (𝟙 k')).op = x
    rw [Over.mapId_eq]
    rfl
  exact iff_of_eq (congrArg NerveSection.IsStablyComposite h)

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable (S : SymmetricMonoidalQuasicategory.{u}) {r k : ℕ} {j : SegalGamma}

section

variable {K X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ} {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}

/-- A section of grids of algebras of a shape is an equivalence at an edge where its join in front
is one beside every vertex of the shape. -/
theorem isEquivalenceEdge_of_leadingJoin
    (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) (e : K _⦋1⦌)
    (h : ∀ x : X _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.leadingJoin s).app
      (m := op ⦋1⦌) ((e, X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) : (K ⊗ X) _⦋1⦌)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)) := by
  have hs : S.leadingSplit (S.leadingJoin s) (S.invertsLeading_leadingJoin s) = s :=
    S.leadingJoin_injective (S.leadingJoin_leadingSplit _ _)
  rw [← hs]
  exact NerveSection.isEquivalenceEdge_pack (F := gridsAt k j ⋙ S.gridDiagram r)
    (fun _ _ ↦ S.isQuasicategory _) _ (S.invertsLeading_leadingJoin s).invertsAtVertices e
    fun x ↦ SSet.isEquivalenceEdge_mk'_app (h x) _

end

variable {a : MultiSimplex r} {v : MultiSimplex k}
  {T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
    ((S.gridDiagram (r + k)).obj j)}
  {s : NerveSection (nerveMap (Over.forget v).op)
    (((S.shapeAlgebras (leadingShape a)).gridDiagram k).obj j)}
  (hs : S.leadingJoin s = S.leadingBlocks T)

include hs

/-- A section over the maps into a join which gives an algebra of algebras of the leading shape is
an algebra. -/
theorem preservesCocartesian_of_leadingJoin (halg : s.PreservesCocartesian (inert k)) :
    T.PreservesCocartesian (inert (r + k)) := by
  intro e _ he
  obtain ⟨⟨e₁, e₂⟩, rfl⟩ := (bijective_leadingChains a v (op ⦋1⦌)).2 e
  obtain ⟨h₁, h₂⟩ := (inert_joinLeadingOp_map_iff (k := k) (r := r)
    ((chain (pairMap (nerveMap (Over.forget v).op) (leadingShape a)) (m := op ⦋1⦌)
      (e₁, e₂)).hom)).1 he
  have h := S.isEquivalenceEdge_leadingJoin s
    (halg e₁ (isStronglyCocartesian_forget_op _ _) h₁) (f := e₂) h₂
  rw [hs] at h
  exact h

variable (ha : ∀ i, (a i).len ≤ 1) (hk : 1 ≤ k)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

include ha hk hgood

/-- An algebra beside a leading block of lengths at most one is stably composite exactly when the
algebra of algebras of the shape of the block that it gives is. -/
theorem isStablyComposite_leadingJoin_iff : T.IsStablyComposite ↔ s.IsStablyComposite := by
  have hgk := S.hasGoodEnRelativeTensorProducts_of_one hgood k
  refine ⟨fun hT ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : s = S.leadingAlgebra T hT.1 :=
      S.leadingJoin_injective (hs.trans (S.leadingJoin_leadingAlgebra T hT.1).symm)
    have halg := S.preservesCocartesian_leadingAlgebra T hT.1
    have hc : IsCompositeAlgebra T := by
      have h₀ := hT.2 (𝟙 _)
      have e : T.pullback (nerveMap (Over.map (𝟙 ((joinIndex r k).obj (a, v)))).op) = T := by
        refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq
          (NerveSection.app_heq T ?_))
        show x ⋙ (Over.map (𝟙 _)).op = x
        rw [Over.mapId_eq]
        rfl
      exact (congrArg IsCompositeAlgebra e).mp h₀
    exact ⟨halg, fun _ g ↦ (S.shapeAlgebras (leadingShape a)).isCompositeAlgebra_pullback_of_good
      hk (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood (leadingShape a) k) halg
      ((S.isCompositeAlgebra_leadingAlgebra_iff hT.1 ha hk hgk).2 hc) g⟩
  · have hc : IsCompositeAlgebra s := by
      have e : s.pullback (nerveMap (Over.map (𝟙 v)).op) = s := by
        refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq
          (NerveSection.app_heq s ?_))
        show x ⋙ (Over.map (𝟙 _)).op = x
        rw [Over.mapId_eq]
        rfl
      exact (congrArg IsCompositeAlgebra e).mp (h.2 (𝟙 _))
    have halg := S.preservesCocartesian_of_leadingJoin hs h.1
    exact ⟨halg, fun _ g ↦ S.isCompositeAlgebra_pullback_of_good (Nat.le_add_left_of_le hk)
      (S.hasGoodEnRelativeTensorProducts_of_one hgood (r + k)) halg
      ((S.isCompositeAlgebra_leadingJoin_iff hs ha hk hgk h.1).2 hc) g⟩

end SymmetricMonoidalQuasicategory

end Canon
