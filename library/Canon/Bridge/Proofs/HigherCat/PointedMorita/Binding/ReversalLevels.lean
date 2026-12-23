import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Reversal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex

/-!
# The higher Morita category with some directions reversed

Reading families of composite algebras at the reversed maps is an involutive isomorphism of the
spaces of the higher Morita category with the spaces at the same indices, natural in the finite
pointed set and in the indices, a map being carried to the map with those directions reversed.
The last direction, that of the maps of algebras, is never reversed. So every statement about one
direction holds for it read backwards; in particular left adjoints give right adjoints.

## Main definitions and results

* `Canon.SymmetricMonoidalQuasicategory.revMoritaGamma`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst)

universe u

namespace Canon

open MultiSimplex

variable (S : SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (σ : Fin (n + 1) → Bool)
  {p p' : SegalGamma} {v v' : MultiSimplex (n + 1)} {q q' : SimplexCategory}

/-- The chains with parameters, the chains read at the reversed maps. -/
def revDomain (v : MultiSimplex (n + 1)) (q : SimplexCategory) :
    moritaDomain v q ⟶ moritaDomain v q :=
  nerveMap (revOver (σ ∘ Fin.castSucc) ((firstIndices n).obj v)).op ⊗ₘ 𝟙 _

theorem revDomain_revDomain (x : SimplexCategoryᵒᵖ) (y : (moritaDomain v q).obj x) :
    (revDomain σ v q).app x ((revDomain σ v q).app x y) = y := by
  refine Prod.ext ?_ rfl
  show y.1 ⋙ (revOver (σ ∘ Fin.castSucc) ((firstIndices n).obj v) ⋙
    revOver (σ ∘ Fin.castSucc) ((firstIndices n).obj v)).op = y.1
  rw [revOver_comp_revOver]
  rfl

theorem revDomain_moritaDomainMap (hσ : σ (Fin.last n) = false) (g : v' ⟶ v) (h : q' ⟶ q)
    (x : SimplexCategoryᵒᵖ) (y : (moritaDomain v' q').obj x) :
    (revDomain σ v q).app x ((moritaDomainMap g h).app x y) =
      (moritaDomainMap (revHom σ g) h).app x ((revDomain σ v' q').app x y) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show y.1 ⋙ (Over.map ((firstIndices n).map g) ⋙
        revOver (σ ∘ Fin.castSucc) ((firstIndices n).obj v)).op =
      y.1 ⋙ (revOver (σ ∘ Fin.castSucc) ((firstIndices n).obj v') ⋙
        Over.map (revHom (σ ∘ Fin.castSucc) ((firstIndices n).map g))).op
    rw [map_comp_revOver]
  · show (SSet.stdSimplex.map (g (Fin.last n))).app x y.2.1 =
      (SSet.stdSimplex.map (revHom σ g (Fin.last n))).app x y.2.1
    rw [revHom_neg σ g (by simp [hσ])]

namespace SymmetricMonoidalQuasicategory

/-- A family, read at the reversed maps. -/
noncomputable def revFamily (s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj p)) :
    NerveSection (moritaProjection v q) ((S.gridDiagram n).obj p) :=
  (NerveSection.toComp (q := moritaProjection v q) (G₀ := (reverse (σ ∘ Fin.castSucc)).op)
    (s.pullback (revDomain σ v q))).push (S.revPush (σ ∘ Fin.castSucc) p)

theorem atVertex_revFamily (s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj p))
    (i : Fin ((v (Fin.last n)).len + 1)) (r : Fin (q.len + 1)) :
    (S.revFamily σ s).atVertex i r = S.revSection (σ ∘ Fin.castSucc) (s.atVertex i r) :=
  rfl

theorem revFamily_revFamily
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj p)) :
    S.revFamily σ (S.revFamily σ s) = s := by
  refine NerveSection.ext (funext fun x ↦ funext fun y ↦ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (S.revPush_revPush (σ ∘ Fin.castSucc) p (NerveSection.chain (moritaProjection v q) y).right) x)
      (s.app (m := x) ((revDomain σ v q).app x ((revDomain σ v q).app x y)))).trans ?_
  exact eq_of_heq (NerveSection.app_heq s (revDomain_revDomain σ x y))

variable (hσ : σ (Fin.last n) = false)

include hσ

/-- Reversal carries the restriction along a map to that along the reversed map. -/
theorem transport_revFamily (s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj p))
    (f : p ⟶ p') (g : v' ⟶ v) (h : q' ⟶ q) :
    (S.revFamily σ s).transport ((S.gridDiagram n).map f) g h =
      S.revFamily σ (s.transport ((S.gridDiagram n).map f) (revHom σ g) h) := by
  refine NerveSection.ext (funext fun x ↦ funext fun y ↦ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (S.map_revPush (σ ∘ Fin.castSucc) f _).symm x) _).trans ?_
  refine congrArg _ (eq_of_heq (NerveSection.app_heq s ?_))
  exact revDomain_moritaDomainMap σ hσ g h x y

/-- The reverse of a family of composite algebras is one. -/
theorem isMoritaFamily_revFamily
    {s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj p)}
    (hs : IsMoritaFamily (S.gridDiagram n) s) :
    IsMoritaFamily (S.gridDiagram n) (S.revFamily σ s) := by
  refine ⟨fun i r ↦ ?_, fun e ↦ ?_, fun p' f v' g i r ↦ ?_⟩
  · rw [S.atVertex_revFamily σ]
    exact S.preservesCocartesian_revSection _ (hs.1 i r)
  · rintro ⟨a, ha⟩ hb
    refine SSet.isEquivalenceEdge_mk'_app (hs.2.1 ((revDomain σ v q).app _ e) ?_ hb) _
    exact ⟨(nerveMap (revOver (σ ∘ Fin.castSucc) ((firstIndices n).obj v)).op).app _ a,
      (congrArg ((nerveMap (revOver (σ ∘ Fin.castSucc) ((firstIndices n).obj v)).op).app _)
        ha).trans (NatTrans.naturality_apply _ _ _)⟩
  · rw [S.transport_revFamily σ hσ, S.atVertex_revFamily σ]
    exact S.isCompositeAlgebra_revSection _ (hs.2.2 f (revHom σ g) i r)

/-- Reversal on the space of composite algebras at an index. -/
noncomputable def revLevel (p : SegalGamma) (v : MultiSimplex (n + 1)) :
    (S.moritaGamma n).obj (p, op v) ⟶ (S.moritaGamma n).obj (p, op v) where
  app q := ↾fun s ↦ ⟨S.revFamily σ s.1, S.isMoritaFamily_revFamily σ hσ s.2⟩
  naturality q q' h := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext <| by
    show S.revFamily σ (s.1.transport ((S.gridDiagram n).map (𝟙 p)) (𝟙 v) h.unop) =
      (S.revFamily σ s.1).transport ((S.gridDiagram n).map (𝟙 p)) (𝟙 v) h.unop
    rw [S.transport_revFamily σ hσ, revHom_id]

theorem revLevel_revLevel (p : SegalGamma) (v : MultiSimplex (n + 1)) :
    S.revLevel σ hσ p v ≫ S.revLevel σ hσ p v = 𝟙 _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (S.revFamily_revFamily σ s.1)

/-- **The higher Morita category with some of the first `n` directions reversed is isomorphic to
itself**, naturally in finite pointed sets and in the indices. -/
noncomputable def revMoritaGamma :
    (𝟭 SegalGamma).prod (reverse σ).op ⋙ S.moritaGamma n ≅ S.moritaGamma n :=
  NatIso.ofComponents
    (fun a ↦
      { hom := S.revLevel σ hσ a.1 a.2.unop
        inv := S.revLevel σ hσ a.1 a.2.unop
        hom_inv_id := S.revLevel_revLevel σ hσ _ _
        inv_hom_id := S.revLevel_revLevel σ hσ _ _ })
    fun {a b} g ↦ SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext <| by
      show S.revFamily σ
          (s.1.transport ((S.gridDiagram n).map g.1) (revHom σ g.2.unop) (𝟙 _)) =
        (S.revFamily σ s.1).transport ((S.gridDiagram n).map g.1) g.2.unop (𝟙 _)
      exact (S.transport_revFamily σ hσ _ _ _ _).symm

variable (hn : 1 ≤ n) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn n))

end SymmetricMonoidalQuasicategory

end Canon
