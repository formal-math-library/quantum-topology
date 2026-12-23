import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended

/-!
# Edges of the higher Morita category from equivalences of sections

A section over the maps into the first indices of `v` and an interval, invertible along the
interval and with composite algebras at both ends, repeated at every vertex of the last index, is
an edge of the space of composite algebras between the vertices of its ends.

## Main definitions and results

* `Canon.NerveSection.homotopyFamily`
* `Canon.SymmetricMonoidalQuasicategory.sectionEdge` and its ends
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ}

namespace NerveSection

variable {F F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- A section over the maps into the first indices of `v` and an interval as a family constant in
the last index. -/
noncomputable def homotopyFamily (v : MultiSimplex (n + 1))
    (H : NerveSection (fst (nerve (Over ((firstIndices n).obj v))ᵒᵖ) Δ[1] ≫
      nerveMap (Over.forget ((firstIndices n).obj v)).op) F) :
    NerveSection (moritaProjection v ⦋1⦌) F :=
  H.pullback (lift (fst _ _) (snd _ _ ≫ snd _ _))

variable {v : MultiSimplex (n + 1)}
  (H : NerveSection (fst (nerve (Over ((firstIndices n).obj v))ᵒᵖ) Δ[1] ≫
    nerveMap (Over.forget ((firstIndices n).obj v)).op) F)

/-- A homotopy restricted along a map of the indices and pushed along a map of diagrams. -/
noncomputable def transportHomotopy (φ : F ⟶ F') {v' : MultiSimplex (n + 1)} (g : v' ⟶ v) :
    NerveSection (fst (nerve (Over ((firstIndices n).obj v'))ᵒᵖ) Δ[1] ≫
      nerveMap (Over.forget ((firstIndices n).obj v')).op) F' :=
  (H.push φ).pullback (nerveMap (Over.map ((firstIndices n).map g)).op ▷ _)

/-- A transported family of a homotopy is the family of the transported homotopy. -/
theorem transport_homotopyFamily (φ : F ⟶ F') {v' : MultiSimplex (n + 1)} (g : v' ⟶ v) :
    (homotopyFamily v H).transport φ g (𝟙 ⦋1⦌) = homotopyFamily v' (H.transportHomotopy φ g) := by
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, t⟩ ↦ ?_)
  refine congrArg ((φ.app _).app d) (eq_of_heq (app_heq H (Prod.ext rfl ?_)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id ⦋1⦌) d) t

/-- The end of the family of a homotopy is the constant family of its end. -/
theorem transport_homotopyFamily_end {r : Fin 2}
    {s : NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op) F}
    (hs : ∀ {d : SimplexCategoryᵒᵖ} (x : (nerve (Over ((firstIndices n).obj v))ᵒᵖ).obj d),
      H.app (m := d) (x, SSet.stdSimplex.const 1 r d) = s.app x) :
    (homotopyFamily v H).transport (𝟙 F) (𝟙 v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) =
      constFamily v ⦋0⦌ s := by
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, t⟩ ↦ ?_)
  show H.app (((nerveMap (Over.map ((firstIndices n).map (𝟙 v))).op).app d σ),
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).app d t) = s.app σ
  refine eq_of_heq ((app_heq H (Prod.ext ?_ ?_)).trans (heq_of_eq (hs σ)))
  · show σ ⋙ (Over.map ((firstIndices n).map (𝟙 v))).op = σ
    rw [CategoryTheory.Functor.map_id, Over.mapId_eq]
    rfl
  · exact SSet.stdSimplex.ext _ _ fun l ↦ rfl

end NerveSection

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u}) {p p' : SegalGamma} (hn : 1 ≤ n)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {v : MultiSimplex (n + 1)}
  (H : NerveSection (fst (nerve (Over ((firstIndices n).obj v))ᵒᵖ) Δ[1] ≫
    nerveMap (Over.forget ((firstIndices n).obj v)).op) ((S.gridDiagram n).obj p))
  (s : Fin 2 → NerveSection (nerveMap (Over.forget ((firstIndices n).obj v)).op)
    ((S.gridDiagram n).obj p))
  (hs : ∀ (r : Fin 2) {d : SimplexCategoryᵒᵖ} (x : (nerve (Over ((firstIndices n).obj v))ᵒᵖ).obj d),
    H.app (m := d) (x, SSet.stdSimplex.const 1 r d) = (s r).app x)
  (halg : ∀ r, (s r).PreservesCocartesian (inert n)) (hcomp : ∀ r, IsCompositeAlgebra (s r))
  (hinv : ∀ x : (nerve (Over ((firstIndices n).obj v))ᵒᵖ) _⦋0⦌,
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
      ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))

include hn hgood s hs halg hcomp hinv in
/-- A homotopy between composite algebras gives a family of composite algebras. -/
theorem isMoritaFamily_homotopyFamily :
    IsMoritaFamily (S.gridDiagram n) (NerveSection.homotopyFamily v H) := by
  have hat : ∀ i r, (NerveSection.homotopyFamily v H).atVertex i r = s r := fun i r ↦
    NerveSection.ext (funext fun d ↦ funext fun x ↦ hs r x)
  refine ⟨fun i r ↦ (hat i r).symm ▸ halg r, ?_, fun p' f v' g i r ↦ ?_⟩
  · rintro ⟨σ, w, t⟩ ⟨a, ha⟩ ⟨b, hb⟩
    dsimp only at ha hb
    subst ha hb
    rcases NerveSection.interval_edge_cases t with rfl | ⟨r, rfl⟩
    · exact hinv a
    · exact (NerveSection.homotopyFamily v H).isEquivalenceEdge_app_degenerate
        ((a, b, SSet.stdSimplex.const 1 r _) : (moritaDomain v ⦋1⦌) _⦋0⦌)
  · have h := (S.sectionVertex hn hgood v (s r) (halg r) (hcomp r)).2.2.2 f g i 0
    refine (congrArg IsCompositeAlgebra ?_).mpr h
    refine NerveSection.ext (funext fun d ↦ funext fun x ↦ ?_)
    exact congrArg (((S.gridDiagram n).map f).app _ |>.app d) (hs r _)

/-- The edge of the higher Morita category of a homotopy between composite algebras. -/
noncomputable def sectionEdge : ((S.moritaGamma n).obj (p, op v)) _⦋1⦌ :=
  ⟨NerveSection.homotopyFamily v H,
    S.isMoritaFamily_homotopyFamily hn hgood H s hs halg hcomp hinv⟩

/-- The edge of a homotopy starts at the vertex of its first end. -/
theorem δ_one_sectionEdge :
    ((S.moritaGamma n).obj (p, op v)).δ 1 (S.sectionEdge hn hgood H s hs halg hcomp hinv) =
      S.sectionVertex hn hgood v (s 0) (halg 0) (hcomp 0) := by
  refine Subtype.ext ?_
  show (NerveSection.homotopyFamily v H).transport ((S.gridDiagram n).map (𝟙 p)) (𝟙 v) _ = _
  rw [CategoryTheory.Functor.map_id]
  refine Eq.trans (congrArg _ ?_) (NerveSection.transport_homotopyFamily_end H (hs 0))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l ↦ by fin_cases l; rfl))

/-- The edge of a homotopy ends at the vertex of its second end. -/
theorem δ_zero_sectionEdge :
    ((S.moritaGamma n).obj (p, op v)).δ 0 (S.sectionEdge hn hgood H s hs halg hcomp hinv) =
      S.sectionVertex hn hgood v (s 1) (halg 1) (hcomp 1) := by
  refine Subtype.ext ?_
  show (NerveSection.homotopyFamily v H).transport ((S.gridDiagram n).map (𝟙 p)) (𝟙 v) _ = _
  rw [CategoryTheory.Functor.map_id]
  refine Eq.trans (congrArg _ ?_) (NerveSection.transport_homotopyFamily_end H (hs 1))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l ↦ by fin_cases l; rfl))

end SymmetricMonoidalQuasicategory

end Canon
