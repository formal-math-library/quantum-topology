/-
Composable lax triangles as points of the décalage at a mark.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.MarkedDecalage
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedPairs

/-!
# Lax triangles in the décalage

A point of the décalage at a mark is a simplex with first vertex at the mark and a path from its
face opposite to that vertex to a degenerate one. When columns contract onto their bottoms and
edges lift paths of their first vertices, composable triangles with squares on their long sides
give composable points of the décalage with exactly these underlying simplices.

## Main definitions

* `FusionFieldTheory.MarkedDecalage.spaceMk`: points of the décalage, from their three parts.

## Main results

* `FusionFieldTheory.MarkedDecalage.exists_pairPoints`: **composable triangles with squares.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open HigherCat HigherCat.Bridge
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.MarkedDecalage

section Points

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  (σ : W _⦋0⦌ ⟶ discreteSpace S) (s : S) {a b : ℕ}

/-- The mark of the first vertex of a simplex. -/
abbrev firstMarkApp (a b : ℕ) : (W _⦋a + 1⦌) _⦋b⦌ ⟶ discrete.obj S :=
  ((firstMark σ).app (op ⦋a⦌)).app (op ⦋b⦌)

/-- The face opposite to the first vertex. -/
abbrev outerApp (W : SimplicialObject (SimplicialObject SSet.{u})) (a b : ℕ) :
    (W _⦋a + 1⦌) _⦋b⦌ ⟶ (W _⦋a⦌) _⦋b⦌ :=
  (W.map (SimplexCategory.δ (0 : Fin (a + 2))).op).app (op ⦋b⦌)

/-- The degeneracy from the bottom. -/
abbrev lowerApp (W : SimplicialObject (SimplicialObject SSet.{u})) (a b : ℕ) :
    (W _⦋a⦌) _⦋0⦌ ⟶ (W _⦋a⦌) _⦋b⦌ :=
  (W _⦋a⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op

variable {σ s}

/-- The pointed simplex of a simplex at the mark. -/
def pointedMk (ω : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b⦌) (hω : ω ≫ firstMarkApp σ a b = SSet.const s) :
    Δ[0] ⟶ (pointed σ s _⦋a⦌) _⦋b⦌ :=
  hoPullback.lift (a := ω) (b := 𝟙 Δ[0]) (hω.trans (Category.id_comp _).symm)

/-- The simplex under a pointed simplex. -/
theorem pointedMk_fst (ω : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b⦌)
    (hω : ω ≫ firstMarkApp σ a b = SSet.const s) :
    pointedMk ω hω ≫ ((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
      (markPoint s))).app (op ⦋a⦌)).app (op ⦋b⦌) = ω :=
  hoPullback.lift_fst _

/-- **The point of the décalage** of a simplex at the mark, a simplex of the bottom and a path
from the face opposite to the first vertex to the degenerate one. -/
def spaceMk (ω : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b⦌) (hω : ω ≫ firstMarkApp σ a b = SSet.const s)
    (x : Δ[0] ⟶ (W _⦋a⦌) _⦋0⦌) (P : Δ[1] ⟶ (W _⦋a⦌) _⦋b⦌)
    (h₀ : intervalVertex 0 ≫ P = ω ≫ outerApp W a b)
    (h₁ : intervalVertex 1 ≫ P = x ≫ lowerApp W a b) :
    Δ[0] ⟶ (space σ s _⦋a⦌) _⦋b⦌ :=
  hoPullback.mk (pointedMk ω hω) x (pathSpace.ofHom P)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ outerApp W a b) (pointedMk_fst ω hω))).trans
      (h₀.symm.trans (pathSpace.ofHom_ev P 0).symm))
    (h₁.symm.trans (pathSpace.ofHom_ev P 1).symm)

/-- The simplex under a point of the décalage. -/
theorem spaceMk_forget (ω : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b⦌) (hω : ω ≫ firstMarkApp σ a b = SSet.const s)
    (x : Δ[0] ⟶ (W _⦋a⦌) _⦋0⦌) (P : Δ[1] ⟶ (W _⦋a⦌) _⦋b⦌)
    (h₀ : intervalVertex 0 ≫ P = ω ≫ outerApp W a b)
    (h₁ : intervalVertex 1 ≫ P = x ≫ lowerApp W a b) :
    spaceMk ω hω x P h₀ h₁ ≫ ((forget σ s).app (op ⦋a⦌)).app (op ⦋b⦌) = ω := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (pointedMk_fst ω hω))
  exact congrArg (· ≫ _) (hoPullback.mk_fst _ _ _ _ _)

/-- The pointed part of a point of the décalage. -/
theorem spaceMk_fst (ω : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b⦌) (hω : ω ≫ firstMarkApp σ a b = SSet.const s)
    (x : Δ[0] ⟶ (W _⦋a⦌) _⦋0⦌) (P : Δ[1] ⟶ (W _⦋a⦌) _⦋b⦌)
    (h₀ : intervalVertex 0 ≫ P = ω ≫ outerApp W a b)
    (h₁ : intervalVertex 1 ≫ P = x ≫ lowerApp W a b) :
    spaceMk ω hω x P h₀ h₁ ≫ hoPullback.fst _ _ = pointedMk ω hω :=
  hoPullback.mk_fst _ _ _ _ _

variable {a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌)

/-- **The operators in the first direction** act on the three parts. -/
theorem spaceMk_map (ω : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b⦌) (hω : ω ≫ firstMarkApp σ a b = SSet.const s)
    (x : Δ[0] ⟶ (W _⦋a⦌) _⦋0⦌) (P : Δ[1] ⟶ (W _⦋a⦌) _⦋b⦌)
    (h₀ : intervalVertex 0 ≫ P = ω ≫ outerApp W a b)
    (h₁ : intervalVertex 1 ≫ P = x ≫ lowerApp W a b)
    (ω' : Δ[0] ⟶ (W _⦋a' + 1⦌) _⦋b⦌) (hω' : ω' ≫ firstMarkApp σ a' b = SSet.const s)
    (x' : Δ[0] ⟶ (W _⦋a'⦌) _⦋0⦌) (P' : Δ[1] ⟶ (W _⦋a'⦌) _⦋b⦌) (h₀' h₁')
    (e : ω ≫ (W.map (shiftHom θ).op).app (op ⦋b⦌) = ω') (ex : x ≫ (W.map θ.op).app (op ⦋0⦌) = x')
    (eP : P ≫ (W.map θ.op).app (op ⦋b⦌) = P') :
    spaceMk ω hω x P h₀ h₁ ≫ ((space σ s).map θ.op).app (op ⦋b⦌) =
      spaceMk ω' hω' x' P' h₀' h₁' := by
  have hf := congrArg (fun t : (pointed σ s _⦋a⦌) ⟶ W _⦋a'⦌ ↦ t.app (op ⦋b⦌))
    ((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)) ≫
      outerFace W).naturality θ.op).symm
  have hg := congrArg (fun t : (lowerRows W _⦋a⦌) ⟶ W _⦋a'⦌ ↦ t.app (op ⦋b⦌))
    ((lowerMap W).naturality θ.op).symm
  have hf₀ := congrArg (fun t : (shifted W _⦋a⦌) ⟶ _ ↦ t.app (op ⦋b⦌))
    ((firstMark σ).naturality θ.op).symm
  have hg₀ := congrArg (fun t : terminalSpace ⟶ discreteSpace S ↦ t.app (op ⦋b⦌))
    (((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)).naturality θ.op).symm
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (spaceMk ω hω x P h₀ h₁ ≫ ·) (hoPullback.map_fst _ _ _ hf hg)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine ((congrArg (· ≫ _) (spaceMk_fst ω hω x P h₀ h₁)).trans ?_).trans
      (spaceMk_fst ω' hω' x' P' h₀' h₁').symm
    refine hoPullback.hom_ext_of_hasConstantPaths (hasConstantPaths_discrete S) ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (pointedMk ω hω ≫ ·) (hoPullback.map_fst _ _ _ hf₀ hg₀)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (pointedMk_fst ω hω)).trans (e.trans (pointedMk_fst ω' hω').symm)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (spaceMk ω hω x P h₀ h₁ ≫ ·) (hoPullback.map_snd _ _ _ hf hg)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact ((congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).trans ex).trans
      (hoPullback.mk_snd _ _ _ _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (spaceMk ω hω x P h₀ h₁ ≫ ·) (hoPullback.map_path _ _ _ hf hg)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans ?_
    exact ((pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom eP)).trans
      (hoPullback.mk_path _ _ _ _ _).symm

/-- **The operators in the second direction** act on the simplex and the path. -/
theorem spaceMk_column (ω : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b⦌)
    (hω : ω ≫ firstMarkApp σ a b = SSet.const s)
    (x : Δ[0] ⟶ (W _⦋a⦌) _⦋0⦌) (P : Δ[1] ⟶ (W _⦋a⦌) _⦋b⦌)
    (h₀ : intervalVertex 0 ≫ P = ω ≫ outerApp W a b)
    (h₁ : intervalVertex 1 ≫ P = x ≫ lowerApp W a b)
    (ω' : Δ[0] ⟶ (W _⦋a + 1⦌) _⦋b'⦌) (hω' : ω' ≫ firstMarkApp σ a b' = SSet.const s)
    (x' : Δ[0] ⟶ (W _⦋a⦌) _⦋0⦌) (P' : Δ[1] ⟶ (W _⦋a⦌) _⦋b'⦌) (h₀' h₁')
    (e : ω ≫ (W _⦋a + 1⦌).map θ'.op = ω') (ex : x = x')
    (eP : P ≫ (W _⦋a⦌).map θ'.op = P') :
    spaceMk ω hω x P h₀ h₁ ≫ (space σ s _⦋a⦌).map θ'.op =
      spaceMk ω' hω' x' P' h₀' h₁' := by
  have hf := (((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
    (markPoint s)) ≫ outerFace W).app (op ⦋a⦌)).naturality θ'.op).symm
  have hg := (((lowerMap W).app (op ⦋a⦌)).naturality θ'.op).symm
  have hf₀ := (((firstMark σ).app (op ⦋a⦌)).naturality θ'.op).symm
  have hg₀ := ((((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)).app (op ⦋a⦌)).naturality
    θ'.op).symm
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (spaceMk ω hω x P h₀ h₁ ≫ ·) (hoPullback.map_fst _ _ _ hf hg)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine ((congrArg (· ≫ _) (spaceMk_fst ω hω x P h₀ h₁)).trans ?_).trans
      (spaceMk_fst ω' hω' x' P' h₀' h₁').symm
    refine hoPullback.hom_ext_of_hasConstantPaths (hasConstantPaths_discrete S) ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (pointedMk ω hω ≫ ·) (hoPullback.map_fst _ _ _ hf₀ hg₀)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (pointedMk_fst ω hω)).trans (e.trans (pointedMk_fst ω' hω').symm)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (spaceMk ω hω x P h₀ h₁ ≫ ·) (hoPullback.map_snd _ _ _ hf hg)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine ((congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).trans ?_).trans
      (hoPullback.mk_snd _ _ _ _ _).symm
    exact (Category.comp_id x).trans ex
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (spaceMk ω hω x P h₀ h₁ ≫ ·) (hoPullback.map_path _ _ _ hf hg)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans ?_
    exact ((pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom eP)).trans
      (hoPullback.mk_path _ _ _ _ _).symm

end Points

section Pairs

open FusionFieldTheory.LaxSpan (bottom still row longSide still_bottom still_pinnedι row_vertexApp
  side_vertexApp exists_pinned_columnPath intervalVertex_eq_boundary)

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}

/-- **A column moves to one standing still**, over a given path of its bottom. -/
theorem exists_stillPath (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp (bottom Y))
    (y : Δ[0] ⟶ (pinned Y _⦋0⦌) _⦋1⦌) (b : Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋0⦌)
    (hb : intervalVertex 0 ≫ b = y ≫ bottom (pinned Y)) :
    ∃ c : Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋1⦌, c ≫ bottom (pinned Y) = b ∧ intervalVertex 0 ≫ c = y ∧
      intervalVertex 1 ≫ c = (intervalVertex 1 ≫ b) ≫ still (pinned Y) := by
  let ι₀ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)
  let ι₁ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)
  let e : Fin 2 → (Δ[0] ⟶ (pinned Y _⦋0⦌) _⦋1⦌) :=
    ![y, (intervalVertex 1 ≫ b) ≫ still (pinned Y)]
  have he : ∀ i, e i ≫ bottom (pinned Y) = intervalVertex i ≫ b := by
    refine Fin.forall_fin_two.2 ⟨hb.symm, ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (still_bottom _)).trans
      (Category.comp_id _))
  let d := HigherCat.boundaryOneDesc (SSet.yonedaEquiv (e 0 ≫ ι₁)) (SSet.yonedaEquiv (e 1 ≫ ι₁))
  have hd : ∀ i, SSet.boundary.ι (1 - i) ≫ d = e i ≫ ι₁ := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (HigherCat.boundary_ι_one_comp_boundaryOneDesc _ _).trans
        (HigherCat.eq_const_yonedaEquiv _).symm
    · exact (HigherCat.boundary_ι_zero_comp_boundaryOneDesc _ _).trans
        (HigherCat.eq_const_yonedaEquiv _).symm
  have sq : CommSq d (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι (bottom Y) (b ≫ ι₀) := ⟨by
    refine SSet.boundary.hom_ext fun i ↦ ?_
    obtain ⟨i, rfl⟩ : ∃ j, i = 1 - j := ⟨1 - i, by simp⟩
    rw [← Category.assoc, hd, ← Category.assoc, ← intervalVertex_eq_boundary, Category.assoc]
    refine (congrArg (e i ≫ ·) (((pinnedι Y).app (op ⦋0⦌)).naturality _).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι₀) (he i)).trans
      (Category.assoc _ _ _))⟩
  have := hY (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
    (inferInstanceAs (Mono (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι))
  obtain ⟨c, hc, hcb, hce⟩ := exists_pinned_columnPath hY sq.lift b sq.fac_right.symm e
    (fun i ↦ by rw [intervalVertex_eq_boundary, Category.assoc, sq.fac_left, hd]) he
  exact ⟨c, hcb, hce 0, hce 1⟩

/-- **An edge follows a path of its first vertex.** -/
theorem exists_edgePath (hrows : ∀ a, IsSegalSpace (Y.obj a))
    [Fibration (vertexApp Y (op ⦋1⦌) (op ⦋0⦌) 0)] (e : Δ[0] ⟶ (pinned Y _⦋1⦌) _⦋0⦌)
    (b : Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋0⦌)
    (hb : intervalVertex 0 ≫ b = e ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0) :
    ∃ P : Δ[1] ⟶ (pinned Y _⦋1⦌) _⦋0⦌, intervalVertex 0 ≫ P = e ∧
      P ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0 = b := by
  let ι₀ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)
  let ι₁ := ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)
  obtain ⟨Q, hQ₀, hQ⟩ := HigherCat.exists_path_lift_at (vertexApp Y (op ⦋1⦌) (op ⦋0⦌) 0) 0
    (e ≫ ι₁) (b ≫ ι₀) (by
      rw [← Category.assoc, hb, Category.assoc, pinnedι_vertexApp, Category.assoc])
  have := CobordismLow.DimensionTwo.DualPart.fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨b₁, hb₁₀, hb₁⟩ := HigherCat.exists_path_lift_at ι₀ 0
    (e ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 1) (Q ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) 1) (by
      rw [← Category.assoc, hQ₀, Category.assoc, Category.assoc, pinnedι_vertexApp])
  obtain ⟨P, hP, hPv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋0⦌) Q ![b, b₁]
    fun v ↦ by
      fin_cases v
      · exact hQ.symm
      · exact hb₁
  refine ⟨P, pinned_hom_ext ((Category.assoc _ _ _).trans (by rw [hP, hQ₀])) fun v ↦ ?_, hPv 0⟩
  rw [Category.assoc, hPv]
  fin_cases v
  · exact hb
  · exact hb₁₀

variable {s : levelPoint Y 0}

/-- The mark of a square is that of its bottom. -/
theorem square_firstMark (k : Δ[0] ⟶ (pinned Y _⦋1⦌) _⦋1⦌)
    (hk : k ≫ row (pinned Y) 0 ≫ firstMarkApp (pinnedMark Y) 0 0 =
        (SSet.const (Y := discrete.obj (levelPoint Y 0)) s)) :
    k ≫ firstMarkApp (pinnedMark Y) 0 1 =
      (SSet.const (Y := discrete.obj (levelPoint Y 0)) s) := by
  refine Eq.trans ?_ hk
  refine congrArg (k ≫ ·) ?_
  refine Eq.trans (Category.comp_id _).symm ?_
  exact (((firstMark (pinnedMark Y)).app (op ⦋0⦌)).naturality
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op).symm

/-- A column standing still has its vertex as top. -/
theorem still_top (W : SimplicialObject (SimplicialObject SSet.{0})) :
    still W ≫ (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp,
    Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]

/-- The mark of a face with the first vertex is that of the simplex. -/
theorem face_firstMark (θ : Δ[0] ⟶ (pinned Y _⦋2⦌) _⦋0⦌) (j : Fin 2) :
    θ ≫ ((pinned Y).map (shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) ≫
        firstMarkApp (pinnedMark Y) 0 0 = θ ≫ firstMarkApp (pinnedMark Y) 1 0 := by
  refine congrArg (θ ≫ ·) ?_
  exact (congrArg (fun t : (shifted (pinned Y) _⦋1⦌) ⟶ _ ↦ t.app (op ⦋0⦌))
    ((firstMark (pinnedMark Y)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)).trans
      (Category.comp_id _)

/-- The faces of a triangle with its first vertex. -/
theorem shiftHom_const_vertex :
    shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = SimplexCategory.δ (2 : Fin 3) ∧
      shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = SimplexCategory.δ (1 : Fin 3) := by
  constructor <;> decide

/-- **A triangle with a square on its long side and a path of its outer edge** underlie composable
points of the décalage, the column of the square moving to one standing still. -/
theorem exists_halfPoints (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp (bottom Y))
    (θ : Δ[0] ⟶ (pinned Y _⦋2⦌) _⦋0⦌) (k : Δ[0] ⟶ (pinned Y _⦋1⦌) _⦋1⦌)
    (hs : θ ≫ firstMarkApp (pinnedMark Y) 1 0 = (SSet.const (Y := discrete.obj (levelPoint Y 0)) s))
    (hglue : k ≫ row (pinned Y) 0 = θ ≫ longSide (pinned Y))
    (P : Δ[1] ⟶ (pinned Y _⦋1⦌) _⦋0⦌)
    (hP : intervalVertex 0 ≫ P = θ ≫ outerApp (pinned Y) 1 0) :
    ∃ (t : Δ[0] ⟶ (space (pinnedMark Y) s _⦋1⦌) _⦋0⦌)
      (x : Δ[0] ⟶ (space (pinnedMark Y) s _⦋0⦌) _⦋1⦌),
      t ≫ ((forget (pinnedMark Y) s).app (op ⦋1⦌)).app (op ⦋0⦌) = θ ∧
      x ≫ ((forget (pinnedMark Y) s).app (op ⦋0⦌)).app (op ⦋1⦌) = k ∧
      t ≫ ((space (pinnedMark Y) s).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) =
        x ≫ (space (pinnedMark Y) s _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ∧
      (∀ (H₀ hH₀ x₀ Q₀ h₀ h₁),
        θ ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) = H₀ →
        intervalVertex 1 ≫ P ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0 = x₀ →
        P ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0 = Q₀ →
        t ≫ ((space (pinnedMark Y) s).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) =
          spaceMk (a := 0) (b := 0) H₀ hH₀ x₀ Q₀ h₀ h₁) ∧
      ∃ (Q : Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋0⦌)
        (hω : (k ≫ row (pinned Y) 1) ≫ firstMarkApp (pinnedMark Y) 0 0 =
          (SSet.const (Y := discrete.obj (levelPoint Y 0)) s))
        (h₀ : intervalVertex 0 ≫ Q = (k ≫ row (pinned Y) 1) ≫ outerApp (pinned Y) 0 0)
        (h₁ : intervalVertex 1 ≫ Q = (intervalVertex 1 ≫ Q) ≫ lowerApp (pinned Y) 0 0),
        x ≫ (space (pinnedMark Y) s _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
          spaceMk (k ≫ row (pinned Y) 1) hω (intervalVertex 1 ≫ Q) Q h₀ h₁ := by
  let W := pinned Y
  have hlow : ∀ a, lowerApp W a 0 = 𝟙 _ := fun a ↦ by
    rw [lowerApp, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  have hout : outerApp W 0 1 = vertexApp W (op ⦋1⦌) (op ⦋1⦌) 1 := by
    rw [outerApp, vertexApp]
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ (W.map θ.op).app (op ⦋1⦌)) (by decide)
  let t := spaceMk θ hs (intervalVertex 1 ≫ P) P hP
    (by rw [hlow, Category.comp_id])
  have hk : k ≫ row W 0 ≫ firstMarkApp (pinnedMark Y) 0 0 =
      (SSet.const (Y := discrete.obj (levelPoint Y 0)) s) := by
    rw [← Category.assoc, hglue, Category.assoc, longSide, ← shiftHom_const_vertex.2,
      face_firstMark, hs]
  let b := P ≫ vertexApp W (op ⦋1⦌) (op ⦋0⦌) 1
  have hb : intervalVertex 0 ≫ b = (k ≫ outerApp W 0 1) ≫ bottom W := by
    rw [hout, Category.assoc, ← row_vertexApp, ← Category.assoc, ← Category.assoc, hP, hglue,
      Category.assoc, Category.assoc, side_vertexApp]
    exact congrArg (θ ≫ ·) (side_vertexApp W 1 1).symm
  obtain ⟨H, hHb, hH₀, hH₁⟩ := exists_stillPath hY _ b hb
  let x := spaceMk (a := 0) (b := 1) k (square_firstMark k hk) (intervalVertex 1 ≫ b) H hH₀ hH₁
  have htop : ∀ j : Fin 2, outerApp W 0 1 ≫
      (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = row W j ≫ outerApp W 0 0 := fun j ↦
    ((W.map (SimplexCategory.δ (0 : Fin 2)).op).naturality _).symm
  refine ⟨t, x, spaceMk_forget _ _ _ _ _ _, spaceMk_forget _ _ _ _ _ _, ?_, ?_, ?_⟩
  · have hω : (k ≫ row W 0) ≫ firstMarkApp (pinnedMark Y) 0 0 =
        (SSet.const (Y := discrete.obj (levelPoint Y 0)) s) := (Category.assoc _ _ _).trans hk
    have h₀ : intervalVertex 0 ≫ b = (k ≫ row W 0) ≫ outerApp W 0 0 := by
      rw [hb, Category.assoc, Category.assoc, ← htop]
    have h₁ : intervalVertex 1 ≫ b = (intervalVertex 1 ≫ b) ≫ lowerApp W 0 0 := by
      rw [hlow, Category.comp_id]
    refine (spaceMk_map _ _ _ _ _ _ _ _ hω _ _ h₀ h₁ ?_ (Category.assoc _ _ _) rfl).trans
      (spaceMk_column _ _ _ _ _ _ _ _ hω _ _ h₀ h₁ rfl rfl hHb).symm
    rw [hglue, longSide, ← shiftHom_const_vertex.2]
  · intro H₀ hH₀ x₀ Q₀ h₀ h₁ e₀ ex eQ
    refine spaceMk_map _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ((Category.assoc _ _ _).trans ex) eQ
    rw [shiftHom_const_vertex.1]
    exact e₀
  · let Q := H ≫ (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
    have hω : (k ≫ row W 1) ≫ firstMarkApp (pinnedMark Y) 0 0 =
        (SSet.const (Y := discrete.obj (levelPoint Y 0)) s) := by
      refine Eq.trans ?_ (square_firstMark k hk)
      refine (Category.assoc _ _ _).trans (congrArg (k ≫ ·) ?_)
      exact (((firstMark (pinnedMark Y)).app (op ⦋0⦌)).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op).trans (Category.comp_id _)
    have hQ₁ : intervalVertex 1 ≫ Q = intervalVertex 1 ≫ b := by
      rw [← Category.assoc, hH₁, Category.assoc, still_top, Category.comp_id]
    refine ⟨Q, hω, ?_, ?_, spaceMk_column _ _ _ _ _ _ _ _ hω _ _ _ _ rfl hQ₁.symm rfl⟩
    · rw [← Category.assoc, hH₀, Category.assoc, Category.assoc, ← htop]
    · rw [hlow, Category.comp_id]

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp (bottom Y))
  [Fibration (vertexApp Y (op ⦋1⦌) (op ⦋0⦌) 0)]
  (θ : Fin 2 → (Δ[0] ⟶ (pinned Y _⦋2⦌) _⦋0⦌)) (k : Fin 2 → (Δ[0] ⟶ (pinned Y _⦋1⦌) _⦋1⦌))
  (hs : ∀ j, θ j ≫ firstMarkApp (pinnedMark Y) 1 0 =
      (SSet.const (Y := discrete.obj (levelPoint Y 0)) s))
  (hglue : ∀ j, k j ≫ row (pinned Y) 0 = θ j ≫ longSide (pinned Y))
  (hmid : k 0 ≫ row (pinned Y) 1 =
    θ 1 ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))

include hrows hY hs hglue hmid in
/-- **Composable triangles with squares** are underlying composable points of the décalage. -/
theorem exists_pairPoints :
    ∃ (t : Fin 2 → (Δ[0] ⟶ (space (pinnedMark Y) s _⦋1⦌) _⦋0⦌))
      (x : Fin 2 → (Δ[0] ⟶ (space (pinnedMark Y) s _⦋0⦌) _⦋1⦌)),
      (∀ j, t j ≫ ((forget (pinnedMark Y) s).app (op ⦋1⦌)).app (op ⦋0⦌) = θ j) ∧
      (∀ j, x j ≫ ((forget (pinnedMark Y) s).app (op ⦋0⦌)).app (op ⦋1⦌) = k j) ∧
      (∀ j, t j ≫ ((space (pinnedMark Y) s).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) =
        x j ≫ (space (pinnedMark Y) s _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ∧
      x 0 ≫ (space (pinnedMark Y) s _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
        t 1 ≫ ((space (pinnedMark Y) s).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) := by
  obtain ⟨t₀, x₀, ht₀, hx₀, hg₀, -, Q, hω, h₀, h₁, htop⟩ := exists_halfPoints hY (θ 0) (k 0)
    (hs 0) (hglue 0)
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ θ 0 ≫ outerApp (pinned Y) 1 0)
    (by rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (intervalVertex 0 ≫ _)
      (𝟙 _), Category.id_comp])
  have hb : intervalVertex 0 ≫ Q =
      (θ 1 ≫ outerApp (pinned Y) 1 0) ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0 := by
    rw [h₀, hmid, Category.assoc, Category.assoc]
    refine congrArg (θ 1 ≫ ·) ?_
    rw [outerApp, outerApp, vertexApp, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ ((pinned Y).map f.op).app (op ⦋0⦌)) (by decide)
  obtain ⟨P, hP₀, hP⟩ := exists_edgePath hrows _ Q hb
  obtain ⟨t₁, x₁, ht₁, hx₁, hg₁, hstart, -⟩ := exists_halfPoints hY (θ 1) (k 1)
    (hs 1) (hglue 1) P hP₀
  refine ⟨![t₀, t₁], ![x₀, x₁], Fin.forall_fin_two.2 ⟨ht₀, ht₁⟩, Fin.forall_fin_two.2 ⟨hx₀, hx₁⟩,
    Fin.forall_fin_two.2 ⟨hg₀, hg₁⟩, htop.trans (hstart _ hω _ _ h₀ h₁ hmid.symm ?_ hP).symm⟩
  rw [hP]

end Pairs

end FusionFieldTheory.MarkedDecalage
