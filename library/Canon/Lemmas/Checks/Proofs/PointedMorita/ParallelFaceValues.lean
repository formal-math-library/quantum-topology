import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationCells
import Canon.Lemmas.Checks.Proofs.PointedMorita.FirstCoordinate
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelFaces

/-!
# The 1-morphisms of a chain that is given by a factorization algebra

Let a chain of two 1-morphisms of the pointed Morita category be given by an algebra that has the
values of a factorization algebra `F` on `ℝⁿ`, with two parallel marked hyperplanes, on grids of
boxes.  Then the first and the second 1-morphism are the restrictions of `F` to neighbourhoods of
the two hyperplanes, and their composite is the push-forward of `F` along the collapse of the
interval between them.

## Main results

* `HigherCat.PointedPresentation.isCell_edge`: the edges of the chain.
* `HigherCat.PointedPresentation.isCell_edge_first`,
  `HigherCat.PointedPresentation.isCell_edge_second`: the two 1-morphisms.
* `HigherCat.PointedPresentation.isCell_edge_composite`: their composite.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite TopologicalSpace Topology
open InfinityCat FactorizationHomology Checks.PointedMorita

namespace FactorizationHomology

/-- The embedding `shrink` keeps the intervals between the marked points. -/
theorem shrink_mem (j : Fin 2) {s : ℝ} (h₁ : (j : ℝ) - 1 < s) (h₂ : s < j) :
    (j : ℝ) - 1 < shrink s ∧ shrink s < j := by
  have h₃ := strictMono_shrink h₁
  have h₄ := strictMono_shrink h₂
  fin_cases j
  · simpa [neg_one_lt_shrink, shrink_zero] using h₄
  · simpa [shrink_lt_one, shrink_zero] using h₃

end FactorizationHomology

namespace HigherCat

variable {m k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1 + 1 + m)}

/-- The edges of a chain of two 1-morphisms that is given by an algebra with the values of `F` on
grids with two parallel marked hyperplanes. -/
theorem PointedPresentation.isCell_edge (P : PointedPresentation S (k + 1) B)
    {F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (hF : IsOperadMap (OpenFam.proj _) (P.pointedProj.app (op (zeroIndex m))) F)
    {σ : ((B.obj (1 : ℕ)).obj (op (chainIndex 2 (k + 1 + 1 + m)))) _⦋0⦌}
    {M : NDelta.over.{0} (chainIndex 2 (k + 1)) ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (hσ : IsCellOf (K := chainIndex 2 (k + 1 + 1 + m)) P.embedding P.completion M σ)
    (hE : AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
      (nerveMap (Grid.toOver : ParallelGrid k ⥤ _) ≫ M) (nerveMap Grid.toFam ≫ F))
    (φ : ⦋1⦌ ⟶ ⦋2⦌) {e : Fin (k + 1) → ℝ → ℝ} (he : ∀ d, StrictMono (e d))
    (hφ : ∀ (j : Fin 2) (s : ℝ), (j : ℝ) - 1 < s → s < j →
      ((φ.toOrderHom j : ℕ) : ℝ) - 1 < e 0 s ∧ e 0 s < ((φ.toOrderHom j : ℕ) : ℝ))
    (h₁ : ∀ (d : Fin k) t, -1 < e d.succ t ∧ e d.succ t < 1)
    (Q : Opens (ULift.{0} (Fin (k + 1) → ℝ)) →o Opens (ULift.{0} (Fin (k + 1) → ℝ)))
    (hQ : ∀ U V : Opens (ULift.{0} (Fin (k + 1) → ℝ)),
      Disjoint (U : Set (ULift.{0} (Fin (k + 1) → ℝ))) V →
        Disjoint (Q U : Set (ULift.{0} (Fin (k + 1) → ℝ))) (Q V))
    (hbox : ∀ (lo hi : Fin (k + 1) → ℝ) (U : Opens (ULift.{0} (Fin (k + 1) → ℝ))),
      lo 0 ≠ 0 → hi 0 ≠ 0 → (∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) →
        ∀ x, x ∈ Q U ↔ ∀ d, e d (lo d) < x.down d ∧ x.down d < e d (hi d)) :
    P.IsCell 1 (nerveMap (OpenFam.mapOpens Q hQ) ≫ F ≫ P.forget.app (op (zeroIndex m)))
      (((B.obj (1 : ℕ)).map (edgeIndex φ _).op).app (op ⦋0⦌) σ) := by
  obtain ⟨T, hT₁, hT₂⟩ := exists_parallelFace φ he hφ h₁ Q hQ hbox
  refine ⟨nerveMap (ofGlobular flagIndex_one_of_pos) ≫
      (NDelta.overFunctor (k + 1)).map (edgeIndex φ (k + 1)) ≫ M,
    nerveMap (OpenFam.mapOpens Q hQ) ≫ F, hσ.edge (Nat.succ_pos k) φ,
    OpenFam.isOperadMap_mapOpens _ _ hF, rfl, ?_⟩
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap T) hE
  rw [← Category.assoc, hT₁, ← Category.assoc (nerveMap _) _ F, hT₂] at e
  exact e

variable (P : PointedPresentation S (k + 1) B)
  {F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ P.pointedRows.obj (op (zeroIndex m))}
  (hF : IsOperadMap (OpenFam.proj _) (P.pointedProj.app (op (zeroIndex m))) F)
  {σ : ((B.obj (1 : ℕ)).obj (op (chainIndex 2 (k + 1 + 1 + m)))) _⦋0⦌}
  {M : NDelta.over.{0} (chainIndex 2 (k + 1)) ⟶ P.pointedRows.obj (op (zeroIndex m))}
  (hσ : IsCellOf (K := chainIndex 2 (k + 1 + 1 + m)) P.embedding P.completion M σ)
  (hE : AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
    (nerveMap (Grid.toOver : ParallelGrid k ⥤ _) ≫ M) (nerveMap Grid.toFam ≫ F))
include hF hσ hE

/-- The first 1-morphism of the chain is the restriction of `F` to a neighbourhood of the first
hyperplane. -/
theorem PointedPresentation.isCell_edge_first
    (h : IsOpenEmbedding (coordinateMap.{0} fun _ : Fin (k + 1) => shrink)) :
    P.IsCell 1 (nerveMap (OpenFam.image h) ≫ F ≫ P.forget.app (op (zeroIndex m)))
      (((B.obj (1 : ℕ)).map (edgeIndex (SimplexCategory.δ 2) _).op).app (op ⦋0⦌) σ) := by
  refine P.isCell_edge hF hσ hE _ (fun _ => strictMono_shrink) (fun j s h₁ h₂ => ?_)
    (fun _ t => ⟨neg_one_lt_shrink t, shrink_lt_one t⟩) _ _ fun _ _ _ _ _ hU x =>
      mem_image_coordinateMap_iff (fun _ => strictMono_shrink) (fun _ => continuous_shrink) hU x
  have e : ((SimplexCategory.δ (2 : Fin 3)).toOrderHom j : ℕ) = j := by fin_cases j <;> rfl
  rw [e]
  exact shrink_mem j h₁ h₂

/-- The second 1-morphism of the chain is the restriction of `F` to a neighbourhood of the second
hyperplane. -/
theorem PointedPresentation.isCell_edge_second
    (h : IsOpenEmbedding (coordinateMap.{0} (Fin.cons (1 + shrink ·) fun _ : Fin k => shrink))) :
    P.IsCell 1 (nerveMap (OpenFam.image h) ≫ F ≫ P.forget.app (op (zeroIndex m)))
      (((B.obj (1 : ℕ)).map (edgeIndex (SimplexCategory.δ 0) _).op).app (op ⦋0⦌) σ) := by
  have he : ∀ d, StrictMono ((Fin.cons (1 + shrink ·) fun _ => shrink : Fin (k + 1) → ℝ → ℝ) d) :=
    Fin.forall_fin_succ.2 ⟨strictMono_shrink.const_add 1, fun _ => strictMono_shrink⟩
  have hc : ∀ d, Continuous ((Fin.cons (1 + shrink ·) fun _ => shrink : Fin (k + 1) → ℝ → ℝ) d) :=
    Fin.forall_fin_succ.2 ⟨continuous_shrink.const_add 1, fun _ => continuous_shrink⟩
  refine P.isCell_edge hF hσ hE _ he (fun j s h₁ h₂ => ?_)
    (fun _ t => ⟨neg_one_lt_shrink t, shrink_lt_one t⟩) _ _ fun _ _ _ _ _ hU x =>
      mem_image_coordinateMap_iff he hc hU x
  have e : ((SimplexCategory.δ (0 : Fin 3)).toOrderHom j : ℕ) = j + 1 := by fin_cases j <;> rfl
  rw [e, Nat.cast_add, Nat.cast_one]
  change _ < 1 + shrink s ∧ 1 + shrink s < _
  have := shrink_mem j h₁ h₂
  constructor <;> linarith

/-- The composite of the chain is the push-forward along the collapse of the interval between the
two hyperplanes of the restriction of `F` to a neighbourhood of the first axis. -/
theorem PointedPresentation.isCell_edge_composite
    (h : IsOpenEmbedding (coordinateMap.{0} (Fin.cons id fun _ : Fin k => shrink))) :
    P.IsCell 1
      (nerveMap (OpenFam.preimage ⟨onFirst collapse, continuous_onFirst collapse.continuous⟩) ≫
        nerveMap (OpenFam.image h) ≫ F ≫ P.forget.app (op (zeroIndex m)))
      (((B.obj (1 : ℕ)).map (edgeIndex (SimplexCategory.δ 1) _).op).app (op ⦋0⦌) σ) := by
  let c : C(ULift.{0} (Fin (k + 1) → ℝ), ULift.{0} (Fin (k + 1) → ℝ)) :=
    ⟨onFirst collapse, continuous_onFirst collapse.continuous⟩
  let Q : Opens (ULift.{0} (Fin (k + 1) → ℝ)) →o Opens (ULift.{0} (Fin (k + 1) → ℝ)) :=
    Opens.comap c
  refine P.isCell_edge hF hσ hE _ strictMono_insertInterval (fun j s h₁ h₂ => ?_)
    (fun _ t => ⟨neg_one_lt_shrink t, shrink_lt_one t⟩) ((imageOpens h.isOpenMap).comp Q)
    (fun _ _ hd => (Set.disjoint_image_iff h.injective).2 (hd.preimage c))
    fun _ _ _ _ h₁ hU x => mem_image_preimage_collapse_iff h₁ hU x
  change _ < (if s < 0 then s else s + 1) ∧ (if s < 0 then s else s + 1) < _
  fin_cases j
  · change ((0 : ℕ) : ℝ) - 1 < _ ∧ _ < ((0 : ℕ) : ℝ)
    change ((0 : ℕ) : ℝ) - 1 < s at h₁
    change s < ((0 : ℕ) : ℝ) at h₂
    rw [Nat.cast_zero] at *
    rw [if_pos h₂]
    exact ⟨h₁, h₂⟩
  · change ((2 : ℕ) : ℝ) - 1 < _ ∧ _ < ((2 : ℕ) : ℝ)
    change ((1 : ℕ) : ℝ) - 1 < s at h₁
    change s < ((1 : ℕ) : ℝ) at h₂
    rw [Nat.cast_one] at h₁ h₂
    rw [if_neg (by linarith), Nat.cast_two]
    constructor <;> linarith

end HigherCat
