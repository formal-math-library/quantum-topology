import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Edges
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.BifunctorUniqueness
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridSplitCubes
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridSurjective
import Canon.Lemmas.InfinityCat.FinalOverZero

/-!
# Bifunctors on algebra colours and little cubes through grids

Let `Pr` be a product of algebra colours with unions of `d`-cubes in unions of `(d + 1)`-cubes
which on grids is the product of intervals with boxes.  As every grid of boxes is such a product,
a bifunctor gives a map on grids of boxes, hence an algebra over little `(d + 1)`-cubes, whose
restriction along `Pr` it is up to equivalence; and two algebras with equivalent restrictions
agree on grids, hence are equivalent (Lurie, *Higher algebra*, 5.1.2.2).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isSymMonFunctor_of_bifunctor`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_of_restrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {A V : SSet.{u}} {r : A ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {d : ℕ}

/-- Splitting takes the edge of a morphism to the pair of those of its two parts. -/
theorem gridSplitMap_app_mk₁ {g g' : CubeGrid.{u} (d + 1)} (f : g ⟶ g') :
    (gridSplitMap.{u} d).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (ComposableArrows.mk₁ ((splitGrid d).map f).1,
        ComposableArrows.mk₁ ((splitGrid d).map f).2) :=
  Prod.ext (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The value of a map of two variables on a pair at a simplex. -/
theorem pair_comp_app {X Y Z B K : SSet.{u}} (gp : X ⟶ Y ⊗ Z) (t : Z ⟶ K) (f : Y ⟶ B)
    (b : B ⊗ K ⟶ V) {n : SimplexCategoryᵒᵖ} {x : X.obj n} {y : Y.obj n} {z : Z.obj n}
    (h : gp.app n x = (y, z)) :
    (gp ≫ Y ◁ t ≫ f ▷ K ≫ b).app n x = b.app n (f.app n y, t.app n z) :=
  congrArg ((Y ◁ t ≫ f ▷ K ≫ b).app n) h

/-- A smash product after a map in the first variable. -/
theorem whiskerRight_comp_smashProj {B L : SSet.{u}} (f : B ⟶ A) (r : A ⟶ NFin.{u})
    (c : L ⟶ NFin.{u}) : f ▷ L ≫ smashProj r c = smashProj (f ≫ r) c := by
  rw [smashProj, smashProj, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp]

/-- The end of the image of an edge lies over the image of its end. -/
theorem app_δ_zero_comp {X : SSet.{u}} {g : X ⟶ V} {c : X ⟶ NFin.{u}} (h : g ≫ q = c)
    (e : X _⦋1⦌) : q.app _ (V.δ 0 (g.app _ e)) = c.app _ (X.δ 0 e) := by
  subst h
  exact congrArg (q.app _) (δ_naturality_apply g 0 e).symm

/-- A morphism of grids under which every box of the target receives exactly one gives a
coCartesian edge of families of cubes. -/
theorem isCoCartesianEdge_toCubeFamilies {n : ℕ} {g g' : CubeGrid.{u} n} (f : g ⟶ g')
    (hf : ∀ a, ∃! i, Grid.cells.map f i = some a) :
    IsCoCartesianEdge (cubeFamilies.proj.{u} n)
      ((CubeGrid.toCubeFamilies n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have hr := CubeGrid.isRectilinear_cubesMap f
  have hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ ((CubeGrid.toCubes n).map f)) ∈
      (cubeFamilies.{u} n).obj (op ⦋1⦌) :=
    edge_mem_cubeFamilies _ (fun _ => ⟨1, rfl⟩) (fun _ => ⟨1, rfl⟩) hr
  have he : (CubeGrid.toCubeFamilies n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ⟨_, hm⟩ :=
    Subtype.ext (congrArg ((FrOp.ofNerve n).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ ((CubeGrid.toCubes n).map f)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  rw [he]
  exact RectFam.isCoCartesianEdge_of_existsUnique (Grid.cells.map f) hf
    (fun i j => RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo j) (g'.cellHi j))
    ⟨_, hr⟩ (fun _ => rfl) hm

/-- If a partial map is the product of two and has exactly one point over each point, so have
the two, where the target is not empty. -/
theorem existsUnique_of_prod {X X₁ X₂ Y Y₁ Y₂ : Type} (e : X ≃ X₁ × X₂) (e' : Y ≃ Y₁ × Y₂)
    (α : X → Option Y) (α₁ : X₁ → Option Y₁) (α₂ : X₂ → Option Y₂)
    (hiff : ∀ i a, α i = some a ↔ α₁ (e i).1 = some (e' a).1 ∧ α₂ (e i).2 = some (e' a).2)
    (hf : ∀ a, ∃! i, α i = some a) (b₁ : Y₁) (b₂ : Y₂) :
    (∀ a, ∃! i, α₁ i = some a) ∧ ∀ a, ∃! i, α₂ i = some a := by
  have key : ∀ a b, ∃ i₁ i₂, α₁ i₁ = some a ∧ α₂ i₂ = some b ∧
      ∀ j₁ j₂, α₁ j₁ = some a → α₂ j₂ = some b → j₁ = i₁ ∧ j₂ = i₂ := fun a b => by
    obtain ⟨i, hi, hu⟩ := hf (e'.symm (a, b))
    obtain ⟨h₁, h₂⟩ := (hiff i _).1 hi
    rw [e'.apply_symm_apply] at h₁ h₂
    refine ⟨_, _, h₁, h₂, fun j₁ j₂ hj₁ hj₂ => ?_⟩
    obtain rfl := hu (e.symm (j₁, j₂)) ((hiff _ _).2 (by simp [hj₁, hj₂]))
    simp
  refine ⟨fun a => ?_, fun b => ?_⟩
  · obtain ⟨i₁, i₂, h₁, h₂, hu⟩ := key a b₂
    exact ⟨i₁, h₁, fun j hj => (hu j i₂ hj h₂).1⟩
  · obtain ⟨i₁, i₂, h₁, h₂, hu⟩ := key b₁ b
    exact ⟨i₂, h₂, fun j hj => (hu i₁ j h₁ hj).2⟩

/-- Where every box of the target receives exactly one, so does every interval of the first
direction and every box of the others, unless the target has no box. -/
theorem existsUnique_split {g g' : CubeGrid.{u} (d + 1)} (f : g ⟶ g')
    (hf : ∀ a, ∃! i, Grid.cells.map f i = some a) (h : DeltaN.numCells g'.shape ≠ 0) :
    (∀ a, ∃! i, Grid.cells.map ((splitGrid d).map f).1 i = some a) ∧
      ∀ a, ∃! i, Grid.cells.map ((splitGrid d).map f).2 i = some a := by
  rw [numCells_split, mul_ne_zero_iff] at h
  exact existsUnique_of_prod (cellPair g) (cellPair g') _ _ _ (cells_map_eq_some_iff f) hf
    ⟨0, Nat.pos_of_ne_zero h.1⟩ ⟨0, Nat.pos_of_ne_zero h.2⟩

variable {Pr : A ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ (cubeFamilies.{u} (d + 1) : SSet.{u})}
  {j : nerve (CubeGrid.{u} 1) ⟶ A}

/-- On split grids the product is the boxes. -/
theorem areNaturallyEquivalentOver_gridSplitMap
    (hPrj : AreNaturallyEquivalentOver (cubeFamilies.proj.{u} (d + 1))
      (j ▷ (cubeFamilies.{u} d : SSet.{u}) ≫ Pr) (gridProduct d)) :
    AreNaturallyEquivalentOver (cubeFamilies.proj.{u} (d + 1))
      (gridSplitMap d ≫ nerve (CubeGrid.{u} 1) ◁ CubeGrid.toCubeFamilies d ≫
        j ▷ (cubeFamilies.{u} d : SSet.{u}) ≫ Pr)
      (CubeGrid.toCubeFamilies (d + 1)) := by
  rw [← gridSplitMap_toCubeFamilies_gridProduct]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ hPrj)

variable [IsSymmetricMonoidal q]

/-- **Algebras over little cubes with equivalent restrictions along the product are
equivalent.** -/
theorem areNaturallyEquivalentOver_of_restrict
    (hPrj : AreNaturallyEquivalentOver (cubeFamilies.proj.{u} (d + 1))
      (j ▷ (cubeFamilies.{u} d : SSet.{u}) ≫ Pr) (gridProduct d))
    {F F' : (cubeFamilies.{u} (d + 1) : SSet.{u}) ⟶ V}
    (hF : IsSymMonFunctor (cubeFamilies.proj (d + 1)) q F)
    (hF' : IsSymMonFunctor (cubeFamilies.proj (d + 1)) q F')
    (h : AreNaturallyEquivalentOver q (Pr ≫ F) (Pr ≫ F')) :
    AreNaturallyEquivalentOver q F F' := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have e := areNaturallyEquivalentOver_gridSplitMap hPrj
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right F hF.1 e
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right F' hF'.1 e
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (gridSplitMap d ≫ nerve (CubeGrid.{u} 1) ◁ CubeGrid.toCubeFamilies d ≫
      j ▷ (cubeFamilies.{u} d : SSet.{u})) h
  simp only [Category.assoc] at h₁ h₂ h₃
  exact areNaturallyEquivalentOver_of_toCubeFamilies (Nat.succ_pos d) inferInstance hF hF'
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq h₁)
      (CatTransfer.areNaturallyEquivalentOver_trans hq h₃ h₂))

/-- A bifunctor sends the split of a morphism of grids under which every box receives exactly one
to a coCartesian edge. -/
theorem isCoCartesianEdge_gridSplitMap_bifunctor
    (hjc : ∀ {g g' : CubeGrid.{u} 1} (f : g ⟶ g'), (∀ a, ∃! i, Grid.cells.map f i = some a) →
      IsCoCartesianEdge r (j.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    {b : A ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ V}
    (hbc : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
      IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e')))
    (hg : (gridSplitMap d ≫ nerve (CubeGrid.{u} 1) ◁ CubeGrid.toCubeFamilies d ≫
      j ▷ (cubeFamilies.{u} d : SSet.{u}) ≫ b) ≫ q = nerveMap Grid.cells)
    {g g' : CubeGrid.{u} (d + 1)} (f : g ⟶ g') (hf : ∀ a, ∃! i, Grid.cells.map f i = some a) :
    IsCoCartesianEdge q ((gridSplitMap d ≫ nerve (CubeGrid.{u} 1) ◁ CubeGrid.toCubeFamilies d ≫
      j ▷ (cubeFamilies.{u} d : SSet.{u}) ≫ b).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  by_cases h : DeltaN.numCells g'.shape = 0
  · refine IsSymmetricMonoidal.isCoCartesianEdge_of_target_zero inferInstance
      ((app_δ_zero_comp hg _).trans ?_)
    refine (congrArg ((nerveMap (Grid.cells : CubeGrid.{u} (d + 1) ⥤ FinPtd.{u})).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl :
        (nerve (CubeGrid.{u} (d + 1))).δ 0 (ComposableArrows.mk₁ f) =
          ComposableArrows.mk₀ g')).trans ?_
    refine Eq.trans ?_ (congrArg (fun n => NFin.pt.{u} n) h)
    exact ComposableArrows.ext₀ rfl
  · obtain ⟨h₁, h₂⟩ := existsUnique_split f hf h
    rw [pair_comp_app _ _ _ _ (gridSplitMap_app_mk₁ f)]
    exact hbc _ _ (hjc _ h₁) (isCoCartesianEdge_toCubeFamilies _ h₂)

/-- **Every bifunctor is the restriction of an algebra over little cubes along the product**,
given that bifunctors agreeing on grids of boxes in the second variable agree. -/
theorem exists_isSymMonFunctor_of_bifunctor
    (hPr : Pr ≫ cubeFamilies.proj (d + 1) = smashProj r (cubeFamilies.proj d))
    (hPrc : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
      IsCoCartesianEdge (cubeFamilies.proj (d + 1)) (Pr.app (op ⦋1⦌) (e, e')))
    (hPrj : AreNaturallyEquivalentOver (cubeFamilies.proj.{u} (d + 1))
      (j ▷ (cubeFamilies.{u} d : SSet.{u}) ≫ Pr) (gridProduct d))
    (hj : j ≫ r = nerveMap Grid.cells)
    (hjc : ∀ {g g' : CubeGrid.{u} 1} (f : g ⟶ g'), (∀ a, ∃! i, Grid.cells.map f i = some a) →
      IsCoCartesianEdge r (j.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    {π : (cubeFamilies.{u} 1 : SSet.{u}) ⟶ A} {σ : A ⟶ (cubeFamilies.{u} 1 : SSet.{u})}
    (hπ : IsSymMonFunctor (cubeFamilies.proj 1) r π)
    (hσπ : AreNaturallyEquivalentOver r (σ ≫ π) (𝟙 A))
    (hπj : AreNaturallyEquivalentOver r (CubeGrid.toCubeFamilies 1 ≫ π) j)
    (b : A ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ V)
    (hb : b ≫ q = smashProj r (cubeFamilies.proj d))
    (hbc : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
      IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e')))
    (huniq : ∀ b' : A ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ V,
      b' ≫ q = smashProj r (cubeFamilies.proj d) →
      (∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
        IsCoCartesianEdge q (b'.app (op ⦋1⦌) (e, e'))) →
      AreNaturallyEquivalentOver q (A ◁ CubeGrid.toCubeFamilies d ≫ b')
        (A ◁ CubeGrid.toCubeFamilies d ≫ b) → AreNaturallyEquivalentOver q b' b) :
    ∃ F : (cubeFamilies.{u} (d + 1) : SSet.{u}) ⟶ V,
      IsSymMonFunctor (cubeFamilies.proj (d + 1)) q F ∧
        AreNaturallyEquivalentOver q (Pr ≫ F) b := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  let G := nerve (CubeGrid.{u} 1)
  let K := (cubeFamilies.{u} d : SSet.{u})
  have hsm : ∀ c : A ⊗ K ⟶ V, c ≫ q = smashProj r (cubeFamilies.proj d) →
      (A ◁ CubeGrid.toCubeFamilies d ≫ c) ≫ q = smashProj r (nerveMap Grid.cells) := fun c hc =>
    (Category.assoc _ _ _).trans ((congrArg (A ◁ CubeGrid.toCubeFamilies d ≫ ·) hc).trans
      ((whiskerLeft_comp_smashProj r (CubeGrid.toCubeFamilies d) (cubeFamilies.proj d)).trans
        (congrArg (smashProj r) (toCubeFamilies_proj d))))
  have hsm' : ∀ c : A ⊗ K ⟶ V, c ≫ q = smashProj r (cubeFamilies.proj d) →
      (G ◁ CubeGrid.toCubeFamilies d ≫ j ▷ K ≫ c) ≫ q =
        smashProj (nerveMap Grid.cells) (nerveMap Grid.cells) := fun c hc => by
    rw [whisker_exchange_assoc, Category.assoc, hsm c hc]
    exact (whiskerRight_comp_smashProj j r (nerveMap Grid.cells)).trans
      (congrArg (smashProj · (nerveMap Grid.cells)) hj)
  have hg : (gridSplitMap d ≫ G ◁ CubeGrid.toCubeFamilies d ≫ j ▷ K ≫ b) ≫ q =
      nerveMap Grid.cells := by
    rw [Category.assoc, hsm' b hb]
    exact gridSplitMap_cells
  obtain ⟨F, hF, hFg⟩ := Iterated.exists_isSymMonFunctor_of_grids
    (inferInstance : IsSymmetricMonoidal q) (Nat.succ_pos d) _ hg
    fun f hf => isCoCartesianEdge_gridSplitMap_bifunctor hjc hbc hg f hf
  have hPrF : (Pr ≫ F) ≫ q = smashProj r (cubeFamilies.proj d) := by
    rw [Category.assoc, hF.1, hPr]
  refine ⟨F, hF, huniq _ hPrF (fun e e' he he' => hF.2 _ (hPrc e e' he he')) ?_⟩
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right F hF.1
    (areNaturallyEquivalentOver_gridSplitMap hPrj)
  simp only [Category.assoc] at h₁
  have h₂ := hq.areNaturallyEquivalentOver_of_precomp isEquivalence_gridSplitMap
    ((hsm' _ hPrF).trans (hsm' _ hb).symm) (CatTransfer.areNaturallyEquivalentOver_trans hq h₁ hFg)
  rw [whisker_exchange_assoc, whisker_exchange_assoc] at h₂
  have hd : ∀ l : (nerve (CubeGrid.{u} d)) _⦋0⦌, IsCoCartesianEdge (cubeFamilies.proj.{u} d)
      ((CubeGrid.toCubeFamilies d).app (op ⦋1⦌) ((nerve (CubeGrid.{u} d)).σ 0 l)) := fun l => by
    rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ_zero (D := FinPtd.{u}) (isCoCartesianFibration_cubeFamilies d).1 _
  exact areNaturallyEquivalentOver_of_grid_left (p := nerveMap Grid.cells) hπ hσπ hπj _ _
    (hsm _ hPrF) (hsm _ hb) (fun e l he => hF.2 _ (hPrc _ _ he (hd l)))
    (fun e l he => hbc _ _ he (hd l)) h₂

end FieldTheoryResults.DefectTriple

end
