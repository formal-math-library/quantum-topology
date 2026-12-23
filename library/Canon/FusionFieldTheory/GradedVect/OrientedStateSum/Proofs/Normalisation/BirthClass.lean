/-
The class of a short face of a pair whose composite is not annihilated.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BirthCells
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# A short face of a cut step of a pair

A degenerate cell of the closed cells has an invertible class.  If an equivalence with the
bimodule functors does not annihilate the composite of a pair one of whose steps is cut along an
empty slice, it does not annihilate the class of the short face beyond the slice.

## Main results

* `FusionFieldTheory.Normalisation.map_ne_zero_of_degenerate`: at degenerate cells.
* `FusionFieldTheory.Normalisation.map_ne_zero_of_cutPair`: the short face.
-/

open Bundle CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace MonoidalCategory TensorCat

noncomputable section

namespace FusionFieldTheory.Normalisation

open Handles (HasUnitSides slabCutFace)
open Handles.Tower (chainFace exists_chainHoms)
open HigherCat.NoAdjointGenerator (toObj objZero_toObj)

/-- A morphism conjugated by isomorphisms is annihilated when the other is. -/
theorem map_eq_zero_iff_of_isoSquare {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms D] (W : C ⥤ D) {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (u : a ≅ a') (v : b ≅ b') (h : f ≫ v.hom = u.hom ≫ f') : W.map f = 0 ↔ W.map f' = 0 := by
  have h' : W.map f ≫ W.map v.hom = W.map u.hom ≫ W.map f' := by
    rw [← W.map_comp, h, W.map_comp]
  constructor <;> intro hz
  · rw [hz, Limits.zero_comp] at h'
    rw [← cancel_epi (W.map u.hom), ← h', Limits.comp_zero]
  · rw [hz, Limits.comp_zero] at h'
    rw [← cancel_mono (W.map v.hom), h', Limits.zero_comp]

variable {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Conjugacy of classes passes along a cell with unit faces. -/
theorem HaveConjugateClasses.trans {q q' q'' : ((G.obj (1 : ℕ)).obj (op oneStepIndex)) _⦋0⦌}
    (h₁ : HaveConjugateClasses q q')
    (hq' : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q')
    (h₂ : HaveConjugateClasses q' q'') : HaveConjugateClasses q q'' := by
  intro h h' x y x' y' hs ht hs' ht'
  obtain ⟨u, v, e₁⟩ := h₁ h hq' hs ht (objZero_toObj _ _).symm (objZero_toObj _ _).symm
  obtain ⟨u', v', e₂⟩ := h₂ hq' h' (objZero_toObj _ _).symm (objZero_toObj _ _).symm hs' ht'
  refine ⟨u ≪≫ u', v ≪≫ v', ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, e₁, Category.assoc, e₂, Category.assoc]

/-- Whether the class of a cell is annihilated depends on the cell only. -/
theorem map_eq_zero_congr {D : Type*} [Category D] [Limits.HasZeroMorphisms D]
    (W : hoCat (closedCells 2 (n := 1) G) ⥤ D)
    {q q' : ((G.obj (1 : ℕ)).obj (op oneStepIndex)) _⦋0⦌} (hq : q = q')
    {h : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q}
    {h' : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q'}
    {x y x' y' : (closedCells 2 (n := 1) G).Obj}
    {hs : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero x}
    {ht : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero y}
    {hs' : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) G).objZero x'}
    {ht' : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) G).objZero y'}
    (hz : W.map (loopedHom q h hs ht) = 0) : W.map (loopedHom q' h' hs' ht') = 0 := by
  subst hq
  obtain rfl := objZero_injective _ (hs.symm.trans hs')
  obtain rfl := objZero_injective _ (ht.symm.trans ht')
  exact hz

/-- **A degenerate cell is not annihilated** unless the identity of its object is. -/
theorem map_ne_zero_of_degenerate {D : Type*} [Category D] [Limits.HasZeroMorphisms D]
    (W : hoCat (closedCells 2 (n := 1) G) ⥤ D)
    (q : ((G.obj (1 : ℕ)).obj (op oneStepIndex)) _⦋0⦌)
    (p : ((G.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) p)
    (hq : q = ((G.obj (1 : ℕ)).map (loopedMap (SimplexCategory.σ (0 : Fin 1))).op).app (op ⦋0⦌) p)
    (h : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {x y : (closedCells 2 (n := 1) G).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero y)
    (hy : 𝟙 (W.obj (hoCat.mk y)) ≠ 0) : W.map (loopedHom q h hs ht) ≠ 0 := by
  let Z := closedCells 2 (n := 1) G
  let c := loopedCell G ⦋0⦌ p hp
  have hc : loopedCell G ⦋1⦌ q h = (Z.zeroSlice.σ 0).app (op ⦋0⦌) c :=
    (loopedCell_congr G h hq).trans (loopedCell_map G (SimplexCategory.σ (0 : Fin 1)) p hp).symm
  have hs' := (congrArg (edgeSource Z.zeroSlice) hc).symm.trans hs
  have ht' := (congrArg (edgeTarget Z.zeroSlice) hc).symm.trans ht
  rw [mapSpace.edgeSource_σ] at hs'
  rw [mapSpace.edgeTarget_σ] at ht'
  obtain rfl : x = y := objZero_injective _ (hs'.symm.trans ht')
  intro hz
  have : IsIso (loopedHom q h hs ht) := by
    rw [show loopedHom q h hs ht = _ from hoCat.homOfEdge_congr Z hc _ _
      (hs' := (mapSpace.edgeSource_σ Z.zeroSlice c).trans hs')
      (ht' := (mapSpace.edgeTarget_σ Z.zeroSlice c).trans ht')]
    exact hoCat.isIso_homOfEdge_σ Z _ c _ _
  refine hy ?_
  rw [← IsIso.inv_hom_id (W.map (loopedHom q h hs ht))]
  simp [hz]

/-- The functor of a map of diagrams annihilates the long face of a cut cell with an annihilated
step, and so the composite of a pair with such a step. -/
theorem map_composite_eq_zero {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {e₀ : (A.obj (0 : ℕ)).Obj}
    (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)
    (α : G ⟶ symmMonoidalFun.resolution A)
    (V : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence]
    (t : ((G.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌)
    (htu : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t)
    (s : ((G.obj (1 : ℕ)).obj (op cutIndex)) _⦋0⦌) (hside : HasUnitSides s)
    (hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) G
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i))
    (j₀ : Fin 2) (hlong : slabCutFace s 1 =
      chainFace (SimplexCategory.mkOfLe j₀.castSucc j₀.succ (Fin.castSucc_le_succ j₀)) t)
    {x y : (closedCells 2 (n := 1) G).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ (slabCutFace s 0) (hq
        0)) =
      (closedCells 2 (n := 1) G).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ (slabCutFace s 0) (hq
        0)) =
      (closedCells 2 (n := 1) G).objZero y)
    (hz : (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map (loopedHom _ (hq 0) hs ht) = 0) :
    ∃ (x₀ x₂ : (closedCells 2 (n := 1) G).Obj) (hu : closedCells.HasUnitFaces 2 (n := 1) G
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
        (chainFace (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) t))
      (hs₀ : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ _ hu) =
        (closedCells 2 (n := 1) G).objZero x₀)
      (ht₀ : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ _ hu) =
        (closedCells 2 (n := 1) G).objZero x₂),
      (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map (loopedHom _ hu hs₀ ht₀) = 0 := by
  obtain ⟨z, a, -, ha, hcomp⟩ := exists_chainHoms t htu
  let Z := closedCells 2 (n := 1) G
  let zs : Fin 3 → Z.Obj := fun i => toObj Z
    (edgeSource Z.zeroSlice (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)))
  let zt : Fin 3 → Z.Obj := fun i => toObj Z
    (edgeTarget Z.zeroSlice (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)))
  have hzs : ∀ i, edgeSource Z.zeroSlice (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) =
      Z.objZero (zs i) := fun i => (objZero_toObj Z _).symm
  have hzt : ∀ i, edgeTarget Z.zeroSlice (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) =
      Z.objZero (zt i) := fun i => (objZero_toObj Z _).symm
  have h1 : (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map
      (loopedHom _ (hq 1) (hzs 1) (hzt 1)) = 0 :=
    Handles.map_map_loopedHom_eq_zero_of_cut P hP α V s hside hq hzs hzt
      (Or.inr (map_eq_zero_congr (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V)
        (q := slabCutFace s 0) rfl hz))
  obtain ⟨hs', ht', hstep⟩ := ha j₀.castSucc j₀.succ (Fin.castSucc_le_succ j₀)
  have h2 : (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map
      (a _ _ (Fin.castSucc_le_succ j₀)) = 0 := by
    rw [hstep]
    exact map_eq_zero_congr _ hlong h1
  obtain ⟨hs₀, ht₀, hall⟩ := ha 0 2 (by decide)
  refine ⟨z 0, z 2, _, hs₀, ht₀, ?_⟩
  rw [← hall, ← hcomp 0 j₀.castSucc 2 (Fin.zero_le _) (Fin.le_last _),
    ← hcomp j₀.castSucc j₀.succ 2 (Fin.castSucc_le_succ j₀) (Fin.le_last _),
    Functor.map_comp, Functor.map_comp, h2, Limits.zero_comp, Limits.comp_zero]

/-- **A short face of a pair that ends in a degenerate cell.** Let the composite of a pair
with a cut step be conjugate to a degenerate cell, and the short face beyond the slice to a cell
`q` with the same vertex at one end.  If the identity of this vertex is not annihilated, neither
is the class of `q`. -/
theorem map_ne_zero_of_cutPair {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {e₀ : (A.obj (0 : ℕ)).Obj}
    (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)
    (α : G ⟶ symmMonoidalFun.resolution A)
    (V : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence]
    {t : ((G.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌}
    (htu : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t)
    {s : ((G.obj (1 : ℕ)).obj (op cutIndex)) _⦋0⦌} (hside : HasUnitSides s)
    (hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) G
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i))
    {j₀ : Fin 2} (hlong : slabCutFace s 1 =
      chainFace (SimplexCategory.mkOfLe j₀.castSucc j₀.succ (Fin.castSucc_le_succ j₀)) t)
    {q d : ((G.obj (1 : ℕ)).obj (op oneStepIndex)) _⦋0⦌}
    (hqc : HaveConjugateClasses (slabCutFace s 0) q)
    (hdc : HaveConjugateClasses
      (chainFace (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) t) d)
    (hdu : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) d)
    (i : Fin 2)
    (hdeg : d = ((G.obj (1 : ℕ)).map (loopedMap (SimplexCategory.σ (0 : Fin 1))).op).app (op ⦋0⦌)
      (((G.obj (1 : ℕ)).map (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app (op ⦋0⦌) d))
    (hend : ((G.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex i)).op).app (op ⦋0⦌) d =
      ((G.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex i)).op).app (op ⦋0⦌) q)
    (h : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {x y : (closedCells 2 (n := 1) G).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero y)
    (hne : 𝟙 ((hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).obj (hoCat.mk (![x, y] i))) ≠ 0) :
    (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V).map (loopedHom q h hs ht) ≠ 0 := by
  intro hz
  obtain ⟨u, v, e₁⟩ := hqc (hq 0) h (objZero_toObj _ _).symm (objZero_toObj _ _).symm hs ht
  obtain ⟨x₀, x₂, hcu, hcs, hct, hcz⟩ := map_composite_eq_zero P hP α V t htu s hside hq j₀ hlong
    _ _ ((map_eq_zero_iff_of_isoSquare (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V) u v e₁).2 hz)
  -- the degenerate cell has both its ends at that vertex
  let z := ![x, y] i
  have hz₀ : ((closedCells 2 (n := 1) G).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (loopedCell G ⦋1⦌ q h) =
        (closedCells 2 (n := 1) G).objZero z := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hs
    · exact ht
  have hpu := hdu.map_loopIndexMap ((consFunctor 0).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0)))
  have hd : loopedCell G ⦋1⦌ d hdu = ((closedCells 2 (n := 1) G).zeroSlice.σ 0).app (op ⦋0⦌)
      ((closedCells 2 (n := 1) G).objZero z) := by
    refine (loopedCell_congr G hdu hdeg).trans ((loopedCell_map G (SimplexCategory.σ (0 : Fin 1))
      _ hpu).symm.trans (congrArg _ ?_))
    refine (loopedCell_map G (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) d hdu).symm.trans ?_
    refine (loopedCell_end G i d hdu).trans (Eq.trans ?_ ((loopedCell_end G i q h).symm.trans hz₀))
    exact congrArg _ (closedCells.ofCell_congr 2 (n := 1) G (zeroIndex 1) _ _ hend)
  obtain ⟨u', v', e₂⟩ := hdc hcu hdu hcs hct (x' := z) (y' := z)
    ((congrArg _ hd).trans (mapSpace.edgeSource_σ _ _))
    ((congrArg _ hd).trans (mapSpace.edgeTarget_σ _ _))
  exact map_ne_zero_of_degenerate (hoCat.map (closedCellsMap 2 (n := 1) α) ⋙ V) d _ hpu hdeg hdu
    _ _ hne ((map_eq_zero_iff_of_isoSquare _ u' v' e₂).1 hcz)

end FusionFieldTheory.Normalisation
