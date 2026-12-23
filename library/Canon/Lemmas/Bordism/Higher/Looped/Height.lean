import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.Looped.Functors
import Canon.Lemmas.Bordism.Higher.LoopedBord
import Canon.Lemmas.HigherCat.EdgeImage

/-!
# Bordisms in one direction held at height zero among the looped bordisms

A bordism cut along one direction, held at height `0` in `k` new directions, has empty boundary
there and so lifts to the `k`-fold looping at the empty bordism. What is embedded in a
bordism in one direction is, held at height `0`, embedded in such a cell. So a functor out of
`nCob` that sends manifolds and bordisms to their copies among the looped bordisms sends them to
their copies among the bordisms in one direction.

## Main results

* `HigherBord.heightLoops k`: the map to the looped bordisms.
* `HigherBord.SendsToEmbeddedCopies.map_heightLoops`: embedded copies are kept.
-/

open CategoryTheory Simplicial Opposite Function
open HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {k : ℕ}

/-- Holding at height `0` keeps the midpoints of the first and of the last interval. -/
theorem PBordGamma.midpoint_heightTuple {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma (1 + k) 1).obj (1 : ℕ)).obj K) _⦋0⦌) :
    midpoint (n := 1 + k) (d := 1 + k) (heightTuple K (op ⦋0⦌) p).1 (Fin.addNat 0 k) 0 =
        midpoint (n := 1 + k) (d := 1 + 0) p (Fin.addNat 0 0) 0 ∧
      midpoint (n := 1 + k) (d := 1 + k) (heightTuple K (op ⦋0⦌) p).1 (Fin.addNat 0 k)
          (Fin.last _) =
        midpoint (n := 1 + k) (d := 1 + 0) p (Fin.addNat 0 0) (Fin.last _) := by
  have h : ∀ j, midpoint (n := 1 + k) (d := 1 + k) (heightTuple K (op ⦋0⦌) p).1 (Fin.addNat 0 k)
      j = midpoint (n := 1 + k) (d := 1 + 0) p (Fin.addNat 0 0)
        (castHom (len_loopIndex_lastDir k K.unop) j) := fun j => by
    show ((heightIntervals K.unop (intervals p 0) (lastDir k)).a j _ +
      (heightIntervals K.unop (intervals p 0) (lastDir k)).b j _) / 2 = _
    rw [heightIntervals_lastDir]
    rfl
  exact ⟨(h 0).trans (congrArg _ (castHom_zero _)),
    (h (Fin.last _)).trans (congrArg _ (castHom_last _))⟩

/-- The bordisms cut along one direction, held at height `0`, among the looped bordisms. -/
def heightLoops (k : ℕ) : LoopedBord k 0 ⟶ LoopedBord k k :=
  (PBordGamma.heightGamma k).app (1 : ℕ) ≫
    (cellLift k (PBordGamma (1 + k) (1 + k))
      (PBordGamma.emptyContraction (1 + k) (1 + k))).app (1 : ℕ) ≫
    iteratedLoopingMap (n := 1) k
      ((emptyBoundaryIncl (n := 1) k (PBordGamma (1 + k) (1 + k))).app (1 : ℕ)) rfl

/-- The cell under the image of a vertex is that vertex held at height `0`. -/
theorem toCell_heightLoops {K : Fin 1 → SimplexCategory}
    (x : ((LoopedBord k 0).obj (op K)) _⦋0⦌) :
    (iteratedLooping.toCell k ((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ))
        (gammaBase (PBordGamma (1 + k) (1 + k)) (PBordGamma.empty (1 + k) (1 + k) 0) (1 : ℕ))
        K).app (op ⦋0⦌) (((heightLoops k).app (op K)).app (op ⦋0⦌) x) =
      (PBordGamma.heightTuple (k := k) (m := 1) (op K) (op ⦋0⦌) x).1 := by
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (iteratedLoopingMap_app_comp_toCell (n := 1) k
      ((emptyBoundaryIncl (n := 1) k (PBordGamma (1 + k) (1 + k))).app (1 : ℕ))
      (x := gammaBase (emptyBoundary (n := 1) k (PBordGamma (1 + k) (1 + k)))
        (emptyBoundaryObj k _ (PBordGamma.empty (1 + k) (1 + k) 0)) (1 : ℕ)) rfl K)
    (op ⦋0⦌)) _) ?_
  exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (cellLift_comp_cells k (PBordGamma (1 + k) (1 + k))
      (PBordGamma.emptyContraction (1 + k) (1 + k)) (1 : ℕ)) (op K)) (op ⦋0⦌))
    (PBordGamma.heightTuple (k := k) (m := 1) (op K) (op ⦋0⦌) x))

section Lift

variable {EM H X : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EM H} [TopologicalSpace X] [ChartedSpace H X] {r : ℕ}

/-- Holding a map at height `0` keeps injectivity of its differentials. -/
theorem injective_mfderiv_heightMap_comp {g : X → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hg : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ g) {x : X}
    (hd : Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) g x)) :
    Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + k) → ℝ)) (heightMap r k ∘ g) x) := by
  rw [mfderiv_comp x (heightMap r k).differentiableAt.mdifferentiableAt
    ((hg x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact (heightMap_injective r k).comp hd

end Lift

/-- The part over a set of last coordinates of a set held at height `0`. -/
theorem image_heightInf_inter (S : Set (TotalInf (1 + 0) 0)) (P : ℝ → Prop) :
    heightInf k '' (S ∩ {y | P (y.2.1 (Fin.addNat 0 0))}) =
      heightInf k '' S ∩ {y : TotalInf (1 + k) 0 | P (y.2.1 (Fin.addNat 0 k))} := by
  rw [← Set.image_inter_preimage]
  refine congrArg (fun T => heightInf k '' (S ∩ T)) (Set.ext fun y => ?_)
  have h : (heightInf k y).2.1 (Fin.addNat 0 k) = y.2.1 (Fin.addNat 0 0) :=
    if_neg (lastDir_not_lt k)
  show P _ ↔ P _
  rw [h]

/-- A closed manifold embedded as the fibre of a vertex is, held at height `0`, the fibre of that
vertex held at height `0`. -/
theorem PBordGamma.IsEmbeddedClosedManifold.heightTuple
    {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) 1).obj (1 : ℕ)).obj K) _⦋0⦌}
    {M : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold (l := 0) p M j) :
    PBordGamma.IsEmbeddedClosedManifold (l := k)
      (PBordGamma.heightTuple (k := k) K (op ⦋0⦌) p).1 M (heightInf k ∘ j) := by
  obtain ⟨r, g, hg, hgi, hgd, hj, hr⟩ := h
  refine ⟨r, heightMap r k ∘ g, (heightMap r k).contDiff.contMDiff.comp hg,
    (heightMap_injective r k).comp hgi, fun x => injective_mfderiv_heightMap_comp hg (hgd x),
    fun x => (congrArg (heightInf k) (hj x)).trans
      (toInf_heightMap (((g x).1, (g x).2, ExtSimplex.vertex 0) : Total r 1 0)).symm, ?_⟩
  rw [Set.range_comp, hr, (midpoint_heightTuple p).1]
  exact image_heightInf_inter _ (· = _)

/-- A bordism embedded between the midpoints of a vertex is, held at height `0`, so embedded in
that vertex held at height `0`. -/
theorem PBordGamma.IsEmbeddedBordism.heightTuple
    {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) 1).obj (1 : ℕ)).obj K) _⦋0⦌}
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {j : W.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedBordism (d := 1 + 0) p (Fin.addNat 0 0)
      (midpoint (n := 1 + k) (d := 1 + 0) p (Fin.addNat 0 0) 0)
      (midpoint (n := 1 + k) (d := 1 + 0) p (Fin.addNat 0 0) (Fin.last _)) W j) :
    PBordGamma.IsEmbeddedBordism (PBordGamma.heightTuple (k := k) K (op ⦋0⦌) p).1 (Fin.addNat 0 k)
      (midpoint (PBordGamma.heightTuple (k := k) K (op ⦋0⦌) p).1 (Fin.addNat 0 k) 0)
      (midpoint (PBordGamma.heightTuple (k := k) K (op ⦋0⦌) p).1 (Fin.addNat 0 k) (Fin.last _)) W
      (heightInf k ∘ j) := by
  obtain ⟨⟨hlt, -⟩, r, g, hg, hgi, hgd, hj, hr, hin, hout⟩ := h
  obtain ⟨hm₀, hm₁⟩ := midpoint_heightTuple p
  refine ⟨midpoint_lt_and_exists_cutInterval (by rw [hm₀, hm₁]; exact hlt.ne), r, heightMap r k ∘ g,
    (heightMap r k).contDiff.contMDiff.comp hg, (heightMap_injective r k).comp hgi,
    fun x => injective_mfderiv_heightMap_comp hg (hgd x),
    fun x => (congrArg (heightInf k) (hj x)).trans
      (toInf_heightMap (((g x).1, (g x).2, ExtSimplex.vertex 0) : Total r 1 0)).symm, ?_, ?_, ?_⟩
  · rw [Set.range_comp, hr, hm₀, hm₁]
    exact image_heightInf_inter _ (fun t => _ ≤ t ∧ t ≤ _)
  · rw [comp_assoc, Set.range_comp, hin, hm₀]
    exact image_heightInf_inter _ (· = _)
  · rw [comp_assoc, Set.range_comp, hout, hm₁]
    exact image_heightInf_inter _ (· = _)

/-- A functor that sends to embedded copies among the looped bordisms sends to embedded copies
among the bordisms in one direction. -/
theorem SendsToEmbeddedCopies.map_heightLoops {C : Type*} [Category C]
    {E : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (LoopedBord k k) ⥤ C}
    (h : SendsToEmbeddedCopies k k E H) :
    SendsToEmbeddedCopies k 0 E (hoCat.map (heightLoops k) ⋙ H) := by
  obtain ⟨η, hη⟩ := h
  have hobj : ∀ (M : Unoriented.BordismB.ClosedManifold k) (x : (LoopedBord k 0).Obj)
      (j : M.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j →
        PBordGamma.IsEmbeddedClosedManifold
          (LoopedBord.objCell (objMap (heightLoops k) x)) M (heightInf k ∘ j) := fun M x j hj => by
    rw [show LoopedBord.objCell (objMap (heightLoops k) x) =
      (PBordGamma.heightTuple (k := k) (m := 1) (op (zeroIndex 1)) (op ⦋0⦌) x).1 from
        toCell_heightLoops x]
    exact hj.heightTuple
  refine ⟨fun M x j hj => η M (objMap (heightLoops k) x) _ (hobj M x j hj),
    fun M N f x x' a hs ht j j' hM hN hf => ?_⟩
  obtain ⟨hs', ht', hmap⟩ := hoCat.exists_map_homOfEdge_eq (heightLoops k) a hs ht
  have hcell : (iteratedLooping.toCell k ((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ))
      (gammaBase (PBordGamma (1 + k) (1 + k)) (PBordGamma.empty (1 + k) (1 + k) 0) (1 : ℕ))
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌)
        (((heightLoops k).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) a) =
      (PBordGamma.heightTuple (k := k) (m := 1)
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) (op ⦋0⦌) a).1 := toCell_heightLoops a
  have hm := PBordGamma.midpoint_heightTuple (k := k)
    (K := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) a
  have hm₀ := (congrArg (PBordGamma.midpoint · (lastDir k) 0) hcell).trans hm.1
  have hm₁ := (congrArg (PBordGamma.midpoint · (lastDir k) (Fin.last _)) hcell).trans hm.2
  refine (hη M N f _ _ _ hs' ht' _ _ (hobj M x j hM) (hobj N x' j' hN)
    ⟨fun hne => ?_, fun he => ?_⟩).trans (congrArg (fun g =>
        (η M (objMap (heightLoops k) x) _ (hobj M x j hM)).hom ≫ g)
      (congrArg H.map hmap.symm))
  · obtain ⟨W, J, hJ, hin, hout, hW⟩ := hf.1 ((hm₀.symm.trans_ne hne).trans_eq hm₁)
    refine ⟨W, heightInf k ∘ J, ?_, (comp_assoc _ _ _).trans (congrArg (heightInf k ∘ ·) hin),
      (comp_assoc _ _ _).trans (congrArg (heightInf k ∘ ·) hout), hW⟩
    exact (congrArg (fun q => PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 k)
      (PBordGamma.midpoint q (Fin.addNat 0 k) 0)
      (PBordGamma.midpoint q (Fin.addNat 0 k) (Fin.last _)) W (heightInf k ∘ J)) hcell).mpr
        hJ.heightTuple
  · obtain ⟨hj, e, hje, hfe⟩ := hf.2 (hm₀.symm.trans (he.trans hm₁))
    exact ⟨(congrArg (PBordGamma.IsEmbeddedClosedManifold (l := k) · M _) hcell).mpr
      hj.heightTuple, e, (comp_assoc _ _ _).trans (congrArg (heightInf k ∘ ·) hje), hfe⟩

end HigherBord
