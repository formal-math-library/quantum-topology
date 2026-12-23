import Canon.Bordism.Higher.FramedBoundary
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Map
import Canon.CobordismSingularities.Proofs.Looping.Geometry.HalfSpace

/-!
# Looping the framed bordisms with free boundary

When the dimension is at most the number of directions other than the first, a tuple of framed
bordisms with free boundary has no point over an interval of the first direction.  The parts in
the gaps, folded behind the first coordinate, form a tuple indexed by the smash product, with one
direction less; this is a strictly natural map to the restriction along the functor of indices.

## Main definitions

* `CobordismSingularities.Looping.foldBdryTuple`: the folded parts of a tuple.
* `CobordismSingularities.Looping.bdryLoopMap n d h`: the natural map.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Bundle CobordismLow

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l q : ℕ} {K : Fin (d + 1) → ℕ}

section

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {N : ℕ}

/-- The folded parts of a tuple with free boundary form one. -/
theorem exists_foldBdryTuple (p : StableBdryTuple F E N (d + 1) q K l) (h : N ≤ d) :
    ∃ t : StableStrTuple F E N d (K 0 * q) (fun i => K i.succ) l,
      t.1.1 = (fun i : Fin d => p.1.1 i.succ) ∧
        (∀ γ, GraphInf.IsTransverse (fun i : Fin d => p.1.1 i.succ) (t.1.2 γ)) ∧
          ∀ γ, foldSets 1 p.1.1 p.1.2 γ = t.1.2 γ ∩ GraphInf.halfSpace F E d l := by
  obtain ⟨t, hI, htr, hG⟩ := p.2
  refine ⟨foldTuple 1 h t, ?_, fun γ => ?_, fun γ => ?_⟩
  · show (fun i : Fin d => t.1.1 i.succ) = _
    rw [hI]
  · show GraphInf.IsTransverse _ (foldSets 1 t.1.1 t.1.2 γ)
    rw [hI]
    exact isTransverse_foldGraph_gap (htr _) _
  · show _ = foldSets 1 t.1.1 t.1.2 γ ∩ _
    rw [hI, funext hG]
    exact image_foldGraph_half_gap _ _ _

end

/-- The folded parts of a tuple of framed bordisms with free boundary. -/
def foldBdryTuple (h : n + 1 ≤ d) (p : StableFrBdryTuple n (d + 1) q K l) :
    StableFrBdryTuple n d (K 0 * q) (fun i => K i.succ) l :=
  ⟨⟨(fun i : Fin d => p.1.1.1 i.succ, foldSets 1 p.1.1.1 p.1.1.2), exists_foldBdryTuple p.1 h⟩,
    fun _ => isInwardFramed_image keepsWall_foldGraph
      (isInwardFramed_mono (p.2 _) Set.inter_subset_left)⟩

/-- Folding carries a pointed map followed by a selection of intervals to the smash product of
Segal's map of the first selection and the pointed map, followed by the other selections. -/
theorem foldBdryTuple_reindex_gamma (h : n + 1 ≤ d) {K' : Fin (d + 1) → ℕ} {q' : ℕ}
    (g : ∀ i : Fin (d + 1), Fin (K' i + 1) →o Fin (K i + 1))
    (s : @Quiver.Hom SegalGamma _ (K 0) (K' 0)) (hs : ∀ x, s.hom.toFun x = cutIndex (g 0) x)
    (f : @Quiver.Hom SegalGamma _ q q') (p : StableFrBdryTuple n (d + 1) q K l) :
    foldBdryTuple h ((p.gamma f.hom.toFun).reindex g) =
      ((foldBdryTuple h p).gamma (SegalGamma.smash.map
          ((s, f) : ((K 0, q) : SegalGamma × SegalGamma) ⟶ (K' 0, q'))).hom.toFun).reindex
        fun i : Fin d => g i.succ :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun γ =>
    foldSets_reindex 1 (avoids_bdryTuple p.1 h) g s hs f γ)))

/-- The looping of the framed bordisms with free boundary. -/
def bdryLoopMap (n d : ℕ) (h : n + 1 ≤ d) :
    Functor.uncurry.obj (PBordFrBdryGamma n (d + 1)) ⟶
      deloopIndex d ⋙ Functor.uncurry.obj (PBordFrBdryGamma n d) where
  app x :=
    { app := fun L => TypeCat.ofHom fun p => foldBdryTuple h p
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun γ => ?_)))
        exact foldSets_preimage_map 1 p.1.1.1 p.1.1.2 f.unop.toOrderHom γ }
  naturality x y w := by
    ext L p : 4
    refine (foldBdryTuple_reindex_gamma h (fun i => (w.2.unop i).toOrderHom)
      (SegalGamma.ofSimplex.map (w.2.unop 0).op) (fun _ => rfl) w.1 p).trans ?_
    exact congrArg (fun g : ((deloopIndex d).obj x).1 ⟶ ((deloopIndex d).obj y).1 =>
      (StableFrBdryTuple.gamma g.hom.toFun (foldBdryTuple h p)).reindex
        fun i : Fin d => (w.2.unop i.succ).toOrderHom) (deloopIndex_map_fst w).symm

end CobordismSingularities.Looping
