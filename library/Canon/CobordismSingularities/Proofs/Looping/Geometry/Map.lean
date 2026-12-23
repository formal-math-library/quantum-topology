import Canon.CobordismSingularities.Proofs.Looping.Restriction
import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldSimplex
import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldSets

/-!
# The strict map of the fold of the first direction

For bordisms of dimension at most `d` embedded with `d + 1` directions the parts in the gaps of
the first direction, folded, form a tuple indexed by the smash product of the gaps and the
members.  This is a strict map into the restriction of the `Γ`-object with `d` directions along
`deloopIndex d`, for any structure and any place of the new coordinate.

## Main definitions

* `CobordismSingularities.Looping.foldTuple q`: the folded tuple.
* `CobordismSingularities.Looping.loopMap F E q`: the map of diagrams.
-/

open HigherBord HigherCat Bundle CategoryTheory Simplicial Opposite CobordismLow

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l j : ℕ} {K : Fin (d + 1) → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The folded parts of a tuple form a tuple. -/
theorem foldTuple_property (q : ℕ) (hnd : n ≤ d) (p : StableStrTuple F E n (d + 1) j K l) :
    (∃ r : ℕ, ∀ γ : Fin (K 0 * j), ∃ σ : StrSimplex F E r n d (fun i => K i.succ) l,
        σ.I = (fun i : Fin d => p.1.1 i.succ) ∧ σ.graphInf = foldSets q p.1.1 p.1.2 γ) ∧
      Pairwise (Function.onFun Disjoint fun γ =>
        GraphInf.support F E (foldSets q p.1.1 p.1.2 γ)) := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
  refine ⟨⟨max r q + 1, fun γ => ?_⟩, fun γ γ' hne => Set.disjoint_left.2 ?_⟩
  · obtain ⟨σ, hI, hG⟩ := hr (finProdFinEquiv.symm γ).2
    obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_foldPart q σ hnd (finProdFinEquiv.symm γ).1
    exact ⟨τ, hτI.trans (by rw [hI]), hτG.trans (by rw [hG, hI]; rfl)⟩
  · rintro _ ⟨_, ⟨z, ⟨hz, hg⟩, rfl⟩, rfl⟩ ⟨_, ⟨z', ⟨hz', hg'⟩, rfl⟩, hzz'⟩
    have h : z'.1.1 = z.1.1 := foldInfPoint_injective q hzz'
    by_cases hβ : (finProdFinEquiv.symm γ).2 = (finProdFinEquiv.symm γ').2
    · have hg'' : Gap (p.1.1 0) (finProdFinEquiv.symm γ').1 (z.1.1.2.1 0) z.1.1.2.2 := h ▸ hg'
      exact hne (finProdFinEquiv.symm.injective (Prod.ext (Gap.unique hg hg'') hβ))
    · exact Set.disjoint_left.1 (hdisj hβ) ⟨z, hz, rfl⟩ ⟨z', hz', h⟩

/-- The tuple of the folded parts in the gaps of the first direction. -/
def foldTuple (q : ℕ) (hnd : n ≤ d) (p : StableStrTuple F E n (d + 1) j K l) :
    StableStrTuple F E n d (K 0 * j) (fun i => K i.succ) l :=
  ⟨(fun i : Fin d => p.1.1 i.succ, foldSets q p.1.1 p.1.2), foldTuple_property q hnd p⟩

/-- Folding commutes with the maps of parameters. -/
theorem foldTuple_spatial {m : ℕ} (q : ℕ) (hnd : n ≤ d) (e : Fin (m + 1) → Fin (l + 1))
    (p : StableStrTuple F E n (d + 1) j K l) :
    foldTuple q hnd (p.spatial e) = (foldTuple q hnd p).spatial e :=
  Subtype.ext (Prod.ext rfl (funext fun γ => foldSets_preimage_map q p.1.1 p.1.2 e γ))

/-- Folding carries unions along a pointed map and selections of intervals to unions along the
smash product with Segal's map of the first selection and the other selections. -/
theorem foldTuple_reindex_gamma {j' : ℕ} {K' : Fin (d + 1) → ℕ} (q : ℕ) (hnd : n ≤ d)
    (g : ∀ i : Fin (d + 1), Fin (K' i + 1) →o Fin (K i + 1))
    (h : @Quiver.Hom SegalGamma _ (K 0) (K' 0)) (hh : ∀ x, h.hom.toFun x = cutIndex (g 0) x)
    (f : @Quiver.Hom SegalGamma _ j j') (p : StableStrTuple F E n (d + 1) j K l) :
    foldTuple q hnd ((p.gamma f.hom.toFun).reindex g) =
      ((foldTuple q hnd p).gamma
        (SegalGamma.smash.map
          ((h, f) : ((K 0, j) : SegalGamma × SegalGamma) ⟶ (K' 0, j'))).hom.toFun).reindex
            fun i : Fin d => g i.succ :=
  Subtype.ext (Prod.ext rfl (funext fun γ =>
    foldSets_reindex q (fun β => avoids_tuple p hnd β) g h hh f γ))

/-- The first component of `deloopIndex` on maps is the smash product of the map induced by the
first selection and the pointed map. -/
theorem deloopIndex_map_fst {x y : Local.Index (d + 1)} (f : x ⟶ y) :
    ((deloopIndex d).map f).1 =
      SegalGamma.smash.map
        ((SegalGamma.ofSimplex.map (f.2.unop 0).op, f.1) :
          ((SegalGamma.ofSimplex.obj (op (x.2.unop 0)), x.1) : SegalGamma × SegalGamma) ⟶
            (SegalGamma.ofSimplex.obj (op (y.2.unop 0)), y.1)) := by
  show (SegalGamma.smashRight.map f.1).app _ ≫
    (SegalGamma.smashRight.obj y.1).map (SegalGamma.ofSimplex.map (f.2.unop 0).op) = _
  show SegalGamma.smash.map _ ≫ SegalGamma.smash.map _ = _
  rw [← Functor.map_comp]
  exact congrArg _ (Prod.ext (Category.id_comp _) (Category.comp_id _))

variable (F E) in
/-- **The fold of the first direction as a strict map.**  At `(⟨j⟩, (l, K))` a tuple goes to the
folded parts in its gaps, a tuple indexed by `⟨l⟩ ∧ ⟨j⟩`; the new coordinate is in place `q`. -/
def loopMap (q : ℕ) (hnd : n ≤ d) :
    Functor.uncurry.obj (PBordStrGamma F E n (d + 1)) ⟶
      deloopIndex d ⋙ Functor.uncurry.obj (PBordStrGamma F E n d) where
  app x :=
    { app := fun L => TypeCat.ofHom
        fun p : StableStrTuple F E n (d + 1) x.1 (fun i => (x.2.unop i).len) L.unop.len =>
          foldTuple q hnd p
      naturality := fun L L' e => by
        ext p : 3
        exact foldTuple_spatial q hnd e.unop.toOrderHom p }
  naturality x y f := by
    ext L p : 4
    refine (foldTuple_reindex_gamma q hnd (fun i => (f.2.unop i).toOrderHom)
      (SegalGamma.ofSimplex.map (f.2.unop 0).op) (fun _ => rfl)
      f.1 p).trans ?_
    show _ = StableStrTuple.reindex _ (StableStrTuple.gamma ((deloopIndex d).map f).1.hom.toFun _)
    rw [deloopIndex_map_fst]
    rfl

end CobordismSingularities.Looping
