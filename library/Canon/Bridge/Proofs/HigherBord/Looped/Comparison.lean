import Canon.Bridge.Proofs.HigherBord.FieldTheory.Setup
import Canon.Bridge.Proofs.HigherBord.Looped.Embedded
import Canon.Bridge.Proofs.HigherBord.Looped.Extension
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.LoopedBord
import Canon.Lemmas.Bordism.Higher.LoopedEmptyBoundary
import Canon.Lemmas.Bordism.Higher.Looped.Functors
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.EdgeImage
import Canon.Bridge.Proofs.HigherCat.Looping.CellHomotopy
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedSquare
import Canon.Lemmas.HigherCat.LoopingCellIso
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.FurtherNotions.BordismComparison.SourceFibre
import Canon.Lemmas.FurtherNotions.HeightLooping

/-!
# The comparison of bordisms in one direction with looped bordisms

Bordisms cut along one direction map to the `k`-fold looping of every bordism category in all
`1 + k` directions: they are held at height `0` in `k` new directions, which gives cells with
empty boundary, and these lift to the looping along the contraction of the empty tuples. Looped
bordisms, conversely, fold to bordisms in one direction, and a cell of the looped bordisms is, up
to a natural homotopy, its folding held at height `0`. Folding keeps fibres and slabs, so reading
them off the folded cells reads them off the looped bordisms, and the functor of homotopy
categories that the map induces is the comparison.

## Main results

* `HigherBord.IsMidpointFibreFunctor.sendsToEmbeddedCopies_foldedLoops`
* `FurtherTheory.IsComparisonFunctor.nonempty_braided`: the functor of the looping morphism is
  symmetric monoidal.
* `HigherBord.exists_isBordismComparison`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherBord

variable {k : ℕ}

namespace PBordGamma

/-- The weights of a cell in the first `k` directions. -/
def lowerWeights {K : Fin 1 → SimplexCategory}
    (q : (((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌) :
    Fin k → ExtSimplex 0 → ℝ :=
  fun a => (intervals q (lowerDir a)).weight

/-- Faces and degeneracies in the last direction keep the weights of the others. -/
theorem lowerWeights_map {K K' : Fin 1 → SimplexCategory} (f : K ⟶ K')
    (q : (((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ)).obj (op (loopIndex k K'))) _⦋0⦌) :
    lowerWeights ((((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ)).map (loopIndexMap k f).op).app
      (op ⦋0⦌) q) = lowerWeights q := by
  funext a
  obtain ⟨h₀, h₁⟩ := loopIndexMap_of_lt f (lowerDir a) a.isLt
  exact IntSimplex.weight_reindex _ _ h₀ h₁

/-- The weights do not vanish. -/
theorem lowerWeights_ne_zero {K : Fin 1 → SimplexCategory}
    (q : (((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (a : Fin k) (s : ExtSimplex 0) : lowerWeights q a s ≠ 0 :=
  ((intervals q (lowerDir a)).weight_pos s).ne'

/-- Folding keeps the midpoints of the first and of the last interval in the last direction. -/
theorem midpoint_foldSlice {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    (p : (((emptySlice k).obj (1 : ℕ)).obj K) _⦋0⦌) :
    midpoint (n := 1 + k) (d := 1 + 0) (((foldSlice k).app K).app (op ⦋0⦌) p) (Fin.addNat 0 0) 0 =
        midpoint (n := 1 + k) (d := 1 + k) p.1 (lastDir k) 0 ∧
      midpoint (n := 1 + k) (d := 1 + 0) (((foldSlice k).app K).app (op ⦋0⦌) p) (Fin.addNat 0 0)
          (Fin.last _) =
        midpoint (n := 1 + k) (d := 1 + k) p.1 (lastDir k) (Fin.last _) := by
  have h : ∀ j, midpoint (n := 1 + k) (d := 1 + 0) (((foldSlice k).app K).app (op ⦋0⦌) p)
      (Fin.addNat 0 0) j = midpoint (n := 1 + k) (d := 1 + k) p.1 (lastDir k)
        (castHom (len_loopIndex_lastDir k K.unop).symm j) := fun j => by
    show ((intervals (n := 1 + k) (d := 1 + 0) (((foldSlice k).app K).app (op ⦋0⦌) p) 0).a j _ +
      (intervals (n := 1 + k) (d := 1 + 0) (((foldSlice k).app K).app (op ⦋0⦌) p) 0).b j _) / 2 = _
    rw [intervals_foldSlice]
    rfl
  refine ⟨(h 0).trans (congrArg _ (castHom_zero _)), ?_⟩
  exact (h (Fin.last _)).trans (congrArg _ (castHom_last _))

end PBordGamma

/-- The looping at the empty bordism of the bordisms with empty boundary in the first `k`
directions. -/
abbrev EmptyLooped (k : ℕ) : NUpleSimplicialSpace.{0} (0 + 1) :=
  (loopGamma k (emptyBoundary (n := 1) k (PBordGamma (1 + k) (1 + k)))
    (emptyBoundaryObj k _ (PBordGamma.empty (1 + k) (1 + k) 0))).obj (1 : ℕ)

/-- It maps to the looped bordisms. -/
abbrev emptyLoopedIncl (k : ℕ) : EmptyLooped k ⟶ LoopedBord k k :=
  iteratedLoopingMap (n := 1) k
    ((emptyBoundaryIncl (n := 1) k (PBordGamma (1 + k) (1 + k))).app (1 : ℕ)) rfl

/-- Its cells, folded to bordisms in one direction. -/
abbrev foldLooped (k : ℕ) : EmptyLooped k ⟶ LoopedBord k 0 :=
  loopCells (n := 1) k ((emptyBoundary (n := 1) k (PBordGamma (1 + k) (1 + k))).obj (1 : ℕ)) _ ≫
    PBordGamma.foldSlice k

/-- The inclusion is bijective. -/
theorem bijective_emptyLoopedIncl (k : ℕ) (K : Fin 1 → SimplexCategory) (q : SimplexCategory) :
    Function.Bijective (((emptyLoopedIncl k).app (op K)).app (op q)) :=
  bijective_iteratedLoopingMap_app k _
    (fun M => PBordGamma.isComponentwiseMono_emptyBoundaryIncl (n := 1) (1 + k) (1 : ℕ) M)
    (isFull_emptyBoundaryIncl (n := 1) _ (1 : ℕ)) rfl K q

/-- The cell of a vertex of the looped bordisms. -/
abbrev loopedCell {K : Fin 1 → SimplexCategory} (x : ((LoopedBord k k).obj (op K)) _⦋0⦌) :
    (((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌ :=
  (iteratedLooping.toCell k _ _ K).app (op ⦋0⦌) x

/-- Cells commute with faces and degeneracies. -/
theorem loopedCell_map {K K' : Fin 1 → SimplexCategory} (f : K ⟶ K')
    (x : ((LoopedBord k k).obj (op K')) _⦋0⦌) :
    loopedCell (((LoopedBord k k).map f.op).app (op ⦋0⦌) x) =
      (((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ)).map (loopIndexMap k f).op).app (op ⦋0⦌)
        (loopedCell x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x) (toCell_naturality k _ _ f)

/-- An arrow has in the first `k` directions the weights of an object that is one of its ends. -/
theorem lowerWeights_objCell {x : (LoopedBord k k).Obj}
    {a : ((LoopedBord k k).zeroSlice _⦋1⦌) _⦋0⦌} (v : Fin 2)
    (h : ((LoopedBord k k).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) a =
      (LoopedBord k k).objZero x) :
    PBordGamma.lowerWeights (LoopedBord.objCell x) =
      PBordGamma.lowerWeights (LoopedBord.arrowCell a) :=
  calc PBordGamma.lowerWeights (LoopedBord.objCell x)
      = PBordGamma.lowerWeights (loopedCell ((LoopedBord k k).objZero x)) :=
        (PBordGamma.lowerWeights_map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))
          (LoopedBord.objCell x)).symm.trans
          (congrArg PBordGamma.lowerWeights (loopedCell_map _ x).symm)
    _ = PBordGamma.lowerWeights (loopedCell (((LoopedBord k k).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) a)) :=
        congrArg (fun t => PBordGamma.lowerWeights (loopedCell t)) h.symm
    _ = PBordGamma.lowerWeights (LoopedBord.arrowCell a) :=
        (congrArg PBordGamma.lowerWeights (loopedCell_map ((consFunctor 0).map
          ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (zeroIndex 0)) :
            ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
              (⦋1⦌, zeroIndex 0))) a)).trans
          (PBordGamma.lowerWeights_map _ _)

/-- The cell of the image of a vertex is the underlying cell. -/
theorem loopedCell_emptyLoopedIncl {K : Fin 1 → SimplexCategory}
    (z : ((EmptyLooped k).obj (op K)) _⦋0⦌) :
    loopedCell (((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌) z) =
      ((iteratedLooping.toCell k
        ((emptyBoundary (n := 1) k (PBordGamma (1 + k) (1 + k))).obj (1 : ℕ)) _ K).app
          (op ⦋0⦌) z).1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (iteratedLoopingMap_app_comp_toCell (n := 1) k
    ((emptyBoundaryIncl (n := 1) k (PBordGamma (1 + k) (1 + k))).app (1 : ℕ)) rfl K) (op ⦋0⦌)) z

/-- A closed manifold embedded in a folded cell of the looped bordisms is embedded in the cell,
by an embedding that folds to the given one. -/
theorem exists_isEmbeddedClosedManifold_of_foldLooped {K : Fin 1 → SimplexCategory}
    (z : ((EmptyLooped k).obj (op K)) _⦋0⦌) {M : Unoriented.BordismB.ClosedManifold k}
    {j : M.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold (l := 0) (K := op K)
      (((foldLooped k).app (op K)).app (op ⦋0⦌) z) M j) :
    ∃ i : M.carrier → TotalInf (1 + k) 0,
      PBordGamma.IsEmbeddedClosedManifold (l := k)
          (loopedCell (((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌) z)) M i ∧
        foldInf (PBordGamma.lowerWeights
          (loopedCell (((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌) z))) ∘ i = j := by
  rw [loopedCell_emptyLoopedIncl]
  exact h.exists_of_foldInf (PBordGamma.lowerWeights_ne_zero _) (PBordGamma.total_foldSlice _)
    (PBordGamma.midpoint_foldSlice _).1

/-- A bordism embedded in a folded cell of the looped bordisms is embedded in the cell, by an
embedding that folds to the given one. -/
theorem exists_isEmbeddedBordism_of_foldLooped {K : Fin 1 → SimplexCategory}
    (z : ((EmptyLooped k).obj (op K)) _⦋0⦌) {M N : Unoriented.BordismB.ClosedManifold k}
    {W : Unoriented.BordismB M N} {J : W.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedBordism (d := 1 + 0) (K := op K)
      (((foldLooped k).app (op K)).app (op ⦋0⦌) z) (Fin.addNat 0 0)
      (PBordGamma.midpoint (n := 1 + k) (d := 1 + 0) (K := op K)
        (((foldLooped k).app (op K)).app (op ⦋0⦌) z) (Fin.addNat 0 0) 0)
      (PBordGamma.midpoint (n := 1 + k) (d := 1 + 0) (K := op K)
        (((foldLooped k).app (op K)).app (op ⦋0⦌) z) (Fin.addNat 0 0) (Fin.last _)) W J) :
    ∃ I : W.carrier → TotalInf (1 + k) 0,
      PBordGamma.IsEmbeddedBordism
          (loopedCell (((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌) z)) (Fin.addNat 0 k)
          (PBordGamma.midpoint (loopedCell (((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌) z))
            (Fin.addNat 0 k) 0)
          (PBordGamma.midpoint (loopedCell (((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌) z))
            (Fin.addNat 0 k) (Fin.last _)) W I ∧
        foldInf (PBordGamma.lowerWeights
          (loopedCell (((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌) z))) ∘ I = J := by
  rw [loopedCell_emptyLoopedIncl]
  exact h.exists_of_foldInf (PBordGamma.lowerWeights_ne_zero _) (PBordGamma.total_foldSlice _)
    (PBordGamma.midpoint_foldSlice _).1 (PBordGamma.midpoint_foldSlice _).2

/-- The inclusion is invertible. -/
instance isIso_emptyLoopedIncl (k : ℕ) : IsIso (emptyLoopedIncl k) := by
  have : ∀ K, IsIso ((emptyLoopedIncl k).app K) := fun K => by
    have : ∀ q, IsIso (((emptyLoopedIncl k).app K).app q) := fun q =>
      (isIso_iff_bijective _).2 (bijective_emptyLoopedIncl k K.unop q.unop)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The looped bordisms, folded to bordisms in one direction. -/
abbrev foldedLoops (k : ℕ) : LoopedBord k k ⟶ LoopedBord k 0 :=
  inv (emptyLoopedIncl k) ≫ foldLooped k

/-- Reading fibres and slabs off the folded cells reads them off the looped bordisms: if `F` reads
them off the bordisms in one direction and `E` continues it, on folded cells, to `H`, then `E` sends
closed manifolds and bordisms to their embedded copies among the looped bordisms. -/
theorem IsMidpointFibreFunctor.sendsToEmbeddedCopies_foldedLoops
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    (hF : IsMidpointFibreFunctor k F) {C : Type*} [Category C]
    {E : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (LoopedBord k k) ⥤ C}
    (α : (hoCat.map (foldedLoops k) ⋙ F) ⋙ E ≅ H) : SendsToEmbeddedCopies k k E H := by
  obtain ⟨j, hj, hslab⟩ := hF.exists_slab
  have hinv : ∀ K (x : ((LoopedBord k k).obj (op K)) _⦋0⦌),
      ((emptyLoopedIncl k).app (op K)).app (op ⦋0⦌)
        (((inv (emptyLoopedIncl k)).app (op K)).app (op ⦋0⦌) x) = x := fun K x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.inv_hom_id (emptyLoopedIncl k)) (op K)) (op ⦋0⦌)) x
  have hobj : ∀ x : (LoopedBord k k).Obj,
      ∃ i : (F.obj (hoCat.mk (objMap (foldedLoops k) x))).carrier → TotalInf (1 + k) 0,
      PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x)
          (F.obj (hoCat.mk (objMap (foldedLoops k) x))) i ∧
        foldInf (PBordGamma.lowerWeights (LoopedBord.objCell x)) ∘ i =
          j (objMap (foldedLoops k) x) := fun x => by
    obtain ⟨i, hi, hij⟩ := exists_isEmbeddedClosedManifold_of_foldLooped
      (((inv (emptyLoopedIncl k)).app (op (zeroIndex 1))).app (op ⦋0⦌) x)
      (hj (objMap (foldedLoops k) x))
    rw [hinv] at hi hij
    exact ⟨i, hi, hij⟩
  choose i hi hij using hobj
  suffices H : ∀ (x x' : (LoopedBord k k).Obj) (a : ((LoopedBord k k).zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource _ a = NUpleSimplicialSpace.objZero _ x)
      (ht : edgeTarget _ a = NUpleSimplicialSpace.objZero _ x'),
      LoopedBord.HasSlabClass a (i x) (i x')
        ((hoCat.map (foldedLoops k) ⋙ F).map (hoCat.homOfEdge a hs ht)) from .of_fibres hi H α
  intro x x' a hs ht
  obtain ⟨hs', ht', hf⟩ := hoCat.exists_map_homOfEdge_eq (foldedLoops k) a hs ht
  let a' : ((EmptyLooped k).obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌ :=
    ((inv (emptyLoopedIncl k)).app _).app (op ⦋0⦌) a
  have hcell : ((emptyLoopedIncl k).app _).app (op ⦋0⦌) a' = a := hinv _ a
  have hmid := PBordGamma.midpoint_foldSlice
    ((iteratedLooping.toCell k ((emptyBoundary (n := 1) k (PBordGamma (1 + k) (1 + k))).obj (1 : ℕ))
      _ ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) a')
  have hc := ((congrArg loopedCell hcell).symm.trans (loopedCell_emptyLoopedIncl a')).symm
  have hm₀ := hmid.1.trans (congrArg (PBordGamma.midpoint · (lastDir k) 0) hc)
  have hm₁ := hmid.2.trans
    (congrArg (PBordGamma.midpoint · (lastDir k) (Fin.last _)) hc)
  have hw₀ := lowerWeights_objCell 0 hs
  have hw₁ := lowerWeights_objCell 1 ht
  have hinj := foldInf_injective (PBordGamma.lowerWeights_ne_zero (LoopedBord.arrowCell a))
  refine ⟨fun hne => ?_, fun he => ?_⟩
  · obtain ⟨W, J, hJ, hin, hout, hW⟩ :=
      (hslab _ _ _ hs' ht').1 ((hm₀.trans_ne hne).trans_eq hm₁.symm)
    obtain ⟨I, hI, hIJ⟩ := exists_isEmbeddedBordism_of_foldLooped a' hJ
    rw [hcell] at hI hIJ
    refine ⟨W, I, hI, hinj.comp_left ?_, hinj.comp_left ?_, (congrArg F.map hf).trans hW⟩
    · exact (congrArg (· ∘ W.inEnd) hIJ).trans (hin.trans ((hij x).symm.trans
        (congrArg (fun c => foldInf c ∘ i x) hw₀)))
    · exact (congrArg (· ∘ W.outEnd) hIJ).trans (hout.trans ((hij x').symm.trans
        (congrArg (fun c => foldInf c ∘ i x') hw₁)))
  · obtain ⟨-, φ, hje, hFe⟩ := (hslab _ _ _ hs' ht').2 (hm₀.trans (he.trans hm₁.symm))
    refine ⟨(FurtherNotions.BordismComparison.isEmbeddedClosedManifold_arrowCell_iff hs).2 (hi x), φ,
      hinj.comp_left ?_, (congrArg F.map hf).trans hFe⟩
    exact (congrArg (· ∘ φ) ((congrArg (fun c => foldInf c ∘ i x') hw₁).symm.trans (hij x'))).trans
      (hje.trans ((congrArg (fun c => foldInf c ∘ i x) hw₀).symm.trans (hij x)).symm)

end HigherBord

section Comparison

open HigherBord FurtherTheory

variable {k : ℕ} (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj} (ha : emptyObj A = a)
  (B : BordGamma (1 + k) (1 + k)) {b : (B.obj.obj (0 : ℕ)).Obj} (hb : emptyObj B = b)
  (Φ : SymmMonoidalFunctor A.obj (loopGamma k B.obj b))
  (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))
  (G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤ hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))

/-- The symmetric monoidal functor `Φ` is the morphism from a bordism `(∞, 1)`-category `A` to the
looping of a bordism `(∞, n)`-category `B`, and `G` is the functor that it induces on homotopy
categories. -/
def FurtherTheory.IsComparisonFunctor : Prop :=
  IsLoopingMorphism (d := 1) A B hb Φ ∧ IsHomotopyFunctor Φ G

variable {A B hb Φ G} in
/-- The functor of the looping morphism is symmetric monoidal, for all structures that `A` and `B`
induce. -/
theorem FurtherTheory.IsComparisonFunctor.nonempty_braided (h : IsComparisonFunctor A B hb Φ G)
    (hA : IsSymmetricMonoidal (loopGamma 0 A.obj a))
    (hB : IsSymmetricMonoidal (loopGamma k B.obj b))
    [MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
    [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
    (hsA : Nonempty (InducedComparisons (loopGamma 0 A.obj a)))
    (hsB : Nonempty (InducedComparisons (loopGamma k B.obj b))) : Nonempty G.Braided :=
  h.2.nonempty_braided (A := loopGamma 0 A.obj a) hA hB hsA hsB

/-- What the construction below gives for the functors `E` and `G`: `E` is the equivalence of closed
manifolds and bordisms with the homotopy category of `A`; `E` followed by `G` sends them to their
embedded copies in the looping of `B`, and along the completions `G` extends an inverse of
forgetting intervals; and `G` is the functor of the morphism from `A` to this looping. -/
def FurtherNotions.BordismComparison.HasComparisonProperties : Prop :=
  IsBordismEquivalence A ha E ∧
    (SendsToEmbeddedCopies k k (E ⋙ G) (hoCat.map ((loopGammaMap k B.incl hb).app (1 : ℕ))) ∧
      ∃ s : PBordGamma (1 + k) 1 ⟶ loopGamma k _ (PBordGamma.empty (1 + k) (1 + k) 0),
        (∀ m K, HomotopyClass.mk ((s.app m).app K ≫ ((forgetIntervals (1 + k) 1 k).app m).app K) =
          HomotopyClass.mk (𝟙 _)) ∧
        Nonempty (hoCat.map ((loopGammaMap 0 A.incl ha).app (1 : ℕ)) ⋙ G ≅
          hoCat.map (s.app (1 : ℕ)) ⋙ hoCat.map ((loopGammaMap k B.incl hb).app (1 : ℕ)))) ∧
    ∃ Φ, IsComparisonFunctor A B hb Φ G

variable {A ha B hb E G} in
/-- Such functors are the two factors of the comparison. -/
theorem FurtherNotions.BordismComparison.HasComparisonProperties.isBordismComparison
    (h : FurtherNotions.BordismComparison.HasComparisonProperties A ha B hb E G) :
    IsBordismComparison A ha B hb E G :=
  ⟨h.1, h.2.2⟩

end Comparison

namespace HigherBord

variable {k : ℕ}

/-- After an equivalence of closed manifolds and bordisms with the homotopy category of a bordism
category in one direction there is a comparison with the homotopy category of the looping of
every bordism category in all directions. -/
theorem exists_isBordismComparison (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj}
    (ha : ((A.incl.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + 0) 0) = a)
    (B : BordGamma (1 + k) (1 + k)) {b : (B.obj.obj (0 : ℕ)).Obj}
    (hb : ((B.incl.app (0 : ℕ)).app (op fun _ : Fin (1 + k) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + k) 0) = b)
    {E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))}
    (hE : IsBordismEquivalence A ha E) :
    ∃ G, FurtherNotions.BordismComparison.HasComparisonProperties A ha B hb E G := by
  let P := PBordGamma (1 + k) (1 + k)
  let e₀ := PBordGamma.empty (1 + k) (1 + k) 0
  let X := (emptyBoundary (n := 1) k P).obj (1 : ℕ)
  let x₀ := gammaBase (emptyBoundary (n := 1) k P) (emptyBoundaryObj k P e₀) (1 : ℕ)
  let incl := (emptyBoundaryIncl (n := 1) k P).app (1 : ℕ)
  -- the target
  obtain ⟨PB, jB, iB, hjiB, hjB, hiB⟩ := B.isCompletion
  have hTB : IsSymmetricMonoidal (loopGamma k B.obj b) :=
    (B.isSymmetricMonoidal_obj le_rfl).loopGamma (k := k) b
  have kPB : ∀ m K, SSet.KanComplex ((PB.obj m).obj K) := fun m K =>
    (hiB m).1.1.kanComplex_obj ⟨0, by omega⟩ K.unop
  have hPB : IsSymmetricMonoidal PB :=
    ((isSymmetricMonoidal_of_isCompletion_pBordGamma_proved (1 + k)).1 (1 + k) le_rfl).2.2.1
      PB jB hjB kPB
  -- the source
  obtain ⟨PA, jA, iA, hjiA, hjA, hiA⟩ := A.isCompletion
  have hA : CobordismLurie.IsCompletionOfGamma (loopGammaMap 0 A.incl ha) :=
    ⟨loopGamma 0 PA (objMap (jA.app (0 : ℕ)) (PBordGamma.empty (1 + k) (1 + 0) 0)),
      loopGammaMap 0 jA rfl, loopGammaMap 0 iA
        ((congrArg (fun t : PBordGamma (1 + k) (1 + 0) ⟶ A.obj =>
          (((t.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌))
            (PBordGamma.empty (1 + k) (1 + 0) 0)) hjiA).trans ha :),
      NatTrans.ext (funext fun m => congrArg (fun t => t.app m) hjiA), hjA, hiA⟩
  -- the map and its functor
  let lam := cellLift k P (PBordGamma.emptyContraction (1 + k) (1 + k))
  let Z : emptyBoundary (n := 1) k P ⟶ B.obj := emptyBoundaryIncl (n := 1) k P ≫ B.incl
  let s : loopGamma 0 (PBordGamma (1 + k) (1 + 0)) (PBordGamma.empty (1 + k) (1 + 0) 0) ⟶
      loopGamma k P e₀ :=
    PBordGamma.heightGamma k ≫ lam ≫
      loopGammaMap k (emptyBoundaryIncl (n := 1) k P) (e := emptyBoundaryObj k P e₀) rfl
  let c : PBordGamma (1 + k) (1 + 0) ⟶ loopGamma k B.obj b :=
    PBordGamma.heightGamma k ≫ lam ≫ loopGammaMap k Z (e := emptyBoundaryObj k P e₀) hb
  have hs : s ≫ loopGammaMap k B.incl hb = c :=
    NatTrans.ext (funext fun m => congrArg
      (fun t => (PBordGamma.heightGamma k).app m ≫ lam.app m ≫ t)
      (iteratedLoopingMap_comp (n := 1) k ((emptyBoundaryIncl (n := 1) k P).app m)
        (B.incl.app m) _ _ _).symm)
  obtain ⟨Φ, ⟨α⟩, hΦ⟩ := exists_isInducedBySymmetricMonoidalMap (loopGammaMap 0 A.incl ha) hA
    (s ≫ loopGammaMap k B.incl hb)
    ⟨hTB, fun m => IsCompleteNFoldSegal.iteratedLooping k (hiB m).2.1 _⟩
  rw [hs] at α
  suffices h : Nonempty (hoCat.map (foldLooped k) ⋙
      hoCat.map ((loopGammaMap 0 A.incl ha).app (1 : ℕ)) ⋙ Φ ≅
      hoCat.map (emptyLoopedIncl k) ⋙ hoCat.map ((loopGammaMap k B.incl hb).app (1 : ℕ))) by
    let GA := hoCat.map ((loopGammaMap 0 A.incl ha).app (1 : ℕ))
    let GB := hoCat.map ((loopGammaMap k B.incl hb).app (1 : ℕ))
    let u := inv (emptyLoopedIncl k)
    obtain ⟨ε⟩ := hΦ.nonempty_iso (FurtherTheory.kanComplex_loopGamma_obj (d := 1) B b)
    obtain ⟨F, hF, ⟨β⟩⟩ := hE.2
    exact ⟨Φ, hE, ⟨hF.sendsToEmbeddedCopies_foldedLoops (
      Functor.isoWhiskerLeft (hoCat.map (foldedLoops k)) (Functor.isoWhiskerRight β Φ) ≪≫
        eqToIso (congrArg (· ⋙ GA ⋙ Φ) (hoCat.map_comp u (foldLooped k))) ≪≫
        Functor.isoWhiskerLeft (hoCat.map u) h.some ≪≫
        eqToIso (congrArg (· ⋙ GB) ((hoCat.map_comp u (emptyLoopedIncl k)).symm.trans
          ((congrArg hoCat.map (IsIso.inv_hom_id _)).trans (hoCat.map_id _))))),
      s, FurtherNotions.mk_heightLooping_comp_forgetIntervals k, ⟨ε ≪≫ eqToIso (hoCat.map_comp _ _)⟩⟩,
      FurtherTheory.exists_isLoopingMorphism_isHomotopyFunctor hΦ⟩
  -- a replacement of the cells with empty boundary, inside that of all bordisms
  obtain ⟨P', g', j', hj', hg', hk', kP', hjwe⟩ := exists_componentwise_replacement incl
    (jB.app (1 : ℕ))
    (fun M => PBordGamma.isComponentwiseMono_emptyBoundaryIncl (n := 1) (1 + k) (1 : ℕ) M)
    (isFull_emptyBoundaryIncl (n := 1) P (1 : ℕ)) (kPB (1 : ℕ)) (hjB (1 : ℕ))
  let e₁ := objMap (jB.app (0 : ℕ)) e₀
  have hx' : objMap g' (objMap j' x₀) = gammaBase PB e₁ (1 : ℕ) :=
    (congrArg (fun t => objMap t x₀) hj').trans (objMap_app_gammaBase jB e₀ (1 : ℕ))
  have hfac : incl ≫ B.incl.app (1 : ℕ) = j' ≫ g' ≫ iB.app (1 : ℕ) := by
    rw [← Category.assoc, hj', ← hjiB]
    rfl
  have hjg : objMap (j' ≫ g' ≫ iB.app (1 : ℕ)) x₀ = gammaBase B.obj b (1 : ℕ) :=
    (congrArg (fun t => objMap t x₀) hfac).symm.trans (objMap_app_gammaBase_of_eq Z hb (1 : ℕ))
  have hP' : ∀ (L : Fin (1 + k) → SimplexCategory) (i : Fin (1 + k)), (i : ℕ) < k → L i = ⦋0⦌ →
      (∀ a : Fin (1 + k), a < i → L a = ⦋1⦌) → IsWeakEquivalence (toUnit (P'.obj (op L))) := by
    intro L i hi hL _
    refine (hjwe (op L)).of_comp_left ?_
    rw [toUnit_unique (j'.app (op L) ≫ toUnit _) (toUnit _)]
    exact isWeakEquivalence_toUnit_emptyBoundary P
      (PBordGamma.emptyContraction (1 + k) (1 + k)) (1 : ℕ) L i hi hL
  have hS : IsSegalSpace (iteratedLooping k P' (objMap j' x₀)).zeroSlice := by
    refine isSegalSpace_iteratedLooping_of_isFull g' hg' hk' hx' ?_
    rw [← slice_zero_zeroIndex]
    exact ((hPB.loopGamma (k := k) e₁).1 (1 : ℕ)).1 0 _
  obtain ⟨γ⟩ := nonempty_hoCat_iso_of_cells j' (g' ≫ iB.app (1 : ℕ)) rfl hjg hjg kP' hP' hS
    (PBordGamma.foldSlice k ≫ (PBordGamma.heightGamma k).app (1 : ℕ))
    (PBordGamma.mixHomotopy k) (fun φ => PBordGamma.mixHomotopy_naturality k φ)
    (PBordGamma.incl_zero_mixHomotopy k) (PBordGamma.incl_one_mixHomotopy k)
    (lam.app (1 : ℕ)) (cellLift_comp_cells k P _ (1 : ℕ))
  have hloop : iteratedLoopingMap (n := 1) k (j' ≫ g' ≫ iB.app (1 : ℕ)) hjg =
      (loopGammaMap k Z (e := emptyBoundaryObj k P e₀) hb).app (1 : ℕ) :=
    iteratedLoopingMap_congr (n := 1) k hfac.symm _ _
  have hsplit : (loopGammaMap k Z (e := emptyBoundaryObj k P e₀) hb).app (1 : ℕ) =
      emptyLoopedIncl k ≫ (loopGammaMap k B.incl hb).app (1 : ℕ) :=
    iteratedLoopingMap_comp (n := 1) k incl (B.incl.app (1 : ℕ)) _ _ _
  rw [hloop] at γ
  exact ⟨Functor.isoWhiskerLeft (hoCat.map (foldLooped k)) α ≪≫
    eqToIso (hoCat.map_comp _ _).symm ≪≫ γ ≪≫
    eqToIso ((congrArg hoCat.map hsplit).trans (hoCat.map_comp _ _))⟩

end HigherBord
