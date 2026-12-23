import Canon.Lemmas.FurtherTheory.BordismLooping.FoldedCells
import Canon.Lemmas.FurtherTheory.BordismLooping.SplitPoints

/-!
# Looped bordisms without their first intervals

Bordisms of dimension `n` cut along `d + k` directions can be looped `k` times at the empty bordism.
Such a looped bordism has two intervals in each of the first `k` directions, and its manifold lies
between them. Without these intervals, and with the first `k` directions read as coordinates of the
ambient vector space, it is a bordism cut along the other `d` directions.

## Main definitions

* `FurtherTheory.forgetIntervals n d k`: the map from looped bordisms to bordisms.
-/

open CategoryTheory Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open HigherBord.PBordGamma

noncomputable section

namespace FurtherTheory

variable {n d k m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The data of a tuple `q` of bordisms cut along `d + k` directions without its intervals in the
first `k` of them: the other intervals, and the manifolds, where the line is identified with each
open interval that `q` spans in a first direction, so that heights there become coordinates in
`ℝ^∞`. -/
def withoutFirst (q : (((PBordGamma n (d + k)).obj m).obj (op (loopIndex k K.unop))).obj L) :
    (∀ j : Fin d, IntSimplex (K.unop j).len L.unop.len) × (Fin m → Set (TotalInf d L.unop.len)) :=
  (fun j => (intervals q (j.addNat k)).reindex (castHom (len_loopIndex_addNat k K.unop j).symm),
    fun β => splitPoint (intervals q) ⁻¹' total q β)

/-- Selecting intervals in the other directions first changes nothing. -/
theorem withoutFirst_reindex {K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (q : (((PBordGamma n (d + k)).obj m).obj (op (loopIndex k K.unop))).obj L) :
    withoutFirst ((((PBordGamma n (d + k)).obj m).map (loopIndexMap k g.unop).op).app L q) =
      (fun j => ((withoutFirst q).1 j).reindex (g.unop j).toOrderHom,
        fun β => (withoutFirst q).2 β ∩ Prod.snd ⁻¹'
          boxFamily fun j => ((withoutFirst q).1 j).reindex (g.unop j).toOrderHom) := by
  have h := splitPoint_reindex (I := intervals q) (fun i => (loopIndexMap k g.unop i).toOrderHom)
    (loopIndexMap_of_lt g.unop)
  refine Prod.ext (funext fun j => reindex_loopIndexMap_castHom g.unop j _) (funext fun β =>
    (congrArg (· ⁻¹' _) h).trans (Set.ext fun z => and_congr_right fun _ => ?_))
  rw [← h]
  exact splitPoint_mem_boxFamily_iff (fun j s => ends_reindex_loopIndexMap g.unop j _ s) z

/-- The map `u` of Theorem 7.4, from the `k`-fold looping, at the empty bordism, of the
`n`-dimensional bordisms cut along `d + k` directions to those cut along `d`. A looped bordism is a
bordism that is empty over its intervals in the first `k` directions; the map forgets these
intervals. It keeps the manifold, which now lies in the product of `ℝ^∞` with the open intervals
that were spanned in the first directions, and identifies each of these with the line by a
diffeomorphism, so that this product is `ℝ^∞` again. A tuple of disjoint bordisms is sent to the
tuple of the images.

See more: calaque-scheimbauer-infinity-n-cobordisms p.53
See more: calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: the formula of the source, for each of a tuple of disjoint bordisms and for all k directions at once, which is the same as one by one; the diffeomorphism, free in the source, is a scaled logistic function, and each new coordinate comes first in the vector space, not last, as that is ℝ^∞. -/
def forgetIntervals (n d k : ℕ) :
    loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0) ⟶ PBordGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun x =>
            let q := (iteratedLooping.toCell k ((PBordGamma n (d + k)).obj m) _ K.unop).app L x
            ⟨withoutFirst q, isPBordTuple_splitPoint q.2 (avoidsNew_toCell x)
              (fun j => (len_loopIndex_addNat k K.unop j).symm) fun _ => rfl⟩
          naturality := fun L L' f => by
            ext x : 3
            have h := (iteratedLooping.toCell k ((PBordGamma n (d + k)).obj m) (gammaBase _ _ m)
              K.unop).naturality_apply f x
            exact Subtype.ext (congrArg withoutFirst h) }
      naturality := fun K K' g => by
        ext L x : 4
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app (((loopGammaCells k
          (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)).app m).naturality g) L) x
        exact Subtype.ext ((congrArg withoutFirst h).trans (withoutFirst_reindex g _)) }
  naturality m m' f := by
    ext K L x : 6
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app ((loopGammaCells k
      (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)).naturality f) K) L) x
    exact Subtype.ext ((congrArg withoutFirst h).trans
      (Prod.ext rfl (funext fun _ => Set.preimage_iUnion₂)))

end FurtherTheory
