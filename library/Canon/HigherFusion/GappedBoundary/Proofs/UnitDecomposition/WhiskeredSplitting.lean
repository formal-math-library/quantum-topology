/-
Splittings whiskered by a fixed arrow.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Whiskering
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.ArrowSplitting

/-!
# Whiskered splittings

Whiskering by a fixed arrow keeps composites and identities, so it carries a splitting on arrows to
one between the composites, provided it keeps the coproduct and the zero composites.

* `HigherFusion.ArrowSplitting.exists_whiskered`.
-/

universe v

open CategoryTheory CategoryTheory.Limits HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

variable {n : ℕ} {B U D : NUpleSimplicialSpace.{v} (n + 2)} (mp : CompSpan B U D)
  (hD : IsCompleteNFoldSegal D) {f : B.Obj} {o q : U.Obj} {o' q' : D.Obj} {κ : Type}

/-- **A splitting whiskered by a fixed arrow.** -/
theorem ArrowSplitting.exists_whiskered (τo : mp.Point f o o') (τq : mp.Point f q q')
    (A : ArrowSplitting mp.isPairSpan.snd_complete o q κ)
    [PreservesColimitsOfShape (Discrete κ) (mp.whiskerFst τq τq (hoCat.mk (B.idHom f)))]
    (hzero : ∀ {k}, IsZero k →
      IsZero ((mp.whiskerFst τo τo (hoCat.mk (B.idHom f))).obj k)) :
    ∃ A' : ArrowSplitting hD o' q' κ,
      ∀ j, A'.s j = (mp.whiskerFst τo τq (hoCat.mk (B.idHom f))).obj (A.s j) ∧
        A'.p j = (mp.whiskerFst τq τo (hoCat.mk (B.idHom f))).obj (A.p j) := by
  obtain ⟨u⟩ := nonempty_compFunctor_leftUnit mp.isPairSpan.fst_complete (a := f) (b := f)
  have i := u.app (hoCat.mk (B.idHom f))
  exact A.exists_map (mp.whiskerFst τo τo _) (mp.whiskerFst τo τq _) (mp.whiskerFst τq τo _)
    (mp.whiskerFst τq τq _)
    (fun k l => (CompSpan.nonempty_whiskerFst_prod mp hD τo τq τo i).map fun e => e.app (k, l))
    (fun k l => (CompSpan.nonempty_whiskerFst_prod mp hD τq τo τq i).map fun e => e.app (k, l))
    (CompSpan.nonempty_comp_idHom mp hD τo) (CompSpan.nonempty_comp_idHom mp hD τq) hzero

end HigherFusion
