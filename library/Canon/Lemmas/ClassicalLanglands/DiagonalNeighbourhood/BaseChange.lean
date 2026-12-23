import Canon.ClassicalLanglands.DiagonalNeighbourhood
import Canon.Lemmas.ClassicalLanglands.IdealSheafComap

/-!
# Base change of infinitesimal neighbourhoods of the diagonal

The infinitesimal neighbourhoods of the diagonal commute with base change: for `X' = X ×[S] S'`
the neighbourhood of `X'` over `S'` is the base change of that of `X` along either projection.

## Main results

* `AlgebraicGeometry.Scheme.diagonalNeighbourhood.exists_isPullback_fst`: the base change.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.diagonalNeighbourhood

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {u : X' ⟶ X} {g : S' ⟶ S}
  [IsSeparated f] [IsSeparated f'] (h : IsPullback u f' f g) (n : ℕ)

include h in
omit [IsSeparated f] [IsSeparated f'] in
/-- The self-product commutes with base change. -/
theorem isPullback_map_self :
    IsPullback (pullback.map f' f' f f u u g h.w.symm h.w.symm) (pullback.fst f' f')
      (pullback.fst f f) u := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f f).flip
  rw [pullback.lift_snd, h.w]
  exact (IsPullback.of_hasPullback f' f').flip.paste_horiz h

include h in
omit [IsSeparated f] [IsSeparated f'] in
/-- The diagonal commutes with base change. -/
theorem isPullback_diagonal_map :
    IsPullback u (pullback.diagonal f') (pullback.diagonal f)
      (pullback.map f' f' f f u u g h.w.symm h.w.symm) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_map_self h)
  · rw [pullback.diagonal_fst, pullback.diagonal_fst]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
        pullback.lift_fst, pullback.diagonal_fst_assoc]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
        pullback.lift_snd, pullback.diagonal_snd_assoc]

include h in
omit [IsSeparated f'] in
/-- The ideal of the diagonal commutes with base change. -/
theorem comap_ker_diagonal :
    (pullback.diagonal f).ker.comap (pullback.map f' f' f f u u g h.w.symm h.w.symm) =
      (pullback.diagonal f').ker := by
  rw [← IdealSheafData.ker_fst_of_isClosedImmersion,
    ← (isPullback_diagonal_map h).flip.isoPullback_hom_fst, Hom.ker_comp_of_isIso]

include h in
/-- **The neighbourhoods commute with base change.** -/
theorem exists_isPullback_fst :
    ∃ v : diagonalNeighbourhood f' n ⟶ diagonalNeighbourhood f n,
      IsPullback v (fst f' n) (fst f n) u ∧ v ≫ snd f n = snd f' n ≫ u ∧
        diag f' n ≫ v = u ≫ diag f n := by
  let U := pullback.map f' f' f f u u g h.w.symm h.w.symm
  have hker : (ι f n).ker.comap U = (ι f' n).ker := by
    rw [ker_ι, ker_ι, IdealSheafData.comap_pow, comap_ker_diagonal h]
  have hle : (ι f n).ker ≤ (ι f' n ≫ U).ker := by
    rw [← IdealSheafData.map_ker, ← hker]
    exact IdealSheafData.le_map_comap (ι f n).ker U
  let v := IsClosedImmersion.lift (ι f n) (ι f' n ≫ U) hle
  have hv : v ≫ ι f n = ι f' n ≫ U := IsClosedImmersion.lift_fac _ _ _
  have hpb : IsPullback (ι f' n) v U (ι f n) :=
    isPullback_of_isClosedImmersion (ι f' n) (ι f n) v U hv.symm hker
  refine ⟨v, hpb.flip.paste_vert (isPullback_map_self h), ?_, ?_⟩
  · rw [snd, reassoc_of% hv, pullback.lift_snd, snd, Category.assoc]
  · rw [← cancel_mono (ι f n), Category.assoc, hv, diag_ι_assoc, Category.assoc, diag_ι]
    exact (isPullback_diagonal_map h).w.symm

end AlgebraicGeometry.Scheme.diagonalNeighbourhood
