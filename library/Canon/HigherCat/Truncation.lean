import Canon.HigherCat.Extension

/-!
# Truncation of multi-simplicial spaces

An `(∞, n)`-category has an underlying `(∞, k)`-category for every `k ≤ n`, obtained by
discarding its noninvertible morphisms of dimension above `k`.  For a complete n-fold Segal
space `X` it is presented by the *truncation* of `X`, the k-uple simplicial space of the levels
of `X` whose last `n - k` indices are `0`.  For one step, from `n + 1` to `n`, the degeneracies
of the last index give the canonical map from the truncation, extended again by
`HigherCat.NUpleSimplicialSpace.extensionFunctor` to an (n+1)-uple simplicial space that is
constant in the last index, back to `X`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.truncation k m`: the truncation functor from (k+m)-uple to
  k-uple simplicial spaces.
* `HigherCat.NUpleSimplicialSpace.truncation.ι n`: the canonical natural map from the extension
  of the truncation of an (n+1)-uple simplicial space `X` to `X`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The functor appending `m` entries `⦋0⦌` to a multi-index of length `k`. -/
def appendZeroFunctor (k m : ℕ) : (Fin k → SimplexCategory) ⥤ (Fin (k + m) → SimplexCategory) :=
  Functor.pi' (Fin.addCases (fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j)
    fun _ => (Functor.const _).obj ⦋0⦌)

theorem appendZeroFunctor_comp_eval_natAdd (k m : ℕ) (i : Fin m) :
    appendZeroFunctor k m ⋙ Pi.eval (fun _ : Fin (k + m) => SimplexCategory) (Fin.natAdd k i) =
      (Functor.const _).obj ⦋0⦌ := by
  show Fin.addCases (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j) (fun _ => (Functor.const _).obj ⦋0⦌)
      (Fin.natAdd k i) = _
  rw [Fin.addCases_right]

theorem appendZeroFunctor_comp_eval_castAdd (k m : ℕ) (j : Fin k) :
    appendZeroFunctor k m ⋙ Pi.eval (fun _ : Fin (k + m) => SimplexCategory) (Fin.castAdd m j) =
      Pi.eval (fun _ : Fin k => SimplexCategory) j := by
  show Fin.addCases (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j) (fun _ => (Functor.const _).obj ⦋0⦌)
      (Fin.castAdd m j) = _
  rw [Fin.addCases_left]

theorem appendZeroFunctor_comp_eval_last (n : ℕ) :
    appendZeroFunctor n 1 ⋙ Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n) =
      (Functor.const _).obj ⦋0⦌ :=
  appendZeroFunctor_comp_eval_natAdd n 1 0

theorem appendZeroFunctor_comp_eval_castSucc (n : ℕ) (j : Fin n) :
    appendZeroFunctor n 1 ⋙ Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc =
      Pi.eval (fun _ : Fin n => SimplexCategory) j :=
  appendZeroFunctor_comp_eval_castAdd n 1 j

theorem appendZeroFunctor_obj_last (n : ℕ) (k : Fin n → SimplexCategory) :
    (appendZeroFunctor n 1).obj k (Fin.last n) = ⦋0⦌ :=
  Functor.congr_obj (appendZeroFunctor_comp_eval_last n) k

theorem appendZeroFunctor_obj_castSucc (n : ℕ) (k : Fin n → SimplexCategory) (j : Fin n) :
    (appendZeroFunctor n 1).obj k j.castSucc = k j :=
  Functor.congr_obj (appendZeroFunctor_comp_eval_castSucc n j) k

theorem appendZeroFunctor_map_castSucc (n : ℕ) {k k' : Fin n → SimplexCategory} (f : k ⟶ k')
    (j : Fin n) :
    (appendZeroFunctor n 1).map f j.castSucc =
      eqToHom (appendZeroFunctor_obj_castSucc n k j) ≫ f j ≫
        eqToHom (appendZeroFunctor_obj_castSucc n k' j).symm :=
  Functor.congr_hom (appendZeroFunctor_comp_eval_castSucc n j) f

/-- Appending `⦋0⦌` to a multi-index and then forgetting the last entry gives it back. -/
theorem appendZeroFunctor_comp_initFunctor (n : ℕ) :
    appendZeroFunctor n 1 ⋙ initFunctor n = 𝟭 _ :=
  Functor.pi_ext _ _ fun j => appendZeroFunctor_comp_eval_castSucc n j

private theorem eqToHom_comp_cancel_aux {C : Type*} [Category C] {a a' b b' : C} (g : a ⟶ b)
    (p : a' = a) (q : b = b') :
    g ≫ eqToHom q = eqToHom p.symm ≫ eqToHom p ≫ g ≫ eqToHom q := by
  subst p
  simp

/-- The morphism from a multi-index of length `n + 1` to the multi-index with the same entries
except for `⦋0⦌` at the last place: the identity at every place but the last, and the map to
`⦋0⦌` at the last place.  It is natural in the multi-index. -/
def collapseLast (n : ℕ) :
    𝟭 (Fin (n + 1) → SimplexCategory) ⟶ initFunctor n ⋙ appendZeroFunctor n 1 where
  app k := Fin.lastCases
    (motive := fun j => k j ⟶ (appendZeroFunctor n 1).obj ((initFunctor n).obj k) j)
    ((k (Fin.last n)).const ⦋0⦌ 0 ≫ eqToHom (appendZeroFunctor_obj_last n _).symm)
    (fun j => eqToHom (appendZeroFunctor_obj_castSucc n ((initFunctor n).obj k) j).symm)
  naturality k k' f := by
    funext j
    induction j using Fin.lastCases with
    | last =>
      have : Subsingleton (k (Fin.last n) ⟶
          (appendZeroFunctor n 1).obj ((initFunctor n).obj k') (Fin.last n)) := by
        rw [appendZeroFunctor_obj_last]
        exact ⟨fun a b => SimplexCategory.isTerminalZero.hom_ext a b⟩
      exact this.elim _ _
    | cast j =>
      show f j.castSucc ≫ Fin.lastCases
          (motive := fun j => k' j ⟶ (appendZeroFunctor n 1).obj ((initFunctor n).obj k') j)
          _ _ j.castSucc =
        Fin.lastCases
          (motive := fun j => k j ⟶ (appendZeroFunctor n 1).obj ((initFunctor n).obj k) j)
          _ _ j.castSucc ≫ (appendZeroFunctor n 1).map ((initFunctor n).map f) j.castSucc
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, appendZeroFunctor_map_castSucc]
      have h : (initFunctor n).map f j = f j.castSucc := rfl
      rw [h]
      exact eqToHom_comp_cancel_aux _ _ _

namespace NUpleSimplicialSpace

/-- The *truncation* functor from (k+m)-uple to k-uple simplicial spaces.  The `k`-truncation
of `X` is the k-uple simplicial space whose level at a multi-index `(k_1, …, k_k)` is the level
of `X` at `(k_1, …, k_k, 0, …, 0)`, with the maps of `X` between these levels; a map of
(k+m)-uple simplicial spaces is restricted to these levels.  When `X` is a complete (k+m)-fold
Segal space, which presents an `(∞, k+m)`-category, its truncation presents the
`(∞, k)`-category obtained by discarding the noninvertible morphisms of dimension above `k`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: stated for every (k+m)-uple simplicial space, the source's `n` being `k + m`; the levels with last indices `0` are the spaces of invertible morphisms only when `X` is complete in the last `m` directions, so a Segal space that is not complete has to be completed before it is truncated. -/
def truncation (k m : ℕ) : NUpleSimplicialSpace.{u} (k + m) ⥤ NUpleSimplicialSpace.{u} k :=
  (Functor.whiskeringLeft _ _ _).obj (appendZeroFunctor k m).op

/-- The canonical natural map from the truncation of an (n+1)-uple simplicial space `X`,
extended to an (n+1)-uple simplicial space that is constant in the last index, to `X`: at a
multi-index `(k_1, …, k_n, k)` it is the map from the level `(k_1, …, k_n, 0)` to the level
`(k_1, …, k_n, k)` that `X` assigns to the map from `⦋k⦌` to `⦋0⦌` in the last index, a
degeneracy; at `(1, …, 1)` it is the degeneracy from `X_{1,…,1,0}` to `X_{1,…,1}`.  For a
complete (n+1)-fold Segal space it presents the inclusion of the underlying `(∞, n)`-category,
whose `(n+1)`-morphisms are the invertible ones.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: one discarded direction; stated for every (n+1)-uple simplicial space and as a natural map at every multi-index, the source's degeneracy from `X_{1,…,1,0}` to `X_{1,…,1}` being its value at `(1, …, 1)`; it is the counit of the adjunction between extension and truncation. -/
def truncation.ι (n : ℕ) :
    truncation n 1 ⋙ extensionFunctor n ⟶ 𝟭 (NUpleSimplicialSpace.{u} (n + 1)) where
  app X := Functor.whiskerRight (NatTrans.op (collapseLast n)) X
  naturality X Y f := by
    ext k : 2
    exact (f.naturality ((collapseLast n).app k.unop).op).symm

end NUpleSimplicialSpace

end HigherCat
