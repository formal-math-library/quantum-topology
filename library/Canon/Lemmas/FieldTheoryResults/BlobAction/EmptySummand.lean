/-
Fields on a manifold with an empty manifold added.
-/
import Canon.BlobComplex.LocalRelations

/-!
# Adding an empty manifold

The axioms of a system of fields force a field on `M ⊔ ∅` to be the field on `M` together with
the one field on `∅`, moved along the evident homeomorphism.

## Main results

* `FieldTheoryResults.BlobAction.map_sumEmptyHomeo`.
-/

open BlobComplex BlobComplex.SystemOfFields

universe w

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {N k : ℕ}

/-- The manifold without points. -/
def noPointsManifold (k : ℕ) : Manifold k where
  carrier := Empty
  isTopologicalManifold := ⟨inferInstance, inferInstance, fun x => x.elim⟩

/-- A manifold with the manifold without points added is itself. -/
def sumEmptyHomeo (M : Manifold k) : M.sum (noPointsManifold k) ≃ₜ M :=
  Homeomorph.sumEmpty M Empty

variable (S : SystemOfFields N)

/-- The one field on the manifold without points. -/
def emptyField (hk : k ≤ N) : S.Field (noPointsManifold k) :=
  (S.nonempty_unique_field (noPointsManifold k) hk (inferInstanceAs (IsEmpty Empty))).some.default

/-- It is the only one. -/
theorem eq_emptyField (hk : k ≤ N) (r : S.Field (noPointsManifold k)) : r = emptyField S hk :=
  (S.nonempty_unique_field (noPointsManifold k) hk
    (inferInstanceAs (IsEmpty Empty))).some.uniq r

/-- The field on `M` with the field on `∅`, seen on `M`. -/
def addEmpty (hk : k ≤ N) (M : Manifold k) (p : S.Field M) : S.Field M :=
  S.map (sumEmptyHomeo M) (S.sumEquiv M (noPointsManifold k) (p, emptyField S hk))

/-- Adding an empty manifold is natural. -/
theorem addEmpty_map (hk : k ≤ N) {M M' : Manifold k} (f : M ≃ₜ M') (p : S.Field M) :
    addEmpty S hk M' (S.map f p) = S.map f (addEmpty S hk M p) := by
  show S.map (sumEmptyHomeo M') (S.sumEquiv M' (noPointsManifold k) (S.map f p, emptyField S hk)) =
    S.map f (S.map (sumEmptyHomeo M) (S.sumEquiv M (noPointsManifold k) (p, emptyField S hk)))
  let F : M.sum (noPointsManifold k) ≃ₜ M'.sum (noPointsManifold k) :=
    f.sumCongr (Homeomorph.refl (noPointsManifold k))
  have h1 : S.map F (S.sumEquiv M (noPointsManifold k) (p, emptyField S hk)) =
      S.sumEquiv M' (noPointsManifold k) (S.map f p, emptyField S hk) :=
    (S.map_sumEquiv f (Homeomorph.refl (noPointsManifold k)) p (emptyField S hk)).trans
      (congrArg (fun r => S.sumEquiv M' (noPointsManifold k) (S.map f p, r))
        (eq_emptyField S hk _))
  refine (congrArg (S.map (sumEmptyHomeo M')) h1).symm.trans
    ((S.map_trans F (sumEmptyHomeo M') _).symm.trans (Eq.trans ?_ (S.map_trans (sumEmptyHomeo M) f _)))
  refine congrArg (fun e => S.map e _) (Homeomorph.ext ?_)
  rintro (x | x)
  · rfl
  · exact x.elim

/-- A field on `M ⊔ ∅` is the field on `M` with the field on `∅`. -/
theorem map_sumEmptyHomeo (hk : k ≤ N) (M : Manifold k) (p : S.Field M) :
    S.map (sumEmptyHomeo M) (S.sumEquiv M (noPointsManifold k) (p, emptyField S hk)) = p := by
  suffices key : ∀ q : S.Field (M.sum (noPointsManifold k)),
      addEmpty S hk (M.sum (noPointsManifold k)) q = q by
    obtain ⟨q, rfl⟩ := (S.map (sumEmptyHomeo M)).surjective p
    exact (addEmpty_map S hk (sumEmptyHomeo M) q).trans
      (congrArg (S.map (sumEmptyHomeo M)) (key q))
  intro q
  obtain ⟨⟨p', r⟩, rfl⟩ := (S.sumEquiv M (noPointsManifold k)).surjective q
  rw [eq_emptyField S hk r]
  let E := noPointsManifold k
  let a : (M.sum E).sum E ≃ₜ M.sum (E.sum E) := Homeomorph.sumAssoc M E E
  let b : M.sum (E.sum E) ≃ₜ M.sum E := (Homeomorph.refl M).sumCongr (sumEmptyHomeo E)
  have hh : sumEmptyHomeo (M.sum E) = a.trans b := by
    refine Homeomorph.ext ?_
    rintro ((x | x) | x)
    · rfl
    · exact x.elim
    · exact x.elim
  show S.map (sumEmptyHomeo (M.sum E))
    (S.sumEquiv (M.sum E) E (S.sumEquiv M E (p', emptyField S hk), emptyField S hk)) = _
  refine (congrArg (fun e => S.map e _) hh).trans ((S.map_trans a b _).trans
    ((congrArg (S.map b) (S.map_sumAssoc M E E p' _ _)).trans
      ((S.map_sumEquiv (Homeomorph.refl M) (sumEmptyHomeo E) p' _).trans ?_)))
  rw [S.map_refl]
  exact congrArg (fun r => S.sumEquiv M E (p', r)) (eq_emptyField S hk _)

end FieldTheoryResults.BlobAction

end
