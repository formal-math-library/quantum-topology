/-
The values of discs in an extended Calabi–Yau category.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.TagOperator
import Canon.Lemmas.ChainFactorization.OpenPresentation.Evaluation

/-!
# The values of discs

A disc whose corners carry branes absorbs the intervals between neighbouring branes by the
functional of the closed path that they form.  These absorptions commute with one another and with
the copairings by the Koszul rule.

## Main definitions

* `ChainFactorization.discValues`: the values of all discs.

## Main results

* `ChainFactorization.discValues_commutes`, `copair_passes_discValues`: the Koszul rule.
-/

universe w u v

namespace ChainFactorization

open IntervalFunctor UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}

/-- A closed path as the pairs of neighbours in cyclic order. -/
theorem closedArcs_eq_zipWith : ∀ M : List L, closedArcs M = List.zipWith Prod.mk M (M.rotate 1)
  | [] => rfl
  | a :: M => by
    refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
    · simp [closedArcs, arcs]
    · simp only [closedArcs, arcs, List.length_append, List.length_zip, List.length_tail,
        List.length_cons, List.length_nil] at h₁
      simp only [closedArcs, arcs, List.getElem_zipWith, List.getElem_rotate, List.tail_cons]
      rw [List.getElem_append]
      split_ifs with h
      · have hi : i < M.length := by simp at h; omega
        simp [Nat.mod_eq_of_lt (show i + 1 < M.length + 1 by omega)]
      · have hi : i = M.length := by simp at h ⊢; omega
        subst hi
        simp [List.getLast_eq_getElem]

/-- The branes of a disc, beginning with the one before its first slot. -/
def branePath (v : List (ℕ × L)) : List L := (v.rotate (v.length - 1)).map Prod.snd

/-- The intervals of the corners of a disc are those of its path of branes. -/
theorem map_snd_cornerTags (v : List (ℕ × L)) :
    (cornerTags v).map Prod.snd = closedArcs (branePath v) := by
  rcases v.eq_nil_or_concat with rfl | ⟨t, x, rfl⟩
  · rfl
  rw [closedArcs_eq_zipWith, branePath, ← List.map_rotate, List.zipWith_map, cornerTags,
    List.map_zipWith, List.rotate_rotate]
  have e : (t.concat x).length - 1 + 1 = (t.concat x).length := by simp
  rw [e, List.rotate_length]

/-- The length of the path of branes. -/
theorem length_branePath (v : List (ℕ × L)) : (branePath v).length = v.length := by
  simp [branePath]

/-- A disc with corners has a path of branes. -/
theorem branePath_ne_nil {v : List (ℕ × L)} (h : v ≠ []) : branePath v ≠ [] := by
  rw [ne_eq, ← List.length_eq_zero_iff, length_branePath]
  simpa using h

variable (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The functional of the disc without marked points: the unit paired with itself. -/
noncomputable def freeFunctional (a : L) : Φ.Operator [] [] dim :=
  ((Φ.discOperator (.unit a)).comp (Φ.discFunctional [a] (List.cons_ne_nil a []))).castDeg
    (by simp [Disc.deg])

/-- A disc without corners has no value; a zero of the right shape stands for it. -/
noncomputable def zeroOperator (A B : List (L × L)) (p : ℤ) : Φ.Operator A B p where
  app _ := 0
  app_mem _ := by simp
  app_perm _ _ := by simp
  app_comparison _ _ {_ _} _ _ := by simp

/-- The absorber of a cyclic word. -/
noncomputable def wordAbsorber (v : List (ℕ × L)) : CornerAbsorber Φ :=
  if h : v = [] then
    Absorber.ofOperator (zeroOperator Φ (closedArcs (branePath v)) []
      (((v.length - 3 : ℕ) : ℤ) + dim)) (cornerTags v) (map_snd_cornerTags v)
  else
    Absorber.ofOperator ((Φ.discFunctional (branePath v) (branePath_ne_nil h)).castDeg
      (show _ = (((v.length - 3 : ℕ) : ℤ) + dim) by rw [length_branePath]))
      (cornerTags v) (map_snd_cornerTags v)

/-- The values of all discs. -/
noncomputable def discValues : DiscValues Φ where
  disc := wordAbsorber Φ
  free a := Absorber.ofOperator (freeFunctional Φ a) [] rfl
  tags_disc v := by
    unfold wordAbsorber
    split <;> rfl
  tags_free _ := rfl
  deg_disc v := by
    unfold wordAbsorber
    split <;> rfl
  deg_free _ := rfl

/-- What the value of a disc or of a disc without marked points is made of. -/
theorem exists_operator (f : CornerAbsorber Φ)
    (hf : (∃ v, v ≠ [] ∧ f = (discValues Φ).disc v) ∨ ∃ a, f = (discValues Φ).free a) :
    ∃ (A : List (L × L)) (p : ℤ) (op : Φ.Operator A [] p) (T : List (CornerTag L))
      (hT : T.map Prod.snd = A), f = Absorber.ofOperator op T hT ∧
        (∀ g, op.Commute (Φ.discOperator g)) ∧
          ∀ M (hM : M ≠ []), op.Commute (Φ.discFunctional M hM) := by
  rcases hf with ⟨v, hv, rfl⟩ | ⟨a, rfl⟩
  · refine ⟨_, ((v.length - 3 : ℕ) : ℤ) + dim,
      (Φ.discFunctional (branePath v) (branePath_ne_nil hv)).castDeg
        (by rw [length_branePath]), _, map_snd_cornerTags v, ?_, fun g => ?_, fun M hM => ?_⟩
    · simp only [discValues, wordAbsorber, dif_neg hv]
    · exact (Φ.commute_discFunctional_discOperator _ (branePath_ne_nil hv) g).castDeg _
    · exact (Φ.commute_discFunctional _ M (branePath_ne_nil hv) hM).castDeg _
  · refine ⟨[], dim, freeFunctional Φ a, [], rfl, rfl, fun g => ?_, fun M hM => ?_⟩
    · exact ((Φ.commute_discOperator _ g).comp_left
        (Φ.commute_discFunctional_discOperator _ _ g)).castDeg _
    · exact (((Φ.commute_discFunctional_discOperator M hM _).symm).comp_left
        (Φ.commute_discFunctional _ M _ hM)).castDeg _

/-- Two values of discs commute. -/
theorem discValues_commutes {f f' : CornerAbsorber Φ}
    (hf : (∃ v, v ≠ [] ∧ f = (discValues Φ).disc v) ∨ ∃ a, f = (discValues Φ).free a)
    (hf' : (∃ v, v ≠ [] ∧ f' = (discValues Φ).disc v) ∨ ∃ a, f' = (discValues Φ).free a) :
    f.Commutes f' := by
  obtain ⟨A, p, op, T, hT, rfl, hd, hM⟩ := exists_operator Φ f hf
  rcases hf' with ⟨v, hv, rfl⟩ | ⟨a, rfl⟩
  · simp only [discValues, wordAbsorber, dif_neg hv]
    exact Absorber.commutes_ofOperator
      (((hM _ (branePath_ne_nil hv)).symm.castDeg _).symm) _ _ _ _
  · exact Absorber.commutes_ofOperator (g := freeFunctional Φ a)
      ((((hd _).comp_right (hM _ _)).symm.castDeg _).symm) T [] hT rfl

/-- Copairings pass the values of discs. -/
theorem copair_passes_discValues (n m : ℕ ⊕ ℕ) (a b : L) {f : CornerAbsorber Φ}
    (hf : (∃ v, v ≠ [] ∧ f = (discValues Φ).disc v) ∨ ∃ a, f = (discValues Φ).free a) :
    (copair Φ n m a b).PassesAbsorber f := by
  obtain ⟨A, p, op, T, hT, rfl, hd, -⟩ := exists_operator Φ f hf
  exact Emitter.passesAbsorber_ofOperator rfl (hd _) _ _ _ _

end ChainFactorization
