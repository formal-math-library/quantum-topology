/-
The phases of a degenerated cell.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.NormalForm

/-!
# A disc split by a node, in phases

An emission in the middle of a list may be done first, and an emission next to two absorptions
that stand in the middle is a two-phase map between the absorptions before and after.  When a disc
`P ++ B ++ R` gives way to `P ++ 0 :: R`, `B ++ [1]` and an edge, the old slots keep their
intervals.

## Main results

* `Emitter.emitsLike_middle`, `phaseMap_insert`.
* `cornerTags_subset_split`: the old tags are among the new ones.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

namespace UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type*} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ}

/-- An emitter in the middle of a list may be moved to the head. -/
theorem Emitter.emitsLike_middle (c : Emitter Φ lab) (cs' : List (Emitter Φ lab)) :
    ∀ cs : List (Emitter Φ lab), (∀ c' ∈ cs, c.Commutes c') →
      EmitsLike (cs ++ c :: cs') (c.deg * Emitter.totalDeg cs) (c :: (cs ++ cs'))
  | [], _ => by simpa [Emitter.totalDeg] using EmitsLike.refl (c :: cs')
  | c' :: cs, h => by
    have ih := (emitsLike_middle c cs' cs fun e he => h e (List.mem_cons_of_mem _ he)).cons c'
    have := ih.trans (emitsLike_swap (h c' List.mem_cons_self) (cs ++ cs'))
    rwa [show c.deg * Emitter.totalDeg cs + c.deg * c'.deg = c.deg * Emitter.totalDeg (c' :: cs) by
      simp [Emitter.totalDeg]; ring] at this

/-- An emitter acting first next to absorbers in the middle of the absorptions. -/
theorem phaseMap_insert {c : Emitter Φ lab} {cs : List (Emitter Φ lab)}
    {fs₁ gs fs₂ : List (Absorber Φ lab)} {S T A : List ι}
    (hpass : ∀ f ∈ fs₂, c.PassesAbsorber f)
    (h₂ : (S ++ emitted cs).Perm (((T ++ absorbed fs₁) ++ A) ++ absorbed fs₂))
    (h₁ : (((T ++ absorbed fs₁) ++ A) ++ c.tags).Perm ((T ++ absorbed fs₁) ++ absorbed gs))
    (hN : ((S ++ emitted cs) ++ c.tags).Nodup) (x : Φ.obj (S.map lab)) :
    phaseMap (c :: cs) (fs₁ ++ (gs ++ fs₂)) S T x =
      (c.deg * Absorber.totalDeg fs₂).negOnePow •
        absorb fs₁ T (phaseMap [c] gs ((T ++ absorbed fs₁) ++ A) (T ++ absorbed fs₁)
          (phaseMap cs fs₂ S ((T ++ absorbed fs₁) ++ A) x)) := by
  classical
  have hall : (S ++ emitted (c :: cs)).Perm (T ++ absorbed (fs₁ ++ (gs ++ fs₂))) :=
    List.perm_iff_count.2 fun t => by
      have e₁ := h₁.count_eq t
      have e₂ := h₂.count_eq t
      simp only [emitted_cons, absorbed_append, List.count_append] at e₁ e₂ ⊢
      omega
  have hN' : (S ++ emitted (c :: cs)).Nodup := by simpa using hN
  have hV : (S ++ emitted (c :: cs)).Perm ((T ++ absorbed fs₁) ++ absorbed (gs ++ fs₂)) := by
    simpa [absorbed_append] using hall
  have key := phaseMap_phaseMap (cs := cs) (cs' := [c]) (fs := fs₂) (fs' := gs)
    (fun e he f hf => by obtain rfl := List.mem_singleton.1 he; exact hpass f hf)
    h₂ (show (((T ++ absorbed fs₁) ++ A) ++ ([] ++ c.tags)).Perm _ from h₁)
    (show ((S ++ emitted cs) ++ ([] ++ c.tags)).Nodup from hN) x
  rw [key, LinearMap.map_smul_of_tower, smul_smul,
    show Emitter.totalDeg [c] = c.deg by simp [Emitter.totalDeg], Int.units_mul_self, one_smul]
  rw [phaseMap_apply, absorb_append _ _ (hall.nodup_iff.1 hN'), Φ.relabel_trans hall,
    phaseMap_apply]
  rfl

end UnitalExtendedCalabiYau

variable {L : Type u}

/-- The tags of a word as a chain from the brane of its last corner. -/
theorem cornerTags_eq_chain {v : List (ℕ × L)} (hv : v ≠ []) :
    cornerTags v = List.zipWith (fun p z => ((Sum.inl z.1, (p, z.2)) : CornerTag L))
      ((v.getLast hv).2 :: v.map Prod.snd) v := by
  refine List.ext_getElem (by simp [cornerTags]) fun i h₁ h₂ => ?_
  have hi : i < v.length := by simpa [cornerTags] using h₁
  rcases i with _ | i
  · simp [cornerTags, List.getElem_rotate, List.getLast_eq_getElem,
      Nat.mod_eq_of_lt (show v.length - 1 < v.length by omega)]
  · simp [cornerTags, List.getElem_rotate,
      show (i + 1 + (v.length - 1)) % v.length = i by
        rw [show i + 1 + (v.length - 1) = i + v.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]

/-- A chain of tags breaks at every corner. -/
theorem chain_append (q : L) : ∀ u w : List (ℕ × L),
    List.zipWith (fun p z => ((Sum.inl z.1, (p, z.2)) : CornerTag L))
        (q :: (u ++ w).map Prod.snd) (u ++ w) =
      List.zipWith (fun p z => ((Sum.inl z.1, (p, z.2)) : CornerTag L)) (q :: u.map Prod.snd) u ++
        List.zipWith (fun p z => ((Sum.inl z.1, (p, z.2)) : CornerTag L))
          ((u.getLast?.map Prod.snd).getD q :: w.map Prod.snd) w
  | [], _ => rfl
  | z :: u, w => by
    simp only [List.cons_append, List.map_cons, List.zipWith_cons_cons, chain_append z.2 u w]
    refine congrArg _ (congrArg _ ?_)
    cases u with
    | nil => rfl
    | cons a u => simp [List.getLast?_eq_some_getLast]

/-- When a block leaves a word for a new disc, the old tags are among the new ones, and so is the
tag of the slot of the new disc. -/
theorem cornerTags_subset_split {P B R : List (ℕ × L)} (hP : P ≠ []) (hB : B ≠ []) :
    cornerTags (P ++ B ++ R) ⊆ cornerTags (P ++ (0, (B.getLast hB).2) :: R) ++
      cornerTags (B ++ [(1, (P.getLast hP).2)]) ∧
    ((Sum.inl 1, ((B.getLast hB).2, (P.getLast hP).2)) : CornerTag L) ∈
      cornerTags (B ++ [(1, (P.getLast hP).2)]) := by
  have lastP : (P.getLast?.map Prod.snd) = some (P.getLast hP).2 := by
    rw [List.getLast?_eq_some_getLast hP]; rfl
  have lastB : (B.getLast?.map Prod.snd) = some (B.getLast hB).2 := by
    rw [List.getLast?_eq_some_getLast hB]; rfl
  have hq : (((P ++ B) ++ R).getLast (by simp [hP])).2 =
      ((P ++ (0, (B.getLast hB).2) :: R).getLast (by simp)).2 := by
    rcases List.eq_nil_or_concat R with rfl | ⟨R, r, rfl⟩
    · simp [List.getLast_append_of_ne_nil _ hB]
    · simp
  rw [cornerTags_eq_chain (v := P ++ B ++ R) (by simp [hP]),
    cornerTags_eq_chain (v := P ++ (0, (B.getLast hB).2) :: R) (by simp),
    cornerTags_eq_chain (v := B ++ [(1, (P.getLast hP).2)]) (by simp), hq,
    List.getLast_append_singleton, chain_append, chain_append, chain_append, chain_append,
    List.getLast?_append_of_ne_nil P hB, lastP, lastB, Option.getD_some, Option.getD_some,
    List.map_cons, List.zipWith_cons_cons]
  refine ⟨fun t ht => ?_, by simp⟩
  simp only [List.mem_append, List.mem_cons] at ht ⊢
  tauto

/-- A sum over the terms of chosen members of a list. -/
theorem signedSum_filterMap {K M Z X : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (g : X → M) (f : Z → Option (ℤ × X)) (l : List Z) :
    signedSum K g (l.filterMap f) =
      (l.map fun z => ((f z).map fun t => ((t.1.negOnePow : ℤ) : K) • g t.2).getD 0).sum := by
  induction l with
  | nil => simp
  | cons z l ih => cases h : f z <;> simp [h, ih]

end ChainFactorization
