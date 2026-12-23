/-
The closed subschemes of pairs of chains agreeing in given members.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Inclusion
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps
import Canon.Lemmas.AlgebraicGeometry.ClosedLocus

/-!
# Pairs of chains agreeing in given members

For a set of indices the pairs of chains whose members of these indices agree form a closed
subscheme of `Y_n ×_ℂ Y_n`.  For all indices but `j + 1` this is the subscheme of the crossing; a
complex point of it lies on the diagonal or both its chains satisfy `L (j+2) = z⁻¹ (L j)` and have
the same image in `Y_{n-2}`.

## Main results

* `CautisKamnitzer.exists_agreeScheme`
* `CautisKamnitzer.Chain.agree_iff_dropPair_eq`
* `CautisKamnitzer.Chain.eq_or_mem_of_agree`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace CautisKamnitzer

variable {N n j : ℕ}

/-- Two members agree after a base change exactly when an ideal dies. -/
theorem exists_ideal_space_eq {A : Type} [CommRing A] (L L' : Chain A N n) (i : Fin (n + 1)) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (f : A →+* B),
      (L.map f).space i = (L'.map f).space i ↔ I ≤ RingHom.ker f := by
  have := L.projective_quotient i
  have := L'.projective_quotient i
  obtain ⟨I, hI⟩ := Submodule.exists_ideal_coordMap_le (L.space i) (L'.space i)
  obtain ⟨I', hI'⟩ := Submodule.exists_ideal_coordMap_le (L'.space i) (L.space i)
  refine ⟨I ⊔ I', fun B _ f => ?_⟩
  rw [sup_le_iff, ← hI, ← hI', ← le_antisymm_iff]
  rfl

/-- The pairs of chains agreeing in the members of the indices in `S` form a closed subscheme. -/
theorem exists_agreeScheme {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (P : PointsModel N n p)
    (S : Set (Fin (n + 1))) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ pullback p p), IsClosedImmersion ι ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A]
        (g : complexAlgebraPoints (pullback.fst p p ≫ p) A) (g₁ g₂ : complexAlgebraPoints p A),
        g₁.1 = g.1 ≫ pullback.fst p p → g₂.1 = g.1 ≫ pullback.snd p p →
          ((∃ h, g.1 = h ≫ ι) ↔
            ∀ i ∈ S, (P.pointsEquiv A g₁).space i = (P.pointsEquiv A g₂).space i) := by
  have hsnd : pullback.snd p p ≫ p = pullback.fst p p ≫ p := pullback.condition.symm
  choose G₁ hG₁ using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
    (g : complexAlgebraPoints (pullback.fst p p ≫ p) A) =>
      exists_point_comp (pullback.fst p p) rfl g
  choose G₂ hG₂ using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
    (g : complexAlgebraPoints (pullback.fst p p ≫ p) A) =>
      exists_point_comp (pullback.snd p p) hsnd g
  obtain ⟨Z, ι, hι, hpts⟩ := exists_closedImmersion_of_ideal (p := pullback.fst p p ≫ p)
    (fun A _ _ g => ∀ i ∈ S,
      (P.pointsEquiv A (G₁ A _ _ g)).space i = (P.pointsEquiv A (G₂ A _ _ g)).space i)
    fun A _ _ g => by
      choose I hI using exists_ideal_space_eq (P.pointsEquiv A (G₁ A _ _ g))
        (P.pointsEquiv A (G₂ A _ _ g))
      refine ⟨⨆ i ∈ S, I i, fun B _ _ f g' e => ?_⟩
      have e₁ := pointsEquiv_eq_map P f (G₁ A _ _ g) (G₁ B _ _ g')
        (by rw [hG₁, hG₁, e, Category.assoc])
      have e₂ := pointsEquiv_eq_map P f (G₂ A _ _ g) (G₂ B _ _ g')
        (by rw [hG₂, hG₂, e, Category.assoc])
      simp only [iSup_le_iff, e₁, e₂, hI]
  refine ⟨Z, ι, hι, fun A _ _ g g₁ g₂ h₁ h₂ => ?_⟩
  obtain rfl : g₁ = G₁ A _ _ g := Subtype.ext (h₁.trans (hG₁ A _ _ g).symm)
  obtain rfl : g₂ = G₂ A _ _ g := Subtype.ext (h₂.trans (hG₂ A _ _ g).symm)
  exact hpts A g

namespace Chain

/-- Two chains in the correspondence of a cap agree off the member `j + 1` exactly when they have
the same chain with the pair dropped. -/
theorem agree_iff_dropPair_eq {A : Type} [CommRing A] {L L' : Chain A N (n + 2)} (hj : j ≤ n)
    (hN : n + 2 ≤ N) (hL : L.member (j + 2) = (L.member j).comap (shift A N))
    (hL' : L'.member (j + 2) = (L'.member j).comap (shift A N)) :
    (∀ k ≤ n + 2, k ≠ j + 1 → L.member k = L'.member k) ↔
      dropPair L hj hN hL = dropPair L' hj hN hL' := by
  refine ⟨fun h => ext_member fun k hk => ?_, fun h k hk hkj => ?_⟩
  · rcases le_total k j with hkj | hkj
    · rw [member_dropPair_of_le L hj hN hL hkj, member_dropPair_of_le L' hj hN hL' hkj,
        h k (by omega) (by omega)]
    · rw [member_dropPair_of_ge L hj hN hL hkj hk, member_dropPair_of_ge L' hj hN hL' hkj hk,
        h (k + 2) (by omega) (by omega)]
  · rcases Nat.lt_or_ge k (j + 1) with hk' | hk'
    · rw [← member_dropPair_of_le L hj hN hL (Nat.le_of_lt_succ hk'), h,
        member_dropPair_of_le L' hj hN hL' (Nat.le_of_lt_succ hk')]
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
      rw [← comap_map_shift_member L hL (show j ≤ l by omega),
        ← comap_map_shift_member L' hL' (show j ≤ l by omega),
        ← member_dropPair_of_ge L hj hN hL (by omega) (by omega), h,
        member_dropPair_of_ge L' hj hN hL' (by omega) (by omega)]

/-- Over a field, the member of index `k` has dimension `k`. -/
theorem finrank_member {K : Type} [Field K] (L : Chain K N n) {k : ℕ} (hk : k ≤ n) :
    Module.finrank K (L.member k) = k := by
  have h := L.rankAtStalk_member hk ⟨⊥, Ideal.isPrime_bot⟩
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  simp only [Pi.natCast_apply, Nat.cast_id] at h
  have h' := (L.member k).finrank_quotient_add_finrank
  rw [Module.finrank_pi, card_index] at h'
  omega

/-- Over a field, two different chains agreeing off the member `j + 1` both lie in the
correspondence of a cap: the crossing is the diagonal and the fibre square of the
correspondence. -/
theorem eq_or_mem_of_agree {K : Type} [Field K] {L L' : Chain K N (n + 2)} (hj : j ≤ n)
    (hN : n + 2 ≤ N) (h : ∀ k ≤ n + 2, k ≠ j + 1 → L.member k = L'.member k) :
    L = L' ∨ (L.member (j + 2) = (L.member j).comap (shift K N) ∧
      L'.member (j + 2) = (L'.member j).comap (shift K N)) := by
  by_cases hne : L.member (j + 1) = L'.member (j + 1)
  · exact Or.inl (ext_member fun k hk => (eq_or_ne k (j + 1)).elim (fun e => e ▸ hne) (h k hk))
  right
  have hle : L.member j ≤ L.member (j + 1) ⊓ L'.member (j + 1) :=
    le_inf (L.member_mono j.le_succ) ((h j (by omega) (by omega)).le.trans
      (L'.member_mono j.le_succ))
  have hinf : L.member j = L.member (j + 1) ⊓ L'.member (j + 1) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [L.finrank_member (k := j) (by omega)]
    by_contra hlt
    push Not at hlt
    have h1 := Submodule.eq_of_le_of_finrank_le
      (inf_le_left : L.member (j + 1) ⊓ L'.member (j + 1) ≤ _)
      (by rw [L.finrank_member (k := j + 1) (by omega)]; omega)
    exact hne (Submodule.eq_of_le_of_finrank_le (h1 ▸ inf_le_right)
      (by rw [L.finrank_member (k := j + 1) (by omega),
        L'.finrank_member (k := j + 1) (by omega)]))
  have hz : (L.member (j + 2)).map (shift K N) ≤ L.member j := by
    rw [hinf]
    refine le_inf (L.map_shift_member (by omega)) ?_
    rw [h (j + 2) (by omega) (by omega)]
    exact L'.map_shift_member (by omega)
  refine ⟨(map_shift_member_le_iff L hj hN).1 hz, (map_shift_member_le_iff L' hj hN).1 ?_⟩
  rwa [← h (j + 2) (by omega) (by omega), ← h j (by omega) (by omega)]

end Chain

end CautisKamnitzer
