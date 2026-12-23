import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RankOneArrows

/-!
# Arrows from a module of rank one to complexes bounded above

## Main result

* `DifferentialFrame.eq_zero_of_isLE_of_lt`: the arrows vanish above the sum of the bound and the
  number of coordinates.
-/

universe w u

open CategoryTheory DerivedCategory

/-- **Arrows from a module of rank one** over the functions to a complex in degrees at most `m`
vanish in degrees greater than `m + n`, where `n` is the number of coordinates. -/
theorem DifferentialFrame.eq_zero_of_isLE_of_lt {R D : Type u} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) {E : ModuleCat.{u} D} {g : E}
    (hg : ∀ x : E, ∃! r : R, Φ.coeff r • g = x) {a : Fin n → R}
    (ha : ∀ i, Φ.op i • g = Φ.coeff (a i) • g) [HasDerivedCategory.{w} (ModuleCat.{u} D)]
    {L : DerivedCategory (ModuleCat.{u} D)} {m j : ℤ} (hL : L.IsLE m) (hj : m + n < j)
    (φ : (singleFunctor (ModuleCat.{u} D) 0).obj E ⟶ L⟦j⟧) : φ = 0 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := L.exists_iso_Q_obj_of_isLE m
  have h := (Φ.forall_eq_zero_iff_total hg ha K j).2 fun b hb _ => ?_
  · exact (cancel_mono ((shiftFunctor _ j).map e.hom)).1 ((h _).trans Limits.zero_comp.symm)
  · have hb (t) : b t = 0 := by
      obtain ⟨x, hx⟩ := hb t
      have := t.card_le_univ.trans_eq (Fintype.card_fin n)
      have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE m (j - t.card) (by omega))
      rw [← hx, Subsingleton.elim x 0, map_zero]
    exact ⟨0, fun t => zero_mem _, fun t => (congrFun (map_zero _) t).trans (hb t).symm⟩
