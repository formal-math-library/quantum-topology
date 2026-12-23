import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.StableClass

/-!
# Stable maps with trivial underlying class

If the underlying stable class of a based `C₂`-map vanishes, then a suspension of the map is
null-homotopic without the action.
-/

open CategoryTheory OnePoint SymmetricSpectrum

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

lemma eq_zero_of_trivialize {a b k : ℤ} (h : a + b = k) {x : Stem false (a, b)}
    (hx : trivialize h x = 0) : x = 0 := by
  have e1 : ((k, 0) : ℤ × ℤ) + (-b, b) = (a, b) := by ext <;> simp [← h]
  have e2 : ((b, -b) : ℤ × ℤ) + (-b, b) = 0 := by ext <;> simp
  have h1 : Stem.comp e1 (trivialize h x) (Stem.mk _ (isStable_move_zpow b)) = x := by
    have h2 : Stem.comp e2 (Stem.mk _ (isStable_move_neg b)) (Stem.mk _ (isStable_move_zpow b)) =
        Stem.one false rfl :=
      Stem.mk_congr (by rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero]; rfl)
    rw [trivialize, Stem.comp_assoc _ _ e2 (add_zero _), h2, Stem.comp_one, Stem.cast_rfl]
  rw [← h1, hx, Stem.zero_comp]

/-- A stable `C₂`-map that is trivial without the action has a representative whose underlying map
is null-homotopic. -/
theorem exists_null_of_forget_eq_zero {g : C2SphereMap}
    (h : (Stem.mk _ (isStable_data g)).forget = 0) : ∃ f : C2SphereMap, f.toStem = g.toStem ∧
      f.map.HomotopicWith (.const _ ∞) fun u => u ∞ = ∞ := by
  obtain ⟨H, hH, h0, h1⟩ := Stem.mk_eq_iff.1 h
  obtain ⟨P, N, hd, hP⟩ := hH.level
  let K : C(unitInterval × SignSphere P.1 P.2, SignSphere N.1 N.2) :=
    ⟨_, continuous_toSphere hH.family hP⟩
  let f : C2SphereMap := ⟨P.1, P.2, N.1, N.2, K.curry 0, rfl, toSphere_flip (hP 0) (by
    rw [h0]
    exact (isStable_data g).equivariant rfl ())⟩
  refine ⟨f, congrArg ((↑) : C2StableMap → C2Stem) (Subtype.ext (Prod.ext ?_ ?_)), ⟨{
    toContinuousMap := K
    map_zero_left := fun _ => rfl
    map_one_left := fun z => ?_
    prop' := fun _ => rfl }⟩⟩
  · exact congrArg Multiplicative.ofAdd
      (Prod.ext (sub_eq_of_eq_add' hd.1) (sub_eq_of_eq_add' hd.2))
  · refine (extend_sphereMap _).symm.trans (Eq.trans ?_ (extend_sphereMap _))
    change (sphereMap (toSphere P.1 P.2 N.1 N.2 (H 0))).extend = _
    rw [sphereMap_toSphere (hP 0), h0]
  · change toSphere P.1 P.2 N.1 N.2 (H 1) z = ∞
    rw [h1]
    induction z using OnePoint.rec <;> rfl

/-- If the underlying stable class of a based `C₂`-map vanishes, then its stable map has a
representative whose underlying map is null-homotopic. -/
theorem exists_null_of_isStableClass {g : C2SphereMap} {k : ℤ} (h : IsStableClass
    (Fin.appendHomeomorph g.p g.q).symm (Fin.appendHomeomorph g.m g.n).symm g.map
      (0 : stableStem k)) : ∃ f : C2SphereMap, f.toStem = g.toStem ∧
      f.map.HomotopicWith (.const _ ∞) fun u => u ∞ = ∞ := by
  obtain ⟨⟨j, h1, h2⟩, -⟩ := isStableClass_iff.1 h
  have hk : ((g.p : ℤ) - g.m) + ((g.q : ℤ) - g.n) = k := by omega
  refine exists_null_of_forget_eq_zero (eq_zero_of_trivialize hk ?_)
  have h3 := toStem_eq_or_eq_neg h (add_sub_cancel _ _).symm hk (isStable_data g).forget
  rw [map_zero] at h3
  exact h3.elim Eq.symm fun h => neg_eq_zero.1 h.symm

end ComplementaryLemmas.EquivariantStems
