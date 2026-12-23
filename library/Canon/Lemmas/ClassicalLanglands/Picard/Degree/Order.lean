import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# Orders of sections of line bundles

On an integral scheme sections of an invertible module restrict injectively to non-empty opens,
so every non-zero one has an order at each point. The order does not change on restriction and
is additive in multiplication by functions.

## Main results

* `Scheme.Modules.IsInvertible.orderAt_map`, `Scheme.Modules.IsInvertible.orderAt_smul`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules}

/-- An open with a non-zero section is not empty. -/
theorem nonempty_of_ne_zero {U : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0) : Nonempty U := by
  by_contra h
  exact hs (TopCat.Presheaf.IsSheaf.section_ext L.isSheaf fun p hp ↦ absurd ⟨⟨p, hp⟩⟩ h)

namespace IsInvertible

variable [IsIntegral X]

omit [IsIntegral X] in
/-- A frame near a point inside any given open around it. -/
theorem exists_isTrivializingSection (hL : L.IsInvertible) {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ ∃ t : Γ(L, V), L.IsTrivializingSection t := by
  obtain ⟨V, hxV, t, ht⟩ := hL.exists_isGenerator x
  exact ⟨V ⊓ U, inf_le_right, ⟨hxV, hx⟩, L.res inf_le_left t, ht.res inf_le_left⟩

/-- Restriction of sections of a line bundle to a non-empty open is injective. -/
theorem eq_zero_of_map_eq_zero (hL : L.IsInvertible) {U W : X.Opens} [Nonempty W] (h : W ≤ U)
    {s : Γ(L, U)} (hs : L.presheaf.map (homOfLE h).op s = 0) : s = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext L.isSheaf fun p hp ↦ ?_
  obtain ⟨V, hVU, hpV, t, ht⟩ := hL.exists_isTrivializingSection (U := U) hp
  refine ⟨V, hVU, hpV, ?_⟩
  obtain ⟨a, ha⟩ := (ht V le_rfl).2 (L.presheaf.map (homOfLE hVU).op s)
  dsimp only at ha
  have : Nonempty (W ⊓ V : X.Opens) := by
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter W.2 V.2
      (by simpa [Set.nonempty_coe_sort] using ‹Nonempty W›) ⟨p, hpV⟩
    exact ⟨⟨y, hy⟩⟩
  have h1 := congrArg (L.presheaf.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op) ha
  rw [Scheme.Modules.map_smul, map_map_apply, map_map_apply,
    ← map_map_apply L inf_le_left h, hs, map_zero] at h1
  have h2 : X.presheaf.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op a = 0 :=
    (ht (W ⊓ V) inf_le_right).1 (by simpa using h1)
  rw [map_zero, ← ha, map_injective_of_isIntegral X _ (h2.trans (map_zero _).symm), zero_smul]

/-- A non-zero section of a line bundle stays non-zero on a non-empty open. -/
theorem map_ne_zero (hL : L.IsInvertible) {U W : X.Opens} [Nonempty W] (h : W ≤ U) {s : Γ(L, U)}
    (hs : s ≠ 0) : L.presheaf.map (homOfLE h).op s ≠ 0 := fun h0 ↦
  hs (hL.eq_zero_of_map_eq_zero h h0)

/-- The product of a non-zero function and a non-zero section is not zero. -/
theorem smul_ne_zero (hL : L.IsInvertible) {U : X.Opens} {a : Γ(X, U)} (ha : a ≠ 0) {s : Γ(L, U)}
    (hs : s ≠ 0) : a • s ≠ 0 := fun h ↦ by
  obtain ⟨p, hp⟩ := nonempty_of_ne_zero hs
  obtain ⟨V, hVU, hpV, t, ht⟩ := hL.exists_isTrivializingSection (U := U) hp
  have : Nonempty V := ⟨⟨p, hpV⟩⟩
  obtain ⟨b, hb⟩ := (ht V le_rfl).2 (L.presheaf.map (homOfLE hVU).op s)
  dsimp only at hb
  have h1 := congrArg (L.presheaf.map (homOfLE hVU).op) h
  rw [Scheme.Modules.map_smul, ← hb, map_zero, smul_smul] at h1
  rcases mul_eq_zero.1 ((ht V le_rfl).1 (h1.trans (zero_smul _ _).symm)) with h2 | h2
  · exact ha (map_injective_of_isIntegral X _ (h2.trans (map_zero _).symm))
  · exact hL.map_ne_zero hVU hs (by rw [← hb, h2, zero_smul])

variable [IsLocallyNoetherian X]

/-- A non-zero section has an order at every point. -/
theorem exists_hasOrderAt (hL : L.IsInvertible) {U : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0) (x : X) :
    ∃ n, L.HasOrderAt s x n := by
  obtain ⟨V, -, hxV, t, ht⟩ := hL.exists_isTrivializingSection (U := ⊤) (x := x) trivial
  have := nonempty_of_ne_zero hs
  have : Nonempty (U ⊓ V : X.Opens) := by
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter U.2 V.2
      (by simpa [Set.nonempty_coe_sort] using ‹Nonempty U›) ⟨x, hxV⟩
    exact ⟨⟨y, hy⟩⟩
  obtain ⟨a, ha⟩ := (ht (U ⊓ V) inf_le_right).2 (L.presheaf.map (homOfLE inf_le_left).op s)
  dsimp only at ha
  refine ⟨_, V, t, hxV, ht, U ⊓ V, inf_le_left, inf_le_right, inferInstance, a, ?_, ha.symm, rfl⟩
  rintro rfl
  exact hL.map_ne_zero inf_le_left hs (ha.symm.trans (zero_smul _ _))

/-- The order of a section does not change on restriction to a non-empty open. -/
theorem orderAt_map (hL : L.IsInvertible) {U W : X.Opens} [Nonempty W] (h : W ≤ U) {s : Γ(L, U)}
    (hs : s ≠ 0) (x : X) : L.orderAt (L.presheaf.map (homOfLE h).op s) x = L.orderAt s x := by
  obtain ⟨n, hn⟩ := hL.exists_hasOrderAt (hL.map_ne_zero h hs) x
  rw [orderAt_eq L hn]
  obtain ⟨V, t, hxV, ht, W', hW, hV, hne, a, ha, hsa, hord⟩ := hn
  rw [map_map_apply] at hsa
  exact (orderAt_eq L ⟨V, t, hxV, ht, W', hW.trans h, hV, hne, a, ha, hsa, hord⟩).symm

/-- The order of the multiple of a section by a function is the sum of their orders. -/
theorem orderAt_smul (hL : L.IsInvertible) {U : X.Opens} [Nonempty U] {a : Γ(X, U)} (ha : a ≠ 0)
    {s : Γ(L, U)} (hs : s ≠ 0) (x : X) :
    L.orderAt (a • s) x = ord (X.germToFunctionField U a) x + L.orderAt s x := by
  obtain ⟨n, hn⟩ := hL.exists_hasOrderAt hs x
  rw [orderAt_eq L hn]
  obtain ⟨V, t, hxV, ht, W, hW, hV, hne, b, hb, hsb, hord⟩ := hn
  have ha' : X.presheaf.map (homOfLE hW).op a ≠ 0 := fun h0 ↦
    ha (map_injective_of_isIntegral X _ (h0.trans (map_zero _).symm))
  refine orderAt_eq L ⟨V, t, hxV, ht, W, hW, hV, hne, X.presheaf.map (homOfLE hW).op a * b,
    mul_ne_zero ha' hb, ?_, ?_⟩
  · rw [Scheme.Modules.map_smul, hsb, mul_smul]
  · rw [map_mul, germToFunctionField_map, ord_mul, hord]
    · exact (map_ne_zero_iff _ (germToFunctionField_injective X U)).2 ha
    · exact (map_ne_zero_iff _ (germToFunctionField_injective X W)).2 hb

end IsInvertible

end AlgebraicGeometry.Scheme.Modules
