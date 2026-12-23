import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing

/-!
# Coefficients in a compact family of linear combinations

In the space `A[Sⁿ]` of linear combinations of points of a sphere points are closed. Hence a compact
family of linear combinations with coefficients in a monoid algebra involves only finitely many
elements of the monoid.

## Main results

* `ComplementaryLemmas.LinearSphereRing.isClosed_of_finite`: a set is closed if it meets the combinations
  with given coefficients in a finite set.
* `ComplementaryLemmas.LinearSphereRing.finite_coordinates`: in a compact family only finitely many
  coordinates of the coefficients do not vanish.
-/

open OnePoint OrthogonalSpectrum Topology

noncomputable section

namespace ComplementaryLemmas.LinearSphereRing

open LinearSphere (combination exists_combination_eq)

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] {n : ℕ}

open Classical in
/-- The sum of the coefficients at the points of `V`. -/
def mass (V : Set (OnePoint (Fin n → ℝ))) : (OnePoint (Fin n → ℝ) →₀ A) →+ A :=
  Finsupp.liftAddHom fun w => if w ∈ V then .id A else 0

open Classical in
theorem mass_single (V : Set (OnePoint (Fin n → ℝ))) (w : OnePoint (Fin n → ℝ)) (a : A) :
    mass V (Finsupp.single w a) = if w ∈ V then a else 0 := by
  refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
  split_ifs <;> rfl

open Classical in
theorem mass_combination {V : Set (OnePoint (Fin n → ℝ))} (hV : ∞ ∉ V) {j : ℕ} (a : Fin j → A)
    (x : Fin j → OnePoint (Fin n → ℝ)) :
    mass V (value (combination a x)) = ∑ i, if x i ∈ V then a i else 0 := by
  have h := congrArg (mass V) (Finsupp.single_add_erase ∞ (∑ i, Finsupp.single (x i) (a i)))
  rw [map_add, mass_single, if_neg hV, zero_add, map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => mass_single V _ _)

/-- The points for which a combination with given coefficients is not `f` form an open set. -/
theorem isOpen_combination_ne {j : ℕ} (a : Fin j → A) (f : (reducedLinearization A).X n) :
    IsOpen {x : Fin j → OnePoint (Fin n → ℝ) | combination a x ≠ f} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨z, hz⟩ := not_forall.1 fun h => hx (ext_value h)
  obtain ⟨U, V, hU, hV, hFU, hzV, hUV⟩ := SeparatedNhds.of_finite (s := insert ∞
      (Set.range x ∪ (value f).support) \ {(z : OnePoint (Fin n → ℝ))})
    (((Set.finite_range x).union (value f).support.finite_toSet).insert _).sdiff
    (Set.finite_singleton _) Set.disjoint_sdiff_left
  have hz' : (z : OnePoint (Fin n → ℝ)) ∈ V := hzV rfl
  have hV' {w : OnePoint (Fin n → ℝ)} (hw : w ∈ insert ∞ (Set.range x ∪ (value f).support)) :
      w ∈ V ↔ w = z :=
    ⟨fun h => by_contra fun hwz => hUV.le_bot ⟨hFU ⟨hw, hwz⟩, h⟩, fun h => h ▸ hz'⟩
  have hf : mass V (value f) = value f z := by
    refine (Finsupp.liftAddHom_apply _ _).trans ((Finsupp.sum_congr fun w hw => ?_).trans
      (Finsupp.sum_ite_self_eq' (value f) (z : OnePoint (Fin n → ℝ))))
    simp only [hV' (.inr (.inr hw))]
    split_ifs <;> rfl
  filter_upwards [set_pi_mem_nhds Set.finite_univ (s := fun i => if x i = z then V else U)
    fun i _ => by
      split_ifs with h
      · exact hV.mem_nhds (h ▸ hz')
      · exact hU.mem_nhds (hFU ⟨.inr (.inl ⟨i, rfl⟩), h⟩)] with y hy hyf
  refine hz ?_
  rw [← hf, ← hyf, mass_combination fun h => infty_ne_coe z ((hV' (.inl rfl)).1 h),
    value_combination]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : y i ∈ if x i = z then V else U := hy i trivial
  split_ifs at h ⊢ with hi h'
  · rfl
  · exact (hUV.le_bot ⟨h, h'⟩).elim
  · rfl

/-- A set of combinations is closed if it meets those with given coefficients in a finite set. -/
theorem isClosed_of_finite {D : Set ((reducedLinearization A).X n)}
    (h : ∀ (j : ℕ) (a : Fin j → A), (D ∩ Set.range (combination a)).Finite) : IsClosed D := by
  refine ⟨continuous_Prop.1 (continuous_iSup_dom.2 fun j => continuous_iSup_dom.2 fun a =>
    continuous_coinduced_dom.2 (continuous_Prop.2 ?_))⟩
  convert (h j a).isOpen_biInter fun f _ => isOpen_combination_ne a f using 1
  ext x
  simp only [Set.mem_iInter]
  exact ⟨fun hx f hf (hxf : combination a x = f) => hx (show combination a x ∈ D from hxf ▸ hf.1),
    fun hx hD => hx _ ⟨hD, x, rfl⟩ rfl⟩

/-- In a compact family of linear combinations only finitely many coordinates of the coefficients do
not vanish, if this is so for each element of `A`. -/
theorem finite_coordinates {ι : Type*} (e : ι → A →+ B) (he : ∀ a, {i | e i a ≠ 0}.Finite)
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {p : P → (reducedLinearization A).X n}
    (hp : Continuous p) : {i | ∃ t, ∃ z : Fin n → ℝ, e i (value (p t) z) ≠ 0}.Finite := by
  classical
  by_contra hS
  let s := Set.Infinite.natEmbedding _ hS
  choose t z ht using fun l => (s l).2
  have h1 (j : ℕ) (a : Fin j → A) :
      {l | ∃ x, p (t l) = combination a x}.Finite := by
    refine (((Set.finite_univ (α := Fin j)).biUnion fun i _ => he (a i)).preimage
      (f := fun l => (s l).1) (Subtype.val_injective.comp s.injective).injOn).subset ?_
    rintro l ⟨x, hx⟩
    by_contra hl
    refine ht l ?_
    rw [hx, value_combination, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · exact not_not.1 fun h => hl (Set.mem_biUnion (Set.mem_univ i) h)
    · exact map_zero _
  have h2 (j : ℕ) : IsClosed (p ⁻¹' ((fun l => p (t l)) '' Set.Ici j)) := by
    refine (isClosed_of_finite fun i a => ((h1 i a).image fun l => p (t l)).subset ?_).preimage hp
    rintro _ ⟨⟨l, -, rfl⟩, x, hx⟩
    exact ⟨l, ⟨x, hx.symm⟩, rfl⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j => p ⁻¹' ((fun l => p (t l)) '' Set.Ici j))
    (fun j => Set.preimage_mono (Set.image_mono (Set.Ici_subset_Ici.2 j.le_succ)))
    (fun j => ⟨t j, j, Set.mem_Ici.2 le_rfl, rfl⟩) (h2 0).isCompact h2
  obtain ⟨j, a, y, hy⟩ := exists_combination_eq (p x)
  obtain ⟨b, hb⟩ := (h1 j a).bddAbove
  obtain ⟨l, hl, hl'⟩ := Set.mem_iInter.1 hx (b + 1)
  exact absurd (hb ⟨y, hl'.trans hy.symm⟩) (Nat.not_le.2 hl)

end ComplementaryLemmas.LinearSphereRing
