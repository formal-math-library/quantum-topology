import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom

/-!
# Graded maps out of a semifree algebra and their defect

Values on the generators of a semifree commutative dg algebra extend to a map of graded algebras.
Its defect is the failure to commute with the differentials. It is a derivation along the
extension, it anticommutes with the differentials and it vanishes in degree `m` as soon as it
does on the generators of degree at most `m`. So values on generators can be corrected one degree
at a time.

## Main results

* `DerivedGeometry.FreeGenerators.defect`: the defect of values on generators;
* `DerivedGeometry.FreeGenerators.defect_mul`: the Leibniz rule;
* `DerivedGeometry.FreeGenerators.defect_eq_zero`: vanishing in a degree;
* `DerivedGeometry.FreeGenerators.exists_values`: correction degree by degree.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.FreeGenerators

variable {k : Type u} [CommRing k] {R S T : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  [Algebra ℚ k] {y : G.Index → S.obj.carrier}
  (hy : ∀ i, y i ∈ S.obj.deg (G.degree i : ℤ))

include hy in
/-- An algebra map applied to an extension extends the images of the values. -/
theorem map_extend (f : S ⟶ T) (r : R.obj.carrier) :
    f.hom.toAlgHom (G.extend y r) = G.extend (fun i => f.hom.toAlgHom (y i)) r := by
  induction r using G.induction_on with
  | hone => rw [G.extend_one, G.extend_one, map_one]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]
  | hgen i a ha =>
    rw [G.extend_gen_mul hy, map_mul, ha,
      G.extend_gen_mul (fun j => f.hom.map_mem (hy j))]

/-- A map out of a semifree algebra is the extension of its values on the generators. -/
theorem extend_eq_hom (f : R ⟶ S) (r : R.obj.carrier) :
    G.extend (fun i => f.hom.toAlgHom (G.gen i)) r = f.hom.toAlgHom r := by
  induction r using G.induction_on with
  | hone => rw [G.extend_one, map_one]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]
  | hgen i a ha => rw [G.extend_gen_mul (fun j => f.hom.map_mem (G.gen_mem j)), ha, map_mul]

/-- The extension of the generators themselves is the identity. -/
theorem extend_gen_eq_self (r : R.obj.carrier) : G.extend G.gen r = r :=
  G.extend_eq_hom (𝟙 R) r

include hy in
/-- An extension with values mapping to those of a map `g` maps to `g`. -/
theorem map_extend_eq (f : S ⟶ T) (g : R ⟶ T)
    (h : ∀ i, f.hom.toAlgHom (y i) = g.hom.toAlgHom (G.gen i)) (r : R.obj.carrier) :
    f.hom.toAlgHom (G.extend y r) = g.hom.toAlgHom r := by
  rw [G.map_extend hy, funext h, G.extend_eq_hom]

include hy in
/-- Extending the values of an extension along a map of semifree algebras composes the two. -/
theorem extend_comp {R' : CommDGAlgCat.{u} k} (G' : FreeGenerators R') (f : R' ⟶ R)
    (r : R'.obj.carrier) :
    G'.extend (fun i => G.extend y (f.hom.toAlgHom (G'.gen i))) r =
      G.extend y (f.hom.toAlgHom r) := by
  have hz : ∀ i, G.extend y (f.hom.toAlgHom (G'.gen i)) ∈ S.obj.deg (G'.degree i : ℤ) :=
    fun i => G.extend_mem_deg hy (f.hom.map_mem (G'.gen_mem i))
  induction r using G'.induction_on with
  | hone => rw [G'.extend_one, map_one, G.extend_one]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]
  | hgen i a ha => rw [G'.extend_gen_mul hz, ha, map_mul, G.extend_mul hy]

variable (y) in
/-- The failure of the extension of values on generators to commute with the differentials. -/
noncomputable def defect : R.obj.carrier →ₗ[k] S.obj.carrier :=
  S.obj.d ∘ₗ G.extend y - G.extend y ∘ₗ R.obj.d

omit [Algebra ℚ k] in
theorem defect_apply (r : R.obj.carrier) :
    G.defect y r = S.obj.d (G.extend y r) - G.extend y (R.obj.d r) := rfl

include hy

theorem defect_gen (i : G.Index) :
    G.defect y (G.gen i) = S.obj.d (y i) - G.extend y (R.obj.d (G.gen i)) := by
  rw [defect_apply, G.extend_gen hy]

theorem defect_mem {m : ℤ} {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) :
    G.defect y r ∈ S.obj.deg (m - 1) :=
  sub_mem (S.obj.d_mem (G.extend_mem_deg hy hr)) (G.extend_mem_deg hy (R.obj.d_mem hr))

/-- The defect is a derivation along the extension. -/
theorem defect_mul {m : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg m) (b : R.obj.carrier) :
    G.defect y (a * b) = G.defect y a * G.extend y b +
      (m.negOnePow : ℤ) • (G.extend y a * G.defect y b) := by
  simp only [defect_apply, G.extend_mul hy, R.obj.d_mul b ha, map_add, map_zsmul,
    S.obj.d_mul _ (G.extend_mem_deg hy ha), sub_mul, mul_sub, smul_sub]
  abel

omit hy [Algebra ℚ k] in
/-- The defect anticommutes with the differentials. -/
theorem d_defect (r : R.obj.carrier) :
    S.obj.d (G.defect y r) = -G.defect y (R.obj.d r) := by
  simp [defect_apply, R.obj.d_d, S.obj.d_d]

/-- The defect vanishes in degree `m` if it does on the generators of degree at most `m`. -/
theorem defect_eq_zero {m : ℤ} (h : ∀ i, (G.degree i : ℤ) ≤ m → G.defect y (G.gen i) = 0)
    {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) : G.defect y r = 0 := by
  rw [defect_apply, sub_eq_zero]
  refine (G.extend_d hy (fun i hi => ?_) hr).symm
  exact sub_eq_zero.1 ((G.defect_gen hy i).symm.trans (h i hi))

/-- An extension commutes with the differentials in the degrees in which it does on the
generators. -/
theorem d_extend {m : ℤ} (h : ∀ i, (G.degree i : ℤ) ≤ m → G.defect y (G.gen i) = 0)
    {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) :
    S.obj.d (G.extend y r) = G.extend y (R.obj.d r) :=
  sub_eq_zero.1 (G.defect_eq_zero hy h hr)

omit hy in
/-- **Correction degree by degree.** Suppose that admissible values exist, and that admissible
values whose defect is admissible below the degree of a generator can be changed at this
generator to make its defect admissible. Then there are admissible values whose defect is
admissible on all generators of degree less than `N`. -/
theorem exists_values (N : ℕ) (allowed good : G.Index → Set S.obj.carrier)
    (hmem : ∀ i, ∀ x ∈ allowed i, x ∈ S.obj.deg (G.degree i : ℤ))
    (hne : ∀ i, (allowed i).Nonempty)
    (step : ∀ y : G.Index → S.obj.carrier, (∀ l, y l ∈ allowed l) → ∀ i, G.degree i < N →
      (∀ l, G.degree l < G.degree i → G.defect y (G.gen l) ∈ good l) →
        ∃ v ∈ allowed i, S.obj.d v - G.extend y (R.obj.d (G.gen i)) ∈ good i) :
    ∃ y : G.Index → S.obj.carrier, (∀ l, y l ∈ allowed l) ∧
      ∀ l, G.degree l < N → G.defect y (G.gen l) ∈ good l := by
  induction N with
  | zero =>
    exact ⟨fun i => (hne i).some, fun i => (hne i).some_mem, fun i hi => absurd hi (by omega)⟩
  | succ N ih =>
    obtain ⟨y, hy, hgood⟩ := ih fun y hy i hi => step y hy i (by omega)
    choose v hv hvd using fun i (hi : G.degree i = N) =>
      step y hy i (by omega) fun l hl => hgood l (by omega)
    let y' : G.Index → S.obj.carrier := fun i => if h : G.degree i = N then v i h else y i
    have hy' : ∀ i, y' i ∈ allowed i := fun i => by
      by_cases h : G.degree i = N
      · simpa [y', h] using hv i h
      · simpa [y', h] using hy i
    refine ⟨y', hy', fun l hl => ?_⟩
    have hd : G.extend y' (R.obj.d (G.gen l)) = G.extend y (R.obj.d (G.gen l)) :=
      G.extend_congr (fun i => hmem i _ (hy' i)) (fun i => hmem i _ (hy i))
        (fun i hi => dif_neg (by omega)) (R.obj.d_mem (G.gen_mem l))
    rw [G.defect_gen (fun i => hmem i _ (hy' i)), hd]
    by_cases h : G.degree l = N
    · simpa [y', h] using hvd l h
    · simpa [y', h, G.defect_gen (fun i => hmem i _ (hy i))] using hgood l (by omega)

end DerivedGeometry.FreeGenerators
