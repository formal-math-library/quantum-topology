import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Canon.Lemmas.CharacterVariety.GLOneRepresentations

/-!
# Representations in a finite group of matrices

When there are only finitely many representations `Γ → G`, as for a finite `G` and a finitely
generated `Γ`, every function on them is a polynomial in the matrix entries.  So the invariant
functions are those that are constant on conjugacy classes, and the points of the character variety
are the conjugacy classes of representations.  For a finite `G` the representation scheme has only
reduced points, so every representation is scheme smooth.
-/

open Matrix.GeneralLinearGroup

namespace ComplementaryLemmas.FiniteMatrixGroup

universe u

/-- In a local ring an element that satisfies an equation with distinct roots in a field beneath is
one of the roots. -/
theorem exists_eq_algebraMap_of_prod_eq_zero {k L : Type*} [Field k] [CommRing L] [IsLocalRing L]
    [Algebra k L] {x : L} {s : Finset k} (h : ∏ c ∈ s, (x - algebraMap k L c) = 0) :
    ∃ c ∈ s, x = algebraMap k L c := by
  classical
  by_cases hu : ∀ c ∈ s, IsUnit (x - algebraMap k L c)
  · exact absurd (h ▸ (s.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one hu))
      not_isUnit_zero
  · push Not at hu
    obtain ⟨c, hc, hx⟩ := hu
    refine ⟨c, hc, sub_eq_zero.1 ?_⟩
    rw [← Finset.mul_prod_erase s _ hc] at h
    refine (IsUnit.mul_left_eq_zero ((s.erase c).prod_induction _ IsUnit (fun _ _ => IsUnit.mul)
      isUnit_one fun d hd => ?_)).1 h
    by_contra hd'
    have hcd : IsUnit (algebraMap k L (d - c)) :=
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hd))).map _
    have h1 := IsLocalRing.nonunits_add (mem_nonunits_iff.2 hx)
      (mem_nonunits_iff.2 (fun h => hd' (by simpa using h.neg)) :
        -(x - algebraMap k L d) ∈ nonunits L)
    refine h1 ?_
    convert hcd using 1
    rw [map_sub]
    ring

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] {Γ : Type u} [Group Γ]
  {G : Subgroup (GL n k)}

open MvPolynomial in
/-- For a finite group `G`, the coordinates of `R(Γ, G)` become constant in every local ring. -/
theorem exists_eq_algebraMap_of_finite [Finite G] {L : Type*} [CommRing L] [IsLocalRing L]
    [Algebra k L] (f : RepresentationAlgebra Γ G →ₐ[k] L) (p : RepresentationAlgebra Γ G) :
    ∃ c : k, f p = algebraMap k L c := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨c, f.commutes c⟩
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨d, hd⟩ := hq
    exact ⟨c + d, by rw [map_add, map_add, hc, hd, map_add]⟩
  | mul_X p x hp =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨γ, i, j⟩ := x
    have hx : ∏ d ∈ Finset.univ.image (fun g : G => ((g : GL n k) : Matrix n n k) i j),
        (f (Ideal.Quotient.mk _ (X (γ, i, j))) - algebraMap k L d) = 0 := by
      have h : Ideal.Quotient.mk (repRelations Γ G) (rename (fun ij : n × n => (γ, ij.1, ij.2))
          (∏ d ∈ Finset.univ.image (fun g : G => ((g : GL n k) : Matrix n n k) i j),
            (X (i, j) - C d))) = 0 := by
        refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨γ, _, ?_, rfl⟩))
        rw [mem_vanishingIdeal_iff]
        rintro _ ⟨g, hg, rfl⟩
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨g, hg⟩)) (by simp)
      have h' := congrArg f h
      rw [map_zero, map_prod, map_prod, map_prod] at h'
      refine Eq.trans (Finset.prod_congr rfl fun d _ => ?_) h'
      rw [map_sub, map_sub, map_sub, rename_X, rename_C]
      exact congrArg _ (f.commutes d).symm
    obtain ⟨d, -, hd⟩ := exists_eq_algebraMap_of_prod_eq_zero hx
    exact ⟨c * d, by rw [map_mul, map_mul, hc, hd, map_mul]⟩

/-- A localization at a prime of an algebra over a field `k` is a field when it has no elements
except the constants. -/
theorem isField_of_forall_exists {k R L : Type*} [Field k] [CommRing R] [Algebra k R] (P : Ideal R)
    [P.IsPrime] [CommRing L] [Algebra R L] [Algebra k L] [IsScalarTower k R L]
    [IsLocalization.AtPrime L P] (key : ∀ p : R, ∃ c : k, algebraMap R L p = algebraMap k L c) :
    IsField L := by
  have := IsLocalization.AtPrime.isLocalRing L P
  have hs : Function.Surjective (algebraMap k L) := fun y => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj P.primeCompl y
    obtain ⟨c, hc⟩ := key a
    obtain ⟨d, hd⟩ := key s
    have hu : IsUnit (algebraMap k L d) := hd ▸ IsLocalization.map_units L s
    have hd0 : d ≠ 0 := fun h0 => not_isUnit_zero (by rw [h0, map_zero] at hu; exact hu)
    refine ⟨c * d⁻¹, hu.mul_right_cancel ?_⟩
    rw [← map_mul, inv_mul_cancel_right₀ hd0, ← hc, ← hd]
    exact h.symm
  let e := RingEquiv.ofBijective (algebraMap k L) ⟨(algebraMap k L).injective, hs⟩
  exact e.symm.toMulEquiv.isField (Field.toIsField k)

/-! ### Scheme smoothness -/

/-- **Every representation in a finite group of matrices is scheme smooth**: the representation
scheme has only reduced points. -/
theorem isSchemeSmoothRep {n k Γ : Type u} [Fintype n] [DecidableEq n] [Field k] [Group Γ]
    {G : Subgroup (GL n k)} [Finite G] (ρ : Γ →* G) : IsSchemeSmoothRep ρ :=
  have := RingHom.ker_isPrime (repPoint ρ)
  isRegularLocalRing_of_isField (isField_of_forall_exists (k := k) (RingHom.ker (repPoint ρ))
    fun p => exists_eq_algebraMap_of_finite (Algebra.algHom k _ _) p)

/-! ### The points of the character variety -/

/-- Some function in the coordinate ring is `1` at `ρ` and `0` at `σ`. -/
private theorem exists_separating {ρ σ : Γ →* G} (h : ρ ≠ σ) :
    ∃ f ∈ repCoordinateRing Γ G, f ρ = 1 ∧ f σ = 0 := by
  obtain ⟨γ, i, j, hne⟩ : ∃ γ i j, repCoord γ i j ρ ≠ repCoord γ i j σ := by
    by_contra! hall
    exact h (MonoidHom.ext fun γ => Subtype.ext (Units.ext (Matrix.ext fun i j => hall γ i j)))
  have hc : repCoord γ i j ∈ repCoordinateRing Γ G := Algebra.subset_adjoin ⟨(γ, i, j), rfl⟩
  refine ⟨(repCoord γ i j ρ - repCoord γ i j σ)⁻¹ •
    (repCoord γ i j - algebraMap k _ (repCoord γ i j σ)),
    Subalgebra.smul_mem _ (sub_mem hc (Subalgebra.algebraMap_mem _ _)) _, ?_, ?_⟩
  · exact inv_mul_cancel₀ (sub_ne_zero.2 hne)
  · show _ * (repCoord γ i j σ - repCoord γ i j σ) = 0
    rw [sub_self, mul_zero]

variable [Finite (Γ →* G)]

/-- **With finitely many representations every function on them is in the coordinate ring.** -/
theorem mem_repCoordinateRing (f : (Γ →* G) → k) : f ∈ repCoordinateRing Γ G := by
  classical
  have := Fintype.ofFinite (Γ →* G)
  have hd : ∀ ρ : Γ →* G, Pi.single ρ 1 ∈ repCoordinateRing Γ G := fun ρ => by
    choose! F hF h1 h0 using fun σ (h : ρ ≠ σ) => exists_separating h
    have e : (Pi.single ρ 1 : (Γ →* G) → k) = ∏ σ ∈ Finset.univ.erase ρ, F σ := by
      funext τ
      rw [Finset.prod_apply]
      by_cases hτ : τ = ρ
      · subst hτ
        rw [Pi.single_eq_same]
        exact (Finset.prod_eq_one fun σ hσ => h1 σ (Finset.ne_of_mem_erase hσ).symm).symm
      · rw [Pi.single_eq_of_ne hτ]
        exact (Finset.prod_eq_zero (f := fun σ => F σ τ)
          (Finset.mem_erase.2 ⟨hτ, Finset.mem_univ τ⟩) (h0 τ (Ne.symm hτ))).symm
    rw [e]
    exact prod_mem fun σ hσ => hF σ (Finset.ne_of_mem_erase hσ).symm
  have e : f = ∑ ρ, f ρ • (Pi.single ρ 1 : (Γ →* G) → k) := by
    funext τ
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact sum_mem fun ρ _ => Subalgebra.smul_mem _ (hd ρ) _

/-- The conjugates of a representation, as a function on the representations. -/
private theorem exists_indicator (ρ : Γ →* G) : ∃ e ∈ characterRing Γ G,
    ∀ σ, (e σ = 1 ∧ ∃ g : G, repConj g ρ = σ) ∨ (e σ = 0 ∧ ¬ ∃ g : G, repConj g ρ = σ) := by
  classical
  refine ⟨fun σ => if ∃ g : G, repConj g ρ = σ then 1 else 0,
    ⟨mem_repCoordinateRing _, fun g σ => if_congr ⟨?_, ?_⟩ rfl rfl⟩, fun σ => ?_⟩
  · rintro ⟨x, hx⟩
    refine ⟨g⁻¹ * x, MonoidHom.ext fun γ => ?_⟩
    have := DFunLike.congr_fun hx γ
    simp only [repConj_apply] at this ⊢
    rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc g⁻¹, mul_assoc g⁻¹, this]
    group
  · rintro ⟨x, rfl⟩
    refine ⟨g * x, MonoidHom.ext fun γ => ?_⟩
    simp only [repConj_apply]
    group
  · by_cases h : ∃ g : G, repConj g ρ = σ
    · exact .inl ⟨if_pos h, h⟩
    · exact .inr ⟨if_neg h, h⟩

/-- **With finitely many representations, two of them have the same class exactly when they are
conjugate.** -/
theorem ofRep_eq_ofRep_iff (ρ σ : Γ →* G) :
    characterVariety.ofRep ρ = characterVariety.ofRep σ ↔ ∃ g : G, repConj g ρ = σ := by
  rw [characterVariety.mk_eq_mk_iff]
  constructor
  · intro h
    obtain ⟨e, he, h'⟩ := exists_indicator ρ
    have h1 : e ρ = 1 := (h' ρ).elim (·.1) fun h => absurd ⟨1, MonoidHom.ext fun γ => by simp⟩ h.2
    exact (h' σ).elim (·.2) fun h0 =>
      absurd ((h e he).symm.trans h1) (by rw [h0.1]; exact zero_ne_one)
  · rintro ⟨g, rfl⟩ f hf
    exact (hf.2 g ρ).symm

/-- **With finitely many representations every point of the character variety is the class of
one.** -/
theorem ofRep_surjective : Function.Surjective
    (characterVariety.ofRep : (Γ →* G) → characterVariety Γ G) := by
  classical
  intro m
  have := Fintype.ofFinite (Γ →* G)
  by_contra! hne
  have hf : ∀ ρ : Γ →* G, ∃ f ∈ m.asIdeal, f.1 ρ = 1 := fun ρ => by
    have h : ¬ m.asIdeal ≤ (characterVariety.ofRep ρ).asIdeal := fun h =>
      hne ρ (MaximalSpectrum.ext
        (m.isMaximal.eq_of_le (characterVariety.ofRep ρ).isMaximal.ne_top h).symm)
    obtain ⟨f, hf, hρ⟩ := SetLike.not_le_iff_exists.1 h
    have h0 : f.1 ρ ≠ 0 := hρ
    exact ⟨(f.1 ρ)⁻¹ • f, Submodule.smul_of_tower_mem _ _ hf, inv_mul_cancel₀ h0⟩
  choose F hF h1 using hf
  have hz : ∏ ρ, (1 - F ρ) = 0 := Subtype.ext (funext fun ρ => by
    have e : ((∏ σ, (1 - F σ) : characterRing Γ G) : (Γ →* G) → k) ρ = ∏ σ, (1 - (F σ).1 ρ) := by
      rw [SubmonoidClass.coe_finsetProd, Finset.prod_apply]
      rfl
    rw [e]
    exact Finset.prod_eq_zero (Finset.mem_univ ρ) (by rw [h1, sub_self]))
  have hp := m.isMaximal.isPrime
  obtain ⟨ρ, -, hρ⟩ := (Ideal.IsPrime.prod_mem_iff (p := m.asIdeal) (s := Finset.univ)).1
    (hz ▸ m.asIdeal.zero_mem)
  exact hp.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem hρ (hF ρ)))

end ComplementaryLemmas.FiniteMatrixGroup
