/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass

/-!
# The image of a decorated curve exists and is unique

A homeomorphism of the punctured torus carries a curve to a curve that is only continuous, so
`BorderedFloer.DecoratedCurve.IsImage` takes for the image any pulled tight position of that curve.
There is one exactly for the curves that are not null-homotopic, and any two are isomorphic: they
are regularly homotopic, one of them possibly reversed, with conjugate local systems.

## Main results

* `BorderedFloer.DecoratedCurve.exists_isImage_iff`: the image exists.
* `BorderedFloer.DecoratedCurve.IsImage.isImage_iff_isIsomorphic`: the image is unique.
* `BorderedFloer.DecoratedCurve.isImage_iff_isIsomorphic_comp`: it is the curve `K ∘ γ` where that
  is immersed and pulled tight.
-/

noncomputable section

namespace BorderedFloer

open PuncturedTorus CurvePosition CurveUniqueness

variable {K : ℝ × ℝ → ℝ × ℝ} {γ γ' : ℝ → ℝ × ℝ}

/-! ### Lifts of homeomorphisms of the punctured torus -/

/-- The inverse of a lift of a homeomorphism of the punctured torus is one. -/
theorem IsTorusLift.exists_inverse (hK : IsTorusLift K) :
    ∃ K', IsTorusLift K' ∧ (∀ x, K' (K x) = x) ∧ ∀ x, K (K' x) = x := by
  obtain ⟨h, A, p, hp, hA⟩ := hK
  let e := h.homeomorph K
  refine ⟨e.symm, ⟨e.symm.isHomeomorph, A.symm, A.symm (-p), ?_, fun x q => ?_⟩,
    e.symm_apply_apply, e.apply_symm_apply⟩
  · refine e.symm_apply_eq.2 ?_
    have h0 := hA 0 (A.symm (-p))
    rw [zero_add, A.apply_symm_apply, hp, latticePoint_neg, add_neg_cancel] at h0
    exact h0.symm
  · refine e.symm_apply_eq.2 ?_
    have h0 := hA (e.symm x) (A.symm q)
    rw [A.apply_symm_apply] at h0
    exact (h0.trans (congrArg (· + latticePoint q) (e.apply_symm_apply x))).symm

/-- A lift of a homeomorphism of the punctured torus carries only lattice points to the lattice. -/
theorem IsTorusLift.ne_latticePoint (hK : IsTorusLift K) {x : ℝ × ℝ}
    (hx : ∀ q, x ≠ latticePoint q) (q : ℤ × ℤ) : K x ≠ latticePoint q := fun h => by
  obtain ⟨K', ⟨-, A, p, hp, hA⟩, h1, -⟩ := hK.exists_inverse
  refine hx (p + A q) ?_
  rw [← h1 x, h, latticePoint_add, ← hp, ← hA, zero_add]

/-- A homeomorphism of the punctured torus carries closed curves to closed curves. -/
theorem IsTorusLift.isClosedCurve_comp (hK : IsTorusLift K) (h : IsClosedCurve γ) :
    IsClosedCurve fun t => K (γ t) := by
  obtain ⟨q, hq⟩ := h.2.1
  obtain ⟨hc, A, -, -, hA⟩ := id hK
  exact ⟨hc.continuous.comp h.1, ⟨A q, fun t => by simp only [hq, hA]⟩,
    fun t => hK.ne_latticePoint (h.2.2 t)⟩

/-- A homeomorphism of the punctured torus carries freely homotopic curves to freely homotopic
curves. -/
theorem IsTorusLift.isFreelyHomotopic_comp (hK : IsTorusLift K) (h : IsFreelyHomotopic γ γ') :
    IsFreelyHomotopic (fun t => K (γ t)) fun t => K (γ' t) := by
  obtain ⟨F, p, hF, hcl, h0, h1⟩ := h
  obtain ⟨hc, A, -, -, hA⟩ := id hK
  refine ⟨fun u t => K (F u t), A p, hc.continuous.comp hF, fun u hu => ⟨?_, fun t =>
    hK.ne_latticePoint ((hcl u hu).2 t)⟩, funext fun t => by simp only [h0],
    fun t => by simp only [h1, hA]⟩
  obtain ⟨q, hq⟩ := (hcl u hu).1
  exact ⟨A q, fun t => by simp only [hq, hA]⟩

namespace DecoratedCurve

variable {c c' c'' : DecoratedCurve}

/-- **The image of a decorated curve exists** exactly when its curve is not null-homotopic. -/
theorem exists_isImage_iff (hK : IsTorusLift K) :
    (∃ c', c.IsImage K c') ↔ ∀ x : ℝ × ℝ, ¬ IsFreelyHomotopic c.curve fun _ => x := by
  refine ⟨?_, fun hc => ?_⟩
  · rintro ⟨c', ht, -, e, h⟩ x hx
    have hx := hK.isFreelyHomotopic_comp hx
    obtain ⟨h, -⟩ | ⟨h, -⟩ := h
    · exact ht.1 _ (isFreelyHomotopic_trans (isFreelyHomotopic_symm h) hx)
    · refine ht.1 (K x) ?_
      simpa using isFreelyHomotopic_reverse (isFreelyHomotopic_trans (isFreelyHomotopic_symm h) hx)
  · obtain ⟨δ₀, hδ₀, h₀⟩ :=
      exists_isImmersedCurve_isFreelyHomotopic (hK.isClosedCurve_comp c.isImmersed.1)
    obtain ⟨δ, hδ, h, hmin⟩ := exists_isPulledTight hδ₀
    have h := isFreelyHomotopic_trans h₀ h
    refine ⟨⟨δ, c.rank, c.monodromy, c.rank_pos, hδ⟩, ⟨fun x hx => ?_, hmin⟩, hK,
      LinearEquiv.refl _ _, Or.inl ⟨h, fun _ => rfl⟩⟩
    obtain ⟨K', hK', h1, -⟩ := hK.exists_inverse
    have hx := hK'.isFreelyHomotopic_comp (isFreelyHomotopic_trans h hx)
    simp only [h1] at hx
    exact hc _ hx

/-- A linear map that carries one automorphism to another carries the inverse to the inverse. -/
theorem map_inv_mulVec {n m : ℕ} {A : GL (Fin n) (ZMod 2)} {B : GL (Fin m) (ZMod 2)}
    {e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)}
    (h : ∀ v, e (A.1.mulVec v) = B.1.mulVec (e v)) (v : Fin n → ZMod 2) :
    e ((A⁻¹).1.mulVec v) = (B⁻¹).1.mulVec (e v) := by
  have h := congrArg (B⁻¹).1.mulVec (h ((A⁻¹).1.mulVec v))
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
    mul_inv_cancel, inv_mul_cancel, Units.val_one, Units.val_one, Matrix.one_mulVec,
    Matrix.one_mulVec, eq_comm] at h

/-- **The image of a decorated curve is unique**: the images are the pulled tight curves isomorphic
to one of them. -/
theorem IsImage.isImage_iff_isIsomorphic (h : c.IsImage K c') :
    c.IsImage K c'' ↔ c''.IsPulledTight ∧ c'.IsIsomorphic c'' := by
  obtain ⟨ht, hK, e, h⟩ := h
  constructor
  · rintro ⟨ht', -, e', h'⟩
    have ht'' : (⟨fun t => c''.curve (-t), c''.rank, c''.monodromy, c''.rank_pos,
      isImmersedCurve_reverse c''.isImmersed⟩ : DecoratedCurve).IsPulledTight :=
      isPulledTight_reverse ht' rfl
    refine ⟨ht', e.symm.trans e', ?_⟩
    have key : ∀ {A : GL (Fin c.rank) (ZMod 2)} {B : GL (Fin c'.rank) (ZMod 2)}
        {B' : GL (Fin c''.rank) (ZMod 2)}, (∀ v, e (A.1.mulVec v) = B.1.mulVec (e v)) →
        (∀ v, e' (A.1.mulVec v) = B'.1.mulVec (e' v)) → ∀ v,
          e.symm.trans e' (B.1.mulVec v) = B'.1.mulVec (e.symm.trans e' v) := fun h h' v => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← h', ← e.symm_apply_apply
        (Matrix.mulVec _ (e.symm v)), h, e.apply_symm_apply]
    obtain ⟨h, hv⟩ | ⟨h, hv⟩ := h <;> obtain ⟨h', hv'⟩ | ⟨h', hv'⟩ := h' <;>
      have h' := isFreelyHomotopic_trans (isFreelyHomotopic_symm h) h'
    · exact Or.inl ⟨isRegularlyHomotopic_of_isPulledTight ht ht' h', key hv hv'⟩
    · exact Or.inr ⟨isRegularlyHomotopic_of_isPulledTight ht ht'' h', key hv hv'⟩
    · refine Or.inr ⟨isRegularlyHomotopic_of_isPulledTight ht ht'' ?_, ?_⟩
      · simpa using isFreelyHomotopic_reverse h'
      · simpa using key (map_inv_mulVec hv) (map_inv_mulVec hv')
    · refine Or.inl ⟨isRegularlyHomotopic_of_isPulledTight ht ht' ?_, ?_⟩
      · simpa using isFreelyHomotopic_reverse h'
      · simpa using key (map_inv_mulVec hv) (map_inv_mulVec hv')
  · rintro ⟨ht', e', h'⟩
    refine ⟨ht', hK, e.trans e', ?_⟩
    have key : ∀ {A : GL (Fin c.rank) (ZMod 2)} {B : GL (Fin c'.rank) (ZMod 2)}
        {B' : GL (Fin c''.rank) (ZMod 2)}, (∀ v, e (A.1.mulVec v) = B.1.mulVec (e v)) →
        (∀ v, e' (B.1.mulVec v) = B'.1.mulVec (e' v)) → ∀ v,
          e.trans e' (A.1.mulVec v) = B'.1.mulVec (e.trans e' v) := fun h h' v => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h, h']
    obtain ⟨h, hv⟩ | ⟨h, hv⟩ := h <;> obtain ⟨h', hv'⟩ | ⟨h', hv'⟩ := h' <;>
      have h' := isFreelyHomotopic_of_isRegularlyHomotopic h'
    · exact Or.inl ⟨isFreelyHomotopic_trans h h', key hv hv'⟩
    · exact Or.inr ⟨isFreelyHomotopic_trans h h', key hv hv'⟩
    · exact Or.inr ⟨isFreelyHomotopic_trans h (isFreelyHomotopic_reverse h'),
        key hv (map_inv_mulVec hv')⟩
    · refine Or.inl ⟨isFreelyHomotopic_trans h ?_, ?_⟩
      · simpa using isFreelyHomotopic_reverse h'
      · simpa using key hv (map_inv_mulVec hv')

/-- Where the homeomorphism carries the curve to one that is immersed and pulled tight, that curve
with the same local system is the image. -/
theorem isImage_iff_isIsomorphic_comp (hK : IsTorusLift K)
    (hi : IsImmersedCurve fun t => K (c.curve t))
    (ht : (⟨_, c.rank, c.monodromy, c.rank_pos, hi⟩ : DecoratedCurve).IsPulledTight) :
    c.IsImage K c' ↔ c'.IsPulledTight ∧
      (⟨_, c.rank, c.monodromy, c.rank_pos, hi⟩ : DecoratedCurve).IsIsomorphic c' :=
  IsImage.isImage_iff_isIsomorphic
    ⟨ht, hK, LinearEquiv.refl _ _, Or.inl ⟨isFreelyHomotopic_refl hi.1, fun _ => rfl⟩⟩

end DecoratedCurve

end BorderedFloer
