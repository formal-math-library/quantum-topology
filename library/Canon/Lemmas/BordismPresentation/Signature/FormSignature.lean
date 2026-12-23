/-
The signature of a symmetric form on a subspace which contains its orthogonal, and of a form
pulled back along a surjection.
-/
import Canon.Lemmas.LinearAlgebra.LagrangianSignature

/-!
# Signatures of restricted and pulled-back forms

A nondegenerate symmetric form and its restriction to a subspace containing its own orthogonal
have the same signature, and so have a form and its pull-back along a surjective linear map.
These are the two facts of linear algebra behind cutting and pasting of intersection forms.

## Main results

* `BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_restrict_eq`.
* `BordismPresentation.SignatureLayer.sigPos_eq_of_surjective`.
-/

open Module QuadraticMap QuadraticForm

namespace BordismPresentation.SignatureLayer

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]

/-- A form and its pull-back along a surjective linear map have the same number of positive
squares. -/
theorem sigPos_eq_of_surjective {A C : Type*} [AddCommGroup A] [Module 𝕜 A] [Module.Finite 𝕜 A]
    [AddCommGroup C] [Module 𝕜 C] [Module.Finite 𝕜 C] {Q : QuadraticForm 𝕜 A}
    {Q' : QuadraticForm 𝕜 C} {r : A →ₗ[𝕜] C} (hr : Function.Surjective r)
    (h : ∀ x, Q' (r x) = Q x) : sigPos Q = sigPos Q' := by
  obtain ⟨s, hs⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hr)
  have hs' : ∀ y, r (s y) = y := fun y => LinearMap.congr_fun hs y
  refine le_antisymm ?_ ?_
  · obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have hinj : Function.Injective (r.domRestrict V) :=
      (injective_iff_map_eq_zero _).2 fun x hx => by
        by_contra hne
        have h' : 0 < Q x := hpos x hne
        rw [← h, show r x = 0 from hx] at h'
        simp at h'
    rw [← hV, ← LinearMap.finrank_range_of_inj hinj]
    refine le_sigPos_of_posDef _ fun y hy => ?_
    obtain ⟨x, hx⟩ := y.2
    have hne : x ≠ 0 := fun h0 => hy (Subtype.ext (by rw [← hx, h0, map_zero]; rfl))
    show 0 < Q' y
    rw [← hx]
    exact (h x).symm ▸ hpos x hne
  · obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q'
    have hinj : Function.Injective (s.domRestrict V) := fun x y hxy => by
      have := congrArg r hxy
      rwa [show r (s.domRestrict V x) = x from hs' _, show r (s.domRestrict V y) = y from hs' _,
        Subtype.coe_inj] at this
    rw [← hV, ← LinearMap.finrank_range_of_inj hinj]
    refine le_sigPos_of_posDef _ fun y hy => ?_
    obtain ⟨x, hx⟩ := y.2
    have hne : x ≠ 0 := fun h0 => hy (Subtype.ext (by rw [← hx, h0, map_zero]; rfl))
    show 0 < Q y
    rw [← hx, ← h, show r (s.domRestrict V x) = x from hs' _]
    exact hpos x hne

/-- A form and its pull-back along a surjective linear map have the same signature. -/
theorem sigPos_sub_sigNeg_eq_of_surjective {A C : Type*} [AddCommGroup A] [Module 𝕜 A]
    [Module.Finite 𝕜 A] [AddCommGroup C] [Module 𝕜 C] [Module.Finite 𝕜 C]
    {Q : QuadraticForm 𝕜 A} {Q' : QuadraticForm 𝕜 C} {r : A →ₗ[𝕜] C}
    (hr : Function.Surjective r) (h : ∀ x, Q' (r x) = Q x) :
    (sigPos Q : ℤ) - sigNeg Q = sigPos Q' - sigNeg Q' := by
  rw [← sigPos_neg, ← sigPos_neg, sigPos_eq_of_surjective hr h,
    sigPos_eq_of_surjective (Q := -Q) (Q' := -Q') hr fun x => by simp [h x]]

variable [IsStrictOrderedRing 𝕜] {H : Type*} [AddCommGroup H] [Module 𝕜 H] [FiniteDimensional 𝕜 H]

/-- **A subspace which contains its orthogonal carries the whole signature.** -/
theorem sigPos_sub_sigNeg_restrict_eq (B : LinearMap.BilinForm 𝕜 H) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (A : Submodule 𝕜 H) (hA : B.orthogonal A ≤ A) :
    (sigPos (B.toQuadraticMap.restrict A) : ℤ) - sigNeg (B.toQuadraticMap.restrict A) =
      sigPos B.toQuadraticMap - sigNeg B.toQuadraticMap := by
  -- on `H × H` with the form `B ⊕ -B` the diagonal is Lagrangian
  let B' : LinearMap.BilinForm 𝕜 (H × H) :=
    B.compl₁₂ (LinearMap.fst 𝕜 H H) (LinearMap.fst 𝕜 H H) -
      B.compl₁₂ (LinearMap.snd 𝕜 H H) (LinearMap.snd 𝕜 H H)
  have hB' : ∀ p q, B' p q = B p.1 q.1 - B p.2 q.2 := fun p q => rfl
  have hsymm : B'.IsSymm := ⟨fun p q => by simp only [hB', hB.eq]⟩
  have hnd' : B'.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hsymm.isRefl).2 fun p hp => ?_
    refine Prod.ext (hnd.1 _ fun y => ?_) (hnd.1 _ fun y => ?_)
    · simpa [hB'] using hp (y, 0)
    · simpa [hB'] using hp (0, y)
  let L : Submodule 𝕜 (H × H) := LinearMap.range (LinearMap.id.prod LinearMap.id)
  have hL : B'.orthogonal L = L := by
    ext p
    constructor
    · intro hp
      refine ⟨p.1, Prod.ext rfl (sub_eq_zero.1 (hnd.1 (p.1 - p.2) fun y => ?_))⟩
      have := hp _ ⟨y, rfl⟩
      rw [map_sub, LinearMap.sub_apply, ← hB.eq y, ← hB.eq y]
      exact this
    · rintro ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact sub_self _
  let A₁ : Submodule 𝕜 (H × H) := A.prod ⊥
  let A₂ : Submodule 𝕜 (H × H) := (⊥ : Submodule 𝕜 H).prod ⊤
  have hsup : B'.orthogonal (A₁ ⊔ A₂) ≤ A₁ ⊔ A₂ := fun p hp => by
    refine Submodule.mem_sup.2 ⟨(p.1, 0), ⟨hA fun a ha => ?_, rfl⟩, (0, p.2), ⟨rfl, trivial⟩,
      by simp⟩
    have := hp (a, 0) (Submodule.mem_sup_left ⟨ha, rfl⟩)
    simpa [hB'] using this
  have horth : ∀ x ∈ A₁, ∀ y ∈ A₂, B' x y = 0 := fun x hx y hy => by
    rw [hB', show x.2 = 0 from hx.2, show y.1 = 0 from hy.1]
    simp
  obtain ⟨hp, hn⟩ := LinearMap.BilinForm.sigPos_restrict_sup B' hsymm A₁ A₂ horth
  have h := LinearMap.BilinForm.sigPos_eq_sigNeg_restrict B' hsymm hnd' L _ hL hsup
  rw [hp, hn] at h
  have h₁ := sigPos_sub_sigNeg_eq_of_surjective (Q := B'.toQuadraticMap.restrict A₁)
    (Q' := B.toQuadraticMap.restrict A)
    (r := ((LinearMap.fst 𝕜 H H).comp A₁.subtype).codRestrict A fun x => x.2.1)
    (fun a => ⟨⟨(a, 0), a.2, rfl⟩, rfl⟩) fun x => by
      show B x.1.1 x.1.1 = B' x.1 x.1
      rw [hB', show x.1.2 = 0 from x.2.2]
      simp
  have h₂ := sigPos_sub_sigNeg_eq_of_surjective (Q := B'.toQuadraticMap.restrict A₂)
    (Q' := -B.toQuadraticMap) (r := (LinearMap.snd 𝕜 H H).comp A₂.subtype)
    (fun a => ⟨⟨(0, a), rfl, trivial⟩, rfl⟩) fun x => by
      show -(B x.1.2 x.1.2) = B' x.1 x.1
      rw [hB', show x.1.1 = 0 from x.2.1]
      simp
  rw [sigPos_neg, sigNeg_neg] at h₂
  omega

end BordismPresentation.SignatureLayer
