import Canon.CharacterVariety.QuotientVariety
import Canon.CharacterVariety.Variety
import Canon.CharacterVariety.SignTwist.Sanity
import Canon.CharacterVariety.InvariantRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOver
import Canon.Lemmas.AlgebraicGeometry.SpecOverPoints
import Canon.Lemmas.CharacterVariety.PuncturedSurfaceLoops
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the quotient variety `X₀(F)` of a punctured surface

The functions on the variety are the functions on the `SL₂(ℂ)`-character variety `X(F)`, the
conjugation-invariant regular functions on the representations of the fundamental group of `F`,
that the sign twists by the classes restricted from `F̄` do not change.  The trace of the image of
a class of loops `g` is such a function exactly when every class of `F̄` is trivial on the image
of `g` in the fundamental group of `F̄`; the product of the traces of the images of `g` and of
`h`, exactly when every class of `F̄` takes the same value on the two images; the square of a
trace, always.  The variety is affine and reduced and receives the quotient map from `X(F)`; a
representation gives a `ℂ`-point, and when the classes of `F̄` are finitely many two
representations give the same point exactly when the character of one is the character of a
twist of the other by a class of `F̄`.  Without punctures the twists are those by all the
classes of `F`; when `F̄` is simply connected, the variety is `X(F)`; the base point does not
matter.  Examples: on a torus with punctures off a circle, the trace along the circle is not a
function on the variety, its square is, the quotient map identifies two points of `X(F)`, and
the points are the orbits of the four classes of the torus; on the plane with the origin removed
every trace is a function on the variety, although a class of `F` twists the trace along the
unit circle, and a matrix entry along the unit circle is not a function on the variety, as
conjugation changes it.
-/

namespace CharacterVariety.QuotientVarietySanity

open Matrix CharacterVariety.SignTwistSanity AlgebraicGeometry CategoryTheory
open signTwistAction (twist)

/-! ### The coordinate ring -/

section Ring

variable {π π' : Type*} [Group π] [Group π'] (φ : π →* π')

/-- The coordinate ring is a subring of the ring of the invariant regular functions, the
coordinate ring of the `SL₂(ℂ)`-character variety. -/
theorem pullbackTwistInvariantRing_le_invariantRing :
    pullbackTwistInvariantRing φ ≤ invariantRing π :=
  fun _ hf => hf.1

/-- The trace of the image of `g` is a function of the coordinate ring exactly when every
homomorphism from `π'` to `{1, -1}` is trivial at `φ g`: otherwise the twist changes the value
at the trivial representation from `2` to `-2`. -/
theorem trace_mem_pullbackTwistInvariantRing_iff (g : π) :
    (fun ρ : π →* SpecialLinearGroup (Fin 2) ℂ => Matrix.trace (ρ g).1) ∈
      pullbackTwistInvariantRing φ ↔ ∀ u : π' →* ℤˣ, u (φ g) = 1 := by
  constructor
  · intro hf u
    have h : Matrix.trace (twist (u.comp φ) (1 : π →* SpecialLinearGroup (Fin 2) ℂ) g).1 =
        Matrix.trace ((1 : π →* SpecialLinearGroup (Fin 2) ℂ) g).1 := hf.2 u 1
    have h1 := character_signTwist (u.comp φ) (1 : π →* SpecialLinearGroup (Fin 2) ℂ) g
    simp only [character] at h1
    rw [h1, MonoidHom.comp_apply] at h
    rcases Int.units_eq_one_or (u (φ g)) with h2 | h2
    · exact h2
    · exfalso
      rw [h2] at h
      simp at h
      norm_num at h
  · intro hu
    refine ⟨trace_mem_invariantRing g, fun u ρ => ?_⟩
    have h1 := character_signTwist (u.comp φ) ρ g
    simp only [character] at h1
    show Matrix.trace (twist (u.comp φ) ρ g).1 = Matrix.trace (ρ g).1
    rw [h1, MonoidHom.comp_apply, hu u]
    simp

/-- The product of the traces of the images of `g` and of `h` is a function of the coordinate
ring exactly when every homomorphism from `π'` to `{1, -1}` takes the same value at `φ g` and at
`φ h`. -/
theorem trace_mul_trace_mem_pullbackTwistInvariantRing_iff (g h : π) :
    (fun ρ : π →* SpecialLinearGroup (Fin 2) ℂ =>
      Matrix.trace (ρ g).1 * Matrix.trace (ρ h).1) ∈ pullbackTwistInvariantRing φ ↔
        ∀ u : π' →* ℤˣ, u (φ g) = u (φ h) := by
  constructor
  · intro hf u
    have h0 : Matrix.trace (twist (u.comp φ) (1 : π →* SpecialLinearGroup (Fin 2) ℂ) g).1 *
        Matrix.trace (twist (u.comp φ) (1 : π →* SpecialLinearGroup (Fin 2) ℂ) h).1 =
        Matrix.trace ((1 : π →* SpecialLinearGroup (Fin 2) ℂ) g).1 *
          Matrix.trace ((1 : π →* SpecialLinearGroup (Fin 2) ℂ) h).1 := hf.2 u 1
    have h1 := character_signTwist (u.comp φ) (1 : π →* SpecialLinearGroup (Fin 2) ℂ) g
    have h2 := character_signTwist (u.comp φ) (1 : π →* SpecialLinearGroup (Fin 2) ℂ) h
    simp only [character] at h1 h2
    rw [h1, h2, MonoidHom.comp_apply, MonoidHom.comp_apply] at h0
    rcases Int.units_eq_one_or (u (φ g)) with hg | hg <;>
      rcases Int.units_eq_one_or (u (φ h)) with hh | hh
    · rw [hg, hh]
    · exfalso
      rw [hg, hh] at h0
      simp at h0
      norm_num at h0
    · exfalso
      rw [hg, hh] at h0
      simp at h0
      norm_num at h0
    · rw [hg, hh]
  · intro hu
    refine ⟨mul_mem (trace_mem_invariantRing g) (trace_mem_invariantRing h), fun u ρ => ?_⟩
    have h1 := character_signTwist (u.comp φ) ρ g
    have h2 := character_signTwist (u.comp φ) ρ h
    simp only [character] at h1 h2
    show Matrix.trace (twist (u.comp φ) ρ g).1 * Matrix.trace (twist (u.comp φ) ρ h).1 =
      Matrix.trace (ρ g).1 * Matrix.trace (ρ h).1
    rw [h1, h2, MonoidHom.comp_apply, MonoidHom.comp_apply, hu u]
    rcases Int.units_eq_one_or (u (φ h)) with hh | hh <;> simp [hh]

/-- When `π'` is trivial there is no twist: the coordinate ring is the ring of all the invariant
regular functions. -/
theorem pullbackTwistInvariantRing_eq_invariantRing [Subsingleton π'] :
    pullbackTwistInvariantRing φ = invariantRing π := by
  refine le_antisymm (fun _ hf => hf.1) fun f hf => ⟨hf, fun u ρ => ?_⟩
  have h1 : u.comp φ = 1 := MonoidHom.ext fun γ => by
    rw [MonoidHom.comp_apply, Subsingleton.elim (φ γ) 1, map_one]
    rfl
  rw [h1, signTwist_one]

/-- When `φ` is bijective, the twists along `φ` are the twists by all the homomorphisms from `π`
to `{1, -1}`. -/
theorem mem_pullbackTwistInvariantRing_iff_of_bijective (hφ : Function.Bijective φ)
    (f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    f ∈ pullbackTwistInvariantRing φ ↔
      f ∈ invariantRing π ∧ ∀ (u : π →* ℤˣ) ρ, f (twist u ρ) = f ρ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u ρ => ?_⟩
    have h := h2 (u.comp (MulEquiv.ofBijective φ hφ).symm.toMonoidHom) ρ
    have e : (u.comp (MulEquiv.ofBijective φ hφ).symm.toMonoidHom).comp φ = u :=
      MonoidHom.ext fun γ => by
        show u ((MulEquiv.ofBijective φ hφ).symm (MulEquiv.ofBijective φ hφ γ)) = u γ
        rw [MulEquiv.symm_apply_apply]
    rwa [e] at h
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u ρ => h2 (u.comp φ) ρ⟩

/-- The upper right entry of the image of an element `g` on which some homomorphism to the
integers takes the value one is not a function of the coordinate ring: it takes the values `1`
and `4` at two conjugate representations. -/
theorem entry_notMem_pullbackTwistInvariantRing (W : π →* Multiplicative ℤ) {g : π}
    (hg : W g = Multiplicative.ofAdd 1) :
    (fun ρ : π →* SpecialLinearGroup (Fin 2) ℂ => (ρ g).1 0 1) ∉
      pullbackTwistInvariantRing φ := by
  intro hf
  have hρ : ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper (1 : ℂ))).comp W) g =
      sl2Upper 1 := by
    rw [MonoidHom.comp_apply, hg, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have h : (conjRep (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num))
      ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper (1 : ℂ))).comp W) g).1 0 1 =
      (((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper (1 : ℂ))).comp W) g).1 0 1 :=
    hf.1.2 (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num)) _
  rw [conjRep_apply, hρ, sl2Diag_mul_sl2Upper_mul_inv, coe_sl2Upper, coe_sl2Upper] at h
  simp at h
  norm_num at h

/-- Functions of the coordinate ring pull back along a compatible pair of homomorphisms of
groups: if `φ₁ ∘ a = b ∘ φ₂`, composing the representations with `a` carries the coordinate
ring of `φ₂` into that of `φ₁`. -/
theorem comp_mem_pullbackTwistInvariantRing {π₁ π₁' π₂ π₂' : Type*} [Group π₁] [Group π₁']
    [Group π₂] [Group π₂'] (φ₁ : π₁ →* π₁') (φ₂ : π₂ →* π₂') (a : π₂ →* π₁) (b : π₂' →* π₁')
    (hab : ∀ γ, φ₁ (a γ) = b (φ₂ γ)) {f : (π₂ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ pullbackTwistInvariantRing φ₂) :
    (fun ρ : π₁ →* SpecialLinearGroup (Fin 2) ℂ => f (ρ.comp a)) ∈
      pullbackTwistInvariantRing φ₁ := by
  refine ⟨⟨comp_mem_coordinateRing a hf.1.1, fun A ρ => hf.1.2 A (ρ.comp a)⟩, fun u ρ => ?_⟩
  have e : (twist (u.comp φ₁) ρ).comp a = twist ((u.comp b).comp φ₂) (ρ.comp a) := by
    refine MonoidHom.ext fun γ => Subtype.ext ?_
    show (((u (φ₁ (a γ)) : ℤˣ) : ℤ) : ℂ) • (ρ (a γ)).1 =
      (((u (b (φ₂ γ)) : ℤˣ) : ℤ) : ℂ) • (ρ (a γ)).1
    rw [hab]
  show f ((twist (u.comp φ₁) ρ).comp a) = f (ρ.comp a)
  rw [e]
  exact hf.2 (u.comp b) (ρ.comp a)

/-- Isomorphic homomorphisms of groups have isomorphic coordinate rings. -/
theorem nonempty_algEquiv_pullbackTwistInvariantRing {π₁ π₁' π₂ π₂' : Type*} [Group π₁]
    [Group π₁'] [Group π₂] [Group π₂'] (φ₁ : π₁ →* π₁') (φ₂ : π₂ →* π₂') (a : π₁ ≃* π₂)
    (b : π₁' ≃* π₂') (hab : ∀ γ, φ₂ (a γ) = b (φ₁ γ)) :
    Nonempty (pullbackTwistInvariantRing φ₁ ≃ₐ[ℂ] pullbackTwistInvariantRing φ₂) := by
  have hab' : ∀ γ, φ₁ (a.symm γ) = b.symm (φ₂ γ) := fun γ => by
    rw [MulEquiv.eq_symm_apply, ← hab, MulEquiv.apply_symm_apply]
  exact ⟨{
    toFun := fun f => ⟨fun ρ => f.1 (ρ.comp a.toMonoidHom),
      comp_mem_pullbackTwistInvariantRing φ₂ φ₁ a.toMonoidHom b.toMonoidHom hab f.2⟩
    invFun := fun f => ⟨fun ρ => f.1 (ρ.comp a.symm.toMonoidHom),
      comp_mem_pullbackTwistInvariantRing φ₁ φ₂ a.symm.toMonoidHom b.symm.toMonoidHom hab' f.2⟩
    left_inv := fun f => Subtype.ext (funext fun ρ => congrArg f.1
      (MonoidHom.ext fun γ => congrArg ρ (a.symm_apply_apply γ)))
    right_inv := fun f => Subtype.ext (funext fun ρ => congrArg f.1
      (MonoidHom.ext fun γ => congrArg ρ (a.apply_symm_apply γ)))
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }⟩

end Ring

/-! ### The variety and the functions on it -/

section Variety

variable {Fbar : Type} [TopologicalSpace Fbar] {V : Set Fbar} {x : (Vᶜ : Set Fbar)}

/-- The variety is an affine scheme. -/
theorem isAffine_left (Fbar : Type) [TopologicalSpace Fbar] (V : Set Fbar)
    (x : (Vᶜ : Set Fbar)) : IsAffine (quotientVariety Fbar V x).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (pullbackTwistInvariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))))

/-- The coordinate ring: the ring of functions on the whole variety is the ring of the
conjugation-invariant regular functions on the representations of the fundamental group of `F`
that no sign twist by a class restricted from `F̄` changes, and under this identification the
functions pulled back from `Spec ℂ` are the constants. -/
theorem exists_iso_global_sections (Fbar : Type) [TopologicalSpace Fbar] (V : Set Fbar)
    (x : (Vᶜ : Set Fbar)) :
    ∃ e : Γ((quotientVariety Fbar V x).left, ⊤) ≅ CommRingCat.of (pullbackTwistInvariantRing
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)),
      (quotientVariety Fbar V x).hom.appTop ≫ e.hom =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (algebraMap ℂ (pullbackTwistInvariantRing
            (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x))) :=
  ⟨Scheme.ΓSpecIso _, Scheme.ΓSpecIso_naturality _⟩

/-- The variety is reduced. -/
theorem isReduced_left (Fbar : Type) [TopologicalSpace Fbar] (V : Set Fbar)
    (x : (Vᶜ : Set Fbar)) : IsReduced (quotientVariety Fbar V x).left := by
  have : _root_.IsReduced (CommRingCat.of (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x))) :=
    isReduced_of_injective (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)).val Subtype.val_injective
  exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (pullbackTwistInvariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))))

/-- The function on the variety given by a function of the coordinate ring takes the same
values. -/
theorem eval_inv (f : pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x))
    (ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    quotientVariety.eval ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).inv f) ρ = f.1 ρ := by
  show ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).inv f)).1 ρ = f.1 ρ
  rw [Iso.inv_hom_id_apply]

/-- The functions on the variety, as functions on the representations of the fundamental group
of `F` in `SL₂(ℂ)`, are the functions on `X(F)` that the action of `H¹(F̄; ℤ/2)` does not change:
the conjugation-invariant regular functions `f` with `f ((u ∘ i) ∗ ρ) = f ρ` for every
homomorphism `u` from the fundamental group of `F̄` to `{1, -1}`, where `i` is the homomorphism
of the fundamental groups that the inclusion of `F` in `F̄` induces. -/
theorem exists_eval_eq_iff
    (f : (FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    (∃ s : Γ((quotientVariety Fbar V x).left, ⊤), ∀ ρ, quotientVariety.eval s ρ = f ρ) ↔
      f ∈ invariantRing (FundamentalGroup (Vᶜ : Set Fbar) x) ∧
        ∀ (u : FundamentalGroup Fbar x →* ℤˣ) ρ,
          f (twist (u.comp
            (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)) ρ) = f ρ := by
  constructor
  · rintro ⟨s, hs⟩
    have h : f = ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom s).1 :=
      funext fun ρ => (hs ρ).symm
    rw [h]
    exact ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom s).2
  · intro hf
    exact ⟨(Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).inv ⟨f, hf⟩,
      fun ρ => eval_inv ⟨f, hf⟩ ρ⟩

/-- A function on the variety takes the same value at a representation and at its twist by the
restriction to `F` of a class of `F̄`. -/
theorem eval_signTwist (s : Γ((quotientVariety Fbar V x).left, ⊤))
    (u : FundamentalGroup Fbar x →* ℤˣ)
    (ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    quotientVariety.eval s (twist
      (u.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)) ρ) =
        quotientVariety.eval s ρ :=
  ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom s).2.2 u ρ

/-- A function on the variety takes the same value at conjugate representations. -/
theorem eval_conjRep (s : Γ((quotientVariety Fbar V x).left, ⊤))
    (A : SpecialLinearGroup (Fin 2) ℂ)
    (ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    quotientVariety.eval s (conjRep A ρ) = quotientVariety.eval s ρ :=
  ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom s).2.1.2 A ρ

/-- The trace of the image of a class of loops `g` of `F` is a function on the variety exactly
when every class in `H¹(F̄; ℤ/2)` is trivial on the image of `g` in the fundamental group of
`F̄`. -/
theorem exists_eval_eq_trace_iff (g : FundamentalGroup (Vᶜ : Set Fbar) x) :
    (∃ s : Γ((quotientVariety Fbar V x).left, ⊤),
      ∀ ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ,
        quotientVariety.eval s ρ = Matrix.trace (ρ g).1) ↔
      ∀ u : FundamentalGroup Fbar x →* ℤˣ,
        u (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x g) = 1 :=
  (exists_eval_eq_iff _).trans (trace_mem_pullbackTwistInvariantRing_iff _ g)

/-- The product of the traces of the images of two classes of loops `g` and `h` of `F` is a
function on the variety exactly when every class in `H¹(F̄; ℤ/2)` takes the same value on the
images of `g` and of `h` in the fundamental group of `F̄`. -/
theorem exists_eval_eq_trace_mul_trace_iff (g h : FundamentalGroup (Vᶜ : Set Fbar) x) :
    (∃ s : Γ((quotientVariety Fbar V x).left, ⊤),
      ∀ ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ,
        quotientVariety.eval s ρ = Matrix.trace (ρ g).1 * Matrix.trace (ρ h).1) ↔
      ∀ u : FundamentalGroup Fbar x →* ℤˣ,
        u (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x g) =
          u (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x h) :=
  (exists_eval_eq_iff _).trans (trace_mul_trace_mem_pullbackTwistInvariantRing_iff _ g h)

/-- Example: the square of the trace of the image of a class of loops of `F` is a function on
the variety. -/
theorem exists_eval_eq_trace_sq (g : FundamentalGroup (Vᶜ : Set Fbar) x) :
    ∃ s : Γ((quotientVariety Fbar V x).left, ⊤),
      ∀ ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ,
        quotientVariety.eval s ρ = Matrix.trace (ρ g).1 ^ 2 := by
  obtain ⟨s, hs⟩ := (exists_eval_eq_trace_mul_trace_iff g g).2 fun _ => rfl
  exact ⟨s, fun ρ => by rw [hs, sq]⟩

/-! ### Without punctures, and over a simply connected surface -/

/-- The inclusion of a subset that is the whole space induces a bijection of the fundamental
groups. -/
theorem map_subtypeVal_bijective_of_eq_univ {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : s = Set.univ) (y : s) :
    Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)) y) := by
  subst hs
  exact FundamentalGroup.map_bijective_of_homotopyEquiv
    (Homeomorph.Set.univ X).toHomotopyEquiv y

/-- Without punctures, `F = F̄`, the classes of `F̄` are all the classes of `F`: the functions on
the quotient variety are the conjugation-invariant regular functions that no sign twist by a
homomorphism from the fundamental group of `F` to `{1, -1}` changes. -/
theorem exists_eval_eq_iff_of_empty {Fbar : Type} [TopologicalSpace Fbar]
    {x : ((∅ : Set Fbar)ᶜ : Set Fbar)}
    (f : (FundamentalGroup ((∅ : Set Fbar)ᶜ : Set Fbar) x →*
      SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    (∃ s : Γ((quotientVariety Fbar ∅ x).left, ⊤), ∀ ρ, quotientVariety.eval s ρ = f ρ) ↔
      f ∈ invariantRing (FundamentalGroup ((∅ : Set Fbar)ᶜ : Set Fbar) x) ∧
        ∀ (u : FundamentalGroup ((∅ : Set Fbar)ᶜ : Set Fbar) x →* ℤˣ) ρ,
          f (twist u ρ) = f ρ :=
  (exists_eval_eq_iff f).trans (mem_pullbackTwistInvariantRing_iff_of_bijective _
    (map_subtypeVal_bijective_of_eq_univ Set.compl_empty x) f)

/-- When the fundamental group of `F̄` is trivial, for instance when `F̄` is the plane, no class
of `F̄` twists anything, and the quotient variety is the `SL₂(ℂ)`-character variety of `F`. -/
theorem nonempty_iso_sl2CharacterVariety [Subsingleton (FundamentalGroup Fbar x)] :
    Nonempty (quotientVariety Fbar V x ≅
      sl2CharacterVariety (FundamentalGroup (Vᶜ : Set Fbar) x)) :=
  ⟨SpecOver.isoOfAlgEquiv (Subalgebra.equivOfEq _ _
    (pullbackTwistInvariantRing_eq_invariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))⟩

/-- The base point is immaterial: the quotient varieties taken at two points of `F` that a path
in `F` joins are isomorphic. -/
theorem nonempty_iso_of_joined {y : (Vᶜ : Set Fbar)} (h : Joined x y) :
    Nonempty (quotientVariety Fbar V x ≅ quotientVariety Fbar V y) := by
  obtain ⟨p⟩ := h
  obtain ⟨e⟩ := nonempty_algEquiv_pullbackTwistInvariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y)
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p)
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map continuous_subtype_val))
    (FundamentalGroup.map_fundamentalGroupMulEquivOfPath ⟨Subtype.val, continuous_subtype_val⟩ p)
  exact ⟨SpecOver.isoOfAlgEquiv e⟩

/-! ### Points -/

/-- The `ℂ`-point of the variety given by a representation of the fundamental group of `F` in
`SL₂(ℂ)`: the section of the structure morphism that evaluates the functions of the coordinate
ring at it. -/
noncomputable def point
    (ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ quotientVariety Fbar V x :=
  SpecOver.sectionEquiv.symm
    ((Pi.evalAlgHom ℂ (fun _ : FundamentalGroup (Vᶜ : Set Fbar) x →*
      SpecialLinearGroup (Fin 2) ℂ => ℂ) ρ).comp (pullbackTwistInvariantRing
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)).val)

/-- Two representations give the same point exactly when no function on the variety separates
them. -/
theorem point_eq_iff
    (ρ η : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    point ρ = point η ↔ ∀ s : Γ((quotientVariety Fbar V x).left, ⊤),
      quotientVariety.eval s ρ = quotientVariety.eval s η := by
  refine (SpecOver.sectionEquiv.symm.apply_eq_iff_eq (x := _) (y := _)).trans ⟨fun h s => ?_,
    fun h => AlgHom.ext fun f => ?_⟩
  · exact DFunLike.congr_fun h ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom s)
  · have h1 := h ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).inv f)
    rw [eval_inv, eval_inv] at h1
    exact h1

/-- The twist of a representation by the restriction to `F` of a class of `F̄` gives the same
point of the quotient variety. -/
theorem point_signTwist (u : FundamentalGroup Fbar x →* ℤˣ)
    (ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    (point (twist (u.comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)) ρ) :
        Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ quotientVariety Fbar V x) = point ρ :=
  (point_eq_iff _ _).2 fun s => eval_signTwist s u ρ

/-- A conjugate of a representation gives the same point of the quotient variety. -/
theorem point_conjRep (A : SpecialLinearGroup (Fin 2) ℂ)
    (ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    (point (conjRep A ρ) :
      Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ quotientVariety Fbar V x) = point ρ :=
  (point_eq_iff _ _).2 fun s => eval_conjRep s A ρ

/-- The quotient map: the inclusion of the coordinate rings gives a morphism over `ℂ` from the
`SL₂(ℂ)`-character variety `X(F)` to the quotient variety, which sends the point of the former
given by a representation to the point of the latter given by it. -/
theorem exists_hom_sl2CharacterVariety_comp_eq_point (Fbar : Type) [TopologicalSpace Fbar]
    (V : Set Fbar) (x : (Vᶜ : Set Fbar)) :
    ∃ f : sl2CharacterVariety (FundamentalGroup (Vᶜ : Set Fbar) x) ⟶ quotientVariety Fbar V x,
      ∀ ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ,
        SpecOver.sectionEquiv.symm
          ((Pi.evalAlgHom ℂ (fun _ : FundamentalGroup (Vᶜ : Set Fbar) x →*
            SpecialLinearGroup (Fin 2) ℂ => ℂ) ρ).comp
              (invariantRing (FundamentalGroup (Vᶜ : Set Fbar) x)).val) ≫ f = point ρ :=
  ⟨SpecOver.homOfAlgHom (Subalgebra.inclusion (pullbackTwistInvariantRing_le_invariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x))),
    fun _ => SpecOver.sectionEquiv_symm_comp_homOfAlgHom _ _⟩

end Variety

/-! ### The points of the quotient variety are the orbits -/

section Orbits

variable {π π' : Type*} [Group π] [Group π'] (φ : π →* π')

/-- Composing an invariant regular function with a sign twist gives an invariant regular
function. -/
theorem comp_signTwist_mem_invariantRing (w : π →* ℤˣ)
    {f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ} (hf : f ∈ invariantRing π) :
    (fun σ => f (twist w σ)) ∈ invariantRing π := by
  rw [invariantRing_eq_adjoin_character] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    have h : (fun σ : π →* SpecialLinearGroup (Fin 2) ℂ => character (twist w σ) g) =
        (((w g : ℤˣ) : ℤ) : ℂ) • fun σ : π →* SpecialLinearGroup (Fin 2) ℂ =>
          Matrix.trace (σ g).1 :=
      funext fun σ => character_signTwist w σ g
    rw [h]
    exact Subalgebra.smul_mem _ (trace_mem_invariantRing g) _
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add f g _ _ hf hg => exact Subalgebra.add_mem _ hf hg
  | mul f g _ _ hf hg => exact Subalgebra.mul_mem _ hf hg

/-- The functions of the coordinate ring separate the orbits of the twists: if no twist of `ρ`
along `φ` has the character of `η`, and the homomorphisms from `π'` to `{1, -1}` are finitely
many, some function of the coordinate ring takes different values at `ρ` and at `η`. -/
theorem exists_mem_pullbackTwistInvariantRing_ne [Finite (π' →* ℤˣ)]
    {ρ η : π →* SpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ u : π' →* ℤˣ, character (twist (u.comp φ) ρ) ≠ character η) :
    ∃ f ∈ pullbackTwistInvariantRing φ, f ρ ≠ f η := by
  classical
  have := Fintype.ofFinite (π' →* ℤˣ)
  choose g hg using fun u => Function.ne_iff.1 (h u)
  let t : (π' →* ℤˣ) → (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ := fun u σ =>
    (character σ (g u) - character η (g u)) *
      (character (twist (u.comp φ) ρ) (g u) - character η (g u))⁻¹
  have ht : ∀ u, t u ∈ invariantRing π := fun u =>
    mul_mem (sub_mem (trace_mem_invariantRing (g u))
      (Subalgebra.algebraMap_mem _ (character η (g u)))) (Subalgebra.algebraMap_mem _ _)
  have htη : ∀ u, t u η = 0 := fun u => by
    show (character η (g u) - character η (g u)) * _ = 0
    rw [sub_self, zero_mul]
  have htρ : ∀ u, t u (twist (u.comp φ) ρ) = 1 := fun u =>
    mul_inv_cancel₀ (sub_ne_zero.2 (hg u))
  let h0 : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ := fun σ => 1 - ∏ u, (1 - t u σ)
  have hh0 : h0 ∈ invariantRing π := by
    have e : h0 = 1 - ∏ u, (1 - t u) := by
      funext σ
      simp [h0, Finset.prod_apply]
    rw [e]
    exact sub_mem (one_mem _) (prod_mem fun u _ => sub_mem (one_mem _) (ht u))
  have hh0η : h0 η = 0 := by
    show 1 - ∏ u, (1 - t u η) = 0
    simp [htη]
  have hh0ρ : ∀ v : π' →* ℤˣ, h0 (twist (v.comp φ) ρ) = 1 := fun v => by
    show 1 - ∏ u, (1 - t u (twist (v.comp φ) ρ)) = 1
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [htρ, sub_self]), sub_zero]
  let N : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ := fun σ =>
    ∏ v : π' →* ℤˣ, h0 (twist (v.comp φ) σ)
  have hN : N ∈ invariantRing π := by
    let F : (π' →* ℤˣ) → (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ := fun v σ =>
      h0 (twist (v.comp φ) σ)
    have e : N = ∏ v, F v := by
      funext σ
      simp [N, F, Finset.prod_apply]
    rw [e]
    exact prod_mem fun v _ => comp_signTwist_mem_invariantRing (v.comp φ) hh0
  have hNtw : ∀ (w : π' →* ℤˣ) σ, N (twist (w.comp φ) σ) = N σ := by
    intro w σ
    have e : ∀ v : π' →* ℤˣ, twist (v.comp φ) (twist (w.comp φ) σ) =
        twist ((v * w).comp φ) σ := fun v => by
      rw [← signTwist_mul, MonoidHom.mul_comp]
    show ∏ v : π' →* ℤˣ, h0 (twist (v.comp φ) (twist (w.comp φ) σ)) =
      ∏ v : π' →* ℤˣ, h0 (twist (v.comp φ) σ)
    simp_rw [e]
    exact Fintype.prod_equiv (Equiv.mulRight w) _ _ fun v => rfl
  refine ⟨N, ⟨hN, hNtw⟩, ?_⟩
  have hρ : N ρ = 1 := Finset.prod_eq_one fun v _ => hh0ρ v
  have hη : N η = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : π' →* ℤˣ)) ?_
    rw [MonoidHom.one_comp, signTwist_one, hh0η]
  rw [hρ, hη]
  exact one_ne_zero

end Orbits

section Variety

variable {Fbar : Type} [TopologicalSpace Fbar] {V : Set Fbar} {x : (Vᶜ : Set Fbar)}

/-- The points of the quotient variety are the orbits of the sign twists by `H¹(F̄; ℤ/2)` on
the characters: when the homomorphisms from the fundamental group of `F̄` to `{1, -1}` are
finitely many, as for a compact surface, two representations of the fundamental group of `F`
give the same point of the quotient variety exactly when the character of one is the character
of the twist of the other by the restriction to `F` of a class of `F̄`. -/
theorem point_eq_iff_exists_character_signTwist [Finite (FundamentalGroup Fbar x →* ℤˣ)]
    (ρ η : FundamentalGroup (Vᶜ : Set Fbar) x →* SpecialLinearGroup (Fin 2) ℂ) :
    (point ρ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ quotientVariety Fbar V x) = point η ↔
      ∃ u : FundamentalGroup Fbar x →* ℤˣ, character η = character (twist
        (u.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)) ρ) := by
  rw [point_eq_iff]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨f, hf, hfne⟩ := exists_mem_pullbackTwistInvariantRing_ne
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x) (ρ := ρ) (η := η)
      fun u hu => hne u hu.symm
    have h1 := h ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).inv ⟨f, hf⟩)
    rw [eval_inv, eval_inv] at h1
    exact hfne h1
  · rintro ⟨u, hu⟩ s
    have h1 := (Point.ofRep_eq_iff η (twist (u.comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)) ρ)).1
        ((Point.ofRep_eq_ofRep_iff_character_eq _ _).2 hu) _
          ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
            (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom s).2.1
    rw [← eval_signTwist s u ρ]
    exact h1.symm

/-! ### Examples -/

/-- A group isomorphic to `ℤ × ℤ` has finitely many homomorphisms to `{1, -1}`: such a
homomorphism is determined by its values at the two generators. -/
theorem finite_monoidHom_units_of_mulEquiv {G : Type*} [Group G]
    (e : G ≃* Multiplicative ℤ × Multiplicative ℤ) : Finite (G →* ℤˣ) := by
  refine Finite.of_injective (fun u : G →* ℤˣ =>
    (u (e.symm (Multiplicative.ofAdd 1, 1)), u (e.symm (1, Multiplicative.ofAdd 1)))) ?_
  intro u u' h
  have h1 : (u.comp e.symm.toMonoidHom).comp (MonoidHom.inl _ _) =
      (u'.comp e.symm.toMonoidHom).comp (MonoidHom.inl _ _) :=
    MonoidHom.ext_mint (congrArg Prod.fst h)
  have h2 : (u.comp e.symm.toMonoidHom).comp (MonoidHom.inr _ _) =
      (u'.comp e.symm.toMonoidHom).comp (MonoidHom.inr _ _) :=
    MonoidHom.ext_mint (congrArg Prod.snd h)
  have h3 : u.comp e.symm.toMonoidHom = u'.comp e.symm.toMonoidHom := by
    rw [← MonoidHom.coprod_unique (u.comp e.symm.toMonoidHom),
      ← MonoidHom.coprod_unique (u'.comp e.symm.toMonoidHom), h1, h2]
  refine MonoidHom.ext fun γ => ?_
  have h4 := DFunLike.congr_fun h3 (e γ)
  simpa using h4

/-- The torus has finitely many classes in `H¹(−; ℤ/2)`: its fundamental group is `ℤ × ℤ`. -/
theorem finite_monoidHom_units_torus (p : Circle × Circle) :
    Finite (FundamentalGroup (Circle × Circle) p →* ℤˣ) :=
  finite_monoidHom_units_of_mulEquiv ((FundamentalGroup.prodMulEquiv p.1 p.2).trans
    ((Circle.fundamentalGroupEquiv p.1).prodCongr (Circle.fundamentalGroupEquiv p.2)))

/-- Example: on the torus with any set `V` of punctures, two representations of the fundamental
group of the punctured torus give the same point of the quotient variety exactly when the
character of one is the character of the twist of the other by the restriction of one of the
finitely many classes of the torus. -/
theorem point_eq_iff_exists_character_signTwist_torus {V : Set (Circle × Circle)}
    {x : (Vᶜ : Set (Circle × Circle))}
    (ρ η : FundamentalGroup (Vᶜ : Set (Circle × Circle)) x →* SpecialLinearGroup (Fin 2) ℂ) :
    (point ρ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      quotientVariety (Circle × Circle) V x) = point η ↔
      ∃ u : FundamentalGroup (Circle × Circle) x →* ℤˣ, character η = character (twist
        (u.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)) ρ) :=
  have := finite_monoidHom_units_torus (x : Circle × Circle)
  point_eq_iff_exists_character_signTwist ρ η

/-- Example: on the torus `Circle × Circle` with a set `V` of punctures, possibly empty, off the
circle of the points `(z, w)` for a fixed `w`, there is a class of loops `g` of the punctured
torus, that of this circle, such that the trace of the image of `g` is not a function on the
quotient variety, whereas its square is: a class of the torus has the value `-1` on `g`. -/
theorem exists_not_exists_eval_eq_trace_torus (V : Set (Circle × Circle)) (w : Circle)
    (h : ∀ z : Circle, (z, w) ∉ V) :
    ∃ g : FundamentalGroup (Vᶜ : Set (Circle × Circle)) ⟨(1, w), h 1⟩,
      (¬ ∃ s : Γ((quotientVariety (Circle × Circle) V ⟨(1, w), h 1⟩).left, ⊤),
        ∀ ρ, quotientVariety.eval s ρ = Matrix.trace (ρ g).1) ∧
      ∃ s : Γ((quotientVariety (Circle × Circle) V ⟨(1, w), h 1⟩).left, ⊤),
        ∀ ρ, quotientVariety.eval s ρ = Matrix.trace (ρ g).1 ^ 2 := by
  obtain ⟨g, W, hW⟩ := FundamentalGroup.exists_hom_map_subtypeVal_eq_ofAdd_one_torus V w h
  refine ⟨g, fun hs => ?_, exists_eval_eq_trace_sq g⟩
  have h1 := (exists_eval_eq_trace_iff g).1 hs ((zpowersHom ℤˣ (-1)).comp W)
  rw [MonoidHom.comp_apply, hW, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  exact absurd h1 (by decide)

/-- Example: on the torus with a set `V` of punctures off a circle, the quotient map is not
injective: two representations whose traces differ along the circle, which give different
points of `X(F)`, give the same point of the quotient variety. -/
theorem exists_point_eq_and_trace_ne_torus (V : Set (Circle × Circle)) (w : Circle)
    (h : ∀ z : Circle, (z, w) ∉ V) :
    ∃ (ρ η : FundamentalGroup (Vᶜ : Set (Circle × Circle)) ⟨(1, w), h 1⟩ →*
        SpecialLinearGroup (Fin 2) ℂ) (g : FundamentalGroup (Vᶜ : Set (Circle × Circle)) _),
      (point ρ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
        quotientVariety (Circle × Circle) V ⟨(1, w), h 1⟩) = point η ∧
      Matrix.trace (ρ g).1 ≠ Matrix.trace (η g).1 := by
  obtain ⟨g, W, hW⟩ := FundamentalGroup.exists_hom_map_subtypeVal_eq_ofAdd_one_torus V w h
  refine ⟨twist (((zpowersHom ℤˣ (-1)).comp W).comp
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _)) 1, 1, g,
    point_signTwist _ _, ?_⟩
  have h1 := character_signTwist (((zpowersHom ℤˣ (-1)).comp W).comp
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _))
    (1 : FundamentalGroup (Vᶜ : Set (Circle × Circle)) ⟨(1, w), h 1⟩ →*
      SpecialLinearGroup (Fin 2) ℂ) g
  simp only [character] at h1
  rw [h1, MonoidHom.comp_apply, MonoidHom.comp_apply, hW, zpowersHom_apply, toAdd_ofAdd,
    zpow_one]
  simp
  norm_num

/-- Example: on the plane with the origin removed, where `F̄` is the plane, which is simply
connected, the trace of the image of every class of loops is a function on the quotient
variety. -/
theorem exists_eval_eq_trace_puncturedPlane
    (g : FundamentalGroup (({0} : Set ℂ)ᶜ : Set ℂ) ⟨1, one_ne_zero⟩) :
    ∃ s : Γ((quotientVariety ℂ {0} ⟨1, one_ne_zero⟩).left, ⊤),
      ∀ ρ, quotientVariety.eval s ρ = Matrix.trace (ρ g).1 :=
  (exists_eval_eq_trace_iff g).2 fun u => by
    rw [Subsingleton.elim (FundamentalGroup.map _ _ g) 1, map_one]

/-- Example: on the plane with the origin removed, a sign twist by a class of `F` that is not
the restriction of a class of `F̄` changes the value of a function on the quotient variety: the
twists by the classes of `F` itself are not divided out. -/
theorem exists_eval_signTwist_ne_puncturedPlane :
    ∃ (u : FundamentalGroup (({0} : Set ℂ)ᶜ : Set ℂ) ⟨1, one_ne_zero⟩ →* ℤˣ)
      (s : Γ((quotientVariety ℂ {0} ⟨1, one_ne_zero⟩).left, ⊤)),
      quotientVariety.eval s (twist u 1) ≠ quotientVariety.eval s 1 := by
  obtain ⟨g, W, hW⟩ := FundamentalGroup.exists_hom_eq_ofAdd_one_puncturedPlane
  obtain ⟨s, hs⟩ := exists_eval_eq_trace_puncturedPlane g
  refine ⟨(zpowersHom ℤˣ (-1)).comp W, s, ?_⟩
  have h1 := character_signTwist ((zpowersHom ℤˣ (-1)).comp W)
    (1 : FundamentalGroup (({0} : Set ℂ)ᶜ : Set ℂ) ⟨1, one_ne_zero⟩ →*
      SpecialLinearGroup (Fin 2) ℂ) g
  simp only [character] at h1
  rw [hs, hs, h1, MonoidHom.comp_apply, hW, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  simp
  norm_num

/-- Non-example: on the plane with the origin removed, the upper right entry of the image of
the class of the unit circle, a regular function on the representations that no class of the
plane twists, is not a function on the quotient variety: conjugation changes it. -/
theorem exists_not_exists_eval_eq_entry_puncturedPlane :
    ∃ g : FundamentalGroup (({0} : Set ℂ)ᶜ : Set ℂ) ⟨1, one_ne_zero⟩,
      ¬ ∃ s : Γ((quotientVariety ℂ {0} ⟨1, one_ne_zero⟩).left, ⊤),
        ∀ ρ, quotientVariety.eval s ρ = (ρ g).1 0 1 := by
  obtain ⟨g, W, hW⟩ := FundamentalGroup.exists_hom_eq_ofAdd_one_puncturedPlane
  exact ⟨g, fun hs => entry_notMem_pullbackTwistInvariantRing _ W hW
    ((exists_eval_eq_iff _).1 hs)⟩

end Variety

end CharacterVariety.QuotientVarietySanity
