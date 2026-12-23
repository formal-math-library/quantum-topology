import Canon.AlgebraicTopology.InstantonFloer.Singular.Gauge
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

open scoped LinearAlgebra.Projectivization

namespace InstantonFloer

noncomputable section

/-- Complex conjugation `[z₀ : z₁ : z₂] ↦ [z̄₀ : z̄₁ : z̄₂]` on `CP² = ℙ(ℂ³)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-orbifold-pair-s-4-rp-2-as-a-quotient-of-cp-2. -/
def conjCP2 : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.map (starLinearEquiv ℂ : (Fin 3 → ℂ) ≃ₗ⋆[ℂ] (Fin 3 → ℂ)).toLinearMap
    (starLinearEquiv ℂ).injective

/-- `S⁴ = CP̄²/conj`: the orbit space of complex conjugation (points `x`, `y` are identified when
their orbits `{x, x̄}` and `{y, ȳ}` agree), the base of the branched double cover `CP̄² → S⁴`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-orbifold-pair-s-4-rp-2-as-a-quotient-of-cp-2. -/
def CP2ModConj : Type :=
  Quotient (Setoid.ker fun x : ℙ ℂ (Fin 3 → ℂ) => ({x, conjCP2 x} : Set (ℙ ℂ (Fin 3 → ℂ))))

/-- The topology of `S⁴ = CP̄²/conj`: the quotient topology from `ℂ³ ∖ 0 → CP² → S⁴`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-orbifold-pair-s-4-rp-2-as-a-quotient-of-cp-2. -/
instance : TopologicalSpace CP2ModConj :=
  .coinduced (fun v : {v : Fin 3 → ℂ // v ≠ 0} =>
    (Quotient.mk'' (Projectivization.mk' ℂ v) : CP2ModConj)) inferInstance

/-- The branch locus `RP² ⊆ S⁴`: the image of the fixed points of conjugation, `ℙ(ℝ³) ⊆ CP²`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-orbifold-pair-s-4-rp-2-as-a-quotient-of-cp-2. -/
def rp2Locus : Set CP2ModConj :=
  {y | ∃ x, conjCP2 x = x ∧ (Quotient.mk'' x : CP2ModConj) = y}

/-- The total space of `R ⊕ L → CP̄²` (`L` the tautological line) inside the trivial bundle with
fibre `ℝ ⊕ ℂ³`: the points `(ℓ, t, v)` with `v ∈ ℓ`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-quotient-orbifold-connection-a-on-s-4-rp-2-with-1-8,
qt-ex-the-unique-anti-self-dual-so-3-connection-on-cp-2-with-1-4. -/
def rPlusL : Set (ℙ ℂ (Fin 3 → ℂ) × (ℝ × (Fin 3 → ℂ))) := {e | e.2.2 ∈ e.1.submodule}

/-- The lift of conjugation to `R ⊕ L` on fibres: `−1` on the `R` summand, conjugation on `L`
(`(ℓ, t, v) ↦ (ℓ̄, −t, v̄)`; it preserves the orientation of `R ⊕ L`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-quotient-orbifold-connection-a-on-s-4-rp-2-with-1-8. -/
def bundleInvolution (e : ℝ × (Fin 3 → ℂ)) : ℝ × (Fin 3 → ℂ) := (-e.1, star e.2)

/-- The `SO(3)` bundle (as the rank-3 vector bundle) of the quotient connection over `S⁴ ∖ RP²`:
`R ⊕ L` over `CP² ∖ RP²` modulo the lifted involution.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-quotient-orbifold-connection-a-on-s-4-rp-2-with-1-8. -/
def QuotientBundle : Type :=
  Quotient (Setoid.ker fun e : {e // e ∈ rPlusL ∧ conjCP2 e.1 ≠ e.1} =>
    ({e.1, (conjCP2 e.1.1, bundleInvolution e.1.2)} :
      Set (ℙ ℂ (Fin 3 → ℂ) × (ℝ × (Fin 3 → ℂ)))))

/-- The topology of the quotient bundle: the quotient topology from the cone, the points
`(v, t, w)` of `(ℂ³ ∖ 0) × ℝ × ℂ³` with `w ∈ ℂv` over non-real lines.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-quotient-orbifold-connection-a-on-s-4-rp-2-with-1-8. -/
instance : TopologicalSpace QuotientBundle :=
  .coinduced (fun e : {e : {v : Fin 3 → ℂ // v ≠ 0} × ℝ × (Fin 3 → ℂ) //
      (Projectivization.mk' ℂ e.1, e.2) ∈ rPlusL ∧
        conjCP2 (Projectivization.mk' ℂ e.1) ≠ Projectivization.mk' ℂ e.1} =>
    (Quotient.mk'' ⟨(Projectivization.mk' ℂ e.1.1, e.1.2), e.2⟩ : QuotientBundle)) inferInstance

/-- The bundle projection `QuotientBundle → S⁴ ∖ RP²`, `[ℓ, t, v] ↦ [ℓ]`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-quotient-orbifold-connection-a-on-s-4-rp-2-with-1-8. -/
def QuotientBundle.proj : QuotientBundle → (rp2Locusᶜ : Set CP2ModConj) :=
  Quotient.lift (fun e => ⟨Quotient.mk'' e.1.1, by
      rintro ⟨x, hx, hxe⟩
      have h := Set.ext_iff.1 (Setoid.ker_def.1 (Quotient.eq''.1 hxe)) e.1.1
      simp only [hx, Set.mem_insert_iff, Set.mem_singleton_iff, or_self, true_or, iff_true] at h
      exact e.2.2 (by rw [h, hx])⟩)
    fun e e' h => Subtype.ext <| Quotient.sound' <| by
      have h' := congrArg (Prod.fst '' ·) (Setoid.ker_def.1 h)
      simp only [Set.image_insert_eq, Set.image_singleton] at h'
      exact Setoid.ker_def.2 h'

open scoped ContDiff in
/-- The connection `A_{CP̄²}` on `R ⊕ L`, pulled back to the cone `ℂ³ ∖ 0`: the trivial connection
on `R` and the projection `π_v w = (⟨v, w⟩ / ⟨v, v⟩) v` of the trivial connection on `L ⊆ ℂ³`, so
`∇_X s = (d s_R (X), π_v (d s_L (X)))` at `v` (`⟨v, w⟩ = Σ v̄ᵢ wᵢ`), on sections `s` smooth on the
cone.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-quotient-orbifold-connection-a-on-s-4-rp-2-with-1-8,
qt-ex-the-unique-anti-self-dual-so-3-connection-on-cp-2-with-1-4. -/
def cp2Connection (s : {s : (Fin 3 → ℂ) → ℝ × (Fin 3 → ℂ) // ContDiffOn ℝ ∞ s {v | v ≠ 0}})
    (v X : Fin 3 → ℂ) : ℝ × (Fin 3 → ℂ) :=
  (fderiv ℝ (fun w => (s.1 w).1) v X,
    (star v ⬝ᵥ fderiv ℝ (fun w => (s.1 w).2) v X / star v ⬝ᵥ v) • v)

open scoped ContDiff in
/-- The quotient orbifold connection `A` on `S⁴ ∖ RP²` (`κ = 1/8`): `A_{CP̄²}` acting on sections of
the quotient bundle, i.e. sections `s` of `R ⊕ L` over the cone, smooth on the cone, with
`s(v̄) = τ(s(v))` for the lifted involution `τ`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.7, p. 22, unnumbered.
Catalogue: qt-con-the-quotient-orbifold-connection-a-on-s-4-rp-2-with-1-8. -/
def quotientConnection (s : {s : (Fin 3 → ℂ) → ℝ × (Fin 3 → ℂ) // ContDiffOn ℝ ∞ s {v | v ≠ 0} ∧
    ∀ v, (s v).2 ∈ ℂ ∙ v ∧ s (star v) = bundleInvolution (s v)}) (v X : Fin 3 → ℂ) :
    ℝ × (Fin 3 → ℂ) :=
  cp2Connection ⟨s.1, s.2.1⟩ v X

end

end InstantonFloer
