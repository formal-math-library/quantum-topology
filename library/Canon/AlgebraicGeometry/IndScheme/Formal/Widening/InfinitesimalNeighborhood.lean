import Canon.AlgebraicGeometry.IndScheme.Formal
import Mathlib.RingTheory.DualNumber

universe u

namespace InfinitesimalNeighborhoodWidening

open CategoryTheory Opposite TypeCat AlgebraicGeometry

/-- The affine line `𝔸¹` as a prestack, `S ↦ Γ(S, O_S)`.

See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
noncomputable abbrev line : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  AffineScheme.Γ ⋙ forget CommRingCat

/-- The squaring map `sq : 𝔸¹ → 𝔸¹`, `a ↦ a²`: a map of prestacks whose source is not the point.

See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
noncomputable def sq : line.{u} ⟶ line.{u} where
  app S := ↾fun a : AffineScheme.Γ.obj S => a ^ 2
  naturality S S' g := by
    ext a
    change ((AffineScheme.Γ.map g).hom a) ^ 2 = (AffineScheme.Γ.map g).hom (a ^ 2)
    exact (map_pow (AffineScheme.Γ.map g).hom a 2).symm

/-- The unit `0 : pt → 𝔸¹` of the additive group `𝔾ₐ = 𝔸¹` (the printed case).

See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
noncomputable def zero : (Functor.const AffineScheme.{u}ᵒᵖ).obj PUnit.{u + 1} ⟶ line.{u} where
  app S := ↾fun _ => (0 : AffineScheme.Γ.obj S)
  naturality S S' g := by
    ext
    exact (map_zero (AffineScheme.Γ.map g).hom).symm

/-- The instance, evaluated: every section `a ∈ Γ(S, O_S)` with `aⁿ⁺¹ = 0` lies in the `n`-th
infinitesimal neighbourhood of the squaring map `sq : 𝔸¹ → 𝔸¹` (take `J = (a)`; on every `T`
killing `J` the pull-back of `a` is `0 = 0²`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
theorem mem_infinitesimalNeighborhood_sq {S : AffineScheme.{u}ᵒᵖ} (n : ℕ) (a : line.obj S)
    (ha : a ^ (n + 1) = 0) :
    a ∈ (AffineScheme.infinitesimalNeighborhood sq n).obj S := by
  refine ⟨Ideal.span {a}, by rw [Ideal.span_singleton_pow, ha, Ideal.span_singleton_eq_bot],
    fun T g hg => ⟨0, ?_⟩⟩
  have h0 : AffineScheme.Γ.map g.op a = 0 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot] at hg
    exact hg
  change (0 : AffineScheme.Γ.obj (op T)) ^ 2 = AffineScheme.Γ.map g.op a
  rw [h0, zero_pow two_ne_zero]

/-- The source's assumption fails of the instance, at universe level `0`: the source `𝔸¹` of `sq`
is not the point
prestack (the unit of a group prestack has the point as its source), since over `Spec ℤ` the
sections `0` and `1` of `𝔸¹` differ.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
theorem not_nonempty_line_iso_point :
    ¬ Nonempty (line.{0} ≅ (Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1}) := by
  rintro ⟨e⟩
  let S : AffineScheme.{0}ᵒᵖ := op (AffineScheme.of (Spec (CommRingCat.of ℤ)))
  have hinj : Function.Injective (e.hom.app S) :=
    ((isIso_iff_bijective (e.hom.app S)).1 inferInstance).1
  have h01 : (0 : AffineScheme.Γ.obj S) = 1 := hinj (Subsingleton.elim (α := PUnit.{1}) _ _)
  have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom h01
  exact zero_ne_one ((map_zero _).symm.trans (h.trans (map_one _)))

/-- In the dual numbers `ℚ[ε]` the element `ε` is not a square.

See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
theorem sq_ne_eps (d : DualNumber ℚ) : d ^ 2 ≠ DualNumber.eps := by
  intro h
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  rw [pow_two, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_self_eq_zero] at h1
  rw [pow_two, TrivSqZeroExt.snd_mul, DualNumber.snd_eps, h1] at h2
  simp at h2

/-- A test object whose ring of sections is isomorphic to `ℚ[ε]` (in the opposite of affine
schemes).

See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
noncomputable abbrev dualPoint : AffineScheme.{0}ᵒᵖ :=
  AffineScheme.Γ.objPreimage (CommRingCat.of (DualNumber ℚ))

/-- The section `ε` of `𝔸¹` over `Spec ℚ[ε]`.

See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
noncomputable def eps : line.obj dualPoint :=
  (AffineScheme.Γ.objObjPreimageIso (CommRingCat.of (DualNumber ℚ))).inv.hom DualNumber.eps

/-- Not degenerate: over `Spec ℚ[ε]` the section `ε` lies in the `(n + 1)`-th infinitesimal
neighbourhood of `sq` for every `n`, but not in the image of `sq` (it is not a square), so none of
these neighbourhoods is contained in the image.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
theorem eps_mem_infinitesimalNeighborhood_sq_not_mem_range (n : ℕ) :
    eps ∈ (AffineScheme.infinitesimalNeighborhood sq (n + 1)).obj dualPoint ∧
      eps ∉ Set.range (sq.app dualPoint) := by
  let e := AffineScheme.Γ.objObjPreimageIso (CommRingCat.of (DualNumber ℚ))
  refine ⟨mem_infinitesimalNeighborhood_sq (n + 1) eps ?_, ?_⟩
  · change e.inv.hom DualNumber.eps ^ (n + 1 + 1) = 0
    rw [← map_pow, pow_succ, pow_succ, mul_assoc, DualNumber.eps_mul_eps, mul_zero, map_zero]
  · rintro ⟨c, hc⟩
    change c ^ 2 = e.inv.hom DualNumber.eps at hc
    have h := congrArg e.hom.hom hc
    rw [map_pow, ← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply] at h
    exact sq_ne_eps (e.hom.hom c) h

/-- The printed case given back: every section `a` with `aⁿ⁺¹ = 0` lies in the `n`-th
infinitesimal neighbourhood of the unit `0 : pt → 𝔾ₐ` of the additive group.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
theorem mem_infinitesimalNeighborhood_zero {S : AffineScheme.{u}ᵒᵖ} (n : ℕ) (a : line.obj S)
    (ha : a ^ (n + 1) = 0) :
    a ∈ (AffineScheme.infinitesimalNeighborhood zero n).obj S := by
  refine ⟨Ideal.span {a}, by rw [Ideal.span_singleton_pow, ha, Ideal.span_singleton_eq_bot],
    fun T g hg => ⟨PUnit.unit, ?_⟩⟩
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot] at hg
  exact hg.symm

end InfinitesimalNeighborhoodWidening
