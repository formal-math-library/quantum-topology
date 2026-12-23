/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Canon.Lemmas.KTheory.CompactFrameTwisting
import Canon.Lemmas.KTheory.FlatTwisting
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.TwistingTorsion
import Canon.Lemmas.KTheory.UnitalSections
import Canon.Lemmas.FurtherNotions.CrossedProduct.TwistedK

/-!
# Tests for `Canon.KTheory.Twisting`

General facts, for any twisting: the bundle of frames maps onto the base; its fibres are copies
of the projective unitary group, as two unitary operators move a frame to the same frame
exactly when they differ by a scalar; the action of the unitary group is never free, so that a
principal bundle for the unitary group is not a twisting; a projective representation by which the
group moves a frame is continuous; the evaluation at a frame identifies
the fibre of the bundle of algebras with the algebra of operators; the sections form a module
over the bounded continuous functions of the base; the class of the free module of rank one is
not in the twisted `K`-group, and the class of an idempotent section fixed by the group is.
When the algebra of sections has a unit, for a Hilbert space of finite dimension over a compact
base, the twisted `K`-group is the equivariant `K_0` of the algebra of sections itself.

For every compact group the twisted `K`-group is the `K_0` of the crossed product of the group with
the algebra of sections.

A bundle with fibres isomorphic to `ℂ` is the product bundle: its frames map bijectively to
the base.  Bundles of `n × n` matrix algebras: the unitary operators of determinant one are
transitive on the fibres of the bundle of frames, and those fixing a frame are the `n`-th roots of
unity; over a fixed point of the base the group moves a frame through operators of determinant one
that multiply up to `n`-th roots of unity, so that the obstruction to moving it through a
representation is killed by `n`.

The trivial bundle `X × K(H)` on which the group acts through a projective unitary
representation `s`: its sections vanishing at infinity are the continuous functions from `X` to
the compact operators vanishing at infinity, on which `g` acts by
`f ↦ (x ↦ s(g⁻¹)⁻¹ f(g⁻¹ x) s(g⁻¹))`; the algebra of sections over a compact space has a unit
only when the Hilbert space has finite dimension, and then the class of the unit section in the
twisted `K`-group has infinite order.

Two examples: the trivial twisting, for the trivial representation, in which the group moves
the frames through the base alone, and the twisting of the Pauli matrices `X^a Z^b` of the
four-group `{±1} × {±1}` on `ℂ²`, which does not come from a representation.

Two twistings that are not products of the base with the frames in their usual topology.  Over
the circle of four points, the flat bundle whose holonomy is the conjugation with a unitary
operator that is not a scalar is a product over the complement of each closed point and has
no global section.  Over a point, on a Hilbert space of infinite dimension, the frames with
the topology of the convergence at each compact operator form a twisting in which the
conjugates `u⁻¹ T u` of the shift `T`, a bounded operator that is not compact, do not depend
continuously on the frame.
-/

namespace KTheory.TwistingSanity

open EquivariantIdempotent equivariantK0

section general

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The bundle of frames of a twisting maps onto the base. -/
theorem surjective_proj : Function.Surjective τ.proj :=
  τ.surjective_proj

/-- Two unitary operators move a frame to the same frame exactly when they differ by a scalar:
the fibres of the bundle of frames are copies of the projective unitary group. -/
theorem act_eq_act_iff (p : P) (u v : unitary (H →L[ℂ] H)) :
    τ.act p u = τ.act p v ↔ ∃ z : ℂ, (u : H →L[ℂ] H) = z • (v : H →L[ℂ] H) :=
  τ.act_eq_act_iff p u v

/-- The projection of the bundle of frames is an open map: the frames are not a discrete space
lying over the base. -/
theorem isOpenMap_proj : IsOpenMap τ.proj :=
  τ.isOpenMap_proj

/-- The unitary group, with the norm topology, acts jointly continuously on the frames. -/
theorem continuous_act : Continuous fun q : P × unitary (H →L[ℂ] H) => τ.act q.1 q.2 :=
  τ.continuous_act

/-- Each fibre of the bundle of frames is homeomorphic to the projective unitary group with the
topology of the convergence at each compact operator, compatibly with the action. -/
theorem exists_homeomorph_fibre (x : X) :
    ∃ φ : τ.proj ⁻¹' {x} ≃ₜ Frame H, ∀ (p : τ.proj ⁻¹' {x}) (u : unitary (H →L[ℂ] H)),
      φ ⟨τ.act p.1 u, (τ.proj_act p.1 u).trans p.2⟩ = (φ p).act u :=
  τ.exists_homeomorph_fibre x

/-- The group acts jointly continuously: if it moves a frame through unitary operators `s g`, which
then are a projective representation, then `s` is continuous for the topology of the projective
unitary group, that of the convergence at each compact operator. -/
theorem continuous_conj_of_smul_eq_act (p : P) (s : G → unitary (H →L[ℂ] H))
    (hs : ∀ g, g • p = τ.act p (s g)) {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    Continuous fun g => star (s g : H →L[ℂ] H) * T * s g := by
  obtain ⟨φ, hφ⟩ := τ.exists_homeomorph_fibre (τ.proj p)
  obtain ⟨w, hw⟩ := (φ ⟨p, rfl⟩).2
  have hc : IsCompactOperator (w * T * star w : H →L[ℂ] H) :=
    (hT.clm_comp (w : H →L[ℂ] H)).comp_clm (star w : H →L[ℂ] H)
  have hp (g : G) : τ.proj (g • p) = τ.proj p := (hs g).symm ▸ τ.proj_act p (s g)
  refine ((Frame.continuous_apply hc).comp (φ.continuous.comp ((τ.continuous_smul.comp
    (continuous_id.prodMk continuous_const)).subtype_mk hp))).congr fun g => ?_
  have h : φ ⟨g • p, hp g⟩ = (φ ⟨p, rfl⟩).act (s g) :=
    (congrArg φ (Subtype.ext (hs g))).trans (hφ ⟨p, rfl⟩ (s g))
  have hw1 : star (w : H →L[ℂ] H) * w = 1 := Unitary.star_mul_self_of_mem w.2
  have hT' : (φ ⟨p, rfl⟩).1 (w * T * star w : H →L[ℂ] H) = T := by
    rw [hw]
    calc star (w : H →L[ℂ] H) * (w * T * star (w : H →L[ℂ] H)) * w
        = star (w : H →L[ℂ] H) * w * T * (star (w : H →L[ℂ] H) * w) := by simp only [mul_assoc]
      _ = T := by rw [hw1, one_mul, mul_one]
  exact (congrArg (fun ψ : Frame H => ψ.1 (w * T * star w : H →L[ℂ] H)) h).trans
    ((Frame.act_apply _ _ _).trans (by rw [hT']))

/-- Near each point of the base there is a continuous section of the bundle of frames. -/
theorem exists_section (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ σ : X → P,
    ContinuousOn σ U ∧ ∀ y ∈ U, τ.proj (σ y) = y :=
  τ.exists_section x

/-- The action of the unitary group on the frames is not free: a principal bundle for the
unitary group is not the bundle of frames of a twisting. -/
theorem exists_ne_one_act_eq_self :
    ∃ u : unitary (H →L[ℂ] H), u ≠ 1 ∧ ∀ p, τ.act p u = p :=
  τ.exists_ne_one_act_eq_self

/-- The evaluation at a frame `p` identifies the fibre over `τ.proj p` of the bundle of algebras
with the algebra of the operators of `H`: each operator `T` is the value at `p` of exactly one
function `a` on the fibre with `a (q u) = u⁻¹ a(q) u`. -/
theorem existsUnique_fibre_function (p : P) (T : H →L[ℂ] H) :
    ∃! a : {q : P // τ.proj q = τ.proj p} → (H →L[ℂ] H), a ⟨p, rfl⟩ = T ∧
      ∀ (q : {q : P // τ.proj q = τ.proj p}) (u : unitary (H →L[ℂ] H)),
        a ⟨τ.act q.1 u, (τ.proj_act q.1 u).trans q.2⟩ = star (u : H →L[ℂ] H) * a q * u :=
  τ.existsUnique_fibre_function p T

/-- The product of a section vanishing at infinity with a bounded continuous function on the
base is a section vanishing at infinity. -/
theorem smul_comp_proj_mem_sectionAlgebra (φ : X → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ x, ‖φ x‖ ≤ C) {f : P → H →L[ℂ] H} (hf : f ∈ τ.sectionAlgebra) :
    (fun p => φ (τ.proj p) • f p) ∈ τ.sectionAlgebra :=
  τ.smul_comp_proj_mem_sectionAlgebra φ hφ C hC hf

/-- The sections vanish at infinity: if a section has norm one at every frame, then the base
is compact. -/
theorem compactSpace_of_norm_eq_one (f : τ.sectionAlgebra) (h : ∀ p, ‖f.1 p‖ = 1) :
    CompactSpace X :=
  τ.compactSpace_of_norm_eq_one f h

/-- The group acts on the sections by translation: `(g f) (p) = f (g⁻¹ p)`. -/
theorem translate_apply (g : G) (f : τ.sectionAlgebra) (p : P) :
    (τ.translate g f).1 p = f.1 (g⁻¹ • p) :=
  rfl

/-- The translate by `g` of a section that vanishes off a set `K` of the base vanishes off
`g K`: the group moves the sections along its action on the base. -/
theorem translate_apply_eq_zero (g : G) (f : τ.sectionAlgebra) (K : Set X)
    (h : ∀ p, τ.proj p ∉ K → f.1 p = 0) (p : P) (hp : τ.proj p ∉ (fun x => g • x) '' K) :
    (τ.translate g f).1 p = 0 :=
  τ.translate_apply_eq_zero g f K h p hp

/-- On the algebra of sections with a unit adjoined the group acts through its action on the
sections. -/
theorem action_inr (g : G) (f : τ.sectionAlgebra) :
    τ.action g (f : Unitization ℂ τ.sectionAlgebra) = (τ.translate g f : τ.sectionAlgebra) :=
  τ.action_inr g f

/-- The class of the free module of rank one over the sections with a unit adjoined is not in
the twisted `K`-group: its rank is one, not zero. -/
theorem of_ofRep_one_notMem_twistedK [IsTopologicalGroup G] [CompactSpace G] :
    of (ofRep τ.action (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const) ∉ τ.twistedK :=
  τ.of_ofRep_one_notMem_twistedK

/-- The class of an idempotent section that the group leaves fixed lies in the twisted
`K`-group. -/
theorem of_idempotentOfSection_mem_twistedK [IsTopologicalGroup G] [CompactSpace G]
    (e : τ.sectionAlgebra) (he : e * e = e) (hinv : ∀ g, τ.translate g e = e) :
    of (τ.idempotentOfSection e he hinv) ∈ τ.twistedK :=
  τ.of_idempotentOfSection_mem_twistedK e he hinv

/-- For a Hilbert space of finite dimension over a compact base the algebra of sections has a
unit, and the twisted `K`-group is the equivariant `K_0` of that algebra: the sections form a
subalgebra `A` with unit of the algebra of all functions on the frames, on which the group acts
by translation; `z + f ↦ z 1 + f` is an equivariant map `π` of algebras from the sections with a
new unit adjoined to `A`; and the map that `π` induces on the equivariant `K_0` restricts to an
isomorphism from the twisted `K`-group onto the equivariant `K_0` of `A`. -/
theorem exists_subalgebra_addEquiv_twistedK [IsTopologicalGroup G] [CompactSpace G]
    [FiniteDimensional ℂ H] [CompactSpace X] :
    ∃ (A : Subalgebra ℂ (P → H →L[ℂ] H)) (β : G →* (A →ₐ[ℂ] A))
      (π : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] A) (hπ : ∀ g r, π (τ.action g r) = β g (π r))
      (φ : equivariantK0 β ≃+ τ.twistedK),
      (∀ f, f ∈ A ↔ f ∈ τ.sectionAlgebra) ∧ (∀ g (a : A) p, (β g a).1 p = a.1 (g⁻¹ • p)) ∧
      (∀ r p, (π r).1 p = r.fst • (1 : H →L[ℂ] H) + r.snd.1 p) ∧
      ∀ x : τ.twistedK, φ.symm x = equivariantK0.map π hπ (x : equivariantK0 τ.action) :=
  τ.exists_subalgebra_addEquiv_twistedK

/-- A bundle of algebras with fibres isomorphic to `ℂ` is the product bundle: for a Hilbert
space of dimension one, the projection of the bundle of frames is a bijection onto the base. -/
theorem bijective_proj_of_finrank_eq_one (h : Module.finrank ℂ H = 1) :
    Function.Bijective τ.proj :=
  τ.bijective_proj_of_finrank_eq_one h

/-- A bundle of `n × n` matrix algebras: for a Hilbert space of finite dimension, two frames
over the same point differ by a unitary operator of determinant one. -/
theorem exists_det_eq_one_act_eq [FiniteDimensional ℂ H] (p q : P) (h : τ.proj p = τ.proj q) :
    ∃ u : unitary (H →L[ℂ] H),
      LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 ∧ τ.act p u = q :=
  τ.exists_det_eq_one_act_eq p q h

/-- For a Hilbert space of finite dimension `n`, the unitary operators of determinant one that
fix a frame are the `n`-th roots of unity: the bundle of frames is a principal bundle for the
special unitary group modulo the roots of unity. -/
theorem act_eq_self_and_det_eq_one_iff [FiniteDimensional ℂ H] (p : P)
    (u : unitary (H →L[ℂ] H)) :
    (τ.act p u = p ∧ LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1) ↔
      ∃ z : ℂ, z ^ Module.finrank ℂ H = 1 ∧ (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) :=
  τ.act_eq_self_and_det_eq_one_iff p u

/-- For a Hilbert space of finite dimension `n` and a frame `p` over a fixed point of the base,
the group moves `p` through unitary operators `s g` of determinant one that multiply up to
`n`-th roots of unity, `s (g h) = ζ (s g) (s h)` with `ζ^n = 1`: the obstruction to moving the
frame through a representation is killed by `n`. -/
theorem exists_det_eq_one_smul_eq_act [FiniteDimensional ℂ H] (p : P)
    (hp : ∀ g : G, g • τ.proj p = τ.proj p) :
    ∃ s : G → unitary (H →L[ℂ] H),
      (∀ g, LinearMap.det ((s g : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 ∧ g • p = τ.act p (s g)) ∧
      ∀ g h, ∃ ζ : ℂ, ζ ^ Module.finrank ℂ H = 1 ∧
        (s (g * h) : H →L[ℂ] H) = ζ • ((s g : H →L[ℂ] H) * (s h : H →L[ℂ] H)) :=
  τ.exists_det_eq_one_smul_eq_act p hp

end general

section crossedProduct

open MeasureTheory FurtherNotions.CrossedProduct

universe u v w

variable {G : Type u} {X : Type*} {H : Type v} {P : Type w} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- **The theorem of Green and Julg.** The twisted `K`-group is the `K_0` of the crossed product of
the group with the algebra of sections: the `C^*`-algebra `B` in which the continuous functions from
the group to the sections are dense, with the convolution `t ↦ ∫ f(s) s(h(s⁻¹ t)) ds` as product
and `t ↦ t(f(t⁻¹)^*)` as involution. -/
theorem nonempty_crossedProduct_addEquiv_twistedK {B : Type*} [NonUnitalCStarAlgebra B]
    {j : C(G, τ.Sections) →L[ℂ] B} (hj : Function.Injective j) (hd : DenseRange j)
    (hm : ∀ f h k : C(G, τ.Sections),
      (∀ t, k t = ∫ s, f s * τ.sectionsAction.toFun s (h (s⁻¹ * t)) ∂μ) → j k = j f * j h)
    (hs : ∀ f k : C(G, τ.Sections), (∀ t, k t = τ.sectionsAction.toFun t (star (f t⁻¹))) →
      j k = star (j f)) : Nonempty ((trivialAction B).k0 ≃+ τ.twistedK) := by
  obtain rfl : μ = AlgAction.probHaar G := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  exact IsCrossedProduct.nonempty_addEquiv_twistedK (j := j)
    ⟨⟨fun f h => hm f h _ fun _ => rfl, fun f => hs f _ fun _ => rfl⟩, hj, hd⟩

/-- The crossed product exists. -/
theorem exists_crossedProduct :
    ∃ (B : Type max u v w) (_ : NonUnitalCStarAlgebra B) (j : C(G, τ.Sections) →L[ℂ] B),
      Function.Injective j ∧ DenseRange j ∧
      (∀ f h k : C(G, τ.Sections),
        (∀ t, k t = ∫ s, f s * τ.sectionsAction.toFun s (h (s⁻¹ * t)) ∂μ) → j k = j f * j h) ∧
      ∀ f k : C(G, τ.Sections), (∀ t, k t = τ.sectionsAction.toFun t (star (f t⁻¹))) →
        j k = star (j f) := by
  obtain rfl : μ = AlgAction.probHaar G := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  obtain ⟨B, hB, j, hj⟩ := exists_isCrossedProduct_sections τ
  refine ⟨B, hB, j, hj.injective, hj.denseRange, fun f h k hk => ?_, fun f k hk => ?_⟩
  · rw [← hj.map_convolve]
    exact congrArg j (ContinuousMap.ext hk)
  · rw [← hj.map_involution]
    exact congrArg j (ContinuousMap.ext hk)

end crossedProduct

/-! ### The trivial bundle with the action of a projective representation -/

section projective

variable {G X H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (s : ProjectiveRep G H)
  (hs : Continuous fun q : G × Frame H => q.2.conj (s.1 q.1))

/-- The sections vanishing at infinity of the trivial bundle `X × K(H)` are the functions
`(x, ψ) ↦ ψ (f₀ x)` for the continuous functions `f₀` from `X` to the compact operators that
vanish at infinity: the algebra `C₀(X, K(H))`. -/
theorem mem_sectionAlgebra_iff (f : s.Frames X → H →L[ℂ] H) :
    f ∈ (s.twisting hs).sectionAlgebra ↔ ∃ f₀ : X → H →L[ℂ] H, Continuous f₀ ∧
      (∀ x, IsCompactOperator (f₀ x)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → ‖f₀ x‖ < ε) ∧
      f = fun p => p.2.1 (f₀ p.1) :=
  s.mem_sectionAlgebra_iff hs f

/-- In these terms the group acts on the sections by
`(g f) (x) = s(g⁻¹)⁻¹ f (g⁻¹ x) s(g⁻¹)`. -/
theorem translate_apply_one (g : G) (f : (s.twisting hs).sectionAlgebra) (x : X) :
    ((s.twisting hs).translate g f).1 (x, Frame.one) =
      star (s.1 g⁻¹ : H →L[ℂ] H) * f.1 (g⁻¹ • x, Frame.one) * (s.1 g⁻¹ : H →L[ℂ] H) :=
  s.translate_apply_one hs g f x

/-- Over a compact space that is not empty, the algebra of sections has a unit only when the
Hilbert space has finite dimension. -/
theorem finiteDimensional_of_exists_unit [CompactSpace X] [Nonempty X]
    (h : ∃ e : (s.twisting hs (X := X)).sectionAlgebra, ∀ f, e * f = f) :
    FiniteDimensional ℂ H :=
  s.finiteDimensional_of_exists_unit hs h

/-- For a Hilbert space of finite dimension and a compact space, the class of the unit section
lies in the twisted `K`-group. -/
theorem unitClass_mem_twistedK [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℂ H]
    [CompactSpace X] : s.unitClass hs (X := X) ∈ (s.twisting hs).twistedK :=
  s.unitClass_mem_twistedK hs

/-- The trace at a frame takes the class of the unit section to the dimension of the Hilbert
space. -/
theorem traceHom_unitClass [FiniteDimensional ℂ H] [CompactSpace X] (p : s.Frames X) :
    traceHom ((s.twisting hs).traceAt p) ((s.twisting hs).traceAt_mul_comm p)
      (s.unitClass hs) = (Module.finrank ℂ H : ℂ) :=
  s.traceHom_unitClass hs p

/-- No multiple of the class of the unit section is zero, over a space that is not empty: the
twisted `K`-group contains a copy of `ℤ`. -/
theorem nsmul_unitClass_ne_zero [FiniteDimensional ℂ H] [CompactSpace X] [Nonempty X]
    {k : ℕ} (hk : k ≠ 0) : k • s.unitClass hs (X := X) ≠ 0 :=
  s.nsmul_unitClass_ne_zero hs hk

/-- The trivial twisting comes from a representation, the trivial one: over a fixed point of
the base, each element of the group moves a frame as the identity operator does. -/
theorem smul_eq_trivialTwisting_act (g : G) (p : (trivialProjectiveRep G H).Frames X)
    (hp : g • p.1 = p.1) : g • p = (trivialTwisting G X H).act p 1 := by
  rw [(trivialTwisting G X H).act_one, KTheory.smul_trivialTwisting, hp]
  rfl

end projective

/-- In the trivial twisting the group moves the frames through the base alone. -/
theorem smul_trivialTwisting {G X H : Type*} [Group G] [MulAction G X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (g : G) (p : (trivialProjectiveRep G H).Frames X) :
    g • p = (g • p.1, p.2) :=
  KTheory.smul_trivialTwisting g p

/-! ### The twisting of the Pauli matrices -/

section pauli

variable (X : Type*) [TopologicalSpace X] [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X]

/-- The twisting of the Pauli matrices does not come from a representation: no frame is moved
by the four-group through a homomorphism to the unitary group. -/
theorem not_exists_smul_eq_pauliTwisting_act (p : pauliProjectiveRep.Frames X) :
    ¬ ∃ φ : ℤˣ × ℤˣ →* unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∀ g, g • p = (pauliTwisting X).act p (φ g) :=
  KTheory.not_exists_smul_eq_pauliTwisting_act X p

/-- Over a compact space that is not empty, the twisted `K`-group of the twisting of the Pauli
matrices has an element of infinite order, the class of the unit section, of trace `2`. -/
theorem nsmul_unitClass_pauli_ne_zero [CompactSpace X] [Nonempty X] {k : ℕ} (hk : k ≠ 0) :
    pauliProjectiveRep.unitClass pauliProjectiveRep.continuous_conj_of_discreteTopology
        (X := X) ∈ (pauliTwisting X).twistedK ∧
      k • pauliProjectiveRep.unitClass pauliProjectiveRep.continuous_conj_of_discreteTopology
        (X := X) ≠ 0 :=
  ⟨pauliProjectiveRep.unitClass_mem_twistedK _, pauliProjectiveRep.nsmul_unitClass_ne_zero _ hk⟩

end pauli

/-! ### Twistings that are not products -/

section nonproduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- A twisting is a product locally, and need not be one globally.  The circle of four points
has two closed points and two open points, each closed point lying in the closure of each
open point.  Over it, for a unitary operator `g` that is not a scalar, the flat bundle that is
the product bundle over the complement of each closed point, glued over the two open points
by the identity and by the conjugation with `g`, is a twisting; its frames are the pairs `p`
of a point and a frame `T ↦ w⁻¹ T w`.  It has no global section `σ` for which the functions
`σ(x) u ↦ u⁻¹ T u` are continuous. -/
theorem exists_twisting_not_exists_section (g : unitary (H →L[ℂ] H))
    (hg : ¬ ∃ z : ℂ, (g : H →L[ℂ] H) = z • (1 : H →L[ℂ] H)) :
    ∃ τ : CompactOperatorBundle Unit FourPointCircle H (FlatFrame H g),
      (∀ p, τ.proj p = p.point) ∧ (∀ p u, τ.act p u = p.act u) ∧
      ¬ ∃ σ : FourPointCircle → FlatFrame H g, Continuous σ ∧ (∀ x, τ.proj (σ x) = x) ∧
        ∀ T : H →L[ℂ] H, IsCompactOperator T → ∃ c : FlatFrame H g → H →L[ℂ] H,
          Continuous c ∧ ∀ (x : FourPointCircle) (u : unitary (H →L[ℂ] H)),
            c (τ.act (σ x) u) = star (u : H →L[ℂ] H) * T * u :=
  exists_compactOperatorBundle_not_exists_section g hg

/-- The local triviality of a twisting concerns the compact operators alone.  On a Hilbert
space of infinite dimension, one with an orthonormal sequence `e`, there is a twisting over a
point and a bounded operator `T`, the shift along `e`, such that no continuous
function `c` on the frames satisfies `c (p u) = u⁻¹ T u` for all unitary `u`, whatever the
frame `p`. -/
theorem exists_twisting_not_exists_continuous_conj (e : ℕ → H) (he : Orthonormal ℂ e) :
    ∃ (τ : CompactOperatorBundle ℤˣ Unit H ((trivialProjectiveRep ℤˣ H).Frames Unit))
      (T : H →L[ℂ] H), ∀ p : (trivialProjectiveRep ℤˣ H).Frames Unit,
        ¬ ∃ c : (trivialProjectiveRep ℤˣ H).Frames Unit → H →L[ℂ] H, Continuous c ∧
        ∀ u : unitary (H →L[ℂ] H), c (τ.act p u) = star (u : H →L[ℂ] H) * T * u :=
  exists_compactOperatorBundle_not_exists_continuous_conj he

end nonproduct

end KTheory.TwistingSanity
