import Canon.AlgebraicGeometry.Adic.LocusQuotient
import Canon.AlgebraicGeometry.Perfectoid.SpaceOverFq
import Canon.Lemmas.FarguesFontaine.RamifiedFrobenius
import Mathlib.NumberTheory.LocalField.Basic

/-!
# The relative Fargues–Fontaine curve

For a nonarchimedean local field `E` with residue field `k = 𝔽_q` and an affinoid perfectoid space
`S = Spa(R, R⁺)` over `k`, the curve `X_{S,E}` is `Y_{S,E} / φ^ℤ`, where `Y_{S,E}` is the locus
`π[ϖ] ≠ 0` of `Spa W_{O_E}(R⁺)` and `φ` comes from the `q`-th power map of `R⁺`.

The file first gives, for an automorphism of a Huber pair preserving such a locus, the presheaf of
invariant sections on the orbit space, the valuation of each orbit and the structure map from the
fractions of a fixed ring.
-/

noncomputable section

open ValuativeRel TensorProduct WittVector

namespace Spa.LocusAutomorphism

open CategoryTheory Opposite TopologicalSpace Topology StalkValuation

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A} {u : A}
  (g : LocusAutomorphism P u)

/-- The `Φ`-invariant sections over the preimage of `W`: families `f p ∈ A⟨T/s⟩` over the adapted
presentations `p = (T, s)` inside it, compatible along continuous `A`-algebra maps over inclusions
of rational subsets and along continuous `Φ`-semilinear maps `A⟨p⟩ → A⟨q⟩` for `φ(U(q)) ⊆ U(p)`. -/
def invariantSections (W : Set g.OrbitSpace) : Subring (∀ p : g.Index W, p.1.CompletedRing) where
  carrier := {f | ∀ (p q : g.Index W) (ψ : p.1.CompletedRing →+* q.1.CompletedRing), Continuous ψ →
    ((rationalOpen P q.1.T q.1.s ⊆ rationalOpen P p.1.T p.1.s ∧
        ψ.comp p.1.toCompletedRing = q.1.toCompletedRing) ∨
      (g.pullback '' rationalOpen P q.1.T q.1.s ⊆ rationalOpen P p.1.T p.1.s ∧
        ψ.comp p.1.toCompletedRing = q.1.toCompletedRing.comp (g.toRingEquiv : A →+* A))) →
    ψ (f p) = f q}
  mul_mem' ha hb p q ψ hψ h := by
    simp only [Pi.mul_apply, map_mul, ha p q ψ hψ h, hb p q ψ hψ h]
  one_mem' p q ψ _ _ := by simp only [Pi.one_apply, map_one]
  add_mem' ha hb p q ψ hψ h := by
    simp only [Pi.add_apply, map_add, ha p q ψ hψ h, hb p q ψ hψ h]
  zero_mem' p q ψ _ _ := by simp only [Pi.zero_apply, map_zero]
  neg_mem' ha p q ψ hψ h := by simp only [Pi.neg_apply, map_neg, ha p q ψ hψ h]

/-- Restriction of invariant sections to a smaller set of orbits. -/
def restrict {W W' : Set g.OrbitSpace} (h : W' ⊆ W) :
    g.invariantSections W →+* g.invariantSections W' where
  toFun f := ⟨fun p => f.1 ⟨p.1, p.2.1, p.2.2.trans (g.preimage_mono h)⟩,
    fun p q ψ hψ hh => f.2 ⟨p.1, p.2.1, p.2.2.trans (g.preimage_mono h)⟩
      ⟨q.1, q.2.1, q.2.2.trans (g.preimage_mono h)⟩ ψ hψ hh⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of topological rings `W ↦ 𝒪_Y(π⁻¹W)^{φ = 1}` on the orbit space. -/
def presheaf : TopCat.Presheaf TopCommRingCat.{u} (TopCat.of g.OrbitSpace) where
  obj W := TopCommRingCat.of (g.invariantSections W.unop)
  map {W W'} i := ⟨g.restrict i.unop.le, by
    refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
    exact (continuous_apply (⟨p.1, p.2.1,
      p.2.2.trans (g.preimage_mono i.unop.le)⟩ : g.Index W.unop)).comp
        (continuous_subtype_val (p := (· ∈ g.invariantSections W.unop)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value at `x` of an invariant section, read on an adapted neighbourhood of `x`. -/
def evalAt {W : Set g.OrbitSpace} (p : g.Index W) {x : Spa P}
    (hx : x ∈ rationalOpen P p.1.T p.1.s) : g.invariantSections W →+* K x :=
  (psiHat x p.1 (H_isUnit_s_holds x p.1 hx)
      (H_psi_continuous_holds x p.1 hx (H_isUnit_s_holds x p.1 hx))).comp
    ((Pi.evalRingHom (fun q : g.Index W => q.1.CompletedRing) p).comp
      (g.invariantSections W).subtype)

/-- The value at `x` does not depend on the neighbourhood, nor on the set of orbits. -/
theorem evalAt_restrict {W W' : Set g.OrbitSpace} (h : W' ⊆ W) (p : g.Index W) (q : g.Index W')
    {x : Spa P} (hp : x ∈ rationalOpen P p.1.T p.1.s) (hq : x ∈ rationalOpen P q.1.T q.1.s)
    (f : g.invariantSections W) : g.evalAt q hq (g.restrict h f) = g.evalAt p hp f := by
  classical
  let q' : g.Index W := ⟨q.1, q.2.1, q.2.2.trans (g.preimage_mono h)⟩
  have hm := H_meet_isOpen_holds P p.1 q.1
  let r : g.Index W := ⟨meet p.1 q.1 hm,
    isUnit_of_mul_isUnit_left (y := 1) (by
      rw [mul_one]
      have := (p.2.1.map (refineLift p.1 (meet p.1 q.1 hm) q.1.s (meet_s_left p.1 q.1 hm)))
      rwa [← RingHom.comp_apply, refineLift_comp] at this),
    by rw [rationalOpen_meet P p.1 q.1 hm]; exact Set.inter_subset_left.trans p.2.2⟩
  have hr : x ∈ rationalOpen P r.1.T r.1.s := by
    show x ∈ rationalOpen P (meet p.1 q.1 hm).T (meet p.1 q.1 hm).s
    rw [rationalOpen_meet P p.1 q.1 hm]; exact ⟨hp, hq⟩
  have key : ∀ (a : g.Index W) (ha : x ∈ rationalOpen P a.1.T a.1.s) (c : A)
      (hc : r.1.s = a.1.s * c) (hT : ∀ t ∈ a.1.T, t * c ∈ r.1.T),
      g.evalAt r hr f = g.evalAt a ha f := by
    intro a ha c hc hT
    have hf := f.2 a r (refineMap a.1 r.1 c hc hT) (refineMap_continuous _ _ _ _ _)
      (Or.inl ⟨rationalOpen_refine P a.1 r.1 c hc hT, refineMap_comp _ _ _ _ _⟩)
    show psiHat x r.1 (H_isUnit_s_holds x r.1 hr) (H_psi_continuous_holds x r.1 hr _) (f.1 r) =
      psiHat x a.1 (H_isUnit_s_holds x a.1 ha) (H_psi_continuous_holds x a.1 ha _) (f.1 a)
    rw [← hf]
    exact RingHom.congr_fun (H_psiHat_refine_holds x a.1 r.1 c hc hT (H_isUnit_s_holds x _ ha)
      (H_isUnit_s_holds x _ hr) (H_psi_continuous_holds x _ ha _)
      (H_psi_continuous_holds x _ hr _)) (f.1 a)
  exact (key q' hq p.1.s (meet_s_right _ _ hm) (meet_right_mem _ _ hm)).symm.trans
    (key p hp q.1.s (meet_s_left _ _ hm) (meet_left_mem _ _ hm))

/-- Evaluation at `x` on the sections over an open set of orbits through it. -/
def evalOn {W : Set g.OrbitSpace} (hW : IsOpen W) {x : Spa P} (hx : x ∈ g.preimage W) :
    g.invariantSections W →+* K x :=
  g.evalAt (g.exists_index hW hx).choose (g.exists_index hW hx).choose_spec

/-- The map from the stalk at an orbit to the completed residue field at a point `y` of it. -/
def stalkEval (z : g.OrbitSpace) (y : {x : Spa P // ¬ x.1.vle u 0}) (h : g.proj y = z) :
    TopCat.Presheaf.stalk (C := CommRingCat)
      (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) z →+* K y.1 :=
  (Limits.colimit.desc _
    ({ pt := CommRingCat.of (K y.1)
       ι :=
        { app := fun W => CommRingCat.ofHom
            (g.evalOn W.unop.1.isOpen ⟨y, h.symm ▸ W.unop.2, rfl⟩)
          naturality := fun W W' i => CommRingCat.hom_ext <| RingHom.ext fun f =>
            g.evalAt_restrict (W' := (W'.unop.1 : Set g.OrbitSpace)) i.unop.le _ _
              (g.exists_index W.unop.1.isOpen ⟨y, h.symm ▸ W.unop.2, rfl⟩).choose_spec
              (g.exists_index W'.unop.1.isOpen ⟨y, h.symm ▸ W'.unop.2, rfl⟩).choose_spec f } } :
      Limits.Cocone _)).hom

/-- The valuation of an orbit: that of a point of the orbit, read through `stalkEval`; it does not
depend on the point chosen, as `g.evalOn` takes equivalent values along an orbit. -/
@[instance_reducible]
def valuation (z : g.OrbitSpace) :
    ValuativeRel (TopCat.Presheaf.stalk (C := CommRingCat)
      (g.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) z) :=
  (ValuativeRel.ofValuation (vK z.out.1)).comap (g.stalkEval z z.out (Quotient.out_eq z))

variable {O E : Type*} [CommRing O] [Field E] [Algebra O E] [IsFractionRing O E] (ι : O →+* A)

/-- The component at an adapted presentation of the structure map: `ι` extended to fractions. -/
def componentMap (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    {W : Set g.OrbitSpace} (p : g.Index W) : E →+* p.1.CompletedRing :=
  IsLocalization.lift (M := nonZeroDivisors O) (g := p.1.toCompletedRing.comp ι) fun a => by
    obtain ⟨k, hk⟩ := hι a.1 a.2
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hk
    refine (?_ : IsUnit (algebraMap A p.1.AwayRing (ι a))).map
      (UniformSpace.Completion.coeRingHom (α := p.1.AwayRing))
    refine isUnit_of_mul_isUnit_right (x := algebraMap A p.1.AwayRing e) ?_
    rw [← map_mul, he, map_pow]
    exact p.2.1.pow k

/-- The structure map `E → 𝒪(W)` of a fraction field of a ring fixed by `Φ`. -/
def structureMap (hι : ∀ a ∈ nonZeroDivisors O, u ∈ (Ideal.span {ι a}).radical)
    (hfix : ∀ a, g.toRingEquiv (ι a) = ι a) (W : Set g.OrbitSpace) :
    E →+* g.invariantSections W :=
  (RingHom.pi fun p : g.Index W => g.componentMap ι hι p).codRestrict _ fun e p q ψ _ hh => by
    have h : ψ.comp (g.componentMap ι hι p : E →+* p.1.CompletedRing) =
        g.componentMap ι hι q := IsLocalization.ringHom_ext (M := nonZeroDivisors O) <| by
      ext a
      simp only [componentMap, RingHom.comp_apply, IsLocalization.lift_eq]
      obtain ⟨-, h⟩ | ⟨-, h⟩ := hh
      · exact RingHom.congr_fun h (ι a)
      · refine (RingHom.congr_fun h (ι a)).trans ?_
        simp [hfix a]
    exact RingHom.congr_fun h e

end Spa.LocusAutomorphism

namespace FarguesFontaine

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharP 𝓀[E] p] [Algebra (WittVector p 𝓀[E]) 𝒪[E]]
  {R : Type} [CommRing R] [TopologicalSpace R] [Algebra 𝓀[E] R] (P : HuberPair R)

attribute [local instance] Fintype.ofFinite
attribute [local instance] WittVector.algebraOfAlgebra

/-- The finite field acts on `R⁺`: its elements are roots of unity or zero. -/
theorem algebraMap_mem_plus (a : 𝓀[E]) : algebraMap 𝓀[E] R a ∈ P.plus := by
  obtain rfl | ha := eq_or_ne a 0
  · rw [map_zero]; exact P.plus.zero_mem
  · obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.1 P.isRingOfIntegralElements.2.1).2
      (x := algebraMap 𝓀[E] R a) ⟨Polynomial.X ^ (Fintype.card 𝓀[E] - 1) - 1,
        Polynomial.monic_X_pow_sub_C 1 (Nat.sub_ne_zero_of_lt Fintype.one_lt_card),
        by simp [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha]⟩
    exact hy ▸ y.2

/-- `R⁺` as an algebra over the residue field of `E`. -/
@[instance_reducible]
def plusAlgebra : Algebra 𝓀[E] P.plus :=
  ((algebraMap 𝓀[E] R).codRestrict P.plus (algebraMap_mem_plus P)).toAlgebra

omit [Algebra (WittVector p 𝓀[E]) 𝒪[E]] in
/-- `R⁺` is perfect when the perfectoid algebra `R` is. -/
theorem perfectRing_plus (hR : IsPerfectoidTateAlgebra 𝓀[E] R) : PerfectRing P.plus p := by
  have hb : Function.Bijective fun x : R => x ^ p := by
    have h := hR.bijective_frobenius
    rwa [ringChar.eq 𝓀[E] p] at h
  refine ⟨⟨fun x y h => Subtype.ext (hb.1 (congrArg Subtype.val h :)), fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := hb.2 y
  obtain ⟨z, hz⟩ := (isIntegrallyClosedIn_iff.1 P.isRingOfIntegralElements.2.1).2 (x := x)
    ⟨Polynomial.X ^ p - Polynomial.C y, Polynomial.monic_X_pow_sub_C y (Fact.out : p.Prime).ne_zero,
      by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        exact sub_eq_zero.2 hx⟩
  exact ⟨z, Subtype.ext ((congrArg (· ^ p) hz).trans hx)⟩

variable (π : 𝒪[E]) (ϖ : P.plus) (p)

/-- The ramified Witt vectors `W_{O_E}(R⁺)`. -/
abbrev curveRing : Type :=
  letI := plusAlgebra (E := E) P
  RamifiedWittVector p 𝓀[E] 𝒪[E] π P.plus

/-- The ideal of definition `(π, [ϖ])` of `W_{O_E}(R⁺)`. -/
abbrev curveIdeal : Ideal (curveRing p P π) :=
  letI := plusAlgebra (E := E) P
  RamifiedWittVector.definingIdeal p 𝓀[E] 𝒪[E] π P.plus ϖ

/-- The `(π, [ϖ])`-adic topology of `W_{O_E}(R⁺)`. -/
abbrev curveTopology : TopologicalSpace (curveRing p P π) :=
  (curveIdeal p P π ϖ).adicTopology

/-- The pair `(W_{O_E}(R⁺), W_{O_E}(R⁺))`. -/
abbrev curvePair : @HuberPair (curveRing p P π) _ (curveTopology p P π ϖ) :=
  letI := plusAlgebra (E := E) P
  letI := curveTopology p P π ϖ
  let I := curveIdeal p P π ϖ
  { isHuberRing := I.isHuberRing_adicTopology (Submodule.fg_span (Set.toFinite _))
    plus := ⊤
    isRingOfIntegralElements := I.isRingOfIntegralElements_top_adicTopology }

/-- The element `π[ϖ]`. -/
abbrev curvePuncture : curveRing p P π :=
  letI := plusAlgebra (E := E) P
  RamifiedWittVector.puncture p 𝓀[E] 𝒪[E] π P.plus ϖ

/-- The coefficients `O_E → W_{O_E}(R⁺)`. -/
abbrev curveCoeff : 𝒪[E] →+* curveRing p P π :=
  letI := plusAlgebra (E := E) P
  RamifiedWittVector.coeffHom p 𝓀[E] 𝒪[E] π P.plus

/-- The Frobenius of `R⁺` as an automorphism of `W_{O_E}(R⁺)` preserving `π[ϖ] ≠ 0`. -/
def curveFrobenius (hR : IsPerfectoidTateAlgebra 𝓀[E] R) :
    letI := curveTopology p P π ϖ
    Spa.LocusAutomorphism (curvePair p P π ϖ) (curvePuncture p P π ϖ) :=
  letI := plusAlgebra (E := E) P
  letI := curveTopology p P π ϖ
  haveI := perfectRing_plus (p := p) P hR
  { toRingEquiv := FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus
    continuous_toRingEquiv := RamifiedWittVector.continuous_frobenius p 𝓀[E] 𝒪[E] π P.plus ϖ
    continuous_symm := RamifiedWittVector.continuous_frobenius_symm p 𝓀[E] 𝒪[E] π P.plus ϖ
    map_plus := Subring.ext fun a => ⟨fun _ => trivial, fun _ => Subring.mem_map.2
      ⟨(FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus).symm a, trivial,
        RingEquiv.apply_symm_apply _ a⟩⟩
    radical_eq := RamifiedWittVector.radical_frobenius_puncture p 𝓀[E] 𝒪[E] π P.plus _ }

variable {p}

omit [CharP 𝓀[E] p] in
/-- A nonzero element of `O_E` divides a power of `π[ϖ]`. -/
theorem puncture_mem_radical {π : 𝒪[E]} (hπ : Irreducible π) (ϖ : P.plus) (a : 𝒪[E])
    (ha : a ∈ nonZeroDivisors 𝒪[E]) :
    curvePuncture p P π ϖ ∈ (Ideal.span {curveCoeff p P π a}).radical := by
  let := plusAlgebra (E := E) P
  obtain ⟨n, u, rfl⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero ha) hπ
  obtain ⟨c, hc⟩ : curveCoeff p P π π ∣ curvePuncture p P π ϖ := dvd_mul_right _ _
  refine ⟨n, Ideal.mem_span_singleton'.2 ⟨curveCoeff p P π ↑u⁻¹ * c ^ n, ?_⟩⟩
  rw [hc, mul_pow, map_mul, map_pow, mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, one_mul,
    mul_comm]

/-- The Fargues–Fontaine curve `X_{S,E}` of a nonarchimedean local field `E` with finite residue
field `k = 𝓀[E]` and an affinoid perfectoid space `S = Spa(R, R⁺)` over `k`: the quotient by
`φ^ℤ` of the locus `Y_{S,E} = {|π[ϖ]| ≠ 0}` of `Spa W_{O_E}(R⁺)`, `W_{O_E}(R⁺)` the `π`-adic
completion of `O_E ⊗_{W(k)} W(R⁺)` with its `(π, [ϖ])`-adic topology and `φ` induced by
`x ↦ x^q`. Its points are the orbits, its sections over `U` the `φ`-invariant sections of `Y_{S,E}`
over the preimage of `U`, its valuation at an orbit that of a point of the orbit, and its structure
map `E → 𝒪(X_{S,E})` extends `O_E → W_{O_E}(R⁺)`.

See more: fargues-scholze-geometrization p.12
See more: fargues-scholze-geometrization p.13
See more: fargues-scholze-geometrization p.12
See more: fargues-scholze-geometrization p.47
Convention: the adic space is recorded as its space, presheaf of topological rings, stalk valuations and structure map; that this is sheafy and locally affinoid is a theorem of the source, not part of the definition. One formula `W_{O_E}(R⁺)` serves both characteristics, `W(k)` acting on `O_E` through `k` when `E` has characteristic `p`; `W(k) → O_E` is the map lifting the identity of `k`, an argument with that property; `E` and `R` live in the lowest universe. -/
def relativeCurve
    (_hW : ∀ w : WittVector p 𝓀[E],
      IsLocalRing.residue 𝒪[E] (algebraMap _ 𝒪[E] w) = WittVector.constantCoeff w)
    {π : 𝒪[E]} (hπ : Irreducible π) (hR : IsPerfectoidTateAlgebra 𝓀[E] R) {ϖ : P.plus}
    (_hϖ : IsPseudoUniformizer (ϖ : R)) :
    AlgebraicGeometry.ValuedPresheafedSpaceOver.{0} E :=
  letI := curveTopology p P π ϖ
  let g := curveFrobenius p P π ϖ hR
  { carrier := TopCat.of g.OrbitSpace
    presheaf := g.presheaf
    valuation := g.valuation
    structureMap := g.structureMap (curveCoeff p P π) (puncture_mem_radical P hπ ϖ)
      (fun a => by
        let := plusAlgebra (E := E) P
        have := perfectRing_plus (p := p) P hR
        exact RamifiedWittVector.frobenius_coeffHom p 𝓀[E] 𝒪[E] π P.plus a) ⊤ }

end FarguesFontaine
