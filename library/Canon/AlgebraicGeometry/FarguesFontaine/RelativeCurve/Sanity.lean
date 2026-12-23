import Canon.AlgebraicGeometry.FarguesFontaine.RelativeCurve
import Canon.Lemmas.AdicSpace.InvariantSections
import Canon.Lemmas.FarguesFontaine.EqualCharPoint
import Canon.Lemmas.FarguesFontaine.RelativeCurveChange
import Canon.Lemmas.FarguesFontaine.WittMapUnique

/-!
# Tests for the relative Fargues–Fontaine curve

The points are the orbits of the `q`-th power Frobenius on the locus `π ≠ 0`, `[ϖ] ≠ 0` with the
quotient topology; the sections are the compatible families that Frobenius fixes; the valuation of
an orbit on every section may be read at each of its points; the curve depends neither on `π`, nor
on `ϖ`, nor on the map `W(k) → O_E`; over `E = 𝔽_p((X))`, `S = Spa(C, O_C)` it has a point with
free orbit, and `[ϖ]` is no function on it.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology ValuativeRel TensorProduct WittVector

namespace FarguesFontaine.RelativeCurveSanity

open Spa Spa.LocusAutomorphism StalkValuation

attribute [local instance] Fintype.ofFinite WittVector.algebraOfAlgebra

/-- The germ at a point of the image of a scalar under the structure map. -/
abbrev germScalar {E : Type} [CommRing E] (X : AlgebraicGeometry.ValuedPresheafedSpaceOver.{0} E)
    (z : X.carrier) (e : E) :
    TopCat.Presheaf.stalk (C := CommRingCat) (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) z :=
  TopCat.Presheaf.germ (C := CommRingCat) (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) ⊤ z
    trivial (X.structureMap e)

section General

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharP 𝓀[E] p] [Algebra (WittVector p 𝓀[E]) 𝒪[E]]
  {R : Type} [CommRing R] [TopologicalSpace R] [Algebra 𝓀[E] R] (P : HuberPair R)
  (hW : ∀ w : WittVector p 𝓀[E],
    IsLocalRing.residue 𝒪[E] (algebraMap _ 𝒪[E] w) = WittVector.constantCoeff w)
  {π : 𝒪[E]} (hπ : Irreducible π) (hR : IsPerfectoidTateAlgebra 𝓀[E] R) {ϖ : P.plus}
  (hϖ : IsPseudoUniformizer (ϖ : R))

omit [IsNonarchimedeanLocalField E] [CharP 𝓀[E] p] [Algebra (WittVector p 𝓀[E]) 𝒪[E]] in
/-- For a ring element that is a product, not vanishing means that no factor vanishes. -/
theorem not_vle_zero_mul_iff {A : Type} [CommRing A] (v : ValuativeRel A) (a b : A) :
    ¬ v.vle (a * b) 0 ↔ ¬ v.vle a 0 ∧ ¬ v.vle b 0 := by
  let _ := v
  rw [← valuation_eq_zero_iff, ← valuation_eq_zero_iff, ← valuation_eq_zero_iff, map_mul,
    mul_eq_zero, not_or]

omit [CharP 𝓀[E] p] in
/-- The locus of the curve is where neither `π` nor `[ϖ]` vanishes. -/
theorem locus_iff (v : ValuativeRel (curveRing p P π)) :
    letI := plusAlgebra (E := E) P
    ¬ v.vle (curvePuncture p P π ϖ) 0 ↔ ¬ v.vle (curveCoeff p P π π) 0 ∧
      ¬ v.vle (WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus ϖ) 0 :=
  not_vle_zero_mul_iff v _ _

/-- Every point of the curve comes from a point of `Spa W_{O_E}(R⁺)` at which neither `π` nor
`[ϖ]` vanishes. -/
theorem exists_lift (z : (relativeCurve P hW hπ hR hϖ).carrier) :
    letI := plusAlgebra (E := E) P
    letI := curveTopology p P π ϖ
    ∃ y : {x : Spa (curvePair p P π ϖ) // ¬ x.1.vle (curvePuncture p P π ϖ) 0},
      (¬ y.1.1.vle (curveCoeff p P π π) 0 ∧
        ¬ y.1.1.vle (WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus ϖ) 0) ∧
      @Eq (relativeCurve P hW hπ hR hϖ).carrier ((curveFrobenius p P π ϖ hR).proj y) z := by
  let := curveTopology p P π ϖ
  obtain ⟨y, hy⟩ := Quotient.exists_rep z
  exact ⟨y, (locus_iff P y.1.1).1 y.2, hy⟩

/-- A set of points of the curve is open iff its preimage in `Y` is. -/
theorem isOpen_iff (U : Set (relativeCurve P hW hπ hR hϖ).carrier) :
    letI := curveTopology p P π ϖ
    IsOpen U ↔ IsOpen ((curveFrobenius p P π ϖ hR).proj ⁻¹' U) := by
  let := curveTopology p P π ϖ
  exact isQuotientMap_quotient_mk'.isOpen_preimage.symm

/-- Two points of `Y` give one point of the curve iff some iterate of the `q`-th power Frobenius
of the ramified Witt vectors carries one valuation to the other. -/
theorem proj_eq_iff :
    letI := plusAlgebra (E := E) P
    letI := curveTopology p P π ϖ
    haveI := perfectRing_plus (p := p) P hR
    ∀ y z : {x : Spa (curvePair p P π ϖ) // ¬ x.1.vle (curvePuncture p P π ϖ) 0},
      @Eq (relativeCurve P hW hπ hR hϖ).carrier ((curveFrobenius p P π ϖ hR).proj y)
          ((curveFrobenius p P π ϖ hR).proj z) ↔
        ∃ n : ℕ,
          (∀ a b, z.1.1.vle a b ↔ y.1.1.vle
            ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus)^[n] a)
            ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus)^[n] b)) ∨
          (∀ a b, y.1.1.vle a b ↔ z.1.1.vle
            ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus)^[n] a)
            ((FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus)^[n] b)) := by
  intro y z
  let := curveTopology p P π ϖ
  exact (curveFrobenius p P π ϖ hR).proj_eq_proj_iff y z

/-- A point and its pullback along the `q`-th power Frobenius give one point of the curve; on
Teichmüller lifts the pullback compares `q`-th powers and on `O_E` it changes nothing. -/
theorem proj_frobenius :
    letI := plusAlgebra (E := E) P
    letI := curveTopology p P π ϖ
    ∀ y : {x : Spa (curvePair p P π ϖ) // ¬ x.1.vle (curvePuncture p P π ϖ) 0},
      ∃ z : {x : Spa (curvePair p P π ϖ) // ¬ x.1.vle (curvePuncture p P π ϖ) 0},
        @Eq (relativeCurve P hW hπ hR hϖ).carrier ((curveFrobenius p P π ϖ hR).proj z)
          ((curveFrobenius p P π ϖ hR).proj y) ∧
        (∀ a b : P.plus, z.1.1.vle
            (WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus a)
            (WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus b) ↔
          y.1.1.vle
            (WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus
              (a ^ Fintype.card 𝓀[E]))
            (WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus
              (b ^ Fintype.card 𝓀[E]))) ∧
        ∀ a b : 𝒪[E], z.1.1.vle (curveCoeff p P π a) (curveCoeff p P π b) ↔
          y.1.1.vle (curveCoeff p P π a) (curveCoeff p P π b) := by
  let := plusAlgebra (E := E) P
  let := curveTopology p P π ϖ
  have := perfectRing_plus (p := p) P hR
  intro y
  refine ⟨(curveFrobenius p P π ϖ hR).homeomorph y,
    Quotient.sound ⟨⟨_, Subgroup.mem_zpowers _⟩, rfl⟩, fun a b => ?_, fun a b => ?_⟩
  · rw [map_pow, map_pow, ← FarguesFontaine.RamifiedWittVector.frobenius_teichmuller,
      ← FarguesFontaine.RamifiedWittVector.frobenius_teichmuller]
    exact Iff.rfl
  · exact Iff.of_eq (congrArg₂ y.1.1.vle
      (RamifiedWittVector.frobenius_coeffHom p 𝓀[E] 𝒪[E] π P.plus a)
      (RamifiedWittVector.frobenius_coeffHom p 𝓀[E] 𝒪[E] π P.plus b))

/-- A family of functions on the adapted rational subsets over an open set of the curve is a
section iff it is compatible with restriction and fixed by the semilinear maps over Frobenius. -/
theorem section_iff :
    letI := plusAlgebra (E := E) P
    letI := curveTopology p P π ϖ
    haveI := perfectRing_plus (p := p) P hR
    ∀ (W : Opens (relativeCurve P hW hπ hR hϖ).carrier)
      (f : ∀ q : (curveFrobenius p P π ϖ hR).Index W.1, q.1.CompletedRing),
      (∃ s : (relativeCurve P hW hπ hR hϖ).presheaf.obj (op W), s.1 = f) ↔
        (∀ (q r : (curveFrobenius p P π ϖ hR).Index W.1)
          (ψ : q.1.CompletedRing →+* r.1.CompletedRing), Continuous ψ →
          rationalOpen (curvePair p P π ϖ) r.1.T r.1.s ⊆
            rationalOpen (curvePair p P π ϖ) q.1.T q.1.s →
          ψ.comp q.1.toCompletedRing = r.1.toCompletedRing → ψ (f q) = f r) ∧
        ∀ q : (curveFrobenius p P π ϖ hR).Index W.1,
          (curveFrobenius p P π ϖ hR).translateMap q.1 (f q) =
            f ((curveFrobenius p P π ϖ hR).translateIndex q) ∧
          ∀ a, (curveFrobenius p P π ϖ hR).translateMap q.1 (q.1.toCompletedRing a) =
            ((curveFrobenius p P π ϖ hR).translate q.1).toCompletedRing
              (FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus a) := by
  intro W f
  let := curveTopology p P π ϖ
  refine Iff.trans (b := f ∈ (curveFrobenius p P π ϖ hR).invariantSections W.1) ?_
    (((curveFrobenius p P π ϖ hR).mem_invariantSections_iff f).trans ?_)
  · constructor
    · rintro ⟨s, hs⟩
      subst hs
      exact s.2
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
  · constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁, fun q => ⟨h₂ q, fun a =>
        RingHom.congr_fun ((curveFrobenius p P π ϖ hR).translateMap_comp q.1) a⟩⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁, fun q => (h₂ q).1⟩

/-- The valuation at the image of a point `y` compares two sections by their values at `y`, read
on any rational neighbourhood of it. -/
theorem valuation_iff :
    letI := curveTopology p P π ϖ
    ∀ (y : {x : Spa (curvePair p P π ϖ) // ¬ x.1.vle (curvePuncture p P π ϖ) 0})
      (W : Opens (relativeCurve P hW hπ hR hϖ).carrier)
      (hy : (curveFrobenius p P π ϖ hR).proj y ∈ W)
      (a b : (relativeCurve P hW hπ hR hϖ).presheaf.obj (op W))
      (q : (curveFrobenius p P π ϖ hR).Index W.1) (hq : y.1 ∈ rationalOpen _ q.1.T q.1.s),
      ((relativeCurve P hW hπ hR hϖ).valuation ((curveFrobenius p P π ϖ hR).proj y)).vle
          (TopCat.Presheaf.germ (C := CommRingCat) ((relativeCurve P hW hπ hR hϖ).presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) W ((curveFrobenius p P π ϖ hR).proj y) hy a)
          (TopCat.Presheaf.germ (C := CommRingCat) ((relativeCurve P hW hπ hR hϖ).presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) W ((curveFrobenius p P π ϖ hR).proj y) hy b) ↔
        vK y.1 ((curveFrobenius p P π ϖ hR).evalAt q hq a) ≤
          vK y.1 ((curveFrobenius p P π ϖ hR).evalAt q hq b) := by
  intro y W hy a b q hq
  let := curveTopology p P π ϖ
  revert W hy a b q
  unfold relativeCurve
  intro W hy a b q hq
  refine ((curveFrobenius p P π ϖ hR).valuation_germ_iff y hy a b).trans ?_
  have e : ∀ k : (curveFrobenius p P π ϖ hR).invariantSections W.1,
      (curveFrobenius p P π ϖ hR).evalOn W.isOpen ⟨y, hy, rfl⟩ k =
        (curveFrobenius p P π ϖ hR).evalAt q hq k := fun k =>
    (curveFrobenius p P π ϖ hR).evalAt_restrict subset_rfl q _ hq
      ((curveFrobenius p P π ϖ hR).exists_index W.isOpen ⟨y, hy, rfl⟩).choose_spec k
  exact Iff.of_eq (congrArg₂ (fun c d => vK y.1 c ≤ vK y.1 d) (e a) (e b))

/-- The valuation of an orbit on scalars is that of each of its points. -/
theorem valuation_scalar_iff :
    letI := curveTopology p P π ϖ
    ∀ (y : {x : Spa (curvePair p P π ϖ) // ¬ x.1.vle (curvePuncture p P π ϖ) 0}) (a b : 𝒪[E]),
      ((relativeCurve P hW hπ hR hϖ).valuation ((curveFrobenius p P π ϖ hR).proj y)).vle
          (germScalar (relativeCurve P hW hπ hR hϖ) ((curveFrobenius p P π ϖ hR).proj y)
            (algebraMap 𝒪[E] E a))
          (germScalar (relativeCurve P hW hπ hR hϖ) ((curveFrobenius p P π ϖ hR).proj y)
            (algebraMap 𝒪[E] E b)) ↔
        y.1.1.vle (curveCoeff p P π a) (curveCoeff p P π b) := by
  intro y a b
  let := curveTopology p P π ϖ
  unfold germScalar relativeCurve
  exact (curveFrobenius p P π ϖ hR).valuation_structureMap_iff (curveCoeff p P π)
    (puncture_mem_radical P hπ ϖ) (fun c => by
      let := plusAlgebra (E := E) P
      have := perfectRing_plus (p := p) P hR
      exact RamifiedWittVector.frobenius_coeffHom p 𝓀[E] 𝒪[E] π P.plus c) y a b

/-- At every point of the curve `π` is nonzero and smaller than `1`. -/
theorem valuation_uniformizer (z : (relativeCurve P hW hπ hR hϖ).carrier) :
    ¬ ((relativeCurve P hW hπ hR hϖ).valuation z).vle
        (germScalar (relativeCurve P hW hπ hR hϖ) z (algebraMap 𝒪[E] E π))
        (germScalar (relativeCurve P hW hπ hR hϖ) z (algebraMap 𝒪[E] E 0)) ∧
      ¬ ((relativeCurve P hW hπ hR hϖ).valuation z).vle
        (germScalar (relativeCurve P hW hπ hR hϖ) z (algebraMap 𝒪[E] E 1))
        (germScalar (relativeCurve P hW hπ hR hϖ) z (algebraMap 𝒪[E] E π)) := by
  let := plusAlgebra (E := E) P
  let := curveTopology p P π ϖ
  obtain ⟨y, -, rfl⟩ := exists_lift P hW hπ hR hϖ z
  rw [valuation_scalar_iff P hW hπ hR hϖ, valuation_scalar_iff P hW hπ hR hϖ]
  refine ⟨fun h => ((locus_iff P y.1.1).1 y.2).1 (by rwa [map_zero] at h), fun h => ?_⟩
  rw [map_one] at h
  let _ := y.1.1
  have h' : valuation (curveRing p P π) 1 ≤ valuation _ (curveCoeff p P π π) :=
    (Valuation.Compatible.vle_iff_le _ _).1 h
  obtain ⟨n, -, hn⟩ := ((curveIdeal p P π ϖ).hasBasis_nhds_zero_adic.mem_iff).1
    ((y.1.2.1 1).mem_nhds (x := 0) fun h0 => by
      have := (Valuation.Compatible.vle_iff_le (v := valuation _) _ _).1 h0
      rw [map_one, map_zero] at this
      exact one_ne_zero (le_antisymm this zero_le))
  refine hn (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n) ?_
  rw [Valuation.Compatible.vle_iff_le (v := valuation _), map_pow]
  rw [map_one] at h' ⊢
  exact one_le_pow₀ h'

/-- `π` is a topologically nilpotent function on the curve, and `π` and `[ϖ]` are topologically
nilpotent in `W_{O_E}(R⁺)`. -/
theorem tendsto_pow :
    letI := plusAlgebra (E := E) P
    Filter.Tendsto
        (fun n : ℕ => (relativeCurve P hW hπ hR hϖ).structureMap (algebraMap 𝒪[E] E π) ^ n)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n : ℕ => curveCoeff p P π π ^ n) Filter.atTop
        (@nhds _ (curveTopology p P π ϖ) 0) ∧
      Filter.Tendsto
        (fun n : ℕ => WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus ϖ ^ n)
        Filter.atTop (@nhds _ (curveTopology p P π ϖ) 0) := by
  let := plusAlgebra (E := E) P
  let := curveTopology p P π ϖ
  have h : ∀ x ∈ ({curveCoeff p P π π,
      WittVector.RamifiedWittVector.teichmuller p 𝓀[E] 𝒪[E] π P.plus ϖ} : Set (curveRing p P π)),
      Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (𝓝 0) := fun x hx =>
    (curveIdeal p P π ϖ).hasBasis_nhds_zero_adic.tendsto_right_iff.2 fun n _ =>
      Filter.eventually_atTop.2 ⟨n, fun m hm => Ideal.pow_le_pow_right hm
        (Ideal.pow_mem_pow (Ideal.subset_span hx) m)⟩
  refine ⟨?_, h _ (Set.mem_insert _ _), h _ (Set.mem_insert_of_mem _ rfl)⟩
  exact (curveFrobenius p P π ϖ hR).tendsto_structureMap_pow (curveCoeff p P π)
    (puncture_mem_radical P hπ ϖ) (fun c => by
      have := perfectRing_plus (p := p) P hR
      exact RamifiedWittVector.frobenius_coeffHom p 𝓀[E] 𝒪[E] π P.plus c) _
    (h _ (Set.mem_insert _ _))

/-- Other uniformizers `π'`, `ϖ'` give an isomorphic curve: a homeomorphism with isomorphisms on
sections, respecting the structure maps and the valuations. -/
theorem uniformizers_independent {π' : 𝒪[E]} (hπ' : Irreducible π') {ϖ' : P.plus}
    (hϖ' : IsPseudoUniformizer (ϖ' : R)) :
    ∃ f : (relativeCurve P hW hπ hR hϖ).toPresheafedSpace ⟶
        (relativeCurve P hW hπ' hR hϖ').toPresheafedSpace,
      IsHomeomorph f.base ∧ (∀ W, Function.Bijective (f.c.app W)) ∧
      (∀ e, f.c.app (op ⊤) ((relativeCurve P hW hπ' hR hϖ').structureMap e) =
        (relativeCurve P hW hπ hR hϖ).structureMap e) ∧
      ∀ (z : (relativeCurve P hW hπ hR hϖ).carrier)
        (W : Opens (relativeCurve P hW hπ' hR hϖ').carrier) (hz : f.base z ∈ W)
        (a b : (relativeCurve P hW hπ' hR hϖ').presheaf.obj (op W)),
        ((relativeCurve P hW hπ hR hϖ).valuation z).vle
          (TopCat.Presheaf.germ (C := CommRingCat) ((relativeCurve P hW hπ hR hϖ).presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) ((Opens.map f.base).obj W) z hz (f.c.app (op W) a))
          (TopCat.Presheaf.germ (C := CommRingCat) ((relativeCurve P hW hπ hR hϖ).presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) ((Opens.map f.base).obj W) z hz
              (f.c.app (op W) b)) ↔
        ((relativeCurve P hW hπ' hR hϖ').valuation (f.base z)).vle
          (TopCat.Presheaf.germ (C := CommRingCat) ((relativeCurve P hW hπ' hR hϖ').presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) W (f.base z) hz a)
          (TopCat.Presheaf.germ (C := CommRingCat) ((relativeCurve P hW hπ' hR hϖ').presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) W (f.base z) hz b) :=
  areIsomorphicOver_relativeCurve P hW hπ hπ' hR hϖ hϖ'

omit [Algebra (WittVector p 𝓀[E]) 𝒪[E]] in
/-- There is only one map `W(k) → O_E` lifting the identity of `k`, so only one curve. -/
theorem witt_map_independent (A₁ A₂ : Algebra (WittVector p 𝓀[E]) 𝒪[E])
    (h₁ : letI := A₁; ∀ w : WittVector p 𝓀[E],
      IsLocalRing.residue 𝒪[E] (algebraMap _ 𝒪[E] w) = WittVector.constantCoeff w)
    (h₂ : letI := A₂; ∀ w : WittVector p 𝓀[E],
      IsLocalRing.residue 𝒪[E] (algebraMap _ 𝒪[E] w) = WittVector.constantCoeff w) :
    (letI := A₁; relativeCurve P h₁ hπ hR hϖ) = (letI := A₂; relativeCurve P h₂ hπ hR hϖ) := by
  obtain rfl : A₁ = A₂ :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun (witt_algebraMap_unique _ _ h₁ h₂))
  rfl

end General

section Example

attribute [local instance] EqualChar.valuativeRel EqualChar.isNonarchimedeanLocalField
  EqualChar.charP_residue EqualChar.wittAlgebra EqualChar.residueAlgebra

open EqualChar (pair)

variable (p : ℕ) [Fact p.Prime]

/-- The curve of `E = 𝔽_p((X))` over `S = Spa(C, O_C)`. -/
abbrev exampleCurve : AlgebraicGeometry.ValuedPresheafedSpaceOver.{0} (PerfectoidFieldFp.LaurentFp p) :=
  relativeCurve (pair p) (EqualChar.residue_algebraMap p) (EqualChar.irreducible_π p)
    (EqualChar.isPerfectoid p) (EqualChar.isPseudoUniformizer_ϖ p)

/-- The curve of `𝔽_p((X))` over `Spa(C, O_C)` has a point, and no proper iterate of Frobenius
fixes the point of `Y` above it. -/
theorem exists_point_free :
    letI := plusAlgebra (E := PerfectoidFieldFp.LaurentFp p) (pair p)
    letI := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
    haveI := perfectRing_plus (p := p) (pair p) (EqualChar.isPerfectoid p)
    Nonempty (exampleCurve p).carrier ∧
      ∃ y : {x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) //
          ¬ x.1.vle (curvePuncture p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) 0},
        ∀ j : ℕ, 0 < j → ¬ ∀ a b, y.1.1.vle a b ↔ y.1.1.vle
          ((FarguesFontaine.RamifiedWittVector.frobenius p _ _ (EqualChar.π p) (pair p).plus)^[j] a)
          ((FarguesFontaine.RamifiedWittVector.frobenius p _ _ (EqualChar.π p) (pair p).plus)^[j] b)
    := by
  let := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
  let y : {x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) //
      ¬ x.1.vle (curvePuncture p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) 0} :=
    ⟨⟨EqualChar.pointValue p, EqualChar.isContinuous_value p _ _ _,
      fun a _ => EqualChar.value_le_one p _ _ _ a⟩, EqualChar.not_vle_puncture p⟩
  refine ⟨⟨(curveFrobenius p _ _ _ (EqualChar.isPerfectoid p)).proj y⟩, y, fun j hj h => ?_⟩
  exact EqualChar.not_pointValue_vle_iterate p hj ((h _ _).1 (EqualChar.pointValue_vle p))

/-- Some point of `Spa W_{O_E}(O_C)`, where `π` vanishes and `[ϖ]` does not, lies over no point of
the curve. -/
theorem exists_outside :
    letI := plusAlgebra (E := PerfectoidFieldFp.LaurentFp p) (pair p)
    letI := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
    ∃ x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)),
      ¬ x.1.vle (WittVector.RamifiedWittVector.teichmuller p _ _ (EqualChar.π p) (pair p).plus
          (EqualChar.ϖ p)) 0 ∧
      ∀ (z : (exampleCurve p).carrier)
        (y : {x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) //
          ¬ x.1.vle (curvePuncture p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) 0}),
        @Eq (exampleCurve p).carrier
          ((curveFrobenius p _ _ _ (EqualChar.isPerfectoid p)).proj y) z → y.1 ≠ x := by
  let := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
  refine ⟨⟨EqualChar.outsideValue p, EqualChar.isContinuous_value p _ _ _,
      fun a _ => EqualChar.value_le_one p _ _ _ a⟩, ?_, fun z y _ hyx => ?_⟩
  · rw [EqualChar.value_vle_iff, EqualChar.theta_teichmuller, map_zero, ZeroMemClass.coe_zero,
      norm_zero, not_le]
    exact (EqualChar.norm_ϖ p).1
  · exact y.2 (hyx ▸ EqualChar.vle_puncture_outside p)

/-- The global functions of the curve of `𝔽_p((X))` over `Spa(C, O_C)` do not form the zero
ring: `π` is not zero at its point. -/
theorem structureMap_ne_zero :
    (exampleCurve p).structureMap
      (algebraMap 𝒪[PerfectoidFieldFp.LaurentFp p] _ (EqualChar.π p)) ≠
        (exampleCurve p).structureMap 0 := by
  obtain ⟨⟨z⟩, -⟩ := exists_point_free p
  intro h
  refine (valuation_uniformizer (pair p) (EqualChar.residue_algebraMap p)
    (EqualChar.irreducible_π p) (EqualChar.isPerfectoid p)
    (EqualChar.isPseudoUniformizer_ϖ p) z).1 ?_
  rw [map_zero (algebraMap 𝒪[PerfectoidFieldFp.LaurentFp p] _)]
  unfold germScalar
  rw [h]
  exact ((exampleCurve p).valuation z).vle_total _ _ |>.elim id id

/-- Two different points of `Y` give one point of the curve of `𝔽_p((X))` over `Spa(C, O_C)`. -/
theorem exists_identified :
    letI := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
    ∃ y z : {x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) //
        ¬ x.1.vle (curvePuncture p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) 0},
      y ≠ z ∧ @Eq (exampleCurve p).carrier
        ((curveFrobenius p _ _ _ (EqualChar.isPerfectoid p)).proj y)
        ((curveFrobenius p _ _ _ (EqualChar.isPerfectoid p)).proj z) := by
  let := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
  obtain ⟨-, y, hy⟩ := exists_point_free p
  let g := curveFrobenius p (pair p) (EqualChar.π p) (EqualChar.ϖ p) (EqualChar.isPerfectoid p)
  refine ⟨y, g.homeomorph y, fun h => hy 1 one_pos fun a b => ?_, ?_⟩
  · refine Iff.trans ?_ (g.vle_homeomorph_pow 1 y a b)
    have key : ∀ w : {x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) //
        ¬ x.1.vle (curvePuncture p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) 0},
        y = w → (y.1.1.vle a b ↔ w.1.1.vle a b) := fun w hw => hw ▸ Iff.rfl
    exact key _ h
  · refine Eq.symm ?_
    exact Quotient.sound ⟨⟨_, Subgroup.mem_zpowers _⟩, rfl⟩

/-- Over `𝔽_p((X))` and `Spa(C, O_C)` a point of `Y` and its pullback along the `q`-th power
Frobenius give one point of the curve. -/
theorem example_proj_frobenius :
    letI := plusAlgebra (E := PerfectoidFieldFp.LaurentFp p) (pair p)
    letI := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
    haveI := perfectRing_plus (p := p) (pair p) (EqualChar.isPerfectoid p)
    ∀ y z : {x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) //
        ¬ x.1.vle (curvePuncture p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) 0},
      (∀ a b, z.1.1.vle a b ↔ y.1.1.vle
        (FarguesFontaine.RamifiedWittVector.frobenius p _ _ (EqualChar.π p) (pair p).plus a)
        (FarguesFontaine.RamifiedWittVector.frobenius p _ _ (EqualChar.π p) (pair p).plus b)) →
      @Eq (exampleCurve p).carrier
        ((curveFrobenius p _ _ _ (EqualChar.isPerfectoid p)).proj y)
        ((curveFrobenius p _ _ _ (EqualChar.isPerfectoid p)).proj z) := by
  intro y z h
  let := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
  exact ((curveFrobenius p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
    (EqualChar.isPerfectoid p)).proj_eq_proj_iff y z).2 ⟨1, Or.inl h⟩

/-- The element `[ϖ]` gives no global function on the curve of `𝔽_p((X))` over `Spa(C, O_C)`,
as Frobenius sends it to `[ϖ]^q`. -/
theorem teichmuller_not_section :
    letI := plusAlgebra (E := PerfectoidFieldFp.LaurentFp p) (pair p)
    letI := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
    ¬ ∃ s : (exampleCurve p).presheaf.obj (op ⊤),
      s.1 = fun q => q.1.toCompletedRing
        (WittVector.RamifiedWittVector.teichmuller p _ _ (EqualChar.π p) (pair p).plus
          (EqualChar.ϖ p)) := by
  let := plusAlgebra (E := PerfectoidFieldFp.LaurentFp p) (pair p)
  let := curveTopology p (pair p) (EqualChar.π p) (EqualChar.ϖ p)
  have := perfectRing_plus (p := p) (pair p) (EqualChar.isPerfectoid p)
  let g := curveFrobenius p (pair p) (EqualChar.π p) (EqualChar.ϖ p) (EqualChar.isPerfectoid p)
  let t := WittVector.RamifiedWittVector.teichmuller p 𝓀[PerfectoidFieldFp.LaurentFp p]
    𝒪[PerfectoidFieldFp.LaurentFp p] (EqualChar.π p) (pair p).plus (EqualChar.ϖ p)
  let y : {x : Spa (curvePair p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) //
      ¬ x.1.vle (curvePuncture p (pair p) (EqualChar.π p) (EqualChar.ϖ p)) 0} :=
    ⟨⟨EqualChar.pointValue p, EqualChar.isContinuous_value p _ _ _,
      fun a _ => EqualChar.value_le_one p _ _ _ a⟩, EqualChar.not_vle_puncture p⟩
  rintro ⟨s, hs⟩
  have hm : (fun q : g.Index ((⊤ : Opens g.OrbitSpace) : Set g.OrbitSpace) =>
      q.1.toCompletedRing t) ∈ g.invariantSections ((⊤ : Opens g.OrbitSpace) : Set g.OrbitSpace) :=
    @Eq.subst _ (· ∈ g.invariantSections ((⊤ : Opens g.OrbitSpace) : Set g.OrbitSpace)) _ _ hs s.2
  have h₃ : (EqualChar.pointValue p).vle t (g.toRingEquiv t) :=
    g.vle_of_toCompletedRing_mem isOpen_univ y trivial t hm
  have hΦ := (EqualChar.theta_frobenius_iterate p (EqualChar.evalCoeff p)
    (EqualChar.evalCoeff_algebraMap p) (EqualChar.evalCoeff_π_mem p) 1).1
  simp only [Function.iterate_one, pow_one] at hΦ
  have h₄ : ‖(EqualChar.ϖ p : PerfectoidFieldFp.PerfectoidFp p)‖ ≤
      ‖(EqualChar.ϖ p : PerfectoidFieldFp.PerfectoidFp p)‖ ^
        Fintype.card 𝓀[PerfectoidFieldFp.LaurentFp p] := by
    rw [EqualChar.value_vle_iff, EqualChar.theta_teichmuller] at h₃
    rw [← norm_pow, ← SubmonoidClass.coe_pow, ← hΦ]
    exact h₃
  exact (pow_lt_self_of_lt_one₀ (EqualChar.norm_ϖ p).1 (EqualChar.norm_ϖ p).2
    Fintype.one_lt_card).not_ge h₄

end Example

end FarguesFontaine.RelativeCurveSanity

end
