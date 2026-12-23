import Canon.AlgebraicGeometry.Perfectoid.PeriodSheaf
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Topology.Algebra.Valued.NormedValued

universe u v

open CategoryTheory Limits TopologicalSpace

/-- The pullback `a ↦ |f(a)|` of a valuative relation along a ring homomorphism `f : A → B`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-frobenius-action-on-the-fargues-fontaine-curve-s-underlying. -/
@[instance_reducible]
def ValuativeRel.comap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (v : ValuativeRel B) : ValuativeRel A where
  vle a b := v.vle (f a) (f b)
  vle_total a b := v.vle_total (f a) (f b)
  vle_trans h₁ h₂ := v.vle_trans h₁ h₂
  vle_add h₁ h₂ := by simpa only [map_add] using v.vle_add h₁ h₂
  mul_vle_mul_left h z := by simpa only [map_mul] using v.mul_vle_mul_left h (f z)
  vle_mul_cancel h₀ h := v.vle_mul_cancel (by simpa only [map_zero] using h₀)
    (by simpa only [map_mul] using h)
  not_vle_one_zero := by simpa only [map_one, map_zero] using v.not_vle_one_zero
  vle_mul_comm {a b} := by simpa only [map_mul] using v.vle_mul_comm (x := f a) (y := f b)

namespace FarguesFontaine

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O]

/-- The ideal `(p, [ϖ]) ⊆ W(O)`; `W(O)` carries the `(p, [ϖ])`-adic topology.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-the-space-y-0. -/
noncomputable def idealOfDefinition (ϖ : O) : Ideal (WittVector p O) :=
  Ideal.span {(p : WittVector p O), WittVector.teichmuller p ϖ}

/-- The ideal `(p, [ϖ])` is finitely generated. -/
theorem idealOfDefinition_fg (ϖ : O) : (idealOfDefinition p ϖ).FG :=
  Submodule.fg_span (Set.toFinite _)

/-- Some power of `(p, [ϖ])` lies in `(pⁿ, [ϖ]ⁿ)`: both generators are nilpotent modulo the
latter ideal. -/
theorem exists_idealOfDefinition_pow_le (ϖ : O) (n : ℕ) :
    ∃ k, idealOfDefinition p ϖ ^ k ≤
      Ideal.span {(p : WittVector p O) ^ n, WittVector.teichmuller p ϖ ^ n} :=
  Ideal.exists_pow_le_of_le_radical_of_fg
    (Ideal.span_le.2 <| by
      rintro _ (rfl | rfl)
      · exact ⟨n, Ideal.subset_span (Set.mem_insert _ _)⟩
      · exact ⟨n, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩)
    (idealOfDefinition_fg p ϖ)

/-- The Witt vector Frobenius `F` maps `(p, [ϖ])` into its radical: `F(p) = p` and
`F([ϖ]) = [ϖ]ᵖ`. -/
theorem map_frobenius_idealOfDefinition_le [CharP O p] (ϖ : O) :
    (idealOfDefinition p ϖ).map (WittVector.frobenius : WittVector p O →+* WittVector p O) ≤
      (idealOfDefinition p ϖ).radical := by
  have hφ : WittVector.frobenius (WittVector.teichmuller p ϖ) = WittVector.teichmuller p ϖ ^ p := by
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ (rfl | rfl)
  · show WittVector.frobenius (p : WittVector p O) ∈ (idealOfDefinition p ϖ).radical
    rw [map_natCast]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert _ _) : _ ∈ idealOfDefinition p ϖ)
  · show WittVector.frobenius (WittVector.teichmuller p ϖ) ∈ (idealOfDefinition p ϖ).radical
    rw [hφ]
    exact Ideal.le_radical (Ideal.pow_mem_of_mem (idealOfDefinition p ϖ)
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) p (Fact.out : p.Prime).pos)

/-- For `O` perfect, the inverse `F⁻¹` of the Witt vector Frobenius maps `(p, [ϖ])` into its
radical: `F⁻¹(p) = p` and `F⁻¹([ϖ])ᵖ = [ϖ]`. -/
theorem map_frobeniusEquiv_symm_idealOfDefinition_le [CharP O p] [PerfectRing O p] (ϖ : O) :
    (idealOfDefinition p ϖ).map
        ((WittVector.frobeniusEquiv p O).symm : WittVector p O →+* WittVector p O) ≤
      (idealOfDefinition p ϖ).radical := by
  let F := WittVector.frobeniusEquiv p O
  have hψ : F.symm (WittVector.teichmuller p ϖ) =
      WittVector.teichmuller p ((_root_.frobeniusEquiv O p).symm ϖ) := by
    rw [F.symm_apply_eq, WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_apply_frobeniusEquiv_symm]
  have hψp : F.symm (WittVector.teichmuller p ϖ) ^ p = WittVector.teichmuller p ϖ := by
    rw [hψ, ← map_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ (rfl | rfl)
  · show F.symm (p : WittVector p O) ∈ (idealOfDefinition p ϖ).radical
    rw [map_natCast]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert _ _) : _ ∈ idealOfDefinition p ϖ)
  · exact ⟨p, by
      show F.symm (WittVector.teichmuller p ϖ) ^ p ∈ _
      rw [hψp]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩

/-- `Y_(0,∞) = Spa(W(O), W(O)) ∖ V(p[ϖ])`: valuative relations on `W(O)`, continuous for the
`(p, [ϖ])`-adic topology, with `|a| ≤ 1` for all `a` and `|p[ϖ]| ≠ 0` (empty if `ϖ = 0`).
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-the-space-y-0. -/
def Y (ϖ : O) : Type u :=
  {v : ValuativeRel (WittVector p O) //
    @ValuativeRel.IsContinuous _ _ (idealOfDefinition p ϖ).adicTopology v ∧
      (∀ a, v.vle a 1) ∧ ¬ v.vle ((p : WittVector p O) * WittVector.teichmuller p ϖ) 0}

/-- The topology on `Y_(0,∞)` induced from `Spa`: generated by `{x | |f(x)| ≤ |g(x)| ≠ 0}`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-the-space-y-0. -/
instance (ϖ : O) : TopologicalSpace (Y p ϖ) :=
  .generateFrom (Set.range fun q : WittVector p O × WittVector p O =>
    {x : Y p ϖ | x.1.vle q.1 q.2 ∧ ¬ x.1.vle q.2 0})

variable {p} {ϖ : O}

/-- The radius map `α(x) = log |[ϖ](x̃)| / log |p(x̃)|` (`x̃` the maximal generalization), as
`sup {m/n | n > 0, |[ϖ]ⁿ(x)| ≤ |pᵐ(x)|}`: `x`, `x̃` order `[ϖ]ⁿ`, `pᵐ` alike unless `m/n = α(x)`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-the-radius-map. -/
noncomputable def Y.radius (x : Y p ϖ) : ℝ :=
  sSup {q : ℝ | ∃ m n : ℕ, 0 < n ∧ q = m / n ∧
    x.1.vle (WittVector.teichmuller p ϖ ^ n) ((p : WittVector p O) ^ m)}

variable (p) (ϖ) in
/-- `Y_I ⊆ Y_(0,∞)`, the interior of `α⁻¹(I)`, for `I ⊆ (0, ∞)` (any `I ⊆ ℝ` is accepted).
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
See more: scholze-weinstein-berkeley, p. 31, unnumbered.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
def Y.interval (I : Set ℝ) : Opens (Y p ϖ) :=
  ⟨interior (Y.radius ⁻¹' I), isOpen_interior⟩

/-- The pullback `|f(·)|` of a point of `Y_(0,∞)` along a ring endomorphism `f` of `W(O)` as in
`Y.comap` is again a point of `Y_(0,∞)`. -/
theorem Y.comap_mem (f : WittVector p O →+* WittVector p O)
    (hI : (idealOfDefinition p ϖ).map f ≤ (idealOfDefinition p ϖ).radical)
    (h0 : WittVector.teichmuller p ϖ ∈
      (Ideal.span {f (WittVector.teichmuller p ϖ)}).radical) (x : Y p ϖ) :
    @ValuativeRel.IsContinuous _ _ (idealOfDefinition p ϖ).adicTopology (x.1.comap f) ∧
      (∀ a, (x.1.comap f).vle a 1) ∧
        ¬ (x.1.comap f).vle ((p : WittVector p O) * WittVector.teichmuller p ϖ) 0 :=
  ⟨fun b => by
      let _ := (idealOfDefinition p ϖ).adicTopology
      obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI
        (Ideal.FG.map (idealOfDefinition_fg p ϖ) f)
      have hc : Continuous f := by
        refine continuous_iff_continuousAt.2 fun a =>
          (((idealOfDefinition p ϖ).hasBasis_nhds_adic a).tendsto_iff
            ((idealOfDefinition p ϖ).hasBasis_nhds_adic _)).2 fun n _ => ⟨k * n, trivial, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨f y, Ideal.pow_right_mono hk n ?_, (map_add _ _ _).symm⟩
        rw [← pow_mul, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hy
      exact hc.isOpen_preimage _ (x.2.1 _),
    fun a => (congrArg (x.1.vle _) (map_one f)).mpr (x.2.2.1 _), fun h => by
      let _ : ValuativeRel (WittVector p O) := x.1
      obtain ⟨k, hk⟩ := h0
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hk
      have h' : f ((p : WittVector p O) * WittVector.teichmuller p ϖ) ≤ᵥ 0 := by
        rwa [← map_zero f]
      have h1 : ValuativeRel.valuation _ (p : WittVector p O) *
          ValuativeRel.valuation _ (f (WittVector.teichmuller p ϖ)) = 0 := by
        rw [← map_mul, ← map_natCast f, ← map_mul, ValuativeRel.valuation_eq_zero_iff.2 h']
      refine x.2.2.2 (ValuativeRel.valuation_eq_zero_iff.1 ?_)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [map_mul, h2, zero_mul]
      · have h3 : ValuativeRel.valuation _ (WittVector.teichmuller p ϖ) ^ k = 0 := by
          rw [← map_pow, ← hc, map_mul, h2, mul_zero]
        rw [map_mul, eq_zero_of_pow_eq_zero h3, mul_zero]⟩

/-- The pullback `|·| ↦ |f(·)|` of points of `Y_(0,∞)` along a ring endomorphism `f` of `W(O)`
with `f(p), f([ϖ]) ∈ √(p, [ϖ])` (so `f` is `(p, [ϖ])`-adically continuous) and `[ϖ] ∈ √(f([ϖ]))`
(so `|f([ϖ])| ≠ 0` where `|[ϖ]| ≠ 0`; `f(p) = p`).
It is continuous: it pulls `{|a| ≤ |b| ≠ 0}` back to `{|f(a)| ≤ |f(b)| ≠ 0}`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-frobenius-action-on-the-fargues-fontaine-curve-s-underlying. -/
noncomputable def Y.comap (f : WittVector p O →+* WittVector p O)
    (hI : (idealOfDefinition p ϖ).map f ≤ (idealOfDefinition p ϖ).radical)
    (h0 : WittVector.teichmuller p ϖ ∈
      (Ideal.span {f (WittVector.teichmuller p ϖ)}).radical) :
    C(Y p ϖ, Y p ϖ) where
  toFun x := ⟨x.1.comap f, Y.comap_mem f hI h0 x⟩
  continuous_toFun := continuous_generateFrom_iff.2 <| by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨(f a, f b), ?_⟩
    ext x
    show x.1.vle (f a) (f b) ∧ ¬ x.1.vle (f b) 0 ↔ x.1.vle (f a) (f b) ∧ ¬ x.1.vle (f b) (f 0)
    rw [map_zero]

/-- The Frobenius `φ` on `Y_(0,∞)`: `|·| ↦ |φ(·)|`, the pullback along the Witt vector Frobenius
lifting `x ↦ xᵖ` on `O` (`F(p) = p`, `F([ϖ]) = [ϖ]ᵖ`). It multiplies `α` by `p`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-frobenius-action-on-the-fargues-fontaine-curve-s-underlying. -/
noncomputable def Y.frobenius [CharP O p] (x : Y p ϖ) : Y p ϖ :=
  have hφ : WittVector.frobenius (WittVector.teichmuller p ϖ) = WittVector.teichmuller p ϖ ^ p := by
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]
  Y.comap WittVector.frobenius (map_frobenius_idealOfDefinition_le p ϖ)
    ⟨p, by rw [hφ]; exact Ideal.mem_span_singleton_self _⟩ x

/-- For `O` perfect, `φ` is a homeomorphism of `Y_(0,∞)`: the pullbacks along the Witt vector
Frobenius `F = WittVector.frobeniusEquiv` and along `F⁻¹` (`F⁻¹(p) = p`, `F⁻¹([ϖ]) = [ϖ^{1/p}]`).
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-frobenius-action-on-the-fargues-fontaine-curve-s-underlying. -/
noncomputable def Y.frobeniusHomeomorph [CharP O p] [PerfectRing O p] : Y p ϖ ≃ₜ Y p ϖ :=
  have hφ : WittVector.frobenius (WittVector.teichmuller p ϖ) = WittVector.teichmuller p ϖ ^ p := by
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]
  let F := WittVector.frobeniusEquiv p O
  have hψ : F.symm (WittVector.teichmuller p ϖ) =
      WittVector.teichmuller p ((_root_.frobeniusEquiv O p).symm ϖ) := by
    rw [F.symm_apply_eq, WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_apply_frobeniusEquiv_symm]
  have hψp : F.symm (WittVector.teichmuller p ϖ) ^ p = WittVector.teichmuller p ϖ := by
    rw [hψ, ← map_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  { toFun := Y.comap (F : WittVector p O →+* WittVector p O)
      (map_frobenius_idealOfDefinition_le p ϖ)
      ⟨p, by
        show _ ∈ Ideal.span {WittVector.frobenius (WittVector.teichmuller p ϖ)}
        rw [hφ]; exact Ideal.mem_span_singleton_self _⟩
    invFun := Y.comap (F.symm : WittVector p O →+* WittVector p O)
      (map_frobeniusEquiv_symm_idealOfDefinition_le p ϖ)
      ⟨1, Ideal.mem_span_singleton'.2 ⟨F.symm (WittVector.teichmuller p ϖ) ^ (p - 1), by
        show _ * F.symm _ = _
        rw [pow_one, pow_sub_one_mul (Fact.out : p.Prime).ne_zero, hψp]⟩⟩
    left_inv := fun x => Subtype.ext <| ValuativeRel.ext <| funext₂ fun a b => by
      show x.1.vle (F (F.symm a)) (F (F.symm b)) = x.1.vle a b
      rw [F.apply_symm_apply, F.apply_symm_apply]
    right_inv := fun x => Subtype.ext <| ValuativeRel.ext <| funext₂ fun a b => by
      show x.1.vle (F.symm (F a)) (F.symm (F b)) = x.1.vle a b
      rw [F.symm_apply_apply, F.symm_apply_apply]
    continuous_toFun := (Y.comap _ _ _).continuous
    continuous_invFun := (Y.comap _ _ _).continuous }

variable (p ϖ)

/-- `W(O)[p/[ϖ^{1/r}], [ϖ^{1/s}]/p] ⊆ W(O)[1/(p[ϖ])]` up to integral closure: for `r = a/b`,
`s = d/c` in lowest terms it is generated by `pᵃ/[ϖ]ᵇ = p^{a+b}/(p[ϖ])ᵇ` and
`[ϖ]ᶜ/pᵈ = [ϖ]^{c+d}/(p[ϖ])ᵈ`, the `a`-th and `d`-th powers of the two fractions.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
noncomputable abbrev intervalRingPre (s r : ℚ) : Subalgebra (WittVector p O)
    (Localization.Away ((p : WittVector p O) * WittVector.teichmuller p ϖ)) :=
  Algebra.adjoin _ {algebraMap _ _ ((p : WittVector p O) ^ (r.num.toNat + r.den)) *
      IsLocalization.Away.invSelf ((p : WittVector p O) * WittVector.teichmuller p ϖ) ^ r.den,
    algebraMap _ _ (WittVector.teichmuller p ϖ ^ (s.den + s.num.toNat)) *
      IsLocalization.Away.invSelf ((p : WittVector p O) * WittVector.teichmuller p ϖ) ^ s.num.toNat}

/-- The integral closure of `W(O)[p/[ϖ^{1/r}], [ϖ^{1/s}]/p]` in the same ring with `p` inverted.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
noncomputable abbrev intervalClosure (s r : ℚ) : Type u :=
  integralClosure (intervalRingPre p ϖ s r) (Localization.Away (p : intervalRingPre p ϖ s r))

/-- `R_F^{[s,r],+}`, the `p`-adic completion of `intervalClosure`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
abbrev intervalRingPlus (s r : ℚ) : Type u := PeriodSheaf.CompletedPlus (intervalClosure p ϖ s r) p

/-- `R_F^{[s,r]} = R_F^{[s,r],+}[1/p]`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
abbrev intervalRing (s r : ℚ) : Type u := PeriodSheaf.Completed (intervalClosure p ϖ s r) p

/-- The punctured disc `Y_(0,r] = Y_{(0,r]}`, monotone in `r`.
See more: caraiani-scholze-generic-part, Definition 3.2.10.
See more: scholze-weinstein-berkeley, Definition 13.4.3.
Catalogue: nt-def-extended-robba-ring. -/
def Y.puncturedDisc : Set.Ioi (0 : ℝ) ⥤ Opens (Y p ϖ) :=
  Monotone.functor (f := fun r => Y.interval p ϖ (Set.Ioc 0 r)) fun _ _ h =>
    interior_mono (Set.preimage_mono (Set.Ioc_subset_Ioc_right h))

variable {p ϖ}

/-- A `φ`-module over `(R, σ)`, `σ` a ring automorphism: a finite projective `R`-module `M` with
a `σ`-semilinear automorphism `Φ` (additive, `Φ (a • m) = σ a • Φ m`).
See more: caraiani-scholze-generic-part, Definition 3.2.11.
Catalogue: nt-def-module-over-the-robba-ring. -/
structure PhiModule {R : Type u} [CommRing R] (σ : R ≃+* R) (M : Type v) [AddCommGroup M]
    [Module R M] where
  /-- `M` is finitely generated. -/
  finite : Module.Finite R M
  /-- `M` is projective. -/
  projective : Module.Projective R M
  /-- The automorphism `Φ`. -/
  frob : M ≃+ M
  /-- `Φ` is `σ`-semilinear. -/
  frob_smul : ∀ (a : R) (m : M), frob (a • m) = σ a • frob m

variable (p) in
/-- The valuative relation `|g(a)| ≤ |g(b)|` of a ring homomorphism `g` as in `Y.ofRingHom` is a
point of `Y_(0,∞)`. -/
theorem Y.ofValuation_comap_mem {C : Type*} [NormedField C] [IsUltrametricDist C]
    (g : WittVector p O →+* C) (hg : ∀ a, ‖g a‖ ≤ 1) (hp : ‖(p : C)‖ < 1)
    (hϖ : ‖g (WittVector.teichmuller p ϖ)‖ < 1)
    (h0 : g ((p : WittVector p O) * WittVector.teichmuller p ϖ) ≠ 0) :
    @ValuativeRel.IsContinuous _ _ (idealOfDefinition p ϖ).adicTopology
        (ValuativeRel.ofValuation ((NormedField.valuation (K := C)).comap g)) ∧
      (∀ a, (ValuativeRel.ofValuation ((NormedField.valuation (K := C)).comap g)).vle a 1) ∧
        ¬ (ValuativeRel.ofValuation ((NormedField.valuation (K := C)).comap g)).vle
          ((p : WittVector p O) * WittVector.teichmuller p ϖ) 0 :=
  ⟨fun b => by
    let _ := (idealOfDefinition p ϖ).adicTopology
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    replace ha : ‖g a‖ < ‖g b‖ := by
      change ¬ NormedField.valuation (g b) ≤ NormedField.valuation (g a) at ha
      simpa only [NormedField.valuation_apply, not_le, ← NNReal.coe_lt_coe, coe_nnnorm] using ha
    let t := WittVector.teichmuller p ϖ
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt ha) (max_lt hp hϖ)
    obtain ⟨k, hk⟩ := exists_idealOfDefinition_pow_le p ϖ n
    refine ((idealOfDefinition p ϖ).hasBasis_nhds_adic a).mem_iff.2 ⟨k, trivial, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 (hk hy)
    have hy' : ‖g (c * (p : WittVector p O) ^ n) + g (d * t ^ n)‖ < ‖g b‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;>
        simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
      · exact (mul_le_of_le_one_left (by positivity) (hg c)).trans_lt
          ((pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) n).trans_lt hn)
      · exact (mul_le_of_le_one_left (by positivity) (hg d)).trans_lt
          ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) n).trans_lt hn)
    show ¬ NormedField.valuation (g b) ≤ NormedField.valuation (g (a + _))
    simp only [NormedField.valuation_apply, not_le, ← NNReal.coe_lt_coe, coe_nnnorm, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hy'),
    fun a => by
      show NormedField.valuation (g a) ≤ NormedField.valuation (g 1)
      simpa only [NormedField.valuation_apply, map_one, nnnorm_one, ← NNReal.coe_le_coe,
        coe_nnnorm, NNReal.coe_one] using hg a,
    by
      show ¬ NormedField.valuation (g _) ≤ NormedField.valuation (g 0)
      simpa only [map_zero, nonpos_iff_eq_zero, map_eq_zero] using h0⟩

variable (p) in
/-- The rank-one point `a ↦ |g(a)|` of `Y_(0,∞)` for a ring homomorphism `g : W(O) → C` to a
nonarchimedean normed field with `|g| ≤ 1`, `|p|_C < 1`, `|g([ϖ])| < 1` and `g(p[ϖ]) ≠ 0`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-the-point-of-the-fargues-fontaine-curve. -/
noncomputable def Y.ofRingHom {C : Type*} [NormedField C] [IsUltrametricDist C]
    (g : WittVector p O →+* C) (hg : ∀ a, ‖g a‖ ≤ 1) (hp : ‖(p : C)‖ < 1)
    (hϖ : ‖g (WittVector.teichmuller p ϖ)‖ < 1)
    (h0 : g ((p : WittVector p O) * WittVector.teichmuller p ϖ) ≠ 0) : Y p ϖ :=
  ⟨ValuativeRel.ofValuation ((NormedField.valuation (K := C)).comap g),
    Y.ofValuation_comap_mem p g hg hp hϖ h0⟩

variable (p) (C : Type u) [NormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : (NormedField.valuation (K := C)).valuationSubring)]
  [IsAdicComplete (Ideal.span {(p : (NormedField.valuation (K := C)).valuationSubring)})
    (NormedField.valuation (K := C)).valuationSubring]

/-- The point `∞` for `F = C♭`: the valuation `a ↦ |θ(a)|_C` on `W(O_F)`, `O_F` the tilt
`PreTilt O_C p` and `θ : W(O_F) → O_C` Mathlib's `WittVector.fontaineTheta`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-the-point-of-the-fargues-fontaine-curve. -/
@[instance_reducible]
noncomputable def infinityPoint :
    ValuativeRel (WittVector p (PreTilt (NormedField.valuation (K := C)).valuationSubring p)) :=
  (ValuativeRel.ofValuation (NormedField.valuation (K := C))).comap
    ((NormedField.valuation (K := C)).valuationSubring.subtype.comp (WittVector.fontaineTheta _ p))

/-- The point `∞ ∈ Y_(0,∞)` for `F = C♭`, `ϖ ∈ O_F` with `0 < |ϖ^♯| < 1` and `C` of characteristic
`0`: the rank-one point `a ↦ |θ(a)|_C`, whose underlying relation is `infinityPoint p C`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-con-the-point-of-the-fargues-fontaine-curve. -/
noncomputable def Y.infinity [CharZero C]
    (ϖ : PreTilt (NormedField.valuation (K := C)).valuationSubring p)
    (h0 : 0 < ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖ < 1) :
    Y p ϖ :=
  Y.ofRingHom p ((NormedField.valuation (K := C)).valuationSubring.subtype.comp
      (WittVector.fontaineTheta _ p))
    (fun a => by
      have := NNReal.coe_le_coe.2 (WittVector.fontaineTheta _ p a).2
      simpa only [NormedField.valuation_apply, coe_nnnorm, NNReal.coe_one, RingHom.coe_comp,
        ValuationSubring.coe_subtype, Function.comp_apply] using this)
    (by
      have := (Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one.not.1
        (Fact.out : ¬IsUnit (p : (NormedField.valuation (K := C)).valuationSubring))
      have := lt_of_le_of_ne ((Valuation.valuationSubring.integers _).map_le_one _) this
      simpa only [map_natCast, NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm,
        NNReal.coe_one] using this)
    (by simpa only [RingHom.coe_comp, ValuationSubring.coe_subtype, Function.comp_apply,
      WittVector.fontaineTheta_teichmuller] using h1)
    (by
      simpa only [RingHom.coe_comp, ValuationSubring.coe_subtype, Function.comp_apply, map_mul,
        map_natCast, WittVector.fontaineTheta_teichmuller, MulMemClass.coe_mul,
        SubringClass.coe_natCast, ne_eq, mul_eq_zero, Nat.cast_eq_zero,
        (Fact.out : p.Prime).ne_zero, ZeroMemClass.coe_eq_zero, false_or] using norm_pos_iff.1 h0)

end FarguesFontaine
