import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.ComplexCharts
import Canon.Lemmas.Links2.LocalHomology.Excision
import Canon.Lemmas.Links2.SingularHomology.SimplexFrame
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The fundamental class of a vector space in Borel–Moore homology

Let `E` be a real normed space with the basis `b` and `E⁺` its one-point compactification.  There is
a class in `H_n(E⁺, ∞; R)` whose image in `H_n(E⁺, E⁺ ∖ y; R)` is, for every point `y` of `E`, the
class of the affine simplex around `y` spanned by `b`.  It is the class of a singular simplex that
is stretched so that its boundary goes to `∞`.  The local homology at `y` is free on that class, so
that no other multiple of the fundamental class has this property.
-/

universe u

open CategoryTheory Module AlgebraicTopology Published2.PairHomotopy Filter TopCat
open scoped Topology OnePoint

noncomputable section

namespace ComplementaryLemmas

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector `c⁻¹ v` for `c ≠ 0`, and the point at infinity for `c = 0`. -/
def ratioPoint (p : E × ℝ) : OnePoint E :=
  open scoped Classical in if p.2 = 0 then ∞ else ((p.2⁻¹ • p.1 : E) : OnePoint E)

/-- The value for `c ≠ 0`. -/
theorem ratioPoint_of_ne {p : E × ℝ} (hp : p.2 ≠ 0) :
    ratioPoint p = ((p.2⁻¹ • p.1 : E) : OnePoint E) :=
  if_neg hp

/-- The quotient `c⁻¹ v` depends continuously on `v` and `c`, unless both are zero. -/
theorem continuousAt_ratioPoint [FiniteDimensional ℝ E] {p : E × ℝ} (hp : p.2 = 0 → p.1 ≠ 0) :
    ContinuousAt ratioPoint p := by
  by_cases h : p.2 = 0
  · have hp' : ratioPoint p = ∞ := if_pos h
    rw [ContinuousAt, hp', ← nhdsWithin_univ, ← Set.union_compl_self {q : E × ℝ | q.2 = 0},
      nhdsWithin_union, tendsto_sup]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (if_pos hq).symm
    · have : ProperSpace E := FiniteDimensional.proper_real E
      have h1 : Tendsto (fun q : E × ℝ => q.2⁻¹ • q.1) (𝓝[{q : E × ℝ | q.2 = 0}ᶜ] p)
          (coclosedCompact E) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        have h2 : Tendsto (fun q : E × ℝ => q.2) (𝓝[{q : E × ℝ | q.2 = 0}ᶜ] p) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨h ▸ (continuous_snd.tendsto p).mono_left nhdsWithin_le_nhds,
            self_mem_nhdsWithin⟩
        have h3 : Tendsto (fun q : E × ℝ => ‖q.1‖) (𝓝[{q : E × ℝ | q.2 = 0}ᶜ] p) (𝓝 ‖p.1‖) :=
          ((continuous_norm.comp continuous_fst).tendsto p).mono_left nhdsWithin_le_nhds
        refine (((tendsto_norm_inv_nhdsNE_zero_atTop (α := ℝ)).comp h2).atTop_mul_pos
          (norm_pos_iff.2 (hp h)) h3).congr fun q => ?_
        rw [norm_smul]
        rfl
      refine (OnePoint.tendsto_coe_infty.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (if_neg hq).symm
  · have h1 : ContinuousAt (fun q : E × ℝ => ((q.2⁻¹ • q.1 : E) : OnePoint E)) p :=
      OnePoint.continuous_coe.continuousAt.comp
        ((continuousAt_snd.inv₀ h).smul continuousAt_fst)
    refine h1.congr ?_
    filter_upwards [continuousAt_snd.eventually_ne h] with q hq
    exact (ratioPoint_of_ne hq).symm

/-- The map `y ↦ c(y)⁻¹ a(y)` into the one-point compactification, for continuous `a` and `c` that
have no common zero. -/
def stretchMap [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y] (a : C(Y, E)) (c : C(Y, ℝ))
    (h : ∀ y, c y = 0 → a y ≠ 0) : C(Y, OnePoint E) :=
  ⟨fun y => ratioPoint (a y, c y), continuous_iff_continuousAt.2 fun y =>
    (continuousAt_ratioPoint (h y)).comp (a.continuous.prodMk c.continuous).continuousAt⟩

variable (R : Type u) [CommRing R] {n : ℕ} (b : Basis (Fin n) ℝ E)

/-- **The fundamental class of a vector space.**  The pair of the one-point compactification of `E`
and its point at infinity has a class in degree `n` that restricts at every point `y` of `E` to the
class of the affine simplex around `y` spanned by the basis `b`. -/
theorem exists_onePointClass :
    ∃ w : (relativeSingularHomologyFunctor R (n : ℤ)).obj (pair (of (OnePoint E)) {∞}),
      ∀ (y : E) (h : ({∞} : Set (OnePoint E)) ⊆ {(y : OnePoint E)}ᶜ),
        ((relativeSingularHomologyFunctor R (n : ℤ)).map (pairRestrict _ h)).hom w =
          simplexClass R (X := of (OnePoint E)) {(y : OnePoint E)}ᶜ
            ((⟨(↑), OnePoint.continuous_coe⟩ : C(E, OnePoint E)).comp
              (SingularSimplex.affine (frameSimplex b y))) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let A : C(stdSimplex ℝ (Fin (n + 1)), E) := SingularSimplex.affine (frameSimplex b 0)
  let m : C(stdSimplex ℝ (Fin (n + 1)), ℝ) := ⟨fun t => ∏ k, t k, by
    refine continuous_finsetProd _ fun k _ => ?_
    exact (continuous_apply k).comp continuous_subtype_val⟩
  have hA {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∃ k, t k = 0) : A t ≠ 0 :=
    affine_frameSimplex_ne b 0 ht
  have hm0 {t : stdSimplex ℝ (Fin (n + 1))} : m t = 0 ↔ ∃ k, t k = 0 := by
    change ∏ k, t k = 0 ↔ _
    rw [Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and]
  have hmn (t : stdSimplex ℝ (Fin (n + 1))) : 0 ≤ m t := by
    change 0 ≤ ∏ k, t k
    exact Finset.prod_nonneg fun k _ => stdSimplex.zero_le t k
  let s₀ := stretchMap A m fun t ht => hA (hm0.1 ht)
  refine ⟨simplexClass R (X := of (OnePoint E)) {∞} s₀, fun y h => ?_⟩
  have hs₀ {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∃ i, t i = 0) : s₀ t = ∞ := if_pos (hm0.2 ht)
  have e := map_simplexClass R (X := of (OnePoint E)) (Y := of (OnePoint E)) (A := {∞})
    (B := {(y : OnePoint E)}ᶜ) (pairRestrict _ h) (𝟙 _) rfl (s := s₀) (fun t ht => hs₀ ht)
    (s' := s₀) fun _ => rfl
  refine e.trans ?_
  -- the simplex is moved by `y`, with its boundary at infinity
  let K : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, OnePoint E) :=
    stretchMap ⟨fun q => A q.1 + m q.1 • (q.2 : ℝ) • y, by fun_prop⟩ ⟨fun q => m q.1, by fun_prop⟩
      fun q hq => by
        change A q.1 + m q.1 • (q.2 : ℝ) • y ≠ 0
        rw [show m q.1 = 0 from hq, zero_smul, add_zero]
        exact hA (hm0.1 hq)
  -- then it shrinks to the affine simplex around `y`
  let c : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, ℝ) :=
    ⟨fun q => (1 - (q.2 : ℝ)) * m q.1 + q.2, by fun_prop⟩
  have hc0 {q : stdSimplex ℝ (Fin (n + 1)) × unitInterval} (hq : c q = 0) :
      m q.1 = 0 ∧ (q.2 : ℝ) = 0 := by
    have h1 : (1 - (q.2 : ℝ)) * m q.1 + q.2 = 0 := hq
    have h2 := mul_nonneg (sub_nonneg.2 q.2.2.2) (hmn q.1)
    have h3 : (q.2 : ℝ) = 0 := le_antisymm (by linarith) q.2.2.1
    exact ⟨by simpa [h3] using h1, h3⟩
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, OnePoint E) :=
    stretchMap ⟨fun q => A q.1 + c q • y, by fun_prop⟩ c fun q hq => by
      change A q.1 + c q • y ≠ 0
      rw [hq, zero_smul, add_zero]
      exact hA (hm0.1 (hc0 hq).1)
  have hK {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∃ i, t i = 0) (r : unitInterval) :
      K (t, r) ∈ ({(y : OnePoint E)}ᶜ : Set (OnePoint E)) := by
    have h1 : K (t, r) = ∞ := if_pos (hm0.2 ht)
    rw [h1]
    exact OnePoint.infty_ne_coe y
  have hH {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∃ i, t i = 0) (r : unitInterval) :
      H (t, r) ∈ ({(y : OnePoint E)}ᶜ : Set (OnePoint E)) := by
    have h1 : c (t, r) = r := by
      change (1 - (r : ℝ)) * m t + r = r
      rw [hm0.2 ht, mul_zero, zero_add]
    by_cases hr : (r : ℝ) = 0
    · have h2 : H (t, r) = ∞ := if_pos (h1.trans hr)
      rw [h2]
      exact OnePoint.infty_ne_coe y
    · have h2 : H (t, r) = (((c (t, r))⁻¹ • (A t + c (t, r) • y) : E) : OnePoint E) :=
        if_neg (h1.trans_ne hr)
      rw [h2, h1, smul_add, inv_smul_smul₀ hr]
      intro h3
      have h4 := add_eq_right.1 (OnePoint.coe_injective h3)
      exact hA ht ((smul_eq_zero.1 h4).resolve_left (inv_ne_zero hr))
  let s₁ : C(stdSimplex ℝ (Fin (n + 1)), OnePoint E) := K.comp ⟨fun t => (t, 1), by fun_prop⟩
  have h₀ (t : stdSimplex ℝ (Fin (n + 1))) : s₀ t = K (t, 0) := by
    change ratioPoint (A t, m t) = ratioPoint (A t + m t • ((0 : unitInterval) : ℝ) • y, m t)
    rw [Set.Icc.coe_zero, zero_smul, smul_zero, add_zero]
  have h₁ (t : stdSimplex ℝ (Fin (n + 1))) : s₁ t = H (t, 0) := by
    have h1 : c (t, 0) = m t := by
      change (1 - ((0 : unitInterval) : ℝ)) * m t + ((0 : unitInterval) : ℝ) = m t
      rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
    change ratioPoint (A t + m t • ((1 : unitInterval) : ℝ) • y, m t) =
      ratioPoint (A t + c (t, 0) • y, c (t, 0))
    rw [h1, Set.Icc.coe_one, one_smul]
  have h₂ (t : stdSimplex ℝ (Fin (n + 1))) :
      ((SingularSimplex.affine (frameSimplex b y) t : E) : OnePoint E) = H (t, 1) := by
    have h1 : c (t, 1) = 1 := by
      change (1 - ((1 : unitInterval) : ℝ)) * m t + ((1 : unitInterval) : ℝ) = 1
      rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add]
    have h2 : H (t, 1) = (((c (t, 1))⁻¹ • (A t + c (t, 1) • y) : E) : OnePoint E) :=
      if_neg (h1.trans_ne one_ne_zero)
    rw [h2, h1, inv_one, one_smul, one_smul]
    refine congrArg _ ((affine_frameSimplex b y t).trans ?_)
    rw [show A t = _ from affine_frameSimplex b 0 t, zero_add, add_comm]
  refine (simplexClass_eq_of_homologousRel R (X := of (OnePoint E)) (s' := s₁)
    (fun t ht => h₀ t ▸ hK ht 0) (fun t ht => hK ht 1)
    (Manifold.homologousRel_single_ofMap_of_homotopy _ K (fun t ht r => hK ht r) h₀
      fun _ => rfl)).trans
    (simplexClass_eq_of_homologousRel R (X := of (OnePoint E)) (fun t ht => hK ht 1)
      (fun t ht => Set.mem_of_eq_of_mem (h₂ t) (hH ht 1))
      (Manifold.homologousRel_single_ofMap_of_homotopy _ H (fun t ht r => hH ht r) h₁ h₂))

/-- **Generators go to generators.**  An open embedding `f` carries a singular simplex that
generates the local homology at `x` freely to one that generates the local homology at `f x` freely.
-/
theorem bijective_smul_simplexClass_comp {X Y : TopCat.{u}} [T1Space Y] (f : C(X, Y))
    (hf : Topology.IsOpenEmbedding f) {x : X} {s : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (hs : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → s t ∈ ({x}ᶜ : Set X))
    (h : Function.Bijective fun r : R => r • simplexClass R {x}ᶜ s) :
    Function.Bijective fun r : R => r • simplexClass R {f x}ᶜ (f.comp s) := by
  let a : of ({x}ᶜ : Set X) ⟶ of ({f x}ᶜ : Set Y) :=
    ofHom ⟨fun p => ⟨f p.1, fun hp => p.2 (hf.injective hp)⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let φ : pair X {x}ᶜ ⟶ pair Y {f x}ᶜ := Arrow.homMk a (ofHom f) rfl
  have hiso : IsIso ((relativeSingularHomologyFunctor R (n : ℤ)).map φ) := by
    refine Published2.LocalHomology.isIso_map_of_interior_union R (pair X {x}ᶜ).hom
      (pair Y {f x}ᶜ).hom a (ofHom f) rfl .subtypeVal .subtypeVal hf.isEmbedding (fun p q hpq => ?_)
      (Set.eq_univ_of_forall fun z => ?_) n
    · refine ⟨⟨p, fun hp => q.2 ?_⟩, rfl, Subtype.ext hpq⟩
      rw [Set.mem_singleton_iff.1 hp] at hpq
      exact hpq.symm
    · by_cases hz : z = f x
      · exact Or.inl (mem_interior.2 ⟨Set.range f, subset_rfl, hf.isOpen_range, x, hz.symm⟩)
      · exact Or.inr (mem_interior.2 ⟨{f x}ᶜ, fun q hq => ⟨⟨q, hq⟩, rfl⟩,
          isOpen_compl_singleton (X := Y), hz⟩)
  have key := map_simplexClass R φ (ofHom f) rfl hs (s' := f.comp s) fun _ => rfl
  have e : (fun r : R => r • simplexClass R {f x}ᶜ (f.comp s)) =
      ((relativeSingularHomologyFunctor R (n : ℤ)).map φ).hom ∘
        fun r : R => r • simplexClass R {x}ᶜ s :=
    funext fun r => ((map_smul _ r _).trans (congrArg (r • ·) key)).symm
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso _).comp h

end ComplementaryLemmas
