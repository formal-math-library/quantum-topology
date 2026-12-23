/-
Domain antichains of strongly admissible Spin^c structures.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.Additive

/-!
# The differential of `-` and `∞` on a strongly admissible diagram

Two classes of one index with the same ends have domains that differ by a periodic domain `P` and
a multiple `m` of the surface, and then `P` pairs to twice `m` with the first Chern class.  Strong
admissibility forbids such a difference of one sign unless it is zero, so the generators of the
structure have a strong domain antichain (Ozsváth and Szabó, Lemma 4.14).  Hence the counts have
finite support and the differential is defined on all levels.  The value of the pairing on the
difference enters as a hypothesis.

## Main definitions

* `FloerAnalysis.AnalyticBridge.HasIndexPairing D s G`: that hypothesis, for the generators in `G`.

## Main results

* `FloerAnalysis.AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible`: the antichain.
* `FloerAnalysis.AnalyticBridge.hasFiniteSupport_count`: the finite support.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.AnalyticBridge

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)

/-- For two classes of one index with the same ends in `G`, with domains `f` and `f'` that differ
by `m` at the basepoint, the periodic domain `f - f' + m` pairs to `2 m` with the first Chern
class of `s`. -/
def HasIndexPairing (s : Manifold.VectorFieldClass (𝓡 3) M) (G : Set D.Generator) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ φ' : Cls D.lower D.upper x y) (f f' : D.Surface → ℤ) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' →
    HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i)
      (extend D.inclusion (fun p => f p - f' p + (f' D.basepoint - f D.basepoint)) 0) s
      (2 * (f' D.basepoint - f D.basepoint))

variable {D hd}

/-- A periodic domain on the surface with pairing `2 n ≥ 0` and no multiplicity greater than `n`
is zero on a strongly admissible diagram. -/
theorem eq_zero_of_le_of_isStronglyAdmissible {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : IsStronglyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    {P : D.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P) (n : ℕ)
    (hn : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s (2 * n))
    (hle : ∀ p ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper), P p ≤ n) :
    ∀ p ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper), P p = 0 := by
  have hι := D.isDiagram.complexStructure
  have hinj := hι.isEmbedding.injective
  have he : extend D.inclusion P 0 ∘ D.inclusion = P := funext fun x => hinj.extend_apply P 0 x
  have hset : (D.lowerBody ∩ D.upperBody) \ (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i)
      ∪ Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) =
      D.inclusion '' (univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)) := by
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← hι.range_eq, ← image_univ,
      Manifold3.image_sdiff_union hinj]
  have himg := Diag.isPeriodicDomain_image hι.isEmbedding (φ := extend D.inclusion P 0)
    (by rwa [he])
  rw [image_univ, hι.range_eq, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp,
    image_singleton] at himg
  by_contra! hne
  obtain ⟨p, hp, hp0⟩ := hne
  obtain ⟨y, hy, hlt⟩ := hs _ himg
    ⟨D.inclusion p, hset ▸ mem_image_of_mem _ hp, by rwa [hinj.extend_apply]⟩ n hn
  rw [hset] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [hinj.extend_apply] at hlt
  exact (hle q hq).not_gt hlt

/-- The zero domain pairs to zero. -/
theorem eq_zero_of_hasChernPairing_zero {s : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ}
    (h : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => 0) s k) : k = 0 := by
  have := SpinAdmissible.hasChernPairing_add D.isDiagram.isPointed h h
    (c := k) (by simpa using h)
  omega

/-- **A strongly admissible Spin^c structure has a strong domain antichain.** -/
theorem hasStrongDomainAntichain_of_isStronglyAdmissible
    {s : Manifold.VectorFieldClass (𝓡 3) M} {G : Set D.Generator}
    (hs : IsStronglyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    (hμ : HasIndexPairing D s G) :
    FlavourLevels.HasStrongDomainAntichain (pointed D hd) G := by
  intro x hx y hy φ φ' f f' μ hind hind' hf hf' hle q hq
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  set m := f' D.basepoint - f D.basepoint
  set P : D.Surface → ℤ := fun p => f p - f' p + m
  have hper : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P := by
    obtain ⟨h₁, h₂, h₃⟩ := IsDomain.isPeriodicDomain_sub
      (fun i => ((pointed D hd).isClosed_circles i).1)
      (fun i => ((pointed D hd).isClosed_circles i).2) hf' hf (B := ∅) (by simp)
    refine ⟨fun p hp q hq => ?_, fun q hq => ?_, fun p hp c hc q hq => ?_⟩
    · have := h₁ p hp q hq
      simp only [Pi.sub_apply] at this
      change f q - f' q + m = f p - f' p + m
      rw [this]
    · rw [mem_singleton_iff] at hq
      simp only [P, m, hq]
      ring
    · have h' := h₃ p hp c hc q hq
      rw [Manifold3.sum_neg_one_pow_mul_quarter fun j => (f - f') (q j)] at h'
      simp only [Pi.sub_apply] at h'
      rw [Manifold3.sum_neg_one_pow_mul_quarter fun j => P (q j)]
      simp only [P]
      linarith
  have hle' : ∀ p ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper),
      f p ≤ f' p := fun p hp => hle p hp.2
  have hm : 0 ≤ m := sub_nonneg.2 (hle _ hz)
  have hC := hμ x hx y hy φ φ' f f' μ hind hind' hf hf'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
  have hzero := eq_zero_of_le_of_isStronglyAdmissible hs hper n (by rw [← hn]; exact hC)
    fun p hp => by have := hle' p hp; simp only [P]; omega
  have hm0 : m = 0 := by
    obtain ⟨e, he, u, hu, θ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hC
    obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, hl₁, hl₂, hj⟩ := h₆
    have h0 : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (fun _ => 0) s (2 * m) := by
      refine ⟨e, he, u, hu, θ, h₁, h₂, h₃, h₄, h₅,
        ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, hl₁, hl₂, fun y hy => ?_⟩, h₇⟩
      rw [hj y hy]
      have hι := D.isDiagram.complexStructure
      rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← hι.range_eq, ← image_univ,
        ← Manifold3.image_sdiff_union hι.isEmbedding.injective] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      rw [hι.isEmbedding.injective.extend_apply, show f p - f' p +
        (f' D.basepoint - f D.basepoint) = 0 from hzero p hp]
    have := eq_zero_of_hasChernPairing_zero h0
    omega
  have := hzero q ⟨mem_univ _, hq⟩
  simp only [P, hm0, add_zero, sub_eq_zero] at this
  exact this

/-- **The counts have finite support** on a strongly admissible diagram, so the differential is
defined on the levels of every flavour. -/
theorem hasFiniteSupport_count {J : D.StructurePath} (hJ : IsRegular D hd J)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {G : Set D.Generator}
    (hs : IsStronglyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    (hμ : HasIndexPairing D s G) :
    FlavourLevels.HasFiniteSupport (count D J G) :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  (data D hd).hasFiniteSupport_setCount (by norm_num) ENNReal.ofNat_ne_top rfl (0 : Fin 1)
    (hasStrongDomainAntichain_of_isStronglyAdmissible hs hμ) hJ.1 hJ.2

end FloerAnalysis.AnalyticBridge
