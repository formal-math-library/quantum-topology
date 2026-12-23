/-
Lemmas only: signs of domains pass from a diagram to a finger model over it.
-/
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.Characters
import Canon.Lemmas.FloerAnalysis.BP.FingerCopy
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling

/-!
# Signs of domains on a finger model

A function on the regions of a finger model with the corners of two generators is one of the
smaller diagram, up to multiples of the half moon, the finger and the lens.  The smaller function
is unique, so a sign of the functions on the smaller diagram is one on the finger model, and there
it is one on the half moon and on the finger.

## Main results

* `ComparisonTheorems.HatHomology.IsSmaller`: the smaller function.
* `ComparisonTheorems.HatHomology.exists_isDomainSign_finger`: the sign on the finger model.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.BP.PairData
open FarFloer.Based (IsDomainBetween IsDomainSign isDomainBetween_of_isDomain)
open FarFloer.Signs (toBasedDiagram)
open FarFloer.Sutured (isDomainBetween_add)
open scoped Topology

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- The function `g` on the regions of the smaller diagram is the function `f` on those of the
finger model, from the new point `u` to `v`, less multiples of the bigons. -/
def IsSmaller (P : PairData D) (H V L : Set D.Surface) (j : Fin D.k) (x₀ u v : D.Surface)
    (f g : D.Surface → ℤ) : Prop :=
  (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧ ∃ m : ℤ,
    ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper),
      f x = g x + m * fingerDomain H V x +
        (f P.p - f (D.w j)) * (L.indicator 1 + H.indicator 1 : D.Surface → ℤ) x +
        (height x₀ u - height x₀ v) * H.indicator 1 x

/-- The smaller function is unique. -/
theorem IsSmaller.eqOn (h : P.IsFingerModel H V L j x₀ y₀) {u v : D.Surface}
    (hu : u ∈ range P.a ∩ range P.b) {f g g' : D.Surface → ℤ}
    (hg : IsSmaller P H V L j x₀ u v f g) (hg' : IsSmaller P H V L j x₀ u v f g') :
    EqOn g g' (offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  obtain ⟨hgc, m, hm⟩ := hg
  obtain ⟨hgc', m', hm'⟩ := hg'
  have hw : D.w j ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) := by
    simpa [offCurves, curveUnion] using P.addPair.w_notMem j.succ
  have hwn := h.w_notMem j
  rw [mem_union, not_or] at hwn
  have hval : g u = g' u := by
    rw [← (h.toIsFinger.apply_eq hu hgc).2, ← (h.toIsFinger.apply_eq hu hgc').2]
    have h1 := (hm _ hw).symm.trans (hm' _ hw)
    simpa [fingerDomain, hwn, h.w_notMem_lens j] using h1
  obtain ⟨⟨q, -, hqH, hqoff⟩, -⟩ := h.toIsFinger.exists_mem_near hu univ_mem
  have hqV : q ∉ V := fun hV => disjoint_left.1 h.disjoint hqH hV
  have hmm : m = m' := by
    have h1 := (hm q hqoff).symm.trans (hm' q hqoff)
    rw [h.apply_half hu hgc hqH, h.apply_half hu hgc' hqH, hval] at h1
    simpa [fingerDomain, hqH, hqV] using h1
  subst hmm
  refine P.eqOn_offCurves_of_eqOn hgc hgc' fun x hx => ?_
  linarith [hm x hx, hm' x hx]

/-- A function between two generators of the finger model has a smaller one between the
generators of the smaller diagram. -/
theorem exists_isSmaller (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d) {t t' : D.Generator}
    {u v : ↥(range P.a ∩ range P.b)} {f : D.Surface → ℤ}
    (hf : IsDomainBetween (toBasedDiagram P.addPair) (P.generatorEquiv (t, u))
      (P.generatorEquiv (t', v)) f) :
    ∃ g, IsSmaller P H V L j x₀ u v f g ∧ IsDomainBetween (toBasedDiagram D) t t' g := by
  obtain ⟨φ, hφ⟩ := FloerAnalysis.exists_isDomain_of_hasCorners P.addPair.isCurveFamily_lower
    P.addPair.isCurveFamily_upper P.addPair.crosses (Nat.le_succ_of_le hd2) hf.eq_on_regions
    hf.hasCorners (P.generatorEquiv (t, u)).2 (P.generatorEquiv (t', v)).2
  obtain ⟨μ, hμ, -⟩ := (hasIndexFormula P.addPair _ _ φ).1
  obtain ⟨ψ, g, ν, m, hψ, -, hgc, -, -, heq, -⟩ :=
    h.exists_smaller_multiplicities hd2 (hasIndexFormula P.addPair) hφ hμ
  exact ⟨g, ⟨hgc, m, heq⟩, isDomainBetween_of_isDomain (B := toBasedDiagram D) hψ⟩

/-- Smaller functions add up. -/
theorem IsSmaller.add {u v w : D.Surface} {f f' g g' : D.Surface → ℤ}
    (hg : IsSmaller P H V L j x₀ u v f g) (hg' : IsSmaller P H V L j x₀ v w f' g') :
    IsSmaller P H V L j x₀ u w (f + f') (g + g') := by
  obtain ⟨hgc, m, hm⟩ := hg
  obtain ⟨hgc', m', hm'⟩ := hg'
  refine ⟨fun x hx => ?_, m + m', fun x hx => ?_⟩
  · filter_upwards [hgc x hx, hgc' x hx] with y hy hy'
    simp [hy, hy']
  · simp only [Pi.add_apply, hm x hx, hm' x hx]
    ring

/-- A constant passes to the smaller function. -/
theorem IsSmaller.add_const {u v : D.Surface} {f f' g : D.Surface → ℤ}
    (hg : IsSmaller P H V L j x₀ u v f g) (k : ℤ)
    (hf : ∀ p ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), f' p = f p + k) :
    IsSmaller P H V L j x₀ u v f' fun p => g p + k := by
  obtain ⟨hgc, m, hm⟩ := hg
  have hw : D.w j ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) := by
    simpa [offCurves, curveUnion] using P.addPair.w_notMem j.succ
  have hp : P.p ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) := by
    simpa [offCurves, curveUnion] using P.addPair.w_notMem 0
  refine ⟨fun x hx => (hgc x hx).mono fun y hy => by simp only [hy], m, fun x hx => ?_⟩
  rw [hf x hx, hf _ hw, hf _ hp, hm x hx]
  ring

open Classical in
/-- **Signs of domains on a finger model.**  A sign of the functions on the regions of a diagram
gives one of those on the regions of a finger model over it. -/
theorem exists_isDomainSign_finger (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    {κ : D.Generator → D.Generator → (D.Surface → ℤ) → ℤˣ}
    (hκ : IsDomainSign (toBasedDiagram D) κ) :
    ∃ κ' : P.addPair.Generator → P.addPair.Generator → (D.Surface → ℤ) → ℤˣ,
      IsDomainSign (toBasedDiagram P.addPair) κ' ∧
      ∀ (t t' : D.Generator) (u v : ↥(range P.a ∩ range P.b)) (f g : D.Surface → ℤ),
        IsDomainBetween (toBasedDiagram P.addPair) (P.generatorEquiv (t, u))
          (P.generatorEquiv (t', v)) f →
        IsDomainBetween (toBasedDiagram D) t t' g → IsSmaller P H V L j x₀ u v f g →
          κ' (P.generatorEquiv (t, u)) (P.generatorEquiv (t', v)) f = κ t t' g := by
  set κ' : P.addPair.Generator → P.addPair.Generator → (D.Surface → ℤ) → ℤˣ := fun x y f =>
    if hg : ∃ g,
        IsSmaller P H V L j x₀ (P.generatorEquiv.symm x).2 (P.generatorEquiv.symm y).2 f g ∧
        IsDomainBetween (toBasedDiagram D) (P.generatorEquiv.symm x).1 (P.generatorEquiv.symm y).1 g
      then κ (P.generatorEquiv.symm x).1 (P.generatorEquiv.symm y).1 hg.choose else 1
  have key : ∀ (t t' : D.Generator) (u v : ↥(range P.a ∩ range P.b)) (f g : D.Surface → ℤ),
      IsDomainBetween (toBasedDiagram D) t t' g → IsSmaller P H V L j x₀ u v f g →
        κ' (P.generatorEquiv (t, u)) (P.generatorEquiv (t', v)) f = κ t t' g := by
    intro t t' u v f g hg hs
    have hex : ∃ g, IsSmaller P H V L j x₀
        (P.generatorEquiv.symm (P.generatorEquiv (t, u))).2
        (P.generatorEquiv.symm (P.generatorEquiv (t', v))).2 f g ∧
        IsDomainBetween (toBasedDiagram D) (P.generatorEquiv.symm (P.generatorEquiv (t, u))).1
          (P.generatorEquiv.symm (P.generatorEquiv (t', v))).1 g :=
      ⟨g, by simpa using hs, by simpa using hg⟩
    have hc := hex.choose_spec
    simp only [κ', dif_pos hex]
    generalize hex.choose = g₁ at hc ⊢
    simp only [Equiv.symm_apply_apply] at hc ⊢
    exact hκ.add_const 0 hg hc.2 fun p hp => by rw [hs.eqOn h u.2 hc.1 hp, add_zero]
  refine ⟨κ', ⟨fun {x y w f f'} hf hf' => ?_, fun {x y f f'} k hf hf' hk => ?_⟩,
    fun t t' u v f g _ => key t t' u v f g⟩
  · obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective x
    obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
    obtain ⟨⟨t'', r⟩, rfl⟩ := P.generatorEquiv.surjective w
    obtain ⟨g, hg, hb⟩ := exists_isSmaller h hd2 hf
    obtain ⟨g', hg', hb'⟩ := exists_isSmaller h hd2 hf'
    rw [key _ _ _ _ _ _ (isDomainBetween_add hb hb') (hg.add hg'), key _ _ _ _ _ _ hb hg,
      key _ _ _ _ _ _ hb' hg', hκ.mul hb hb']
  · obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective x
    obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
    obtain ⟨g, hg, hb⟩ := exists_isSmaller h hd2 hf
    obtain ⟨g', hg', hb'⟩ := exists_isSmaller h hd2 hf'
    rw [key _ _ _ _ _ _ hb hg, key _ _ _ _ _ _ hb' hg']
    exact hκ.add_const k hb hb' (hg'.eqOn h u.2 (hg.add_const k hk))

end ComparisonTheorems.HatHomology

end
