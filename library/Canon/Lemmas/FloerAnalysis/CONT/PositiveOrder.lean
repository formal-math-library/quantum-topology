/-
The order of the generators of an admissible diagram by non-zero non-negative domains.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass

/-!
# Non-negative domains cannot go round a cycle

In an admissible diagram a class of discs from a generator to itself that avoids the basepoints
and has no negative coefficient has domain zero.  As domains add under juxtaposition, the pairs
of generators joined by such classes with non-zero domain form a strict order, and the set of the
generators below a given one is a weight that every such class strictly lowers.  It replaces the
energy in the proof that continuation maps are unipotent.

That the domain of a class from a generator to itself is periodic enters as a hypothesis, so that
the file depends on no model of the boundary of a domain.

## Main results

* `FloerAnalysis.PointedDiagram.eq_zero_of_nonneg_domain_loop`: a loop has domain zero.
* `FloerAnalysis.PointedDiagram.exists_weight_lt_of_nonneg_domain`: the weight.
-/

open Set HeegaardFloer

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram}

/-- In an admissible diagram a non-negative domain that is periodic off the curves is zero. -/
theorem eq_zero_of_nonneg_domain_loop (hD : D.IsAdmissible) {f g : D.Surface → ℤ}
    (hg : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) g)
    (hgf : EqOn g f (offCurves (range ∘ D.lower) (range ∘ D.upper)))
    (hnn : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = 0 := by
  have hset : offCurves (range ∘ D.lower) (range ∘ D.upper) =
      univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) := by
    rw [← compl_eq_univ_sdiff]
    rfl
  rw [hset] at hgf hnn ⊢
  intro p hp
  rw [← hgf hp]
  exact hD g hg (fun v hv => (hgf hv).symm ▸ hnn v hv) p hp

/-- A class with non-negative non-zero domain followed by one with non-negative domain has
non-negative non-zero domain. -/
theorem nonneg_ne_zero_add {f g : D.Surface → ℤ} {T : Set D.Surface} (hf : ∀ p ∈ T, 0 ≤ f p)
    (hf' : ∃ p ∈ T, f p ≠ 0) (hg : ∀ p ∈ T, 0 ≤ g p) :
    (∀ p ∈ T, 0 ≤ (f + g) p) ∧ ∃ p ∈ T, (f + g) p ≠ 0 := by
  obtain ⟨p, hp, hne⟩ := hf'
  refine ⟨fun q hq => add_nonneg (hf q hq) (hg q hq), p, hp, ?_⟩
  have := hf p hp
  have := hg p hp
  simp only [Pi.add_apply]
  omega

/-- In an admissible diagram some weight of the generators, in a partial order, is strictly
lowered by every class that avoids the basepoints and has a non-negative, non-zero domain. -/
theorem exists_weight_lt_of_nonneg_domain (hD : D.IsAdmissible)
    (hper : ∀ (x : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) x)
        (f : D.Surface → ℤ),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∃ g : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
          (Manifold3.circleSet D.upper) (range D.w) g ∧
        EqOn g f (offCurves (range ∘ D.lower) (range ∘ D.upper))) :
    ∃ w : D.Generator → Set D.Generator, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∃ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p ≠ 0) → w y < w x := by
  set T := offCurves (range ∘ D.lower) (range ∘ D.upper) with hT
  let Below : D.Generator → D.Generator → Prop := fun x y =>
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (∀ p ∈ T, 0 ≤ f p) ∧ ∃ p ∈ T, f p ≠ 0
  have hwoff : ∀ i, D.w i ∈ T := fun i => D.w_notMem i
  have htrans : ∀ x y z, Below x y → Below y z → Below x z := by
    rintro x y z ⟨φ, f, hφ, hf, hf0, hf1⟩ ⟨ψ, g, hψ, hg, hg0, -⟩
    obtain ⟨h0, h1⟩ := nonneg_ne_zero_add hf0 hf1 hg0
    exact ⟨juxtapose φ ψ, f + g,
      ((isWFree_juxtapose_iff hwoff x.2 y.2 z.2 φ ψ).1 hφ).2 hψ,
      isDomain_juxtapose x.2 y.2 z.2 hf hg, h0, h1⟩
  have hirrefl : ∀ x, ¬ Below x x := by
    rintro x ⟨φ, f, hφ, hf, hf0, p, hp, hne⟩
    obtain ⟨g, hg, hgf⟩ := hper x φ f hφ hf
    exact hne (eq_zero_of_nonneg_domain_loop hD hg hgf hf0 p hp)
  refine ⟨fun x => {z | z = x ∨ Below x z}, fun x y φ f hφ hf hf0 hf1 => ?_⟩
  have hxy : Below x y := ⟨φ, f, hφ, hf, hf0, hf1⟩
  refine lt_of_le_not_ge (fun z hz => Or.inr ?_) fun h => ?_
  · rcases hz with rfl | hz
    · exact hxy
    · exact htrans x y z hxy hz
  · rcases h (Or.inl rfl : x ∈ {z | z = x ∨ Below x z}) with rfl | hyx
    · exact hirrefl x hxy
    · exact hirrefl x (htrans x y x hxy hyx)

end FloerAnalysis.PointedDiagram
