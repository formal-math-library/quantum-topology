/-
Equal differentials for converging paths from the persistence of the counts class by class.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Equal differentials near a path

Let paths `K i` tend to a path `J₀` of an admissible diagram so that in every class that avoids
the basepoints and has index one the counts of orbits become eventually those of `J₀`.  If the
classes of discs of the `K i` have domains without negative coefficient and a sequence of discs
with bounded multiplicities has a subsequence of one class, then the counts agree eventually for
all classes at once, so the differentials agree (Ozsváth and Szabó, Holomorphic disks, Lemma 4.13
and p.50).

## Main results

* `FloerAnalysis.PointedDiagram.eventually_hatDifferential_eq`: the differentials agree.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram}

/-- Equal numbers of orbits in the classes that count give equal differentials. -/
theorem hatDifferential_eq_of_ncard_eq
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) :
    D.hatDifferential J = D.hatDifferential J' := by
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y =>
    congrArg (Finsupp.single y) (finsum_congr fun φ => ?_))
  split_ifs with hφ
  · exact congrArg Nat.cast (h x y φ (fun i n => (hφ.2.2 i).1 n) hφ.1)
  · rfl

/-- **The differentials agree eventually.**  Counts that persist class by class, domains without
negative coefficient and finitely many classes for bounded multiplicities give equal
differentials. -/
theorem eventually_hatDifferential_eq (hD : D.IsAdmissible) (A : AnalyticData D) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hcard : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ᶠ i in l, (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (K i) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard)
    (hdom : ∀ᶠ i in l, ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y),
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (K i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
      ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p)
    (hfin : ∀ x y : D.Generator, {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite)
    (hsub : ∀ (x y : D.Generator) (i : ℕ → ι) (M : ℕ), Tendsto i atTop l →
      ∀ φ : ℕ → WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y,
      (∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (K (i n)) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 (φ n)).Nonempty ∧
        ∀ z ∈ A.marked, ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z (φ n) m → m ≤ (M : ℤ)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ ψ, ∀ n, φ (σ n) = ψ) :
    ∀ᶠ i in l, D.hatDifferential (K i) = D.hatDifferential J₀ := by
  classical
  have : Finite D.Generator :=
    (finite_generators D.isCurveFamily_lower D.isCurveFamily_upper D.crosses).to_subtype
  suffices h : ∀ x y : D.Generator, ∀ᶠ i in l, ∀ φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (K i) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (h x)] with i hi using
      hatDifferential_eq_of_ncard_eq hi
  intro x y
  by_contra hbad
  obtain ⟨i, hi, hib⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hbad).and_eventually hdom)
  simp only [not_forall] at hib
  choose φ hw h1 hne using fun n => (hib n).1
  -- a class is the class of finitely many members of the sequence only
  have hfibre : ∀ ψ, {n | φ n = ψ}.Finite := fun ψ => by
    by_contra hinf
    obtain ⟨σ, hσ, hσψ⟩ := extraction_of_frequently_atTop
      (Nat.frequently_atTop_iff_infinite.2 hinf)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hi.comp hσ.tendsto_atTop).eventually (hcard x y ψ (hσψ 0 ▸ hw _) (hσψ 0 ▸ h1 _)))
    exact hne (σ N) (by rw [show φ (σ N) = ψ from hσψ N]; exact hN N le_rfl)
  set F₀ := {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}
  have hI : {n | φ n ∈ F₀}ᶜ.Infinite :=
    ((hfin x y).preimage' fun ψ _ => hfibre ψ).infinite_compl
  set I := {n | φ n ∈ F₀}ᶜ
  have hdisc : ∀ n ∈ I, (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (K (i n))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ n)).Nonempty := by
    intro n hn
    by_contra hempty
    refine hne n ?_
    rw [not_nonempty_iff_eq_empty.1 hempty, not_nonempty_iff_eq_empty.1
      fun h => hn ⟨hw n, h1 n, h⟩]
  choose f hf hpos using fun n (hn : n ∈ I) => (hib n).2 x y (φ n) (hdisc n hn)
  obtain ⟨J, ⟨hBfin, hBoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked,
      z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun z hz h =>
    disjoint_left.1 hBoff hz (by rwa [iUnion_union_distrib])
  -- the values at the marked points
  let v : I → A.marked → ℤ := fun n z => f n.1 n.2 z.1
  have : Finite (range v) := by
    choose r hr using fun c : range v => c.2
    refine finite_of_nonneg_domain hBfin ?_ A.meetsEveryRegion hD
      (fun c => f (r c).1 (r c).2) (fun c c' => ?_) (fun c z hz => ?_) fun c => ?_
    · rw [Manifold3.circleSet, Manifold3.circleSet, ← iUnion_union_distrib]
      exact hBoff
    · refine IsDomain.isPeriodicDomain_sub
        (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
        (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed)
        (hf _ (r c).2) (hf _ (r c').2) ?_
      rintro _ ⟨m, rfl⟩
      have h0 : ∀ c : range v, f (r c).1 (r c).2 (D.w m) = 0 := fun c =>
        (hw (r c).1 m _).1 ((hf _ (r c).2 _ (D.w_notMem m) _).2 rfl)
      simp [h0]
    · exact hpos _ (r c).2 z (hmarked z hz)
    · refine (finite_singleton c).subset fun c' hc' => Subtype.ext ?_
      rw [← hr c', ← hr c]
      exact funext fun z => hc' z.2
  have := hI.to_subtype
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (rangeFactorization v)
  have : Finite A.marked := hBfin.to_subtype
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z, c.1 z ≤ M := by
    obtain ⟨M, hM⟩ := (finite_range fun z => (c.1 z).toNat).bddAbove
    exact ⟨M, fun z => (Int.self_le_toNat _).trans (by exact_mod_cast hM (mem_range_self z))⟩
  have hinf : {n | ∃ hn : n ∈ I, rangeFactorization v ⟨n, hn⟩ = c}.Infinite := by
    refine ((infinite_coe_iff.1 hc).image Subtype.val_injective.injOn).mono ?_
    rintro _ ⟨⟨n, hn⟩, hnc, rfl⟩
    exact ⟨hn, hnc⟩
  obtain ⟨σ, hσ, hσc⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  obtain ⟨τ, hτ, ψ, hψ⟩ := hsub x y (i ∘ σ) M (hi.comp hσ.tendsto_atTop) (φ ∘ σ) fun n => by
    obtain ⟨hn, hnc⟩ := hσc n
    refine ⟨hw _, h1 _, hdisc _ hn, fun z hz m hm => ?_⟩
    rw [(hf _ hn z (hmarked z hz) m).1 hm]
    exact (congrFun (congrArg Subtype.val hnc) ⟨z, hz⟩).trans_le (hM ⟨z, hz⟩)
  exact (infinite_of_injective_forall_mem (hσ.comp hτ).injective fun n => hψ n) (hfibre ψ)

end FloerAnalysis.PointedDiagram
