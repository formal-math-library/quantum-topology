/-
Regularity of triangles is open in every piece.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCloseness
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularOpen

/-!
# Regularity is open over the families of a corner size

Along converging families over the triangle of one corner size the coefficients of the equation
in a chart family converge uniformly, and vanish at the zero section off one compact part of the
strip.  So where nearby triangles of a piece have nearby sections and the linearisations are
Fredholm, triangles of the piece near a regular one are regular.

## Main results

* `FloerAnalysis.exists_end_bound_of_agree`: one bound on the ends for families that agree there.
* `FloerAnalysis.IsTriangleFamily.eq_on_ends`: two families of a corner size agree on the ends.
* `FloerAnalysis.isRegularityOpen_triangle`: regularity is open in a piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap IsPuncturedCoeff puncturedStrip)

/-- Families that agree on the ends of the corner size `T` vanish at the zero section, in a chart
family, beyond one bound that does not depend on the family. -/
theorem exists_end_bound_of_agree {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {ρ R₀ : ℝ}
    {J₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (T : ℝ)
    (hab : IsPuncturedCoeff ({0} : Finset ℝ) U ρ R₀ (triangleLead Φ fun _ : P => J₀)
      (triangleZero Φ fun _ : P => J₀)) :
    ∃ R₁, IsPuncturedCoeff ({0} : Finset ℝ) U ρ R₁ (triangleLead Φ fun _ : P => J₀)
        (triangleZero Φ fun _ : P => J₀) ∧
      ∀ (R : ℝ) (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X),
        (∀ z ∈ puncturedTriangle,
          z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → J z = J₀ z) →
        IsPuncturedCoeff ({0} : Finset ℝ) U ρ R (triangleLead Φ fun _ : P => J)
          (triangleZero Φ fun _ : P => J) →
        IsPuncturedCoeff ({0} : Finset ℝ) U ρ R₁ (triangleLead Φ fun _ : P => J)
          (triangleZero Φ fun _ : P => J) := by
  obtain ⟨K, hKs, hKc, hK⟩ := exists_compact_of_notMem_ends T
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := fun x : ℝ × ℝ => x.2)
    continuous_snd.continuousOn
  have hcont : Continuous fun x : ℝ × ℝ => cornerSize 0 (Complex.equivRealProdCLM.symm x) := by
    unfold cornerSize cornerExp
    fun_prop
  -- a lower bound of the corner size on the compact part
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ K, m ≤ cornerSize 0 (Complex.equivRealProdCLM.symm x) := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun x hx => absurd hx (hKe ▸ notMem_empty x)⟩
    obtain ⟨x₁, hx₁, hmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
    have hx₁' : x₁ ∈ puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero ▸ hKs hx₁
    exact ⟨_, lt_of_le_of_ne (Complex.normSq_nonneg _) (hx₁'.2 0 (Finset.mem_singleton_self 0)).symm,
      fun x hx => hmin hx⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ M < R₁ ∧ Real.exp (-(2 * Real.pi * R₁)) < m := by
    refine ((eventually_ge_atTop R₀).and ((eventually_gt_atTop M).and ?_)).exists
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)))).eventually_lt_const hm
  obtain ⟨hR₀, hRM, hRm⟩ := hR₁
  have hab₁ := hab.mono hR₀
  refine ⟨R₁, hab₁, fun R J hJ hn => ?_⟩
  have heq : ∀ x ∈ puncturedStrip ({0} : Finset ℝ), x ∉ K → ∀ z : P × (Fin d → ℂ),
      triangleZero Φ (fun _ : P => J) x z = triangleZero Φ (fun _ : P => J₀) x z := fun x hx hxK z => by
    rw [puncturedStrip_zero] at hx
    simp only [triangleZero, hJ _ (trianglePoint_mem hx) (hK x ⟨hx, hxK⟩)]
  exact
    { hn with
      end_zero := fun x hx ht q hq => by
        rw [heq x hx fun hxK => ?_]
        · exact hab₁.end_zero x hx ht q hq
        · have := hM x hxK
          rw [Real.norm_eq_abs] at this
          linarith
      corner_zero := fun c hc x hx hs q hq => by
        obtain rfl := Finset.mem_singleton.1 hc
        rw [heq x hx fun hxK => ?_]
        · exact hab₁.corner_zero 0 hc x hx hs q hq
        · linarith [hmK x hxK] }

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}

/-- Two families of one corner size agree at every point of the ends. -/
theorem IsTriangleFamily.eq_on_ends
    {J J' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : IsTriangleFamily a b c B V g Jab Jbc Jac T J)
    (h' : IsTriangleFamily a b c B V g Jab Jbc Jac T J') :
    ∀ z ∈ puncturedTriangle,
      z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → J z = J' z :=
  fun z hz he => by
    obtain ⟨-, -, h₁, h₂, h₃⟩ := h
    obtain ⟨-, -, h₁', h₂', h₃'⟩ := h'
    rcases he with he | he | he
    exacts [(h₁ z hz he).trans (h₁' z hz he).symm, (h₂ z hz he).trans (h₂' z hz he).symm,
      (h₃ z hz he).trans (h₃' z hz he).symm]

variable [CompactSpace S] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Regularity is open in a piece.** -/
theorem isRegularityOpen_triangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : (torus a ∩ torus b).Finite) (hfbc : (torus b ∩ torus c).Finite)
    (hfac : (torus a ∩ torus c).Finite)
    (hcoef : HasTriangleCoefficients a b c B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a b c B V g Jab Jbc Jac T p)
    {piece : TriangleFamilySpace a b c B V g Jab Jbc Jac T →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y v,
      IsSmoothTriangle (torus a) (torus b) (torus c) K.1 x y v w)
    (hsec : HasNearbySections a b c B V g Jab Jbc Jac T p piece) :
    TR.IsRegularityOpen piece fun K => IsRegularPieceTriangle a b c p K.1 := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S d)
  rintro J J₀ hJ u u₀ hu hu₀ hlim ⟨x, y, v, hW, hreg⟩
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ₀, hξ₀, hzero⟩ := hreg
  -- the vertices of the limit and of the nearby triangles
  obtain ⟨x₀, y₀, v₀, hd₀⟩ := hmem J₀ u₀ hu₀
  obtain ⟨rfl, rfl, rfl⟩ :=
    (eventually_vertices_eq hfab hfbc hfac hW).self_of_nhds x₀ y₀ v₀ hd₀.1
  have hd : ∀ᶠ n in atTop,
      IsSmoothTriangle (torus a) (torus b) (torus c) (J n).1 x₀ y₀ v₀ (u n) := by
    filter_upwards [hlim.eventually (eventually_vertices_eq hfab hfbc hfac hW)] with n hn
    obtain ⟨x', y', v', hw⟩ := hmem (J n) (u n) (hu n)
    obtain ⟨rfl, rfl, rfl⟩ := hn x' y' v' hw.1
    exact hw
  -- the coefficients
  obtain ⟨R₀, hab⟩ := hcoef.exists_const h J₀ 0
  obtain ⟨R₁, hab₁, hunif⟩ := exists_end_bound_of_agree T hab
  have habn : ∀ n, IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (J n).1)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (J n).1) := fun n => by
    obtain ⟨R', hn⟩ := hcoef.exists_const h (J n) 0
    exact hunif R' _ (IsTriangleFamily.eq_on_ends (J n).2 J₀.2) hn
  refine (hd.and (eventually_isRegularTriangle hp hp' h (J₀ := J₀.1) (J := fun n => (J n).1)
    hab₁ habn (fun r hr ε hε => h.eventually_coefficients_close
      (fun n => contDiffOn_coefficients_family (J n).2.1) (contDiffOn_coefficients_family J₀.2.1)
      (fun n => IsTriangleFamily.eq_on_ends (J n).2 J₀.2)
      (tendsto_subtype_rng.1 hJ) 0 hr hε)
    hξ₀ hzero (hfred J₀ x₀ y₀ v₀ u₀ hd₀ Φ Ψ V₀ W₀ ρ R h ξ₀ hξ₀).finite_ker hlim ?_)).mono
    fun n hn => ⟨x₀, y₀, v₀, hn.1.1, hn.2⟩
  filter_upwards [(hJ.prodMk_nhds hlim).eventually
    (hsec J₀ x₀ y₀ v₀ u₀ hu₀ hd₀ Φ Ψ V₀ W₀ ρ R h ξ₀ hξ₀ univ univ_mem), hd] with n hn hdn
  obtain ⟨ξ, -, hξ⟩ := hn (hu n) hdn
  exact ⟨ξ, hξ⟩

end FloerAnalysis
