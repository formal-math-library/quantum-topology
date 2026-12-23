/-
Smooth local sections of the quotient map onto a symmetric product, off the diagonal.
-/
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# Local sections of the quotient map

Near an unordered tuple of distinct points of a Riemann surface each of the points is a smooth
function of the tuple: its coordinate is a sum over the roots of the polynomial of the tuple.
These functions make up a section of the quotient map, whose derivative inverts that of the
quotient map.

## Main statements

* `FloerAnalysis.exists_localSection`: the section and the rule for its derivative.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ}

/-- Near the image of a tuple `p₀` of distinct points the quotient map has a section `σ` through
`p₀`, smooth in every entry, with distinct entries, and the derivatives of its entries give the
preimage of a vector under the derivative of the quotient map. -/
theorem exists_localSection {p₀ : Fin d → S} (hp₀ : Function.Injective p₀) :
    ∃ (W : Set (SymmetricProductSpace S d)) (σ : SymmetricProductSpace S d → Fin d → S),
      IsOpen W ∧ mk p₀ ∈ W ∧ σ (mk p₀) = p₀ ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => σ x k) W) ∧
      (∀ x ∈ W, mk (σ x) = x ∧ Function.Injective (σ x)) ∧
      ∀ x ∈ W, ∀ ξ : Fin d → ℂ,
        mkDeriv (σ x) (fun k => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y => σ y k) x ξ) = ξ := by
  classical
  have hentry : ∀ k, ∃ (F : (Fin d → ℂ) → ℂ) (U : Set S) (W : Set (SymmetricProductSpace S d)),
      IsOpen U ∧ p₀ k ∈ U ∧ IsOpen W ∧ mk p₀ ∈ W ∧
      AnalyticAt ℂ F (chartAt (Fin d → ℂ) (mk p₀) (mk p₀)) ∧
      ∀ p : Fin d → S, mk p ∈ W → ∀ j, p j ∈ U →
        F (chartAt (Fin d → ℂ) (mk p₀) (mk p)) = chartAt ℂ (p₀ k) (p j) := fun k =>
    HeegaardFloer.MultiplicityPositive.exists_analyticAt_entry rfl fun j hj => hp₀ hj
  choose F U' W' hU'o hpU' hW'o hxW' hFan hFeq using hentry
  obtain ⟨N, hN, hNd⟩ := (Set.finite_range p₀).t2_separation
  set x₀ : SymmetricProductSpace S d := mk p₀ with hx₀
  set e := chartAt (Fin d → ℂ) x₀ with he
  set U : Fin d → Set S := fun k => N (p₀ k) ∩ U' k ∩ (chartAt ℂ (p₀ k)).source with hU
  have hUd : ∀ i j, ∀ y, y ∈ U i → y ∈ U j → i = j := fun i j y hi hj => by
    by_contra hne
    exact disjoint_left.1 (hNd ⟨i, rfl⟩ ⟨j, rfl⟩ (fun h => hne (hp₀ h))) hi.1.1 hj.1.1
  set A : Set (SymmetricProductSpace S d) :=
    mk '' (Set.univ.pi U) ∩ ((⋂ k, W' k) ∩
      (e.source ∩ e ⁻¹' interior {y | ∀ k, AnalyticAt ℂ (F k) y})) with hA
  have hAo : IsOpen A :=
    (isOpenMap_mk _ (isOpen_set_pi finite_univ fun k _ =>
      ((hN (p₀ k)).2.inter (hU'o k)).inter (chartAt ℂ (p₀ k)).open_source)).inter
      ((isOpen_iInter_of_finite hW'o).inter (e.isOpen_inter_preimage isOpen_interior))
  have hx₀A : x₀ ∈ A := by
    refine ⟨⟨p₀, fun k _ => ⟨⟨(hN (p₀ k)).1, hpU' k⟩, mem_chart_source ℂ _⟩, rfl⟩,
      mem_iInter.2 hxW', mem_chart_source _ _, ?_⟩
    exact mem_interior_iff_mem_nhds.2 (eventually_all.2 fun k => (hFan k).eventually_analyticAt)
  set σ : SymmetricProductSpace S d → Fin d → S :=
    fun x k => (chartAt ℂ (p₀ k)).symm (F k (e x)) with hσ
  have hkey : ∀ p : Fin d → S, (∀ k, p k ∈ U k) → mk p ∈ A → σ (mk p) = p := fun p hp hpA =>
    funext fun k => by
      simp only [hσ, hFeq k p (mem_iInter.1 hpA.2.1 k) k (hp k).1.2,
        (chartAt ℂ (p₀ k)).left_inv (hp k).2]
  have hsec : ∀ x ∈ A, mk (σ x) = x ∧ Function.Injective (σ x) ∧ ∀ k, σ x k ∈ U k := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hx.1
    have hp' : ∀ k, p k ∈ U k := fun k => hp k trivial
    have := hkey p hp' (hpx ▸ hx)
    rw [hpx] at this
    rw [this]
    exact ⟨hpx, fun i j hij => hUd i j _ (hp' i) (hij ▸ hp' j), hp'⟩
  have hsmooth : ∀ k, ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => σ x k) A := by
    intro k x hx
    have hF : ContDiffAt ℝ ∞ (F k) (e x) :=
      ((interior_subset hx.2.2.2 : ∀ j, AnalyticAt ℂ (F j) (e x)) k).contDiffAt.restrict_scalars ℝ
    have he' : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hx.2.2.1
    obtain ⟨p, hp, hpx⟩ := hx.1
    have htgt : F k (e x) ∈ (chartAt ℂ (p₀ k)).target := by
      rw [← hpx, hFeq k p (hpx ▸ mem_iInter.1 hx.2.1 k) k (hp k trivial).1.2]
      exact (chartAt ℂ (p₀ k)).map_source (hp k trivial).2
    exact (((contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (p₀ k)) htgt).comp x
        ((hF.contMDiffAt).comp x he'))).contMDiffWithinAt
  refine ⟨A, σ, hAo, hx₀A,
    hkey p₀ (fun k => ⟨⟨(hN (p₀ k)).1, hpU' k⟩, mem_chart_source ℂ _⟩) hx₀A, hsmooth,
    fun x hx => ⟨(hsec x hx).1, (hsec x hx).2.1⟩, ?_⟩
  intro x hx ξ
  obtain ⟨hmk, hinj, hU₁⟩ := hsec x hx
  set p := σ x with hp
  set c : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hc
  set G := writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) p
    (mk : (Fin d → S) → SymmetricProductSpace S d) with hG
  set h : (Fin d → ℂ) → Fin d → ℂ := fun y k =>
    chartAt ℂ (p k) (σ ((chartAt (Fin d → ℂ) x).symm y) k) with hh
  set y₀ := chartAt (Fin d → ℂ) x x with hy₀
  have hd : ∀ k, HasFDerivAt (fun y => h y k)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y => σ y k) x : (Fin d → ℂ) →L[ℝ] ℂ) y₀ := fun k => by
    have := (((hsmooth k).contMDiffAt (hAo.mem_nhds hx)).mdifferentiableAt
      (by simp)).hasMFDerivAt.2
    simp only [modelWithCornersSelf_coe, range_id] at this
    have h' := hasFDerivWithinAt_univ.1 this
    exact h'
  have hhd := hasFDerivAt_pi.2 hd
  have hhy : h y₀ = c := funext fun k => by
    simp [hh, hy₀, hc, hp, (chartAt (Fin d → ℂ) x).left_inv (mem_chart_source _ x)]
  have hrange : range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) = univ :=
    eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hmkd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) p := by
    have hc' := (mdifferentiable_mk (S := S) (d := d) p).hasMFDerivAt
    have h2 := hc'.2
    exact HasMFDerivAt.mdifferentiableAt ⟨hc'.1, h2.restrictScalars ℝ⟩
  have hGd : HasFDerivAt G (mkDeriv p) c := by
    have h := hmkd.hasMFDerivAt.2
    simp only [hrange] at h
    exact hasFDerivWithinAt_univ.1 h
  have hid : G ∘ h =ᶠ[𝓝 y₀] id := by
    have hnhds : (chartAt (Fin d → ℂ) x).symm ⁻¹' (A ∩ ⋂ k, (fun y => σ y k) ⁻¹'
        (chartAt ℂ (p k)).source) ∩ (chartAt (Fin d → ℂ) x).target ∈ 𝓝 y₀ := by
      refine inter_mem ((chartAt (Fin d → ℂ) x).continuousAt_symm
        ((chartAt (Fin d → ℂ) x).map_source (mem_chart_source _ x))
        |>.preimage_mem_nhds ?_) ((chartAt (Fin d → ℂ) x).open_target.mem_nhds
          ((chartAt (Fin d → ℂ) x).map_source (mem_chart_source _ x)))
      rw [(chartAt (Fin d → ℂ) x).left_inv (mem_chart_source _ x)]
      exact inter_mem (hAo.mem_nhds hx) (iInter_mem.2 fun k =>
        ((hsmooth k).contMDiffAt (hAo.mem_nhds hx)).continuousAt.preimage_mem_nhds
          ((chartAt ℂ (p k)).open_source.mem_nhds (mem_chart_source ℂ _)))
    filter_upwards [hnhds] with y hy
    have hmk' := (hsec _ hy.1.1).1
    have hcoord : (fun k => (chartAt ℂ (p k)).symm (h y k)) =
        σ ((chartAt (Fin d → ℂ) x).symm y) := funext fun k =>
      (chartAt ℂ (p k)).left_inv (mem_iInter.1 hy.1.2 k)
    show chartAt (Fin d → ℂ) (mk p) (mk fun k => (chartAt ℂ (p k)).symm (h y k)) = y
    rw [hcoord, hmk', hmk, (chartAt (Fin d → ℂ) x).right_inv hy.2]
  have hcomp := ((hhy ▸ hGd).comp y₀ hhd).congr_of_eventuallyEq hid.symm
  have := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L ξ)
    (hcomp.unique (hasFDerivAt_id y₀))
  exact this

end FloerAnalysis
