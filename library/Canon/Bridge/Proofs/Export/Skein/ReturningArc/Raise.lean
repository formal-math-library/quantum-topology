/-
Raising the bands of a tangle along the vertical lines by a function of the surface.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Skein.DiagramClass.HeightChange

/-!
# Tangles raised by a function of the surface

A smooth function `g` of a surface gives the diffeomorphism `(z, h) ↦ (z, h + g z)` of the
thickened surface.  It carries a boundary tangle to one as soon as the new heights of the ends
are distinct on each edge, and two such images are isotopic when they order the ends alike.

## Main definitions and statements

* `Export.raise g`: the diffeomorphism; `Export.raised g b`: the bands carried by it.
* `Export.isTangleParam_raised`, `Export.isotopicB_raised`: the image tangle and the isotopy.
* `Export.contMDiff_extend_chart`: functions of compact support in a half-plane chart.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Export

variable {F : Type*} {n m : ℕ}

/-- The point raised by the value of `g` under it. -/
def raise (g : F → ℝ) (p : F × ℝ) : F × ℝ :=
  (p.1, p.2 + g p.1)

/-- The bands raised by `g`. -/
def raised (g : F → ℝ) (b : Fin n → ℝ × ℝ → F × ℝ) : Fin n → ℝ × ℝ → F × ℝ :=
  fun j x => raise g (b j x)

/-- Raising by zero changes nothing. -/
theorem raised_zero (b : Fin n → ℝ × ℝ → F × ℝ) : raised (fun _ => 0) b = b := by
  funext j x
  simp [raised, raise]

/-- Raising twice is raising by the sum. -/
theorem raised_raised (g g' : F → ℝ) (b : Fin n → ℝ × ℝ → F × ℝ) :
    raised g' (raised g b) = raised (fun z => g z + g' z) b := by
  funext j x
  simp [raised, raise, add_assoc]

/-- The points of the raised bands. -/
theorem mem_bandSystemSet_raised {g : F → ℝ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} {p : F × ℝ} :
    p ∈ Skein.bandSystemSet (raised g c) (raised g a) ↔
      (p.1, p.2 - g p.1) ∈ Skein.bandSystemSet c a := by
  rw [show Skein.bandSystemSet (raised g c) (raised g a) = raise g '' Skein.bandSystemSet c a from
    Skein.TangleStack.bandSystemSet_comp (raise g) c a]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [raise] using hq
  · exact fun hp => ⟨_, hp, by simp [raise]⟩

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {g g' : F → ℝ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- **The raised tangle.** -/
theorem isTangleParam_raised (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g)
    (hend : ∀ p ∈ Skein.bandSystemSet c a, ∀ q ∈ Skein.bandSystemSet c a,
      p.1 ∈ (𝓡∂ 2).boundary F → q.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) q.1 →
      p.2 + g p.1 = q.2 + g q.1 → p = q) :
    Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (raised g c) (raised g a) :=
  h.comp_heightChange (f := fun p => p.2 + g p.1) (contMDiff_snd.add (hg.comp contMDiff_fst))
    (fun z t => by simp) hend

/-- **Raised tangles with the same orders of ends are isotopic.** -/
theorem isotopicB_raised [IsManifold (𝓡∂ 2) ∞ F] {L : Type*}
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g) (hg' : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g')
    (h₀ : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (raised g c) (raised g a))
    (h₁ : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (raised g' c) (raised g' a))
    (hord : ∀ p ∈ Skein.bandSystemSet c a, ∀ q ∈ Skein.bandSystemSet c a,
      p.1 ∈ (𝓡∂ 2).boundary F → q.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) q.1 →
      p.2 + g p.1 < q.2 + g q.1 → p.2 + g' p.1 < q.2 + g' q.1)
    (σ : Fin m → Bool → L) :
    (Skein.StatedTangle.ofParam h₀ σ).IsotopicB (Skein.StatedTangle.ofParam h₁ σ) := by
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Skein.bandSystemSet c a,
      ∀ q ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F → q.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) q.1 →
      p.2 + ((1 - u) * g p.1 + u * g' p.1) = q.2 + ((1 - u) * g q.1 + u * g' q.1) → p = q := by
    intro u hu p hp q hq hpb hqb hc he
    by_contra hne
    have hne₀ : p.2 + g p.1 ≠ q.2 + g q.1 := fun e => by
      have := h₀.2.2.2 (raise g p) (mem_bandSystemSet_raised.2 (by simpa [raise] using hp))
        (raise g q) (mem_bandSystemSet_raised.2 (by simpa [raise] using hq))
        (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb)
        (Skein.TangleStack.mem_boundary_prod_real_iff.2 hqb) hc e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj this
      exact hne (Prod.ext e₁ (by rw [e₁] at e₂; linarith))
    have key : ∀ A B A' B' : ℝ, A < B → A' < B' → (1 - u) * A + u * A' < (1 - u) * B + u * B' := by
      intro A B A' B' hA hA'
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hA
      · nlinarith [mul_pos h0 (sub_pos.2 hA'), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hA).le]
    rcases hne₀.lt_or_gt with hlt | hlt
    · have := key _ _ _ _ hlt (hord p hp q hq hpb hqb hc hlt)
      linarith
    · have := key _ _ _ _ hlt (hord q hq p hp hqb hpb hc.symm hlt)
      linarith
  have hgu : ∀ u : ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun z => (1 - u) * g z + u * g' z := fun u =>
    (contMDiff_const.mul hg).add (contMDiff_const.mul hg')
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.1 :=
    contDiff_fst.contMDiff
  refine ⟨n, m, fun u => raised (fun z => (1 - u) * g z + u * g' z) c,
    fun u => raised (fun z => (1 - u) * g z + u * g' z) a, σ, ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => isTangleParam_raised h (hgu u) (hend u hu), ?_, ?_⟩
  · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => c i p.2 :=
      (h.1.1.1 i).comp contDiff_snd.contMDiff
    have hc1 := contMDiff_fst.comp hc
    exact hc1.prodMk ((contMDiff_snd.comp hc).add
      (((contMDiff_const.sub hu).mul (hg.comp hc1)).add (hu.mul (hg'.comp hc1))))
  · have ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => a j p.2) (univ ×ˢ Skein.bandRect) :=
      (h.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    have ha1 := contMDiff_fst.comp_contMDiffOn ha
    exact ha1.prodMk ((contMDiff_snd.comp_contMDiffOn ha).add
      (((contMDiff_const.sub hu).contMDiffOn.mul (hg.comp_contMDiffOn ha1)).add
        (hu.contMDiffOn.mul (hg'.comp_contMDiffOn ha1))))
  · simp
  · simp

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F}

/-- A smooth function of compact support of the half-plane extends by zero from a chart. -/
theorem contMDiff_extend_chart (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ)
    {φ : EuclideanHalfSpace 2 → ℝ} (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ φ)
    {K : Set (EuclideanHalfSpace 2)} (hK : IsCompact K) (h0 : ∀ p, p ∉ K → φ p = 0) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (Function.extend ψ φ 0) := by
  intro z
  by_cases hz : z ∈ range ψ
  · obtain ⟨p, rfl⟩ := hz
    have hinv : invFun ψ (ψ p) = p := leftInverse_invFun hψ.1.injective p
    refine ((hinv.symm ▸ hφ p : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ φ (invFun ψ (ψ p))).comp _
      (hψ.contMDiffAt_invFun p)).congr_of_eventuallyEq ?_
    filter_upwards [hψ.1.isOpen_range.mem_nhds (mem_range_self p)] with y ⟨q, hq⟩
    rw [← hq, hψ.1.injective.extend_apply]
    show φ q = φ (invFun ψ (ψ q))
    rw [leftInverse_invFun hψ.1.injective q]
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hK.image hψ.1.continuous).isClosed.isOpen_compl.mem_nhds
      (fun ⟨q, _, e⟩ => hz ⟨q, e⟩)] with y hy
    by_cases hyr : y ∈ range ψ
    · obtain ⟨q, rfl⟩ := hyr
      rw [hψ.1.injective.extend_apply]
      exact h0 q fun hq => hy ⟨q, hq, rfl⟩
    · exact extend_apply' (f := ψ) φ (0 : F → ℝ) y hyr

end Export

end
