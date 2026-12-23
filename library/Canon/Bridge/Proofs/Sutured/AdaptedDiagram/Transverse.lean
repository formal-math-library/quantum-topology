/-
Transverse traces by a change of the field off an invariant set.
-/
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Sutured.DiagramOfField.Assembly
import Canon.Lemmas.Sutured.DiagramOfField.Push
import Canon.Lemmas.Sutured.DiagramOfField.TransverseOff
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# Transverse traces relative to an invariant set

If the traces of a gradient-like field with its saddles at two heights are transverse in a closed
invariant set, a change of the field off this set and away from the boundary makes them transverse
everywhere: the circles of the middle level are moved into general position by an isotopy whose
support misses the set, and the field follows it.

## Main results

* `Sutured.exists_smul_of_range_subset`: the velocities of curves along an immersed circle.
* `Sutured.hasTransverseTraces_of_crossing`: crossing circles have transverse traces.
* `Sutured.exists_transverse_off`: the field.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Two curves along an embedded circle at one point have proportional velocities, if that of the
second is not zero. -/
theorem exists_smul_of_range_subset {C : Circle → M} (hC : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ C)
    (hCe : Topology.IsEmbedding C) {s : Circle} (hd : Injective (mfderiv (𝓡 1) (𝓡∂ 3) C s))
    {c e : ℝ → M} (hc : range c ⊆ range C) (he : range e ⊆ range C)
    (hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0) (hed : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) e 0)
    (hc0 : c 0 = C s) (he0 : e 0 = C s)
    (hne : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) e 0 (1 : ℝ)) ≠ 0) :
    ∃ r : ℝ, (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
      r • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) e 0 (1 : ℝ)) := by
  obtain ⟨π, hπs, hπe⟩ := Manifold.exists_localRetraction hC hd
  set φ := chartAt (EuclideanSpace ℝ (Fin 1)) s
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 3) (C ∘ φ.symm) (φ s)
  have key : ∀ {c : ℝ → M}, range c ⊆ range C → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 →
      c 0 = C s → ∃ v, (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
        L v := fun {c} hc hcd hc0 => by
    choose u hu using fun x => hc (mem_range_self x)
    have hu0 : u 0 = s := hCe.injective ((hu 0).trans hc0)
    have huc : ContinuousAt u 0 := hCe.isInducing.continuousAt_iff.2
      (by rw [show C ∘ u = c from funext hu]; exact hcd.continuousAt)
    have hπ0 : π (c 0) = φ s := by rw [hc0]; exact hπe.self_of_nhds
    have hπd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (π ∘ c) 0 :=
      ((hc0.symm ▸ hπs : ContMDiffAt (𝓡∂ 3) _ ∞ π (c 0)).mdifferentiableAt (by simp)).comp 0 hcd
    have hCd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 3) (C ∘ φ.symm) (φ s) :=
      ((hC.contMDiffAt).comp (φ s) ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source (mem_chart_source _ s))))).mdifferentiableAt
        (by simp)
    have hev : c =ᶠ[𝓝 0] (C ∘ φ.symm) ∘ (π ∘ c) := by
      filter_upwards [huc.eventually (hu0.symm ▸ hπe),
        huc.eventually (hu0.symm ▸ φ.open_source.mem_nhds (mem_chart_source _ s))] with x hx hxs
      simp only [comp_apply, ← hu x, hx, φ.left_inv hxs]
    refine ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (π ∘ c) 0 (1 : ℝ), ?_⟩
    rw [hev.mfderiv_eq, mfderiv_comp 0
      (by rw [comp_apply, hπ0]; exact hCd) hπd, comp_apply, hπ0]
    rfl
  obtain ⟨v, hv⟩ := key hc hcd hc0
  obtain ⟨v₀, hv₀⟩ := key he hed he0
  have h0 : v₀ 0 ≠ 0 := fun h => hne (hv₀.trans (by
    rw [show v₀ = 0 from PiLp.ext fun i => by rw [Fin.fin_one_eq_zero i, h]; rfl, map_zero]))
  refine ⟨v 0 / v₀ 0, ?_⟩
  rw [hv, hv₀, ← map_smul]
  congr 1
  refine PiLp.ext fun i => ?_
  rw [Fin.fin_one_eq_zero i]
  show v 0 = v 0 / v₀ 0 * v₀ 0
  field_simp

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin d → M}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- Traces that are circles of a surface crossing transversally are transverse. -/
theorem hasTransverseTraces_of_crossing {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {ι : S → M} (hιe : Topology.IsEmbedding ι)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hdι : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) {A B : Fin d → Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hB : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j))
    (hAr : ∀ i, range (ι ∘ A i) = ascendingTrace w f (a i))
    (hBr : ∀ j, range (ι ∘ B j) = ascendingTrace (fun q => -w q) (fun q => -f q) (b j))
    (hcr : ∀ i j s t, A i s = B j t →
      (conj (HeegaardFloer.velocity (A i) s) * HeegaardFloer.velocity (B j) t).im ≠ 0) :
    HasTransverseTraces w f a b := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hιd : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z := fun z =>
    (hι z).mdifferentiableAt (by simp)
  have hvel : ∀ {C : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ C → ∀ (s : Circle)
      (c : ℝ → M), range c ⊆ range (ι ∘ C) → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 →
      c 0 = ι (C s) → ∃ r : ℝ,
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
          (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (C s)
            (r • HeegaardFloer.velocity C s : ℂ)) := by
    intro C hC s c hcr' hcd hc0
    set e : ℝ → S := fun x => C (s * Circle.exp x)
    have hed : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) e 0 :=
      FloerAnalysis.MOV.mdifferentiableAt_angle hC.contMDiff s 0
    have he0 : e 0 = C s := by simp [e]
    have heι : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (ι ∘ e) 0 (1 : ℝ)) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (C s)
          (HeegaardFloer.velocity C s)) := by
      rw [mfderiv_comp 0 (hιd _) hed, FloerAnalysis.MOV.velocity_eq_mfderiv hed, he0]
      rfl
    have hne := (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding
      (c := fun _ : Fin 1 => C) (fun _ => hC)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)).velocity_ne_zero 0 s
    obtain ⟨r, hr⟩ := exists_smul_of_range_subset (hι.comp hC.contMDiff)
      (hιe.comp hC.isEmbedding) (s := s) (by
        rw [mfderiv_comp s (hιd _) ((hC.contMDiff s).mdifferentiableAt (by simp))]
        exact (hdι _).comp (hC.isImmersion.injective_mfderiv (by simp) s))
      hcr' (by rintro _ ⟨x, rfl⟩; exact ⟨s * Circle.exp x, rfl⟩) hcd ((hιd _).comp 0 hed)
      hc0 (congrArg ι he0)
      (by rw [heι]; exact fun h0 => hne (hdι _ (h0.trans (map_zero _).symm)))
    refine ⟨r, ?_⟩
    rw [hr, heι]
    exact ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (C s)).map_smul r _).symm
  intro i j c c' hc hc' hcd hcd' h0 heq
  rw [← hAr i] at hc
  rw [← hBr j] at hc'
  obtain ⟨s, hs⟩ := hc (mem_range_self 0)
  obtain ⟨t, ht⟩ := hc' (mem_range_self 0)
  have hst : A i s = B j t := hιe.injective ((hs.trans h0).trans ht.symm)
  obtain ⟨r, hr⟩ := hvel (hA i) s c hc hcd hs.symm
  obtain ⟨q, hq⟩ := hvel (hB j) t c' hc' hcd' ht.symm
  rw [← hst] at hq
  have hrq : (r • HeegaardFloer.velocity (A i) s : ℂ) = q • HeegaardFloer.velocity (B j) t :=
    hdι (A i s) ((hr.symm.trans heq).trans hq)
  by_cases hq0 : q = 0
  · rw [hq, hq0, zero_smul]
    exact map_zero _
  · refine absurd ?_ (hcr i j s t hst)
    rw [show HeegaardFloer.velocity (B j) t = (q⁻¹ * r) • HeegaardFloer.velocity (A i) s by
      rw [mul_smul, hrq, inv_smul_smul₀ hq0]]
    simp [Complex.mul_im]
    ring

/-- **Transverse traces relative to an invariant set.**  If the traces of a gradient-like field
with one height of the saddles on each side are transverse in a closed invariant set, a field
equal to it there and near the boundary has the same height and zeros and transverse traces. -/
theorem exists_transverse_off (hγ : γ.IsBalanced) {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {f : M → ℝ} {a b : Fin d → M} (hgl : IsGradientLike γ w f a b) {α β : ℝ}
    (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1) (hlow : ∀ i, f (a i) = α)
    (hup : ∀ j, f (b j) = β) {K : Set M} (hK : IsClosed K)
    (hinv : ∀ ρ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ → ∀ (c : ℝ → M) (J : Set ℝ),
      IsOpen J → IsPreconnected J → IsMIntegralCurveOn c (fun q => ρ q • w q) J →
      ∀ t ∈ J, c t ∈ K → ∀ s ∈ J, c s ∈ K)
    (htr : ∀ i j (c c' : ℝ → M), range c ⊆ ascendingTrace w f (a i) →
      range c' ⊆ ascendingTrace (fun q => -w q) (fun q => -f q) (b j) →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 →
      c 0 = c' 0 → c 0 ∈ K →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) = 0) :
    ∃ w' : ∀ q : M, TangentSpace (𝓡∂ 3) q, IsGradientLike γ w' f a b ∧
      (∀ q ∈ K, w' q = w q) ∧
      (∀ q ∈ (𝓡∂ 3).boundary M, ∀ᶠ r in 𝓝 q, w' r = w r) ∧ HasTransverseTraces w' f a b := by
  have hT := hγ.tori_eq_empty
  obtain ⟨cs, hR, hι, hdι, -, hπ, hA, hB⟩ := hgl.exists_levelCircles hT hα hβ hlow hup
  choose A hAe hAr using hA
  choose B hBe hBr using hB
  let S : Type := {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0}
  let ι : S → M := Subtype.val
  have hιe : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology S :=
    Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  obtain ⟨v, Θ, -, -, -, -, htB⟩ := hgl.exists_saddleFlow hT hα hβ hlow hup
  have hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)) := fun i j hij =>
    disjoint_left.2 fun x hi hj => hij <| hgl.2.2.1.2.1 <| tendsto_nhds_unique
      ((htB i).subset ((hBr i).subset (range_comp ι (B i) ▸ mem_image_of_mem ι hi))).2.2
      ((htB j).subset ((hBr j).subset (range_comp ι (B j) ▸ mem_image_of_mem ι hj))).2.2
  obtain ⟨L, hL, hLK, Φ, hcr⟩ := exists_transversalIsotopy_off hAe hBe hBd
    (hK.preimage hιe.continuous) fun i j s t hst hsK =>
      im_conj_velocity_mul_ne_zero_at hι hdι (hAe i) (hBe j) hst fun c c' hc hc' h1 h2 h3 h4 =>
        htr i j c c' (hc.trans (hAr i).subset) (hc'.trans (hBr j).subset) h1 h2 h3 (h4 ▸ hsK)
  obtain ⟨w', hgl', -, hnear, hoff, hAw, hBw⟩ := hgl.exists_push_off hT
    (fun _ hq => hgl.abs_lt_one_of_zero hq) hι hιe Subtype.range_coe hπ hL Φ
  refine ⟨w', hgl', hoff K (fun c J hJ hJc hc => hinv (fun _ => 1) contMDiff_const c J hJ hJc
    (by simpa using hc)) ?_, hnear,
    hasTransverseTraces_of_crossing hιe hι hdι hAe
      (fun j => (hBe j).diffeomorph_comp (Φ.map 1)) (fun i => (hAr i).trans (hAw i).symm)
      (fun j => by
        rw [hBw j, ← hBr j, range_comp, range_comp ι, preimage_image_eq _ hιe.injective,
          range_comp (Φ.map 1)]) hcr⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hzK
  exact disjoint_left.1 hLK hz hzK

end Sutured
