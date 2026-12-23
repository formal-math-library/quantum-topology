/-
Disjoint curves have relative intersection number zero.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Exists

/-!
# Disjoint curves

Two framed surfaces in the symplectisation of a closed contact manifold without common points and
without common orbits at their ends are still disjoint after one of them has been pushed a small way
along the frame.

## Main results

* `EmbeddedContact.hasRelativeIntersection_zero`: their relative intersection number is zero.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- **Disjoint curves without common orbits have relative intersection number zero.** -/
theorem hasRelativeIntersection_zero [T2Space M] [CompactSpace M]
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) (hd : Disjoint u.image v.image)
    (ho : ∀ p ∈ u.punctures, ∀ r ∈ v.punctures, ∀ σ C m σ' C' m', u.IsEnd α p σ C m →
      v.IsEnd α r σ' C' m' → Disjoint C C') : HasRelativeIntersection α ψ u v 0 := by
  obtain ⟨P, hP, hP0, -, hP1⟩ := exists_flow hψ
  have ⟨_, _, _, hus, _⟩ := hu
  have ⟨_, _, _, hvs, _⟩ := hv
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ u.punctures, ∀ r ∈ v.punctures, ∀ σ C m σ' C' m',
      u.IsEnd α p σ C m → v.IsEnd α r σ' C' m' → ∀ x ∈ C, ∀ y ∈ C', x ≠ P ε y := by
    refine (eventually_all_finset _).2 fun p hp => (eventually_all_finset _).2 fun r hr => ?_
    obtain ⟨σ, C, m, h⟩ := hu.exists_isEnd p hp
    obtain ⟨σ', C', m', h'⟩ := hv.exists_isEnd r hr
    have h2 := (h.isCompact.prod h'.isCompact).eventually_forall_of_forall_eventually
      (P := fun (ε : ℝ) (q : M × M) => q.1 ≠ P ε q.2) (x₀ := 0) fun q hq => by
        refine (isOpen_ne_fun (f := fun t : ℝ × M × M => t.2.1) (g := fun t => P t.1 t.2.2)
          (continuous_fst.comp continuous_snd) (hP.continuous.comp (continuous_fst.prodMk
            (continuous_snd.comp continuous_snd)))).mem_nhds (x := (0, q)) ?_
        change q.1 ≠ P 0 q.2
        rw [hP0]
        exact fun e => Set.disjoint_left.1 (ho p hp r hr σ C m σ' C' m' h h') hq.1 (e ▸ hq.2)
    filter_upwards [h2] with ε hε σ₁ C₁ m₁ σ₂ C₂ m₂ h₁ h₂ x hx y hy
    exact hε (x, y) ⟨(h.unique h₁).2.1 ▸ hx, (h'.unique h₂).2.1 ▸ hy⟩
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, dist (s * (δ / 2)) 0 < δ := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs.1 (half_pos hδ).le)]
    nlinarith [hs.2]
  obtain ⟨K, hK, hKm⟩ := Parametrisation.exists_isCompact_meeting hus.continuousOn
    hvs.continuousOn hu.exists_isEnd hv.exists_isEnd continuous_snd
    (g := fun q : ℝ × M => P (q.1 * (δ / 2)) q.2) (hP.continuous.comp
      ((continuous_fst.mul continuous_const).prodMk continuous_snd))
    fun p hp r hr σ C m σ' C' m' h h' s hs => hδ1 (h2 s hs) p hp r hr σ C m σ' C' m' h h'
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ K, u.map q.1 ≠ ((v.map q.2).1, P ε (v.map q.2).2) := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun (ε : ℝ) (q : u.surface × v.surface) =>
        u.map q.1 ≠ ((v.map q.2).1, P ε (v.map q.2).2)) fun q hq => ?_
    have hu1 := (contMDiff_restrict hus).continuous
    have hv1 := (contMDiff_restrict hvs).continuous
    refine (isOpen_ne_fun (f := fun t : ℝ × u.surface × v.surface => u.map t.2.1)
      (g := fun t => ((v.map t.2.2).1, P t.1 (v.map t.2.2).2))
      (hu1.comp (continuous_fst.comp continuous_snd)) ((continuous_fst.comp (hv1.comp
        (continuous_snd.comp continuous_snd))).prodMk (hP.continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp (hv1.comp (continuous_snd.comp continuous_snd))))))).mem_nhds
      (x := (0, q)) ?_
    change u.map q.1 ≠ ((v.map q.2).1, P 0 (v.map q.2).2)
    rw [hP0]
    exact fun e => Set.disjoint_left.1 hd ⟨q.1, q.1.2, rfl⟩ ⟨q.2, q.2.2, e.symm⟩
  refine ⟨hu, hv, P, hP, hP0, hP1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds h3, Ioo_mem_nhdsGT (half_pos hδ)] with ε hε hεδ
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z => ((v.map z).1, P ε (v.map z).2)) v.interior :=
    (contMDiff_fst.comp_contMDiffOn hvs).prodMk
      ((hP.comp (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn hvs))
  refine ⟨_, ∅, ⟨hg, ∅, fun _ z => ((v.map z).1, P ε (v.map z).2), isCompact_empty, empty_subset _,
    hg.continuousOn.comp continuousOn_snd fun q hq => hq.2, fun z _ => ⟨rfl, rfl⟩,
    fun t _ z _ => rfl⟩, ?_, by simp, by simp⟩
  refine (Finset.coe_empty.trans (eq_empty_of_forall_notMem fun r hr => ?_).symm)
  refine hε (⟨r.1, hr.1.1⟩, ⟨r.2, hr.1.2⟩) (hKm _ _ ⟨ε / (δ / 2), ⟨div_nonneg hεδ.1.le
    (half_pos hδ).le, (div_le_one (half_pos hδ)).2 hεδ.2.le⟩, (congrArg Prod.fst hr.2 :), ?_⟩) hr.2
  rw [div_mul_cancel₀ _ (half_pos hδ).ne']
  exact congrArg Prod.snd hr.2

end EmbeddedContact
