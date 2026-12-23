/-
The boundary circles of the double of a surface on a boundary torus.
-/
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TubularBoundaryBicollar
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Lemmas.Manifold3.TubularBoundarySheets
import Canon.Lemmas.Topology.CircleDegree
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.DisjointSlope
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine

/-!
# The boundary circles of the double of a surface

Let `D` be the boundary of a tubular neighbourhood of a surface `S` in a 3-manifold whose boundary
is a torus.  The segments from a boundary point of `D` to its foot stay in that torus, so a circle
in which `D` meets the torus is homotopic there to its foot curve, which runs a non-zero number of
times around a circle of `S`.  Hence the circles of `D` have the slope of those of `S`.

## Main results

* `Circle.degree_ne_zero_of_isLocallyInjective`.
* `Manifold3.TubularBoundary.isRepresentedBy_range`.
-/

open Set Function Topology

noncomputable section

namespace Circle

/-- A locally injective map of the circle to itself has non-zero degree: otherwise its lift would
be a periodic locally injective function of the line, and such a function has no maximum. -/
theorem degree_ne_zero_of_isLocallyInjective {f : C(Circle, Circle)}
    (hf : IsLocallyInjective f) : degree f ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := exists_eq_exp_comp_of_degree_eq_zero h0
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle))
    g.continuous.continuousOn
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z
  obtain ⟨U, hU, htU, hinj⟩ := hf (Circle.exp t₀)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 (hU.preimage Circle.exp.continuous) t₀ htU
  rw [Real.ball_eq_Ioo] at hδU
  set r := min δ Real.pi with hr
  have hr0 : 0 < r := lt_min hδ Real.pi_pos
  have hFi : InjOn (fun t => g (Circle.exp t)) (Ioo (t₀ - r) (t₀ + r)) := by
    intro s hs t ht hst
    have hmem : ∀ u ∈ Ioo (t₀ - r) (t₀ + r), Circle.exp u ∈ U := fun u hu =>
      hδU ⟨by linarith [hu.1, min_le_left δ Real.pi], by linarith [hu.2, min_le_left δ Real.pi]⟩
    have hexp := hinj (hmem s hs) (hmem t ht)
      ((hg _).trans ((congrArg Circle.exp hst).trans (hg _).symm))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    have hm0 : m = 0 := by
      have hπ := min_le_right δ Real.pi
      have h1 : (m : ℝ) < 1 := by nlinarith [hs.2, ht.1, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by nlinarith [hs.1, ht.2, Real.pi_pos]
      have h3 : m < 1 := by exact_mod_cast h1
      have h4 : (-1 : ℤ) < m := by exact_mod_cast h2
      omega
    simpa [hm0] using hm
  have hc : ContinuousOn (fun t => g (Circle.exp t)) (Ioo (t₀ - r) (t₀ + r)) := by fun_prop
  have hmid : t₀ ∈ Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  rcases hc.strictMonoOn_of_injOn_Ioo (by linarith) hFi with hmono | hanti
  · exact (hmono hmid (show t₀ + r / 2 ∈ _ from ⟨by linarith, by linarith⟩)
      (by linarith)).not_ge (hz (mem_univ _))
  · exact (hanti (show t₀ - r / 2 ∈ _ from ⟨by linarith, by linarith⟩) hmid
      (by linarith)).not_ge (hz (mem_univ _))

end Circle

namespace Canon

/-- A curve of the torus that is not null-homotopic stays so when it is run through a non-zero
number of times. -/
theorem not_nullhomotopic_comp_of_degree_ne_zero {γ : C(Circle, Torus)} (hγ : ¬ γ.Nullhomotopic)
    {σ : C(Circle, Circle)} (hσ : Circle.degree σ ≠ 0) : ¬ (γ.comp σ).Nullhomotopic := by
  intro hn
  have h0 : ∀ π : C(Torus, Circle), (π.comp γ).Nullhomotopic := fun π => by
    have h1 := Circle.degree_eq_zero_iff_nullhomotopic.2 (hn.comp_right π)
    rw [← ContinuousMap.comp_assoc, Circle.degree_comp] at h1
    exact Circle.degree_eq_zero_iff_nullhomotopic.1 ((mul_eq_zero.1 h1).resolve_right hσ)
  obtain ⟨a, ha⟩ := h0 ContinuousMap.fst
  obtain ⟨b, hb⟩ := h0 ContinuousMap.snd
  exact hγ ⟨(a, b), ha.prodMk hb⟩

end Canon

namespace Manifold3.TubularBoundary

variable {M : Type*} [TopologicalSpace M] {S D : Set M} {τ : D → D} {h : D × unitInterval → M}

/-- A circle in which the double meets a boundary torus has the slope of the circle of the
surface that lies under it. -/
theorem isRepresentedBy_range [T2Space M] (_hM : TopManifold.IsTopologicalManifold 3 M)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (hfr : frontier (range h) = D)
    {T : Canon.Torus → M} (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 M)
    {r : OnePoint ℚ} (hrep : ∀ a ∈ T ⁻¹' S,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) a))
    (k : C(Circle, Canon.Torus)) (hk : IsEmbedding k) (hkD : ∀ z, T (k z) ∈ D) :
    (Canon.Slope.ofRat r).IsRepresentedBy (range k) := by
  let x : Circle → D := fun z => ⟨T (k z), hkD z⟩
  have hxc : Continuous x := (hT.continuous.comp k.continuous).subtype_mk _
  have hseg : ∀ z s, h (x z, s) ∈ range T := fun z s => by
    rw [hTr]
    exact segment_mem_boundary hSp hDp hτ hfix hh hcl h1 hinj hS hfr
      (hTr ▸ mem_range_self (k z)) s
  -- the segments move the circle to its foot curve inside the torus
  choose H hH using hseg
  have hHc : Continuous fun p : unitInterval × Circle => H p.2 p.1 := by
    rw [hT.continuous_iff]
    simp only [comp_def, hH]
    fun_prop
  let foot : C(Circle, Canon.Torus) :=
    ⟨fun z => H z 0, hHc.comp (Continuous.prodMk_right 0)⟩
  have hhom : foot.Homotopic k := ⟨⟨⟨fun p => H p.2 p.1, hHc⟩, fun _ => rfl,
    fun z => hT.injective ((hH z 1).trans (h1 (x z)))⟩⟩
  have hfootS : ∀ z, foot z ∈ T ⁻¹' S := fun z => by
    rw [mem_preimage, show T (foot z) = _ from hH z 0, ← hS]
    exact mem_range_self (x z)
  have hfootli : IsLocallyInjective foot := fun z => by
    obtain ⟨V, hV, hxV, hVi⟩ :=
      (isLocalHomeomorph_proj hτ hfix hh hcl hinj hS).isLocallyInjective (x z)
    exact ⟨x ⁻¹' V, hV.preimage hxc, hxV, fun a ha b hb hab =>
      hk.injective (hT.injective (congrArg (fun d : D => (d : M)) (hVi ha hb (Subtype.ext
        ((hH a 0).symm.trans ((congrArg T hab).trans (hH b 0)))))))⟩
  have hrepC := hrep (foot 1) (hfootS 1)
  set C := connectedComponentIn (T ⁻¹' S) (foot 1) with hC
  obtain ⟨⟨γ, hγ, hγC, hγn⟩, -⟩ := hrepC
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hmem : ∀ z, foot z ∈ range γ := fun z => by
    rw [hγC]
    exact (isPreconnected_range foot.continuous).subset_connectedComponentIn ⟨1, rfl⟩
      (range_subset_iff.2 hfootS) ⟨z, rfl⟩
  choose σ hσ using hmem
  have hσc : Continuous σ := by
    rw [hγ.continuous_iff, show γ ∘ σ = foot from funext hσ]
    exact foot.continuous
  have hσli : IsLocallyInjective σ := fun z => by
    obtain ⟨V, hV, hzV, hVi⟩ := hfootli z
    exact ⟨V, hV, hzV, fun a ha b hb hab =>
      hVi ha hb (by rw [← hσ a, ← hσ b, hab])⟩
  have hfn : ¬ foot.Nullhomotopic := by
    rw [show foot = γ.comp ⟨σ, hσc⟩ from ContinuousMap.ext fun z => (hσ z).symm]
    exact Canon.not_nullhomotopic_comp_of_degree_ne_zero hγn
      (Circle.degree_ne_zero_of_isLocallyInjective hσli)
  have hkn : ¬ k.Nullhomotopic := fun ⟨y, hy⟩ => hfn ⟨y, hhom.trans hy⟩
  refine (hrep (foot 1) (hfootS 1)).of_disjoint ⟨k, hk, rfl, hkn⟩ (disjoint_left.2 ?_)
  rintro a ha ⟨z, rfl⟩
  exact disjoint_left.1 (disjoint h1 hinj hS)
    (connectedComponentIn_subset (T ⁻¹' S) _ ha) (hkD z)

end Manifold3.TubularBoundary
