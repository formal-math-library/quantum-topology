/-
The curves of a smooth lamination are irreducible diagrams of the topological marked surface.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.WeightedImage
import Canon.Bridge.Proofs.MarkedSkein.Images
import Canon.MarkedSurface.Lamination
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The curves of a lamination as irreducible diagrams

The reductions of a connected diagram remove the whole diagram: a circle that lies on a simple
curve is the whole curve, which is then closed.  So the disc of a reduction of the points of one
curve of a lamination is a disc of the kind which irreducibility of the lamination excludes, and
the weighted points of a lamination form an integer lamination as soon as no two of its curves
are ambient isotopic.

## Main results

* `Canon.MarkedSurface.eq_of_circle_subset_range`: a circle on a closed simple curve is the
  whole curve;
* `Canon.MarkedSurface.IntegerLamination.isIrreducible_component`;
* `Canon.MarkedSurface.IntegerLamination.isIntegerLamination_weightedImage`.
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Canon.MarkedSurface

section Circle

variable {Z : Type*} [TopologicalSpace Z]

/-- A continuous real function on the circle identifies two points. -/
lemma not_injective_circle (g : C(Circle, ℝ)) : ¬ Function.Injective g := by
  intro hg
  set φ : ℝ → ℝ := fun t => g (Circle.exp t) - g (Circle.exp (t + Real.pi))
  have hφ : Continuous φ :=
    (g.continuous.comp Circle.exp.continuous).sub
      (g.continuous.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const)))
  have hπ : φ Real.pi = -φ 0 := by
    simp only [φ, zero_add]
    rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]
    ring
  obtain ⟨t, ht⟩ : ∃ t, φ t = 0 := by
    rcases le_total (φ 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hφ ⟨0, h⟩ ⟨Real.pi, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hφ ⟨Real.pi, by linarith⟩ ⟨0, h⟩
  have h := hg (sub_eq_zero.1 ht)
  rw [Circle.exp_add, left_eq_mul, Circle.exp_eq_one] at h
  obtain ⟨n, hn⟩ := h
  have h1 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    nlinarith [Real.pi_pos, hn]
  have h2 : 2 * n = 1 := by exact_mod_cast h1
  omega

/-- A circle does not lie on an injective part of a path. -/
lemma false_of_circle_subset_path [T2Space Z] {γ : ℝ → Z} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (g : C(Circle, Z)) (hg : Function.Injective g)
    (hsub : range g ⊆ γ '' Icc a b) (hinj : InjOn γ (Icc a b ∩ γ ⁻¹' range g)) : False := by
  set A := Icc a b ∩ γ ⁻¹' range g
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_range g.continuous).isClosed)
    inter_subset_left
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let γA : A → range g := fun t => ⟨γ t, t.2.2⟩
  have hγA : Continuous γA :=
    ((hγ.mono inter_subset_left).domRestrict).subtype_mk _
  have hbij : Function.Bijective γA := by
    refine ⟨fun s t e => Subtype.ext (hinj s.2 t.2 (congrArg Subtype.val e)), fun y => ?_⟩
    obtain ⟨t, ht, hty⟩ := hsub y.2
    exact ⟨⟨t, ht, show γ t ∈ range g from hty ▸ y.2⟩, Subtype.ext hty⟩
  let e := hγA.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γA hbij)
  refine not_injective_circle ⟨fun z => (e.symm ⟨g z, mem_range_self z⟩ : ℝ),
    continuous_subtype_val.comp (e.symm.continuous.comp (g.continuous.subtype_mk _))⟩ ?_
  intro z w h
  exact hg (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))

/-- **A circle on a closed simple curve is the whole curve.** -/
theorem eq_of_circle_subset_range [T2Space Z] {P : ℝ → Z} (hP : Continuous P)
    (hper : Function.Periodic P 1) (hinj : ∀ s t, P s = P t → ∃ k : ℤ, t = s + k)
    (g : C(Circle, Z)) (hg : Function.Injective g) (hsub : range g ⊆ range P) :
    range g = range P := by
  refine hsub.antisymm ?_
  rintro _ ⟨t₀, rfl⟩
  by_contra hx
  refine false_of_circle_subset_path (γ := P) (a := t₀) (b := t₀ + 1) hP.continuousOn g hg ?_ ?_
  · rw [hper.image_Icc one_pos t₀]
    exact hsub
  · rintro s ⟨hs, hsg⟩ t ⟨ht, htg⟩ e
    have hne : ∀ u : ℝ, P u ∈ range g → u ≠ t₀ ∧ u ≠ t₀ + 1 := fun u hu =>
      ⟨fun e => hx (e ▸ hu), fun e => hx (hper t₀ ▸ e ▸ hu)⟩
    obtain ⟨k, hk⟩ := hinj s t e
    have h1 := lt_of_le_of_ne hs.1 (hne s hsg).1.symm
    have h2 := lt_of_le_of_ne hs.2 (hne s hsg).2
    have h3 := lt_of_le_of_ne ht.1 (hne t htg).1.symm
    have h4 := lt_of_le_of_ne ht.2 (hne t htg).2
    have hk0 : k = 0 := by
      have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      rw [Int.cast_lt] at *
      omega
    simp [hk, hk0]

end Circle

variable {S : MarkedSurface}

/-- The boundary circle of an embedded disc as a map of the circle. -/
lemma exists_circle_map {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f) :
    ∃ g : C(Circle, S.carrier), Function.Injective g ∧
      range g = f '' {z | ‖(z : ℂ)‖ = 1} := by
  let i : Circle → closedBall (0 : ℂ) 1 := fun z =>
    ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩
  refine ⟨⟨fun z => f (i z), hf.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
    hf.injective.comp fun z w h => Subtype.ext (congrArg Subtype.val h :), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem f (show ‖((i z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 from z.norm_coe)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

namespace IntegerLamination

variable (X : IntegerLamination S) (i : Fin X.numCurves)

/-- A marked point of a curve is an end of it. -/
lemma eq_endParam_of_mem_component {x : S.carrier} (hx : x ∈ X.component i)
    (hM : x ∈ (S.marked : Set S.carrier)) :
    X.isArc i = true ∧ ∃ b, x = X.curve i (endParam b) := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨hi, b, rfl⟩ := (X.isTransverse.mem_marked_iff ht).1 hM
  exact ⟨hi, b, rfl⟩

/-- A circle on a curve of a lamination is the whole curve, which is a loop or an arc which
returns to its marked point. -/
theorem eq_component_of_circle_subset (g : C(Circle, S.carrier)) (hg : Function.Injective g)
    (hsub : range g ⊆ X.component i) :
    range g = X.component i ∧
      (X.isArc i = false ∨ X.curve i (endParam false) = X.curve i (endParam true)) := by
  have hc := X.isTransverse.continuousOn i
  cases hi : X.isArc i
  · have hrange : range (X.curve i) = X.component i := by
      simp [CurveDiagram.component, paramDomain, hi]
    rw [← hrange] at hsub ⊢
    refine ⟨eq_of_circle_subset_range ?_ (X.isTransverse.periodic hi) ?_ g hg hsub, .inl rfl⟩
    · rw [hi] at hc
      exact continuousOn_univ.1 hc
    · intro s t e
      exact (X.isIrreducible.1 i i s (by rw [hi]; trivial) t (by rw [hi]; trivial) e).2
  · have hc' : ContinuousOn (X.curve i) (Icc 0 1) := by
      rw [hi] at hc
      exact hc
    have hcomp : X.component i = X.curve i '' Icc 0 1 := by
      simp [CurveDiagram.component, paramDomain, hi]
    have hinner : ∀ {s}, s ∈ Ioo (0 : ℝ) 1 → ∀ {t}, t ∈ Icc (0 : ℝ) 1 →
        X.curve i s = X.curve i t → s = t := fun {s} hs {t} ht e => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · exact absurd (e ▸ X.isTransverse.end_mem_marked hi false)
          (X.isTransverse.notMem_marked (by rw [hi]; exact hs))
      · exact absurd (e ▸ X.isTransverse.end_mem_marked hi true)
          (X.isTransverse.notMem_marked (by rw [hi]; exact hs))
      · obtain ⟨-, k, hk⟩ :=
          X.isIrreducible.1 i i s (by rw [hi]; exact hs) t (by rw [hi]; exact ht') e
        have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht'.2, hs.1]
        have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht'.1, hs.2]
        rw [Int.cast_lt] at h1 h2
        simp [hk, show k = 0 by omega]
    by_cases h01 : X.curve i (endParam false) = X.curve i (endParam true)
    · have h01' : X.curve i 0 = X.curve i 1 := h01
      set P : ℝ → S.carrier := fun t => X.curve i (Int.fract t) with hP
      have hrange : range P = X.component i := by
        rw [hcomp]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨t, rfl⟩
          exact mem_image_of_mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        · rintro _ ⟨t, ht, rfl⟩
          rcases ht.2.eq_or_lt with h1 | h1
          · exact ⟨0, by simp [hP, h1, h01']⟩
          · exact ⟨t, by simp [hP, Int.fract_eq_self.2 ⟨ht.1, h1⟩]⟩
      rw [← hrange] at hsub ⊢
      refine ⟨eq_of_circle_subset_range (hc'.comp_fract'' h01')
        (fun t => by simp) (fun s t e => ?_) g hg hsub, .inr h01⟩
      refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
      have key : Int.fract s = Int.fract t := by
        rcases (Int.fract_nonneg s).eq_or_lt with hs | hs
        · rcases (Int.fract_nonneg t).eq_or_lt with ht | ht
          · rw [← hs, ← ht]
          · exact (hinner ⟨ht, Int.fract_lt_one t⟩
              ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ e.symm).symm
        · exact hinner ⟨hs, Int.fract_lt_one s⟩
            ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ e
      push_cast
      linarith [Int.self_sub_floor s, Int.self_sub_floor t]
    · refine (false_of_circle_subset_path (γ := X.curve i) (a := 0) (b := 1) hc' g hg
        (hcomp ▸ hsub) fun s hs t ht e => ?_).elim
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs.1 with rfl | rfl | hs'
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht.1 with rfl | rfl | ht'
        · rfl
        · exact absurd e h01
        · exact (hinner ht' hs.1 e.symm).symm
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht.1 with rfl | rfl | ht'
        · exact absurd e.symm h01
        · rfl
        · exact (hinner ht' hs.1 e.symm).symm
      · exact hinner hs' ht.1 e

/-- **A curve of a lamination is an irreducible diagram.** -/
theorem isIrreducible_component :
    _root_.MarkedSurface.IsIrreducible (S.marked : Set S.carrier) (X.component i) := by
  have himg : (X.toCurveDiagram.single i).image = X.component i := CurveDiagram.image_single i
  have hcl : (X.toCurveDiagram.single i).IsCrossingless := fun a b s hs t ht e =>
    ⟨Subsingleton.elim (α := Fin 1) a b, (X.isIrreducible.1 i i s hs t ht e).2⟩
  refine ⟨himg ▸ CurveDiagram.isCurveDiagram_image _, fun p hp hM => ?_, ?_, ?_, ?_⟩
  · exact himg ▸ ((X.toCurveDiagram.single i).planarAt_line_or_cross (himg.symm ▸ hp)
        hM).resolve_right
      fun h => h.1 hcl
  all_goals
    have hdisc := fun (f : closedBall (0 : ℂ) 1 → S.carrier) (hf : Topology.IsEmbedding f)
        (h : f '' {z | ‖(z : ℂ)‖ = 1} = X.component i) =>
      fun hn => X.isIrreducible.2 i ⟨f, hf, h, hn⟩
  · rintro K' ⟨B, C, ⟨f, hf, rfl, rfl⟩, hK, -, hBM, -⟩
    obtain ⟨g, hg, hgC⟩ := exists_circle_map hf
    obtain ⟨heq, -⟩ := X.eq_component_of_circle_subset i g hg
      (hgC ▸ hK ▸ subset_union_right)
    rw [hgC] at heq
    refine hdisc f hf heq ?_
    rw [show f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier) = ∅ from
      subset_empty_iff.1 (hBM ▸ inter_subset_inter_left _ (image_subset_range _ _))]
    simp
  · rintro K' p ⟨B, C, ⟨f, hf, rfl, rfl⟩, hK, -, hBM, hpC⟩
    obtain ⟨g, hg, hgC⟩ := exists_circle_map hf
    obtain ⟨heq, -⟩ := X.eq_component_of_circle_subset i g hg
      (hgC ▸ hK ▸ subset_union_right)
    rw [hgC] at heq
    cases hi : X.isArc i
    · refine hdisc f hf heq ?_
      rw [hi]
      refine (ncard_le_ncard ?_ (finite_singleton p)).trans (ncard_singleton p).le
      exact hBM ▸ inter_subset_inter_left _ (image_subset_range _ _)
    · have h0 : X.curve i (endParam false) ∈ X.component i :=
        mem_image_of_mem _ (by rw [hi]; exact endParam_mem_paramDomain false)
      have hp : X.curve i (endParam false) = p := by
        have : X.curve i (endParam false) ∈ range f ∩ (S.marked : Set S.carrier) :=
          ⟨image_subset_range _ _ (heq.symm ▸ h0), X.isTransverse.end_mem_marked hi false⟩
        rw [hBM] at this
        exact this
      exact notMem_empty p (hpC.subset ⟨rfl, heq.symm ▸ hp ▸ h0⟩)
  · rintro ⟨B, C, K', p, ⟨f, hf, rfl, rfl⟩, -, hK, -, hBM, hpC⟩
    obtain ⟨g, hg, hgC⟩ := exists_circle_map hf
    obtain ⟨heq, -⟩ := X.eq_component_of_circle_subset i g hg
      (hgC ▸ hK ▸ subset_union_right)
    rw [hgC] at heq
    have hpM : p ∈ (S.marked : Set S.carrier) := (hBM.symm.subset rfl).2
    have hi := (X.eq_endParam_of_mem_component i (heq ▸ hpC) hpM).1
    refine hdisc f hf heq ?_
    rw [hi]
    refine le_of_eq (?_ : _ = 0)
    rw [ncard_eq_zero (S.marked.finite_toSet.inter_of_right _)]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hzM⟩
    obtain ⟨w, hw, hwp⟩ := hpC
    have : f z ∈ range f ∩ (S.marked : Set S.carrier) := ⟨mem_range_self z, hzM⟩
    rw [hBM, mem_singleton_iff, ← hwp] at this
    have := hf.injective this
    simp only [mem_ofPred_eq] at hz hw
    rw [this] at hz
    linarith

/-- The points of a curve of a lamination away from the marked points. -/
theorem component_diff_marked :
    X.component i \ (S.marked : Set S.carrier) = X.curve i '' innerDomain (X.isArc i) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, ht, rfl⟩, hM⟩
    rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩
    · exact mem_image_of_mem _ h
    · exact absurd (X.isTransverse.end_mem_marked hi b) hM
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_image_of_mem _ (innerDomain_subset _ ht), X.isTransverse.notMem_marked ht⟩

/-- Away from the marked points a curve of a lamination is connected. -/
theorem isConnected_component_diff :
    IsConnected (X.component i \ (S.marked : Set S.carrier)) := by
  rw [component_diff_marked]
  refine IsConnected.image ⟨innerDomain_nonempty _, ?_⟩ _
    ((X.isTransverse.continuousOn i).mono (innerDomain_subset _))
  cases X.isArc i
  · exact isPreconnected_univ
  · exact isPreconnected_Ioo

/-- Two curves of a lamination meet at marked points only. -/
theorem component_inter_subset_marked {i j : Fin X.numCurves} (h : i ≠ j) :
    X.component i ∩ X.component j ⊆ (S.marked : Set S.carrier) := by
  intro x hx
  by_contra hM
  have h1 : x ∈ X.component i \ (S.marked : Set S.carrier) := ⟨hx.1, hM⟩
  have h2 : x ∈ X.component j \ (S.marked : Set S.carrier) := ⟨hx.2, hM⟩
  rw [component_diff_marked] at h1 h2
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, e⟩ := h2
  exact h (X.isIrreducible.1 i j s hs t ht e.symm).1

/-- **The weighted points of a lamination are an integer lamination**, when no two of its curves
are ambient isotopic. -/
theorem isIntegerLamination_weightedImage
    (h : ∀ i j, i ≠ j → ¬ _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier)
      (X.component i) (X.component j)) :
    _root_.MarkedSurface.IsIntegerLamination (S.marked : Set S.carrier) X.weightedImage := by
  classical
  simp only [_root_.MarkedSurface.IsIntegerLamination, support_weightedImage, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨X.isIrreducible_component i, X.isConnected_component_diff i⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun e => hne (e ▸ rfl)
    exact ⟨X.component_inter_subset_marked hij, h i j hij⟩

end IntegerLamination

end Canon.MarkedSurface

end
