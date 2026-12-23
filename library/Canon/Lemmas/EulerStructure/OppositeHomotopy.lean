/-
Turning a field through a tangent field near the boundary.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.Manifold.TangentExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Turning a field through a field tangent to the boundary

Let `u` be a relative vector field on a manifold `M` and `w` a continuous field which, at boundary
points, has no nonzero linear relation with an outward vector.  A turn of `u` through `w` is a
homotopy `G t`, `0 ≤ t ≤ 1`, of fields without zeros which starts at `-u` and is
`-cos (π t) u + sin (π t) w` along the boundary; it ends at a relative vector field, equal to `u`
on the boundary.

* `SmoothEulerStructure.exists_turn`: turns exist.
* `SmoothEulerStructure.homologous_of_turns`: turns of homologous fields through homotopic
  tangent fields end at homologous fields.
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace.MetrizableSpace M]

omit [FiniteDimensional ℝ E] in
/-- A relative vector field can be turned through a continuous field transverse to outward
vectors: there is a homotopy without zeros from `-u` which is `-cos (π t) u + sin (π t) w` along
the boundary. -/
theorem exists_turn {u w : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u)
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle I M))
    (hwt : ∀ x ∈ I.boundary M, ∀ Z : TangentSpace I x, IsOutward I x Z →
      ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • Z + b • w x ≠ 0) :
    ∃ G : ℝ → ∀ x : M, TangentSpace I x,
      Continuous (fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle I M)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x ≠ 0) ∧ (∀ x, G 0 x = -u x) ∧
      ∀ t, ∀ x ∈ I.boundary M,
        G t x = -Real.cos (Real.pi * t) • u x + Real.sin (Real.pi * t) • w x := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨ρ, hρc, -, hρA, hρne⟩ := Manifold.exists_cutoff_tangent_ne_zero (p := id)
    (ModelWithCorners.isClosed_boundary (I := I) (M := M) (n := 1) one_ne_zero)
    (Q := fun r s x => -Real.cos (Real.pi * (s * r)) • u x + Real.sin (Real.pi * (s * r)) • w x)
    (Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × M => z.2.2)
      (hu.1.comp (continuous_snd.comp continuous_snd))
      (hw.comp (continuous_snd.comp continuous_snd)) (by fun_prop) (by fun_prop))
    (fun s _ x => by simpa using hu.2.1 x)
    (fun r _ s _ x hx => by
      refine hwt x hx _ (hu.2.2 x hx) _ _ ?_
      by_contra h
      push Not at h
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * (s * r))
      rw [h.2, neg_eq_zero.1 h.1] at h1
      norm_num at h1)
  refine ⟨fun t x => -Real.cos (Real.pi * (t * ρ x)) • u x + Real.sin (Real.pi * (t * ρ x)) • w x,
    ?_, hρne, fun x => by simp, fun t x hx => by simp [hρA x hx]⟩
  exact Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M => z.2)
    (hu.1.comp continuous_snd) (hw.comp continuous_snd) (by fun_prop) (by fun_prop)

omit [FiniteDimensional ℝ E] in
/-- **The end of a turn depends only on the class of the field.**  Let `G` turn `u` through `w`
and end at `v`, let `G'` turn `u'` through `w'` and end at `v'`, let `u` and `u'` be homologous
and let `W` be a family joining `w` to `w'` along the boundary, transverse to outward vectors
there.  Then `v` and `v'` are homologous. -/
theorem homologous_of_turns {u u' v v' w w' : ∀ x : M, TangentSpace I x}
    {G G' W : ℝ → ∀ x : M, TangentSpace I x}
    (huu' : Homologous I u u')
    (hG : ContinuousOn (fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ univ))
    (hG' : ContinuousOn (fun z : ℝ × M => (⟨z.2, G' z.1 z.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ univ))
    (hGne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x ≠ 0) (hG'ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G' t x ≠ 0)
    (hG0 : ∀ x, G 0 x = -u x ∧ G 1 x = v x) (hG'0 : ∀ x, G' 0 x = -u' x ∧ G' 1 x = v' x)
    (hGb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ I.boundary M,
      G t x = -Real.cos (Real.pi * t) • u x + Real.sin (Real.pi * t) • w x)
    (hG'b : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ I.boundary M,
      G' t x = -Real.cos (Real.pi * t) • u' x + Real.sin (Real.pi * t) • w' x)
    (hW : Continuous fun z : ℝ × M => (⟨z.2, W z.1 z.2⟩ : TangentBundle I M))
    (hW01 : ∀ x ∈ I.boundary M, W 0 x = w x ∧ W 1 x = w' x)
    (hWt : ∀ t, ∀ x ∈ I.boundary M, ∀ Z : TangentSpace I x, IsOutward I x Z →
      ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • Z + b • W t x ≠ 0) :
    Homologous I v v' := by
  classical
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  intro x₀
  obtain ⟨F, hF, hFne, hF01⟩ := huu' x₀
  set N : Set M := connectedComponent x₀ \ {x₀}
  let cl : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s => Subtype.mem _
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl0 : ∀ s ≤ 0, cl s = 0 := fun s hs => by simp [cl, projIcc_of_le_left _ hs]
  have hcl1 : ∀ s, 1 ≤ s → cl s = 1 := fun s hs => by simp [cl, projIcc_of_right_le _ hs]
  have hclid : ∀ s ∈ Icc (0 : ℝ) 1, cl s = s := fun s hs => by simp [cl, projIcc_of_mem _ hs]
  -- the three stages on `N`, one after the other, and the formula which they obey on the boundary
  let P : ℝ → ∀ y : N, TangentSpace I (y : M) := fun s y =>
    if s ≤ 1 then G (cl (1 - s)) y else if s ≤ 2 then -F (cl (s - 1)) y else G' (cl (s - 2)) y
  let θ : ℝ → ℝ := fun s => Real.pi * max 0 (min (min s 1) (3 - s))
  let K : ℝ → ℝ → ∀ y : N, TangentSpace I (y : M) := fun a s y =>
    Real.cos a • F (cl (s - 1)) y + Real.sin a • W (cl (s - 1)) y
  have hθc : Continuous θ := by fun_prop
  have hGc : ∀ {J : ℝ → ∀ x : M, TangentSpace I x},
      ContinuousOn (fun z : ℝ × M => (⟨z.2, J z.1 z.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ univ) →
      ∀ {g : ℝ → ℝ}, Continuous g → Continuous fun z : ℝ × N =>
        (⟨(z.2 : M), J (cl (g z.1)) z.2⟩ : TangentBundle I M) := fun hJ _ hg =>
    hJ.comp_continuous (f := fun z : ℝ × N => ((cl (_), (z.2 : M)) : ℝ × M))
      ((hclc.comp (hg.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd))
      fun z => ⟨hcl _, mem_univ _⟩
  have hFc : ∀ {X : Type _} [TopologicalSpace X] {g : X → ℝ} {q : X → N}, Continuous g →
      Continuous q → Continuous fun z => (⟨(q z : M), F (cl (g z)) (q z)⟩ : TangentBundle I M) :=
    fun hg hq => hF.comp_continuous ((hclc.comp hg).prodMk (continuous_subtype_val.comp hq))
      fun z => ⟨hcl _, Subtype.mem _⟩
  have hP : Continuous fun z : ℝ × N => (⟨(z.2 : M), P z.1 z.2⟩ : TangentBundle I M) := by
    have h : (fun z : ℝ × N => (⟨(z.2 : M), P z.1 z.2⟩ : TangentBundle I M)) = fun z =>
        if z.1 ≤ 1 then (⟨(z.2 : M), G (cl (1 - z.1)) z.2⟩ : TangentBundle I M)
        else if z.1 ≤ 2 then ⟨(z.2 : M), -F (cl (z.1 - 1)) z.2⟩
        else ⟨(z.2 : M), G' (cl (z.1 - 2)) z.2⟩ := by
      funext z
      simp only [P]
      split_ifs <;> rfl
    rw [h]
    refine Continuous.if_le (hGc hG (g := fun s => 1 - s) (by fun_prop))
      (Continuous.if_le ?_ (hGc hG' (g := fun s => s - 2) (by fun_prop)) continuous_fst
        continuous_const ?_) continuous_fst continuous_const ?_
    · exact continuousOn_univ.1 (Manifold.continuousOn_tangent_neg
        (hFc (g := fun z : ℝ × N => z.1 - 1) (by fun_prop) continuous_snd).continuousOn)
    · intro z hz
      rw [hz]
      refine congrArg (Bundle.TotalSpace.mk (z.2 : M)) ?_
      rw [sub_self, hcl0 0 le_rfl, hcl1 (2 - 1) (by norm_num), (hG'0 _).1, (hF01 _ z.2.2).2]
    · intro z hz
      rw [hz, if_pos (by norm_num)]
      refine congrArg (Bundle.TotalSpace.mk (z.2 : M)) ?_
      rw [sub_self, hcl0 0 le_rfl, (hG0 _).1, (hF01 _ z.2.2).1]
  have hK : Continuous fun z : ℝ × ℝ × N =>
      (⟨(z.2.2 : M), K z.1 z.2.1 z.2.2⟩ : TangentBundle I M) :=
    Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × N => (z.2.2 : M))
      (hFc (g := fun z : ℝ × ℝ × N => z.2.1 - 1) (by fun_prop) (continuous_snd.comp continuous_snd))
      (hW.comp (f := fun z : ℝ × ℝ × N => ((cl (z.2.1 - 1), (z.2.2 : M)) : ℝ × M)) (by fun_prop))
      (by fun_prop) (by fun_prop)
  have hPK : ∀ s ∈ Icc (0 : ℝ) 3, ∀ y : N, (y : M) ∈ I.boundary M → P s y = K (θ s) s y := by
    intro s hs y hy
    obtain ⟨hw0, hw1⟩ := hW01 y hy
    by_cases h1 : s ≤ 1
    · have hθ : θ s = Real.pi * s := by
        simp only [θ]
        rw [min_eq_left h1, min_eq_left (by linarith), max_eq_right hs.1]
      simp only [P, if_pos h1, K, hθ, hclid (1 - s) ⟨by linarith, by linarith [hs.1]⟩,
        hcl0 (s - 1) (by linarith), hw0, (hF01 _ y.2).1,
        hGb (1 - s) ⟨by linarith, by linarith [hs.1]⟩ y hy]
      rw [mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub, neg_neg]
    · by_cases h2 : s ≤ 2
      · have hθ : θ s = Real.pi := by
          simp only [θ]
          rw [min_eq_right (by linarith : (1 : ℝ) ≤ s), min_eq_left (by linarith),
            max_eq_right zero_le_one, mul_one]
        simp [P, K, hθ, h1, h2]
      · have hθ : θ s = Real.pi * (3 - s) := by
          simp only [θ]
          rw [min_eq_right (by linarith : (1 : ℝ) ≤ s), min_eq_right (by linarith),
            max_eq_right (by linarith [hs.2])]
        simp only [P, if_neg h1, if_neg h2, K, hθ,
          hclid (s - 2) ⟨by linarith, by linarith [hs.2]⟩, hcl1 (s - 1) (by linarith), hw1,
          (hF01 _ y.2).2, hG'b (s - 2) ⟨by linarith, by linarith [hs.2]⟩ y hy]
        rw [show Real.pi * (3 - s) = Real.pi - Real.pi * (s - 2) by ring, Real.cos_pi_sub,
          Real.sin_pi_sub]
  have hθI : ∀ s, θ s ∈ Icc (0 : ℝ) Real.pi := fun s =>
    ⟨mul_nonneg Real.pi_nonneg (le_max_left _ _), mul_le_of_le_one_right Real.pi_nonneg
      (max_le zero_le_one ((min_le_left _ _).trans (min_le_right _ _)))⟩
  -- push the boundary values outward, cut off away from the boundary
  obtain ⟨ρ, hρc, hρI, hρA, hρne⟩ := Manifold.exists_cutoff_tangent_ne_zero
    (p := fun y : N => (y : M)) (A := {y : N | (y : M) ∈ I.boundary M})
    ((ModelWithCorners.isClosed_boundary (I := I) (M := M) (n := 1) one_ne_zero).preimage
      continuous_subtype_val)
    (Q := fun r s y => P (3 * s) y + (K ((1 - r) * θ (3 * s)) (3 * s) y - K (θ (3 * s)) (3 * s) y))
    (by
      have e : ∀ {g : ℝ × ℝ × N → ℝ}, Continuous g → Continuous fun z : ℝ × ℝ × N =>
          (⟨(z.2.2 : M), K (g z) (3 * z.2.1) z.2.2⟩ : TangentBundle I M) := fun {g} hg =>
        hK.comp (f := fun z : ℝ × ℝ × N => ((g z, 3 * z.2.1, z.2.2) : ℝ × ℝ × N)) (by fun_prop)
      have h := Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × N => (z.2.2 : M))
        (e (g := fun z => (1 - z.1) * θ (3 * z.2.1)) (by fun_prop))
        (e (g := fun z => θ (3 * z.2.1)) (by fun_prop)) (continuous_const (y := (1 : ℝ)))
        (continuous_const (y := (-1 : ℝ)))
      have h' := Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × N => (z.2.2 : M))
        (hP.comp (f := fun z : ℝ × ℝ × N => ((3 * z.2.1, z.2.2) : ℝ × N)) (by fun_prop))
        h (continuous_const (y := (1 : ℝ))) (continuous_const (y := (1 : ℝ)))
      simpa [sub_eq_add_neg] using h')
    (fun s _ y => by
      simp only [sub_zero, one_mul, sub_self, add_zero]
      simp only [P]
      split_ifs
      · exact hGne _ (hcl _) _
      · exact neg_ne_zero.2 (hFne _ (hcl _) _ y.2).1
      · exact hG'ne _ (hcl _) _)
    (fun r hr s hs y hy => by
      rw [hPK (3 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy, add_sub_cancel]
      refine hWt _ y hy _ ((hFne _ (hcl _) _ y.2).2 hy) _ _ ?_
      by_contra h
      push Not at h
      have h1 := Real.sin_sq_add_cos_sq ((1 - r) * θ (3 * s))
      rw [h.1, h.2] at h1
      norm_num at h1)
  let F' : ℝ → ∀ y : M, TangentSpace I y := fun t y =>
    if hy : y ∈ N then P (3 * t) ⟨y, hy⟩ +
      (K ((1 - ρ ⟨y, hy⟩) * θ (3 * t)) (3 * t) ⟨y, hy⟩ - K (θ (3 * t)) (3 * t) ⟨y, hy⟩)
    else (0 : E)
  have hF' : ∀ t, ∀ y : N, F' t y = P (3 * t) y +
      (K ((1 - ρ y) * θ (3 * t)) (3 * t) y - K (θ (3 * t)) (3 * t) y) := fun t y =>
    dif_pos y.2
  refine ⟨F', ?_, fun t ht y hy => ⟨?_, fun hb => ?_⟩, fun y hy => ?_⟩
  · have e : ∀ {g : ℝ × N → ℝ}, Continuous g → Continuous fun z : ℝ × N =>
        (⟨(z.2 : M), K (g z) (3 * z.1) z.2⟩ : TangentBundle I M) := fun {g} hg =>
      hK.comp (f := fun z : ℝ × N => ((g z, 3 * z.1, z.2) : ℝ × ℝ × N)) (by fun_prop)
    have h := Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × N => (z.2 : M))
      (e (g := fun z => (1 - ρ z.2) * θ (3 * z.1)) (by fun_prop))
      (e (g := fun z => θ (3 * z.1)) (by fun_prop)) (continuous_const (y := (1 : ℝ)))
      (continuous_const (y := (-1 : ℝ)))
    have h' := Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × N => (z.2 : M))
      (hP.comp (f := fun z : ℝ × N => ((3 * z.1, z.2) : ℝ × N)) (by fun_prop))
      h (continuous_const (y := (1 : ℝ))) (continuous_const (y := (1 : ℝ)))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (h'.comp (f := fun z : ↥(Icc (0 : ℝ) 1 ×ˢ N) => ((z.1.1, ⟨z.1.2, z.2.2⟩) : ℝ × N))
      (by fun_prop)).congr fun z => ?_
    refine congrArg (Bundle.TotalSpace.mk z.1.2) ?_
    rw [hF' z.1.1 ⟨z.1.2, z.2.2⟩]
    simp [sub_eq_add_neg]
  · rw [show F' t y = _ from hF' t ⟨y, hy⟩]
    exact hρne t ht ⟨y, hy⟩
  · rw [show F' t y = _ from hF' t ⟨y, hy⟩, hρA ⟨y, hy⟩ hb, sub_self, zero_mul,
      hPK (3 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨y, hy⟩ hb, add_sub_cancel]
    simpa [K] using (hFne _ (hcl _) y hy).2 hb
  · have hθ0 : θ 0 = 0 := by simp [θ]
    have hθ3 : θ 3 = 0 := by simp [θ]
    constructor
    · rw [show F' 0 y = _ from hF' 0 ⟨y, hy⟩]
      simp [P, hθ0, hcl1, (hG0 y).2]
    · rw [show F' 1 y = _ from hF' 1 ⟨y, hy⟩]
      simp [P, hθ3, (hG'0 y).2, hcl1 (3 - 2) (by norm_num),
        show ¬(3 : ℝ) ≤ 1 by norm_num, show ¬(3 : ℝ) ≤ 2 by norm_num]

end SmoothEulerStructure
