/-
One node of the null bodies: null root lines, reached by segments, off the other bodies.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Avoid
import Canon.Lemmas.DiscEmbedding.Good.NullCaps.Commute
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# One node

Let the coordinates of a lifted capped body miss a closed set downstairs, except that those of
the root surface may meet it in the surface itself, and let the segments in the fibres over the
curves of the root miss it.  Then, for large depth, the copies after their commutations, with the
segments up to the offset of the root, form a compact set on which the covering is injective,
which misses the closed set, meets the root surface only at the feet of the segments, and in
whose image, off the root surface, the lines at the tops of the segments are null-homotopic.

## Main results

* `DiscEmbedding.CopyRoutes.exists_node`: this set.
-/

open Set Complex Topology Module
open scoped Pointwise Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

/-- A loop read on the interval of angles is read at every angle by a periodic function. -/
theorem eq_of_forall_mem_Ioc_of_periodic {X : Type*} {g : Circle → X} {f : ℝ → X}
    (hf : ∀ (y : ℝ) (n : ℤ), f (y - n) = f y)
    (h : ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), g (Circle.exp (2 * Real.pi * y)) = f y) (y : ℝ) :
    g (Circle.exp (2 * Real.pi * y)) = f y := by
  obtain ⟨n, hn⟩ := exists_int_sub_mem_Ioc y
  rw [← hf y n, ← h _ hn,
    show 2 * Real.pi * (y - n) = 2 * Real.pi * y - n * (2 * Real.pi) by ring, Circle.exp_sub,
    Circle.exp_int_mul_two_pi, div_one]

/-- The tori have period one along their curves. -/
theorem CopyInput.σ_torusPoint_sub_int {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E]
    (A : CopyInput G E) (c : A.ι × Bool) (y a : ℝ) (n : ℤ) :
    A.σ c.1 (torusPoint c.2 (y - n) a) = A.σ c.1 (torusPoint c.2 y a) := by
  have hl : torusPoint c.2 (y - n) a - torusPoint c.2 y a ∈ gaussLattice := by
    refine mem_gaussLattice.2 ?_
    cases c.2
    · exact ⟨⟨-n, by simp [torusPoint]⟩, 0, by simp [torusPoint]⟩
    · exact ⟨⟨0, by simp [torusPoint]⟩, -n, by simp [torusPoint]⟩
  rw [← A.σ_periodic _ (torusPoint c.2 y a) _ hl, add_sub_cancel]

/-- The points over a band along a curve move continuously with their coordinates. -/
theorem CopyInput.continuousOn_φ₀_torusPoint {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] (A : CopyInput G E) (c : A.ι × Bool) :
    ContinuousOn
      (fun u : (ℝ × ℝ) × ℝ => A.φ₀ (A.σ c.1 (torusPoint c.2 u.1.1 u.1.2), diagPoint u.2))
      {u | |u.1.2| < A.δ ∧ u.2 ∈ Ico 0 A.δ} := by
  have ht : Continuous fun u : (ℝ × ℝ) × ℝ => torusPoint c.2 u.1.1 u.1.2 := by
    cases c.2
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst))
  refine A.continuous_φ₀.comp (((A.continuous_σ c.1).comp ht.continuousOn fun u hu =>
    mem_nearCurves_torusPoint c.2 hu.1 u.1.1).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.prodMk continuous_snd)).continuousOn) fun u hu => ?_
  show squareNorm (diagPoint u.2) < A.δ
  rw [squareNorm_diagPoint hu.2.1]
  exact hu.2.2

namespace CopyRoutes

variable {G EM : Type*} [Group G] [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H}
  {E : Type*} [TopologicalSpace E] [ChartedSpace H E] [MulAction G E]
  {A : CopyInput G E} {P : PlumbingList A} (R : CopyRoutes P) (k : ℕ)
  [Finite A.ι] [∀ c, Finite (A.J c)]
  [FiniteDimensional ℝ EM] [IsManifold J ∞ E] [T2Space E] [LocallyPathConnectedSpace E]
  [DecidableEq G] {M : Type*} [TopologicalSpace M] [T2Space M] {p : E → M}

/-- **One node**: a compact set off the closed set, injectively covering, meeting the root surface
only at the feet of the segments, in which the lines at their tops die off the root surface. -/
theorem exists_node [CompactSpace A.Ω₀] [∀ c, CompactSpace (A.Ω₁ c)]
    (hp : IsQuotientCoveringMap p G) (hdim : 3 < finrank ℝ EM) (hA : A.RimInLines)
    (hsmul : ∀ g : G, IsLocalDiffeomorph J J ∞ fun y : E => g • y)
    (hφ : ∀ c, ∀ u : ℂ × ℂ, ‖u.1‖ < 1 - A.δ → squareNorm u.2 < A.δ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (A.φ₂ c) u)
    (h₀ : ∀ u, squareNorm u.2 < A.δ → A.φ₀ u ∈ J.interior E)
    (h₁ : ∀ c u, squareNorm u.2 < A.δ → A.φ₁ c u ∈ J.interior E)
    (h₂ : ∀ c u, ‖u.1‖ ≤ 1 → squareNorm u.2 < A.δ → A.φ₂ c u ∈ J.interior E)
    (hk : (P.colours ^ (2 * k + 1)).card < 2 ^ k)
    (hS : IsSurfaceCovered J (R.layout k).support)
    (hseg : IsSurfaceCovered J (⋃ c : A.ι × Bool,
      (fun u : ℝ × ℝ => A.φ₀ (A.σ c.1 (torusPoint c.2 u.1 0), diagPoint u.2)) ''
        (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 A.δ)))
    {Z : Set M} (hZ : IsClosed Z) (hAG : A.Misses (p ⁻¹' Z))
    (hqZ : ∀ c : A.ι × Bool, ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ t ∈ Ico 0 A.δ,
      p (A.φ₀ (A.σ c.1 (torusPoint c.2 y 0), diagPoint t)) ∉ Z) :
    ∃ t₀ ∈ Ioo 0 A.δ, ∃ K : Set E, IsCompact K ∧ InjOn p K ∧ p '' K ⊆ p '' J.interior E ∧
      Disjoint (p '' K) Z ∧
      (∀ e ∈ K, ∀ ν, p e = p (A.φ₀ (ν, 0)) → ∃ c : A.ι × Bool, ∃ y,
        e = A.φ₀ (A.σ c.1 (torusPoint c.2 y 0), diagPoint 0)) ∧
      (∀ (c : A.ι × Bool) (y : ℝ), ∀ t ∈ Icc 0 t₀,
        A.φ₀ (A.σ c.1 (torusPoint c.2 y 0), diagPoint t) ∈ K) ∧
      ∀ (c : A.ι × Bool) (γ : C(Circle, ↥(p '' K \ range fun ν => p (A.φ₀ (ν, 0))))),
        (∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), (γ (Circle.exp (2 * Real.pi * y)) : M) =
          p (A.φ₀ (A.σ c.1 (torusPoint c.2 y 0), diagPoint t₀))) → γ.Nullhomotopic := by
  set a₀ := (R.layout k).a₀
  have ha₀ : a₀ ∈ Ioo 0 A.δ := (R.isValid_layout k).a₀_mem
  let q : A.ι × Bool → ℝ → ℝ → E := fun c y t =>
    A.φ₀ (A.σ c.1 (torusPoint c.2 y 0), diagPoint t)
  set Y := ⋃ c, (fun u : ℝ × ℝ => q c u.1 u.2) '' (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc 0 a₀)
  have hY : IsCompact Y := isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn <|
      (A.continuousOn_φ₀_torusPoint c).comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn fun u hu =>
          ⟨show |(0 : ℝ)| < A.δ by simpa using A.δ_pos.1, hu.2.1, hu.2.2.trans_lt ha₀.2⟩
  have hqY : ∀ (c : A.ι × Bool) (y : ℝ), ∀ t ∈ Icc 0 a₀, q c y t ∈ Y := fun c y t ht => by
    obtain ⟨n, hn⟩ := exists_int_sub_mem_Ioc y
    refine mem_iUnion.2 ⟨c, (y - n, t), ⟨Ioc_subset_Icc_self hn, ht⟩, ?_⟩
    show q c (y - n) t = _
    simp only [q, A.σ_torusPoint_sub_int]
  -- the open set downstairs
  set W := Zᶜ
  have hoff : ∀ e, e ∉ p ⁻¹' Z → p e ∈ W := fun e he => he
  have hsub : Y ⊆ A.φ₀ '' {u | squareNorm u.2 < a₀ ∨ u.2 = diagPoint a₀} := by
    rintro _ he
    obtain ⟨c, ⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 he
    refine ⟨(_, diagPoint t), ?_, rfl⟩
    rcases ht.2.eq_or_lt with h | h
    · exact Or.inr (congrArg diagPoint h)
    · left
      show squareNorm (diagPoint t) < a₀
      rwa [squareNorm_diagPoint ht.1]
  obtain ⟨K, hK, hKW, hKd, hKroot, hnull⟩ := R.exists_compact_nullhomotopic_rootLines k hp hdim hA
    hsmul hφ (R.support_subset_interior k hsmul h₀ h₁ h₂) hk (b := 0) ha₀.1
    hZ.isOpen_compl
    (fun e he => hoff e (disjoint_left.1 (CopyRoutes.disjoint_support_of_misses hAG) he))
    (fun t z _ => hoff _ (punctureChart_notMem_of_misses hAG t (z, 0))) hY
    (hS.union (hseg.mono (iUnion_mono fun c =>
      image_mono (prod_mono subset_rfl fun t ht => ⟨ht.1, ht.2.trans_lt ha₀.2⟩)))) hsub
  have hKoff : ∀ e ∈ K, p e ∉ Z ∧ ∀ ν, p e ≠ p (A.φ₀ (ν, 0)) := fun e he =>
    ⟨(hKW (mem_image_of_mem p he)).1, fun ν h => (hKW (mem_image_of_mem p he)).2.2
      ⟨_, ⟨(ν, 0), show squareNorm (0 : ℂ) ≤ 0 by simp [squareNorm], rfl⟩, h.symm⟩⟩
  refine ⟨a₀, ha₀, K ∪ Y, hK.union hY, ?_, ?_, ?_, ?_,
    fun c y t ht => Or.inr (hqY c y t ht), fun c γ hγ => ?_⟩
  · exact (injOn_of_disjoint_translates hp hKd).mono
      (union_subset_union_right _ subset_union_right)
  · rw [image_union]
    refine union_subset (hKW.trans fun e he => he.2.1) (image_mono (hsub.trans ?_))
    rintro _ ⟨u, hu | hu, rfl⟩
    · exact h₀ u (lt_trans hu ha₀.2)
    · exact h₀ u (by rw [hu, squareNorm_diagPoint ha₀.1.le]; exact ha₀.2)
  · rw [image_union, disjoint_union_left]
    refine ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact (hKoff e he).1
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨c, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := mem_iUnion.1 he
      exact hqZ c y hy t ⟨ht.1, ht.2.trans_lt ha₀.2⟩
  · rintro e (he | he) ν heν
    · exact absurd heν ((hKoff e he).2 ν)
    obtain ⟨c, ⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 he
    refine ⟨c, y, ?_⟩
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 heν
    obtain ⟨-, heq⟩ := A.eq_root_root g _ (ν, 0)
      (by rw [squareNorm_diagPoint ht.1]; exact ht.2.trans_lt ha₀.2)
      (by simpa [squareNorm] using A.δ_pos.1) hg.symm
    obtain rfl : t = 0 := by simpa [diagPoint] using congrArg (fun u => u.2.re) heq
    rfl
  · -- slide across the copy of the root to the line of the root
    obtain ⟨g₀, hg₀⟩ := R.exists_isRootLine k c
    have hg₀mem : ∀ z, (g₀ z : E) ∈ K := fun z => by
      obtain ⟨y, rfl⟩ : ∃ y : ℝ, Circle.exp (2 * Real.pi * y) = z :=
        ⟨Complex.arg (z : ℂ) / (2 * Real.pi), by
          rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
      rw [eq_of_forall_mem_Ioc_of_periodic (g := fun z => (g₀ z : E))
        (fun y n => by rw [A.σ_torusPoint_sub_int]) hg₀ y]
      exact hKroot _
    let γ₁ : C(Circle, K) := ⟨fun z => ⟨g₀ z, hg₀mem z⟩, by fun_prop⟩
    let i : C(K, ↥(p '' (K ∪ Y) \ range fun ν => p (A.φ₀ (ν, 0)))) :=
      ⟨fun e => ⟨p e, mem_image_of_mem p (Or.inl e.2),
          fun ⟨ν, hν⟩ => (hKoff e e.2).2 ν hν.symm⟩,
        (hp.isCoveringMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hiγ : (i.comp γ₁).Nullhomotopic := (hnull c γ₁ hg₀).comp_right i
    have hρ : ∀ u : I × I,
        A.φ₀ (A.σ c.1 (torusPoint c.2 u.2 (a₀ * (1 - (u.1 : ℝ)))), diagPoint a₀) ∈ K :=
      fun u => hKroot _
    let F : C(I × I, ↥(p '' (K ∪ Y) \ range fun ν => p (A.φ₀ (ν, 0)))) :=
      ⟨fun u => i ⟨_, hρ u⟩, i.continuous.comp
      (((A.continuousOn_φ₀_torusPoint c).comp_continuous
        (f := fun u : I × I => (((u.2 : ℝ), a₀ * (1 - (u.1 : ℝ))), a₀))
        (by fun_prop) fun u => ⟨by
          rw [abs_of_nonneg (mul_nonneg ha₀.1.le (by linarith [u.1.2.2]))]
          nlinarith [u.1.2.1, ha₀.1, ha₀.2], ha₀.1.le, ha₀.2⟩).subtype_mk _)⟩
    obtain ⟨x, hx⟩ := hiγ
    refine ⟨x, ((FundamentalGroup.homotopic_of_square F (fun s => ?_)
      (fun t => ?_) fun t => ?_).symm).trans hx⟩
    · refine Subtype.ext (congrArg p ?_)
      have h := A.σ_torusPoint_sub_int c 1 (a₀ * (1 - (s : ℝ))) 1
      norm_num at h ⊢
      rw [h]
    · refine Subtype.ext (congrArg p ?_)
      show (g₀ _ : E) = _
      rw [eq_of_forall_mem_Ioc_of_periodic (g := fun z => (g₀ z : E))
        (fun y n => by rw [A.σ_torusPoint_sub_int]) hg₀ (t : ℝ)]
      simp
      rfl
    · refine Subtype.ext ?_
      rw [eq_of_forall_mem_Ioc_of_periodic (g := fun z => (γ z : M))
        (fun y n => by rw [A.σ_torusPoint_sub_int]) hγ (t : ℝ)]
      show _ = p (A.φ₀ _)
      simp

end CopyRoutes

end DiscEmbedding
