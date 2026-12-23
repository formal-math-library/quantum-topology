import Canon.Lemmas.ComplementaryLemmas.Automorphic.LinearNorm

/-!
# Sums of automorphic forms

Two norms on a `σ`-compact group `G(F_∞)` are dominated by a third one. So a sum of two functions of
moderate growth has moderate growth, although each may be bounded with a norm of its own, and a sum
of automorphic forms is an automorphic form. The space of automorphic forms, written as a span,
therefore consists of automorphic forms.

## Main results

* `ComplementaryLemmas.isAutomorphicForm_add`: a sum of automorphic forms is an automorphic form.
* `ComplementaryLemmas.mem_automorphicForms_iff`: the members of the space of automorphic forms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open AutomorphicForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] {D : LieGroup.LieAlgebraDatum 𝓜 Ginf} {Γ : Subgroup (Ginf × Gfin)}
  {A Kinf : Subgroup Ginf} {Kfin Kfin' : Subgroup Gfin} {φ ψ : Ginf × Gfin → ℂ}

/-- If the functions `f i` and the functions `g i` span finite-dimensional spaces, so do the
functions `f i + g i`. -/
theorem finiteDimensional_span_range_add {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g u : ι → V} (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)))
    (hg : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g))) (h : ∀ i, u i = f i + g i) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) := by
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range f) ⊔
    Submodule.span ℂ (Set.range g)) (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  rw [h]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)

/-- If the functions `f i` span a finite-dimensional space, so do their multiples by a scalar. -/
theorem finiteDimensional_span_range_smul {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    {f u : ι → V} {c : ℂ} (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)))
    (h : ∀ i, u i = c • f i) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) := by
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range f))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  rw [h]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

/-- A function that is finite under a subgroup is finite under each smaller subgroup. -/
theorem isKFinite_mono {G : Type*} [Group G] {K K' : Subgroup G} (h : K' ≤ K) {φ : G → ℂ}
    (hφ : IsKFinite K φ) : IsKFinite K' φ := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (k : K) (x : G) => φ (x * k))) := hφ
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
    (Set.range fun (k : K) (x : G) => φ (x * k))) (Submodule.span_mono ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k, h k.2⟩, rfl⟩

/-- A sum of automorphic forms is an automorphic form. -/
theorem isAutomorphicForm_add [SigmaCompactSpace Ginf] [IsTopologicalGroup Gfin]
    (hφ : IsAutomorphicForm D Γ A Kinf Kfin φ) (hψ : IsAutomorphicForm D Γ A Kinf Kfin' ψ) :
    IsAutomorphicForm D Γ A Kinf (Kfin ⊓ Kfin') (φ + ψ) where
  isMaximalCompact_Kinf := hφ.isMaximalCompact_Kinf
  isCompact_Kfin := hφ.isCompact_Kfin.inter_right (Subgroup.isClosed_of_isOpen _ hψ.isOpen_Kfin)
  isOpen_Kfin := hφ.isOpen_Kfin.inter hψ.isOpen_Kfin
  smoothInf y := add_mem (hφ.smoothInf y) (hψ.smoothInf y)
  smoothFin x := (hφ.smoothFin x).add (hψ.smoothFin x)
  slowlyIncreasing y := by
    have : IsTopologicalGroup Ginf := topologicalGroup_of_lieGroup 𝓜 ∞
    obtain ⟨ht₁, h₁, C₁, N₁, hC₁⟩ := hφ.slowlyIncreasing y
    obtain ⟨ht₂, h₂, C₂, N₂, hC₂⟩ := hψ.slowlyIncreasing y
    obtain ⟨ht, h, hh⟩ := exists_isNorm_ge h₁ h₂
    refine ⟨ht, h, |C₁| + |C₂|, max N₁ N₂, fun x => (norm_add_le _ _).trans ?_⟩
    obtain ⟨h3, h4, h5⟩ := hh x
    have h6 : ∀ {C t : ℝ} {N : ℕ}, 0 ≤ t → t ≤ ht x → N ≤ max N₁ N₂ →
        C * t ^ N ≤ |C| * ht x ^ max N₁ N₂ := fun {C t N} h0 h1 h2 =>
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h0 N)).trans
        (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h0 h1 N).trans (pow_le_pow_right₀ h5 h2))
          (abs_nonneg C))
    rw [add_mul]
    exact add_le_add ((hC₁ x).trans (h6 (isNorm_nonneg h₁ x) h3 (le_max_left _ _)))
      ((hC₂ x).trans (h6 (isNorm_nonneg h₂ x) h4 (le_max_right _ _)))
  invariant γ hγ g := congrArg₂ (· + ·) (hφ.invariant γ hγ g) (hψ.invariant γ hγ g)
  kFinite := finiteDimensional_span_range_add
    (isKFinite_mono (Subgroup.prod_mono le_rfl inf_le_left) hφ.kFinite)
    (isKFinite_mono (Subgroup.prod_mono le_rfl inf_le_right) hψ.kFinite) fun _ => rfl
  zFinite := finiteDimensional_span_range_add hφ.zFinite hψ.zFinite fun z => funext fun g =>
    congrArg (fun f => f.1 g.1) (map_add (UniversalEnvelopingAlgebra.lift ℝ D.deriv z.1)
      ⟨_, hφ.smoothInf g.2⟩ ⟨_, hψ.smoothInf g.2⟩)
  centralInvariant a ha g := congrArg₂ (· + ·) (hφ.centralInvariant a ha g)
    (hψ.centralInvariant a ha g)

/-- A multiple of an automorphic form is an automorphic form. -/
theorem isAutomorphicForm_smul (c : ℂ) (hφ : IsAutomorphicForm D Γ A Kinf Kfin φ) :
    IsAutomorphicForm D Γ A Kinf Kfin (c • φ) where
  isMaximalCompact_Kinf := hφ.isMaximalCompact_Kinf
  isCompact_Kfin := hφ.isCompact_Kfin
  isOpen_Kfin := hφ.isOpen_Kfin
  smoothInf y := Submodule.smul_mem _ c (hφ.smoothInf y)
  smoothFin x := (hφ.smoothFin x).comp (c • ·)
  slowlyIncreasing y := by
    obtain ⟨ht, h, C, N, hC⟩ := hφ.slowlyIncreasing y
    refine ⟨ht, h, ‖c‖ * C, N, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)
  invariant γ hγ g := congrArg (c • ·) (hφ.invariant γ hγ g)
  kFinite := finiteDimensional_span_range_smul hφ.kFinite fun _ => rfl
  zFinite := finiteDimensional_span_range_smul hφ.zFinite fun z => funext fun g =>
    congrArg (fun f => f.1 g.1) (map_smul (UniversalEnvelopingAlgebra.lift ℝ D.deriv z.1) c
      ⟨_, hφ.smoothInf g.2⟩)
  centralInvariant a ha g := congrArg (c • ·) (hφ.centralInvariant a ha g)

/-- The zero function is an automorphic form, if there is a norm at all. -/
theorem isAutomorphicForm_zero (hK : Kinf.IsMaximalCompact) (hc : IsCompact (Kfin : Set Gfin))
    (ho : IsOpen (Kfin : Set Gfin)) {ht : Ginf → ℝ} (h : IsNorm Kinf ht) :
    IsAutomorphicForm D Γ A Kinf Kfin 0 where
  isMaximalCompact_Kinf := hK
  isCompact_Kfin := hc
  isOpen_Kfin := ho
  smoothInf _ := zero_mem _
  smoothFin _ := IsLocallyConstant.const 0
  slowlyIncreasing _ := ⟨ht, h, 0, 0, fun x => by simp⟩
  invariant _ _ _ := rfl
  kFinite := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun _ => rfl))
  zFinite := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun z => funext fun g =>
      congrArg (fun f => f.1 g.1) (map_zero (UniversalEnvelopingAlgebra.lift ℝ D.deriv z.1))))
  centralInvariant _ _ _ := rfl

/-- The space of automorphic forms, defined as a span, consists of automorphic forms. -/
theorem mem_automorphicForms_iff [SigmaCompactSpace Ginf] [IsTopologicalGroup Gfin]
    (h : IsAutomorphicForm D Γ A Kinf Kfin 0) :
    φ ∈ automorphicForms D Γ A Kinf ↔ ∃ Kfin, IsAutomorphicForm D Γ A Kinf Kfin φ := by
  refine ⟨fun hφ => ?_, fun hφ => Submodule.subset_span hφ⟩
  refine Submodule.span_induction (p := fun φ _ => ∃ Kfin, IsAutomorphicForm D Γ A Kinf Kfin φ)
    (fun _ hx => hx) ⟨_, h⟩ ?_ ?_ hφ
  · rintro x y - - ⟨_, hx⟩ ⟨_, hy⟩
    exact ⟨_, isAutomorphicForm_add hx hy⟩
  · rintro c x - ⟨_, hx⟩
    exact ⟨_, isAutomorphicForm_smul c hx⟩

end ComplementaryLemmas
