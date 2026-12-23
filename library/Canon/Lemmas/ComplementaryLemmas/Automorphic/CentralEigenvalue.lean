import Canon.Lemmas.ComplementaryLemmas.Automorphic.FormSum

/-!
# Central elements of the Lie algebra on subquotients of the automorphic forms

A central element `X` of `𝔤` acts locally finitely on the automorphic forms. So a scalar by which
it acts on a subquotient is an eigenvalue of `X` on the automorphic forms themselves, and a
subquotient keeps what their invariance says about `X`.

## Main results

* `ComplementaryLemmas.subsingleton_of_isSubquotientOf`: no subquotient has a new eigenvalue.
* `ComplementaryLemmas.finiteDimensional_span_derivInf_pow`: central elements act locally finitely.
-/

open AutomorphicRepresentation
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

section

variable {ι V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

/-- Let `T` be a locally finite operator on `L` that has no eigenvector with eigenvalue `c` in `L`.
Then no nonzero subquotient of `L` has `T` acting as `c`. -/
theorem subsingleton_of_isSubquotientOf {π : ι → Module.End ℂ V} {ρ : ι → M → M}
    {L : Submodule ℂ M} (h : IsSubquotientOf π ρ L) {i : ι} {c : ℂ} (hπ : ∀ v, π i v = c • v)
    (T : L →ₗ[ℂ] M) (hT : ∀ m : L, ρ i m = T m)
    (hfin : ∀ m ∈ L, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun n => (ρ i)^[n] m)))
    (hc : ∀ m ∈ L, ρ i m = c • m → m = 0) : Subsingleton V := by
  obtain ⟨W₁, W₂, hW, e, -, hL, he⟩ := h
  have key : ∀ w : W₂, (Submodule.Quotient.mk w : W₂ ⧸ W₁.comap W₂.subtype) = 0 := fun w => by
    let U := Submodule.span ℂ (Set.range fun n => (ρ i)^[n] (w : M))
    have hit : ∀ n, (ρ i)^[n] (w : M) ∈ W₂ := fun n => by
      induction n with
      | zero => exact w.2
      | succ n ih => rw [Function.iterate_succ_apply']; exact hW i _ ih
    have hUW : U ≤ W₂ := Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact hit n)
    have hst : ∀ u : U, T ⟨u, hL (hUW u.2)⟩ - c • (u : M) ∈ U := by
      rintro ⟨u, hu⟩
      refine U.sub_mem ?_ (U.smul_mem c hu)
      have hle : U ≤ (U.comap T).map L.subtype := Submodule.span_le.2 (by
        rintro _ ⟨n, rfl⟩
        refine ⟨⟨_, hL (hit n)⟩, ?_, rfl⟩
        change T ⟨_, hL (hit n)⟩ ∈ U
        rw [← hT, ← Function.iterate_succ_apply' (ρ i) n]
        exact Submodule.subset_span ⟨n + 1, rfl⟩)
      obtain ⟨x, hx, rfl⟩ := hle hu
      exact hx
    let f : U →ₗ[ℂ] U := LinearMap.codRestrict U
      (T.comp (Submodule.inclusion (hUW.trans hL)) - c • U.subtype) fun u => hst u
    have : FiniteDimensional ℂ U := hfin w (hL w.2)
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun u hu => Subtype.ext
      (hc u (hL (hUW u.2)) (by
        rw [hT ⟨u, hL (hUW u.2)⟩]
        exact sub_eq_zero.1 (congrArg Subtype.val hu)))
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hf ⟨w, Submodule.subset_span ⟨0, rfl⟩⟩
    have h1 := he i ⟨u, hUW u.2⟩
    rw [hπ, map_smul, e.apply_symm_apply, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_sub] at h1
    rw [← h1]
    refine congrArg _ (Subtype.ext ?_)
    change (w : M) = ρ i u - c • (u : M)
    rw [hT ⟨u, hL (hUW u.2)⟩]
    exact (congrArg Subtype.val hu).symm
  refine ⟨fun v v' => e.injective ?_⟩
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e v)
  obtain ⟨w', hw'⟩ := Submodule.Quotient.mk_surjective _ (e v')
  rw [← hw, ← hw', key, key]

end

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] {Gfin : Type*}

/-- The derivation of `X ∈ 𝔤` in the archimedean variable, on the functions smooth in it. -/
def derivInf (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (X : GroupLieAlgebra 𝓜 Ginf) :
    Module.End ℂ (smoothInfFunctions 𝓜 Ginf Gfin) where
  toFun φ := ⟨fun g => (D.deriv X ⟨_, φ.2 g.2⟩).1 g.1, fun y => (D.deriv X ⟨_, φ.2 y⟩).2⟩
  map_add' φ ψ := Subtype.ext <| funext fun g =>
    congrArg (fun f => f.1 g.1) ((D.deriv X).map_add ⟨_, φ.2 g.2⟩ ⟨_, ψ.2 g.2⟩)
  map_smul' c φ := Subtype.ext <| funext fun g =>
    congrArg (fun f => f.1 g.1) ((D.deriv X).map_smul c ⟨_, φ.2 g.2⟩)

/-- The powers of `derivInf` are the powers of the derivation of `X` in the archimedean variable. -/
theorem derivInf_pow_apply (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (X : GroupLieAlgebra 𝓜 Ginf)
    (n : ℕ) (φ : smoothInfFunctions 𝓜 Ginf Gfin) (g : Ginf × Gfin) :
    ((derivInf D X ^ n) φ).1 g = ((D.deriv X ^ n) ⟨_, φ.2 g.2⟩).1 g.1 := by
  have h : ∀ y, (⟨_, ((derivInf D X ^ n) φ).2 y⟩ : smoothComplexFunctions 𝓜 Ginf) =
      (D.deriv X ^ n) ⟨_, φ.2 y⟩ := fun y => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' (D.deriv X), Module.End.mul_apply, ← ih]
      refine Subtype.ext (funext fun x => ?_)
      change ((derivInf D X ^ (n + 1)) φ).1 (x, y) = _
      rw [pow_succ', Module.End.mul_apply]
      rfl
  exact congrArg (fun f => f.1 g.1) (h g.2)

variable [Group Gfin]

/-- On functions smooth in the archimedean variable, `X ∈ 𝔤` acts by `derivInf`. -/
theorem gkAction_inl {Kinf : Subgroup Ginf} (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (X : GroupLieAlgebra 𝓜 Ginf) (φ : smoothInfFunctions 𝓜 Ginf Gfin) :
    gkAction 𝓜 Ginf Kinf D (.inl X) φ.1 = (derivInf D X φ).1 :=
  funext fun g => (D.hasDerivAt X ⟨_, φ.2 g.2⟩ g.1).deriv

/-- A central `X ∈ 𝔤` acts locally finitely on the automorphic forms. -/
theorem finiteDimensional_span_derivInf_pow [TopologicalSpace Gfin]
    (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) {Γ : Subgroup (Ginf × Gfin)} {A K : Subgroup Ginf}
    (X : GroupLieAlgebra 𝓜 Ginf)
    (hX : UniversalEnvelopingAlgebra.ι ℝ X ∈
      Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf)))
    {φ : Ginf × Gfin → ℂ} (hφ : φ ∈ automorphicForms D Γ A K) :
    ∃ h : φ ∈ smoothInfFunctions 𝓜 Ginf Gfin, FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun n : ℕ => ((derivInf D X ^ n) ⟨φ, h⟩ : Ginf × Gfin → ℂ))) := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨Kfin, hφ⟩ := hφ
    have := hφ.zFinite
    refine ⟨hφ.smoothInf, Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun
      (z : Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf)))
      (g : Ginf × Gfin) => (UniversalEnvelopingAlgebra.lift ℝ D.deriv
        (z : UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf))
          ⟨_, hφ.smoothInf g.2⟩).1 g.1)) (Submodule.span_mono ?_)⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨_, pow_mem hX n⟩, funext fun g => ?_⟩
    dsimp only
    rw [derivInf_pow_apply, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply]
  | zero =>
    refine ⟨zero_mem _, FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton 0).subset ?_)⟩
    rintro _ ⟨n, rfl⟩
    exact congrArg Subtype.val (map_zero (derivInf D X ^ n))
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨h1, h2⟩ := hφ
    obtain ⟨h3, h4⟩ := hψ
    exact ⟨add_mem h1 h3, finiteDimensional_span_range_add h2 h4 fun n =>
      congrArg Subtype.val ((derivInf D X ^ n).map_add ⟨φ, h1⟩ ⟨ψ, h3⟩)⟩
  | smul c φ _ hφ =>
    obtain ⟨h1, h2⟩ := hφ
    exact ⟨Submodule.smul_mem _ c h1, finiteDimensional_span_range_smul h2 fun n =>
      congrArg Subtype.val ((derivInf D X ^ n).map_smul c ⟨φ, h1⟩)⟩

end

end ComplementaryLemmas
