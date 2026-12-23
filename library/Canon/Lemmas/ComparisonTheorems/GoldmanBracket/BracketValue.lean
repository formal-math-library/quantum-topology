/-
The value of Goldman's bracket at an irreducible representation of a surface group.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.GoldmanForm
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Inversion
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.OrbitTangent
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceForm

/-!
# The value of Goldman's bracket

At a representation where every cocycle is a first variation each invariant function has exactly
one differential on the first cohomology, linear in the function.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_differentialMap`: the differentials of invariant functions.
* `Supplements.exists_symplecticBracketMap`: the Poisson bracket of the symplectic form.
* `ComparisonTheorems.GoldmanBracket.exists_bracketMap`: Goldman's bracket at irreducible representations.
-/

open CharacterVariety Matrix LieAlgebra.SpecialLinear groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- Where every cocycle is the first variation of exactly one tangent vector, an invariant function
has exactly one differential.  It depends linearly on the function and obeys the rule of Leibniz. -/
theorem exists_differentialMap {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hV : Function.Bijective (firstVariation ρ)) :
    ∃ d : invariantRing π →ₗ[ℂ] Module.Dual ℂ (H1 (Rep.of (adjoint.comp ρ))),
      (∀ f L, IsDifferential ρ f L ↔ L = d f) ∧
      ∀ f h, d (f * h) = f.1 ρ • d h + h.1 ρ • d f := by
  -- the projection to the classes and a section of it
  obtain ⟨q, hq, hsurj, hker⟩ :
      ∃ q : cocycles₁ (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] H1 (Rep.of (adjoint.comp ρ)),
        (∀ u, H1π _ u = q u) ∧ Function.Surjective q ∧
          ∀ u, q u = 0 → u.1 ∈ coboundaries₁ (Rep.of (adjoint.comp ρ)) :=
    ⟨(H1π (Rep.of (adjoint.comp ρ))).hom, fun _ => rfl,
      (ModuleCat.epi_iff_surjective _).1 inferInstance, fun u hu => (H1π_eq_zero_iff u).1 hu⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective q (LinearMap.range_eq_top.2 hsurj)
  let E := LinearEquiv.ofBijective (firstVariation ρ) hV
  let E' : H1 (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] Module.Dual ℂ (coordinateRing π) :=
    (tangentSpace (coordinateRing π) Set.univ ρ).subtype ∘ₗ E.symm.toLinearMap ∘ₗ s
  let i : invariantRing π →ₗ[ℂ] coordinateRing π :=
    { toFun := fun f => ⟨f.1, f.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd : ∀ f D, E' (q (firstVariation ρ D)) (i f) = D.1 (i f) := fun f D => by
    have h1 : q (firstVariation ρ (E.symm (s (q (firstVariation ρ D))) - D)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact (congrArg q (E.apply_symm_apply _)).trans (LinearMap.congr_fun hs _)
    exact sub_eq_zero.1 (apply_invariant_eq_zero (hker _ h1) f)
  refine ⟨E'.flip ∘ₗ i, fun f L => ⟨fun h => ?_, ?_⟩, fun f h => LinearMap.ext fun a => ?_⟩
  · refine LinearMap.ext fun a => ?_
    obtain ⟨u, rfl⟩ := hsurj a
    obtain ⟨D, rfl⟩ := hV.2 u
    exact ((congrArg L (hq _)).symm.trans (h D)).trans (hd f D).symm
  · rintro rfl D
    rw [hq]
    exact hd f D
  · exact (E.symm (s a)).2.1 ⟨f.1, f.2.1⟩ ⟨h.1, h.2.1⟩

/-- For a nondegenerate form every functional is the product with exactly one vector. -/
theorem existsUnique_hamiltonian {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {Ω : LinearMap.BilinForm ℂ W} (hnd : Ω.Nondegenerate) (L : Module.Dual ℂ W) :
    ∃! H, ∀ y, Ω H y = L y :=
  ⟨(Ω.toDual hnd).symm L, LinearMap.BilinForm.apply_toDual_symm_apply L, fun _ hH =>
    ((LinearEquiv.symm_apply_eq _).2 (LinearMap.ext fun y => (hH y).symm)).symm⟩

/-- For functions with differentials in the dual of a symplectic space the Poisson bracket is a
bilinear map, and it is a derivation in both arguments if the differential obeys the rule of
Leibniz. -/
theorem exists_poissonMap {A W : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {Ω : LinearMap.BilinForm ℂ W} (halt : Ω.IsAlt) (hnd : Ω.Nondegenerate)
    (d : A →ₗ[ℂ] Module.Dual ℂ W) (ε : A → ℂ) (hd : ∀ f h, d (f * h) = ε f • d h + ε h • d f) :
    ∃ D : A →ₗ[ℂ] A →ₗ[ℂ] ℂ, (∀ f h b, Ω.IsPoissonBracket (d f) (d h) b ↔ b = D f h) ∧
      (∀ a b h, D (a * b) h = ε a * D b h + ε b * D a h) ∧
      (∀ a b h, D a (b * h) = ε b * D a h + ε h * D a b) ∧
      ∀ f h X, (∀ Y, Ω X Y = d h Y) → D f h = d f X := by
  let J := (Ω.toDual hnd).symm
  have hJ : ∀ L y, Ω (J L) y = L y := LinearMap.BilinForm.apply_toDual_symm_apply
  have huniq : ∀ h X, (∀ Y, Ω X Y = d h Y) → J (d h) = X := fun h X hX =>
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.ext fun Y => (hX Y).symm)
  refine ⟨d.compl₂ (J.toLinearMap ∘ₗ d), fun f h b => ⟨?_, ?_⟩, fun a b h => ?_, fun a b h => ?_,
    fun f h X hX => congrArg (d f) (huniq h X hX)⟩
  · rintro ⟨-, -, X, hX, rfl⟩
    exact (congrArg (d f) (huniq h X hX)).symm
  · rintro rfl
    exact ⟨halt, hnd, J (d h), hJ _, rfl⟩
  · show d (a * b) (J (d h)) = ε a * d b (J (d h)) + ε b * d a (J (d h))
    rw [hd]
    rfl
  · show d a (J (d (b * h))) = ε b * d a (J (d h)) + ε h * d a (J (d b))
    rw [hd, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- **The symplectic form and the Hamiltonian vectors.**  Let every cocycle of the representation
`ρ` be the first variation of exactly one tangent vector.  Then exactly one form on the first
cohomology is Goldman's for `c tr (X Y)`, it is nondegenerate, and every invariant function has
exactly one differential and one Hamiltonian vector. -/
theorem exists_isGoldmanForm_isDifferential (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {c : ℂ} (hc : c ≠ 0)
    {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
    (hV : Function.Bijective (firstVariation ρ)) :
    ∃ Ω, (∀ Ω', IsGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
        (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω' ↔ Ω' = Ω) ∧ Ω.Nondegenerate ∧
      ∀ f, ∃ L, (∀ L', IsDifferential ρ f L' ↔ L' = L) ∧ ∃! H, ∀ y, Ω H y = L y := by
  obtain ⟨d, hd, -⟩ := exists_differentialMap hV
  obtain ⟨hfin, Ω, hΩ, -, hnd, -⟩ := exists_isGoldmanForm o (x := x) hS hg (adjoint.comp ρ)
    (fun γ => smul_traceForm_adjoint c (ρ γ))
    (fun X Y => by rw [smul_traceForm_apply, smul_traceForm_apply, trace_mul_comm])
    (nondegenerate_smul_traceForm hc)
  exact ⟨Ω, hΩ, hnd, fun f => ⟨d f, hd f, existsUnique_hamiltonian hnd (d f)⟩⟩

/-- **The value of the symplectic bracket.**  Let every cocycle of the representation `ρ` be the
first variation of exactly one tangent vector.  Then the Poisson bracket for Goldman's form of the
differentials at `ρ` of two invariant functions has exactly one value, which is a derivation in
both, and for two trace functions it is Goldman's sum over the crossings. -/
theorem _root_.Supplements.exists_symplecticBracketMap [T2Space S] [PathConnectedSpace S]
    [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {c : ℂ} (hc : c ≠ 0)
    {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
    (hV : Function.Bijective (firstVariation ρ)) :
    ∃ D : invariantRing (FundamentalGroup S x) →ₗ[ℂ] invariantRing (FundamentalGroup S x) →ₗ[ℂ] ℂ,
      (∀ f h b, (∃ Ω df dh, IsGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
            (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω ∧
          IsDifferential ρ f df ∧ IsDifferential ρ h dh ∧ Ω.IsPoissonBracket df dh b) ↔
        b = D f h) ∧
      (∀ a b d, D (a * b) d = a.1 ρ * D b d + b.1 ρ * D a d) ∧
      (∀ a b d, D a (b * d) = b.1 ρ * D a d + d.1 ρ * D a b) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, Goldman.MeetsInGeneralPosition α β →
        ∀ γα γβ : FundamentalGroup S x,
          FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ →
          ∀ e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x,
            (∀ st, FundamentalGroup.RepresentsLoop (e st)
              (Goldman.productLoop α β st.1.1 st.1.2 st.2)) →
            ∀ a b : invariantRing (FundamentalGroup S x),
              (∀ σ, a.1 σ = (σ γα).1.trace) → (∀ σ, b.1 σ = (σ γβ).1.trace) →
              D a b = c⁻¹ * ∑ᶠ st, (Goldman.intersectionSign o α β st.1.1 st.1.2 : ℂ) *
                ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γβ).1.trace)) := by
  obtain ⟨d, hd, hdm⟩ := exists_differentialMap hV
  obtain ⟨hfin, Ω, hΩ, halt, hnd, hval⟩ := exists_isGoldmanForm o (x := x) hS hg (adjoint.comp ρ)
    (fun γ => smul_traceForm_adjoint c (ρ γ))
    (fun X Y => by rw [smul_traceForm_apply, smul_traceForm_apply, trace_mul_comm])
    (nondegenerate_smul_traceForm hc)
  obtain ⟨D, hD, hl, hr, hX⟩ := exists_poissonMap halt hnd d (fun f => f.1 ρ) hdm
  refine ⟨D, fun f h b => (Iff.trans ⟨?_, ?_⟩ (hD f h b)), hl, hr,
    fun α β hαβ γα γβ hα hβ e he a b ha hb => ?_⟩
  · rintro ⟨Ω', df, dh, h1, h2, h3, h4⟩
    rwa [(hΩ Ω').1 h1, (hd f df).1 h2, (hd h dh).1 h3] at h4
  · exact fun h1 => ⟨Ω, d f, d h, (hΩ Ω).2 rfl, (hd f _).2 rfl, (hd h _).2 rfl, h1⟩
  · obtain ⟨w, hdual, hcross⟩ := exists_traceHamiltonian_cocycle o hS hg ρ hc γβ
    have hdt : ∀ (f : invariantRing (FundamentalGroup S x)) (γ : FundamentalGroup S x),
        (∀ σ, f.1 σ = (σ γ).1.trace) → ∀ v : cocycles₁ (Rep.of (adjoint.comp ρ)),
          d f (H1π _ v) = ((v γ).1 * (ρ γ).1).trace := fun f γ hf v => by
      obtain ⟨D', rfl⟩ := hV.2 v
      exact ((hd f _).2 rfl D').trans (apply_trace D' (f := ⟨f.1, f.2.1⟩) hf)
    have hw : ∀ Y, Ω (H1π _ w) Y = d b Y := fun Y => H1_induction_on Y fun v => by
      obtain ⟨z, hz⟩ := Goldman.exists_isFundamentalGroupCycle o (x := x) hS
      exact (hval z hz w v).trans ((hdual z hz v).trans (hdt b γβ hb v).symm)
    rw [hX a b _ hw, hdt a γα ha w]
    exact hcross α β hαβ γα hα hβ e he

/-- **The value of Goldman's bracket.**  Let every cocycle of the irreducible representation `ρ` be
the first variation of exactly one tangent vector.  Then Goldman's bracket of two invariant
functions has exactly one value at `ρ`, which is a derivation in both, and for two trace functions
it is Goldman's sum over the crossings. -/
theorem exists_bracketMap [T2Space S] [PathConnectedSpace S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    {c : ℂ} (hc : c ≠ 0) {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : Goldman.IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ))
    (hV : Function.Bijective (firstVariation ρ)) :
    ∃ D : invariantRing (FundamentalGroup S x) →ₗ[ℂ] invariantRing (FundamentalGroup S x) →ₗ[ℂ] ℂ,
      (∀ f h b, IsBracketAt o x c ρ f h b ↔ b = D f h) ∧
      (∀ a b d, D (a * b) d = a.1 ρ * D b d + b.1 ρ * D a d) ∧
      (∀ a b d, D a (b * d) = b.1 ρ * D a d + d.1 ρ * D a b) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, Goldman.MeetsInGeneralPosition α β →
        ∀ γα γβ : FundamentalGroup S x,
          FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ →
          ∀ e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x,
            (∀ st, FundamentalGroup.RepresentsLoop (e st)
              (Goldman.productLoop α β st.1.1 st.1.2 st.2)) →
            ∀ a b : invariantRing (FundamentalGroup S x),
              (∀ σ, a.1 σ = (σ γα).1.trace) → (∀ σ, b.1 σ = (σ γβ).1.trace) →
              D a b = c⁻¹ * ∑ᶠ st, (Goldman.intersectionSign o α β st.1.1 st.1.2 : ℂ) *
                ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γβ).1.trace)) := by
  obtain ⟨D, hD, h⟩ := Supplements.exists_symplecticBracketMap o hS hg hc hV
  exact ⟨D, fun f k b => (and_iff_right hρ).trans (hD f k b), h⟩

end ComparisonTheorems.GoldmanBracket
