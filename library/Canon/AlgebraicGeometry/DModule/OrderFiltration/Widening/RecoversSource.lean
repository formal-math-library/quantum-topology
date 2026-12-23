import Canon.AlgebraicGeometry.DModule.OrderFiltration.Sanity

noncomputable section
universe u
open Polynomial
namespace Algebra
namespace DiffOpRing

/-- Simpson's coherence condition, recovered where `O_X` is noetherian (his standing setting: `X`
of finite type over a noetherian `S`, hence `A` noetherian): `E`
is a `Λ`-module iff it is a finitely presented, that is coherent, `O_X`-module through `ι`. The
hypothesis `IsNoetherianRing A` is the source's standing one, not a clause of the definition;
where it fails, the Lean definition asks only for finite generation over `O_X`, which can be
weaker than coherence there (`isLambdaModule_not_finitePresentation_mvPolynomial`), and, as we read the
source, it is not concerned with that case.
See more: Simpson, *Moduli of representations of the fundamental group I*.
Catalogue: rt-def-lambda-module. -/
theorem isLambdaModule_iff_finitePresentation {R A Λ : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Ring Λ] [Algebra R Λ] [IsNoetherianRing A] (L : DiffOpRing R A Λ)
    (E : Type*) [AddCommGroup E] [Module Λ E] :
    L.IsLambdaModule E ↔
      @Module.FinitePresentation A E _ _ (Module.compHom E L.ι.toRingHom) := by
  let _ : Module A E := Module.compHom E L.ι.toRingHom
  rw [Module.finitePresentation_iff_finite, Module.finite_def]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, Submodule.eq_top_iff'.2 fun x => ?_⟩
    have hle : AddSubgroup.closure {z | ∃ (a : A) (y : E), y ∈ s ∧ z = L.ι a • y} ≤
        (Submodule.span A (s : Set E)).toAddSubgroup := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, y, hy, rfl⟩
      exact Submodule.smul_mem _ a (Submodule.subset_span hy)
    exact hle (hs.ge (AddSubgroup.mem_top x))
  · rintro ⟨s, hs⟩
    refine ⟨s, (AddSubgroup.eq_top_iff' _).2 fun x => ?_⟩
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 (hs.ge (Submodule.mem_top (x := x)))
    exact AddSubgroup.sum_mem _ fun y hy => AddSubgroup.subset_closure ⟨f y, y, hy, rfl⟩

/-- Probe outside Simpson's noetherian setting: over the non-noetherian `A = ℚ[X_0, X_1, …]`, with
`Λ = O_X`, the module `E = A ⧸ (X_0, X_1, …)` is a `Λ`-module in the sense of `IsLambdaModule`
(generated over `O_X` by `1`) but is not finitely presented over `O_X`, hence not coherent: off
the source's regime the Lean notion is wider than coherence.
See more: Simpson, *Moduli of representations of the fundamental group I*, §2, unnumbered
(⸢Lambda-modules⸣).
Catalogue: rt-def-lambda-module. -/
theorem isLambdaModule_not_finitePresentation_mvPolynomial :
    (self ℚ (MvPolynomial ℕ ℚ)).IsLambdaModule
        (MvPolynomial ℕ ℚ ⧸ Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) ∧
      ¬ @Module.FinitePresentation (MvPolynomial ℕ ℚ)
        (MvPolynomial ℕ ℚ ⧸ Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) _ _
        (Module.compHom _ (self ℚ (MvPolynomial ℕ ℚ)).ι.toRingHom) := by
  set I := Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)) with hIdef
  refine ⟨⟨{1}, (AddSubgroup.eq_top_iff' _).2 fun x => AddSubgroup.subset_closure ?_⟩, fun h => ?_⟩
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨p, 1, Finset.mem_singleton_self _, ?_⟩
    simp only [self, AlgHom.id_apply]
    exact congrArg (Ideal.Quotient.mk I) (mul_one p).symm
  · have h' : Module.FinitePresentation (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ ⧸ I) := h
    have hfg := Module.FinitePresentation.fg_ker (Submodule.mkQ I) (Submodule.mkQ_surjective I)
    rw [Submodule.ker_mkQ] at hfg
    obtain ⟨S, hS⟩ := hfg
    let N := S.sup (fun s => s.vars.sup fun i => i) + 1
    let ψ : MvPolynomial ℕ ℚ →+* ℚ :=
      (MvPolynomial.aeval fun i => if i = N then (1 : ℚ) else 0).toRingHom
    have hc : I ≤ RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial ℕ ℚ →+* ℚ) := by
      rw [hIdef, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp
    have hI : I ≤ RingHom.ker ψ := by
      rw [← hS, Submodule.span_le]
      intro s hs
      have hsI : s ∈ I := hS ▸ Submodule.subset_span hs
      rw [SetLike.mem_coe, RingHom.mem_ker, ← RingHom.mem_ker.1 (hc hsI)]
      refine MvPolynomial.hom_congr_vars (RingHom.ext fun r => by simp [ψ]) (fun i hi _ => ?_) rfl
      have hiN : i ≠ N := fun hiN => by
        have h1 : i ≤ s.vars.sup fun i => i := Finset.le_sup (f := fun i => i) hi
        have h2 : (s.vars.sup fun i => i) ≤ S.sup (fun s => s.vars.sup fun i => i) :=
          Finset.le_sup (f := fun s => s.vars.sup fun i => i) hs
        omega
      simp [ψ, hiN]
    have hN := hI (Ideal.subset_span ⟨N, rfl⟩)
    rw [RingHom.mem_ker] at hN
    simp [ψ] at hN

end DiffOpRing
end Algebra
end

noncomputable section
universe u
open Polynomial
namespace Module
section TwistAnchor
variable (k A L : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup L] [Module A L]
  [Module k L] [IsScalarTower k A L] [FaithfulSMul A L]

/-- The bracket `atiyahAlgebraTwistBracket` makes `D_{≤1}(L^{⊗c})` a Lie algebra, as the source
says: it is alternating, `[ξ, ξ] = 0`, and satisfies the Jacobi
identity in the form `[ξ, [η, ζ]] = [[ξ, η], ζ] + [η, [ξ, ζ]]`, for every faithful `L` and every
twist `c`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwistBracket_self_and_jacobi (c : k) (u v w : AtiyahAlgebraTwist k A L c) :
    atiyahAlgebraTwistBracket k A L c u u = 0 ∧
      atiyahAlgebraTwistBracket k A L c u (atiyahAlgebraTwistBracket k A L c v w) =
        atiyahAlgebraTwistBracket k A L c (atiyahAlgebraTwistBracket k A L c u v) w +
          atiyahAlgebraTwistBracket k A L c v (atiyahAlgebraTwistBracket k A L c u w) := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  induction w using Submodule.Quotient.induction_on with | _ w => ?_
  simp only [atiyahAlgebraTwistBracket_mk]
  refine ⟨?_, ?_⟩
  · rw [← Submodule.Quotient.mk_zero]
    congr 1
    exact Prod.ext (sub_self _) (Subtype.ext (sub_self _))
  · rw [← Submodule.Quotient.mk_add]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [Prod.fst_add, map_sub, atiyahAlgebraAnchor_lie]
      abel
    · simp only [Prod.snd_add, Submodule.coe_add]
      noncomm_ring

/-- The bracket and the anchor satisfy, in the print's Lie algebroid `D_{≤1}(L^{⊗c})`, the
Leibniz rule `[ξ, f η] = f [ξ, η] + σ_ξ(f) η` over the twisted anchor `σ`
(`atiyahAlgebraTwistAnchor`), for every faithful `L`, every twist `c` and every `f ∈ O_X`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwistBracket_smul_right (c : k) (u v : AtiyahAlgebraTwist k A L c) (f : A) :
    atiyahAlgebraTwistBracket k A L c u (f • v) =
      f • atiyahAlgebraTwistBracket k A L c u v + atiyahAlgebraTwistAnchor k A L c u f • v := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  rw [← Submodule.Quotient.mk_smul, atiyahAlgebraTwistBracket_mk, atiyahAlgebraTwistBracket_mk,
    atiyahAlgebraTwistAnchor_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add]
  congr 1
  refine Prod.ext ?_ (Subtype.ext (LinearMap.ext fun x => ?_))
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, map_smul, Derivation.smul_apply,
      Derivation.leibniz, smul_eq_mul]
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, Submodule.coe_add, SetLike.val_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      atiyahAlgebraAnchor_spec]
    module

/-- The Lie algebroid relation `f · ξ = f ξ` that `DiffOpTwist` adds to the unit relation is
forced by the source at `c = 1`: there `D(L^{⊗1})` is to be `D(L)` itself, and the map from the
tensor algebra on `D_{≤1}(L^{⊗1})` into `End_k(L)` that is the inclusion `D_{≤1}(L) ⊆ D(L)` on
the generators (the class of `(a, P)` going to `a + P`) factors through `DiffOpTwist k A L 1`:
the relation holds in `D(L)`, so a quotient of the enveloping algebra that is `D(L)` through that
map, as the source says its quotient is, satisfies it (this
last step is argued informally and is not proved here).
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_diffOpTwist_one_factor
    (ψ : TensorAlgebra k (AtiyahAlgebraTwist k A L 1) →ₐ[k] Module.End k L)
    (hψ : ∀ (a : A) (P : atiyahAlgebra k A L),
      ψ (TensorAlgebra.ι k (Submodule.Quotient.mk (a, P))) = a • 1 + (P : Module.End k L)) :
    ∃ ρ : DiffOpTwist k A L 1 →ₐ[k] Module.End k L, ρ.comp (RingQuot.mkAlgHom k _) = ψ := by
  refine ⟨diffOpTwistOneAlgHom k A L, TensorAlgebra.hom_ext (LinearMap.ext fun u => ?_)⟩
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply]
  rw [diffOpTwistOneAlgHom_ι, diffOpTwistOneLin_mk, hψ]

end TwistAnchor
end Module
end

noncomputable section
universe u
open Polynomial
namespace Module

section TrivialBundle

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- On the trivial line bundle `L = O_X`, for every commutative `k`-algebra `A` (no smoothness
assumed), the anchor `atiyahAlgebraAnchor` recovers the source's extension
`0 → O_X → D_{≤1} → Θ_X → 0`: `O_X → D_{≤1}(O_X)` is injective with image the kernel of the
anchor, and the anchor is onto `Θ_X = Der_k(O_X)`. This agrees with the source where `L` is a
line bundle, but is shown here for the trivial one only (passing to an arbitrary line bundle via
its local form is not proved here); where `L` is only faithful the kernel can exceed `O_X`
(`exists_mem_ker_atiyahAlgebraAnchor_prod`), and the source does not treat that case.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraAnchor_exact_self :
    Function.Injective (atiyahUnit k A A) ∧
      LinearMap.ker (atiyahAlgebraAnchor k A A) = LinearMap.range (atiyahUnit k A A) ∧
        Function.Surjective (atiyahAlgebraAnchor k A A) := by
  refine ⟨fun b b' h => ?_, ?_, fun D => ?_⟩
  · have := congrArg (fun P : atiyahAlgebra k A A => (P : Module.End k A) 1) h
    simpa [atiyahUnit] using this
  · ext P
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hP
      refine ⟨(P : Module.End k A) 1, Subtype.ext (LinearMap.ext fun x => ?_)⟩
      have h := atiyahAlgebraAnchor_spec k A A P x 1
      rw [hP, Derivation.zero_apply, zero_smul, add_zero, smul_eq_mul, smul_eq_mul,
        mul_one] at h
      simp [atiyahUnit, h, mul_comm]
    · rintro ⟨b, rfl⟩
      exact Derivation.ext fun a => (atiyahAlgebraAnchor_eq k A A fun x => by
        simp [atiyahUnit, smul_eq_mul, mul_left_comm]).trans (Derivation.zero_apply a).symm
  · refine ⟨⟨(D : A →ₗ[k] A), fun a => ⟨D a, fun x => ?_⟩⟩, Derivation.ext fun a => ?_⟩
    · simp only [Derivation.coeFn_coe, smul_eq_mul, Derivation.leibniz]
      ring
    · exact atiyahAlgebraAnchor_eq k A A fun x => by
        simp only [Derivation.coeFn_coe, smul_eq_mul, Derivation.leibniz]
        ring

/-- On the trivial line bundle `L = O_X` and for every twist `c ∈ k`, not necessarily integral,
`atiyahAlgebraTwistAnchor` recovers the source's extension
`0 → O_X → D_{≤1}(L^{⊗c}) → Θ_X → 0`: `O_X → D_{≤1}(L^{⊗c})`, `a ↦` the class of `(a, 0)`, is
injective with image the kernel of the twisted anchor, and the twisted anchor is onto
`Θ_X = Der_k(O_X)`. This agrees with the source where `L` is a line bundle, but is shown here for
the trivial one only; where `L` is only faithful the kernel can exceed `O_X`, and the source does
not treat that case.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwistAnchor_exact_self (c : k) :
    (∀ a : A, (Submodule.Quotient.mk (a, 0) : AtiyahAlgebraTwist k A A c) = 0 → a = 0) ∧
      (∀ u : AtiyahAlgebraTwist k A A c, atiyahAlgebraTwistAnchor k A A c u = 0 ↔
        ∃ a : A, u = Submodule.Quotient.mk (a, 0)) ∧
        Function.Surjective (atiyahAlgebraTwistAnchor k A A c) := by
  obtain ⟨hinj, hker, hsurj⟩ := atiyahAlgebraAnchor_exact_self k A
  refine ⟨fun a h => ?_, fun u => ?_, fun D => ?_⟩
  · obtain ⟨b, hb, hP⟩ := (mem_atiyahAlgebraTwist_rel_iff k A A c a 0).1 h
    have hb0 : b = 0 := hinj ((neg_eq_zero (a := atiyahUnit k A A b)).1 hP |>.trans
      (map_zero (atiyahUnit k A A)).symm)
    rw [← hb, hb0, smul_zero]
  · induction u using Submodule.Quotient.induction_on with | _ u => ?_
    obtain ⟨a, P⟩ := u
    rw [atiyahAlgebraTwistAnchor_mk]
    constructor
    · intro h
      obtain ⟨b, rfl⟩ : P ∈ LinearMap.range (atiyahUnit k A A) := hker ▸ h
      refine ⟨a + c • b, (Submodule.Quotient.eq _).2 (LinearMap.mem_range.2 ⟨-b, ?_⟩)⟩
      refine Prod.ext ?_ ?_
      · show c • -b = a - (a + c • b)
        rw [smul_neg]
        abel
      · show -atiyahUnit k A A (-b) = atiyahUnit k A A b - 0
        rw [map_neg]
        exact (neg_neg (atiyahUnit k A A b)).trans (sub_zero (atiyahUnit k A A b)).symm
    · rintro ⟨a', h⟩
      have := congrArg (atiyahAlgebraTwistAnchor k A A c) h
      rwa [atiyahAlgebraTwistAnchor_mk, atiyahAlgebraTwistAnchor_mk, map_zero] at this
  · obtain ⟨P, hP⟩ := hsurj D
    exact ⟨Submodule.Quotient.mk (0, P), hP⟩

end TrivialBundle

/-- Probe outside the print's regime: for the faithful `O_X`-module `L = O_X²` on the point
(`k = A = ℚ`), which is no line bundle, the swap of the two factors lies in the kernel of the
anchor `atiyahAlgebraAnchor` but is not multiplication by a function: the kernel exceeds `O_X`,
and our reading of the print's extension `0 → O_X → D_{≤1}(L) → Θ_X → 0` fails there in Lean.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_mem_ker_atiyahAlgebraAnchor_prod :
    ∃ P ∈ LinearMap.ker (atiyahAlgebraAnchor ℚ ℚ (ℚ × ℚ)),
      P ∉ LinearMap.range (atiyahUnit ℚ ℚ (ℚ × ℚ)) := by
  refine ⟨⟨(LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap, fun a => ⟨0, fun x => ?_⟩⟩, ?_, ?_⟩
  · simp
  · rw [LinearMap.mem_ker]
    exact Derivation.ext fun a => (atiyahAlgebraAnchor_eq ℚ ℚ (ℚ × ℚ) fun x => by
      simp).trans (Derivation.zero_apply a).symm
  · rintro ⟨b, hb⟩
    have := congrArg (fun P : atiyahAlgebra ℚ ℚ (ℚ × ℚ) => (P : Module.End ℚ (ℚ × ℚ)) (1, 0)) hb
    simp [atiyahUnit] at this

/-- Probe outside the print's regime, for the twisted anchor `atiyahAlgebraTwistAnchor` at the
non-integral twist `c = 1/2`: for the faithful `O_X`-module `L = O_X²` on the point (`k = A = ℚ`),
which is no line bundle, the class of `(0, swap)` lies in the kernel of the twisted anchor but is
not the class of any `(a, 0)`, `a ∈ O_X`: our reading of the print's extension
`0 → O_X → D_{≤1}(L^{⊗c}) → Θ_X → 0` fails there in Lean.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_atiyahAlgebraTwistAnchor_eq_zero_prod :
    ∃ u : AtiyahAlgebraTwist ℚ ℚ (ℚ × ℚ) (1 / 2),
      atiyahAlgebraTwistAnchor ℚ ℚ (ℚ × ℚ) (1 / 2) u = 0 ∧
        ∀ a : ℚ, u ≠ Submodule.Quotient.mk (a, 0) := by
  obtain ⟨P, hP, hPr⟩ := exists_mem_ker_atiyahAlgebraAnchor_prod
  refine ⟨Submodule.Quotient.mk (0, P), hP, fun a h => hPr ?_⟩
  obtain ⟨b, hb⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.eq _).1 h)
  refine ⟨-b, ?_⟩
  rw [map_neg]
  exact (congrArg Prod.snd hb).trans (sub_zero P)

end Module
end

noncomputable section
universe u
open Polynomial
namespace AlgebraicGeometry.IndAffine

/-- For a directed presentation (an ind-scheme, as in the source), `diffOpOrderLE` recovers the
source's direct limit
`lim→_{Y' ⊇ Y_i} Diff(O_{Y'}, O_{Y_i})` at order `≤ n` (the source's filtration `D^i_X`): an
operator lies in it iff it has order `≤ n` along `R → R/J_i` and kills some `J_j ⊆ J_i`, that is
(informally), factors through `O_{Y_j}` for some `Y_j ⊇ Y_i`. This agrees with the source where
`J` is directed; where it is not, the supremum over `j` may also contain sums of operators
killing different `J_j`, and the source has no such presentation.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.11.
Catalogue: rt-con-ring-differential-operators. -/
theorem mem_diffOpOrderLE_iff_of_directed {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (J : ι → Ideal R) (hJ : Directed (· ≥ ·) J) (i : ι) (n : ℕ) (P : R →ₗ[k] R ⧸ J i) :
    P ∈ diffOpOrderLE k J i n ↔ P ∈ Algebra.diffOpOrderLT (Ideal.Quotient.mkₐ k (J i)) (n + 1) ∧
      ∃ j, J j ≤ J i ∧ ∀ a ∈ J j, P a = 0 := by
  have : Nonempty ι := ⟨i⟩
  rw [diffOpOrderLE, Submodule.mem_inf, Submodule.mem_iSup_of_directed]
  · refine and_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
    obtain ⟨j', hj'j, hj'i⟩ := hJ j i
    exact ⟨j', hj'i, fun a ha => hj a (hj'j ha)⟩
  · intro j₁ j₂
    obtain ⟨j₃, h1, h2⟩ := hJ j₁ j₂
    exact ⟨j₃, fun P hP a ha => hP a (h1 ha), fun P hP a ha => hP a (h2 ha)⟩

/-- The continuous operators `globalDiffOp k J` are related to the source's `Γ(X, D_X)`
(`diffOpGlobalSections k J`) by `globalDiffOpToGlobalSections`: for a directed presentation an
operator goes to the zero section iff it lies in `globalDiffOpKer k J`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.11.
Catalogue: rt-con-ring-differential-operators. -/
theorem globalDiffOpToGlobalSections_eq_zero_iff {k R ι : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (J : ι → Ideal R) (hJ : Directed (· ≥ ·) J) (P : globalDiffOp k J) :
    globalDiffOpToGlobalSections k J hJ P = 0 ↔ P ∈ globalDiffOpKer k J := by
  rw [mem_globalDiffOpKer_iff]
  constructor
  · intro h a
    refine (Submodule.mem_iInf _).2 fun i => ?_
    have := LinearMap.congr_fun (congrFun (congrArg Subtype.val h) i) a
    simpa [globalDiffOpToGlobalSections, Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h
    refine Subtype.ext (funext fun i => LinearMap.ext fun a => ?_)
    have := (Submodule.mem_iInf _).1 (h a) i
    simpa [globalDiffOpToGlobalSections, Ideal.Quotient.eq_zero_iff_mem] using this

end AlgebraicGeometry.IndAffine
end
