/-
The invariant part of the relative cup form of a finite cover.
-/
import Canon.Lemmas.CassonGordon.Twisted.EigenRealification

/-!
# The signature of the invariant part of a finite cover

Pull-back along a finite cover of a cocycle maps the real relative cohomology of the base onto
the invariant classes upstairs, multiplying the cup form on the sum of the lifts of a chain by
the order of the group.

## Main results

* `Knot.CassonGordon.IsCocycleCover.signatureOn_invariantPart`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.CassonGordon

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type} [AddCommGroup G]
  [Fintype G] {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The sum of the lifts projects to the multiple by the order. -/
theorem IsCocycleCover.push_proj_liftChain (hp : IsCocycleCover a p b) {n : ℕ}
    (z : singularChain X n) :
    singularChainPush n p (hp.liftChain n z) = (Fintype.card G : ℤ) • z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, smul_add]
  | single σ j =>
    simp only [hp.liftChain_single, map_zsmul, map_sum, singularChainPush_single,
      (hp.liftSimplex_spec σ _).1, Finset.sum_const, Finset.card_univ, ← natCast_zsmul,
      Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm j]

variable [MulAction (Multiplicative G) E] [ContinuousConstSMul (Multiplicative G) E]

/-- **The invariant classes are those pulled back from the base**, and their form has the
signature of the base. -/
theorem IsCocycleCover.signatureOn_invariantPart (hp : IsCocycleCover a p b)
    (hpt : ∀ (g : Multiplicative G) (e : E), p (g • e) = p e)
    (hbt : ∀ (g : Multiplicative G) (e : E), b (g • e) = Multiplicative.toAdd g + b e)
    (χc : Multiplicative G →* Circle) {S : Set X}
    (hS : ∀ g : Multiplicative G, Set.MapsTo (g • ·) (p ⁻¹' S) (p ⁻¹' S))
    {z : singularChain X 4} [FiniteDimensional ℝ (relativeCohomology ℝ E ℝ (p ⁻¹' S) 2)]
    [FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S 2)]
    {P : LinearMap.BilinForm ℝ (relativeCohomology ℝ E ℝ (p ⁻¹' S) 2)}
    (hPv : ∀ φ : relativeCocycles ℝ E ℝ (p ⁻¹' S) 2,
      P (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) (hp.liftChain 4 z))
    {B : LinearMap.BilinForm ℝ (relativeCohomology ℝ X ℝ S 2)}
    (hBv : ∀ φ : relativeCocycles ℝ X ℝ S 2,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) z) :
    P.signatureOn (LinearMap.BilinForm.eigenPart χc
        (relativeRep (Multiplicative G) E (p ⁻¹' S) hS 2) 0) = B.signatureOn ⊤ := by
  classical
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let σr := relativeRep (Multiplicative G) E (p ⁻¹' S) hS 2
  let r : relativeCohomology ℝ X ℝ S 2 →ₗ[ℝ] relativeCohomology ℝ E ℝ (p ⁻¹' S) 2 :=
    relativeCohomology.map ℝ ℝ 2 p (fun _ h => h)
  have he : ∀ x, σr.asAlgebraHom (MonoidAlgebra.eigenIdempotent χc 0) x =
      n⁻¹ • ∑ g : Multiplicative G, σr g x := fun x => by
    rw [MonoidAlgebra.eigenIdempotent, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Representation.asAlgebraHom_single, MonoidAlgebra.eigenMultiplicity_zero,
      Fintype.card_multiplicative]
    simp [hn]
  -- translates of a pulled back class
  have hinv : ∀ (g : Multiplicative G) y, σr g (r y) = r y := fun g y => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (relativeRep_mk hS g _).trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
    funext τ
    exact congrArg φ.1 (ext_toMap fun t => hpt g⁻¹ _)
  have hrange : LinearMap.range r = LinearMap.BilinForm.eigenPart χc σr 0 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨r y, (he _).trans ?_⟩
      rw [Finset.sum_congr rfl fun g _ => hinv g y, Finset.sum_const, Finset.card_univ,
        Fintype.card_multiplicative, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← hn,
        inv_mul_cancel₀ hn0.ne', one_smul]
    · rintro _ ⟨x, rfl⟩
      obtain ⟨Ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [he]
      refine Submodule.smul_mem _ _ ?_
      set lo : singularCochain X ℝ 2 := fun s => ∑ g : G, Ψ.1 (hp.liftSimplex s g) with hlo
      have hpull : singularCochainMap ℝ ℝ 2 p lo = ∑ g : Multiplicative G,
          singularCochainMap ℝ ℝ 2 ((Homeomorph.smul g⁻¹ : E ≃ₜ E) : C(E, E)) Ψ.1 := by
        funext τ
        rw [Finset.sum_apply]
        show lo (singularSimplexMap 2 p τ) = _
        set s := singularSimplexMap 2 p τ with hs
        set h := b (toMap τ (stdSimplex.vertex 0))
        have hτ : hp.liftSimplex s h = τ := ((hp.lift 2 s h).choose_spec.2 τ ⟨rfl, rfl⟩).symm
        refine Fintype.sum_equiv ((Equiv.subLeft h).trans Multiplicative.ofAdd) _ _ fun g => ?_
        show Ψ.1 (hp.liftSimplex s g) = Ψ.1 (singularSimplexMap 2 _ τ)
        conv_rhs => rw [← hτ, Equiv.trans_apply, Equiv.subLeft_apply]
        rw [hp.translate_liftSimplex
          (t := ((Homeomorph.smul (Multiplicative.ofAdd (h - g))⁻¹ : E ≃ₜ E) : C(E, E)))
          (hpt _) (hbt _) s h, toAdd_inv, toAdd_ofAdd, neg_sub, sub_add_cancel]
      have hsurj : ∀ {m : ℕ} {c : singularCochain X ℝ m},
          singularCochainMap ℝ ℝ m p c = 0 → c = 0 := fun {m c} hc => funext fun s => by
        have := congrFun hc (hp.liftSimplex s 0)
        exact (congrArg c (hp.liftSimplex_spec s 0).1).symm.trans this
      have hmem : lo ∈ relativeCocycles ℝ X ℝ S 2 := by
        refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun s hs => ?_, ?_⟩
        · refine Finset.sum_eq_zero fun g _ =>
            mem_relativeCochains_iff_forall.1 (mem_relativeCocycles_iff.1 Ψ.2).1 _ fun t => ?_
          show p _ ∈ S
          rw [show p (toMap (hp.liftSimplex s g) t) = toMap s t from
            congrArg (fun q => toMap q t) (hp.liftSimplex_spec s g).1]
          exact hs t
        · refine hsurj ?_
          rw [singularCochainMap_singularCoboundary, hpull, map_sum]
          refine Finset.sum_eq_zero fun g _ => ?_
          rw [← singularCochainMap_singularCoboundary, (mem_relativeCocycles_iff.1 Ψ.2).2,
            map_zero]
      refine ⟨Submodule.Quotient.mk ⟨lo, hmem⟩, ?_⟩
      refine Eq.trans ?_ (Eq.trans (map_sum (Submodule.mkQ _) (fun g : Multiplicative G =>
        relativeCocycleMap ℝ ℝ 2 ((Homeomorph.smul g⁻¹ : E ≃ₜ E) : C(E, E)) (hS g⁻¹) Ψ)
        Finset.univ) rfl)
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      rw [Submodule.coe_sum]
      exact hpull
  rw [← hrange]
  refine LinearMap.BilinForm.signatureOn_eq_of_pullback P B (p := r)
    (p' := Real.sqrt n • LinearMap.id) rfl ?_ fun y => ?_
  · rw [LinearMap.range_smul _ _ (Real.sqrt_pos.2 hn0).ne', LinearMap.range_id]
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt hn0.le, hBv]
    refine (hPv (relativeCocycleMap ℝ ℝ 2 p (fun _ h => h) φ)).trans ?_
    show Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4
      (singularCochainMap ℝ ℝ 2 p φ.1) (singularCochainMap ℝ ℝ 2 p φ.1)) _ = _
    rw [← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq,
      hp.push_proj_liftChain, map_zsmul, zsmul_eq_mul]
    norm_cast

end Knot.CassonGordon
