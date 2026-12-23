/-
The deformed diagonal.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingLiftDiagram

/-!
# The deformed diagonal

On the product of the deformed varieties in one direction `c` the pairs of equal deformed chains
form the deformed diagonal: it is the deformed crossing after the last index, where no member is
left free.  A point of the diagonal lifts by universality of the deformed chains, so on every
product of opens the deformed diagonal is flat over the parameter with the diagonal as its special
fibre, as is needed to lift the kernel of the identity.

## Main definitions and results

* `CautisKamnitzer.deformedDiagonalRelation`
* `CautisKamnitzer.deformedDiagonalFamily_flat`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram Submodule Algebra.TensorProduct

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n : ℕ}

/-- **The deformed diagonal**: all members up to the length agree, as at a crossing after the last
index. -/
abbrev deformedDiagonalRelation (N n : ℕ) : DeformedRelation (Fin 2 × Fin N) :=
  deformedCrossingRelation N n n

/-- A crossing after the last index relates only equal chains. -/
theorem crossRel_length_iff {A : Type} [CommRing A] {K K' : Chain A N n} :
    CrossRel n K K' ↔ K = K' :=
  ⟨fun h => ext_member fun k hk => h k hk (by omega), fun h _ _ _ => by rw [h]⟩

variable {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra ℂ R₁] [Algebra ℂ R₂]
  {S T : Finset (Frame N n)} {c : Fin n → ℂ} {W₁ : Chain R₁ N n} {W₂ : Chain R₂ N n}
  {L₁ : ℕ → Submodule R₁[ε] (Fin 2 × Fin N → R₁[ε])}
  {L₂ : ℕ → Submodule R₂[ε] (Fin 2 × Fin N → R₂[ε])}

/-- A map of the reductions lifts to the dual numbers. -/
theorem exists_fstHom_comp_eq {R D : Type} [CommRing R] [Algebra ℂ R] [CommRing D] [Algebra ℂ D]
    (ρ : R →ₐ[ℂ] D) :
    ∃ f : R[ε] →ₐ[ℂ] D[ε], f ε = ε ∧ (fstHom ℂ D D).comp f = ρ.comp (fstHom ℂ R R) :=
  ⟨extendHom ((inlAlgHom ℂ D D).comp ρ) ε eps_mul_eps, extendHom_eps _ _ eps_mul_eps,
    algHom_eq_of_inl_of_eps
      (fun r => (congrArg TrivSqZeroExt.fst (extendHom_inl _ _ eps_mul_eps r)).trans
        ((fst_inl D (ρ r)).trans (congrArg ρ (fst_inl R r)).symm))
      ((congrArg TrivSqZeroExt.fst (extendHom_eps _ _ eps_mul_eps)).trans
        (fst_eps.trans ((map_zero ρ).symm.trans (congrArg ρ fst_eps).symm)))⟩

/-- **A point of the diagonal lifts to the deformed one.** -/
theorem exists_deformedDiagonalPoint (hL₁ : IsUniversalDeformed S c L₁) (hS : S.Nonempty)
    (hL₂ : IsUniversalDeformed T c L₂)
    (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    (hW₂ : ∀ t ∈ T, W₂.IsFramedBy t) {D : Type} [CommRing D] [Algebra ℂ D] (ρ₁ : R₁ →ₐ[ℂ] D)
    (ρ₂ : R₂ →ₐ[ℂ] D) (h : W₁.map ρ₁.toRingHom = W₂.map ρ₂.toRingHom) :
    ∃ (f : R₁[ε] →ₐ[ℂ] D[ε]) (g : R₂[ε] →ₐ[ℂ] D[ε]), f ε = ε ∧ g ε = ε ∧
      (fstHom ℂ D D).comp f = ρ₁.comp (fstHom ℂ R₁ R₁) ∧
      (fstHom ℂ D D).comp g = ρ₂.comp (fstHom ℂ R₂ R₂) ∧
      ∀ k ≤ n, coordMap f.toRingHom (L₁ k) = coordMap g.toRingHom (L₂ k) := by
  obtain ⟨f, hfε, hf⟩ := exists_fstHom_comp_eq ρ₁
  let L := fun k => coordMap f.toRingHom (L₁ k)
  have hd : IsDeformedChain n (deformationParam c ε) L := by
    have := hL₁.1.map f.toRingHom
    rwa [show (fun k => f.toRingHom (deformationParam c ε k)) = deformationParam c ε from
      funext fun k => (map_deformationParam f c ε k).trans (by rw [hfε])] at this
  have hred : ∀ k ≤ n, coordMap (fstHom ℂ D D).toRingHom (L k) =
      (W₂.map ρ₂.toRingHom).member k := fun k hk => by
    rw [coordMap_algHom_comp, hf, coordMap_comp_fst h₁ ρ₁ hk, h]
  have hW (t : Frame N n) (ht : t ∈ T) (i : Fin (n + 1)) :
      ((W₂.map ρ₂.toRingHom).member i).IsFramed (t i) := by
    rw [member_eq_space _ i.2]
    exact (hW₂ t ht).map ρ₂.toRingHom i
  have hfr : IsDeformedFramed T L := fun t ht i => by
    have := DualNumber.isLocalHom_fstHom (R := D)
    obtain ⟨s, hs⟩ := hS
    obtain ⟨M, hM⟩ := hL₁.2.1 s hs i
    refine (hM.coordMap f.toRingHom).isFramed_of_isLocalHom (fstHom ℂ D D).toRingHom ?_
    rw [hred i (Nat.le_of_lt_succ i.2)]
    exact hW t ht i
  obtain ⟨g, ⟨hgε, hg⟩, -⟩ := hL₂.2.2 D[ε] ε eps_mul_eps L hd hfr
  refine ⟨f, g, hfε, hgε, hf, ?_, fun k hk => (hg k hk).symm⟩
  have hz : deformationParam c (0 : D) = fun _ => 0 :=
    funext fun k => deformationParam_zero (A := D) _ k
  refine (hL₂.2.2 D 0 (mul_zero 0) (W₂.map ρ₂.toRingHom).member
    (hz ▸ (W₂.map ρ₂.toRingHom).isDeformedChain_member) hW).unique
    ⟨(congrArg TrivSqZeroExt.fst hgε).trans fst_eps, fun k hk => ?_⟩
    ⟨(congrArg ρ₂ fst_eps).trans (map_zero ρ₂), fun k hk => coordMap_comp_fst h₂ ρ₂ hk⟩
  rw [← coordMap_algHom_comp, hg k hk, hred k hk]

/-- **The deformed diagonal is flat.** -/
theorem mem_sup_span_of_eps_mul_mem_diagonal (hL₁ : IsUniversalDeformed S c L₁) (hS : S.Nonempty)
    (hL₂ : IsUniversalDeformed T c L₂) (hT : T.Nonempty)
    (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    (hW₂ : ∀ t ∈ T, W₂.IsFramedBy t) {x : R₁[ε] ⊗[ℂ] R₂[ε]}
    (hx : epsLeft R₁ R₂ * x ∈ deformedLocusIdeal (deformedDiagonalRelation N n) L₁ L₂) :
    x ∈ deformedLocusIdeal (deformedDiagonalRelation N n) L₁ L₂ ⊔
      Ideal.span {epsLeft R₁ R₂} := by
  obtain ⟨hE, I, hI⟩ := exists_deformedCrossing_specialFibre (a := n) hL₁.2.1 hS hL₂.2.1 hT
  refine mem_sup_of_eps_mul_mem hI hE ?_ hx
  let χ := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨f, g, hfε, hgε, hf, hg, hrel⟩ := exists_deformedDiagonalPoint hL₁ hS hL₂ h₁ h₂ hW₂
    (χ.comp includeLeft) (χ.comp includeRight) (crossRel_length_iff.1
      ((isRelatedAt_comp_reduceBoth_iff_crossRel h₁ h₂ χ).1
        ((hI _ χ).1 fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 hy)))
  obtain ⟨ψ, hψε, hψ, hψε', hψl, hψr⟩ := exists_productLift χ hfε hgε hf hg
  refine ⟨ψ, hψε, hψ, hψε.trans hψε'.symm, fun k hk _ => ?_⟩
  show coordMap _ _ = coordMap _ _
  rw [hψl, hψr]
  exact hrel k hk

variable (hn : n < N) (c : Fin n → ℂ)

/-- **The deformed diagonal is flat, and deforms the diagonal.** -/
theorem deformedDiagonalFamily_flat (U : ChartSet n × ChartSet n) :
    let J := deformedFamilyIdeal hn hn c c (deformedDiagonalRelation N n) U
    J.map (reduceBoth (chartOverlap hn.le U.1) (chartOverlap hn.le U.2)) =
        locusIdeal hn.le hn.le (fun _ _ M M' => M = M') U ∧
      ∀ g, epsLeft _ _ * g ∈ J → g ∈ J ⊔ Ideal.span {epsLeft _ _} := by
  intro J
  have hU := isUniversalDeformed_chartDeformedChain hn c U.1
  have hV := isUniversalDeformed_chartDeformedChain hn c U.2
  have hS : (chartFrames hn.le U.1).Nonempty := U.1.2.image (wordFrame hn.le)
  have hT : (chartFrames hn.le U.2).Nonempty := U.2.2.image (wordFrame hn.le)
  refine ⟨Ideal.ext fun y => ?_, fun g hg =>
    mem_sup_span_of_eps_mul_mem_diagonal hU hS hV hT
      (fun _ hk => coordMap_fst_chartDeformedChain hn c U.1 hk)
      (fun _ hk => coordMap_fst_chartDeformedChain hn c U.2 hk)
      (isUniversalFor_chartChain hn.le U.2).1 hg⟩
  exact (mem_map_deformedCrossingIdeal_iff hU.2.1 hS hV.2.1 hT
    (fun _ hk => coordMap_fst_chartDeformedChain hn c U.1 hk)
    (fun _ hk => coordMap_fst_chartDeformedChain hn c U.2 hk) y).symm.trans
    ⟨fun h A _ _ φ hφ => h A φ (crossRel_length_iff.2 hφ),
      fun h A _ _ φ hφ => h A φ (crossRel_length_iff.1 hφ)⟩

end CautisKamnitzer

end
