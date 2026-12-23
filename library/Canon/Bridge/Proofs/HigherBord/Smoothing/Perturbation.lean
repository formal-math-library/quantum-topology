import Canon.Bridge.Proofs.HigherBord.Smoothing.Approximation
import Canon.Bridge.Proofs.HigherBord.Smoothing.Equation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap
import Mathlib.Topology.UnitInterval

/-!
# Smoothing a fibrewise submanifold

A fibrewise submanifold `S` of `E × V → V`, closed in an open set `B`, is the zero set of a map
whose derivative at `S` is a projection.  A smooth map near that one, equal to it over a closed
set of parameters near which `S` is smooth, gives along the segment between them a family of
fibrewise submanifolds which ends at a smooth one.  An open condition on points and projections
onto tangent spaces, true at `S`, holds along the family.

## Main definitions

* `HigherBord.IsFamilySmoothing`: the conclusion.

## Main results

* `HigherBord.exists_familySmoothing`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology unitInterval

namespace HigherBord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- The set where the jets cut out a family of dimension `n`. -/
def regularJets (n : ℕ) (O : Set (E →L[ℝ] E)) (Q : (E →L[ℝ] E) → E →L[ℝ] E) :
    Set (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) :=
  {J | J.2.1 ∈ O ∧ IsUnit (eqFrame Q J) ∧
    Module.finrank ℝ (LinearMap.ker (Q J.2.1).toLinearMap) = n}

variable {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}

/-- The regular jets form an open set. -/
theorem isOpen_regularJets (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) : IsOpen (regularJets n O Q) := by
  refine isOpen_iff_mem_nhds.2 fun J ⟨hJO, hJu, hJn⟩ ↦ ?_
  have hA : Continuous fun J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ J.2.1 :=
    continuous_snd.fst
  have hO' : IsOpen {J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) | J.2.1 ∈ O} := hO.preimage hA
  have h1 : ∀ᶠ K in 𝓝 J, IsUnit (eqFrame Q K) :=
    ((contDiffOn_eqFrame hO hQ).continuousOn.continuousAt (hO'.mem_nhds hJO)).preimage_mem_nhds
      (Units.isOpen.mem_nhds hJu)
  have h2 : ∀ᶠ K in 𝓝 J, ‖Q J.2.1 - Q K.2.1‖ < 1 := by
    have hc : ContinuousAt (fun K : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ Q K.2.1) J :=
      ContinuousAt.comp (g := Q) (hQ.continuousOn.continuousAt (hO.mem_nhds hJO)) hA.continuousAt
    filter_upwards [hc.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos)] with K hK
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hK
  filter_upwards [hO'.mem_nhds hJO, h1, h2] with K hK hKu hKd
  refine ⟨hK, hKu, ?_⟩
  have h := finrank_range_eq_of_idempotent (hidem _ hJO) (hidem _ hK) hKd
  have hJ := LinearMap.finrank_range_add_finrank_ker (Q J.2.1).toLinearMap
  have hK' := LinearMap.finrank_range_add_finrank_ker (Q K.2.1).toLinearMap
  omega

omit [FiniteDimensional ℝ E] in
/-- At a zero of the projected equation with regular jet its derivative along the fibre lies in
the range of the projection and is completed to an isomorphism. -/
theorem eqMap_zero_spec (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) {P : Type*} [TopologicalSpace P]
    {g : E × P → E} {N : Set (E × P)} (hN : IsOpen N) (hg : IsSmoothAlongFibres g N)
    (hreg : ∀ q ∈ N, fibreJet g q ∈ regularJets n O Q) {q : E × P} (hq : q ∈ N)
    (h0 : eqMap Q (fibreJet g q) = 0) :
    (Q (fibreDeriv g q)).comp (fibreDeriv (fun x ↦ eqMap Q (fibreJet g x)) q) =
        fibreDeriv (fun x ↦ eqMap Q (fibreJet g x)) q ∧
      IsUnit (fibreDeriv (fun x ↦ eqMap Q (fibreJet g x)) q + (1 - Q (fibreDeriv g q))) ∧
      Module.finrank ℝ (LinearMap.ker (Q (fibreDeriv g q)).toLinearMap) = n := by
  have hd : fibreDeriv (fun x ↦ eqMap Q (fibreJet g x)) q = eqDeriv Q (fibreJet g q) :=
    (hasFDerivAt_eqMap hO hQ hN hg hq (hreg q hq).1).fderiv
  refine ⟨?_, hd ▸ (hreg q hq).2.1, (hreg q hq).2.2⟩
  have hQA : HasFDerivAt (fun e ↦ Q (fibreDeriv g (e, q.2)))
      ((fderiv ℝ Q (fibreDeriv g q)).comp (fibreDeriv (fibreDeriv g) q)) q.1 :=
    HasFDerivAt.comp (g := Q) q.1
      ((hQ.contDiffAt (hO.mem_nhds (hreg q hq).1)).differentiableAt (by simp)).hasFDerivAt
      ((hg.fibreDeriv hN).hasFDerivAt hq)
  exact comp_fibreDeriv_of_zero (Qf := fun x ↦ Q (fibreDeriv g x)) hN
    (isSmoothAlongFibres_eqMap hO hQ hN hg fun x hx ↦ (hreg x hx).1)
    (fun x hx ↦ DFunLike.congr_fun (hidem _ (hreg x hx).1).eq (g x)) hq hQA h0

/-- The zeros of the projected equation with regular jets form a fibrewise submanifold; its
tangent spaces are the ranges of idempotents continuous in the jet. -/
theorem isFibrewiseSubmanifold_eqMap (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) {P : Type*} [TopologicalSpace P]
    {g : E × P → E} {N : Set (E × P)} (hN : IsOpen N) (hg : IsSmoothAlongFibres g N)
    (hreg : ∀ q ∈ N, fibreJet g q ∈ regularJets n O Q) :
    IsFibrewiseSubmanifold n {q ∈ N | eqMap Q (fibreJet g q) = 0} ∧
      ∀ q ∈ N, eqMap Q (fibreJet g q) = 0 → IsIdempotentElem (eqProj Q (fibreJet g q)) ∧
        LinearMap.range (eqProj Q (fibreJet g q)).toLinearMap = Submodule.span ℝ
          (tangentConeAt ℝ {e | (e, q.2) ∈ {q ∈ N | eqMap Q (fibreJet g q) = 0}} q.1) := by
  have hG := isSmoothAlongFibres_eqMap hO hQ hN hg fun x hx ↦ (hreg x hx).1
  obtain ⟨hfib, hT⟩ := isFibrewiseSubmanifold_zeroSet (Qf := fun x ↦ Q (fibreDeriv g x)) hN hG
    ((hQ.continuousOn).comp (hg.fibreDeriv hN).continuousOn fun x hx ↦ (hreg x hx).1)
    (fun x hx ↦ hidem _ (hreg x hx).1)
    (fun x hx ↦ DFunLike.congr_fun (hidem _ (hreg x hx).1).eq (g x))
    (fun x hx h0 ↦ eqMap_zero_spec hO hQ hidem hN hg hreg hx h0)
  refine ⟨hfib, fun q hq h0 ↦ ?_⟩
  have hd : fibreDeriv (fun x ↦ eqMap Q (fibreJet g x)) q = eqDeriv Q (fibreJet g q) :=
    (hasFDerivAt_eqMap hO hQ hN hg hq (hreg q hq).1).fderiv
  have hspec := eqMap_zero_spec hO hQ hidem hN hg hreg hq h0
  have hproj := (proj_spec (hidem _ (hreg q hq).1) hspec.1 hspec.2.1).1
  have hT' := hT q hq h0
  rw [hd] at hproj hT'
  exact ⟨hproj, hT'.symm⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smoothing `Z`, with projections `P` onto its tangent spaces, of a family `S` closed in `B`:
a family over `V × [0, 1]` closed over `B`, equal to `S` at time `0` and over `H`, smooth at time
`1`, with the open condition `T` on points and projections. -/
structure IsFamilySmoothing (n : ℕ) (S B : Set (E × V)) (H : Set V)
    (T : Set ((E × V) × (E →L[ℝ] E))) (Z : Set (E × (V × I)))
    (P : E × (V × I) → E →L[ℝ] E) : Prop where
  isFibrewiseSubmanifold : IsFibrewiseSubmanifold n Z
  mem : ∀ z ∈ Z, (z.1, z.2.1) ∈ B ∧ ((z.1, z.2.1), P z) ∈ T
  isClosed : ∀ z ∈ closure Z, (z.1, z.2.1) ∈ B → z ∈ Z
  continuousOn_proj : ContinuousOn P Z
  isIdempotentElem : ∀ z ∈ Z, IsIdempotentElem (P z)
  range_eq : ∀ z ∈ Z, LinearMap.range (P z).toLinearMap =
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ Z} z.1)
  mem_zero_iff : ∀ e v, (e, (v, (0 : I))) ∈ Z ↔ (e, v) ∈ S
  isSmoothFamilyOn_one : IsSmoothFamilyOn n {q : E × V | (q.1, (q.2, (1 : I))) ∈ Z} univ
  mem_iff_of_mem : ∀ v ∈ H, ∀ e t, (e, (v, t)) ∈ Z ↔ (e, v) ∈ S
  proj_eq_of_mem : ∀ v ∈ H, ∀ e t, (e, v) ∈ S → P (e, (v, t)) = P (e, (v, 0))

variable [FiniteDimensional ℝ V] {S B : Set (E × V)}

/-- A family closed in an open set deforms to a smooth one, keeping it over a closed set relative
to which it is smooth along reparametrisations in `Γ`, and keeping an open condition. -/
theorem exists_familySmoothing (hS : IsFibrewiseSubmanifold n S) (hB : IsOpen B) (hSB : S ⊆ B)
    (hcl : ∀ q ∈ closure S, q ∈ B → q ∈ S) {H : Set V} (hH : IsClosed H) (Γ : Set (V → V))
    (hΓ : ∀ ψ ∈ Γ, ContDiff ℝ ∞ ψ ∧
      IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ)
    (hrel : ∀ (g : E × V → E) (W : Set (E × V)), (∀ ψ ∈ Γ,
      ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ x.2)) ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W)) →
        IsRelSmooth g W H)
    {T : Set ((E × V) × (E →L[ℝ] E))} (hT : IsOpen T)
    (hST : ∀ q ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) → (q, P) ∈ T) :
    ∃ Z P, IsFamilySmoothing n S B H T Z P := by
  obtain ⟨O, Q, hO, hQ, hidem, hfixP⟩ := exists_idempotentRetraction (E →L[ℝ] E)
  obtain ⟨g, W, hW, hSW, hg, hgS, hgψ⟩ := exists_defectMap hS
  have hA : Continuous fun J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ J.2.1 :=
    continuous_snd.fst
  -- jets whose zero gives a point with a projection satisfying the condition
  let good : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E))) :=
    {x | x.2 ∈ regularJets n O Q ∧ (x.1, eqProj Q x.2) ∈ T}
  have hgood : IsOpen good := by
    have hc : ContinuousOn (fun x : (E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) ↦
        (x.1, eqProj Q x.2)) (Prod.snd ⁻¹' regularJets n O Q) :=
      continuous_fst.continuousOn.prodMk
        ((contDiffOn_eqProj hO hQ).continuousOn.comp continuous_snd.continuousOn
          fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    exact hc.isOpen_inter_preimage ((isOpen_regularJets hO hQ hidem).preimage continuous_snd) hT
  let W₁ : Set (E × V) := (W ∩ B) ∩ (fun q ↦ (q, fibreJet g q)) ⁻¹' good
  have hW₁ : IsOpen W₁ := (continuousOn_id.prodMk
    ((continuousOn_fibreJet hW hg).mono inter_subset_left)).isOpen_inter_preimage
      (hW.inter hB) hgood
  have hS₁ : ∀ q ∈ S, q ∈ W₁ ∧ eqMap Q (fibreJet g q) = 0 := by
    intro q hq
    obtain ⟨hq0, hPi, hker⟩ := hgS q hq
    obtain ⟨hPO, hQP⟩ := hfixP _ hPi
    have hmap : eqMap Q (fibreJet g q) = 0 := by
      show Q (fibreDeriv g q) (g q) = 0
      rw [hq0, map_zero]
    have hframe : eqFrame Q (fibreJet g q) = 1 := by
      show (Q (fibreDeriv g q)).comp (fibreDeriv g q) +
        ((fderiv ℝ Q (fibreDeriv g q)).comp (fibreDeriv (fibreDeriv g) q)).flip (g q) +
          (1 - Q (fibreDeriv g q)) = 1
      rw [hq0, map_zero, hQP, add_zero]
      exact (congrArg (· + (1 - fibreDeriv g q)) hPi.eq).trans (add_sub_cancel _ _)
    have hproj : eqProj Q (fibreJet g q) = 1 - fibreDeriv g q := by
      show Ring.inverse (eqFrame Q (fibreJet g q)) * (1 - Q (fibreDeriv g q)) = _
      rw [hframe, hQP, Ring.inverse_one, one_mul]
    refine ⟨⟨⟨hSW hq, hSB hq⟩, ⟨hPO, hframe ▸ isUnit_one, ?_⟩, ?_⟩, hmap⟩
    · show Module.finrank ℝ (LinearMap.ker (Q (fibreDeriv g q)).toLinearMap) = n
      rw [hQP, hker, hS.finrank_span_tangentConeAt hq]
    · rw [hproj]
      refine hST q hq _ hPi.one_sub ?_
      rw [← hker]
      refine le_antisymm ?_ fun x hx ↦ ⟨x, ?_⟩
      · rintro _ ⟨x, rfl⟩
        show fibreDeriv g q (x - fibreDeriv g q x) = 0
        rw [map_sub, show fibreDeriv g q (fibreDeriv g q x) = fibreDeriv g q x from
          DFunLike.congr_fun hPi.eq x, sub_self]
      · show x - fibreDeriv g q x = x
        rw [show fibreDeriv g q x = 0 from hx, sub_zero]
  -- shrink so that the zeros are exactly the family
  obtain ⟨hfib₁, -⟩ := isFibrewiseSubmanifold_eqMap hO hQ hidem hW₁
    (hg.mono fun q hq ↦ hq.1.1) fun q hq ↦ hq.2.1
  let W₂ : Set (E × V) := interior {q | q ∈ W₁ ∧ (eqMap Q (fibreJet g q) = 0 → q ∈ S)}
  have hW₂ : IsOpen W₂ := isOpen_interior
  have hW₂₁ : W₂ ⊆ W₁ := fun q hq ↦ (interior_subset hq).1
  have hS₂ : S ⊆ W₂ := fun p hp ↦ by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hW₁.mem_nhds (hS₁ p hp).1,
      hfib₁.eventually_mem_of_subset hS (fun q hq ↦ hS₁ q hq) hp] with q hq hq'
    exact ⟨hq, fun h0 ↦ hq' ⟨hq, h0⟩⟩
  obtain ⟨N, hN, hSN, hNW⟩ : ∃ N : Set (E × V), IsOpen N ∧ S ⊆ N ∧
      ∀ q ∈ closure N, q ∈ B → q ∈ W₂ := by
    have h1 : Disjoint (closure S) (B \ W₂) := disjoint_left.2 fun q hq hq' ↦
      hq'.2 (hS₂ (hcl q hq hq'.1))
    have h2 : Disjoint S (closure (B \ W₂)) := disjoint_left.2 fun q hq hq' ↦
      (closure_minimal (fun x hx ↦ hx.2) hW₂.isClosed_compl hq') (hS₂ hq)
    obtain ⟨N, M, hN, hM, hSN, hBM, hNM⟩ :=
      separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal h1 h2)
    refine ⟨N, hN, hSN, fun q hq hqB ↦ by_contra fun h ↦ ?_⟩
    exact (closure_minimal (fun x hx ↦ disjoint_left.1 hNM hx) hM.isClosed_compl hq)
      (hBM ⟨hqB, h⟩)
  -- the open condition on jets, and a smooth map near the given one
  let Ω : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E))) :=
    {x | x.2.2.1 ∈ O ∧ eqMap Q x.2 ≠ 0} ∪ (Prod.fst ⁻¹' N ∩ good)
  have hΩ : IsOpen Ω := by
    refine IsOpen.union ?_ ((hN.preimage continuous_fst).inter hgood)
    exact ((continuousOn_eqMap hQ).comp continuous_snd.continuousOn
      fun x hx ↦ hx).isOpen_inter_preimage ((hO.preimage hA).preimage continuous_snd)
        isOpen_compl_singleton
  have hΩg : ∀ q ∈ W₂, (q, fibreJet g q) ∈ Ω := by
    intro q hq
    by_cases h : eqMap Q (fibreJet g q) = 0
    · exact Or.inr ⟨hSN ((interior_subset hq).2 h), (hW₂₁ hq).2⟩
    · exact Or.inl ⟨(hW₂₁ hq).2.1.1, h⟩
  have hgW₂ : IsSmoothAlongFibres g W₂ := hg.mono fun q hq ↦ (hW₂₁ hq).1.1
  obtain ⟨g', hg', hgg', hseg⟩ := exists_smoothApproximation hW₂ hgW₂ hH
    (hrel g W₂ fun ψ hψ ↦ (hgψ ψ (hΓ ψ hψ).1 (hΓ ψ hψ).2).mono
      fun x hx ↦ (hW₂₁ hx).1.1) hΩ hΩg
  have hg's : IsSmoothAlongFibres g' W₂ := isSmoothAlongFibres_of_contDiffOn hW₂ hg'
  -- the segment of maps
  let π : E × (V × I) → E × V := fun z ↦ (z.1, z.2.1)
  have hπ : Continuous π := continuous_fst.prodMk continuous_snd.fst
  let D : Set (E × (V × I)) := π ⁻¹' W₂
  have hD : IsOpen D := hW₂.preimage hπ
  have hgD : IsSmoothAlongFibres (fun z ↦ g (π z)) D := hgW₂.pullback continuous_fst
  have hg'D : IsSmoothAlongFibres (fun z ↦ g' (π z)) D := hg's.pullback continuous_fst
  let h : E × (V × I) → E := fun z ↦ g (π z) + (z.2.2 : ℝ) • (g' (π z) - g (π z))
  have hsub : IsSmoothAlongFibres (fun z ↦ g' (π z) - g (π z)) D := by
    refine (hg'D.add (isSmoothAlongFibres_smul hD (isSmoothAlongFibres_const (-1 : ℝ)) hgD)).congr
      hD fun z _ ↦ ?_
    simp [sub_eq_add_neg]
  have hsmul : IsSmoothAlongFibres (fun z : E × (V × I) ↦ (z.2.2 : ℝ) • (g' (π z) - g (π z))) D :=
    isSmoothAlongFibres_smul hD
      (IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ x.2) contDiff_snd
        (continuous_subtype_val.comp continuous_snd) D) hsub
  have hhD : IsSmoothAlongFibres h D := hgD.add hsmul
  have hjet : ∀ z ∈ D, fibreJet h z =
      fibreJet g (π z) + (z.2.2 : ℝ) • (fibreJet g' (π z) - fibreJet g (π z)) := by
    intro z hz
    have hsum : h = fun x ↦ ∑ i : Fin 2, ![fun z ↦ g (π z),
        fun z : E × (V × I) ↦ (z.2.2 : ℝ) • (g' (π z) - g (π z))] i x := by
      funext x
      simp [h]
    rw [hsum, fibreJet_sum _ hD (by simp [Fin.forall_fin_two, hgD, hsmul]) hz]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fibreJet_const_smul (c := fun p : V × I ↦ (p.2 : ℝ)) hD hsub hz,
      fibreJet_sub hD hg'D hgD hz]
    rfl
  have hΩh : ∀ z ∈ D, (π z, fibreJet h z) ∈ Ω := fun z hz ↦ by
    rw [hjet z hz]
    exact hseg (π z) hz z.2.2 z.2.2.2
  -- the zeros
  let D' : Set (E × (V × I)) := (fun z ↦ (π z, fibreJet h z)) ⁻¹' (Prod.fst ⁻¹' N ∩ good)
  have hD' : IsOpen (D ∩ D') := (hπ.continuousOn.prodMk
    (continuousOn_fibreJet hD hhD)).isOpen_inter_preimage hD
      ((hN.preimage continuous_fst).inter hgood)
  let Z : Set (E × (V × I)) := {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0}
  have hzero : ∀ z ∈ D, eqMap Q (fibreJet h z) = 0 → z ∈ D' := fun z hz h0 ↦
    (hΩh z hz).resolve_left fun h' ↦ h'.2 h0
  have hZ : Z = {z ∈ D ∩ D' | eqMap Q (fibreJet h z) = 0} :=
    Set.ext fun z ↦ ⟨fun hz ↦ ⟨⟨hz.1, hzero z hz.1 hz.2⟩, hz.2⟩, fun hz ↦ ⟨hz.1.1, hz.2⟩⟩
  obtain ⟨hfib, hproj⟩ := isFibrewiseSubmanifold_eqMap hO hQ hidem hD'
    (hhD.mono inter_subset_left) fun z hz ↦ hz.2.2.1
  rw [← hZ] at hfib hproj
  -- over `H` nothing moves
  have heq : ∀ q ∈ W₂, q.2 ∈ H → fibreJet g' q = fibreJet g q := by
    intro q hq hqH
    have hnhds : ∀ e, (e, q.2) ∈ W₂ → {e' | (e', q.2) ∈ W₂} ∈ 𝓝 e := fun e he ↦
      (hW₂.preimage (continuous_id.prodMk continuous_const)).mem_nhds he
    have h1 : ∀ e, (e, q.2) ∈ W₂ → fibreDeriv g' (e, q.2) = fibreDeriv g (e, q.2) := fun e he ↦
      EventuallyEq.fderiv_eq (eventually_of_mem (hnhds e he) fun e' he' ↦ hgg' ⟨he', hqH⟩)
    exact Prod.ext (hgg' ⟨hq, hqH⟩) (Prod.ext (h1 q.1 hq)
      (EventuallyEq.fderiv_eq (eventually_of_mem (hnhds q.1 hq) fun e' he' ↦ h1 e' he')))
  have hjet₁ : ∀ q ∈ W₂, fibreJet h (q.1, (q.2, (1 : I))) = fibreJet g' q := fun q hq ↦ by
    rw [hjet _ hq]
    simp [π]
  have hmem : ∀ z, z ∈ D → fibreJet h z = fibreJet g (π z) → (z ∈ Z ↔ π z ∈ S) := by
    intro z hz hj
    show z ∈ D ∧ eqMap Q (fibreJet h z) = 0 ↔ _
    rw [hj]
    exact ⟨fun h' ↦ (interior_subset hz).2 h'.2, fun h' ↦ ⟨hz, (hS₁ _ h').2⟩⟩
  refine ⟨Z, fun z ↦ eqProj Q (fibreJet h z), hfib, fun z hz ↦ ⟨(hW₂₁ hz.1).1.2,
    (hzero z hz.1 hz.2).2.2⟩, fun z hz hzB ↦ ?_, ?_, fun z hz ↦ (hproj z
      ⟨hz.1, hzero z hz.1 hz.2⟩ hz.2).1, fun z hz ↦ (hproj z ⟨hz.1, hzero z hz.1 hz.2⟩ hz.2).2,
    fun e v ↦ ?_, ?_, fun v hv e t ↦ ?_, fun v hv e t hS' ↦ ?_⟩
  · have hzN : π z ∈ closure N := map_mem_closure hπ hz fun x hx ↦ (hzero x hx.1 hx.2).1
    have hzD : z ∈ D := hNW _ hzN hzB
    refine ⟨hzD, ?_⟩
    have hc : ContinuousAt (fun x ↦ eqMap Q (fibreJet h x)) z :=
      (((continuousOn_eqMap hQ).comp (continuousOn_fibreJet hD hhD) fun x hx ↦
        (hΩh x hx).elim (fun h' ↦ h'.1) fun h' ↦ h'.2.1.1)).continuousAt (hD.mem_nhds hzD)
    have h0 := hc.continuousWithinAt.mem_closure hz (t := {0})
        fun x hx ↦ show _ ∈ ({0} : Set E) from hx.2
    rwa [closure_singleton] at h0
  · refine ((contDiffOn_eqProj hO hQ).continuousOn.comp ((continuousOn_fibreJet hD hhD).mono
      fun z hz ↦ hz.1) fun z hz ↦ ?_)
    exact ⟨(hzero z hz.1 hz.2).2.1.1, (hzero z hz.1 hz.2).2.1.2.1⟩
  · by_cases hq : (e, v) ∈ W₂
    · exact hmem (e, (v, (0 : I))) hq (by
        rw [hjet _ hq]
        refine add_eq_left.2 ?_
        ext <;> simp)
    · exact ⟨fun h' ↦ absurd h'.1 hq, fun h' ↦ absurd (hS₂ h') hq⟩
  · -- smooth at time one
    let M : Set (E × V) := W₂ ∩ (fun q ↦ (q, fibreJet g' q)) ⁻¹' good
    have hM : IsOpen M := (continuousOn_id.prodMk
      (continuousOn_fibreJet hW₂ hg's)).isOpen_inter_preimage hW₂ hgood
    have hsmooth : ContDiffOn ℝ ∞ (fibreJet g') W₂ := contDiffOn_fibreJet hW₂ hg'
    have hset : {q : E × V | (q.1, (q.2, (1 : I))) ∈ Z} =
        {q ∈ M | eqMap Q (fibreJet g' q) = 0} := by
      ext q
      constructor
      · rintro ⟨hq, h0⟩
        have hd : (q, fibreJet h (q.1, (q.2, (1 : I)))) ∈ good :=
          (hzero (q.1, (q.2, (1 : I))) hq h0).2
        rw [hjet₁ q hq] at hd h0
        exact ⟨⟨hq, hd⟩, h0⟩
      · rintro ⟨⟨hq, -⟩, h0⟩
        exact ⟨hq, (congrArg (eqMap Q) (hjet₁ q hq)).trans h0⟩
    rw [hset]
    have hg'M : IsSmoothAlongFibres g' M := hg's.mono inter_subset_left
    have hreg : ∀ q ∈ M, fibreJet g' q ∈ regularJets n O Q := fun q hq ↦ hq.2.1
    exact isSmoothFamilyOn_zeroSet (Qf := fun x ↦ Q (fibreDeriv g' x)) hM
      (((hQ.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun J hJ ↦ hJ).clm_apply
        contDiff_fst.contDiffOn).comp (hsmooth.mono inter_subset_left) fun q hq ↦ (hreg q hq).1)
      (hQ.continuousOn.comp (hg'M.fibreDeriv hM).continuousOn fun x hx ↦ (hreg x hx).1)
      (fun x hx ↦ hidem _ (hreg x hx).1)
      (fun x hx ↦ DFunLike.congr_fun (hidem _ (hreg x hx).1).eq (g' x))
      (fun x hx h0 ↦ eqMap_zero_spec hO hQ hidem hM hg'M hreg hx h0)
  · by_cases hq : (e, v) ∈ W₂
    · exact hmem (e, (v, t)) hq (by rw [hjet _ hq, heq _ hq hv]; simp [π])
    · exact ⟨fun h' ↦ absurd h'.1 hq, fun h' ↦ absurd (hS₂ h') hq⟩
  · show eqProj Q _ = eqProj Q _
    rw [hjet _ (hS₂ hS'), hjet _ (hS₂ hS'), heq _ (hS₂ hS') hv]
    simp [π]

end HigherBord
