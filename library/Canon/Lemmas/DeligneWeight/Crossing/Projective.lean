/-
Crossing charts of a normal crossings divisor of a smooth projective variety.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.Lemmas.DeligneWeight.Crossing.Compact
import Canon.Lemmas.DeligneWeight.Crossing.Equations

/-!
# Crossing charts of a smooth projective variety

A normal crossings divisor of a smooth projective variety is near each point the union of some
coordinate hyperplanes of a holomorphic chart.

## Main results

* `FurtherNotions.DeligneWeight.exists_isHolomorphicChart_crossing`
* `FurtherNotions.DeligneWeight.isNormalCrossings_component`
-/

open Module Module.Grassmannian Set Topology Filter
open FurtherNotions.WeightFiltration

noncomputable section

namespace FurtherNotions.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ} {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- A holomorphic change of the coordinates of a holomorphic chart gives a holomorphic chart. -/
theorem isHolomorphicChart_trans {d d' : ℕ} {e : OpenPartialHomeomorph S (Fin d → ℂ)}
    (he : IsHolomorphicChart e) {T : OpenPartialHomeomorph (Fin d → ℂ) (Fin d' → ℂ)}
    (hT : DifferentiableOn ℂ T T.source) (hT' : DifferentiableOn ℂ T.symm T.target) :
    IsHolomorphicChart (e.trans T) := by
  obtain ⟨σ, hσ, hσr⟩ := he.exists_rows
  obtain ⟨Q, hQ⟩ := he.exists_coord
  refine ⟨⟨σ ∘ T.symm, hσ.comp (hT'.mono fun z hz => hz.1) fun z hz => hz.2,
    fun z hz => hσr _ hz.2⟩, T ∘ Q, fun s hs A hA => ?_⟩
  obtain ⟨h1, h2⟩ := hQ s hs.1 A hA
  refine ⟨DifferentiableAt.comp A (hT.differentiableAt ?_) h1, congrArg T h2⟩
  rw [h2]
  exact T.open_source.mem_nhds hs.2

variable {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
  {w A X : Fin a ⊕ Fin b → Fin n → ℂ}

/-- The values at `w` of linear combinations of rows that are dual to `w`. -/
theorem rowValues_mulRows (hw : rowValues w A = dualValues a b)
    (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) : rowValues w (mulRows M A) = M := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hw
  refine Prod.ext (funext₂ fun i k => ?_) (funext₂ fun i k => ?_)
  · have : rowForm (mulRows M A) (Sum.inl i) (w (Sum.inl k)) =
        ∑ l, M.1 i l * rowForm A (Sum.inl l) (w (Sum.inl k)) := by
      simp only [rowForm_apply, mulRows, Sum.elim_inl, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine this.trans ((Finset.sum_congr rfl fun l _ => congrArg (M.1 i l * ·)
      (congrFun (congrFun h₁ l) k)).trans ?_)
    simp [dualValues]
  · have : rowForm (mulRows M A) (Sum.inr i) (w (Sum.inr k)) =
        ∑ l, M.2 i l * rowForm A (Sum.inr l) (w (Sum.inr k)) := by
      simp only [rowForm_apply, mulRows, Sum.elim_inr, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine this.trans ((Finset.sum_congr rfl fun l _ => congrArg (M.2 i l * ·)
      (congrFun (congrFun h₂ l) k)).trans ?_)
    simp [dualValues]

/-- Passing to the dual rows has the derivative one in the directions in which the rows stay
dual. -/
theorem fderiv_pairDualRows (hw : rowValues w A = dualValues a b) (hX : rowValues w X = 0) :
    fderiv ℂ (pairDualRows w) A X = X := by
  have hl : HasDerivAt (fun t : ℂ => A + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const X).const_add A
  have hd : HasFDerivAt (pairDualRows w) (fderiv ℂ (pairDualRows w) A) (A + (0 : ℂ) • X) := by
    simpa using (differentiableAt_pairDualRows (isTransverse_of_rowValues hw)).hasFDerivAt
  refine (hd.comp_hasDerivAt (0 : ℂ) hl).unique (hl.congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  exact pairDualRows_eq_self (by rw [map_add, map_smul, hX, smul_zero, add_zero, hw])

variable {D : Set S} {U : Set (Fin a ⊕ Fin b → Fin n → ℂ)} {r s : ℕ}
  {g : (Fin a ⊕ Fin b → Fin n → ℂ) → (Fin r → ℂ) × (Fin s → ℂ)}

/-- The equations of the divisor that are zero at `A` have independent derivatives in the directions
in which the rows stay dual and the equations of the variety stay zero. -/
theorem exists_rowValues_eq (hU : IsOpen U) (hg : ContDiffOn ℂ 1 g U)
    (hs : ∀ B ∈ U, Function.Surjective (fderiv ℂ g B))
    (hSU : coframeSpace S ∩ U = {B ∈ U | (g B).1 = 0})
    (hDU : coframeSpace (Subtype.val '' D) ∩ U = {B ∈ U | (g B).1 = 0 ∧ ∏ j, (g B).2 j = 0})
    (hAU : A ∈ U) (hWS : W ∈ S) (hA : IsRows W A) (hw : rowValues w A = dualValues a b)
    (y : Fin s → ℂ) : ∃ X, rowValues w X = 0 ∧ (fderiv ℂ g A X).1 = 0 ∧
      ∀ j, (g A).2 j = 0 → (fderiv ℂ g A X).2 j = y j := by
  have hA₁ : (g A).1 = 0 := ((Set.ext_iff.1 hSU A).1 ⟨⟨W, hWS, hA⟩, hAU⟩).2
  obtain ⟨X, hX⟩ := hs A hAU (0, y)
  refine ⟨X - mulRows (rowValues w X) A, ?_, ?_, fun j hj => ?_⟩
  · rw [map_sub, rowValues_mulRows hw, sub_self]
  · rw [map_sub, hX, Prod.fst_sub, fderiv_mulRows_fst hU hg hSU hAU hWS hA, sub_zero]
  · rw [map_sub, hX, Prod.snd_sub, Pi.sub_apply, fderiv_mulRows_snd hU hg hs hDU hAU hA₁ hj,
      sub_zero]

/-- A tangent vector of the space of the coframes in whose direction the rows stay dual is tangent
to the dual rows of the points of a chart. -/
theorem exists_fderiv_eq (hU : IsOpen U) (hg : ContDiffOn ℂ 1 g U)
    (hs : ∀ B ∈ U, Function.Surjective (fderiv ℂ g B))
    (hSU : coframeSpace S ∩ U = {B ∈ U | (g B).1 = 0}) (hAU : A ∈ U) {x : S} (hA : IsRows x.1 A)
    (hw : rowValues w A = dualValues a b) {d : ℕ} {e : OpenPartialHomeomorph S (Fin d → ℂ)}
    (he : IsHolomorphicChart e) (hx : x ∈ e.source)
    {σ : (Fin d → ℂ) → Fin a ⊕ Fin b → Fin n → ℂ} (hσ : DifferentiableOn ℂ σ e.target)
    (hσr : ∀ z ∈ e.target, IsRows (e.symm z).1 (σ z)) (hX : rowValues w X = 0)
    (hX₁ : (fderiv ℂ g A X).1 = 0) :
    ∃ u, fderiv ℂ (fun z => pairDualRows w (σ z)) (e x) u = X := by
  obtain ⟨Q, hQ⟩ := he.exists_coord
  obtain ⟨d', P, T, hAT, hTU, hT, hTd⟩ := exists_submersion_chart hU hAU hg (hs A hAU)
  have hA₁ : (g A).1 = 0 := ((Set.ext_iff.1 hSU A).1 ⟨⟨x.1, x.2, hA⟩, hAU⟩).2
  have hgA : DifferentiableAt ℂ g A :=
    (hg.contDiffAt (hU.mem_nhds hAU)).differentiableAt one_ne_zero
  -- a curve of coframes with the given tangent vector
  let l : ℂ → ((Fin r → ℂ) × (Fin s → ℂ)) × (Fin d' → ℂ) := fun t =>
    T A + t • (fderiv ℂ g A X, P X)
  have hl : HasDerivAt l (fderiv ℂ g A X, P X) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const (fderiv ℂ g A X, P X)).const_add (T A)
    rwa [one_smul] at h
  have hlc : Continuous l := by fun_prop
  have hl0 : l 0 = T A := by simp [l]
  have hTA : HasFDerivAt T ((fderiv ℂ g A).prod P) A := by
    have h1 := hgA.hasFDerivAt.prodMk P.hasFDerivAt
    rwa [show (fun B => (g B, P B)) = T from (funext hT).symm] at h1
  have hTs : DifferentiableAt ℂ T.symm (T A) :=
    hTd.differentiableAt (T.open_target.mem_nhds (T.map_source hAT))
  have hc : HasDerivAt (fun t => T.symm (l t)) X 0 := by
    have h1 : HasFDerivAt T.symm (fderiv ℂ T.symm (T A)) (l 0) := by
      rw [hl0]
      exact hTs.hasFDerivAt
    have h2 : fderiv ℂ T.symm (T A) (fderiv ℂ g A X, P X) = X := by
      have h3 := (hTs.hasFDerivAt.comp A hTA).unique
        ((hasFDerivAt_id (𝕜 := ℂ) A).congr_of_eventuallyEq
          (eventually_of_mem (T.open_source.mem_nhds hAT) fun B hB => T.left_inv hB))
      exact DFunLike.congr_fun h3 X
    rw [← h2]
    exact h1.comp_hasDerivAt (0 : ℂ) hl
  let I : Set ℂ := l ⁻¹' T.target
  have hI : IsOpen I := T.open_target.preimage hlc
  have h0I : (0 : ℂ) ∈ I := by
    show l 0 ∈ T.target
    rw [hl0]
    exact T.map_source hAT
  have hcS : ∀ t : I, ∃ y : S, IsRows y.1 (T.symm (l t)) := fun t => by
    have h1 : g (T.symm (l t)) = (l t).1 := by
      have := congrArg Prod.fst (T.right_inv t.2)
      rwa [hT] at this
    have h2 : (g (T.symm (l t))).1 = 0 := by
      rw [h1]
      show (T A).1.1 + t.1 • (fderiv ℂ g A X).1 = 0
      rw [hT, hA₁, hX₁, smul_zero, add_zero]
    obtain ⟨V, hV, h⟩ := ((Set.ext_iff.1 hSU _).2 ⟨hTU (T.map_target t.2), h2⟩).1
    exact ⟨⟨V, hV⟩, h⟩
  choose π hπ using hcS
  have hπc : Continuous π := continuous_of_isRows (A := fun t : I => T.symm (l t))
    ((continuousOn_iff_continuous_domRestrict.1 T.continuousOn_symm).comp
      (f := fun t : I => (⟨l t, t.2⟩ : T.target)) (by fun_prop)) hπ
  have hπ0 : π ⟨0, h0I⟩ = x := Subtype.ext ((hπ ⟨0, h0I⟩).eq (by
    show IsRows x.1 (T.symm (l 0))
    rw [hl0, T.left_inv hAT]
    exact hA))
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ y ∈ e.source, IsRows y.1 (T.symm (l t)) := by
    have h1 : ∀ᶠ t in 𝓝 (⟨0, h0I⟩ : I), π t ∈ e.source :=
      hπc.continuousAt.eventually (by
        rw [hπ0]
        exact e.open_source.mem_nhds hx)
    have h2 := hI.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨0, h0I⟩
    rw [← h2, eventually_map]
    exact h1.mono fun t ht => ⟨π t, ht, hπ t⟩
  -- the dual rows of the curve
  obtain ⟨hQA, hQx⟩ := hQ x hx A hA
  have hz := e.map_source hx
  have hσA : IsRows x.1 (σ (e x)) := by
    have := hσr _ hz
    rwa [e.left_inv hx] at this
  have hwt : IsTransverse w A := isTransverse_of_rowValues hw
  have hρ : DifferentiableAt ℂ (fun z => pairDualRows w (σ z)) (e x) :=
    DifferentiableAt.comp (g := pairDualRows w) (e x)
      (differentiableAt_pairDualRows ((isTransverse_congr hA hσA).1 hwt))
        (hσ.differentiableAt (e.open_target.mem_nhds hz))
  refine ⟨fderiv ℂ Q A X, ?_⟩
  have hc0 : T.symm (l 0) = A := by rw [hl0, T.left_inv hAT]
  have h1 : HasDerivAt (fun t => pairDualRows w (σ (Q (T.symm (l t)))))
      (fderiv ℂ (fun z => pairDualRows w (σ z)) (e x) (fderiv ℂ Q A X)) 0 := by
    have h2 : HasFDerivAt Q (fderiv ℂ Q A) (T.symm (l 0)) := by
      rw [hc0]
      exact hQA.hasFDerivAt
    have h3 : HasFDerivAt (fun z => pairDualRows w (σ z))
        (fderiv ℂ (fun z => pairDualRows w (σ z)) (e x)) (Q (T.symm (l 0))) := by
      rw [hc0, hQx]
      exact hρ.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℂ) (h2.comp_hasDerivAt (0 : ℂ) hc)
  have h4 : HasDerivAt (fun t => pairDualRows w (T.symm (l t))) X 0 := by
    have h5 : HasFDerivAt (pairDualRows w) (fderiv ℂ (pairDualRows w) A) (T.symm (l 0)) := by
      rw [hc0]
      exact (differentiableAt_pairDualRows hwt).hasFDerivAt
    have h6 := h5.comp_hasDerivAt (0 : ℂ) hc
    rwa [fderiv_pairDualRows hw hX] at h6
  refine h1.unique (h4.congr_of_eventuallyEq ?_)
  filter_upwards [hev] with t ⟨y, hy, hyt⟩
  rw [(hQ y hy _ hyt).2]
  refine pairDualRows_congr (W := y.1) ?_ hyt
  have := hσr _ (e.map_source hy)
  rwa [e.left_inv hy] at this

/-- Spaces with a chart between them that is holomorphic in both directions have the same
dimension. -/
theorem finrank_eq_of_differentiableAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {T : OpenPartialHomeomorph E F} {x : E} (hx : x ∈ T.source) (hT : DifferentiableAt ℂ T x)
    (hT' : DifferentiableAt ℂ T.symm (T x)) : finrank ℂ E = finrank ℂ F := by
  have h1 := (hT'.hasFDerivAt.comp x hT.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq
      (eventually_of_mem (T.open_source.mem_nhds hx) fun y hy => T.left_inv hy))
  have hT'' : HasFDerivAt T (fderiv ℂ T x) (T.symm (T x)) := by
    rw [T.left_inv hx]
    exact hT.hasFDerivAt
  have h2 := (hT''.comp (T x) hT'.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) (T x)).congr_of_eventuallyEq
      (eventually_of_mem (T.open_target.mem_nhds (T.map_source hx)) fun y hy => T.right_inv hy))
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ T x).toLinearMap)
    (Function.LeftInverse.injective (g := fderiv ℂ T.symm (T x)) fun v => DFunLike.congr_fun h1 v))
    (LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ T.symm (T x)).toLinearMap)
    (Function.LeftInverse.injective (g := fderiv ℂ T x) fun v => DFunLike.congr_fun h2 v))

/-- **A normal crossings divisor is near each point the union of some coordinate hyperplanes of a
holomorphic chart**, which can be centred at the point. -/
theorem exists_isHolomorphicChart_crossing (hD : IsNormalCrossing D) {x : S} {d : ℕ}
    {e : OpenPartialHomeomorph S (Fin d → ℂ)} (he : IsHolomorphicChart e) (hx : x ∈ e.source) :
    ∃ (e' : OpenPartialHomeomorph S (Fin d → ℂ)) (T : Finset (Fin d)), IsHolomorphicChart e' ∧
      x ∈ e'.source ∧ e' x = 0 ∧ ∀ y ∈ e'.source, y ∈ D ↔ ∃ j ∈ T, e' y j = 0 := by
  classical
  obtain ⟨σ, hσ, hσr⟩ := he.exists_rows
  have hz := e.map_source hx
  have hA₁ : IsRows x.1 (σ (e x)) := by
    have := hσr _ hz
    rwa [e.left_inv hx] at this
  obtain ⟨w₁, hw₁⟩ := hA₁.1.exists_pluckerCoord_ne_zero
  obtain ⟨w₂, hw₂⟩ := hA₁.2.exists_pluckerCoord_ne_zero
  set w : Fin a ⊕ Fin b → Fin n → ℂ := Sum.elim w₁ w₂
  have hwt : IsTransverse w (σ (e x)) := ⟨hw₁, hw₂⟩
  let ρ : (Fin d → ℂ) → Fin a ⊕ Fin b → Fin n → ℂ := fun z => pairDualRows w (σ z)
  have hA : IsRows x.1 (ρ (e x)) := hA₁.pairDualRows hwt
  have hw : rowValues w (ρ (e x)) = dualValues a b := rowValues_pairDualRows hwt
  obtain ⟨U, r, s, g, hU, hAU, hg, hs, hSU, hDU⟩ := hD _ ⟨x.1, x.2, hA⟩
  have hρ : ∀ z ∈ e.target, IsTransverse w (σ z) → DifferentiableAt ℂ ρ z := fun z hz hzw =>
    DifferentiableAt.comp (g := pairDualRows w) z (differentiableAt_pairDualRows hzw)
      (hσ.differentiableAt (e.open_target.mem_nhds hz))
  have hgd : ∀ B ∈ U, DifferentiableAt ℂ g B := fun B hB =>
    (hg.contDiffAt (hU.mem_nhds hB)).differentiableAt one_ne_zero
  -- the part of the chart where the dual rows satisfy the equations
  have hev : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ IsTransverse w (σ z) ∧ ρ z ∈ U ∧
      ∀ k, (g (ρ (e x))).2 k ≠ 0 → (g (ρ z)).2 k ≠ 0 := by
    refine (e.open_target.eventually_mem hz).and (((hσ.differentiableAt
      (e.open_target.mem_nhds hz)).continuousAt.eventually (eventually_isTransverse hwt)).and
        (((hρ _ hz hwt).continuousAt.eventually (hU.eventually_mem hAU)).and
          (eventually_all.2 fun k => ?_)))
    by_cases hk : (g (ρ (e x))).2 k = 0
    · exact Eventually.of_forall fun z h => absurd hk h
    · have hc : ContinuousAt (fun z => (g (ρ z)).2 k) (e x) :=
        (continuous_apply k).continuousAt.comp
          ((hgd _ hAU).continuousAt.comp (hρ _ hz hwt).continuousAt).snd
      exact (hc.eventually_ne hk).mono fun z hz _ => hz
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hev
  -- the equations that are zero at the point
  let h : (Fin d → ℂ) → {j : Fin s // (g (ρ (e x))).2 j = 0} → ℂ := fun z j => (g (ρ z)).2 j
  have hhd : ∀ z ∈ O, HasFDerivAt h (ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj j.1).comp ((ContinuousLinearMap.snd ℂ _ _).comp
        ((fderiv ℂ g (ρ z)).comp (fderiv ℂ ρ z)))) z := fun z hz =>
    hasFDerivAt_pi.2 fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s => ℂ)
      j.1).hasFDerivAt.comp z ((hgd _ (hO z hz).2.2.1).hasFDerivAt.comp z
        (hρ z (hO z hz).1 (hO z hz).2.1).hasFDerivAt).snd
  have hhO : DifferentiableOn ℂ h O := fun z hz =>
    (hhd z hz).differentiableAt.differentiableWithinAt
  have hsurj : Function.Surjective (fderiv ℂ h (e x)) := fun y => by
    obtain ⟨X, hX, hX₁, hX₂⟩ := exists_rowValues_eq hU hg hs hSU hDU hAU x.2 hA hw
      fun j => if hj : (g (ρ (e x))).2 j = 0 then y ⟨j, hj⟩ else 0
    obtain ⟨u, hu⟩ := exists_fderiv_eq hU hg hs hSU hAU hA hw he hx hσ hσr hX hX₁
    refine ⟨u, funext fun j => ?_⟩
    rw [(hhd _ hzO).fderiv]
    show (fderiv ℂ g (ρ (e x)) (fderiv ℂ ρ (e x) u)).2 j.1 = y j
    rw [hu, hX₂ j.1 j.2, dif_pos j.2]
  obtain ⟨d', P, T, hxT, hTO, hT, hTd⟩ := exists_submersion_chart hOo hzO
    ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hOo hhO).of_le (by simp)) hsurj
  have hTd' : DifferentiableOn ℂ T T.source := by
    have h1 : DifferentiableOn ℂ (fun z => (h z, P z)) T.source :=
      (hhO.mono hTO).prodMk P.differentiable.differentiableOn
    rwa [show (fun z => (h z, P z)) = T from (funext hT).symm] at h1
  -- the coordinates
  let E : {j : Fin s // (g (ρ (e x))).2 j = 0} ⊕ Fin d' ≃ Fin d := Fintype.equivOfCardEq (by
    have h1 := finrank_eq_of_differentiableAt hxT
      (hTd'.differentiableAt (T.open_source.mem_nhds hxT))
      (hTd.differentiableAt (T.open_target.mem_nhds (T.map_source hxT)))
    simpa using h1.symm)
  let L : (({j : Fin s // (g (ρ (e x))).2 j = 0} → ℂ) × (Fin d' → ℂ)) ≃L[ℂ] (Fin d → ℂ) :=
    ((LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ E.symm)).toContinuousLinearEquiv
  have hL : ∀ v j, L v (E (Sum.inl j)) = v.1 j := fun v j => by
    show Sum.elim v.1 v.2 (E.symm (E (Sum.inl j))) = v.1 j
    rw [E.symm_apply_apply]
    rfl
  let T' : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ) :=
    T.transHomeomorph (L.toHomeomorph.trans (Homeomorph.addRight (-L (T (e x)))))
  have hT' : ∀ z, T' z = L (T z) + -L (T (e x)) := fun z => rfl
  have hT'j : ∀ z j, T' z (E (Sum.inl j)) = (g (ρ z)).2 j := fun z j => by
    rw [hT', Pi.add_apply, Pi.neg_apply, hL, hL, hT, hT]
    show (g (ρ z)).2 j + -(g (ρ (e x))).2 j = _
    rw [j.2, neg_zero, add_zero]
  refine ⟨e.trans T', Finset.univ.image fun j => E (Sum.inl j), isHolomorphicChart_trans he
    ((L.differentiable.comp_differentiableOn hTd').add_const _) ?_, ⟨hx, hxT⟩, ?_, fun y hy => ?_⟩
  · exact hTd.comp (L.symm.differentiable.comp
      (differentiable_id.add_const (- -L (T (e x))))).differentiableOn fun z hz => hz
  · show T' (e x) = 0
    rw [hT', add_neg_cancel]
  · have hyO : e y ∈ O := hTO hy.2
    obtain ⟨hyt, hyw, hyU, hyk⟩ := hO _ hyO
    have hyr : IsRows y.1 (ρ (e y)) := by
      have h1 := hσr _ hyt
      rw [e.left_inv hy.1] at h1
      exact h1.pairDualRows hyw
    have hy₁ : (g (ρ (e y))).1 = 0 := ((Set.ext_iff.1 hSU _).1 ⟨⟨y.1, y.2, hyr⟩, hyU⟩).2
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    show y ∈ D ↔ ∃ j, T' (e y) (E (Sum.inl j)) = 0
    simp only [hT'j]
    constructor
    · intro hyD
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1
        ((Set.ext_iff.1 hDU _).1 ⟨⟨y.1, ⟨y, hyD, rfl⟩, hyr⟩, hyU⟩).2.2
      exact ⟨⟨k, not_imp_not.1 (hyk k) hk⟩, hk⟩
    · rintro ⟨j, hj⟩
      obtain ⟨⟨_, ⟨y', hy', rfl⟩, h1⟩, -⟩ := (Set.ext_iff.1 hDU _).2
        ⟨hyU, hy₁, Finset.prod_eq_zero (Finset.mem_univ j.1) hj⟩
      rwa [← Subtype.ext (IsRows.eq h1 hyr)]

section Component

variable {X : SmoothProjectiveVariety} {c : ConnectedComponents X.points}

/-- The restriction of a chart of a variety to a component that contains the point `x`. -/
def componentChart (x : Component X c)
    (e : OpenPartialHomeomorph X.points (Fin (componentDim X c) → ℂ)) :
    OpenPartialHomeomorph (Component X c) (Fin (componentDim X c) → ℂ) :=
  haveI : Nonempty (Component X c) := ⟨x⟩
  (Component.isOpenEmbedding_toPoint.toOpenPartialHomeomorph
    (Component.toPoint : Component X c → X.points)).trans e

/-- The inverse of the restriction of a chart is that of the chart. -/
theorem toPoint_componentChart_symm {x : Component X c}
    {e : OpenPartialHomeomorph X.points (Fin (componentDim X c) → ℂ)}
    {z : Fin (componentDim X c) → ℂ} (hz : z ∈ (componentChart x e).target) :
    ((componentChart x e).symm z).toPoint = e.symm z := by
  have h : e ((componentChart x e).symm z).toPoint = z := (componentChart x e).right_inv hz
  have h1 : ((componentChart x e).symm z).toPoint ∈ e.source :=
    ((componentChart x e).map_target hz).2
  rw [← e.left_inv h1]
  exact congrArg e.symm h

variable {e e' : OpenPartialHomeomorph X.points (Fin (componentDim X c) → ℂ)}

/-- The changes between restrictions of holomorphic charts are holomorphic. -/
theorem differentiableOn_componentChart (he : IsHolomorphicChart e) (he' : IsHolomorphicChart e')
    (x y : Component X c) : DifferentiableOn ℂ (componentChart y e' ∘ (componentChart x e).symm)
      ((componentChart x e).target ∩
        (componentChart x e).symm ⁻¹' (componentChart y e').source) := by
  refine ((hasHolomorphicRows_id.differentiableOn continuous_id he he').mono
    fun z hz => ⟨hz.1.1, ?_⟩).congr fun z hz => ?_
  · have h : ((componentChart x e).symm z).toPoint ∈ e'.source := hz.2.2
    rwa [toPoint_componentChart_symm hz.1] at h
  · show e' ((componentChart x e).symm z).toPoint = e' (e.symm z)
    rw [toPoint_componentChart_symm hz.1]

/-- The charts of a component in complex coordinates. -/
theorem complexChartAt_eq_componentChart (x : Component X c) :
    complexChartAt (componentDim X c) x = componentChart x (complexChart x) := by
  refine OpenPartialHomeomorph.ext _ _ (fun y => ?_) (fun z => ?_) ?_
  · exact (realCoordinates (componentDim X c)).symm_apply_apply _
  · exact congrArg (componentChart x (complexChart x)).symm
      ((realCoordinates (componentDim X c)).symm_apply_apply z)
  · rfl

/-- The restriction of a holomorphic chart to a component is a complex chart. -/
theorem isComplexChart_componentChart (x : Component X c) (he : IsHolomorphicChart e) :
    IsComplexChart (componentChart x e) where
  differentiableOn_symm y := by
    rw [complexChartAt_eq_componentChart]
    exact differentiableOn_componentChart he (isHolomorphicChart_complexChart y) x y
  differentiableOn_coe y := by
    rw [complexChartAt_eq_componentChart]
    exact differentiableOn_componentChart (isHolomorphicChart_complexChart y) he y x

/-- **Crossing charts of a smooth projective variety**, centred at a given point. -/
theorem exists_isCrossingChart {D : Set X.points} (hD : IsNormalCrossing D) (x : Component X c) :
    ∃ (e : OpenPartialHomeomorph (Component X c) (Fin (componentDim X c) → ℂ))
      (T : Finset (Fin (componentDim X c))),
        IsCrossingChart (Component.toPoint ⁻¹' D) e T ∧ x ∈ e.source ∧ e x = 0 := by
  obtain ⟨e, T, he, hx, hx0, hT⟩ := exists_isHolomorphicChart_crossing hD
    (isHolomorphicChart_complexChart x) (mem_complexChart_source x)
  exact ⟨componentChart x e, T, ⟨isComplexChart_componentChart x he, fun y hy => hT _ hy.2⟩,
    ⟨mem_univ _, hx⟩, hx0⟩

/-- **A normal crossings divisor of a smooth projective variety is one on each component.** -/
theorem isNormalCrossings_component {D : Set X.points} (hD : IsNormalCrossing D)
    (c : ConnectedComponents X.points) :
    IsNormalCrossings (componentDim X c) (Component.toPoint ⁻¹' D : Set (Component X c)) :=
  fun x => by
    obtain ⟨e, T, he, hx, -⟩ := exists_isCrossingChart hD x
    exact ⟨e, T, he, hx⟩

end Component

end FurtherNotions.DeligneWeight
