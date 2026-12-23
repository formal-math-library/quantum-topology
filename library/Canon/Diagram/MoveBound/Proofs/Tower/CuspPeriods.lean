/-
The periods of an equivariant map of a torus to the link of a cusp.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspLink
import Canon.Diagram.MoveBound.Proofs.Tower.PieceFrame
import Mathlib.Topology.Homotopy.Lifting

/-!
# The periods of a map to the link of a cusp

A map of a torus into the link of a cusp that lifts to the points where the cusp weighs one half,
the translations going bijectively to the stabiliser of the cusp, is bijective on periods in every
chart of the link: the chart and the lifts are two descriptions of the universal cover of the
link, so their groups of deck transformations agree.

## Main results

* `LowDimensionalTopology.Tower.existsUnique_period`: the periods are bijective.
-/

open Set Filter Topology Pointwise Hyperbolic Complex Manifold3.Straighten
open scoped Classical MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

section Label

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V} {q : Set G → V}
  {A : Set G}

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- Where a cusp label weighs one half no cusp label weighs more. -/
theorem mem_truncatedRegion_of_eq_half (hA : A ∈ labels B '' C) (hAi : A.Infinite) {x : V}
    (hx : x ∈ C) (hw : starWeight B τ C q A x = 1 / 2) : x ∈ truncatedRegion B τ C q :=
  (h.mem_truncatedRegion_iff hx).2 fun A' hA' hAi' => by
    rcases (starWeight_nonneg A' x).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · rw [← h.eq_of_starWeight_pos hx hA hAi hAi' (by rw [hw]; norm_num) h0, hw]

/-- An element between two points of the level of a label keeps it. -/
theorem smul_eq_of_act_eq (hA : A ∈ labels B '' C) (hAi : A.Infinite) {x y : V} (hx : x ∈ C)
    (hy : y ∈ C) (hwx : starWeight B τ C q A x = 1 / 2) (hwy : starWeight B τ C q A y = 1 / 2)
    {g : G} (hg : actOnSlice ρ τ g x = y) : g • A = A :=
  (h.eq_of_starWeight_pos hy hA hAi hAi.smul_set (by rw [hwy]; norm_num)
    (by rw [← hg, h.starWeight_act g hx, hwx]; norm_num)).symm

/-- Elements that agree at a point of the truncated region are equal. -/
theorem eq_of_act_eq {x : V} (hx : x ∈ truncatedRegion B τ C q) {g g' : G}
    (hg : actOnSlice ρ τ g x = actOnSlice ρ τ g' x) : g = g' := by
  refine (eq_of_inv_mul_eq_one (h.eq_one_of_act_eq hx ?_)).symm
  rw [h.act_mul hx.1, hg, ← h.act_mul hx.1, inv_mul_cancel, h.act_one hx.1]

variable [Fintype (ChainOrbit (labels B '' C))]

/-- Two maps into the truncated region over one map, equal at a point, are equal. -/
theorem eq_of_developedPoint_eq {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {u w : Z → V} (hu : Continuous u) (hw : Continuous w)
    (huR : ∀ z, u z ∈ truncatedRegion B τ C q) (hwR : ∀ z, w z ∈ truncatedRegion B τ C q)
    (he : ∀ z, developedPoint B τ C q (u z) = developedPoint B τ C q (w z))
    {z₀ : Z} (h₀ : u z₀ = w z₀) : u = w := by
  have := h.isCoveringMap_developedPoint.eq_of_comp_eq
    (g₁ := fun z => (⟨u z, huR z⟩ : truncatedRegion B τ C q))
    (g₂ := fun z => ⟨w z, hwR z⟩) (hu.subtype_mk _) (hw.subtype_mk _)
    (funext fun z => Subtype.ext (he z)) z₀ (Subtype.ext h₀)
  exact funext fun z => congrArg Subtype.val (congrFun this z)

end IsDeveloped

end Label

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {α β : Fin k → ℂ} {m l : Fin k → S.Γ} {o : UpperHalfSpace}
  {C : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}

/-- The coordinates in the basis of the Gaussian integers. -/
def gaussianEquiv : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  Complex.basisOneI.equivFun.toContinuousLinearEquiv

/-- The fibres of the torus of the Gaussian integers. -/
theorem latticeTorus_gaussianEquiv {z w : ℂ} :
    latticeTorus gaussianEquiv z = latticeTorus gaussianEquiv w ↔
      ∃ a b : ℤ, z - w = a + b * I := by
  rw [latticeTorus_eq_iff, Fin.forall_fin_two]
  simp only [gaussianEquiv, LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equivFun_apply,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨-a, -b, Complex.ext (by simp [ha]) (by simp [hb])⟩
  · rintro ⟨a, b, hab⟩
    have h1 := congrArg Complex.re hab
    have h2 := congrArg Complex.im hab
    simp at h1 h2
    exact ⟨⟨-a, by push_cast; linarith⟩, -b, by push_cast; linarith⟩

/-- **The periods of a map of a torus to the link of a cusp are bijective.** -/
theorem existsUnique_period (hc : S.IsCuspCoordinates m l g α β)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ o) '' C))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ o) timeForm futureCone C q)
    (hcusp : ∀ x ∈ C, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g i)))
    {A : Set S.Γ} (hA : A ∈ labels (distanceForm S.Γ o) '' C) (hAi : A.Infinite)
    {d : LabelChain (labels (distanceForm S.Γ o) '' C)} (hd : d.1 = {A})
    {c : ℂ → ChainOrbit (labels (distanceForm S.Γ o) '' C) → ℝ} (hcc : Continuous c)
    (hcr : range c = cuspLink (chainComplex (labels (distanceForm S.Γ o) '' C)) d.orbit (1 / 2))
    (hci : ∀ z w, c z = c w ↔ ∃ a b : ℤ, z - w = a + b * I)
    {L : ℂ → Fin 4 → ℝ} (hLc : Continuous L)
    (hL : ∀ z, (L z ∈ C ∧ L z ∈ futureCone) ∧
      starWeight (distanceForm S.Γ o) timeForm C q A (L z) = 1 / 2)
    (π : ℤ × ℤ → S.Γ) (hπ : ∀ γ : S.Γ, γ • A = A → ∃! p, π p = γ)
    (hLπ : ∀ p : ℤ × ℤ,
      L (p.1 + p.2 * I) = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm (π p) (L 0))
    (f : C(ℂ, ℂ))
    (hf : ∀ z, c (f z) = developedPoint (distanceForm S.Γ o) timeForm C q (L z)) (a b : ℤ) :
    ∃! p : ℤ × ℤ, f (p.1 + p.2 * I) = f 0 + a + b * I := by
  let B := distanceForm S.Γ o
  set ρ := lorentzRep.comp S.Γ.subtype
  obtain ⟨e, s, hs, hsinj, hsurj, hiff⟩ := exists_levelChart hc h hcusp hA hAi
  let link := cuspLink (chainComplex (labels B '' C)) d.orbit (1 / 2)
  let F : ℂ → link := fun z => ⟨developedPoint B timeForm C q (s z),
    (h.markWeight_spec (hs z).1.1).1.modelPoint_mem,
    (h.developedPoint_orbit (hs z).1.1 (by rw [(hs z).2]; norm_num) hd).trans (hs z).2⟩
  have hFc : Continuous F := Continuous.subtype_mk
    (h.continuousOn_developedPoint.comp_continuous s.continuous fun z => (hs z).1) _
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨x, hx, hxw, hxy⟩ := h.exists_mem_level hAi hd y.2
    obtain ⟨z, rfl⟩ := hsurj x hx hxw
    exact ⟨z, Subtype.ext hxy⟩
  obtain ⟨hFcov, -⟩ :=
    exists_homeomorph_latticeTorus hFc hFs fun z w => Subtype.ext_iff.trans (hiff z w)
  let c' : ℂ → link := fun z => ⟨c z, hcr.subset (mem_range_self z)⟩
  have hc'c : Continuous c' := hcc.subtype_mk _
  obtain ⟨hccov, -⟩ := exists_homeomorph_latticeTorus (e := gaussianEquiv) hc'c (fun y => by
    obtain ⟨z, hz⟩ := hcr.symm.subset y.2
    exact ⟨z, Subtype.ext hz⟩) fun z w =>
      Subtype.ext_iff.trans ((hci z w).trans latticeTorus_gaussianEquiv.symm)
  -- the two charts differ by a bijection
  obtain ⟨z₁, hz₁⟩ := hFs (c' 0)
  obtain ⟨j, ⟨hj0, hjF⟩, -⟩ := hFcov.existsUnique_continuousMap_lifts ⟨c', hc'c⟩ 0 z₁ hz₁
  obtain ⟨k', ⟨hk0, hkc⟩, -⟩ := hccov.existsUnique_continuousMap_lifts ⟨F, hFc⟩ z₁ 0 hz₁.symm
  have hjz : ∀ w, F (j w) = c' w := fun w => congrFun hjF w
  have hkz : ∀ z, c' (k' z) = F z := fun z => congrFun hkc z
  have hkj : ∀ w, k' (j w) = w := congrFun (hccov.eq_of_comp_eq (k'.continuous.comp j.continuous)
    continuous_id (funext fun w => (hkz (j w)).trans (hjz w)) 0
    (by show k' (j 0) = 0; rw [hj0, hk0]))
  have hjk : ∀ z, j (k' z) = z := congrFun (hFcov.eq_of_comp_eq (j.continuous.comp k'.continuous)
    continuous_id (funext fun z => (hjz (k' z)).trans (hkz z)) z₁
    (by show j (k' z₁) = z₁; rw [hk0, hj0]))
  -- the lift is a translate of the lift through the charts
  have hM : ∀ z,
      developedPoint B timeForm C q (s (j (f z))) = developedPoint B timeForm C q (L z) :=
    fun z => (congrArg Subtype.val (hjz (f z))).trans (hf z)
  obtain ⟨η, hη⟩ := (h.developedPoint_eq_iff (hs _).1.1 (hL 0).1.1).1 (hM 0)
  have hηA := h.smul_eq_of_act_eq hA hAi (hs _).1.1 (hL 0).1.1 (hs _).2 (hL 0).2 hη
  have hLR : ∀ z, L z ∈ truncatedRegion B timeForm C q := fun z =>
    h.mem_truncatedRegion_of_eq_half hA hAi (hL z).1.1 (hL z).2
  have hsR : ∀ z, s z ∈ truncatedRegion B timeForm C q := fun z =>
    h.mem_truncatedRegion_of_eq_half hA hAi (hs z).1.1 (hs z).2
  have hlift : ∀ z, actOnSlice ρ timeForm η (s (j (f z))) = L z :=
    congrFun (h.eq_of_developedPoint_eq
      (continuous_subtype_val.comp ((h.continuous_act η).comp
        ((s.continuous.comp (j.continuous.comp f.continuous)).subtype_mk fun z => hsR _)))
      hLc (fun z => h.act_mem_truncatedRegion η (hsR _)) hLR
      (fun z => (h.developedPoint_act (hsR _).1 η).trans (hM z)) hη)
  set x₀ := s (j (f 0))
  -- the elements of the translations of the chart
  have hγ : ∀ n : ℤ × ℤ, ∃ γ : S.Γ, γ • A = A ∧
      actOnSlice ρ timeForm γ x₀ = s (j (f 0 + (n.1 + n.2 * I))) := by
    intro n
    have hcn : c (f 0 + (n.1 + n.2 * I)) = c (f 0) :=
      (hci _ _).2 ⟨n.1, n.2, add_sub_cancel_left _ _⟩
    have he : developedPoint B timeForm C q x₀ =
        developedPoint B timeForm C q (s (j (f 0 + (n.1 + n.2 * I)))) :=
      ((congrArg Subtype.val (hjz (f 0))).trans hcn.symm).trans
        (congrArg Subtype.val (hjz _)).symm
    obtain ⟨γ, hγ⟩ := (h.developedPoint_eq_iff (hs _).1.1 (hs _).1.1).1 he
    exact ⟨γ, h.smul_eq_of_act_eq hA hAi (hs _).1.1 (hs _).1.1 (hs _).2 (hs _).2 hγ, hγ⟩
  choose σ hσA hσ using hγ
  have hperiod : ∀ (p n : ℤ × ℤ), f (p.1 + p.2 * I) = f 0 + (n.1 + n.2 * I) →
      π p * η = η * σ n := fun p n hpn => by
    refine h.eq_of_act_eq (hsR (j (f 0))) ?_
    rw [h.act_mul (hsR _).1, h.act_mul (hsR _).1, hlift 0, ← hLπ, ← hlift, hpn, hσ]
  have hσinj : Function.Injective σ := fun n n' he => by
    have hsn := hσ n
    rw [he, hσ n'] at hsn
    have hw := congrArg k' (hsinj hsn)
    rw [hkj, hkj, add_right_inj] at hw
    exact Prod.ext (by simpa using (congrArg Complex.re hw).symm)
      (by simpa using (congrArg Complex.im hw).symm)
  have hconj : (η * σ (a, b) * η⁻¹) • A = A := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hηA.symm, hσA, hηA]
  obtain ⟨p, hp, huniq⟩ := hπ _ hconj
  -- each period of the torus goes to a period of the chart
  have hval : ∀ p : ℤ × ℤ, ∃ n : ℤ × ℤ, f (p.1 + p.2 * I) = f 0 + (n.1 + n.2 * I) := fun p => by
    have he : c (f (p.1 + p.2 * I)) = c (f 0) := by
      rw [hf, hf, hLπ, h.developedPoint_act (hL 0).1.1]
    obtain ⟨n₁, n₂, hn⟩ := (hci _ _).1 he
    exact ⟨(n₁, n₂), by rw [← hn]; ring⟩
  refine ⟨p, ?_, fun p' hp' => huniq p' ?_⟩
  · obtain ⟨n, hn⟩ := hval p
    have hn' := hperiod p n hn
    rw [hp, inv_mul_cancel_right, mul_right_inj] at hn'
    rw [show n = (a, b) from (hσinj hn').symm] at hn
    exact hn.trans (add_assoc _ _ _).symm
  · rw [← hperiod p' (a, b) (hp'.trans (add_assoc _ _ _)), mul_inv_cancel_right]

end LowDimensionalTopology.Tower
