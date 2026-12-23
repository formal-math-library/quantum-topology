/-
The longitude words of a string link are Milnor words of its closure.
-/
import Canon.Lemmas.ComplementaryLemmas.MilnorSelfLinking
import Canon.Lemmas.Checks.Knot.Proofs.MilnorLinkingNumber
import Canon.Lemmas.Checks.StringLinkClosure.Arc
import Canon.Lemmas.Knot.MeridianConj

/-!
# The longitude words of a string link and of its closure

The strings of a string link close up to the components of a link in the 3-sphere.  The words that
represent the longitudes of the strings represent those of the components, with the meridians in
the bottom face as meridians of the link.  So the Milnor invariants of the string link are those of
its closure, modulo the indeterminacy of the closure.

## Main results

* `Checks.StringLinkClosure.isMilnorWords_closure`: the longitude words.
* `Checks.StringLinkClosure.milnorMu_closure_modEq`: the Milnor invariants.
-/

open Set Real DiscStringLink Metric Topology FundamentalGroup MulOpposite
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.StringLinkClosure

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- Congruence modulo a term of the lower central series does not depend on the order in which
products are written. -/
theorem inv_mul_mem_of_op {G : Type*} [Group G] {g l : G} {k : ℕ}
    (h : (op g)⁻¹ * op l ∈ (⊤ : Subgroup Gᵐᵒᵖ).lowerCentralSeries k) :
    g⁻¹ * l ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
  have h1 := Subgroup.mem_map_of_mem (MulEquiv.inv' G).symm.toMonoidHom h
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _
    (MulEquiv.inv' G).symm.surjective] at h1
  have h2 : l * g⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries k := inv_mem_iff.1 h1
  exact (Subgroup.Normal.mem_comm_iff inferInstance).1 h2

/-- A homomorphism to the integers that counts the meridian of a longitude and kills the longitude
removes the powers of the meridian from a congruence for a word with exponent sum zero. -/
theorem inv_mul_mem_of_count {G : Type*} [Group G] {mer : Fin n → G} {l : G} {j : Fin n}
    (χ : G →* Multiplicative ℤ)
    (hχ : ∀ i, χ (mer i) = Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) (hl : χ l = 1)
    {w : FreeGroup (Fin n)}
    (hw : FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w = 1)
    {k : ℕ} {m : ℤ} (h : (FreeGroup.lift (fun i => op (mer i)) w).unop⁻¹ * (l * mer j ^ m) ∈
      (⊤ : Subgroup G).lowerCentralSeries k) :
    (FreeGroup.lift (fun i => op (mer i)) w).unop⁻¹ * l ∈
      (⊤ : Subgroup G).lowerCentralSeries k := by
  have hsum : ∀ u, χ (FreeGroup.lift (fun i => op (mer i)) u).unop =
      FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) u := by
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one, unop_one, map_one]
    | of i => simpa using hχ i
    | inv_of i ih => rw [map_inv, map_inv, unop_inv, map_inv, ih]
    | mul a b ha hb => rw [map_mul, map_mul, unop_mul, map_mul, ha, hb, mul_comm]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subgroup.mem_top _
  have h2 := Subgroup.map_eq_one_of_mem_lowerCentralSeries χ hk h
  rw [map_mul, map_inv, hsum, hw, inv_one, one_mul, map_mul, hl, one_mul, map_zpow, hχ, if_pos rfl,
    ← ofAdd_zsmul, smul_eq_mul, mul_one] at h2
  rwa [show m = 0 from Multiplicative.ofAdd.injective h2, zpow_zero, mul_one] at h

/-- The loops of one string, read on a tube of the closure. -/
theorem exists_path_word (γ : DiscStringLink p) (T : Knot.Tube (link γ))
    {b : puncturedDisc (centres p)} {a : Fin n → C(I, ℂ)}
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc (centres p)) b)ᵐᵒᵖ}
    (he : IsMeridianHom a e) {k : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (h : IsZeroFramedLongitudeWord (centres p) b a γ.curve k j w) :
    ∃ q : Path (T.basePoint j) (face γ b),
      (link γ).IsMeridian j (FundamentalGroup.map (face γ) b (e (FreeGroup.of j)).unop) ∧
      (∃ m : ℤ, FundamentalGroup.map (face γ) b (e (FreeGroup.of j)).unop =
        fundamentalGroupMulEquivOfPath q (T.meridianClass j) ^ m) ∧
      ∃ m : ℤ, (FundamentalGroup.map (face γ) b (e w).unop)⁻¹ *
        (fundamentalGroupMulEquivOfPath q (T.parallelClass j) *
          fundamentalGroupMulEquivOfPath q (T.meridianClass j) ^ m) ∈
        (⊤ : Subgroup (FundamentalGroup (link γ).complement (face γ b))).lowerCentralSeries k := by
  obtain ⟨hb, ha, -, e', ι, K, τ, l, he', hι, hτ, h0, hends, hK, hl, -, hmem⟩ := h
  obtain rfl := LinkHomotopy.Plane.isMeridianHom_unique ha he' he
  obtain rfl : ι = bottom γ := ContinuousMap.ext fun z => Subtype.ext (hι z)
  choose τs hτs using LinkHomotopy.Plane.exists_isMeridianAt ha
  obtain ⟨v, q, hv0, hv1, hm, m, hlm⟩ :=
    exists_path_tube γ ha hb hτ ⟨h0, hends, hK⟩ (hτs j) T l hl
  have hle := (hτs j).homotopicIn_of_le ha hv0 hv1
  have hej := ((LinkHomotopy.Plane.isMeridianHom_iff ha hτs).1 he j).trans
    (LinkHomotopy.Plane.loopClass_eq hle)
  obtain ⟨hm1, hm2⟩ := hm (((LinkHomotopy.Plane.meridianPath (a j) (centres p j) v
    (ha.2.1 j).1).subtypeMk hle.mem_right).map (face γ).continuous) fun t => rfl
  refine ⟨q, ?_, ?_, m, ?_⟩
  · rw [hej]
    exact hm1
  · rw [hej]
    exact hm2
  · let f := FundamentalGroup.map (toComplement γ) (bottom γ b)
    have h1 := Subgroup.mem_map_of_mem f (inv_mul_mem_of_op hmem)
    rw [Subgroup.map_lowerCentralSeries] at h1
    have h2 := Subgroup.lowerCentralSeries_mono k le_top h1
    rw [map_mul, map_inv] at h2
    have h3 : FundamentalGroup.map (face γ) b (e' w).unop =
        f (FundamentalGroup.map (bottom γ) b (e' w).unop) := map_comp_apply _ _ _ _
    rw [h3]
    exact (congrArg (fun y => (f (FundamentalGroup.map (bottom γ) b (e' w).unop))⁻¹ * y ∈
      (⊤ : Subgroup (FundamentalGroup (link γ).complement (toComplement γ (bottom γ b)))
        ).lowerCentralSeries k) hlm).mp h2

/-- **The longitude words of a string link are Milnor words of its closure.** -/
theorem isMilnorWords_closure (γ : DiscStringLink p) {b : puncturedDisc (centres p)}
    {a : Fin n → C(I, ℂ)} {k : ℕ} {w : Fin n → FreeGroup (Fin n)}
    (h : ∀ j, IsZeroFramedLongitudeWord (centres p) b a γ.curve k j (w j)) :
    Knot.IsMilnorWords (fun i θ => Manifold3.complexSphereHomeomorph (γ.closure i θ))
      (k + 1) w := by
  rw [show (fun i θ => Manifold3.complexSphereHomeomorph (γ.closure i θ)) = fun i => link γ i from
    funext fun i => funext fun θ => (link_apply γ i θ).symm]
  obtain ⟨T, hz, hT, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere (link γ)
    isOpen_univ (subset_univ _)
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j₀⟩⟩
  · exact ⟨face γ b, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨e, he⟩ := LinkHomotopy.Plane.exists_isMeridianHom (h j₀).2.1
  choose q hM hm hl using fun j => exists_path_word γ T he (h j)
  let mer := fun i => fundamentalGroupMulEquivOfPath (q i) (T.meridianClass i)
  let lon := fun i => fundamentalGroupMulEquivOfPath (q i) (T.parallelClass i)
  have hP : Knot.IsPeripheralSystem (fun i => link γ i) mer lon :=
    Checks.MilnorLinking.isPeripheralSystem_tube T hz hT _ q
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → FundamentalGroup (link γ).complement (face γ b) →*
      Multiplicative ℤ, ∀ i, (∀ l, χ i (mer l) = Multiplicative.ofAdd (if l = i then 1 else 0)) ∧
        χ i (lon i) = 1 := by
    choose χ h1 h2 using ComplementaryLemmas.MilnorSelfLinking.exists_count hP
    exact ⟨χ, fun i => ⟨fun l => (h1 i l).trans (by simp [Pi.single_apply, eq_comm]), h2 i⟩⟩
  have hmer : ∀ i, FundamentalGroup.map (face γ) b (e (FreeGroup.of i)).unop = mer i := fun i => by
    obtain ⟨m, h1⟩ := hm i
    obtain ⟨u, h2⟩ := Knot.Link.IsMeridian.exists_conj (g := mer i) ⟨T, hT, q i, rfl⟩ (hM i)
    have h3 := congrArg (χ i) (h1.symm.trans h2)
    rw [map_zpow, map_mul, map_mul, map_inv, mul_inv_cancel_comm, (hχ i).1, if_pos rfl,
      ← ofAdd_zsmul, smul_eq_mul, mul_one] at h3
    rw [h1, show m = 1 from Multiplicative.ofAdd.injective h3, zpow_one]
  have hlift : FreeGroup.lift (fun i => op (mer i)) = (FundamentalGroup.map (face γ) b).op.comp e :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of, ← hmer]
      rfl
  refine ⟨face γ b, mer, lon, hP, fun j => ?_⟩
  obtain ⟨m, h1⟩ := hl j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hexp, -⟩ := h j
  refine inv_mul_mem_of_count (χ j) (hχ j).1 (hχ j).2 hexp (m := m) ?_
  rw [hlift]
  exact h1

/-- **The Milnor invariants of a string link are those of its closure**, modulo the indeterminacy of
the closure. -/
theorem milnorMu_closure_modEq (γ : DiscStringLink p) {b : puncturedDisc (centres p)}
    {a : Fin n → C(I, ℂ)} {J : List (Fin n)} {j : Fin n} {μ : ℤ}
    (h : IsMilnorInvariant (centres p) b a γ.curve J j μ) {q : ℕ} (hq : J.length + 1 ≤ q)
    {w : Fin n → FreeGroup (Fin n)} (hw : Knot.IsMilnorWords
      (fun i θ => Manifold3.complexSphereHomeomorph (γ.closure i θ)) q w) :
    Knot.milnorMu w (J ++ [j]) ≡ μ [ZMOD Knot.milnorDelta w (J ++ [j])] := by
  obtain ⟨hJ, u, hu, rfl⟩ := h
  choose v hv using fun i => LinkHomotopy.exists_isZeroFramedLongitudeWord b hu.1 hu.2.1 hu.2.2.1 i
    J.length
  have hv' := isMilnorWords_closure γ (w := Function.update v j u) fun i => by
    rcases eq_or_ne i j with rfl | hi
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hi]
      exact hv i
  have hlen : 0 < J.length := List.length_pos_iff.2 hJ
  have h2 : 2 ≤ (J ++ [j]).length := by
    rw [List.length_append, List.length_singleton]
    omega
  have hT : Knot.IsTameLink (fun i θ => Manifold3.complexSphereHomeomorph (γ.closure i θ)) := by
    rw [show (fun i θ => Manifold3.complexSphereHomeomorph (γ.closure i θ)) = fun i => link γ i from
      funext fun i => funext fun θ => (link_apply γ i θ).symm]
    exact Knot.isTameLink_link (link γ)
  have e : Knot.milnorMu (Function.update v j u) (J ++ [j]) =
      (FreeAlgebra.basisFreeMonoid ℤ (Fin n)).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin n)) J.length
          (FreeGroup.magnus ℤ (Fin n) u : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin n))))
        (FreeMonoid.ofList J) := by
    rw [Knot.milnorMu, dif_pos h2]
    simp only [List.getLast_append_singleton, List.dropLast_concat, List.length_append,
      List.length_singleton, Nat.add_sub_cancel, Function.update_self]
  rw [← e]
  exact (Knot.milnorMu_well_defined_proved _ hT (J ++ [j]) h2 q (J.length + 1) (by simpa) (by simp)
    w _ hw hv').2

end Checks.StringLinkClosure
