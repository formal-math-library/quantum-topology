/-
The contragredient of an integrable module of affine `sl N` is the module of the dual weight.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Unique
import Canon.Lemmas.ConformalBlock.Integrable.Finite
import Canon.Lemmas.ConformalBlock.Sewing.Irreducible
import Canon.Lemmas.ConformalBlock.Sewing.LevelModule
import Canon.Lemmas.ConformalBlock.Sewing.LowestWeight

/-!
# The contragredient of an integrable module of affine `sl N`

Away from the critical level an irreducible module of affine `sl N` with a highest weight vector
and locally nilpotent root loops is graded by energy with finite-dimensional levels.  Its graded
contragredient is the irreducible highest weight module whose values on the simple coroots are
those of the module in reverse order, the weight `-w₀ λ`.  So the irreducible modules of a weight
and of its dual are paired by a form for which the mode `m` is minus the transpose of the mode
`-m`, as the sewing of conformal blocks requires.

## Main results

* `LieAlgebra.AffineLaurent.exists_grading_sl`: the energy grading.
* `LieAlgebra.AffineLaurent.exists_dual_highestWeight_sl`: the contragredient.
* `LieAlgebra.AffineLaurent.exists_linearEquiv_boundedDual_sl`: the invariant duality.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M)

/-- The mode of index `0` is the constant loop. -/
theorem modeMap_zero_apply (x : sl (Fin (n + 2)) ℂ) :
    modeMap ρ 0 x = ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) := by
  simp [modeMap]

variable {v : M}
  (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (hℓ : ℓ + (n + 2 : ℕ) ≠ 0)
  (hv : v ≠ 0)
  (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
    ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
  (hupper : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
    ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
  (hirr : ∀ W : Submodule ℂ M, (∀ u, ∀ w ∈ W, ρ.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤)
  (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0)

include htr hℓ hv hpos hupper hirr hnil

/-- **The energy grading** of an irreducible highest weight module with locally nilpotent root
loops away from the critical level. -/
theorem exists_grading_sl
    (hweight : ∀ i : Fin (n + 1), ∃ c : ℂ, ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = c • v) :
    ∃ (hρ : IsSmoothModule ρ) (G : (currents ρ hρ).Grading), v ∈ G.level 0 ∧
      (∀ d, (G.level d).FG) ∧ G.level 0 = (currents ρ hρ).singularVectors ∧
      (∀ U ≤ G.level 0, (∀ x, ∀ w ∈ U, modeMap ρ 0 x w ∈ U) → U = ⊥ ∨ U = G.level 0) ∧
      ∀ d, 0 < d → G.level d ≤
        ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ (-k)) ⊤ (G.level (d - k)) := by
  obtain rfl : κ = (sl (Fin (n + 2)) ℂ).matrixTraceForm :=
    LinearMap.ext fun X => LinearMap.ext fun Y =>
      (htr X Y).trans (LieSubalgebra.matrixTraceForm_apply ..).symm
  have hρ := isSmoothModule_of_irreducible ρ hv hpos hirr
  let b := Module.Free.chooseBasis ℂ (sl (Fin (n + 2)) ℂ)
  classical
  set J := currents ρ hρ
  have hmode : ∀ x, J.mode 0 x = ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) := modeMap_zero_apply ρ
  let B : Submodule ℂ (sl (Fin (n + 2)) ℂ) :=
    (Submodule.span ℂ {v}).comap ((LinearMap.applyₗ v).comp (J.mode 0))
  have hB : ∀ x ∈ B, ∃ c : ℂ, J.mode 0 x v = c • v := fun x hx =>
    (Submodule.mem_span_singleton.1 hx).imp fun c hc => hc.symm
  have hdiag : diagonalPart (n + 2) ≤ B :=
    diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hweight i
      exact Submodule.mem_span_singleton.2 ⟨c, by simp [hmode, hc]⟩))
  have hproj : ∀ i, slProjection (Matrix.single i i (1 : ℂ)) ∈ diagonalPart (n + 2) := fun i a c hac => by
    simp [slProjection, Matrix.single_apply, hac]; grind
  choose l hl using fun i => hB _ (hdiag (hproj i))
  have hkill : ∀ m, 0 < m → ∀ x, J.mode m x v = 0 := fun m hm x =>
    hpos _ x fun j hj => HahnSeries.coeff_single_of_ne (by omega)
  have hcas := sum_apply_highestWeight (J.mode 0) (fun x y => by simpa using J.commutator 0 0 x y)
    (v := v) (l := l)
    (fun i j hij => by
      have h : slProjection (Matrix.single i j (1 : ℂ)) = single i j hij.ne (1 : ℂ) :=
        Subtype.ext (by simp [slProjection, Matrix.trace_single_eq_of_ne _ _ _ hij.ne])
      rw [hmode, h]
      exact hupper i j hij.ne hij) hl b
  have hstable : ∃ V : Submodule ℂ M, V.FG ∧ v ∈ V ∧ ∀ x, ∀ w ∈ V, J.mode 0 x w ∈ V := by
    obtain ⟨V, hfg, hvV, hV⟩ := exists_fg_stable ρ hpos (b := B)
      (fun x hx => by simpa [hmode] using hB x hx)
      (fun p : {p : Fin (n + 2) × Fin (n + 2) // p.2 < p.1} =>
        single p.1.1 p.1.2 p.2.ne' (1 : ℂ)) (by
        refine eq_top_iff.2 (diagonalPart_sup_span_single_eq_top.ge.trans (sup_le
          (le_sup_of_le_left hdiag) (Submodule.span_le.2 ?_)))
        rintro _ ⟨⟨⟨a, c⟩, h⟩, rfl⟩
        rcases lt_or_gt_of_ne h with hlt | hgt
        · exact Submodule.mem_sup_left (by
            simp [B, hmode, hupper a c h hlt, Submodule.mem_comap])
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(a, c), hgt⟩, rfl⟩))
      fun p w => by
        have h := hnil p.1.1 p.1.2 p.2.ne' 0 w
        rwa [rootLoop_zero] at h
    exact ⟨V, hfg, hvV, fun x w hw =>
      hV _ (fun k hk => HahnSeries.coeff_single_of_ne hk.ne) x w hw⟩
  obtain ⟨G, hv0, hfg, -, h0, hsimple, hspan⟩ := J.exists_irreducible_grading
    (L := J.sugawara traceForm_nondegenerate b hκs ((n + 2 : ℕ) : ℂ) 0) hv
    (fun m x => by
      simpa using J.sugawara_commutator traceForm_nondegenerate b hκs hκ
        (sum_lie_lie_dualBasis_trace b) hℓ 0 m x)
    ((J.sugawara_zero_apply traceForm_nondegenerate b hκs hkill).trans (by rw [hcas, smul_smul]))
    hkill hstable fun S hS =>
      hirr S fun u w hw => apply_mem_of_loop_apply_mem ρ
        (fun c x w hw => by
          obtain ⟨k₀, hk₀⟩ := hρ w
          rw [loop_apply_eq_sum ρ (N := k₀) (lo := c.order) (hi := k₀) (fun d hd => hk₀ d x hd)
            (fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk) (by omega)]
          exact sum_mem fun k _ => S.smul_mem _ (hS k x w hw)) u hw
  exact ⟨hρ, G, hv0, hfg, h0, hsimple, hspan⟩

omit htr hℓ hpos hirr in
/-- The zero modes on the level `0` have a highest weight form of the dual weight. -/
theorem exists_dual_vector {hρ : IsSmoothModule ρ} (G : (currents ρ hρ).Grading)
    (hv0 : v ∈ G.level 0)
    (hsimple : ∀ U ≤ G.level 0, (∀ x, ∀ w ∈ U, modeMap ρ 0 x w ∈ U) → U = ⊥ ∨ U = G.level 0)
    (a : Fin (n + 1) → ℕ)
    (hwt : ∀ i : Fin (n + 1), ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = (a i : ℂ) • v) :
    ∃ ψ ∈ G.dualLevel 0, ψ ≠ 0 ∧
      (∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j → ψ ∘ₗ modeMap ρ 0 (single i j h (1 : ℂ)) = 0) ∧
      ∀ i : Fin (n + 1), ψ ∘ₗ modeMap ρ 0 (singleSubSingle i.castSucc i.succ (1 : ℂ)) =
        (-(a i.rev : ℂ)) • ψ := by
  have hlev : ∀ x, ∀ w ∈ G.level 0, modeMap ρ 0 x w ∈ G.level 0 := fun x w hw => by
    have h := G.mode_mem 0 x 0 w hw
    rwa [sub_zero] at h
  let R : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (G.level 0) :=
    { toFun := fun x => (modeMap ρ 0 x).restrict (hlev x)
      map_add' := fun x y => LinearMap.ext fun w => Subtype.ext (by simp)
      map_smul' := fun c x => LinearMap.ext fun w => Subtype.ext (by simp)
      map_lie' := fun {x y} => LinearMap.ext fun w => Subtype.ext (by
        have h := LinearMap.congr_fun ((currents ρ hρ).commutator 0 0 x y) w.1
        simp [currents] at h
        simpa [LieRing.of_associative_ring_bracket] using h.symm) }
  have hR : ∀ x (w : G.level 0), (R x w : M) = ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) w :=
    fun x w => LinearMap.congr_fun (modeMap_zero_apply ρ x) w.1
  let l : Fin (n + 2) → ℂ := fun i => ∑ j : Fin (n + 1), if (i : ℕ) ≤ j then (a j : ℂ) else 0
  have hl : ∀ i : Fin (n + 1), l i.castSucc - l i.succ = a i := fun i => by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)]
    · simp
    · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases Nat.lt_or_gt_of_ne this with h | h
      · rw [if_neg (by omega), if_neg (by omega), sub_zero]
      · rw [if_pos (by omega), if_pos (by omega), sub_self]
  have hsum : ∀ (c : Fin (n + 2) → ℂ) (i : Fin (n + 1)),
      ∑ k, c k * (singleSubSingle i.castSucc i.succ (1 : ℂ)).1 k k =
        c i.castSucc - c i.succ := fun c i => by
    simp [Matrix.single_apply, mul_sub, Finset.sum_sub_distrib]
  let w₀ : G.level 0 := ⟨v, hv0⟩
  let T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] G.level 0 := (LinearMap.applyₗ w₀).comp R.toLinearMap
  let T' : sl (Fin (n + 2)) ℂ →ₗ[ℂ] G.level 0 :=
    (diagonalForm l).smulRight w₀
  have hwtR : ∀ X ∈ diagonalPart (n + 2), R X w₀ = (∑ k, l k * X.1 k k) • w₀ := by
    have hle : diagonalPart (n + 2) ≤ LinearMap.eqLocus T T' :=
      diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine Subtype.ext ((hR _ w₀).trans ((hwt i).trans ?_))
        simp [T', w₀, diagonalForm_singleSubSingle, hl]))
    exact fun X hX => hle hX
  have hnilR : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (w : G.level 0),
      ∃ k, (R (single i j h (1 : ℂ)) ^ k) w = 0 := fun i j h w => by
    obtain ⟨k, hk⟩ := hnil i j h 0 w.1
    refine ⟨k, Subtype.ext ?_⟩
    rw [rootLoop_zero] at hk
    rw [Submodule.coe_zero, ← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hR, ih]
  have hsimpleR : ∀ U : Submodule ℂ (G.level 0), (∀ X, ∀ w ∈ U, R X w ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    refine (hsimple (U.map (G.level 0).subtype) (Submodule.map_subtype_le _ _) ?_).imp
      (fun h => Submodule.map_injective_of_injective (G.level 0).injective_subtype
        (h.trans (Submodule.map_bot _).symm))
      (fun h => Submodule.map_injective_of_injective (G.level 0).injective_subtype
        (h.trans (Submodule.map_subtype_top _).symm))
    rintro x _ ⟨w, hw, rfl⟩
    exact ⟨R x w, hU x w hw, rfl⟩
  have hdom : ∀ i j : Fin (n + 2), (j : ℕ) = i + 1 → ∃ m : ℕ, l i - l j = m := fun i j hij => by
    refine ⟨a ⟨i, by omega⟩, ?_⟩
    have h := hl ⟨i, by omega⟩
    rwa [show (⟨i, by omega⟩ : Fin (n + 1)).castSucc = i from rfl,
      show (⟨i, by omega⟩ : Fin (n + 1)).succ = j from Fin.ext hij.symm] at h
  obtain ⟨φ₀, hφ₀, hφup, hφwt⟩ := exists_dual_highestWeight R hnilR hsimpleR l hdom
    (fun h => hv (congrArg Subtype.val h))
    (fun i j h hij => Subtype.ext ((hR _ w₀).trans (hupper i j h hij))) hwtR
  obtain ⟨ψ, hψ, hψ0⟩ := G.exists_extend 0 φ₀
  have key : ∀ x (c : ℂ), φ₀ ∘ₗ R x = c • φ₀ → ψ ∘ₗ modeMap ρ 0 x = c • ψ := fun x c hc =>
    G.ext_level fun d w hw => by
      rcases eq_or_ne d 0 with rfl | hd
      · have h := LinearMap.congr_fun hc ⟨w, hw⟩
        rw [LinearMap.comp_apply, LinearMap.smul_apply, ← hψ0, ← hψ0] at h
        exact h
      · have hm := G.mode_mem 0 x d w hw
        rw [sub_zero] at hm
        rw [LinearMap.comp_apply, LinearMap.smul_apply, hψ _ hd w hw, smul_zero]
        exact hψ d hd _ hm
  refine ⟨ψ, hψ, fun h => hφ₀ (LinearMap.ext fun w => by rw [← hψ0, h]; rfl),
    fun i j h hij => ?_, fun i => ?_⟩
  · rw [key _ 0 (by rw [hφup i j h hij, zero_smul]), zero_smul]
  · rw [key _ _ (hφwt _ (singleSubSingle_mem_diagonalPart _ _))]
    congr 1
    rw [hsum (fun k => l k.rev), Fin.rev_castSucc, Fin.rev_succ, ← hl, neg_sub]

/-- **The contragredient is the highest weight module of the dual weight**: an irreducible
smooth module with a highest weight vector whose value on the coroot `i` is `a (rev i)`. -/
theorem exists_dual_highestWeight_sl (a : Fin (n + 1) → ℕ)
    (hwt : ∀ i : Fin (n + 1), ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = (a i : ℂ) • v) :
    ∃ (hρ : IsSmoothModule ρ) (G : (currents ρ hρ).Grading)
      (σ : LevelModule hκ hκs ℓ G.boundedDual) (φ : G.boundedDual),
      (∀ d, (G.level d).FG) ∧
      (∀ d, 0 < d → G.level d ≤
        ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ (-k)) ⊤ (G.level (d - k))) ∧
      (∀ m x (ψ : G.boundedDual) w, (modeMap σ m x ψ : Module.Dual ℂ M) w =
        -(ψ : Module.Dual ℂ M) (modeMap ρ (-m) x w)) ∧
      φ ≠ 0 ∧
      (∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
        σ.toLieHom (loop hκ hκs (f ⊗ₜ x)) φ = 0) ∧
      (∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
        σ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) φ = 0) ∧
      (∀ i : Fin (n + 1), σ.toLieHom
        (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) φ =
          (a i.rev : ℂ) • φ) ∧
      ∀ W : Submodule ℂ G.boundedDual, (∀ u, ∀ ψ ∈ W, σ.toLieHom u ψ ∈ W) → W = ⊥ ∨ W = ⊤ := by
  obtain ⟨hρ, G, hv0, hfg, h0, hsimple, hspan⟩ := exists_grading_sl ρ htr hℓ hv hpos hupper hirr
    hnil fun i => ⟨_, hwt i⟩
  obtain ⟨ψ, hψ, hψne, hψup, hψwt⟩ :=
    exists_dual_vector ρ hv hupper hnil G hv0 hsimple a hwt
  obtain ⟨σ, hsm, -, hσ⟩ := G.contragredient.exists_levelModule hκ hκs
  have hσm : ∀ m x (χ : G.boundedDual) w, (modeMap σ m x χ : Module.Dual ℂ M) w =
      -(χ : Module.Dual ℂ M) (modeMap ρ (-m) x w) := fun m x χ w => by
    rw [hσ]
    rfl
  have hzero : ∀ x (c : ℂ), ψ ∘ₗ modeMap ρ 0 x = c • ψ →
      σ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) ⟨ψ, G.dualLevel_le 0 hψ⟩ =
        (-c) • (⟨ψ, G.dualLevel_le 0 hψ⟩ : G.boundedDual) := fun x c hc => by
    refine Subtype.ext (LinearMap.ext fun w => ?_)
    have h := LinearMap.congr_fun hc w
    rw [LinearMap.comp_apply] at h
    rw [← modeMap_zero_apply, hσm, neg_zero, h, Submodule.coe_smul, neg_smul, LinearMap.neg_apply]
  refine ⟨hρ, G, σ, ⟨ψ, G.dualLevel_le 0 hψ⟩, hfg, hspan, hσm,
    fun h => hψne (congrArg Subtype.val h), fun f x hf => ?_, fun i j h hij => ?_,
    fun i => ?_, fun W hW => ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hsm ⟨ψ, G.dualLevel_le 0 hψ⟩
    rw [loop_apply_eq_sum σ (fun d hd => hk₀ d x hd) (lo := 1) (hi := k₀)
      (fun k hk => hf k (by omega)) (by omega)]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    refine smul_eq_zero_of_right _ (Subtype.ext (G.ext_level fun d w hw => ?_))
    rw [hσm, Submodule.coe_zero, LinearMap.zero_apply, neg_eq_zero]
    rcases lt_or_ge d 0 with hd | hd
    · rw [G.level_neg d hd, Submodule.mem_bot] at hw
      rw [hw, map_zero, map_zero]
    · exact hψ _ (by omega : d - -k ≠ 0) _ (G.mode_mem (-k) x d w hw)
  · rw [hzero _ 0 (by rw [hψup i j h hij, zero_smul]), neg_zero, zero_smul]
  · rw [hzero _ _ (hψwt i), neg_neg]
  · refine G.contragredient_irreducible hfg h0 hsimple hspan fun m x χ hχ => ?_
    have h : modeMap σ m x χ ∈ W := hW _ χ hχ
    rwa [hσ] at h

/-- **The invariant duality.**  The irreducible highest weight module of the dual weight is the
graded dual of the module, the mode `m` of one being minus the transpose of the mode `-m` of the
other. -/
theorem exists_linearEquiv_boundedDual_sl {M' : Type*} [AddCommGroup M'] [Module ℂ M']
    (ρ' : LevelModule hκ hκs ℓ M') (a : Fin (n + 1) → ℕ)
    (hwt : ∀ i : Fin (n + 1), ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = (a i : ℂ) • v)
    {v' : M'} (hv' : v' ≠ 0)
    (hpos' : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ'.toLieHom (loop hκ hκs (f ⊗ₜ x)) v' = 0)
    (hupper' : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ'.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v' = 0)
    (hwt' : ∀ i : Fin (n + 1), ρ'.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v' = (a i.rev : ℂ) • v')
    (hirr' : ∀ W : Submodule ℂ M', (∀ u, ∀ w ∈ W, ρ'.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (hρ : IsSmoothModule ρ) (G : (currents ρ hρ).Grading) (e : M' ≃ₗ[ℂ] G.boundedDual),
      (∀ d, (G.level d).FG) ∧
      ∀ m x w' w, (e (modeMap ρ' m x w') : Module.Dual ℂ M) w =
        -(e w' : Module.Dual ℂ M) (modeMap ρ (-m) x w) := by
  obtain ⟨hρ, G, σ, φ, hfg, -, hσm, hφ, hφpos, hφupper, hφwt, hσirr⟩ :=
    exists_dual_highestWeight_sl ρ htr hℓ hv hpos hupper hirr hnil a hwt
  obtain ⟨e, he, -⟩ := exists_linearEquiv_highestWeight_sl ρ' σ htr hℓ
    (fun i => (a i.rev : ℂ)) hv' hφ hpos' hφpos hupper' hφupper hwt' hφwt hirr' hσirr
  refine ⟨hρ, G, e, hfg, fun m x w' w => ?_⟩
  rw [← hσm]
  exact congrArg (fun χ : G.boundedDual => (χ : Module.Dual ℂ M) w) (he _ w')

end LieAlgebra.AffineLaurent
