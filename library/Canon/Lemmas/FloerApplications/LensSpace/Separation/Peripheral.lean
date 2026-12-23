/-
The abelianised group of a two-component link on the loops of its boundary tori.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# Boundary torus loops in the homology of a link complement

Let `ψ` send the meridians of a link `K₀ ∪ K₁` in the 3-sphere to the basis of `ℤ²`.  On a loop
that runs `a` times along the meridian and `b` times along the parallel of a positively oriented
tube of `K i` it takes the value `a eᵢ + b w`, where `w` is the value on the parallel; the
coordinate of `w` at the other component is the linking number, that at `i` vanishes if the
parallel is pushed off along a zero-framed tube.

## Main results

* `FarFloer.LensSpace.monoidHom_ext_isMeridian`: homomorphisms to an abelian group agree if they agree on
  a meridian of each component.
* `FarFloer.LensSpace.toAdd_monoidHom_torusLoop`: linearity on a boundary torus.
* `FarFloer.LensSpace.toAdd_monoidHom_parallelClass_of_ne`: the linking number.
* `FarFloer.LensSpace.toAdd_monoidHom_parallelClass_self`: zero framing.
-/

open scoped Manifold unitInterval
open Metric Set FundamentalGroup Knot Knot.Tube

noncomputable section

namespace FarFloer.LensSpace

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {x : L.complement}

/-- Homomorphisms of the group of a link of two components to an abelian group agree if they
agree on a meridian of each component. -/
theorem monoidHom_ext_isMeridian {A : Type*} [CommGroup A]
    (w w' : FundamentalGroup L.complement x →* A) (g : Fin 2 → FundamentalGroup L.complement x)
    (hg : ∀ i, L.IsMeridian i (g i)) (h : ∀ i, w (g i) = w' (g i)) : w = w' := by
  obtain ⟨ψ, -, hψk, hψm⟩ := L.exists_monoidHom_meridian x
  ext a
  set s : Fin 2 → ℤ := (ψ a).toAdd with hs
  set b := g 0 ^ s 0 * g 1 ^ s 1 with hb
  have hψ : ψ b = ψ a := by
    apply Multiplicative.toAdd.injective
    rw [hb, map_mul, map_zpow, map_zpow, hψm 0 _ (hg 0), hψm 1 _ (hg 1), toAdd_mul, toAdd_zpow,
      toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, ← hs]
    funext i
    fin_cases i <;> simp
  have hker : b⁻¹ * a ∈ commutator (FundamentalGroup L.complement x) := by
    rw [← hψk, MonoidHom.mem_ker, map_mul, map_inv, hψ, inv_mul_cancel]
  have key : ∀ v : FundamentalGroup L.complement x →* A, v a = v b := by
    intro v
    have h' := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker v hker)
    rw [map_mul, map_inv, inv_mul_eq_one] at h'
    exact h'.symm
  rw [key w, key w', hb, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h 0, h 1]

variable (T : Tube L)

/-- A loop that runs `a` times along the meridian and `b` times along the parallel is the product
of the powers of their classes. -/
theorem torusLoop_eq_zpow_mul_zpow (i : Fin 2) (a b : ℤ) :
    fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i a b)) =
      T.parallelClass i ^ b * T.meridianClass i ^ a := by
  set F : ℝ × ℝ → L.complement := fun v =>
    ⟨T i (2 * Real.pi * v.1, Complex.exp ((2 * Real.pi * v.2 : ℝ) * Complex.I)),
      T.mem_complement i _ (Complex.exp_ne_zero _)⟩ with hFdef
  have hF : Continuous F :=
    Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
  have h₁ : ∀ u v, F (u + 1, v) = F (u, v) := fun u v => by
    apply Subtype.ext
    simp only [hFdef, mul_add, mul_one]
    exact T.periodic i _ _
  have h₂ : ∀ u v, F (u, v + 1) = F (u, v) := fun u v => by
    apply Subtype.ext
    simp only [hFdef]
    congr 2
    push_cast
    rw [show (2 * (Real.pi : ℂ) * ((v : ℂ) + 1)) * Complex.I =
      2 * Real.pi * v * Complex.I + 2 * Real.pi * Complex.I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hy : F (0, 0) = T.basePoint i := by
    apply Subtype.ext
    simp [hFdef, basePoint]
  have e : ∀ c d : ℤ, T.torusLoop i c d = gridLoop hF h₁ h₂ hy d c := by
    intro c d
    refine Path.ext (funext fun s => Subtype.ext ?_)
    rw [gridLoop_apply]
    show T i (_, _) = T i (_, _)
    congr 2
    · simp only [zero_add]
      ring
    · congr 1
      simp only [zero_add]
      push_cast
      ring
  rw [meridianClass, parallelClass, e a b, e 1 0, e 0 1]
  exact gridLoop_eq_zpow_mul_zpow hF h₁ h₂ hy b a

variable {T} (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin 2 → ℤ))

/-- The value on a loop of a boundary torus is linear in its two winding numbers. -/
theorem toAdd_monoidHom_torusLoop
    (hψ : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin 2) (a b : ℤ)
    (δ : Path (T.basePoint i) x) :
    (ψ (fundamentalGroupMulEquivOfPath δ
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i a b))))).toAdd =
      a • Pi.single i 1 + b • (ψ (fundamentalGroupMulEquivOfPath δ (T.parallelClass i))).toAdd := by
  rw [torusLoop_eq_zpow_mul_zpow, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow,
    hψ i (fundamentalGroupMulEquivOfPath δ (T.meridianClass i)) ⟨T, hT, δ, rfl⟩, toAdd_mul,
    toAdd_zpow, toAdd_zpow, toAdd_ofAdd, add_comm]

/-- The coordinate of `ψ` at `j` is read in the complement of the `j`-th component, by any
homomorphism that sends its meridian to `1`. -/
theorem toAdd_monoidHom_apply_eq
    (hψ : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (j : Fin 2)
    (φ : FundamentalGroup ↥(range (L j))ᶜ (L.complementInclusion j (T.basePoint j)) →*
      Multiplicative ℤ)
    (hφ : φ (FundamentalGroup.map (L.complementInclusion j) (T.basePoint j) (T.meridianClass j)) =
      Multiplicative.ofAdd 1)
    (δ : Path (T.basePoint j) x) (g : FundamentalGroup L.complement (T.basePoint j)) :
    (ψ (fundamentalGroupMulEquivOfPath δ g)).toAdd j =
      (φ (FundamentalGroup.map (L.complementInclusion j) (T.basePoint j) g)).toAdd := by
  have := L.pathConnectedSpace_complement_sphere
  let q : ∀ k, Path (T.basePoint k) (T.basePoint j) := fun k =>
    if h : k = j then (Path.refl (T.basePoint j)).cast (by rw [h]) rfl
    else PathConnectedSpace.somePath _ _
  let w : FundamentalGroup L.complement (T.basePoint j) →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) j)).comp
      (ψ.comp (fundamentalGroupMulEquivOfPath δ).toMonoidHom)
  have key : w = φ.comp (FundamentalGroup.map (L.complementInclusion j) (T.basePoint j)) := by
    refine monoidHom_ext_isMeridian _ _
      (fun k => fundamentalGroupMulEquivOfPath (q k) (T.meridianClass k))
      (fun k => ⟨T, hT, q k, rfl⟩) fun k => ?_
    show Multiplicative.ofAdd ((ψ (fundamentalGroupMulEquivOfPath δ _)).toAdd j) = _
    rw [← fundamentalGroupMulEquivOfPath_trans, hψ k _ ⟨T, hT, _, rfl⟩, toAdd_ofAdd,
      MonoidHom.comp_apply]
    by_cases h : k = j
    · subst h
      simp only [q, dif_pos, Pi.single_eq_same]
      rw [Path.cast_rfl_rfl, fundamentalGroupMulEquivOfPath_refl]
      exact hφ.symm
    · rw [Pi.single_eq_of_ne (Ne.symm h), map_fundamentalGroupMulEquivOfPath,
        L.map_complementInclusion_meridianClass_of_ne T h, map_one, map_one]
      rfl
  exact congrArg Multiplicative.toAdd (congrArg (fun v => v g) key)

/-- **The linking number.**  The coordinate at `j` of the parallel of the `i`-th component is the
linking number of the two components. -/
theorem toAdd_monoidHom_parallelClass_of_ne
    (hψ : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {i j : Fin 2} (hij : i ≠ j)
    (δ : Path (T.basePoint i) x) :
    (ψ (fundamentalGroupMulEquivOfPath δ (T.parallelClass i))).toAdd j =
      L.sphereLinkingNumber i j := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere j
    ((T.torusLoop j 1 0).map (L.complementInclusion j).continuous)
    (T.coe_torusLoop_one_zero j)
  let q : Path (T.basePoint i) (T.basePoint j) := PathConnectedSpace.somePath _ _
  have hmem : ∀ (t : ℝ) (w : ℂ), T i (t, w) ∈ (range (L j))ᶜ := by
    rintro t w ⟨s, hs⟩
    rw [← T.core j s] at hs
    exact hij (T.injective hs).1.symm
  -- the parallel slides onto the component in the complement of the other one
  let H : C(I × I, ↥(range (L j))ᶜ) :=
    ⟨fun p => ⟨T i (2 * Real.pi * p.2, ((1 - p.1 : ℝ) : ℂ)), hmem _ _⟩,
      Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _⟩
  let x₀ : ↥(range (L j))ᶜ := ⟨T i (0, 0), hmem _ _⟩
  have hloop : T i (2 * Real.pi, 0) = T i (0, 0) := by simpa using T.periodic i 0 0
  let l : Path x₀ x₀ :=
    { toFun := fun s => ⟨T i (2 * Real.pi * s, 0), hmem _ _⟩
      continuous_toFun :=
        Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
      source' := by simp [x₀]
      target' := by
        apply Subtype.ext
        simpa [x₀] using hloop }
  let γ : Path (L.complementInclusion j (T.basePoint i)) x₀ :=
    { toFun := fun r => H (r, 0)
      continuous_toFun := H.continuous.comp (by fun_prop)
      source' := by apply Subtype.ext; simp [H, Link.complementInclusion, basePoint]
      target' := by apply Subtype.ext; simp [H, x₀] }
  have hl := transport_of_freeHomotopy H (fun r => by
      apply Subtype.ext
      simpa [H] using (T.periodic i 0 ((1 - r : ℝ) : ℂ)).symm)
    ((T.torusLoop i 0 1).map (L.complementInclusion j).continuous) l γ
    (fun s => by
      apply Subtype.ext
      rw [Path.map_coe, Function.comp_apply]
      show ((T.torusLoop i 0 1 s : L.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [coe_torusLoop_zero_one]
      simp [H])
    (fun s => by apply Subtype.ext; simp [H, l]) (fun r => rfl)
  have hl' : FundamentalGroup.map (L.complementInclusion j) (T.basePoint i) (T.parallelClass i) =
      fundamentalGroupMulEquivOfPath γ.symm (fromPath (Path.Homotopic.Quotient.mk l)) := by
    rw [← hl, fundamentalGroupMulEquivOfPath_symm_apply]
    rfl
  have hδ : fundamentalGroupMulEquivOfPath δ (T.parallelClass i) =
      fundamentalGroupMulEquivOfPath (q.symm.trans δ)
        (fundamentalGroupMulEquivOfPath q (T.parallelClass i)) := by
    rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply]
  rw [hδ, toAdd_monoidHom_apply_eq ψ hψ hT j φ hφ, map_fundamentalGroupMulEquivOfPath, hl',
    ← fundamentalGroupMulEquivOfPath_trans,
    T.monoidHom_component_eq_sphereLinkingNumber (Ne.symm hij)
      ((preservesOrientation_sphere_iff T).1 hT j (0, 0)) l _ _
      (fun s => T.core i _) (T.coe_torusLoop_one_zero j) φ hφ,
    toAdd_ofAdd, L.sphereLinkingNumber_symm]

/-- **Zero framing.**  If the parallel of the `i`-th component is pushed off along a zero-framed
tube of this component, its coordinate at `i` vanishes. -/
theorem toAdd_monoidHom_parallelClass_self
    (hψ : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin 2)
    (T₀ : Tube (L.component i)) (h₀ : T₀.IsZeroFramed) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ t, T i (t, 1) = T₀ 0 (t, (ρ : ℂ))) (δ : Path (T.basePoint i) x) :
    (ψ (fundamentalGroupMulEquivOfPath δ (T.parallelClass i))).toAdd i = 0 := by
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere i
    ((T.torusLoop i 1 0).map (L.complementInclusion i).continuous)
    (T.coe_torusLoop_one_zero i)
  rw [toAdd_monoidHom_apply_eq ψ hψ hT i φ hφ]
  let H : C(I × I, ↥(range (L i))ᶜ) :=
    ⟨fun p => ⟨T₀ 0 (2 * Real.pi * p.2, (((1 - (p.1 : ℝ)) * ρ + p.1 : ℝ) : ℂ)),
      T₀.apply_notMem_range 0 _ (by
        have h1 := p.1.2.1
        have h2 := p.1.2.2
        simp only [ne_eq, Complex.ofReal_eq_zero]
        rcases h2.lt_or_eq with h3 | h3
        · have := mul_pos (sub_pos.2 h3) hρ
          intro h4
          linarith
        · rw [h3]
          norm_num)⟩,
      Continuous.subtype_mk ((T₀.contMDiff 0).continuous.comp (by fun_prop)) _⟩
  let y₁ : ↥(range (L i))ᶜ := T₀.framingBase 0
  let l₀ : Path y₁ y₁ := T₀.parallelLoop 0
  let γ : Path (L.complementInclusion i (T.basePoint i)) y₁ :=
    { toFun := fun r => H (r, 0)
      continuous_toFun := H.continuous.comp (by fun_prop)
      source' := by
        apply Subtype.ext
        show T₀ 0 (_, _) = T i (0, 1)
        simp [h]
      target' := by apply Subtype.ext; simp [H, y₁, framingBase] }
  have hl := transport_of_freeHomotopy H (fun r => by
      apply Subtype.ext
      simpa [H] using (T₀.periodic 0 0 (((1 - (r : ℝ)) * ρ + r : ℝ) : ℂ)).symm)
    ((T.torusLoop i 0 1).map (L.complementInclusion i).continuous) l₀ γ
    (fun s => by
      apply Subtype.ext
      rw [Path.map_coe, Function.comp_apply]
      show ((T.torusLoop i 0 1 s : L.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [coe_torusLoop_zero_one, h]
      simp [H])
    (fun s => by
      apply Subtype.ext
      show T₀ 0 (2 * Real.pi * (s : ℝ), 1) = T₀ 0 (_, _)
      simp) (fun r => rfl)
  have h1 : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l₀)) = 1 := h₀ 0
  have h2 := congrArg (Abelianization.lift
    (φ.comp (fundamentalGroupMulEquivOfPath γ.symm).toMonoidHom))
    ((congrArg Abelianization.of hl).trans h1)
  rw [Abelianization.lift_apply_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    fundamentalGroupMulEquivOfPath_symm_apply] at h2
  exact (congrArg Multiplicative.toAdd (h2.trans (MonoidHom.map_one _))).trans toAdd_one

end FarFloer.LensSpace
