/-
Smooth links of the 3-sphere as tame links of a pattern, and the vanishing of Milnor's number of
two equal indices.
-/
import Canon.Lemmas.SharedLemmasB.LinkPatternClasses
import Canon.Lemmas.Knot.MilnorFirstOrder
import Canon.Lemmas.Knot.MilnorLinkGroup
import Canon.Lemmas.Knot.MilnorSublink

/-!
# Milnor's number of two equal indices

The words of the longitudes of a link of the 3-sphere are read off from parallel copies of the
components that have linking number `0` with their component.  So the exponents of `x_i` in the
word of the `i`-th longitude add up to `0`, which says that `μ(ii) = 0`.

## Main results

* `ComplementaryLemmas.MilnorSelfLinking.exists_link_eq`: a smooth link of the 3-sphere is a tame link of
  the pattern of as many circles.
* `ComplementaryLemmas.MilnorSelfLinking.milnorMu_self_eq_zero`: the number `μ(ii)` of a link of the
  3-sphere is `0`, whatever the peripheral system and the words.
-/

open scoped Manifold
open Metric Set FundamentalGroup Knot

noncomputable section

namespace ComplementaryLemmas.MilnorSelfLinking

variable {m : ℕ}

/-- A smooth link of the 3-sphere, as a tame link of the pattern with as many circles. -/
theorem exists_link_eq (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ γ : (LinkPattern.ofCircles m :
        LinkPattern (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Link,
      ∀ i t, γ.toFun (.inl ⟨i, Circle.exp t⟩) = L i t := by
  obtain ⟨T, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (subset_univ _)
  exact ⟨SharedLemmasB.patternLink T, SharedLemmasB.patternLink_apply T⟩

variable {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A homomorphism from the group of a component to the integers that sends its meridian to a
generator, if the component has a peripheral system in the link: it kills the other meridians and
the longitude of the component. -/
theorem exists_count {x : ↥(⋃ j, range (L j))ᶜ}
    {mer lon : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x} (h : IsPeripheralSystem L mer lon)
    (i : Fin m) :
    ∃ χ : FundamentalGroup ↥(⋃ j, range (L j))ᶜ x →* Multiplicative ℤ,
      (∀ k, χ (mer k) = Multiplicative.ofAdd ((Pi.single k 1 : Fin m → ℤ) i)) ∧ χ (lon i) = 1 := by
  let S : Fin 1 → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun _ => L i
  have hS : ∀ y, y ∉ range (L i) → y ∈ (⋃ j, range (S j))ᶜ := fun y hy hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact hy hj
  let inc : C(↥(⋃ j, range (L j))ᶜ, ↥(⋃ j, range (S j))ᶜ) :=
    ⟨fun y => ⟨y.1, hS _ fun hy => y.2 (mem_iUnion.2 ⟨i, hy⟩)⟩, by fun_prop⟩
  have h1 := h.sublink (S := S) (e := fun _ => i) (fun a b _ => Subsingleton.elim a b)
    (fun _ => rfl) inc fun _ => rfl
  let e := MulEquiv.ofBijective _ h1.bijective_abelianization
  let φ : FundamentalGroup ↥(⋃ j, range (S j))ᶜ (inc x) →* Multiplicative ℤ :=
    ((Abelianization.lift (FreeGroup.lift fun _ : Fin 1 => Multiplicative.ofAdd (-1 : ℤ))).comp
      e.symm.toMonoidHom).comp Abelianization.of
  refine ⟨φ.comp (FundamentalGroup.map inc x), fun k => ?_, ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · rw [Pi.single_eq_same]
      have h2 : e.symm (Abelianization.of (FundamentalGroup.map inc x (mer k))) =
          (Abelianization.of (FreeGroup.of (0 : Fin 1)))⁻¹ := by
        rw [MulEquiv.symm_apply_eq, map_inv]
        show _ = (Abelianization.map _ (Abelianization.of _))⁻¹
        rw [Abelianization.map_of, FreeGroup.lift_apply_of, map_inv, inv_inv]
      show Abelianization.lift _ (e.symm (Abelianization.of (FundamentalGroup.map inc x (mer k)))) =
        _
      rw [h2, map_inv, Abelianization.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
    · rw [Pi.single_eq_of_ne hk.symm, ofAdd_zero, MonoidHom.comp_apply,
        h.map_mer_eq_one inc (fun _ => rfl) k fun y hy => hS y (hy i hk.symm), map_one]
  · obtain ⟨ν, hν, hd, θ, γ, -, -, hpar, -, hlon⟩ := h i
    let inc' : C(↥(range (L i))ᶜ, ↥(⋃ j, range (S j))ᶜ) :=
      ⟨fun y => ⟨y.1, hS _ y.2⟩, by fun_prop⟩
    have h2 : FundamentalGroup.map inc x (lon i) =
        fundamentalGroupMulEquivOfPath (γ.map inc.continuous)
          (FundamentalGroup.map inc' _ (hν.isTube.parallel (1, 1))) := by
      rw [← hlon, map_fundamentalGroupMulEquivOfPath, ← FundamentalGroup.map_comp_apply,
        IsTube.parallel, ← FundamentalGroup.map_comp_apply]
      rfl
    rw [MonoidHom.comp_apply, h2]
    have h3 := congrArg (Abelianization.lift ((φ.comp
      (fundamentalGroupMulEquivOfPath (γ.map inc.continuous)).toMonoidHom).comp
        (FundamentalGroup.map inc' _))) hpar
    rwa [Abelianization.lift_apply_of, map_one] at h3

/-- **Milnor's number of two equal indices vanishes**, whatever the base point, the tubes, the
paths and the words it is computed from: the parallel copies of the components from which it is
read have linking number `0` with their component. -/
theorem milnorMu_self_eq_zero {q : ℕ} (hq : 2 ≤ q) {w : Fin m → FreeGroup (Fin m)}
    (hw : IsMilnorWords L q w) (i : Fin m) : milnorMu w [i, i] = 0 := by
  obtain ⟨x, mer, lon, h, hw⟩ := hw
  obtain ⟨χ, hmer, hlon⟩ := exists_count h i
  rw [show milnorMu w [i, i] = _ from FreeGroup.wordCoeff_singleton_magnus i (w i)]
  have h1 := Subgroup.map_eq_one_of_mem_lowerCentralSeries χ (by omega) (hw i)
  rw [map_mul, hlon, mul_one, map_inv, inv_eq_one] at h1
  -- the two homomorphisms of the free group that read off the exponents of the letter agree
  let f : FreeGroup (Fin m) →* Multiplicative ℤ :=
    { toFun := fun u => χ (FreeGroup.lift (fun k => MulOpposite.op (mer k)) u).unop
      map_one' := by rw [map_one, MulOpposite.unop_one, map_one]
      map_mul' := fun u v => by rw [map_mul, MulOpposite.unop_mul, map_mul, mul_comm] }
  let g : FreeGroup (Fin m) →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin m => ℤ) i)).comp
      (FreeGroup.lift fun k : Fin m => Multiplicative.ofAdd (Pi.single k (1 : ℤ) : Fin m → ℤ))
  have h2 : f = g := FreeGroup.ext_hom _ _ fun k => by
    show χ (FreeGroup.lift (fun k => MulOpposite.op (mer k)) (FreeGroup.of k)).unop = _
    rw [FreeGroup.lift_apply_of, MulOpposite.unop_op, hmer, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of]
    rfl
  exact congrArg Multiplicative.toAdd ((DFunLike.congr_fun h2 (w i)).symm.trans h1)

end ComplementaryLemmas.MilnorSelfLinking

end
