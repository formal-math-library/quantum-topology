import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Bridge.Proofs.Export.Manifold.SurfaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.PuncturedMarking

/-!
# Markings of punctured surfaces, with loops multiplied in the order they are run

The older part of the library multiplies classes of loops in Mathlib's order, the second factor first.  The
inverse turns this into the group `FundamentalGroup.Concat`, in which the first factor runs
first, and turning the plane at the puncture over keeps the circle in step.  The markings hold
for every closed orientable surface: only the component of the puncture matters.

## Main results

* `Export.exists_centreMarking_concat`: a basis off a puncture with the surface word on the circle.
* `Export.exists_puncturedMarking_concat`: standard generators lift to such a basis.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval ComplexConjugate
open Path.Homotopic.Quotient (mk)
open Canon.SurfaceWord (orientableWord)
open FundamentalGroup (Concat fromPath)

namespace Export

/-- The inverse, from classes multiplied in Mathlib's order to classes multiplied in the order in
which the loops are run. -/
def concatInv {X : Type*} [TopologicalSpace X] (x : X) :
    FundamentalGroup X x ≃* Concat X x :=
  MulEquiv.inv' (FundamentalGroup X x)

/-- The inverse of a tied loop is the tie of the reversed loop. -/
theorem concatInv_tie {X : Type*} [TopologicalSpace X] {x b : X} (w : Path x b) (ℓ : Path b b) :
    concatInv x (fromPath (mk ((w.trans ℓ).trans w.symm))) =
      Concat.mk ((w.trans ℓ.symm).trans w.symm) := by
  refine congrArg MulOpposite.op ?_
  show (mk ((w.trans ℓ).trans w.symm)).symm = mk ((w.trans ℓ.symm).trans w.symm)
  rw [← Path.Homotopic.Quotient.mk_symm]
  simp [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- A plane turned over runs its circle backwards. -/
theorem reverse_circle {S : Type*} [TopologicalSpace S] {φ : ℂ → S} {U : Set S} {b : U}
    (ℓ : Path b b) (hℓ : ∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * Real.pi * t))) (t : I) :
    (ℓ.symm t : S) = (φ ∘ conj) (Circle.exp (2 * Real.pi * t)) := by
  show (ℓ (unitInterval.symm t) : S) = φ (conj (Circle.exp (2 * Real.pi * t) : ℂ))
  rw [hℓ, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  refine congrArg (fun z : Circle => φ z) ?_
  rw [unitInterval.coe_symm_eq, mul_sub, mul_one, sub_eq_add_neg, Circle.exp_add,
    Circle.exp_two_pi, one_mul]

variable {S : Type} [TopologicalSpace S]

/-- **The marking off a puncture.**  A nonempty closed orientable surface with nontrivial groups
has a free basis off a point in which the product of commutators is the unit circle of a plane
at that point. -/
theorem exists_centreMarking_concat [Nonempty S] (hS : TopManifold.IsClosedManifold 2 S)
    (ho : Nonempty (TopManifold.Orientation 2 S))
    (hπ : ∀ x : S, Nontrivial (FundamentalGroup S x)) :
    ∃ (g : ℕ) (y : S) (φ : ℂ → S) (x b : ({y}ᶜ : Set S))
      (θ : FreeGroup (Fin g × Fin 2) ≃* Concat ({y}ᶜ : Set S) x)
      (w : Path x b) (ℓ : Path b b), IsOpenEmbedding φ ∧ φ 0 = y ∧ (b : S) = φ 1 ∧
      (∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * Real.pi * t))) ∧
      θ (orientableWord g) = Concat.mk ((w.trans ℓ).trans w.symm) := by
  obtain ⟨p⟩ : Nonempty S := inferInstance
  set C := connectedComponent p
  have hC : IsClopen C := isClopen_connectedComponent_of_surface hS p
  obtain ⟨hC2, hCo, hCc⟩ := component_isClosedTopologicalManifold hS ho p
  let i : C(C, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hπC : ∀ x : C, Nontrivial (FundamentalGroup C x) := fun x => by
    have := hπ (i x)
    exact (MulEquiv.ofBijective (FundamentalGroup.map i x) (bijective_map_of_isClopen_range i
      IsEmbedding.subtypeVal (by simpa [i] using hC) x)).toEquiv.nontrivial
  obtain ⟨g, y, φ, x, b, θ, w, ℓ, hφ, h0, hb, hℓ, hθ⟩ :=
    Canon.CassonHeegaard.exists_centreMarking hC2 hCo hπC
  let j := componentPunctured y
  let θ' : FreeGroup (Fin g × Fin 2) ≃* Concat ({(y : S)}ᶜ : Set S) (j x) :=
    (θ.trans (MulEquiv.ofBijective (FundamentalGroup.map j x)
      (bijective_map_componentPunctured hC y x))).trans (concatInv _)
  refine ⟨g, y, (fun z => (φ z : S)) ∘ conj, j x, j b, θ', w.map j.continuous,
    (ℓ.map j.continuous).symm,
    (hC.2.isOpenEmbedding_subtypeVal.comp hφ).comp
      Complex.conjLIE.toHomeomorph.isOpenEmbedding,
    by simp [h0], by simp [j, hb], ?_, ?_⟩
  · exact reverse_circle (φ := fun z => (φ z : S)) (ℓ.map j.continuous)
      fun t => congrArg Subtype.val (hℓ t)
  · show concatInv _ (FundamentalGroup.map j x (θ (orientableWord g))) = _
    rw [hθ]
    show concatInv _ (fromPath (mk (((w.trans ℓ).trans w.symm).map j.continuous))) = _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, concatInv_tie]

/-- The lifts of inverse families agree up to the inverse. -/
theorem lift_concatInv {X : Type*} [TopologicalSpace X] {x : X} {ι : Type*}
    (v : ι → Concat X x) :
    (FreeGroup.lift fun k => (concatInv x).symm (v k)) =
      (concatInv x).symm.toMonoidHom.comp (FreeGroup.lift v) :=
  FreeGroup.ext_hom _ _ fun k => by simp

/-- **Standard generators lift.**  Standard generators of a closed orientable surface of genus at
least two come, along a path, from a free basis off a puncture in which the product of
commutators is the unit circle about the puncture. -/
theorem exists_puncturedMarking_concat (hS : TopManifold.IsClosedManifold 2 S)
    (ho : Nonempty (TopManifold.Orientation 2 S)) {g : ℕ} (hg : 2 ≤ g) {x : S}
    {v : Fin g × Fin 2 → Concat S x} (hsur : Surjective (FreeGroup.lift v))
    (hker : (FreeGroup.lift v).ker = Subgroup.normalClosure {orientableWord g}) :
    ∃ (y : S) (e : EuclideanSpace ℝ (Fin 2) → S) (x' x'' : ({y}ᶜ : Set S))
      (θ : FreeGroup (Fin g × Fin 2) ≃* Concat ({y}ᶜ : Set S) x')
      (c : Path x (x' : S)) (w : Path x' x'') (ℓ : Path x'' x''),
      IsOpenEmbedding e ∧ e 0 = y ∧
      (∀ t : I, (ℓ t : S) = e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) ∧
      θ (orientableWord g) = Concat.mk ((w.trans ℓ).trans w.symm) ∧
      ∀ k, Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set S), S)) rfl
          (θ (FreeGroup.of k)) = Concat.basepointChange c (v k) := by
  set C := connectedComponent x
  have hC : IsClopen C := isClopen_connectedComponent_of_surface hS x
  obtain ⟨hC2, hCo, hCc⟩ := component_isClosedTopologicalManifold hS ho x
  let i : C(C, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let x₀ : C := ⟨x, mem_connectedComponent⟩
  let Φ : FundamentalGroup C x₀ ≃* Concat S x :=
    (MulEquiv.ofBijective (FundamentalGroup.map i x₀) (bijective_map_of_isClopen_range i
      IsEmbedding.subtypeVal (by simpa [i] using hC) x₀)).trans (concatInv x)
  let a : Fin g → FundamentalGroup C x₀ := fun k => Φ.symm (v (k, 0))
  let b : Fin g → FundamentalGroup C x₀ := fun k => Φ.symm (v (k, 1))
  have hab' : ∀ k, ![a k.1, b k.1] k.2 = Φ.symm (v k) := fun ⟨k, l⟩ => by
    fin_cases l <;> rfl
  have hlift : (FreeGroup.lift fun k : Fin g × Fin 2 => ![a k.1, b k.1] k.2) =
      Φ.symm.toMonoidHom.comp (FreeGroup.lift v) :=
    FreeGroup.ext_hom _ _ fun k => by simp [hab']
  have hab : Canon.CharacterVariety.IsStandardSurfaceGenerators a b := by
    refine ⟨?_, ?_⟩
    · rw [hlift, MonoidHom.coe_comp]
      exact Φ.symm.surjective.comp hsur
    · rw [hlift, ← hker]
      exact MonoidHom.ker_mulEquiv_comp (FreeGroup.lift v) Φ.symm
  obtain ⟨y, e, x', x'', θ, c, w, ℓ, he, h0, hℓ, hθ, hgen⟩ :=
    Canon.CassonHeegaard.exists_puncturedMarking hC2 hCo hg hab
  let j := componentPunctured y
  let θ' : FreeGroup (Fin g × Fin 2) ≃* Concat ({(y : S)}ᶜ : Set S) (j x') :=
    (θ.trans (MulEquiv.ofBijective (FundamentalGroup.map j x')
      (bijective_map_componentPunctured hC y x'))).trans (concatInv _)
  let flip : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.symm.trans
      (Complex.conjLIE.trans Complex.orthonormalBasisOneI.repr)).toHomeomorph
  let c' : Path x (j x' : S) := c.map i.continuous
  refine ⟨y, (fun z => (e z : S)) ∘ flip, j x', j x'', θ', c', w.map j.continuous,
    (ℓ.map j.continuous).symm,
    (hC.2.isOpenEmbedding_subtypeVal.comp he).comp flip.isOpenEmbedding,
    by simp [flip, h0], ?_, ?_, fun k => ?_⟩
  · intro t
    show ((ℓ (unitInterval.symm t) : C) : S) = _
    rw [hℓ]
    refine congrArg (fun z => (e z : S)) ?_
    rw [unitInterval.coe_symm_eq, show 2 * Real.pi * (1 - (t : ℝ)) =
      2 * Real.pi - 2 * Real.pi * t by ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    ext k
    fin_cases k <;>
      simp [flip, ← Complex.ofReal_mul, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  · show concatInv _ (FundamentalGroup.map j x' (θ (orientableWord g))) = _
    rw [hθ]
    show concatInv _ (fromPath (mk (((w.trans ℓ).trans w.symm).map j.continuous))) = _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, concatInv_tie]
  · have h := hgen k
    rw [hab'] at h
    have key : ∀ q : FundamentalGroup C x₀,
        FundamentalGroup.map i (x' : C)
            (FundamentalGroup.fundamentalGroupMulEquivOfPath c q) =
          FundamentalGroup.fundamentalGroupMulEquivOfPath c' (FundamentalGroup.map i x₀ q) := by
      intro q
      induction q using Path.Homotopic.Quotient.ind with | mk γ =>
      show (((mk c).symm.trans ((mk γ).trans (mk c))).map i) = _
      simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_map, Path.map_trans, ← Path.map_symm]
      rfl
    have hq : FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(({(y : S)}ᶜ : Set S), S)) (j x')
          (FundamentalGroup.map j x' (θ (FreeGroup.of k))) =
        FundamentalGroup.map i (x' : C) (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set C), C)) x'
          (θ (FreeGroup.of k))) :=
      (Canon.fundamentalGroup_map_comp _ j _).symm.trans
        (Canon.fundamentalGroup_map_comp i
          (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set C), C)) (θ (FreeGroup.of k)))
    rw [h, key] at hq
    have hv : FundamentalGroup.map i x₀ (Φ.symm (v k)) = (concatInv x).symm (v k) := by
      conv_rhs => rw [← Φ.apply_symm_apply (v k)]
      exact ((concatInv x).symm_apply_apply _).symm
    rw [hv] at hq
    show MulOpposite.op (FundamentalGroup.mapOfEq _ rfl (FundamentalGroup.map j x'
      (θ (FreeGroup.of k)))⁻¹) = MulOpposite.op _
    refine congrArg MulOpposite.op ?_
    rw [map_inv]
    refine (congrArg (·⁻¹) ?_).trans ((map_inv _ _).symm.trans (congrArg _ (inv_inv _)))
    exact ((FundamentalGroup.mapOfEq_apply _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).trans hq

end Export

end
