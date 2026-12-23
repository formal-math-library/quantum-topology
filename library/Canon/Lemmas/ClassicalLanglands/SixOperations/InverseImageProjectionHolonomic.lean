import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicLocal
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SmoothInverseImage
import Canon.Lemmas.ClassicalLanglands.LocalFrame.SmoothJacobian
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.SatakeCategory.InverseImageSections

/-!
# Inverse images of holonomic modules along smooth morphisms

For a smooth morphism `f : X ⟶ Y` and a holonomic `M` on `Y` the sheaf `D_{X→Y} ⊗ f⁻¹M` is
holonomic: in coordinates its sections are the base change of those of `M`, with the vector fields
acting by the chain rule through a Jacobian that has a left inverse.

## Main results

* `ClassicalLanglands.isQuasicoherent_transferPullback`.
* `ClassicalLanglands.isHolonomicDModule_transferPullback`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace RingHom.IsBaseChangeMap

/-- The image of a base change map generates. -/
theorem span_range_eq_top {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {v : M →+ N}
    (hv : φ.IsBaseChangeMap v) : Submodule.span S (Set.range v) = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span S (Set.range v)), LinearMap.ker_eq_top]
  exact hv.hom_ext fun x => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, rfl⟩)

end RingHom.IsBaseChangeMap

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf Y))

/-- The tensor product of a quasi-coherent module with the transfer bimodule is quasi-coherent. -/
theorem isQuasicoherent_transferPullback (hM : isQuasicoherentDModule Y M) :
    isQuasicoherentDModule X (transferPullback f M) :=
  have : ((forgetAction Y).obj M).IsQuasicoherent := hM
  DModuleMap.isQuasicoherent_of_bijective (bijective_stalkBaseChange_transferUnit f M)

variable {M}

/-- The sections `1 ⊗ m` generate over the functions of an affine open. -/
theorem closure_range_transferUnitOn (hM : isQuasicoherentDModule Y M) {V : Y.left.Opens}
    (hV : IsAffineOpen V) {W : X.left.Opens} (hW : IsAffineOpen W) (h : W ≤ f.left ⁻¹ᵁ V) :
    AddSubgroup.closure (Set.range fun p : Γ(X.left, W) × DSections M V =>
      functionSMul (transferPullback f M) p.1 (transferUnitOn f M h p.2)) = ⊤ := by
  have : ((forgetAction Y).obj M).IsQuasicoherent := hM
  have hb := DModuleMap.isBaseChangeMap_of_bijective
    (bijective_stalkBaseChange_transferUnit f M) hV hW h
  suffices H : ∀ y : Γ((forgetAction X).obj (transferPullback f M), W),
      (y : DSections (transferPullback f M) W) ∈
        AddSubgroup.closure (Set.range fun p : Γ(X.left, W) × DSections M V =>
          functionSMul (transferPullback f M) p.1 (transferUnitOn f M h p.2))
    from eq_top_iff.2 fun y _ => H y
  intro y
  have hy := hb.span_range_eq_top.ge (Submodule.mem_top (x := y))
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨(1, m), ?_⟩
    refine Eq.trans ?_ (restrict_transferUnitOn f M le_rfl h m).symm
    show operatorSMul _ (mulOn X W 1) _ = _
    rw [map_one]
    exact one_smul _ _
  | zero => exact zero_mem _
  | add p q _ _ hp hq => exact add_mem hp hq
  | smul b p _ hp =>
    let F : DSections (transferPullback f M) W →+ DSections (transferPullback f M) W :=
      DistribSMul.toAddMonoidHom _ (show (differentialOperatorSheaf X).obj.obj (op W) from mulOn X W b)
    let S := AddSubgroup.closure (Set.range fun p : Γ(X.left, W) × DSections M V =>
      functionSMul (transferPullback f M) p.1 (transferUnitOn f M h p.2))
    have hS : S.map F ≤ S := by
      rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨⟨b', m⟩, rfl⟩, rfl⟩
      refine AddSubgroup.subset_closure ⟨(b * b', m), ?_⟩
      exact (congrArg (operatorSMul (transferPullback f M) · _) (map_mul (mulOn X W) b b')).trans
        (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op W)) _ _ _)
    exact hS ⟨p, hp, rfl⟩

variable [Smooth X.hom] [Smooth f.left]

/-- On a chart over a chart the bound on the characteristic variety is inherited. -/
theorem hasCharDimLE_transferPullback (hM : isQuasicoherentDModule Y M) {V : Y.left.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : CoordinateSystem k Γ(Y.left, V) (Fin n))
    {W : X.left.Opens} (hW : IsAffineOpen W) {m : ℕ}
    (e : CoordinateSystem k Γ(X.left, W) (Fin m)) (h : W ≤ f.left ⁻¹ᵁ V)
    (hc : (differentialFrameOn Y hV c).HasCharDimLE (dSections M V) n) :
    (differentialFrameOn X hW e).HasCharDimLE (dSections (transferPullback f M) W) m := by
  let := pullAlgebra f h
  have := pullAlgebra_isScalarTower f h
  have : Algebra.Smooth k Γ(Y.left, V) := smooth_sections hV
  have : Algebra.Smooth k Γ(X.left, W) := smooth_sections hW
  have : Algebra.Smooth Γ(Y.left, V) Γ(X.left, W) := f.left.smooth_appLE hV hW h
  obtain ⟨a, ha⟩ := c.exists_leftInverse_jacobian e
  refine DifferentialFrame.HasCharDimLE.pullback_of_smooth (Φ := differentialFrameOn Y hV c)
    (c := fun i l => e.deriv i (algebraMap Γ(Y.left, V) Γ(X.left, W) (c.coord l)))
    (ℓ := transferUnitOn f M h) (fun r x => ?_) (fun i x => ?_) ?_ k ha c.coord e.coord ?_
    (fun l => ?_) hc
  · rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff]
    exact transferUnitOn_functionSMul f M h r x
  · simp only [coe_differentialFrameOn_coeff]
    refine (operatorSMul_transferUnitOn f hV c h (v := (differentialFrameOn X hW e).op i)
      (fun T => isVectorField_restrictOperators_op hW e (le_refl W) i T) M x).trans
        (Finset.sum_congr rfl fun l _ => ?_)
    exact congrArg (fun b => functionSMul (transferPullback f M) b _)
      (differentialFrameOn_op_apply X hW e i _)
  · simp only [coe_differentialFrameOn_coeff]
    exact closure_range_transferUnitOn f hM hV hW h
  · rw [show (fun i => KaehlerDifferential.D k Γ(X.left, W) (e.coord i)) = e.basis from
      funext fun i => (e.basis_apply i).symm]
    exact e.basis.span_eq
  · simp only [CoordinateSystem.deriv_apply, ← e.basis_apply]
    exact (e.basis.sum_repr _).symm

/-- **The inverse image of a holonomic module along a smooth morphism is holonomic.** -/
theorem isHolonomicDModule_transferPullback (hM : IsHolonomicDModule M) :
    IsHolonomicDModule (transferPullback f M) := by
  obtain ⟨hcoh, hchart⟩ := isHolonomicDModule_iff.1 hM
  have key : ∀ x : X.left, ∃ (W : X.left.affineOpens) (m : ℕ)
      (e : CoordinateSystem k Γ(X.left, W.1) (Fin m)), x ∈ W.1 ∧
        (differentialFrameOn X W.2 e).HasCharDimLE (dSections (transferPullback f M) W.1) m := by
    intro x
    obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
    obtain ⟨W, hxW, hWV, hW, m, ⟨e⟩⟩ :=
      exists_coordinateSystem_le (Y := X) (V := f.left ⁻¹ᵁ V) (y := x) hxV
    exact ⟨⟨W, hW⟩, m, e, hxW,
      hasCharDimLE_transferPullback f hcoh.1 hV c hW e hWV (hchart ⟨V, hV⟩ n c)⟩
  refine isHolonomicDModule_of_forall_exists ⟨isQuasicoherent_transferPullback f M hcoh.1,
    fun x => ?_⟩ key
  obtain ⟨W, m, e, hxW, hW⟩ := key x
  exact ⟨W.1, hxW, W.2, hW.1⟩

end ClassicalLanglands
