import Canon.Lemmas.ClassicalLanglands.CurveBridge.FrameIso
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.ClassicalLanglands.Semistable.SubsheafStructure
import Canon.Lemmas.ClassicalLanglands.Semistable.TwoChartReduction

/-!
# Line bundles of multiples of a point

The sheaf of the divisor `n y` of a closed point `y` of a curve is a line of degree `n`, and for
`n ≤ 0` a subsheaf of the structure sheaf.

## Main results

* `ClassicalLanglands.CurveBridge.exists_line_degree`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Module

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X]

include f in
/-- For every closed point and integer `n` there is a line of degree `n`, inside the structure
sheaf when `n ≤ 0`. -/
theorem exists_line_degree (y : closedPoints X) (n : ℤ) :
    ∃ L : X.Modules, Scheme.Modules.IsLocallyFreeOfRank 1 L ∧
      (Scheme.Modules.det L 1).HasLineDegree f n ∧
      (n ≤ 0 → ∃ g : L ⟶ Scheme.Modules.structureModule X, Mono g) := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  let D : Place k X.functionField →₀ ℤ := Finsupp.single (toPlace f y) n
  let V₀ : X.Opens := ⟨{(y : X)}ᶜ, (show IsClosed {(y : X)} from y.2).isOpen_compl⟩
  have hV₀ : ∀ x, x ≠ (y : X) → x ∈ V₀ := fun _ h ↦ h
  have hne : genericPoint X ≠ (y : X) := fun h ↦ by
    have h' := isDiscreteValuationRing_stalk f y.2
    rw [← h] at h'
    exact IsDiscreteValuationRing.not_isField X.functionField (Field.toIsField _)
  have : Nonempty V₀ := ⟨⟨_, hV₀ _ hne⟩⟩
  have hone : ∀ z : closedPoints X, CurveField.ord (toPlace f z) (1 : X.functionField) = 0 :=
    fun z ↦ CurveField.ord_one _
  have hord₀ : ∀ z : closedPoints X, (z : X) ∈ V₀ →
      CurveField.ord (toPlace f z) (1 : X.functionField) = -D (toPlace f z) := fun z hz ↦ by
    rw [hone, Finsupp.single_eq_of_ne (fun h ↦ hz (congrArg Subtype.val (toPlace_injective f h))),
      neg_zero]
  have hmem₀ : ∀ z : closedPoints X, (z : X) ∈ V₀ →
      (1 : X.functionField) ∈ CurveField.divisorLattice D (toPlace f z) :=
    fun z hz ↦ Or.inr (hord₀ z hz).ge
  have ht₀ := isFrame_divisorSection f D one_ne_zero hord₀ hmem₀
  obtain ⟨U, c, hc, hy, hc0, hord, ht⟩ := exists_isFrame_divisorSection f D y.1
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  let W : X.Opens := V₀ ⊓ U
  have : Nonempty W := ⟨⟨_, hV₀ _ hne, genericPoint_mem U⟩⟩
  obtain ⟨a, ha⟩ := (ht W inf_le_right).2
    ((divisorFamily f D).sheaf.presheaf.map (homOfLE (inf_le_left : W ≤ V₀)).op
      (divisorSection f D V₀ 1 hmem₀))
  have hval := congrArg (fun s ↦ divisorValue f D s
    (⟨genericPoint X, hV₀ _ hne, genericPoint_mem U⟩ : W)) ha
  simp only [divisorValue_frameMap] at hval
  rw [germ_smul_eq] at hval
  replace hval : X.germToFunctionField W (a 0) * c = 1 := hval
  rw [frameMap, Fin.sum_univ_one] at ha
  have hfib := congrArg (toFibre (divisorFamily f D).sheaf W) ha
  rw [toFibre_smul, toFibre_res, toFibre_res, eq_inv_of_mul_eq_one_left hval] at hfib
  obtain ⟨hL, hd⟩ := hasLineDegree_det_one f y hy hV₀ ht₀.isTrivializingSection_single
    ht.isTrivializingSection_single (inv_ne_zero hc0) hfib.symm
  have hcy : CurveField.ord (toPlace f y) c = -n := by
    rw [hord y hy, Finsupp.single_eq_same]
  have hn : Scheme.ord c⁻¹ (y : X) = n := by
    rw [ord_toPlace f, CurveField.ord_inv, hcy, neg_neg]
  rw [hn] at hd
  refine ⟨(divisorFamily f D).sheaf, hL, hd, fun hle ↦ ?_⟩
  have hfr : HasFrames (divisorFamily f D).sheaf := hasFrames_of_isLocallyFreeOfRank hL
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let b := (isFrame_one (X := X)).fibreBasis
  let φ : GenericFibre (divisorFamily f D).sheaf ≃ₗ[X.functionField]
      GenericFibre (Scheme.Modules.structureModule X) := ht₀.fibreBasis.equiv b (Equiv.refl _)
  obtain ⟨g, hg⟩ := exists_hom_of_stalks hasFrames_structureModule φ.toLinearMap fun x v hv ↦ by
    refine (isFrame_one.mem_stalkSubgroup_iff (by trivial)).2 fun i ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    have hrepr : b.repr (φ.toLinearMap v) 0 = ht₀.fibreBasis.repr v 0 := by
      conv_lhs => rw [← ht₀.fibreBasis.sum_repr v, Fin.sum_univ_one]
      rw [_root_.map_smul, LinearEquiv.coe_coe, show φ (ht₀.fibreBasis 0) = b 0 from
        ht₀.fibreBasis.equiv_apply 0 b (Equiv.refl _), _root_.map_smul, Basis.repr_self]
      simp
    rw [hrepr]
    by_cases hx : x = (y : X)
    · subst hx
      obtain ⟨r, hr⟩ := (ht.mem_stalkSubgroup_iff hy).1 hv 0
      obtain ⟨q, hq⟩ := (mem_toPlace_ring_iff f y c).1
        ((CurveField.mem_ring_iff _ hc0).2 (by omega))
      refine ⟨r * q, ?_⟩
      rw [map_mul, hr, hq]
      conv_rhs => rw [← ht.fibreBasis.sum_repr v, Fin.sum_univ_one]
      rw [map_smul, IsFrame.fibreBasis_apply,
        show toFibre _ U (divisorSection f D U c hc) = c • ht₀.fibreBasis 0 by
          rw [IsFrame.fibreBasis_apply, ← hfib, smul_smul, mul_inv_cancel₀ hc0, one_smul],
        map_smul]
      simp [-IsFrame.fibreBasis_apply]
    · exact (ht₀.mem_stalkSubgroup_iff (hV₀ x hx)).1 hv 0
  refine ⟨g, ⟨fun p q e ↦ hom_ext_fibreMap hfr (LinearMap.ext fun v ↦ φ.injective ?_)⟩⟩
  have := LinearMap.congr_fun (congrArg fibreMap e) v
  simpa [fibreMap_comp, hg] using this

end ClassicalLanglands.CurveBridge
