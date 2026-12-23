/-
The complement of a conical plane outside the unit ball.
-/
import Canon.Knot.Complement
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.KnotComplement
import Mathlib.Analysis.Convex.Contractible

/-!
# The end of the complement of a conical plane

Outside the closed unit ball the complement of a plane which is the cone on a knot is the product
of the knot complement with a half-line; its first homology is infinite cyclic.

## Main results

* `CassonGordon.nonempty_homology_one_compl_carrier_addEquiv`.
* `CassonGordon.endHomeomorph`, `CassonGordon.nonempty_homology_one_end_addEquiv`.
-/

open scoped Manifold
open Metric Set Topology CategoryTheory AlgebraicTopology

noncomputable section

namespace CassonGordon

variable (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- The carrier of a knot is the image of an injective map of the circle. -/
theorem exists_circle_map_range_eq_carrier :
    ∃ γ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Function.Injective γ ∧ range γ = K.carrier := by
  obtain ⟨γ, hγ, hr⟩ := (K.periodic 0).exists_circle_map
    (K.contMDiff' 0).continuous fun s t h => (K.injective' 0 0 s t h).2
  refine ⟨γ, hγ, hr.trans ?_⟩
  ext x
  simp [Knot.Link.carrier]

/-- The first homology of a knot complement is infinite cyclic. -/
theorem nonempty_homology_one_compl_carrier_addEquiv :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(K.carrierᶜ)) ≃+ ℤ) := by
  obtain ⟨γ, hγ, hr⟩ := exists_circle_map_range_eq_carrier K
  rw [← hr]
  obtain ⟨e⟩ := SingularHomology.nonempty_singularHomology_compl_range_circle_linearEquiv
    (ModuleCat.of ℤ ℤ) (n := 3) (Homeomorph.refl _) γ hγ one_ne_zero rfl
  exact ⟨e.toAddEquiv⟩

variable {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hcone : ∀ x : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖x‖ →
    (x ∈ range f ↔ ∃ y ∈ K.carrier, (y : EuclideanSpace ℝ (Fin 4)) = ‖x‖⁻¹ • x))

include hcone in
/-- The scaled points of the knot are those of the plane. -/
theorem smul_mem_range_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ} (ht : 1 ≤ t) :
    t • (y : EuclideanSpace ℝ (Fin 4)) ∈ range f ↔ y ∈ K.carrier := by
  have hn : ‖t • (y : EuclideanSpace ℝ (Fin 4))‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht),
      mem_sphere_zero_iff_norm.1 y.2, mul_one]
  rw [hcone _ (hn.symm ▸ ht), hn, smul_smul, inv_mul_cancel₀ (one_pos.trans_le ht).ne', one_smul]
  exact ⟨fun ⟨y', hy', h⟩ => Subtype.ext h ▸ hy', fun h => ⟨y, h, rfl⟩⟩

include hcone in
/-- The plane outside the closed unit ball is kept by scaling. -/
theorem smul_mem_range_iff_mem (x : EuclideanSpace ℝ (Fin 4)) (c : ℝ) (hx : 1 ≤ ‖x‖) (hc : 0 < c)
    (hcx : 1 ≤ ‖c • x‖) : c • x ∈ range f ↔ x ∈ range f := by
  rw [hcone _ hcx, hcone _ hx, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul,
    mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The points off the plane outside the closed unit ball. -/
def endSet (f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)) : Set ↥(range f)ᶜ :=
  {x | 1 < ‖(x : EuclideanSpace ℝ (Fin 4))‖}

theorem isOpen_endSet : IsOpen (endSet f) :=
  isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

/-- **Polar coordinates at the end.** -/
def endHomeomorph (hcone : ∀ x : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖x‖ →
      (x ∈ range f ↔ ∃ y ∈ K.carrier, (y : EuclideanSpace ℝ (Fin 4)) = ‖x‖⁻¹ • x)) :
    ↥(K.carrierᶜ) × ↥(Ioi (1 : ℝ)) ≃ₜ ↥(endSet f) where
  toFun a := ⟨⟨(a.2 : ℝ) • ((a.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)), fun h => a.1.2 ((smul_mem_range_iff K hcone a.1.1 a.2.2.le).1 h)⟩,
    show (1 : ℝ) < ‖(a.2 : ℝ) • ((a.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))‖ by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans a.2.2.le),
        mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one]
      exact a.2.2⟩
  invFun x := (⟨⟨‖(x.1 : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (x.1 : EuclideanSpace ℝ (Fin 4)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (one_pos.trans x.2).ne']⟩, fun h => x.1.2 ((hcone _ (le_of_lt x.2)).2
          ⟨_, h, rfl⟩)⟩, ⟨_, x.2⟩)
  left_inv a := by
    have hn : ‖(a.2 : ℝ) • ((a.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))‖ = a.2 := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans a.2.2.le),
        mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one]
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext hn)
    simp only [hn, smul_smul,
      inv_mul_cancel₀ (one_pos.trans (show (1 : ℝ) < a.2 from a.2.2)).ne', one_smul]
  right_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    simp only [smul_smul,
      mul_inv_cancel₀ (one_pos.trans (show (1 : ℝ) < ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ from
        x.2)).ne', one_smul]
  continuous_toFun := (((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk
      _).subtype_mk _
  continuous_invFun := by
    have hx : Continuous fun x : ↥(endSet f) => (x.1 : EuclideanSpace ℝ (Fin 4)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((hx.norm.inv₀ fun x => (one_pos.trans x.2).ne').smul hx).subtype_mk _).subtype_mk
      _).prodMk (hx.norm.subtype_mk _)

include hcone in
/-- The first homology of the end of the complement is infinite cyclic. -/
theorem nonempty_homology_one_end_addEquiv :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(endSet f)) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_homology_one_compl_carrier_addEquiv K
  have : ContractibleSpace ↥(Ioi (1 : ℝ)) := (convex_Ioi 1).contractibleSpace ⟨2, by norm_num⟩
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit ↥(Ioi (1 : ℝ))
  let h := (endHomeomorph K hcone).symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl ↥(K.carrierᶜ)).prodCongr u).trans
      (Homeomorph.prodPUnit ↥(K.carrierᶜ)).toHomotopyEquiv)
  exact ⟨(singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1 h).toAddEquiv.trans e⟩

include K hcone in
/-- The end of the complement is path-connected. -/
theorem pathConnectedSpace_end : PathConnectedSpace ↥(endSet f) := by
  have : PathConnectedSpace ↥(K.carrierᶜ) := Knot.Link.pathConnectedSpace_complement_knot K
  have : PathConnectedSpace ↥(Ioi (1 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioi 1).isPathConnected ⟨2, by norm_num⟩)
  exact (endHomeomorph K hcone).surjective.pathConnectedSpace (endHomeomorph K hcone).continuous

end CassonGordon
