/-
The bialgebra of unframed chord diagrams.
-/
import Canon.ChordDiagram.Primitive
import Canon.Lemmas.ChordDiagram.CoproductLaws
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.RingTheory.Bialgebra.PrimitiveElement

/-!
# The bialgebra of unframed chord diagrams

The algebra of unframed chord diagrams on a circle is a quotient of the bialgebra of chord
diagrams modulo the four-term relations, and the coproduct `ChordDiagram.ReducedSpace.comul` and
the coefficient of the diagram without chords make it a bialgebra. The primitive part of degree
`n` consists of the primitive elements of this bialgebra that have degree `n`.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- The coproduct of unframed chord diagrams commutes with the projection from chord diagrams. -/
theorem ReducedSpace.comul_toReduced {k : ℕ} (x : Space R k) :
    ReducedSpace.comul R k (Space.toReduced R k x)
      = TensorProduct.map (Space.toReduced R k) (Space.toReduced R k)
          (ChordDiagram.comul R k x) := by
  have h : (ReducedSpace.comul R k).comp (Space.toReduced R k)
      = (TensorProduct.map (Space.toReduced R k) (Space.toReduced R k)).comp
          (ChordDiagram.comul R k) := by
    refine Space.hom_ext fun D => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.toReduced_of]
    exact (Finsupp.linearCombination_single R 1 D).trans (one_smul R _)
  exact LinearMap.congr_fun h x

/-- A diagram without chords has no isolated chord. -/
theorem OnCircles.not_hasIsolatedChord_of_order_eq_zero {D : OnCircles 1} (h : D.order = 0) :
    ¬ D.HasIsolatedChord := by
  rw [OnCircles.order_eq_zero_iff_eq_mk_empty] at h
  subst h
  decide

/-- The counit of unframed chord diagrams: the coefficient of the diagram without chords. -/
def ReducedSpace.counit : ReducedSpace R 1 →ₗ[R] R :=
  (fourTerm R 1 ⊔ oneTerm R 1).liftQ
    (Finsupp.linearCombination R fun D : OnCircles 1 => if D.order = 0 then (1 : R) else 0)
    (sup_le (fourTerm_le_ker_linearCombination_order R 1 fun n => if n = 0 then (1 : R) else 0)
      (Submodule.span_le.mpr fun x hx => by
        obtain ⟨D, hD, rfl⟩ := hx
        rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul,
          if_neg fun h => OnCircles.not_hasIsolatedChord_of_order_eq_zero h hD]))

/-- The counit commutes with the projection from chord diagrams. -/
theorem ReducedSpace.counit_toReduced (x : Space R 1) :
    ReducedSpace.counit R (Space.toReduced R 1 x) = (Space.unitCounit R).2 x := by
  have h : (ReducedSpace.counit R).comp (Space.toReduced R 1) = (Space.unitCounit R).2 :=
    Space.hom_ext fun D => rfl
  exact LinearMap.congr_fun h x

/-- The projection from chord diagrams respects products of tensors. -/
theorem Space.map_toReduced_mul (p q : Space R 1 ⊗[R] Space R 1) :
    TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1) (p * q)
      = TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1) p
        * TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1) q := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul a b =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [mul_add, map_add, hc, hd]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, Space.toReduced_mul]

/-- The coalgebra of unframed chord diagrams on a circle. -/
instance ReducedSpace.instCoalgebra : Coalgebra R (ReducedSpace R 1) where
  comul := ReducedSpace.comul R 1
  counit := ReducedSpace.counit R
  coassoc := LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := Space.toReduced_surjective R x
    have h := ChordDiagram.comul_coassoc R a
    let π := Space.toReduced R 1
    have hr : ∀ z : Space R 1 ⊗[R] Space R 1,
        LinearMap.rTensor (ReducedSpace R 1) (ReducedSpace.comul R 1) (TensorProduct.map π π z)
          = TensorProduct.map (TensorProduct.map π π) π
              (LinearMap.rTensor (Space R 1) (ChordDiagram.comul R 1) z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp [π, ReducedSpace.comul_toReduced]
    have hl : ∀ z : Space R 1 ⊗[R] Space R 1,
        LinearMap.lTensor (ReducedSpace R 1) (ReducedSpace.comul R 1) (TensorProduct.map π π z)
          = TensorProduct.map π (TensorProduct.map π π)
              (LinearMap.lTensor (Space R 1) (ChordDiagram.comul R 1) z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp [π, ReducedSpace.comul_toReduced]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [ReducedSpace.comul_toReduced, hr, hl, ← h, TensorProduct.map_map_assoc]
  rTensor_counit_comp_comul := LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := Space.toReduced_surjective R x
    have h := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := R) (A := Space R 1)) a
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at h ⊢
    have hz : ∀ z : Space R 1 ⊗[R] Space R 1,
        LinearMap.rTensor (ReducedSpace R 1) (ReducedSpace.counit R)
            (TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1) z)
          = LinearMap.lTensor R (Space.toReduced R 1)
              (LinearMap.rTensor (Space R 1) (Space.unitCounit R).2 z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp [ReducedSpace.counit_toReduced]
    rw [ReducedSpace.comul_toReduced, hz]
    exact (congrArg (LinearMap.lTensor R (Space.toReduced R 1)) h).trans (by simp)
  lTensor_counit_comp_comul := LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := Space.toReduced_surjective R x
    have h := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := R) (A := Space R 1)) a
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.flip_apply] at h ⊢
    have hz : ∀ z : Space R 1 ⊗[R] Space R 1,
        LinearMap.lTensor (ReducedSpace R 1) (ReducedSpace.counit R)
            (TensorProduct.map (Space.toReduced R 1) (Space.toReduced R 1) z)
          = LinearMap.rTensor R (Space.toReduced R 1)
              (LinearMap.lTensor (Space R 1) (Space.unitCounit R).2 z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp [ReducedSpace.counit_toReduced]
    rw [ReducedSpace.comul_toReduced, hz]
    exact (congrArg (LinearMap.rTensor R (Space.toReduced R 1)) h).trans (by simp)

/-- The bialgebra of unframed chord diagrams on a circle. -/
instance ReducedSpace.instBialgebra : Bialgebra R (ReducedSpace R 1) :=
  Bialgebra.mk' R (ReducedSpace R 1)
    (by
      change ReducedSpace.counit R 1 = 1
      rw [← Space.toReduced_one, ReducedSpace.counit_toReduced, Space.unitCounit_snd_one])
    (fun {a b} => by
      obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
      obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
      change ReducedSpace.counit R _ = ReducedSpace.counit R _ * ReducedSpace.counit R _
      rw [← Space.toReduced_mul, ReducedSpace.counit_toReduced, ReducedSpace.counit_toReduced,
        ReducedSpace.counit_toReduced, Space.unitCounit_snd_mul])
    (by
      change ReducedSpace.comul R 1 1 = 1
      rw [← Space.toReduced_one, ReducedSpace.comul_toReduced, ChordDiagram.comul_one,
        TensorProduct.map_tmul, Space.toReduced_one, Algebra.TensorProduct.one_def])
    (fun {a b} => by
      obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
      obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
      change ReducedSpace.comul R 1 _ = ReducedSpace.comul R 1 _ * ReducedSpace.comul R 1 _
      rw [← Space.toReduced_mul, ReducedSpace.comul_toReduced, ReducedSpace.comul_toReduced,
        ReducedSpace.comul_toReduced, ChordDiagram.comul_mul, Space.map_toReduced_mul])

/-- The primitive part of degree `n` consists of the primitive elements of the bialgebra of
unframed chord diagrams that have degree `n`. -/
theorem ReducedSpace.primitivePart_eq_degree_inf (n : ℕ) :
    ReducedSpace.primitivePart R n
      = ReducedSpace.degree R 1 n ⊓ Bialgebra.primitiveSubmodule R (ReducedSpace R 1) := by
  ext x
  rw [ReducedSpace.primitivePart, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [sub_sub, sub_eq_zero]
  rfl

end ChordDiagram

end
