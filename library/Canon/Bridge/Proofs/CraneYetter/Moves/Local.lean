import Canon.Bridge.Proofs.CraneYetter.Moves.Cancel
import Canon.Bridge.Proofs.CraneYetter.Moves.ThreeThree

/-!
# The identities of two 4-simplices with four and of one with five

Two positive 4-simplices with a common tetrahedron are, up to the dimension of the category, the
four others of their six vertices with the labels and indices of the interior faces summed; one
4-simplex is likewise the five others, up to the fourth power of the dimension.

## Main results

* `CraneYetter.Bridge.sum_two_four`: two simplices against four.
* `CraneYetter.Bridge.sum_one_five`: one simplex against five.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [DecidableEq ι] {J : ι → C} {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- The maps of the even faces weighted by the opposite simplex add up to the dimension of the
category times the composite through the interior triangle. -/
theorem sum_fifteenJNeg_smul_evenMaps (hJ : IsCompleteSimpleFamily k J)
    {a034 a023 a012 a234 a124 a014 y : C}
    (E4 : ∀ a013 a123, Frame k (a023 ⊗ a012) (J a123 ⊗ J a013) μ)
    (E2 : ∀ a013 a134, Frame k (a034 ⊗ J a013) (J a134 ⊗ a014) μ)
    (E0 : ∀ a134 a123, Frame k (J a134 ⊗ J a123) (a234 ⊗ a124) μ)
    (U1 : a034 ⊗ a023 ⟶ a234 ⊗ y) (U3 : y ⊗ a012 ⟶ a124 ⊗ a014) :
    ∑ a134, ∑ a123, ∑ a013, (qdim k (J a134) * qdim k (J a123) * qdim k (J a013)) •
      ∑ i0, ∑ i2, ∑ i4,
        fifteenJNeg k U1 U3 ((E0 a134 a123).dual i0) ((E2 a013 a134).dual i2)
            ((E4 a013 a123).dual i4) •
          evenMaps ((E4 a013 a123).vec i4) ((E2 a013 a134).vec i2) ((E0 a134 a123).vec i0) =
      familyDimension k J • through U1 U3 := by
  classical
  let P (a : ι) : Frame k (a034 ⊗ a023) (a234 ⊗ J a) _ := Frame.ofBasis (finBasis k _)
  let G (a : ι) : Frame k (J a ⊗ a012) (a124 ⊗ a014) _ := Frame.ofBasis (finBasis k _)
  refine Eq.trans (sum_trace_through_smul hJ P G _).symm
    (Eq.trans ?_ (sum_trace_through_smul hJ P G (familyDimension k J • through U1 U3)))
  refine Finset.sum_congr rfl fun a _ => congrArg _ <| Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => congrArg (· • _) ?_
  rw [Linear.smul_comp, map_smul, smul_eq_mul, ← sum_fifteenJPos_mul_fifteenJNeg hJ E4 E2 E0]
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul,
    fifteenJPos_eq_traceScalar, mul_comm (fifteenJNeg k U1 U3 _ _ _)]

section Two

variable {a012 a014 a015 a023 a024 a025 a034 a035 a045 a124 a125 a145 a234 a235 a245 a345 : C}

/-- Two simplices with a common tetrahedron against the four others of their six vertices. -/
theorem sum_two_four (hJ : IsCompleteSimpleFamily k J)
    (E0123 : ∀ a013 a123, Frame k (a023 ⊗ a012) (J a123 ⊗ J a013) μ)
    (E0134 : ∀ a013 a134, Frame k (a034 ⊗ J a013) (J a134 ⊗ a014) μ)
    (E1234 : ∀ a134 a123, Frame k (J a134 ⊗ J a123) (a234 ⊗ a124) μ)
    (E1345 : ∀ a134 y, Frame k (a145 ⊗ J a134) (a345 ⊗ J y) μ)
    (E0135 : ∀ a013 y, Frame k (a035 ⊗ J a013) (J y ⊗ a015) μ)
    (E1235 : ∀ a123 y, Frame k (J y ⊗ J a123) (a235 ⊗ a125) μ)
    (E0245 : Frame k (a045 ⊗ a024) (a245 ⊗ a025) κ)
    (b : a034 ⊗ a023 ⟶ a234 ⊗ a024) (c : a024 ⊗ a012 ⟶ a124 ⊗ a014)
    (u0145 : a045 ⊗ a014 ⟶ a145 ⊗ a015) (u1245 : a145 ⊗ a124 ⟶ a245 ⊗ a125)
    (u2345 : a245 ⊗ a234 ⟶ a345 ⊗ a235) (d0125 : a125 ⊗ a015 ⟶ a025 ⊗ a012)
    (d0235 : a235 ⊗ a025 ⟶ a035 ⊗ a023) (d0345 : a345 ⊗ a035 ⟶ a045 ⊗ a034) :
    familyDimension k J * ∑ m,
        fifteenJPos k b (E0245.vec m) u2345 d0235 d0345 *
        fifteenJPos k c u0145 u1245 d0125 (E0245.dual m) =
      ∑ a134, ∑ a123, ∑ a013, (qdim k (J a134) * qdim k (J a123) * qdim k (J a013)) *
        ∑ i0, ∑ i2, ∑ i4,
          fifteenJNeg k b c ((E1234 a134 a123).dual i0) ((E0134 a013 a134).dual i2)
              ((E0123 a013 a123).dual i4) *
            ∑ y, qdim k (J y) * ∑ p, ∑ q, ∑ r,
              fifteenJPos k ((E1234 a134 a123).vec i0) u1245 u2345 ((E1235 a123 y).dual r)
                  ((E1345 a134 y).dual p) *
              fifteenJPos k ((E0134 a013 a134).vec i2) u0145 ((E1345 a134 y).vec p)
                  ((E0135 a013 y).dual q) d0345 *
              fifteenJPos k ((E0123 a013 a123).vec i4) ((E0135 a013 y).vec q)
                  ((E1235 a123 y).vec r) d0125 d0235 := by
  have h := congrArg (oldPair k u0145 u1245 u2345 d0125 d0235 d0345)
    (sum_fifteenJNeg_smul_evenMaps hJ E0123 E0134 E1234 b c)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [sum_oldPair, ← h]
  simp only [sum_three_new _ _ _ _ _ _ _ _ _ hJ]

end Two

omit [DecidableEq ι] in
/-- A weighted sum over three labels with a sum over indices brought inside. -/
theorem sum_mul_sum₃ {β : Type*} [Fintype β] {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype α₃] (a : β → k) (c : α₁ → α₂ → α₃ → k) (G : β → α₁ → α₂ → α₃ → k) :
    ∑ m, a m * ∑ x, ∑ y, ∑ z, c x y z * G m x y z =
      ∑ x, ∑ y, ∑ z, c x y z * ∑ m, a m * G m x y z := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun m _ => by ring

section One

variable {a023 a024 a034 a035 a045 a234 a235 a245 a345 : C} {z : ι}

/-- A pair of opposite simplices with four interior tetrahedra. -/
theorem sum_four_pair (hJ : IsCompleteSimpleFamily k J)
    (E0124 : ∀ a012 a124 a014, Frame k (a024 ⊗ J a012) (J a124 ⊗ J a014) μ)
    (E0145 : ∀ a014 a145 a015, Frame k (a045 ⊗ J a014) (J a145 ⊗ J a015) μ)
    (E1245 : ∀ a145 a124 a125, Frame k (J a145 ⊗ J a124) (a245 ⊗ J a125) μ)
    (E0125 : ∀ a012 a125 a015, Frame k (J z ⊗ J a012) (J a125 ⊗ J a015) μ)
    (e : a045 ⊗ a024 ⟶ a245 ⊗ J z) (e' : a245 ⊗ J z ⟶ a045 ⊗ a024) :
    ∑ a012, ∑ a125, ∑ a015, (qdim k (J a012) * qdim k (J a125) * qdim k (J a015)) * ∑ n,
      ∑ a145, ∑ a124, ∑ a014, (qdim k (J a145) * qdim k (J a124) * qdim k (J a014)) *
        ∑ i0, ∑ i2, ∑ i4,
          fifteenJPos k ((E0124 a012 a124 a014).vec i4) ((E0145 a014 a145 a015).vec i2)
              ((E1245 a145 a124 a125).vec i0) ((E0125 a012 a125 a015).dual n) e' *
            fifteenJNeg k e ((E0125 a012 a125 a015).vec n) ((E1245 a145 a124 a125).dual i0)
              ((E0145 a014 a145 a015).dual i2) ((E0124 a012 a124 a014).dual i4) =
      familyDimension k J ^ 3 * traceScalar k (a045 ⊗ a024) (e ≫ e') := by
  have hd : ∀ a012, ∑ a125, ∑ a015, (qdim k (J a125) * qdim k (J a015)) *
      ∑ n, traceScalar k (J z ⊗ J a012)
        ((E0125 a012 a125 a015).vec n ≫ (E0125 a012 a125 a015).dual n) =
      familyDimension k J * (qdim k (J z) * qdim k (J a012)) := fun a012 => by
    have h := congrArg (traceScalar k (J z ⊗ J a012))
      (sum_bubble hJ (J z ⊗ J a012) fun q p => (E0125 a012 q p).symm)
    simpa [Frame.symm, traceScalar_id, qdim_tensor_eq] using h
  calc _ = ∑ a012, qdim k (J a012) * (familyDimension k J * traceScalar k (a045 ⊗ a024) (e ≫ e') /
        qdim k (J z) * ∑ a125, ∑ a015, (qdim k (J a125) * qdim k (J a015)) *
          ∑ n, traceScalar k (J z ⊗ J a012)
            ((E0125 a012 a125 a015).vec n ≫ (E0125 a012 a125 a015).dual n)) := by
        have hk := fun a012 a125 a015 n => sum_fifteenJPos_mul_fifteenJNeg hJ
          (fun a014 a124 => E0124 a012 a124 a014) (fun a014 a145 => E0145 a014 a145 a015)
          (fun a145 a124 => E1245 a145 a124 a125) ((E0125 a012 a125 a015).dual n) e' e
          ((E0125 a012 a125 a015).vec n)
        refine Finset.sum_congr rfl fun a012 _ => ?_
        simp only [hk, traceScalar_through_comp hJ, dite_true, eqToHom_refl, Category.id_comp,
          Category.comp_id]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a125 _ => Finset.sum_congr rfl fun a015 _ =>
          Finset.sum_congr rfl fun n _ => ?_
        ring
    _ = _ := by
        simp only [hd]
        have hz := qdim_family_ne_zero hJ z
        calc _ = ∑ a, familyDimension k J ^ 2 * traceScalar k (a045 ⊗ a024) (e ≫ e') *
              qdim k (J a) ^ 2 := Finset.sum_congr rfl fun a _ => by field_simp
          _ = _ := by rw [← Finset.mul_sum, ← familyDimension]; ring

/-- One simplex against the five others of six vertices. -/
theorem sum_one_five (hJ : IsCompleteSimpleFamily k J)
    (E0124 : ∀ a012 a124 a014, Frame k (a024 ⊗ J a012) (J a124 ⊗ J a014) μ)
    (E0145 : ∀ a014 a145 a015, Frame k (a045 ⊗ J a014) (J a145 ⊗ J a015) μ)
    (E1245 : ∀ a145 a124 a125, Frame k (J a145 ⊗ J a124) (a245 ⊗ J a125) μ)
    (E0125 : ∀ a012 a125 a015, Frame k (J z ⊗ J a012) (J a125 ⊗ J a015) μ)
    (E0123 : ∀ a012 a013 a123, Frame k (a023 ⊗ J a012) (J a123 ⊗ J a013) μ)
    (E0134 : ∀ a014 a013 a134, Frame k (a034 ⊗ J a013) (J a134 ⊗ J a014) μ)
    (E1234 : ∀ a124 a134 a123, Frame k (J a134 ⊗ J a123) (a234 ⊗ J a124) μ)
    (E1345 : ∀ a145 a134 y, Frame k (J a145 ⊗ J a134) (a345 ⊗ J y) μ)
    (E0135 : ∀ a015 a013 y, Frame k (a035 ⊗ J a013) (J y ⊗ J a015) μ)
    (E1235 : ∀ a125 a123 y, Frame k (J y ⊗ J a123) (a235 ⊗ J a125) μ)
    (b : a034 ⊗ a023 ⟶ a234 ⊗ a024) (e : a045 ⊗ a024 ⟶ a245 ⊗ J z)
    (u2345 : a245 ⊗ a234 ⟶ a345 ⊗ a235)
    (d0235 : a235 ⊗ J z ⟶ a035 ⊗ a023) (d0345 : a345 ⊗ a035 ⟶ a045 ⊗ a034) :
    familyDimension k J ^ 4 * fifteenJPos k b e u2345 d0235 d0345 =
      ∑ a012, ∑ a125, ∑ a015, (qdim k (J a012) * qdim k (J a125) * qdim k (J a015)) * ∑ n,
        ∑ a145, ∑ a124, ∑ a014, (qdim k (J a145) * qdim k (J a124) * qdim k (J a014)) *
          ∑ i0, ∑ i2, ∑ i4,
            fifteenJNeg k e ((E0125 a012 a125 a015).vec n) ((E1245 a145 a124 a125).dual i0)
                ((E0145 a014 a145 a015).dual i2) ((E0124 a012 a124 a014).dual i4) *
              ∑ a134, ∑ a123, ∑ a013,
                (qdim k (J a134) * qdim k (J a123) * qdim k (J a013)) *
                ∑ j0, ∑ j2, ∑ j4,
                  fifteenJNeg k b ((E0124 a012 a124 a014).vec i4)
                      ((E1234 a124 a134 a123).dual j0) ((E0134 a014 a013 a134).dual j2)
                      ((E0123 a012 a013 a123).dual j4) *
                    ∑ y, qdim k (J y) * ∑ p, ∑ q, ∑ r,
                      fifteenJPos k ((E1234 a124 a134 a123).vec j0)
                          ((E1245 a145 a124 a125).vec i0) u2345 ((E1235 a125 a123 y).dual r)
                          ((E1345 a145 a134 y).dual p) *
                      fifteenJPos k ((E0134 a014 a013 a134).vec j2)
                          ((E0145 a014 a145 a015).vec i2) ((E1345 a145 a134 y).vec p)
                          ((E0135 a015 a013 y).dual q) d0345 *
                      fifteenJPos k ((E0123 a012 a013 a123).vec j4) ((E0135 a015 a013 y).vec q)
                          ((E1235 a125 a123 y).vec r) ((E0125 a012 a125 a015).dual n) d0235 := by
  classical
  let G : Frame k (a045 ⊗ a024) (a245 ⊗ J z) _ := Frame.ofBasis (finBasis k _)
  let Φ : (a045 ⊗ a024 ⟶ a245 ⊗ J z) →ₗ[k] k :=
    { toFun := fun g => fifteenJPos k b g u2345 d0235 d0345
      map_add' := fun g g' => by
        simp only [fifteenJPos, ← traceScalar_apply, MonoidalPreadditive.whiskerLeft_add,
          Preadditive.add_comp, Preadditive.comp_add, map_add]
      map_smul' := fun r g => by
        simp only [fifteenJPos, ← traceScalar_apply, MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp, Linear.comp_smul, map_smul, RingHom.id_apply] }
  have hm : ∑ m, traceScalar k (a045 ⊗ a024) (e ≫ G.dual m) *
      fifteenJPos k b (G.vec m) u2345 d0235 d0345 = fifteenJPos k b e u2345 d0235 d0345 :=
    G.sum_trace_mul Φ e
  have hpair := fun m => sum_four_pair hJ E0124 E0145 E1245 E0125 e (G.dual m)
  calc _ = familyDimension k J * ∑ m, fifteenJPos k b (G.vec m) u2345 d0235 d0345 *
        (familyDimension k J ^ 3 * traceScalar k (a045 ⊗ a024) (e ≫ G.dual m)) := by
        rw [← hm, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ a012, ∑ a125, ∑ a015, (qdim k (J a012) * qdim k (J a125) * qdim k (J a015)) * ∑ n,
          ∑ a145, ∑ a124, ∑ a014, (qdim k (J a145) * qdim k (J a124) * qdim k (J a014)) *
            ∑ i0, ∑ i2, ∑ i4,
              fifteenJNeg k e ((E0125 a012 a125 a015).vec n) ((E1245 a145 a124 a125).dual i0)
                  ((E0145 a014 a145 a015).dual i2) ((E0124 a012 a124 a014).dual i4) *
                (familyDimension k J * ∑ m,
                  fifteenJPos k b (G.vec m) u2345 d0235 d0345 *
                    fifteenJPos k ((E0124 a012 a124 a014).vec i4)
                      ((E0145 a014 a145 a015).vec i2) ((E1245 a145 a124 a125).vec i0)
                      ((E0125 a012 a125 a015).dual n) (G.dual m)) := by
        rw [Finset.sum_congr rfl fun m _ => congrArg _ (hpair m).symm, sum_mul_sum₃,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a012 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a125 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a015 _ => ?_
        rw [mul_left_comm, Finset.sum_congr rfl fun m _ => Finset.mul_sum .., Finset.sum_comm,
          Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
        rw [sum_mul_sum₃, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a145 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a124 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a014 _ => ?_
        rw [mul_left_comm]
        refine congrArg _ ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i2 _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i4 _ => Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun a012 _ => Finset.sum_congr rfl fun a125 _ =>
          Finset.sum_congr rfl fun a015 _ => congrArg _ <| Finset.sum_congr rfl fun n _ =>
            Finset.sum_congr rfl fun a145 _ => Finset.sum_congr rfl fun a124 _ =>
              Finset.sum_congr rfl fun a014 _ => congrArg _ <| Finset.sum_congr rfl fun i0 _ =>
                Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i4 _ => congrArg _ ?_
        exact sum_two_four hJ (E0123 a012) (E0134 a014) (E1234 a124) (E1345 a145) (E0135 a015)
          (E1235 a125) G b ((E0124 a012 a124 a014).vec i4) ((E0145 a014 a145 a015).vec i2)
          ((E1245 a145 a124 a125).vec i0) u2345 ((E0125 a012 a125 a015).dual n) d0235 d0345

end One

end CraneYetter.Bridge
