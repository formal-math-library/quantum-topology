import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.TensorGeometric
import Canon.Lemmas.Khovanov.ArcAlgebra.ArcAlgebraZero

/-!
# Tensor products of geometric bimodules and modules

The arc ring on no points is the ring of integers, so a left module is a bimodule with no points on
the right, and the tensor product of a bimodule and a left module is a special case of that of two
bimodules.
-/

open CategoryTheory Khovanov
open Published.Links.ArcAlgebra (arcEquiv arcEquiv_mul arcEquiv_one arcEquiv_mem_grading_iff)
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ}

/-- The arc ring on no points is the ring of integers. -/
def arcZeroEquiv : ArcRing 0 ≃ₗ[ℤ] ℤ :=
  ((arcEquiv 0).symm.trans KhovanovArc.arcAlgebraZeroEquiv.toAddEquiv).toIntLinearEquiv

/-- Its product is that of the integers. -/
theorem arcZeroEquiv_mul (x y : ArcRing 0) :
    arcZeroEquiv (ArcAlgebra.mul (comul ℤ) x y) = arcZeroEquiv x * arcZeroEquiv y := by
  obtain ⟨x, rfl⟩ := (arcEquiv 0).surjective x
  obtain ⟨y, rfl⟩ := (arcEquiv 0).surjective y
  rw [← arcEquiv_mul]
  show KhovanovArc.arcAlgebraZeroEquiv ((arcEquiv 0).symm (arcEquiv 0 (x * y))) =
    KhovanovArc.arcAlgebraZeroEquiv ((arcEquiv 0).symm (arcEquiv 0 x)) *
      KhovanovArc.arcAlgebraZeroEquiv ((arcEquiv 0).symm (arcEquiv 0 y))
  simp only [AddEquiv.symm_apply_apply, map_mul]

/-- Its unit is that of the integers. -/
theorem arcZeroEquiv_one : arcZeroEquiv (ArcAlgebra.one ℤ (DualNumber ℤ) 0) = 1 := by
  rw [← arcEquiv_one]
  show KhovanovArc.arcAlgebraZeroEquiv ((arcEquiv 0).symm (arcEquiv 0 1)) = 1
  rw [AddEquiv.symm_apply_apply, map_one]

/-- All of the arc ring on no points has degree zero. -/
theorem eq_zero_of_mem_arcRingGrading {j : ℤ} (hj : j ≠ 0) {y : ArcRing 0}
    (hy : y ∈ arcRingGrading 0 j) : y = 0 := by
  obtain ⟨y, rfl⟩ := (arcEquiv 0).surjective y
  rw [arcEquiv_mem_grading_iff] at hy
  have h : y = 0 := funext fun v => by
    by_contra hv
    exact hj ((hy v hv).symm.trans (KhovanovArc.mem_grading_zero_zero y v hv))
  rw [h, map_zero]

/-- A left module, as a bimodule with no points on the right. -/
def ofModule (N : ArcModule n) : ArcBimodule n 0 where
  carrier := N.carrier
  grading := N.grading
  isInternal := N.isInternal
  actLeft := N.act
  actRight := (LinearMap.lsmul ℤ N.carrier).flip.compl₂ arcZeroEquiv.toLinearMap
  actLeft_mul := N.act_mul
  actLeft_one := N.act_one
  actRight_mul v x y := by
    show arcZeroEquiv (ArcAlgebra.mul (comul ℤ) x y) • v = arcZeroEquiv y • arcZeroEquiv x • v
    rw [arcZeroEquiv_mul, mul_comm, mul_smul]
  actRight_one v := by
    show arcZeroEquiv _ • v = v
    rw [arcZeroEquiv_one, one_smul]
  act_comm x v y := map_zsmul (N.act x) (arcZeroEquiv y) v
  actLeft_mem := N.act_mem
  actRight_mem i j v y hv hy := by
    show arcZeroEquiv y • v ∈ N.grading (i + j)
    by_cases hj : j = 0
    · rw [hj, add_zero]
      exact Submodule.smul_mem _ _ hv
    · rw [eq_zero_of_mem_arcRingGrading hj hy, map_zero, zero_smul]
      exact zero_mem _

/-- A map of left modules, as a map of bimodules. -/
def ofModuleMap {N N' : ArcModule n} (f : N ⟶ N') : ofModule N ⟶ ofModule N' :=
  ⟨f.1, f.2.1, fun v y => map_zsmul f.1 (arcZeroEquiv y) v, f.2.2⟩

/-- A finitely generated bimodule as a left module. -/
def toModule (M : ArcBimodule m n) (h : Module.Finite ℤ M.carrier) : ArcModule m where
  carrier := M.carrier
  grading := M.grading
  isInternal := M.isInternal
  act := M.actLeft
  act_mul := M.actLeft_mul
  act_one := M.actLeft_one
  act_mem := M.actLeft_mem
  finite := h

/-- A map of bimodules, as a map of left modules. -/
def toModuleMap {M M' : ArcBimodule m n} {h : Module.Finite ℤ M.carrier}
    {h' : Module.Finite ℤ M'.carrier} (f : M ⟶ M') : toModule M h ⟶ toModule M' h' :=
  ⟨f.1, f.2.1, f.2.2.2⟩

/-- The elements of a geometric bimodule form a finitely generated group. -/
theorem finite_of_isGeometric {M : ArcBimodule m n} (hM : M.IsGeometric) :
    Module.Finite ℤ M.carrier :=
  isGeometric_induction (P := fun M => Module.Finite ℤ M.carrier)
    (fun e _ => Module.Finite.equiv (equivOfIso e)) (inferInstanceAs (Module.Finite ℤ PUnit))
    (fun _ _ => Module.Finite.prod) (fun T _ => by
      obtain ⟨κ, h⟩ := exists_isCode T
      let s : (crossinglessCode κ T.numCircles).State := fun k => k.elim0
      have : Module.Finite ℤ (codeBimodule _ s).carrier :=
        inferInstanceAs (Module.Finite ℤ (KhovanovArc.Generator _ s → ℤ))
      exact Module.Finite.equiv (equivOfIso (flatIso h (s := s)) : _ ≃ₗ[ℤ] (flat T).carrier)) hM

/-- The tensor product of finitely generated bimodules is finitely generated. -/
theorem finite_tensor {k : ℕ} {M : ArcBimodule k m} {N : ArcBimodule m n}
    (hM : Module.Finite ℤ M.carrier) (hN : Module.Finite ℤ N.carrier) :
    Module.Finite ℤ (tensor M N).carrier :=
  have : Module.Finite ℤ (M.carrier ⊗[ℤ] N.carrier) := Module.Finite.tensorProduct ℤ _ _
  Module.Finite.quotient ℤ (balancedRel M.actRight N.actLeft)

/-- The tensor product of geometric bimodules and left modules, as a bifunctor. -/
def moduleFunctor (m n : ℕ) : GeometricBimodule m n ⥤ ArcModule n ⥤ ArcModule m where
  obj M :=
    { obj := fun N => toModule (tensor M.obj (ofModule N))
        (finite_tensor (finite_of_isGeometric M.property) N.finite)
      map := fun g => toModuleMap (tensorMap (𝟙 M.obj) (ofModuleMap g))
      map_id := fun _ => Subtype.ext (tensor_ext fun _ _ => rfl)
      map_comp := fun _ _ => Subtype.ext (tensor_ext fun _ _ => rfl) }
  map f :=
    { app := fun N => toModuleMap (tensorMap f.hom (𝟙 (ofModule N)))
      naturality := fun _ _ _ => Subtype.ext (tensor_ext fun _ _ => rfl) }
  map_id _ := NatTrans.ext (funext fun _ => Subtype.ext (tensor_ext fun _ _ => rfl))
  map_comp _ _ := NatTrans.ext (funext fun _ => Subtype.ext (tensor_ext fun _ _ => rfl))

end ComplementaryLemmas.GeometricBimodule
