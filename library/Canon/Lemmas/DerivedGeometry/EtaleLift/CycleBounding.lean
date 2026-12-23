import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsTensorContraction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsWeights
import Canon.Lemmas.DerivedGeometry.EtaleLift.PolynomialFibre

/-!
# Elements of degree one bound the null-homotopic cycles of `S ⊗ Ω(Δ^•)`

For a commutative dg algebra `S` over a `ℚ`-algebra, the simplicial algebra `Z₀(S ⊗ Ω(Δ^•))` of
degree-zero cycles, the simplicial module `(S ⊗ Ω(Δ^•))₁` and the differential between them are
bounding data (`DerivedGeometry.cycleBounding`): the module fills every sphere, by the barycentric
coordinates, and a cycle bounds as soon as one of its vertices does, by the Poincaré lemma.

So the space of maps out of an étale presentation into `S` is discrete.
-/

universe u

open CategoryTheory Simplicial Opposite TensorProduct

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k)

/-- The dg algebra `S ⊗ Ω(Δᵐ)`. -/
noncomputable abbrev formsAlg (a : SimplexCategoryᵒᵖ) : DGAlgCat.{u} k :=
  ((tensorForms S).obj a).obj

/-- Pullback along a map of simplices on `S ⊗ Ω`. -/
noncomputable abbrev formsAlgMap {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) :
    formsAlg S a ⟶ formsAlg S b :=
  ((tensorForms S).map θ).hom

/-- The simplicial group of elements of degree one of `S ⊗ Ω(Δ^•)`. -/
noncomputable def degreeOne : SimplicialObject AddCommGrpCat.{u} where
  obj a := AddCommGrpCat.of ((formsAlg S a).deg 1)
  map θ := AddCommGrpCat.ofHom
    ((formsAlgMap S θ).toAlgHom.toLinearMap.restrict
      fun _ h => (formsAlgMap S θ).map_mem h).toAddMonoidHom
  map_id a := by
    ext y
    show (formsAlgMap S (𝟙 a)).toAlgHom y.1 = y.1
    rw [formsAlgMap, (tensorForms S).map_id]
    rfl
  map_comp θ η := by
    ext y
    show (formsAlgMap S (θ ≫ η)).toAlgHom y.1 =
      (formsAlgMap S η).toAlgHom ((formsAlgMap S θ).toAlgHom y.1)
    rw [formsAlgMap, (tensorForms S).map_comp]
    rfl

/-- The differential from degree one to the cycles of degree zero. -/
noncomputable def degreeOneD (a : SimplexCategoryᵒᵖ) :
    (formsAlg S a).deg 1 →+ CommDGAlgCat.zeroCycles ((tensorForms S).obj a) where
  toFun y := ⟨(formsAlg S a).d y.1,
    by simpa using (formsAlg S a).d_mem y.2, (formsAlg S a).d_d _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The action of the cycles on the elements of degree one. -/
noncomputable def degreeOneAct (a : SimplexCategoryᵒᵖ) :
    CommDGAlgCat.zeroCycles ((tensorForms S).obj a) →+
      ((formsAlg S a).deg 1 →+ (formsAlg S a).deg 1) :=
  AddMonoidHom.mk' (fun c => AddMonoidHom.mk'
      (fun y => ⟨c.1 * y.1, by simpa using SetLike.mul_mem_graded c.2.1 y.2⟩)
      fun _ _ => Subtype.ext (mul_add _ _ _))
    fun _ _ => AddMonoidHom.ext fun _ => Subtype.ext (add_mul _ _ _)

/-- A coordinate of the simplex, as an element of degree zero of `S ⊗ Ω(Δᵐ)`. -/
noncomputable def coordinateElt (m : ℕ) (j : Fin (m + 1)) : (formsAlg S (op ⦋m⦌)).carrier :=
  (CommDGAlgCat.tensorRight S ((polynomialForms k).obj (op ⦋m⦌))).hom.toAlgHom
    (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m)
      (PolynomialForm.vertexCoordinate j))

/-- A coordinate has degree zero. -/
theorem coordinateElt_mem (m : ℕ) (j : Fin (m + 1)) :
    coordinateElt S m j ∈ (formsAlg S (op ⦋m⦌)).deg 0 := by
  refine DGAlgCat.Hom.map_mem _ ?_
  have h := PolynomialForm.coordinateMul_mem_deg (k := k) j (PolynomialForm.deg_one_mem (k := k) (m := m))
  rw [PolynomialForm.coordinateMul_apply, mul_one] at h
  exact h

/-- The restriction of a coordinate to a face. -/
theorem formsAlgMap_coordinateElt (n : ℕ) (j : Fin (n + 2)) (l : Fin (n + 2)) :
    (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom (coordinateElt S (n + 1) l) =
      (CommDGAlgCat.tensorRight S ((polynomialForms k).obj (op ⦋n⦌))).hom.toAlgHom
        (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n)
          (PolynomialForm.coordinateMap j.succAbove (PolynomialForm.vertexCoordinate l))) := by
  rw [← PolynomialForm.pullback_algebraMap]
  exact congrArg (fun f : (polynomialForms k).obj (op ⦋n + 1⦌) ⟶ (tensorForms S).obj (op ⦋n⦌) =>
      f.hom.toAlgHom (algebraMap (MvPolynomial (Fin (n + 1)) k) (PolynomialForm k (n + 1))
        (PolynomialForm.vertexCoordinate l)))
    (CommDGAlgCat.tensorRight_tensorMap (𝟙 S) ((polynomialForms k).map (SimplexCategory.δ j).op))

/-- Multiplication by the coordinates, as weights on the elements of degree one. -/
noncomputable def degreeOneWeights : VertexWeights (degreeOne S) where
  weight n l :=
    AddMonoidHom.mk'
      (fun y => ⟨coordinateElt S n l * y.1, by
        simpa using SetLike.mul_mem_graded (coordinateElt_mem S n l) y.2⟩)
      fun _ _ => Subtype.ext (mul_add _ _ _)
  sum_weight n y := by
    refine Subtype.ext ((AddSubmonoidClass.coe_finsetSum _ _).trans ?_)
    show ∑ l, coordinateElt S n l * y.1 = y.1
    rw [← Finset.sum_mul]
    have h : ∑ l, coordinateElt S n l = 1 := by
      have h₂ : ∑ l, algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n)
          (PolynomialForm.vertexCoordinate l) = 1 := by
        rw [← map_sum, PolynomialForm.sum_vertexCoordinate, map_one]
      let f := (CommDGAlgCat.tensorRight S ((polynomialForms k).obj (op ⦋n⦌))).hom.toAlgHom
      exact ((map_sum f _ _).symm.trans (congrArg f h₂)).trans (map_one f)
    rw [h, one_mul]
  δ_weight_self n j y := by
    refine Subtype.ext ?_
    show (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom (coordinateElt S (n + 1) j * y.1) = 0
    rw [map_mul, formsAlgMap_coordinateElt, PolynomialForm.coordinateMap_succAbove_self, map_zero]
    exact mul_eq_zero_of_left (map_zero _) _
  δ_weight n j l y := by
    refine Subtype.ext ?_
    show (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom
        (coordinateElt S (n + 1) (j.succAbove l) * y.1) =
      coordinateElt S n l * (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom y.1
    rw [map_mul, formsAlgMap_coordinateElt, PolynomialForm.coordinateMap_succAbove]
    rfl

/-- The degree-one part of a primitive is a primitive, for an element of degree zero. -/
theorem exists_deg_one_primitive (A : DGAlgCat.{u} k) {x z : A.carrier} (hx : x ∈ A.deg 0)
    (h : x = A.d z) : ∃ y ∈ A.deg 1, x = A.d y := by
  have key : ∀ w : A.carrier, (DirectSum.decompose A.deg (A.d w) 0 : A.carrier) =
      A.d (DirectSum.decompose A.deg w 1 : A.carrier) := by
    intro w
    induction w using DirectSum.Decomposition.inductionOn A.deg with
    | zero => simp
    | add w w' hw hw' =>
      simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hw, hw']
    | @homogeneous i w =>
      have hd : A.d (w : A.carrier) ∈ A.deg (i - 1) := A.d_mem w.2
      by_cases hi : i = 1
      · subst hi
        rw [DirectSum.decompose_of_mem_same A.deg (x := A.d (w : A.carrier)) (by simpa using hd),
          DirectSum.decompose_of_mem_same A.deg w.2]
      · rw [DirectSum.decompose_of_mem_ne A.deg hd (by omega),
          DirectSum.decompose_of_mem_ne A.deg w.2 hi, map_zero]
  refine ⟨_, (DirectSum.decompose A.deg z 1).2, ?_⟩
  rw [← key, ← h, DirectSum.decompose_of_mem_same A.deg hx]

/-- Forms with coefficients in `S`, as elements of `S ⊗ Ω(Δᵐ)`. -/
noncomputable def ofForms (a : SimplexCategoryᵒᵖ) :
    S.obj.carrier ⊗[k] PolynomialForm k a.unop.len ≃ₗ[k] (formsAlg S a).carrier :=
  GradedTensorProduct.of k S.obj.deg ((polynomialForms k).obj a).obj.deg

/-- A constant of `S ⊗ Ω(Δᵐ)`. -/
noncomputable def constForms (a : SimplexCategoryᵒᵖ) (c : S.obj.carrier) :
    (formsAlg S a).carrier :=
  (CommDGAlgCat.tensorLeftHom S ((polynomialForms k).obj a)).toAlgHom c

/-- A constant form is a constant. -/
theorem ofForms_tmul_one (a : SimplexCategoryᵒᵖ) (c : S.obj.carrier) :
    ofForms S a (c ⊗ₜ[k] 1) = constForms S a c :=
  rfl

/-- Pullback fixes the constants. -/
theorem formsAlgMap_constForms {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) (c : S.obj.carrier) :
    (formsAlgMap S θ).toAlgHom (constForms S a c) = constForms S b c :=
  congrArg (fun f : S ⟶ (tensorForms S).obj b => f.hom.toAlgHom c)
    (CommDGAlgCat.tensorLeft_tensorMap (𝟙 S) ((polynomialForms k).map θ))

/-- A cycle of degree zero of `S ⊗ Ω(Δᵐ)` that bounds at a vertex bounds. -/
theorem exists_primitive_of_vertex [Algebra ℚ k] {a : SimplexCategoryᵒᵖ} (θ : a ⟶ op ⦋0⦌)
    {x : (formsAlg S a).carrier} (hx : x ∈ (formsAlg S a).deg 0) (hdx : (formsAlg S a).d x = 0)
    {y₀ : (formsAlg S (op ⦋0⦌)).carrier}
    (hy₀ : (formsAlgMap S θ).toAlgHom x = (formsAlg S (op ⦋0⦌)).d y₀) :
    ∃ y ∈ (formsAlg S a).deg 1, x = (formsAlg S a).d y := by
  let p := CommDGAlgCat.degreeSign S
  have hp : ∀ c, p (p c) = c := by
    intro c
    induction c using DirectSum.Decomposition.inductionOn S.obj.deg with
    | zero => simp
    | add c c' hc hc' => simp [hc, hc']
    | @homogeneous i c =>
      simp only [p]
      rw [CommDGAlgCat.degreeSign_apply c.2, map_zsmul, CommDGAlgCat.degreeSign_apply c.2,
        smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hpd : ∀ c, p (S.obj.d c) = -S.obj.d (p c) := by
    intro c
    induction c using DirectSum.Decomposition.inductionOn S.obj.deg with
    | zero => simp
    | add c c' hc hc' => simp [hc, hc']; abel
    | @homogeneous i c =>
      simp only [p]
      rw [CommDGAlgCat.degreeSign_apply (S.obj.d_mem c.2), CommDGAlgCat.degreeSign_apply c.2,
        map_zsmul, Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one, Units.val_neg, neg_smul]
  obtain ⟨c, z, -, hxz⟩ := PolynomialForm.exists_cycle_add_boundary (k := k) (m := a.unop.len) hp
    hpd S.obj.d_d (x := (ofForms S a).symm x) hdx
  have hxz' : x = constForms S a c + (formsAlg S a).d (ofForms S a z) :=
    ((LinearEquiv.apply_symm_apply (ofForms S a) x).symm.trans
      (congrArg (ofForms S a) hxz)).trans (map_add (ofForms S a) _ _)
  have hmap : (formsAlgMap S θ).toAlgHom x = constForms S (op ⦋0⦌) c +
      (formsAlg S (op ⦋0⦌)).d ((formsAlgMap S θ).toAlgHom (ofForms S a z)) := by
    rw [hxz', map_add, (formsAlgMap S θ).map_d, formsAlgMap_constForms]
  have h : constForms S (op ⦋0⦌) c = (formsAlg S (op ⦋0⦌)).d
      (y₀ - (formsAlgMap S θ).toAlgHom (ofForms S a z)) := by
    rw [map_sub, ← hy₀, hmap, add_sub_cancel_right]
  obtain ⟨b, rfl⟩ := PolynomialForm.exists_primitive_of_tmul_one (k := k) (m := 0)
    (p := p) (dS := S.obj.d) (a := c)
    (y := (ofForms S (op ⦋0⦌)).symm (y₀ - (formsAlgMap S θ).toAlgHom (ofForms S a z)))
    ((ofForms S (op ⦋0⦌)).injective (h.trans (LinearEquiv.apply_symm_apply _ _).symm |>.trans rfl))
  refine exists_deg_one_primitive _ hx (z := constForms S a b + ofForms S a z) ?_
  rw [map_add, hxz']
  congr 1
  exact (CommDGAlgCat.tensorLeftHom S ((polynomialForms k).obj a)).map_d b

/-- **Bounding data of a dg algebra**: the elements of degree one of `S ⊗ Ω(Δ^•)` over the
simplicial algebra of cycles of degree zero. -/
noncomputable def cycleBounding [Algebra ℚ k] : BoundingData (cycleAlgebra S) where
  Y := degreeOne S
  δ :=
    { app := fun a => AddCommGrpCat.ofHom (degreeOneD S a)
      naturality := fun a b θ => by
        ext y
        refine Subtype.ext ?_
        exact ((formsAlgMap S θ).map_d y.1).symm }
  act := degreeOneAct S
  act_map θ c y := Subtype.ext (map_mul (formsAlgMap S θ).toAlgHom _ _)
  δ_act a c y := by
    refine Subtype.ext ?_
    show (formsAlg S a).d (c.1 * y.1) = c.1 * (formsAlg S a).d y.1
    rw [(formsAlg S a).d_mul y.1 c.2.1, c.2.2, zero_mul, zero_add, Int.negOnePow_zero,
      Units.val_one, one_smul]
  fill _ hy := (degreeOneWeights S).exists_faces_eq hy
  mem_range {a} θ x h := by
    obtain ⟨y₀, hy₀⟩ := h
    obtain ⟨y, hy, e⟩ :=
      exists_primitive_of_vertex S θ x.2.1 x.2.2 (y₀ := y₀.1) (congrArg Subtype.val hy₀).symm
    exact ⟨⟨y, hy⟩, Subtype.ext e.symm⟩

end DerivedGeometry
