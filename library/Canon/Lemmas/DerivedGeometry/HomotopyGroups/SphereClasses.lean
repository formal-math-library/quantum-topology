import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereCycles

/-!
# Classes of maps from spheres to the cycles of `S ⊗ Ω(Δ^•)`

Over a `ℚ`-algebra a map from the `n`-sphere to the cycles of degree zero of `S ⊗ Ω(Δ^•)` has
the class of a map given by two cycles, of degrees `0` and `n`, and such a map has the class of
the zero map only if both cycles are boundaries. The components of the simplicial set of cycles
are the classes of cycles of degree zero modulo boundaries.

* `DerivedGeometry.classOf_eq_of_faces`: maps whose faces differ by boundaries have one class.
* `DerivedGeometry.exists_classOf_eq_sphereMap`: every class is that of two cycles.
* `DerivedGeometry.exists_primitives_of_sphereMap`: the null classes come from boundaries.
* `DerivedGeometry.mk_constCycle_eq_of_boundary`: the components.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory TensorProduct DirectSum
open DerivedGeometry.PolynomialForm (formsTensor)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {S : CommDGAlgCat.{u} k}

/-- A constant cycle. -/
def constCycle (d : SimplexCategoryᵒᵖ) :
    CommDGAlgCat.zeroCycles S →ₐ[k] CommDGAlgCat.zeroCycles ((tensorForms S).obj d) :=
  CommDGAlgCat.zeroCyclesMap ((constIncl S).app d)

theorem val_constCycle (d : SimplexCategoryᵒᵖ) (a : CommDGAlgCat.zeroCycles S) :
    (constCycle d a).1 = constForms S d a.1 :=
  rfl

theorem constForms_zero_bijective :
    Function.Bijective (constForms S (op ⦋0⦌)) :=
  DGModule.constIncl_zero_bijective (R := S)

theorem constForms_mem {d : SimplexCategoryᵒᵖ} {i : ℤ} {a : S.obj.carrier}
    (ha : a ∈ S.obj.deg i) : constForms S d a ∈ (formsAlg S d).deg i :=
  (CommDGAlgCat.tensorLeftHom S _).map_mem ha

theorem d_constForms (d : SimplexCategoryᵒᵖ) (a : S.obj.carrier) :
    (formsAlg S d).d (constForms S d a) = constForms S d (S.obj.d a) :=
  ((CommDGAlgCat.tensorLeftHom S _).map_d a).symm

/-- An element whose constant bounds a homogeneous element on the point bounds one. -/
theorem exists_primitive_of_constForms {x : S.obj.carrier} (hx : x ∈ S.obj.deg 0)
    {y : (formsAlg S (op ⦋0⦌)).carrier}
    (e : constForms S (op ⦋0⦌) x = (formsAlg S (op ⦋0⦌)).d y) :
    ∃ b ∈ S.obj.deg 1, S.obj.d b = x := by
  obtain ⟨z, rfl⟩ := constForms_zero_bijective.2 y
  rw [d_constForms] at e
  obtain ⟨b, hb, hbd⟩ := exists_deg_one_primitive S.obj hx (constForms_zero_bijective.1 e)
  exact ⟨b, hb, hbd.symm⟩

/-- A cycle of degree zero on the point is constant. -/
theorem exists_constCycle_eq (x : (cycleSpace S).obj (op ⦋0⦌)) :
    ∃ a : CommDGAlgCat.zeroCycles S, constCycle (op ⦋0⦌) a = x := by
  obtain ⟨a, ha⟩ := constForms_zero_bijective.2 (cycleVal S x)
  have hφ : ((constIncl S).app (op ⦋0⦌)).hom.toAlgHom
      (decompose S.obj.deg a 0 : S.obj.carrier) = cycleVal S x := by
    refine (CommDGAlgCat.map_decompose ((constIncl S).app (op ⦋0⦌)) a 0).trans ?_
    exact (congrArg (fun z : (formsAlg S (op ⦋0⦌)).carrier =>
      (decompose (formsAlg S (op ⦋0⦌)).deg z 0 : (formsAlg S (op ⦋0⦌)).carrier)) ha).trans
      (decompose_of_mem_same _ (cycleVal_mem S x))
  refine ⟨⟨(decompose S.obj.deg a 0 : S.obj.carrier), (decompose S.obj.deg a 0).2, ?_⟩,
    cycle_ext S hφ⟩
  refine constForms_zero_bijective.1 ?_
  rw [← d_constForms]
  refine (congrArg (formsAlg S (op ⦋0⦌)).d hφ).trans ((d_cycleVal S x).trans ?_)
  exact (map_zero (CommDGAlgCat.tensorLeftHom S _).toAlgHom).symm

/-- A map out of a simplex at a simplex of it, through the element it gives. -/
theorem app_objEquiv_symm {X : SSet.{u}} {p : SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (G : SSet.stdSimplex.obj p ⟶ X) (θ : m.unop ⟶ p) :
    G.app m (SSet.stdSimplex.objEquiv.symm θ) = X.map θ.op (SSet.yonedaEquiv G) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply G]
  exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ θ

/-- Maps out of the sphere whose faces differ by boundaries of the faces of one element have the
same class. -/
theorem classOf_eq_of_faces {n : ℕ} (f g : animatedAlgebras.sphere.{u} n ⟶ cycleSpace S)
    {z : (formsAlg S (op ⦋n + 1⦌)).carrier} (hz : z ∈ (formsAlg S (op ⦋n + 1⦌)).deg 1)
    (h : ∀ j, cycleVal S (g.app _ (boundaryFace n j)) = cycleVal S (f.app _ (boundaryFace n j)) +
      (formsAlg S (op ⦋n⦌)).d ((formsAlgMap S (SimplexCategory.δ j).op).toAlgHom z)) :
    classOf _ f = classOf _ g := by
  refine classOf_eq_of_boundary S f g
    { app := fun d => ↾fun s => (show (degreeOneSpace S).obj d from
        ⟨(formsAlgMap S (SSet.stdSimplex.objEquiv s.1).op).toAlgHom z,
          (formsAlgMap S _).map_mem hz⟩)
      naturality := fun d e θ => by
        ext s
        exact Subtype.ext (formsAlgMap_comp S (SSet.stdSimplex.objEquiv s.1).op θ z) }
    fun d s => ?_
  obtain ⟨j, q, rfl⟩ := exists_map_boundaryFace s
  show cycleVal S (g.app d _) = cycleVal S (f.app d _) + (formsAlg S d).d
    ((formsAlgMap S ((SSet.stdSimplex.objEquiv (boundaryFace n j).1).op ≫ q)).toAlgHom z)
  rw [NatTrans.naturality_apply f q, NatTrans.naturality_apply g q, cycleVal_map, cycleVal_map,
    h j, map_add, (formsAlgMap S q).map_d, formsAlgMap_comp,
    show SSet.stdSimplex.objEquiv.{u} (boundaryFace n j).1 = SimplexCategory.δ j from
      Equiv.apply_symm_apply _ _]

/-- The value at the base point, through a face away from `0`. -/
theorem exists_map_boundaryFace_basePoint (n : ℕ) :
    ∃ q : op ⦋n⦌ ⟶ op ⦋0⦌, ((animatedAlgebras.sphere.{u} n)).map q (boundaryFace n 1) =
      animatedAlgebras.basePoint n := by
  refine ⟨(SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op,
    Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun l => ?_))))⟩
  exact Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero (0 : Fin (n + 1)))

/-- The faces of the map given by two cycles. -/
theorem cycleVal_sphereMap_face {n : ℕ} {a c : S.obj.carrier} (ha : a ∈ S.obj.deg 0)
    (hda : S.obj.d a = 0) (hc : c ∈ S.obj.deg (n : ℤ)) (hdc : S.obj.d c = 0) (j : Fin (n + 2)) :
    cycleVal S ((sphereMap ha hda hc hdc).app _ (boundaryFace n j)) =
      constForms S (op ⦋n⦌) a +
        formTerm S n c (if j = 0 then PolynomialForm.relativeClass k n else 0) := by
  rw [sphereMap, cycleVal_boundaryRestrict_face, sphereFiller, map_add, formsAlgMap_constForms,
    formsAlgMap_δ_formTerm]
  refine congrArg (fun w => _ + formTerm S n c w) ?_
  split_ifs with h
  · rw [h, PolynomialForm.pullback_zero_relativeLift]
  · exact PolynomialForm.pullback_relativeLift_of_ne k h

/-- The value of the map given by two cycles at the base point. -/
theorem cycleVal_sphereMap_basePoint {n : ℕ} {a c : S.obj.carrier} (ha : a ∈ S.obj.deg 0)
    (hda : S.obj.d a = 0) (hc : c ∈ S.obj.deg (n : ℤ)) (hdc : S.obj.d c = 0) :
    cycleVal S ((sphereMap ha hda hc hdc).app _ (animatedAlgebras.basePoint n)) =
      constForms S (op ⦋0⦌) a := by
  obtain ⟨q, hq⟩ := exists_map_boundaryFace_basePoint.{u} n
  rw [← hq, NatTrans.naturality_apply (sphereMap ha hda hc hdc) q, cycleVal_map,
    cycleVal_sphereMap_face, if_neg (by simp : (1 : Fin (n + 2)) ≠ 0), formTerm_zero, add_zero,
    formsAlgMap_constForms]

/-- The projection to a degree of a multiple of a homogeneous form. -/
theorem decompose_formTerm {m : ℕ} {i j : ℤ} (a : S.obj.carrier) {w : PolynomialForm k m}
    (hw : w ∈ PolynomialForm.deg k m j) :
    (decompose (formsAlg S (op ⦋m⦌)).deg (formTerm S m a w) (i + j) : (formsAlg S _).carrier) =
      formTerm S m (decompose S.obj.deg a i : S.obj.carrier) w := by
  have hzero : formTerm S m 0 w = 0 := by
    rw [formTerm, TensorProduct.zero_tmul, map_zero]
  induction a using DirectSum.Decomposition.inductionOn S.obj.deg with
  | zero => simp [hzero]
  | add a b ha hb =>
    have hadd : ∀ x y : S.obj.carrier,
        formTerm S m (x + y) w = formTerm S m x w + formTerm S m y w := fun x y => by
      rw [formTerm, TensorProduct.add_tmul, map_add]; rfl
    rw [hadd, decompose_add, decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      Submodule.coe_add, Submodule.coe_add, ha, hb, hadd]
  | @homogeneous l a =>
    by_cases hl : l = i
    · subst hl
      rw [decompose_of_mem_same _ (formTerm_mem S a.2 hw), decompose_of_mem_same _ a.2]
    · rw [decompose_of_mem_ne _ (formTerm_mem S a.2 hw) (by omega),
        decompose_of_mem_ne _ a.2 hl, hzero]

theorem eq_formTerm_relativeClass_add {n : ℕ} {r : (formsAlg S (op ⦋n⦌)).carrier}
    (hr : r ∈ (formsAlg S (op ⦋n⦌)).deg 0) {c : S.obj.carrier}
    {y : (formsAlg S (op ⦋n⦌)).carrier}
    (e : r = formTerm S n c (PolynomialForm.relativeClass k n) + (formsAlg S (op ⦋n⦌)).d y) :
    r = formTerm S n (decompose S.obj.deg c (n : ℤ) : S.obj.carrier)
        (PolynomialForm.relativeClass k n) +
      (formsAlg S (op ⦋n⦌)).d
        (decompose (formsAlg S (op ⦋n⦌)).deg y 1 : (formsAlg S (op ⦋n⦌)).carrier) := by
  have hd := CommDGAlgCat.d_decompose (A := (tensorForms S).obj (op ⦋n⦌)) y 1
  rw [sub_self] at hd
  have hf := decompose_formTerm (S := S) (i := (n : ℤ)) c (PolynomialForm.relativeClass_mem k n)
  rw [add_neg_cancel] at hf
  rw [← hf, hd, ← Submodule.coe_add, ← DirectSum.add_apply, ← decompose_add, ← e,
    decompose_of_mem_same _ hr]

variable [Algebra ℚ k]

/-- A map from the sphere agrees, up to boundaries on all faces but the face `0`, with the
constant at its value at the base point. -/
theorem exists_horn_constant {n : ℕ} (f : animatedAlgebras.sphere.{u} n ⟶ cycleSpace S)
    (a : CommDGAlgCat.zeroCycles S)
    (ha : constCycle (op ⦋0⦌) a = f.app _ (animatedAlgebras.basePoint n)) :
    ∃ y ∈ (formsAlg S (op ⦋n + 1⦌)).deg 1, ∀ j : Fin (n + 2), j ≠ 0 →
      cycleVal S (f.app _ (boundaryFace n j)) = constForms S (op ⦋n⦌) a.1 +
        (formsAlg S (op ⦋n⦌)).d ((formsAlgMap S (SimplexCategory.δ j).op).toAlgHom y) := by
  have := kanComplex_cycleSpace S
  have hle : (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 1] :=
    fun d x hx hs => (SSet.mem_horn_iff _ _).1 hx (Set.eq_univ_of_forall fun l => Or.inl (hs l))
  obtain ⟨G, hG⟩ := SSet.KanComplex.hornFilling (SSet.Subcomplex.homOfLE hle ≫ f)
  let F := SSet.yonedaEquiv G
  have hface : ∀ j : Fin (n + 2), j ≠ 0 →
      f.app _ (boundaryFace n j) = (cycleSpace S).map (SimplexCategory.δ j).op F := fun j hj => by
    refine Eq.trans ?_ (app_objEquiv_symm G (SimplexCategory.δ j))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hG _)
      (⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), fun h => by
        obtain ⟨l, hl⟩ | hl := (Set.eq_univ_iff_forall.1 h) j
        · exact Fin.succAbove_ne j l hl
        · exact hj hl⟩ : (Λ[n + 1, (0 : Fin (n + 2))] : SSet.{u}).obj (op ⦋n⦌))
  obtain ⟨q, hq⟩ := exists_map_boundaryFace_basePoint.{u} n
  let θ : op ⦋n + 1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ (1 : Fin (n + 2))).op ≫ q
  have hθ : (formsAlgMap S θ).toAlgHom (cycleVal S F) = constForms S (op ⦋0⦌) a.1 := by
    rw [formsAlgMap_comp, ← cycleVal_map, ← hface 1 (Fin.succ_ne_zero (0 : Fin (n + 1))),
      ← cycleVal_map, ← NatTrans.naturality_apply f q, hq, ← ha]
    rfl
  obtain ⟨y, hy, e⟩ := exists_primitive_of_vertex S θ
    (x := cycleVal S F - constForms S (op ⦋n + 1⦌) a.1)
    (sub_mem (cycleVal_mem S F) (constForms_mem a.2.1))
    (by rw [map_sub, d_cycleVal, d_constForms, a.2.2, zero_sub, neg_eq_zero]
        exact map_zero (CommDGAlgCat.tensorLeftHom S _).toAlgHom)
    (y₀ := 0) (by rw [map_sub, hθ, formsAlgMap_constForms, sub_self, map_zero])
  refine ⟨y, hy, fun j hj => ?_⟩
  rw [hface j hj, cycleVal_map, sub_eq_iff_eq_add'.1 e, map_add, formsAlgMap_constForms,
    (formsAlgMap S _).map_d]

omit [Algebra ℚ k] in
/-- An element of forms is without faces when its faces vanish. -/
theorem hasNoFaces_formsCoefficients_iff {m : ℕ} (r : (formsAlg S (op ⦋m + 1⦌)).carrier) :
    HasNoFaces (A := formsTensor k S.obj.carrier) (formsCoefficients S (m + 1) r) ↔
      ∀ l, (formsAlgMap S (SimplexCategory.δ l).op).toAlgHom r = 0 := by
  refine forall_congr' fun l => ?_
  exact (formsCoefficients S m).map_eq_zero_iff (x := (formsAlgMap S _).toAlgHom r)

omit [Algebra ℚ k] in
/-- The elements of degree one that vanish on the boundary extend from the face `0`. -/
theorem exists_faceZero_preimage_degreeOne {n : ℕ}
    {w : S.obj.carrier ⊗[k] PolynomialForm k n}
    (hw : HasNoFaces (A := formsTensor k S.obj.carrier) w) :
    ∃ v ∈ (formsAlg S (op ⦋n + 1⦌)).deg 1,
      (formsAlgMap S (SimplexCategory.δ 0).op).toAlgHom v =
          (decompose (formsAlg S (op ⦋n⦌)).deg ((formsCoefficients S n).symm w) 1 :
            (formsAlg S _).carrier) ∧
        ∀ j : Fin (n + 2), j ≠ 0 → (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom v = 0 := by
  obtain ⟨v, hv₀, hv⟩ := PolynomialForm.exists_faceZero_preimage k hw
  obtain ⟨v, rfl⟩ := (formsCoefficients S (n + 1)).surjective v
  refine ⟨(decompose (formsAlg S (op ⦋n + 1⦌)).deg v 1 : (formsAlg S _).carrier), Subtype.prop _,
    ?_, fun j hj => ?_⟩
  · refine (CommDGAlgCat.map_decompose _ _ _).trans ?_
    rw [← hv₀, ← formsCoefficients_δ, LinearEquiv.symm_apply_apply]
  · refine (CommDGAlgCat.map_decompose _ _ _).trans ?_
    rw [show ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom v = 0 from
      (formsCoefficients S n).injective
        ((formsCoefficients_δ S j v).trans ((hv j hj).trans (map_zero _).symm)), decompose_zero]
    rfl

/-- Every class of maps from the sphere is that of two cycles. -/
theorem exists_classOf_eq_sphereMap {n : ℕ}
    (f : animatedAlgebras.sphere.{u} n ⟶ cycleSpace S) :
    ∃ (a c : S.obj.carrier) (ha : a ∈ S.obj.deg 0) (hda : S.obj.d a = 0)
      (hc : c ∈ S.obj.deg (n : ℤ)) (hdc : S.obj.d c = 0),
      classOf _ f = classOf _ (sphereMap ha hda hc hdc) := by
  obtain ⟨a, ha⟩ := exists_constCycle_eq (f.app _ (animatedAlgebras.basePoint n))
  obtain ⟨y, hy, hF⟩ := exists_horn_constant f a ha
  let r := cycleVal S (f.app _ (boundaryFace n 0)) - constForms S (op ⦋n⦌) a.1 -
    (formsAlg S (op ⦋n⦌)).d ((formsAlgMap S (SimplexCategory.δ 0).op).toAlgHom y)
  have hr : r ∈ (formsAlg S (op ⦋n⦌)).deg 0 :=
    sub_mem (sub_mem (cycleVal_mem S _) (constForms_mem a.2.1))
      (by simpa using (formsAlg S _).d_mem ((formsAlgMap S _).map_mem hy))
  have hdr : (formsAlg S (op ⦋n⦌)).d r = 0 := by
    simp only [r, map_sub, d_cycleVal, d_constForms, a.2.2, (formsAlg S _).d_d, sub_zero, zero_sub,
      neg_eq_zero]
    exact map_zero (CommDGAlgCat.tensorLeftHom S _).toAlgHom
  have hno : HasNoFaces (A := formsTensor k S.obj.carrier) (formsCoefficients S n r) := by
    cases n with
    | zero => trivial
    | succ m =>
      refine (hasNoFaces_formsCoefficients_iff r).2 fun l => ?_
      have hl : (animatedAlgebras.sphere.{u} (m + 1)).map (SimplexCategory.δ l).op
          (boundaryFace (m + 1) 0) =
            (animatedAlgebras.sphere.{u} (m + 1)).map (SimplexCategory.δ 0).op
              (boundaryFace (m + 1) l.succ) :=
        Subtype.ext (SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.δ_comp_δ (Fin.zero_le l)).symm)
      have h2 : ∀ (j : Fin (m + 3)) (l : Fin (m + 2)) (x : (formsAlg S (op ⦋m + 2⦌)).carrier),
          (formsAlgMap S (SimplexCategory.δ l).op).toAlgHom
              ((formsAlgMap S (SimplexCategory.δ j).op).toAlgHom x) =
            (formsAlgMap S (SimplexCategory.δ l ≫ SimplexCategory.δ j).op).toAlgHom x :=
        fun j l x => (formsAlgMap_comp S _ _ x).symm
      simp only [r, map_sub, formsAlgMap_constForms]
      rw [← cycleVal_map, ← NatTrans.naturality_apply f, hl, NatTrans.naturality_apply f,
        cycleVal_map, hF l.succ (Fin.succ_ne_zero l), map_add, formsAlgMap_constForms,
        (formsAlgMap S _).map_d, (formsAlgMap S _).map_d, h2, h2,
        SimplexCategory.δ_comp_δ (Fin.zero_le l), Fin.castSucc_zero]
      abel
  obtain ⟨c, w, hdc, hw, e⟩ := PolynomialForm.exists_class_add_boundary
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d hno
    (by rw [← formsCoefficients_d, hdr, map_zero])
  obtain ⟨v, hv, hv₀, hvj⟩ := exists_faceZero_preimage_degreeOne hw
  have er : r = formTerm S n c (PolynomialForm.relativeClass k n) +
      (formsAlg S (op ⦋n⦌)).d ((formsCoefficients S n).symm w) := by
    refine (formsCoefficients S n).injective ?_
    rw [e, map_add, formsCoefficients_formTerm, formsCoefficients_d, LinearEquiv.apply_symm_apply]
  have hc : S.obj.d (decompose S.obj.deg c (n : ℤ) : S.obj.carrier) = 0 := by
    rw [CommDGAlgCat.d_decompose, hdc, decompose_zero]; rfl
  refine ⟨a.1, _, a.2.1, a.2.2, (decompose S.obj.deg c (n : ℤ)).2, hc,
    (classOf_eq_of_faces _ f (z := y + v) (add_mem hy hv) fun j => ?_).symm⟩
  rw [cycleVal_sphereMap_face, map_add (formsAlgMap S _).toAlgHom, map_add]
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl, hv₀]
    have e' : _ - _ - _ = _ := eq_formTerm_relativeClass_add hr er
    rw [sub_sub, sub_eq_iff_eq_add'] at e'
    rw [e']
    abel
  · rw [if_neg hj, formTerm_zero, hvj j hj, map_zero, hF j hj, add_zero, add_zero]

/-- Constant cycles on the point in one component differ by a boundary. -/
theorem exists_primitive_of_mk_eq {a a' : CommDGAlgCat.zeroCycles S}
    (h : SSet.π₀.mk (X := cycleSpace S) (constCycle (op ⦋0⦌) a) =
      SSet.π₀.mk (X := cycleSpace S) (constCycle (op ⦋0⦌) a')) :
    ∃ b ∈ S.obj.deg 1, S.obj.d b = a'.1 - a.1 := by
  suffices ∀ v w : (cycleSpace S) _⦋0⦌, Relation.EqvGen SSet.π₀Rel v w →
      ∃ y, cycleVal S w - cycleVal S v = (formsAlg S (op ⦋0⦌)).d y by
    obtain ⟨y, hy⟩ := this _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h)
    refine exists_primitive_of_constForms (sub_mem a'.2.1 a.2.1) (y := y) (Eq.trans ?_ hy)
    exact map_sub (CommDGAlgCat.tensorLeftHom S _).toAlgHom a'.1 a.1
  intro v w hvw
  induction hvw with
  | rel v w hvw =>
    obtain ⟨E⟩ := hvw
    let θ := (SimplexCategory.δ (1 : Fin 2)).op
    let s : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ (0 : Fin 1)).op
    have hs : ∀ j : Fin 2, s ≫ (SimplexCategory.δ j).op = 𝟙 _ := fun j => by
      rw [← op_comp]
      exact congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 _))
    have hid : ∀ (j : Fin 2), (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom
        ((formsAlgMap S s).toAlgHom (cycleVal S v)) = cycleVal S v := fun j => by
      rw [← formsAlgMap_comp, hs, formsAlgMap, (tensorForms S).map_id]
      rfl
    obtain ⟨y, -, e⟩ := exists_primitive_of_vertex S θ
      (x := cycleVal S E.edge - (formsAlgMap S s).toAlgHom (cycleVal S v))
      (sub_mem (cycleVal_mem S _) ((formsAlgMap S s).map_mem (cycleVal_mem S v)))
      (by rw [map_sub, d_cycleVal, ← (formsAlgMap S s).map_d, d_cycleVal, map_zero, sub_zero])
      (y₀ := 0) (by
        rw [map_sub, hid, map_zero, sub_eq_zero, ← cycleVal_map]
        exact congrArg (cycleVal S) E.src_eq)
    refine ⟨(formsAlgMap S (SimplexCategory.δ (0 : Fin 2)).op).toAlgHom y, ?_⟩
    rw [← (formsAlgMap S _).map_d, ← e, map_sub, hid, ← cycleVal_map]
    exact congrArg (fun z => cycleVal S z - _) E.tgt_eq.symm
  | refl v => exact ⟨0, by rw [sub_self, map_zero]⟩
  | symm v w _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨-y, by rw [map_neg, ← hy, neg_sub]⟩
  | trans v w z _ _ ih ih' =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨y', hy'⟩ := ih'
    exact ⟨y' + y, by rw [map_add, ← hy, ← hy', sub_add_sub_cancel]⟩

omit [Algebra ℚ k] in
/-- Constant cycles that differ by a boundary lie in one component. -/
theorem mk_constCycle_eq_of_boundary {a a' : CommDGAlgCat.zeroCycles S} {b : S.obj.carrier}
    (hb : b ∈ S.obj.deg 1) (h : S.obj.d b = a'.1 - a.1) :
    SSet.π₀.mk (X := cycleSpace S) (constCycle (op ⦋0⦌) a) =
      SSet.π₀.mk (X := cycleSpace S) (constCycle (op ⦋0⦌) a') := by
  have hcl : classOf Δ[0] (SSet.yonedaEquiv.symm
      (show (cycleSpace S) _⦋0⦌ from constCycle (op ⦋0⦌) a)) = classOf Δ[0]
        (SSet.yonedaEquiv.symm (show (cycleSpace S) _⦋0⦌ from constCycle (op ⦋0⦌) a')) := by
    refine classOf_eq_of_boundary S _ _
      { app := fun d => ↾fun _ => (show (degreeOneSpace S).obj d from
          ⟨constForms S d b, constForms_mem hb⟩)
        naturality := fun d e θ => by
          ext s
          exact Subtype.ext (formsAlgMap_constForms S θ b).symm } fun d s => ?_
    show (formsAlgMap S _).toAlgHom (constForms S _ a'.1) =
      (formsAlgMap S _).toAlgHom (constForms S _ a.1) + (formsAlg S d).d (constForms S d b)
    rw [formsAlgMap_constForms, formsAlgMap_constForms, d_constForms, h]
    rw [show constForms S d (a'.1 - a.1) = constForms S d a'.1 - constForms S d a.1 from
      map_sub (CommDGAlgCat.tensorLeftHom S _).toAlgHom a'.1 a.1]
    exact (add_sub_cancel _ _).symm
  have h' := congrArg (evaluateClass (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) hcl
  rw [evaluateClass_classOf, evaluateClass_classOf] at h'
  have hval : ∀ z : (cycleSpace S) _⦋0⦌,
      (SSet.yonedaEquiv.symm z).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = z := fun z => by
    refine (app_objEquiv_symm (SSet.yonedaEquiv.symm z) (𝟙 ⦋0⦌)).trans ?_
    rw [Equiv.apply_symm_apply, op_id, CategoryTheory.Functor.map_id]
    rfl
  rwa [hval, hval] at h'

/-- The null classes come from boundaries. -/
theorem exists_primitives_of_sphereMap {n : ℕ} {a c : S.obj.carrier} (ha : a ∈ S.obj.deg 0)
    (hda : S.obj.d a = 0) (hc : c ∈ S.obj.deg (n : ℤ)) (hdc : S.obj.d c = 0)
    (h : classOf _ (sphereMap ha hda hc hdc) =
      classOf _ (sphereMap (n := n) (zero_mem (S.obj.deg 0)) (map_zero _) (zero_mem _)
        (map_zero S.obj.d))) :
    (∃ b ∈ S.obj.deg 1, S.obj.d b = a) ∧ ∃ b ∈ S.obj.deg ((n : ℤ) + 1), S.obj.d b = c := by
  have ha' : ∃ b ∈ S.obj.deg 1, S.obj.d b = a := by
    have hev := congrArg (evaluateClass (animatedAlgebras.basePoint.{u} n)) h
    rw [evaluateClass_classOf, evaluateClass_classOf] at hev
    have hbase : ∀ {x y : S.obj.carrier} (hx : x ∈ S.obj.deg 0) (hdx : S.obj.d x = 0)
        (hy : y ∈ S.obj.deg (n : ℤ)) (hdy : S.obj.d y = 0),
        (sphereMap hx hdx hy hdy).app _ (animatedAlgebras.basePoint n) =
          (show (cycleSpace S) _⦋0⦌ from constCycle (op ⦋0⦌) ⟨x, hx, hdx⟩) :=
      fun hx hdx hy hdy => cycle_ext S (cycleVal_sphereMap_basePoint hx hdx hy hdy)
    rw [hbase, hbase] at hev
    obtain ⟨b, hb, e⟩ := exists_primitive_of_mk_eq hev.symm
    exact ⟨b, hb, e.trans (sub_zero a)⟩
  refine ⟨ha', ?_⟩
  obtain ⟨b, hb, hba⟩ := ha'
  have h' : classOf _ (sphereMap (zero_mem (S.obj.deg 0)) (map_zero _) hc hdc) =
      classOf _ (sphereMap (n := n) (zero_mem (S.obj.deg 0)) (map_zero _) (zero_mem _)
        (map_zero S.obj.d)) := by
    refine (classOf_eq_of_faces _ _ (constForms_mem (d := op ⦋n + 1⦌) hb) fun j => ?_).trans h
    rw [cycleVal_sphereMap_face, cycleVal_sphereMap_face, formsAlgMap_constForms, d_constForms,
      hba, show constForms S (op ⦋n⦌) (0 : S.obj.carrier) = 0 from
        map_zero (CommDGAlgCat.tensorLeftHom S _).toAlgHom]
    abel
  have := kanComplex_cycleSpace S
  have hzero : ExtendsToSimplex (sphereMap (n := n) (zero_mem (S.obj.deg 0)) (map_zero _)
      (zero_mem _) (map_zero S.obj.d)) := by
    refine ⟨SSet.yonedaEquiv.symm (show (cycleSpace S) _⦋n + 1⦌ from
      constCycle (op ⦋n + 1⦌) 0), boundary_hom_ext fun j => cycle_ext S ?_⟩
    rw [cycleVal_sphereMap_face, map_zero (constCycle (op ⦋n + 1⦌))]
    show (formsAlgMap S _).toAlgHom (0 : (formsAlg S _).carrier) = _
    rw [map_zero, formTerm, TensorProduct.zero_tmul, map_zero, add_zero]
    exact (map_zero (CommDGAlgCat.tensorLeftHom S _).toAlgHom).symm
  obtain ⟨G, hG⟩ := (extendsToSimplex_iff_of_classOf_eq h').2 hzero
  let T := SSet.yonedaEquiv G
  let D := formTerm S (n + 1) c (PolynomialForm.relativeLift k n) - cycleVal S T
  have hface : ∀ j, (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom (cycleVal S T) =
      formTerm S n c (if j = 0 then PolynomialForm.relativeClass k n else 0) := fun j => by
    have hj := cycleVal_sphereMap_face (zero_mem (S.obj.deg 0)) (map_zero S.obj.d) hc hdc j
    rw [show constForms S (op ⦋n⦌) (0 : S.obj.carrier) = 0 from
      map_zero (CommDGAlgCat.tensorLeftHom S _).toAlgHom, zero_add] at hj
    rw [← hj, ← cycleVal_map, ← hG]
    exact congrArg (cycleVal S)
      (app_objEquiv_symm G (SimplexCategory.δ j)).symm
  have hD : HasNoFaces (A := formsTensor k S.obj.carrier) (formsCoefficients S (n + 1) D) := by
    refine (hasNoFaces_formsCoefficients_iff D).2 fun l => ?_
    rw [map_sub, hface, formsAlgMap_δ_formTerm]
    by_cases hl : l = 0
    · subst hl
      rw [if_pos rfl, PolynomialForm.pullback_zero_relativeLift, sub_self]
    · rw [if_neg hl, PolynomialForm.pullback_relativeLift_of_ne k hl, sub_self]
  have hp : S.obj.d (CommDGAlgCat.degreeSign S c) = 0 := by
    rw [← neg_eq_zero, ← CommDGAlgCat.degreeSign_d, hdc, map_zero]
  obtain ⟨b', hb'⟩ := PolynomialForm.exists_primitive_of_class
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d hp hD (by
      rw [← formsCoefficients_d, map_sub, d_cycleVal, sub_zero, d_formTerm, hdc,
        PolynomialForm.d_relativeLift, map_add, formsCoefficients_formTerm,
        formsCoefficients_formTerm, TensorProduct.zero_tmul, zero_add])
  refine ⟨(decompose S.obj.deg (-CommDGAlgCat.degreeSign S b') ((n : ℤ) + 1) : S.obj.carrier),
    Subtype.prop _, ?_⟩
  rw [CommDGAlgCat.d_decompose, map_neg, ← CommDGAlgCat.degreeSign_d, ← hb',
    CommDGAlgCat.degreeSign_degreeSign, add_sub_cancel_right, decompose_of_mem_same _ hc]

end DerivedGeometry

end
