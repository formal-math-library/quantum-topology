import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsWeights
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Canon.Lemmas.DerivedGeometry.DG.TupleFibration
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Elements of the modules of semifree tuples in one degree

A morphism of tuples whose fibre over a position is one position maps the elements of each degree
of that module additively, compatibly with composition and differentials.  At all levels of forms
the elements of one degree form a simplicial abelian group with barycentric weights, so it fills
every sphere; over a `ℚ`-algebra a cycle that vanishes on a horn is the differential of an element
that vanishes there.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.onDegree`: a morphism on elements of one degree.
* `DerivedGeometry.SemifreeTuple.degreeD`: the differential between two degrees.
* `DerivedGeometry.SemifreeTuple.degreeWeights`: the barycentric weights.
* `DerivedGeometry.SemifreeTuple.exists_degreeD_eq`: horn-vanishing primitives.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject SSet DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace ModuleTuple

variable {A B C : ModuleTuple.{u} k} (G : A ⟶ B) {a : Fin A.index.card} {b : Fin B.index.card}
  (h : fibre G.indexHom b = {a}) (e : ℤ)

/-- A morphism of tuples on the elements of one degree at a position that is alone over its
position. -/
def onDegree : (A.obj a).deg e →+ (B.obj b).deg e :=
  ((G.maps b).inSlot (h.symm ▸ Finset.mem_singleton_self a)
    (fun c => (⟨0, 0, zero_mem _⟩ : (A.obj c).Homog)) e).codRestrict _ fun u => by
      have hu := (G.maps b).mem'
        (DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : (A.obj c).Homog)) a ⟨e, u.1, u.2⟩)
      rw [Finset.sum_congr h fun _ _ => rfl, Finset.sum_singleton] at hu
      simp only [DGModule.slot, Function.update_self] at hu ⊢
      exact hu

/-- The value is that of the multilinear map on any tuple with the element at the position. -/
theorem coe_onDegree (u : (A.obj a).deg e) (x : ∀ c, (A.obj c).Homog)
    (hx : x a = ⟨e, u.1, u.2⟩) : (onDegree G h e u).1 = (G.maps b).toFun x := by
  refine (G.maps b).congr' fun c hc => ?_
  rw [h, Finset.mem_singleton] at hc
  subst hc
  exact (Function.update_self ..).trans hx.symm

/-- The identity acts as the identity. -/
theorem onDegree_id (h : fibre (𝟙 A : A ⟶ A).indexHom a = {a}) :
    onDegree (𝟙 A) h e = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun u => Subtype.ext ?_
  change (DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : (A.obj c).Homog)) a ⟨e, u.1, u.2⟩ a).val =
    u.1
  simp only [DGModule.slot, Function.update_self]

/-- A composite acts as the composite. -/
theorem onDegree_comp (G' : B ⟶ C) {c : Fin C.index.card} (h' : fibre G'.indexHom c = {b})
    (h'' : fibre (G ≫ G').indexHom c = {a}) :
    onDegree (G ≫ G') h'' e = (onDegree G' h' e).comp (onDegree G h e) := by
  refine AddMonoidHom.ext fun u => Subtype.ext ?_
  let x := DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : (A.obj c).Homog)) a ⟨e, u.1, u.2⟩
  have hx : x a = ⟨e, u.1, u.2⟩ := Function.update_self ..
  rw [AddMonoidHom.comp_apply, coe_onDegree (G ≫ G') h'' e u x hx,
    coe_onDegree G' h' e (onDegree G h e u) (MultilinearMap.values G.maps x) (DGModule.Homog.ext
      (by
        change ∑ i ∈ fibre G.indexHom b, (x i).degree = e
        rw [Finset.sum_congr h fun _ _ => rfl, Finset.sum_singleton, hx])
      (coe_onDegree G h e u x hx).symm)]
  change ((crossing _ _ _).negOnePow : ℤ) • (G'.maps c).toFun (MultilinearMap.values G.maps x) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro i hi i' hi' ⟨hlt, -⟩
  have key : ∀ l, l ∈ fibre (G ≫ G').indexHom c → l = a := fun l hl => by
    rwa [h'', Finset.mem_singleton] at hl
  rw [key i hi, key i' hi'] at hlt
  exact lt_irrefl _ hlt

/-- The action commutes with the differentials. -/
theorem d_onDegree (u : (A.obj a).deg e) :
    (B.obj b).d (onDegree G h e u).1 =
      (onDegree G h (e - 1) ⟨(A.obj a).d u.1, (A.obj a).d_mem u.2⟩).1 := by
  let x := DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : (A.obj c).Homog)) a ⟨e, u.1, u.2⟩
  have hx : x a = ⟨e, u.1, u.2⟩ := Function.update_self ..
  have hb : before ({a} : Finset (Fin A.index.card)) a (fun c => (x c).degree) = 0 := by
    simp [before]
  rw [coe_onDegree G h e u x hx, (G.maps b).d_apply', Finset.sum_congr h fun _ _ => rfl,
    Finset.sum_singleton, congrArg (fun S => before S a fun c => (x c).degree) h, hb,
    Int.negOnePow_zero, Units.val_one, one_smul]
  refine (coe_onDegree G h (e - 1) ⟨(A.obj a).d u.1, (A.obj a).d_mem u.2⟩ _ ?_).symm
  exact (Function.update_self ..).trans (congrArg DGModule.Homog.boundary hx)

/-- The action is semilinear. -/
theorem onDegree_smul {m : ℤ} {r : A.alg.obj.carrier} (hr : r ∈ A.alg.obj.deg m)
    (u : (A.obj a).deg e) :
    (onDegree G h (m + e) ⟨r • u.1, (A.obj a).smul_mem hr u.2⟩).1 =
      G.algHom.hom.toAlgHom r • (onDegree G h e u).1 := by
  let x := DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : (A.obj c).Homog)) a ⟨e, u.1, u.2⟩
  have hx : x a = ⟨e, u.1, u.2⟩ := Function.update_self ..
  have hb : before ({a} : Finset (Fin A.index.card)) a (fun c => (x c).degree) = 0 := by
    simp [before]
  rw [coe_onDegree G h e u x hx, coe_onDegree G h (m + e) ⟨r • u.1, (A.obj a).smul_mem hr u.2⟩
    (DGModule.slot x a ((x a).smul r hr))
    ((Function.update_self ..).trans (by rw [hx]; rfl))]
  refine ((G.maps b).map_smul' (h.symm ▸ Finset.mem_singleton_self a) x r hr).trans ?_
  rw [congrArg (fun S => before S a fun c => (x c).degree) h, hb, mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul]

/-- Equal morphisms act equally. -/
theorem onDegree_congr {G' : A ⟶ B} (hG : G = G') (h' : fibre G'.indexHom b = {a}) :
    onDegree G h e = onDegree G' h' e := by
  subst hG
  rfl

end ModuleTuple

namespace SemifreeTuple

variable (Y : SemifreeTuple k) {j : Fin Y.index.card}

/-- Restriction of the values of a simplex of maps is the value of the restricted simplex. -/
theorem onDegree_map {X : SemifreeTuple k} {a : Fin X.index.card} {d d' : SimplexCategoryᵒᵖ}
    (F : (SimplicialCategory.sHom X.forms Y.forms).obj d) (θ : d ⟶ d')
    (h : fibre (F.app d (𝟙 d)).indexHom j = {a})
    (h' : fibre (((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d')).indexHom j =
      {a}) (e : ℤ) (u : (X.degreePart a e).obj d) :
    ModuleTuple.onDegree (((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d'))
        h' e ((X.degreePart a e).map θ u) =
      (Y.degreePart j e).map θ (ModuleTuple.onDegree (F.app d (𝟙 d)) h e u) := by
  refine Subtype.ext ?_
  let x := DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : ((X.level d).obj c).Homog)) a
    ⟨e, u.1, u.2⟩
  have hx : x a = ⟨e, u.1, u.2⟩ := Function.update_self ..
  have hsq : X.levelMap θ ≫ F.app d' θ = F.app d (𝟙 d) ≫ Y.levelMap θ := by
    have := F.naturality θ (𝟙 d)
    change X.levelMap θ ≫ F.app d' (𝟙 d ≫ θ) = F.app d (𝟙 d) ≫ Y.levelMap θ at this
    rw [Category.id_comp] at this
    exact this
  have hG : ((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d') = F.app d' θ :=
    congrArg (F.app d') (Category.comp_id θ)
  refine (ModuleTuple.coe_onDegree _ h' e _ (X.restrictTuple θ x) ?_).trans ?_
  · change X.restrictTuple θ x a = _
    refine DGModule.Homog.ext ?_ ?_
    · exact (congrArg DGModule.Homog.degree hx :)
    · exact (congrArg (fun z : ((X.level d).obj a).Homog => X.restrict θ a z.val) hx :)
  rw [hG]
  refine (levelMap_comp_maps θ (F.app d' θ) j x).symm.trans
    ((congrArg (fun H : X.level d ⟶ Y.level d' => (H.maps j).toFun x) hsq).trans
      ((comp_levelMap_maps θ (F.app d (𝟙 d)) j x).trans ?_))
  exact congrArg (Y.restrict θ j) (ModuleTuple.coe_onDegree _ h e u x hx).symm

variable (j) in
/-- The differential from the elements of degree `e` to those of degree `e'`: zero unless
`e' + 1 = e`. -/
noncomputable def degreeD (e e' : ℤ) : Y.degreePart j e ⟶ Y.degreePart j e' :=
  if h : e' + 1 = e then
    { app := fun d => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x => ⟨((Y.level d).obj j).d x.1,
          (eq_sub_of_add_eq h).symm ▸ ((Y.level d).obj j).d_mem x.2⟩)
        fun x y => Subtype.ext (map_add ((Y.level d).obj j).d x.1 y.1))
      naturality := fun d d' θ => by
        ext x
        exact Subtype.ext (Y.restrict_d θ j x.1).symm }
  else 0

/-- The differential to the degree below is the differential of the module. -/
theorem degreeD_apply {e e' : ℤ} (h : e' + 1 = e) {d : SimplexCategoryᵒᵖ}
    (x : (Y.degreePart j e).obj d) :
    ((Y.degreeD j e e').app d x).1 = ((Y.level d).obj j).d x.1 := by
  simp only [degreeD, dif_pos h]
  rfl

/-- The differential to another degree vanishes. -/
theorem degreeD_of_ne {e e' : ℤ} (h : e' + 1 ≠ e) : Y.degreeD j e e' = 0 :=
  dif_neg h

/-- The barycentric coordinate of a vertex, as a scalar of one level. -/
noncomputable def coordinate (n : ℕ) (l : Fin (n + 1)) : (Y.level (op ⦋n⦌)).alg.obj.carrier :=
  ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom
    (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n)
      (PolynomialForm.vertexCoordinate l))

/-- The coordinates have degree zero. -/
theorem coordinate_mem (n : ℕ) (l : Fin (n + 1)) :
    Y.coordinate n l ∈ (Y.level (op ⦋n⦌)).alg.obj.deg 0 := by
  refine ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.map_mem ?_
  have h := PolynomialForm.coordinateMul_mem_deg (k := k) l
    (PolynomialForm.deg_one_mem (k := k) (m := n))
  rwa [PolynomialForm.coordinateMul_apply, mul_one] at h

/-- A coordinate restricts to a coordinate of the face. -/
theorem map_coordinate (n : ℕ) (i : Fin (n + 2)) (l : Fin (n + 2)) :
    (Y.levelMap (SimplexCategory.δ i).op).algHom.hom.toAlgHom (Y.coordinate (n + 1) l) =
      ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom
        (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n)
          (PolynomialForm.coordinateMap i.succAbove (PolynomialForm.vertexCoordinate l))) := by
  have h := congrArg (fun g : (polynomialForms k).obj (op ⦋n + 1⦌) ⟶
      (tensorForms Y.alg.1).obj (op ⦋n⦌) => g.hom.toAlgHom
        (algebraMap (MvPolynomial (Fin (n + 1)) k) (PolynomialForm k (n + 1))
          (PolynomialForm.vertexCoordinate l)))
    ((formsIncl Y.alg.1).naturality (SimplexCategory.δ i).op)
  exact h.symm.trans (congrArg ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom
    (PolynomialForm.pullback_algebraMap (k := k) i.succAbove _))

/-- The coordinates add up to one. -/
theorem sum_coordinate (n : ℕ) : ∑ l, Y.coordinate n l = 1 :=
  (_root_.map_sum ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom _ _).symm.trans
    ((congrArg ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom
      ((_root_.map_sum (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n)) _ _).symm.trans
        ((congrArg (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n))
          PolynomialForm.sum_vertexCoordinate).trans (map_one _)))).trans
      (map_one ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom))

/-- A coordinate vanishes on the opposite face. -/
theorem map_coordinate_self (n : ℕ) (i : Fin (n + 2)) :
    (Y.levelMap (SimplexCategory.δ i).op).algHom.hom.toAlgHom (Y.coordinate (n + 1) i) = 0 :=
  (Y.map_coordinate n i i).trans
    ((congrArg ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom
      ((congrArg (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n))
        (PolynomialForm.coordinateMap_succAbove_self i)).trans (map_zero _))).trans
      (map_zero ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom))

/-- A coordinate of another vertex is that of the face. -/
theorem map_coordinate_succAbove (n : ℕ) (i : Fin (n + 2)) (l : Fin (n + 1)) :
    (Y.levelMap (SimplexCategory.δ i).op).algHom.hom.toAlgHom
      (Y.coordinate (n + 1) (i.succAbove l)) = Y.coordinate n l :=
  (Y.map_coordinate n i _).trans (congrArg
    (fun p => ((formsIncl Y.alg.1).app (op ⦋n⦌)).hom.toAlgHom
      (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n) p))
    (PolynomialForm.coordinateMap_succAbove i l))

variable (j) in
/-- Multiplication by the coordinates, as weights on the elements of one degree. -/
noncomputable def degreeWeights (e : ℤ) : VertexWeights (Y.degreePart j e) where
  weight n l := AddMonoidHom.mk'
    (fun x => ⟨Y.coordinate n l • x.1, by
      have h := ((Y.level (op ⦋n⦌)).obj j).smul_mem (Y.coordinate_mem n l) x.2
      rwa [zero_add] at h⟩)
    fun x y => Subtype.ext (smul_add _ x.1 y.1)
  sum_weight n x := Subtype.ext <| by
    refine (AddSubmonoidClass.coe_finsetSum _ _).trans ?_
    change ∑ l, Y.coordinate n l • x.1 = x.1
    exact Finset.sum_smul.symm.trans
      ((congrArg (· • x.1) (Y.sum_coordinate n)).trans (one_smul _ _))
  δ_weight_self n i x := Subtype.ext <| by
    change Y.restrict (SimplexCategory.δ i).op j (Y.coordinate (n + 1) i • x.1) = _
    exact (Y.restrict_smul _ j _ _).trans
      ((congrArg (· • Y.restrict (SimplexCategory.δ i).op j x.1) (Y.map_coordinate_self n i)).trans
        (zero_smul _ _))
  δ_weight n i l x := Subtype.ext <| by
    change Y.restrict (SimplexCategory.δ i).op j (Y.coordinate (n + 1) (i.succAbove l) • x.1) = _
    exact (Y.restrict_smul _ j _ _).trans
      (congrArg (· • Y.restrict (SimplexCategory.δ i).op j x.1) (Y.map_coordinate_succAbove n i l))

/-- Over a `ℚ`-algebra a cycle with vanishing faces on a horn is the differential of an element
with vanishing faces there. -/
theorem exists_degreeD_eq [Algebra ℚ k] {e e' : ℤ} (he : e' + 1 = e) {n : ℕ} (v : Fin (n + 2))
    (z : Y.degreePart j e' _⦋n + 1⦌) (hz : ∀ i, i ≠ v → (Y.degreePart j e').δ i z = 0)
    (hd : ((Y.level (op ⦋n + 1⦌)).obj j).d z.1 = 0) :
    ∃ y : Y.degreePart j e _⦋n + 1⦌, (∀ i, i ≠ v → (Y.degreePart j e).δ i y = 0) ∧
      (Y.degreeD j e e').app _ y = z := by
  obtain rfl := eq_sub_of_add_eq he
  obtain ⟨y, hy, hy₀, hdy⟩ := (Y.levelModule (op ⦋n + 1⦌) j).exists_kernel_primitive
    (fun i : {i // i ≠ v} => ((tensorForms Y.alg.1).map (SimplexCategory.δ i.1).op).hom)
    (fun m c hc hc₀ hdc => by
      obtain ⟨w, hw, hw₀, hdw⟩ :=
        exists_horn_primitive Y.alg.1 v hc (fun l hl => hc₀ ⟨l, hl⟩) hdc
      exact ⟨w, hw, fun l => hw₀ l.1 l.2, hdw⟩)
    (x := z.1) z.2
    (fun l i => congrArg (fun w : (Y.levelModule (op ⦋n⦌) j).basis →₀
      ((tensorForms Y.alg.1).obj (op ⦋n⦌)).obj.carrier => w l)
        (congrArg Subtype.val (hz i.1 i.2)))
    hd
  exact ⟨⟨y, hy⟩, fun i hi => Subtype.ext (Finsupp.ext fun l => hy₀ l ⟨i, hi⟩),
    Subtype.ext ((Y.degreeD_apply he _).trans hdy)⟩

end SemifreeTuple

end DerivedGeometry
