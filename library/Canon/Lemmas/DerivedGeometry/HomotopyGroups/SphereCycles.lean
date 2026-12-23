import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeForms
import Canon.Lemmas.DerivedGeometry.EtaleLift.CycleBounding
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.BoundaryExtension

/-!
# Spheres in the cycles of `S ⊗ Ω(Δ^•)`

For a commutative dg algebra `S` over a `ℚ`-algebra, a cycle `a` of degree zero and a cycle `c`
of degree `n` give a map from the `n`-sphere to the simplicial set of degree-zero cycles of
`S ⊗ Ω(Δ^•)`: the restriction of `a + c ⊗ λ`, with `λ` the form that is the class of the simplex
on the face `0` and vanishes on the others.

* `DerivedGeometry.cycleSpace S`: the simplicial set of cycles.
* `DerivedGeometry.classOf_eq_of_boundary`: maps that differ by boundaries have the same class.
* `DerivedGeometry.sphereMap`: the maps from the sphere.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory TensorProduct DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k)

/-- The simplicial set of cycles of degree zero of `S ⊗ Ω(Δ^•)`. -/
def cycleSpace : SSet.{u} :=
  cycleAlgebra S ⋙ forget (CommAlgCat.{u} k)

/-- The simplicial set of elements of degree one of `S ⊗ Ω(Δ^•)`. -/
def degreeOneSpace : SSet.{u} :=
  degreeOne S ⋙ forget AddCommGrpCat.{u}

/-- The cycles of `S ⊗ Ω(Δ^•)` form a Kan complex. -/
theorem kanComplex_cycleSpace : SSet.KanComplex (cycleSpace S) := by
  let _ : ∀ l, AddCommGroup ((cycleSpace S).obj l) := fun l =>
    inferInstanceAs (AddCommGroup ((cycleAlgebra S).obj l))
  exact SSet.kanComplex_of_addCommGroup _ fun {l l'} θ g g' =>
    map_add ((cycleAlgebra S).map θ).hom g g'

/-- An element of the cycles from an element of `S ⊗ Ω`. -/
abbrev mkCycle {d : SimplexCategoryᵒᵖ} (x : (formsAlg S d).carrier) (hx : x ∈ (formsAlg S d).deg 0)
    (hdx : (formsAlg S d).d x = 0) : (cycleSpace S).obj d :=
  (⟨x, hx, hdx⟩ : CommDGAlgCat.zeroCycles ((tensorForms S).obj d))

/-- A cycle as an element of `S ⊗ Ω`. -/
abbrev cycleVal {d : SimplexCategoryᵒᵖ} (x : (cycleSpace S).obj d) : (formsAlg S d).carrier :=
  Subtype.val (x : CommDGAlgCat.zeroCycles ((tensorForms S).obj d))

theorem cycleVal_mem {d : SimplexCategoryᵒᵖ} (x : (cycleSpace S).obj d) :
    cycleVal S x ∈ (formsAlg S d).deg 0 :=
  (Subtype.property (x : CommDGAlgCat.zeroCycles ((tensorForms S).obj d))).1

theorem d_cycleVal {d : SimplexCategoryᵒᵖ} (x : (cycleSpace S).obj d) :
    (formsAlg S d).d (cycleVal S x) = 0 :=
  (Subtype.property (x : CommDGAlgCat.zeroCycles ((tensorForms S).obj d))).2

theorem cycleVal_map {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (x : (cycleSpace S).obj d) :
    cycleVal S ((cycleSpace S).map θ x) = (formsAlgMap S θ).toAlgHom (cycleVal S x) :=
  rfl

theorem cycle_ext {d : SimplexCategoryᵒᵖ} {x y : (cycleSpace S).obj d}
    (h : cycleVal S x = cycleVal S y) : x = y :=
  Subtype.ext (p := fun z => z ∈ CommDGAlgCat.zeroCycles ((tensorForms S).obj d)) h

theorem formsAlgMap_comp {a b c : SimplexCategoryᵒᵖ} (θ : a ⟶ b) (η : b ⟶ c)
    (x : (formsAlg S a).carrier) :
    (formsAlgMap S (θ ≫ η)).toAlgHom x =
      (formsAlgMap S η).toAlgHom ((formsAlgMap S θ).toAlgHom x) :=
  congrArg (fun f : (tensorForms S).obj a ⟶ (tensorForms S).obj c => f.hom.toAlgHom x)
    ((tensorForms S).map_comp θ η)

/-- A form with one coefficient. -/
def formTerm (m : ℕ) (a : S.obj.carrier) (w : PolynomialForm k m) :
    (formsAlg S (op ⦋m⦌)).carrier :=
  (formsCoefficients S m).symm (a ⊗ₜ[k] w)

theorem formsCoefficients_formTerm (m : ℕ) (a : S.obj.carrier) (w : PolynomialForm k m) :
    formsCoefficients S m (formTerm S m a w) = a ⊗ₜ[k] w :=
  (formsCoefficients S m).apply_symm_apply _

theorem formTerm_mem {m : ℕ} {i j : ℤ} {a : S.obj.carrier} (ha : a ∈ S.obj.deg i)
    {w : PolynomialForm k m} (hw : w ∈ PolynomialForm.deg k m j) :
    formTerm S m a w ∈ (formsAlg S (op ⦋m⦌)).deg (i + j) :=
  CommDGAlgCat.tm_mem (B := (polynomialForms k).obj (op ⦋m⦌)) ha hw

theorem formTerm_zero (m : ℕ) (a : S.obj.carrier) : formTerm S m a 0 = 0 := by
  rw [formTerm, TensorProduct.tmul_zero, map_zero]

theorem formsAlgMap_δ_formTerm {m : ℕ} (j : Fin (m + 2)) (a : S.obj.carrier)
    (w : PolynomialForm k (m + 1)) :
    (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom (formTerm S (m + 1) a w) =
      formTerm S m a (PolynomialForm.pullback j.succAbove w) := by
  apply (formsCoefficients S m).injective
  rw [formsCoefficients_formTerm]
  refine (formsCoefficients_δ S j _).trans ?_
  rw [formsCoefficients_formTerm, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]

theorem d_formTerm (m : ℕ) (a : S.obj.carrier) (w : PolynomialForm k m) :
    (formsAlg S (op ⦋m⦌)).d (formTerm S m a w) =
      formTerm S m (S.obj.d a) w +
        formTerm S m (CommDGAlgCat.degreeSign S a) (PolynomialForm.d w) := by
  apply (formsCoefficients S m).injective
  rw [map_add, formsCoefficients_formTerm, formsCoefficients_formTerm]
  refine (formsCoefficients_d S _).trans ?_
  rw [formsCoefficients_formTerm, PolynomialForm.tensorD_tmul]

variable {S} in
/-- The map from the sphere given by an element of degree zero whose differential vanishes on the
faces. -/
def boundaryRestrict {n : ℕ} (F : (formsAlg S (op ⦋n + 1⦌)).carrier)
    (hF : F ∈ (formsAlg S (op ⦋n + 1⦌)).deg 0)
    (hdF : ∀ j : Fin (n + 2), (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom
      ((formsAlg S (op ⦋n + 1⦌)).d F) = 0) :
    animatedAlgebras.sphere.{u} n ⟶ cycleSpace S where
  app d := ↾fun s => mkCycle S ((formsAlgMap S (SSet.stdSimplex.objEquiv s.1).op).toAlgHom F)
    ((formsAlgMap S _).map_mem hF) (by
      obtain ⟨j, q, hq⟩ := exists_δ_of_mem_boundary s
      rw [← (formsAlgMap S _).map_d]
      show (formsAlgMap S (SSet.stdSimplex.objEquiv s.1).op).toAlgHom _ = 0
      rw [hq, op_comp, formsAlgMap_comp, hdF, map_zero])
  naturality d e θ := by
    ext s
    exact cycle_ext S (formsAlgMap_comp S (SSet.stdSimplex.objEquiv s.1).op θ F)

theorem cycleVal_boundaryRestrict_face {n : ℕ} (F : (formsAlg S (op ⦋n + 1⦌)).carrier)
    (hF : F ∈ (formsAlg S (op ⦋n + 1⦌)).deg 0)
    (hdF : ∀ j : Fin (n + 2), (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom
      ((formsAlg S (op ⦋n + 1⦌)).d F) = 0) (j : Fin (n + 2)) :
    cycleVal S ((boundaryRestrict F hF hdF).app _ (boundaryFace n j)) =
      (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom F := by
  show (formsAlgMap S (SSet.stdSimplex.objEquiv (boundaryFace n j).1).op).toAlgHom F = _
  rw [show SSet.stdSimplex.objEquiv.{u} (boundaryFace n j).1 = SimplexCategory.δ j from
    Equiv.apply_symm_apply _ _]

/-- A coordinate of the interval, pulled back to a simplex of it. -/
def intervalCoordinate {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    (formsAlg S d).carrier :=
  (formsAlgMap S (SSet.stdSimplex.objEquiv t).op).toAlgHom (coordinateElt S 1 1)

theorem intervalCoordinate_mem {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalCoordinate S t ∈ (formsAlg S d).deg 0 :=
  (formsAlgMap S _).map_mem (coordinateElt_mem S 1 1)

theorem vertexCoordinate_point (l : Fin 1) :
    PolynomialForm.vertexCoordinate (k := k) l = 1 := by
  have h := PolynomialForm.sum_vertexCoordinate (k := k) (m := 0)
  rwa [Fin.sum_univ_one, ← Subsingleton.elim l 0] at h

theorem formsAlgMap_coordinateElt_vertex (j : Fin 2) :
    (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom (coordinateElt S 1 1) =
      if j = 1 then 0 else 1 := by
  refine (formsAlgMap_coordinateElt S 0 j 1).trans ?_
  by_cases h : j = 1
  · subst h
    rw [if_pos rfl, PolynomialForm.coordinateMap_succAbove_self, map_zero]
    exact map_zero _
  · obtain rfl : j = 0 := by omega
    rw [if_neg h, show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl,
      PolynomialForm.coordinateMap_succAbove, vertexCoordinate_point, map_one]
    exact map_one _

/-- Maps that differ by a boundary of a map to the elements of degree one have the same class. -/
theorem classOf_eq_of_boundary {K : SSet.{u}} (f g : K ⟶ cycleSpace S)
    (y : K ⟶ degreeOneSpace S)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (s : K.obj d), cycleVal S (g.app d s) =
      cycleVal S (f.app d s) + (formsAlg S d).d (Subtype.val (p := fun z =>
        z ∈ (formsAlg S d).deg 1) (y.app d s))) :
    classOf K f = classOf K g := by
  let yv (d : SimplexCategoryᵒᵖ) (s : K.obj d) : (formsAlg S d).carrier :=
    Subtype.val (p := fun z => z ∈ (formsAlg S d).deg 1) (y.app d s)
  have hyv : ∀ d s, yv d s ∈ (formsAlg S d).deg 1 := fun d s =>
    Subtype.property (p := fun z => z ∈ (formsAlg S d).deg 1) (y.app d s)
  have hynat : ∀ {d e} (θ : d ⟶ e) (s : K.obj d),
      yv e (K.map θ s) = (formsAlgMap S θ).toAlgHom (yv d s) := fun θ s =>
    congrArg (Subtype.val (p := fun z => z ∈ (formsAlg S _).deg 1))
      (NatTrans.naturality_apply y θ s)
  let H : K ⊗ Δ[1] ⟶ cycleSpace S :=
    { app := fun d => ↾fun q => mkCycle S (cycleVal S (f.app d q.1) +
          (formsAlg S d).d (intervalCoordinate S q.2 * yv d q.1))
        (add_mem (cycleVal_mem S _) (by
          simpa using (formsAlg S d).d_mem
            (SetLike.mul_mem_graded (intervalCoordinate_mem S q.2) (hyv d q.1))))
        (by rw [map_add, d_cycleVal, (formsAlg S d).d_d, add_zero])
      naturality := fun d e θ => by
        ext q
        refine cycle_ext S ?_
        show cycleVal S (f.app e (K.map θ q.1)) + (formsAlg S e).d
          (intervalCoordinate S ((Δ[1] : SSet.{u}).map θ q.2) * yv e (K.map θ q.1)) =
          (formsAlgMap S θ).toAlgHom (cycleVal S (f.app d q.1) +
            (formsAlg S d).d (intervalCoordinate S q.2 * yv d q.1))
        rw [NatTrans.naturality_apply f θ, cycleVal_map, hynat, map_add,
          (formsAlgMap S θ).map_d, map_mul (formsAlgMap S θ).toAlgHom,
          show intervalCoordinate S ((Δ[1] : SSet.{u}).map θ q.2) =
              (formsAlgMap S θ).toAlgHom (intervalCoordinate S q.2) from
            formsAlgMap_comp S (SSet.stdSimplex.objEquiv q.2).op θ (coordinateElt S 1 1)] }
  have hend : ∀ (j : Fin 2) (d : SimplexCategoryᵒᵖ) (q : d.unop ⟶ ⦋0⦌),
      intervalCoordinate S (SSet.stdSimplex.objEquiv.symm (q ≫ SimplexCategory.δ j)) =
        if j = 1 then 0 else 1 := fun j d q => by
    rw [intervalCoordinate, Equiv.apply_symm_apply, op_comp, formsAlgMap_comp,
      formsAlgMap_coordinateElt_vertex]
    split_ifs
    · exact map_zero _
    · exact map_one _
  have hconst : ∀ (i : Fin 2) (j : Fin 2), j.succAbove 0 = i → ∀ (d : SimplexCategoryᵒᵖ),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : K ⟶ Δ[1]).app d = ↾fun _ =>
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0 ≫ SimplexCategory.δ j) := by
    intro i j hij d
    ext s
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
    funext l
    exact hij.symm
  refine classOf_eq_of_homotopy K
    ({ h := H, h₀ := ?_, h₁ := ?_, rel := ?_ } : SSet.Homotopy f g)
  · ext d s
    refine cycle_ext S ?_
    show cycleVal S (f.app d s) + (formsAlg S d).d
      (intervalCoordinate S ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app d s) *
        yv d s) = _
    rw [hconst 0 1 rfl d]
    refine (congrArg (fun z => _ + (formsAlg S d).d (z * _)) ((hend 1 d _).trans (if_pos rfl))).trans ?_
    rw [zero_mul, map_zero, add_zero]
    rfl
  · ext d s
    refine cycle_ext S ?_
    show cycleVal S (f.app d s) + (formsAlg S d).d
      (intervalCoordinate S ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app d s) *
        yv d s) = _
    rw [hconst 1 0 rfl d]
    refine (congrArg (fun z => _ + (formsAlg S d).d (z * _))
      ((hend 0 d _).trans (if_neg (by decide)))).trans ?_
    rw [one_mul]
    exact (h d s).symm
  · ext ⟨⟨m⟩⟩ ⟨⟨x, hx⟩, _⟩
    exact hx.elim

variable {S}

/-- The filler of the map from the sphere given by a cycle of degree zero and one of degree
`n`. -/
def sphereFiller (n : ℕ) (a c : S.obj.carrier) : (formsAlg S (op ⦋n + 1⦌)).carrier :=
  constForms S (op ⦋n + 1⦌) a + formTerm S (n + 1) c (PolynomialForm.relativeLift k n)

theorem sphereFiller_mem {n : ℕ} {a c : S.obj.carrier} (ha : a ∈ S.obj.deg 0)
    (hc : c ∈ S.obj.deg (n : ℤ)) :
    sphereFiller n a c ∈ (formsAlg S (op ⦋n + 1⦌)).deg 0 := by
  refine add_mem ((CommDGAlgCat.tensorLeftHom S _).map_mem ha) ?_
  have h := formTerm_mem S hc (PolynomialForm.relativeLift_mem k n)
  rwa [add_neg_cancel] at h

theorem formsAlgMap_d_sphereFiller {n : ℕ} {a c : S.obj.carrier} (hda : S.obj.d a = 0)
    (hdc : S.obj.d c = 0) (j : Fin (n + 2)) :
    (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom
      ((formsAlg S (op ⦋n + 1⦌)).d (sphereFiller n a c)) = 0 := by
  have hconst : (formsAlg S (op ⦋n + 1⦌)).d (constForms S (op ⦋n + 1⦌) a) = 0 := by
    refine ((CommDGAlgCat.tensorLeftHom S _).map_d a).symm.trans ?_
    rw [hda]
    exact map_zero _
  rw [sphereFiller, map_add, hconst, zero_add, d_formTerm, hdc, map_add, formsAlgMap_δ_formTerm,
    formsAlgMap_δ_formTerm, PolynomialForm.d_relativeLift, PolynomialForm.pullback_relativeClass,
    formTerm_zero, add_zero, formTerm, TensorProduct.zero_tmul, map_zero]

/-- The map from the sphere given by a cycle of degree zero and one of degree `n`. -/
def sphereMap {n : ℕ} {a c : S.obj.carrier} (ha : a ∈ S.obj.deg 0) (hda : S.obj.d a = 0)
    (hc : c ∈ S.obj.deg (n : ℤ)) (hdc : S.obj.d c = 0) :
    animatedAlgebras.sphere.{u} n ⟶ cycleSpace S :=
  boundaryRestrict (sphereFiller n a c) (sphereFiller_mem ha hc)
    (formsAlgMap_d_sphereFiller hda hdc)

end DerivedGeometry

end
