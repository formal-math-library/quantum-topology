import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsTensorContraction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MooreFilling
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# Semifree algebras form a quasicategory

Over a `ℚ`-algebra the restriction of `S ⊗ Ω(Δ^•)` to a horn is surjective in every degree and
has acyclic kernel, so a horn of maps out of a semifree algebra has a filler: the mapping spaces
of semifree algebras are Kan complexes and their coherent nerve is a quasicategory.

* `DerivedGeometry.kanComplex_mapsUnderForms`: the mapping spaces are Kan complexes.
* `DerivedGeometry.quasicategory_dgAlgebra`: `DGAlgebra k` is a quasicategory.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum
open scoped TensorProduct

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (S : CommDGAlgCat.{u} k) {n : ℕ}

/-- An element of `S ⊗ Ω(Δᵐ)` as a form with coefficients in `S`. -/
noncomputable def formsCoefficients (m : ℕ) :
    ((tensorForms S).obj (op ⦋m⦌)).obj.carrier ≃ₗ[k] S.obj.carrier ⊗[k] PolynomialForm k m :=
  (GradedTensorProduct.of k S.obj.deg
    ((polynomialForms k).obj (op ⦋m⦌)).obj.deg).symm

theorem formsCoefficients_d (x : ((tensorForms S).obj (op ⦋n⦌)).obj.carrier) :
    formsCoefficients S n (((tensorForms S).obj (op ⦋n⦌)).obj.d x) =
      PolynomialForm.tensorD (CommDGAlgCat.degreeSign S) S.obj.d (formsCoefficients S n x) :=
  rfl

theorem formsCoefficients_δ (j : Fin (n + 2))
    (x : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.carrier) :
    formsCoefficients S n (((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom x) =
      LinearMap.lTensor S.obj.carrier (PolynomialForm.pullback (k := k) j.succAbove).toLinearMap
        (formsCoefficients S (n + 1) x) :=
  rfl

/-- The elements of degree `N` of `S ⊗ Ω(Δ^•)`, as a simplicial abelian group. -/
noncomputable def formsPart (N : ℤ) : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (((tensorForms S).obj d).obj.deg N)
  map g := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun x => ⟨((tensorForms S).map g).hom.toAlgHom x.1,
        ((tensorForms S).map g).hom.map_mem x.2⟩)
      fun x y => Subtype.ext (map_add ((tensorForms S).map g).hom.toAlgHom x.1 y.1))
  map_id d := by
    ext x
    exact congrArg (fun f : (tensorForms S).obj d ⟶ (tensorForms S).obj d => f.hom.toAlgHom x.1)
      ((tensorForms S).map_id d)
  map_comp {d d' d''} f g := by
    ext x
    exact congrArg (fun f : (tensorForms S).obj d ⟶ (tensorForms S).obj d'' => f.hom.toAlgHom x.1)
      ((tensorForms S).map_comp f g)

variable [Algebra ℚ k]

/-- The kernel of the restriction of `S ⊗ Ω(Δ^•)` to a horn is acyclic. -/
theorem exists_horn_primitive (v : Fin (n + 2)) {m : ℤ}
    {b : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.carrier}
    (hb : b ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg (m - 1))
    (hvb : ∀ j, j ≠ v → ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = 0)
    (hdb : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d b = 0) :
    ∃ c ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg m,
      (∀ j, j ≠ v → ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom c = 0) ∧
        ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d c = b := by
  obtain ⟨y, hy, e⟩ := PolynomialForm.exists_horn_kernel_primitive
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d v
    (x := formsCoefficients S (n + 1) b)
    (fun j hj => by rw [← formsCoefficients_δ, hvb j hj, map_zero])
    (by rw [← formsCoefficients_d, hdb, map_zero])
  obtain ⟨y, rfl⟩ := (formsCoefficients S (n + 1)).surjective y
  rw [← formsCoefficients_d] at e
  refine ⟨(decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg y m).1,
    (decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg y m).2, fun j hj => ?_, ?_⟩
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom y = 0 := by
      apply (formsCoefficients S n).injective
      rw [formsCoefficients_δ, hy j hj, map_zero]
    rw [h, decompose_zero]
    rfl
  · rw [CommDGAlgCat.d_decompose, ← (formsCoefficients S (n + 1)).injective e,
      decompose_of_mem_same _ hb]

/-- The mapping spaces out of a semifree algebra are Kan complexes. -/
theorem kanComplex_mapsUnderForms (hR : IsSemifree R) :
    SSet.KanComplex (mapsUnderForms R S : SSet.{u}) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  rw [SSet.KanComplex.iff]
  intro n v f hf
  let g (j : {j // j ≠ v}) : R ⟶ (tensorForms S).obj (op ⦋n⦌) :=
    mapsUnderFormsEquiv R S _ (SSet.yonedaEquiv (f j.1 j.2))
  obtain ⟨h, hh⟩ := G.exists_lift
    (fun j : {j // j ≠ v} => (tensorForms S).map (SimplexCategory.δ j.1).op) g
    (fun i => by
      let x : Fin (n + 2) → formsPart S (G.degree i : ℤ) _⦋n⦌ := fun j =>
        if hj : j ≠ v then ⟨(g ⟨j, hj⟩).hom.toAlgHom (G.gen i), (g _).hom.map_mem (G.gen_mem i)⟩
        else 0
      have hxj (j : Fin (n + 2)) (hj : j ≠ v) : x j =
          ⟨(g ⟨j, hj⟩).hom.toAlgHom (G.gen i), (g _).hom.map_mem (G.gen_mem i)⟩ := dif_pos hj
      have hx : IsHorn v x := by
        cases n with
        | zero => trivial
        | succ m =>
          intro a b hab hb ha
          have h := congrArg SSet.yonedaEquiv
            (hf a.castSucc b.succ ha hb (Fin.castSucc_lt_succ_iff.2 hab))
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
          simp only [Fin.pred_succ, Fin.castPred_castSucc] at h
          have h' := congrArg (mapsUnderFormsEquiv R S (op ⦋m⦌)) h
          simp only [SimplicialObject.δ, mapsUnderFormsEquiv_map] at h'
          rw [hxj _ ha, hxj _ hb]
          exact Subtype.ext (congrArg
            (fun t : R ⟶ (tensorForms S).obj (op ⦋m⦌) => t.hom.toAlgHom (G.gen i)) h').symm
      obtain ⟨y, hy⟩ := exists_horn_eq hx
      exact ⟨y.1, y.2, fun j => congrArg Subtype.val ((hy j.1 j.2).trans (hxj j.1 j.2))⟩)
    (fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hc₀, hdc⟩ := exists_horn_primitive S v hb (fun j hj => hb₀ ⟨j, hj⟩) hdb
      exact ⟨c, hc, fun j => hc₀ j.1 j.2, hdc⟩)
  refine ⟨SSet.yonedaEquiv.symm ((mapsUnderFormsEquiv R S _).symm h), fun j hj =>
    SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  apply (mapsUnderFormsEquiv R S (op ⦋n⦌)).injective
  rw [SimplicialObject.δ, mapsUnderFormsEquiv_map, Equiv.apply_symm_apply]
  exact hh ⟨j, hj⟩

variable (k)

/-- The infinity-category of semifree commutative dg algebras over a `ℚ`-algebra is a
quasicategory. -/
theorem quasicategory_dgAlgebra : SSet.Quasicategory (DGAlgebra k) :=
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom R S) :=
    fun R S => kanComplex_mapsUnderForms S.1 R.2
  CoherentNerve.quasicategory_simplicialNerve

end DerivedGeometry
