import Canon.Lemmas.DerivedGeometry.AnimatedDG.KernelForms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Invariance of the mapping spaces of semifree algebras

A surjective map of commutative dg algebras `S → T` with acyclic kernel induces a trivial Kan
fibration from the maps `R → S ⊗ Ω(Δ^•)` to the maps `R → T ⊗ Ω(Δ^•)` when `R` is semifree:
every sphere of maps into `S` with a filler in `T` has a filler over it.

* `DerivedGeometry.mapsPostcomp`: the map of mapping spaces given by a map of algebras.
* `DerivedGeometry.hasLiftingProperty_mapsPostcomp`: lifting against the boundaries.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum
open scoped TensorProduct

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S T : CommDGAlgCat.{u} k}

/-- The map of simplicial algebras `S ⊗ Ω(Δ^•) → T ⊗ Ω(Δ^•)` given by a map `S → T`. -/
noncomputable def tensorFormsHom (f : S ⟶ T) : tensorForms S ⟶ tensorForms T where
  app d := CommDGAlgCat.tensorMap f (𝟙 ((polynomialForms k).obj d))
  naturality d d' g := by
    show CommDGAlgCat.tensorMap (𝟙 S) ((polynomialForms k).map g) ≫
        CommDGAlgCat.tensorMap f (𝟙 _) =
      CommDGAlgCat.tensorMap f (𝟙 _) ≫
        CommDGAlgCat.tensorMap (𝟙 T) ((polynomialForms k).map g)
    rw [← CommDGAlgCat.tensorMap_comp, ← CommDGAlgCat.tensorMap_comp, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id]

theorem formsCoefficients_tensorFormsHom (f : S ⟶ T) {n : ℕ}
    (x : ((tensorForms S).obj (op ⦋n⦌)).obj.carrier) :
    formsCoefficients T n (((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom x) =
      LinearMap.rTensor (PolynomialForm k n) f.hom.toAlgHom.toLinearMap
        (formsCoefficients S n x) :=
  rfl

variable (R) in
/-- The map of mapping spaces given by a map of algebras. -/
noncomputable def mapsPostcomp (f : S ⟶ T) :
    (mapsUnderForms R S : SSet.{u}) ⟶ (mapsUnderForms R T : SSet.{u}) where
  app d := ↾fun φ => (mapsUnderFormsEquiv R T d).symm
    (mapsUnderFormsEquiv R S d φ ≫ (tensorFormsHom f).app d)
  naturality d d' g := by
    ext φ
    apply (mapsUnderFormsEquiv R T d').injective
    show mapsUnderFormsEquiv R T d' ((mapsUnderFormsEquiv R T d').symm (mapsUnderFormsEquiv R S d'
          ((mapsUnderForms R S : SSet.{u}).map g φ) ≫ (tensorFormsHom f).app d')) =
      mapsUnderFormsEquiv R T d' ((mapsUnderForms R T : SSet.{u}).map g
        ((mapsUnderFormsEquiv R T d).symm (mapsUnderFormsEquiv R S d φ ≫ (tensorFormsHom f).app d)))
    rw [Equiv.apply_symm_apply, mapsUnderFormsEquiv_map, mapsUnderFormsEquiv_map,
      Equiv.apply_symm_apply, Category.assoc, Category.assoc, (tensorFormsHom f).naturality g]

theorem mapsUnderFormsEquiv_postcomp (f : S ⟶ T) (d : SimplexCategoryᵒᵖ)
    (φ : (mapsUnderForms R S : SSet.{u}).obj d) :
    mapsUnderFormsEquiv R T d ((mapsPostcomp R f).app d φ) =
      mapsUnderFormsEquiv R S d φ ≫ (tensorFormsHom f).app d :=
  Equiv.apply_symm_apply _ _

variable [Algebra ℚ k] (f : S ⟶ T) (hsurj : Function.Surjective f.hom.toAlgHom)
  (hker : ∀ a, f.hom.toAlgHom a = 0 → S.obj.d a = 0 →
    ∃ c, f.hom.toAlgHom c = 0 ∧ S.obj.d c = a)

include hker in
/-- The kernel of `S ⊗ Ω(Δⁿ) → T ⊗ Ω(Δⁿ)` and of restriction to the boundary is acyclic. -/
theorem exists_boundary_primitive {n : ℕ} {m : ℤ}
    {b : ((tensorForms S).obj (op ⦋n⦌)).obj.carrier}
    (hb : b ∈ ((tensorForms S).obj (op ⦋n⦌)).obj.deg (m - 1))
    (hfb : ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom b = 0)
    (hvb : HasNoFaces (A := PolynomialForm.formsTensor k S.obj.carrier) (formsCoefficients S n b))
    (hdb : ((tensorForms S).obj (op ⦋n⦌)).obj.d b = 0) :
    ∃ c ∈ ((tensorForms S).obj (op ⦋n⦌)).obj.deg m,
      ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom c = 0 ∧
        HasNoFaces (A := PolynomialForm.formsTensor k S.obj.carrier) (formsCoefficients S n c) ∧
          ((tensorForms S).obj (op ⦋n⦌)).obj.d c = b := by
  obtain ⟨y, hfy, hy, e⟩ := PolynomialForm.exists_kernel_boundary_primitive
    (f := f.hom.toAlgHom.toLinearMap) (pT := CommDGAlgCat.degreeSign T) (dT := T.obj.d)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d
    f.hom.map_d (CommDGAlgCat.map_degreeSign f) hker (x := formsCoefficients S n b)
    (by rw [← formsCoefficients_tensorFormsHom, hfb, map_zero]) hvb
    (by rw [← formsCoefficients_d, hdb, map_zero])
  obtain ⟨y, rfl⟩ := (formsCoefficients S n).surjective y
  rw [← formsCoefficients_d] at e
  refine ⟨(decompose ((tensorForms S).obj (op ⦋n⦌)).obj.deg y m).1,
    (decompose ((tensorForms S).obj (op ⦋n⦌)).obj.deg y m).2, ?_, ?_, ?_⟩
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom y = 0 := by
      apply (formsCoefficients T n).injective
      rw [formsCoefficients_tensorFormsHom, hfy, map_zero]
    rw [h, decompose_zero]
    rfl
  · cases n with
    | zero => trivial
    | succ n =>
      intro j
      have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom y = 0 := by
        apply (formsCoefficients S n).injective
        rw [formsCoefficients_δ, map_zero]
        exact hy j
      show LinearMap.lTensor S.obj.carrier (PolynomialForm.pullback (k := k) j.succAbove).toLinearMap
        (formsCoefficients S (n + 1) _) = 0
      rw [← formsCoefficients_δ, CommDGAlgCat.map_decompose, h, decompose_zero]
      exact map_zero _
  · rw [CommDGAlgCat.d_decompose, (formsCoefficients S n).injective e,
      decompose_of_mem_same _ hb]

omit [Algebra ℚ k] in
include hsurj in
/-- An element of `T ⊗ Ω(Δⁿ⁺¹)` with lifts on all faces that agree where they meet has a lift. -/
theorem exists_boundary_preimage {n : ℕ} {N : ℤ}
    {t : ((tensorForms T).obj (op ⦋n + 1⦌)).obj.carrier}
    (ht : t ∈ ((tensorForms T).obj (op ⦋n + 1⦌)).obj.deg N)
    {x : Fin (n + 2) → formsPart S N _⦋n⦌} (hx : IsSphere x)
    (hxt : ∀ j, ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom (x j).1 =
      ((tensorForms T).map (SimplexCategory.δ j).op).hom.toAlgHom t) :
    ∃ b ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg N,
      ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom b = t ∧
        ∀ j, ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = (x j).1 := by
  obtain ⟨s, hs⟩ := LinearMap.rTensor_surjective (PolynomialForm k (n + 1))
    (g := f.hom.toAlgHom.toLinearMap) hsurj (formsCoefficients T (n + 1) t)
  obtain ⟨y, hfy, hy⟩ := PolynomialForm.exists_kernel_faces_eq f.hom.toAlgHom.toLinearMap
    (x := fun j => formsCoefficients S n (x j).1 - LinearMap.lTensor S.obj.carrier
      (PolynomialForm.pullback (k := k) j.succAbove).toLinearMap s) (by
        cases n with
        | zero => trivial
        | succ m =>
          intro a b hab
          show LinearMap.lTensor S.obj.carrier
              (PolynomialForm.pullback (k := k) a.succAbove).toLinearMap (_ - _) =
            LinearMap.lTensor S.obj.carrier
              (PolynomialForm.pullback (k := k) b.succAbove).toLinearMap (_ - _)
          rw [map_sub, map_sub]
          have h₁ := congrArg (fun z => formsCoefficients S m z.1) (hx a b hab)
          have h₂ := isSphere_faces (A := PolynomialForm.formsTensor k S.obj.carrier) s a b hab
          exact congrArg₂ (· - ·)
            ((formsCoefficients_δ S a _).symm.trans (h₁.trans (formsCoefficients_δ S b _))) h₂)
    (fun j => by
      rw [map_sub, sub_eq_zero]
      rw [← formsCoefficients_tensorFormsHom, hxt, formsCoefficients_δ, ← hs]
      exact (PolynomialForm.rTensor_lTensor _ _ _).symm)
  obtain ⟨b, hb⟩ := (formsCoefficients S (n + 1)).surjective (s + y)
  refine ⟨(decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg b N).1,
    (decompose ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg b N).2, ?_, fun j => ?_⟩
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorFormsHom f).app (op ⦋n + 1⦌)).hom.toAlgHom b = t := by
      apply (formsCoefficients T (n + 1)).injective
      rw [formsCoefficients_tensorFormsHom, hb, map_add, hfy, add_zero, hs]
    rw [h, decompose_of_mem_same _ ht]
  · rw [CommDGAlgCat.map_decompose]
    have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = (x j).1 := by
      apply (formsCoefficients S n).injective
      rw [formsCoefficients_δ, hb, map_add, hy j]
      exact add_sub_cancel _ _
    rw [h, decompose_of_mem_same _ (x j).2]

include hsurj hker in
/-- Every map `R → T ⊗ Ω(Δ⁰)` lifts to `S`. -/
theorem exists_vertex_lift (hR : IsSemifree R) (t : R ⟶ (tensorForms T).obj (op ⦋0⦌)) :
    ∃ h : R ⟶ (tensorForms S).obj (op ⦋0⦌), h ≫ (tensorFormsHom f).app _ = t := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨h, hh⟩ := G.exists_lift (B := (tensorForms S).obj (op ⦋0⦌))
    (fun _ : Unit => (tensorFormsHom f).app (op ⦋0⦌)) (fun _ => t)
    (fun i => by
      obtain ⟨s, hs⟩ := LinearMap.rTensor_surjective (PolynomialForm k 0)
        (g := f.hom.toAlgHom.toLinearMap) hsurj
        (formsCoefficients T 0 (t.hom.toAlgHom (G.gen i)))
      obtain ⟨b, rfl⟩ := (formsCoefficients S 0).surjective s
      refine ⟨(decompose ((tensorForms S).obj (op ⦋0⦌)).obj.deg b (G.degree i : ℤ)).1,
        (decompose ((tensorForms S).obj (op ⦋0⦌)).obj.deg b (G.degree i : ℤ)).2, fun _ => ?_⟩
      rw [CommDGAlgCat.map_decompose,
        (formsCoefficients T 0).injective ((formsCoefficients_tensorFormsHom f b).trans hs),
        decompose_of_mem_same _ (t.hom.map_mem (G.gen_mem i))])
    (fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hfc, -, hdc⟩ :=
        exists_boundary_primitive f hker hb (hb₀ ()) trivial hdb
      exact ⟨c, hc, fun _ => hfc, hdc⟩)
  exact ⟨h, hh ()⟩

include hsurj hker in
/-- A sphere of maps into `S` with a filler in `T` has a filler over it. -/
theorem exists_sphere_lift (hR : IsSemifree R) {n : ℕ}
    (t : R ⟶ (tensorForms T).obj (op ⦋n + 1⦌))
    (g : Fin (n + 2) → (R ⟶ (tensorForms S).obj (op ⦋n⦌)))
    (hg : ∀ (N : ℕ) (r : R.obj.carrier) (hr : r ∈ R.obj.deg N), IsSphere
      (A := formsPart S N) fun j => ⟨(g j).hom.toAlgHom r, (g j).hom.map_mem hr⟩)
    (hgt : ∀ j, g j ≫ (tensorFormsHom f).app _ = t ≫ (tensorForms T).map (SimplexCategory.δ j).op) :
    ∃ h : R ⟶ (tensorForms S).obj (op ⦋n + 1⦌), h ≫ (tensorFormsHom f).app _ = t ∧
      ∀ j, h ≫ (tensorForms S).map (SimplexCategory.δ j).op = g j := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  let C : Option (Fin (n + 2)) → CommDGAlgCat.{u} k := fun o =>
    o.elim ((tensorForms T).obj (op ⦋n + 1⦌)) fun _ => (tensorForms S).obj (op ⦋n⦌)
  let φ : ∀ o, (tensorForms S).obj (op ⦋n + 1⦌) ⟶ C o := fun o =>
    match o with
    | none => (tensorFormsHom f).app _
    | some j => (tensorForms S).map (SimplexCategory.δ j).op
  let g' : ∀ o, R ⟶ C o := fun o =>
    match o with
    | none => t
    | some j => g j
  obtain ⟨h, hh⟩ := G.exists_lift φ g'
    (fun i => by
      obtain ⟨b, hb, hfb, hjb⟩ := exists_boundary_preimage f hsurj
        (t.hom.map_mem (G.gen_mem i)) (hg (G.degree i) _ (G.gen_mem i))
        (fun j => congrArg (fun s : R ⟶ _ => s.hom.toAlgHom (G.gen i)) (hgt j))
      exact ⟨b, hb, fun o => by cases o; exacts [hfb, hjb _]⟩)
    (fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hfc, hjc, hdc⟩ := exists_boundary_primitive f hker hb (hb₀ none)
        (fun j => (formsCoefficients_δ S j b).symm.trans
          ((congrArg (formsCoefficients S n) (hb₀ (some j))).trans (map_zero _))) hdb
      refine ⟨c, hc, fun o => ?_, hdc⟩
      cases o with
      | none => exact hfc
      | some j =>
        exact (formsCoefficients S n).injective ((formsCoefficients_δ S j c).trans
          ((hjc j).trans (map_zero _).symm)))
  exact ⟨h, hh none, fun j => hh (some j)⟩

include hsurj hker in
/-- A surjective map with acyclic kernel gives a trivial fibration of mapping spaces out of a
semifree algebra. -/
theorem hasLiftingProperty_mapsPostcomp (hR : IsSemifree R) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (mapsPostcomp R f) := by
  constructor
  intro b t sq
  cases n with
  | zero =>
    obtain ⟨h, hh⟩ := exists_vertex_lift f hsurj hker hR
      (mapsUnderFormsEquiv R T _ (SSet.yonedaEquiv t))
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm ((mapsUnderFormsEquiv R S _).symm h)
        fac_left := SSet.boundary.hom_ext₀
        fac_right := SSet.yonedaEquiv.injective ?_ }
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv R T (op ⦋0⦌)).injective
    rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply, hh]
  | succ n =>
    let g (j : Fin (n + 2)) : R ⟶ (tensorForms S).obj (op ⦋n⦌) :=
      mapsUnderFormsEquiv R S _ (SSet.yonedaEquiv (SSet.boundary.ι j ≫ b))
    obtain ⟨h, hh, hhj⟩ := exists_sphere_lift f hsurj hker hR
      (mapsUnderFormsEquiv R T _ (SSet.yonedaEquiv t)) g
      (fun N r hr => by
        cases n with
        | zero => trivial
        | succ m =>
          intro a c hac
          have h : SSet.stdSimplex.δ a ≫ SSet.boundary.ι c.succ ≫ b =
              SSet.stdSimplex.δ c ≫ SSet.boundary.ι a.castSucc ≫ b := by
            rw [← Category.assoc, ← Category.assoc]
            congr 1
            rw [← cancel_mono (SSet.boundary (m + 2)).ι, Category.assoc, Category.assoc,
              SSet.boundary.ι_ι, SSet.boundary.ι_ι]
            exact SSet.stdSimplex.δ_comp_δ hac
          have h' := congrArg (fun s => mapsUnderFormsEquiv R S (op ⦋m⦌) (SSet.yonedaEquiv s)) h
          simp only [SSet.stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ,
            mapsUnderFormsEquiv_map] at h'
          exact Subtype.ext (congrArg
            (fun s : R ⟶ (tensorForms S).obj (op ⦋m⦌) => s.hom.toAlgHom r) h'))
      (fun j => by
        show mapsUnderFormsEquiv R S _ _ ≫ _ = _
        rw [← mapsUnderFormsEquiv_postcomp, ← mapsUnderFormsEquiv_map, ← SSet.yonedaEquiv_comp,
          Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι,
          SSet.stdSimplex.yonedaEquiv_δ_comp]
        rfl)
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm ((mapsUnderFormsEquiv R S _).symm h)
        fac_left := SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_
        fac_right := SSet.yonedaEquiv.injective ?_ }
    · rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      apply (mapsUnderFormsEquiv R S (op ⦋n⦌)).injective
      rw [SimplicialObject.δ, mapsUnderFormsEquiv_map, Equiv.apply_symm_apply]
      exact hhj j
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply (mapsUnderFormsEquiv R T (op ⦋n + 1⦌)).injective
      rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply, hh]

end DerivedGeometry
