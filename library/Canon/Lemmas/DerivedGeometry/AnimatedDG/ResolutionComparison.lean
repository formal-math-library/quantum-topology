import Canon.InfinityCat.Cofinal
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.InfinityCat.CoherentEquivalence

/-!
# Resolutions of one algebra have the same mapping spaces

Let `X` and `X'` be semifree algebras with surjective maps of acyclic kernel to one algebra `A`.
A map `f : X ⟶ X'` over `A` has an inverse over `A` up to homotopy, as two maps of semifree
algebras over `A` are joined by an edge. So composition with `f` is a homotopy equivalence of
mapping spaces.

## Main definitions and results

* `DerivedGeometry.homOfMap`: the map of semifree algebras given by a map of dg algebras.
* `DerivedGeometry.exists_map_over`: maps over `A` into a resolution exist.
* `DerivedGeometry.exists_edge_of_map_over`: two maps over `A` are joined by an edge.
* `DerivedGeometry.isHomotopyEquivalence_sPrecomp_of_over`: the comparison.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum MonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map `S ⟶ T` of dg algebras, extended to forms, fixes the forms. -/
theorem formsIncl_tensorFormsHom {S T : CommDGAlgCat.{u} k} (f : S ⟶ T)
    (d : SimplexCategoryᵒᵖ) :
    (formsIncl S).app d ≫ (tensorFormsHom f).app d = (formsIncl T).app d :=
  (CommDGAlgCat.tensorRight_tensorMap f (𝟙 _)).trans (Category.id_comp _)

/-- A map `S ⟶ T` of dg algebras, extended to forms, extends it. -/
theorem constants_tensorFormsHom {S T : CommDGAlgCat.{u} k} (f : S ⟶ T)
    (d : SimplexCategoryᵒᵖ) :
    constants S d ≫ (tensorFormsHom f).app d = f ≫ constants T d :=
  CommDGAlgCat.tensorLeft_tensorMap f (𝟙 _)

theorem tensorFormsHom_id (S : CommDGAlgCat.{u} k) :
    tensorFormsHom (𝟙 S) = 𝟙 (tensorForms S) :=
  NatTrans.ext (funext fun _ => CommDGAlgCat.tensorMap_id)

theorem tensorFormsHom_comp {S T U : CommDGAlgCat.{u} k} (f : S ⟶ T) (g : T ⟶ U) :
    tensorFormsHom (f ≫ g) = tensorFormsHom f ≫ tensorFormsHom g := by
  refine NatTrans.ext (funext fun d => ?_)
  rw [NatTrans.comp_app]
  refine Eq.trans ?_ (CommDGAlgCat.tensorMap_comp _ _ _ _)
  exact congrArg (CommDGAlgCat.tensorMap (f ≫ g)) (Category.id_comp _).symm

variable {X Y Z : (semifreeAlgebras k).Obj}

/-- The map of semifree algebras given by a map of the underlying dg algebras. -/
noncomputable def homOfMap (f : X.1 ⟶ Y.1) : X ⟶ Y :=
  ⟨tensorFormsHom f, fun d _ => formsIncl_tensorFormsHom f d⟩

theorem homOfMap_id : homOfMap (𝟙 X.1) = 𝟙 X :=
  Subtype.ext (tensorFormsHom_id X.1)

theorem homOfMap_comp (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    homOfMap (f ≫ g) = homOfMap f ≫ homOfMap g :=
  Subtype.ext (tensorFormsHom_comp f g)

/-- The vertex of a map of dg algebras is that map into the constants. -/
theorem mapsUnderFormsEquiv_homOfMap (f : X.1 ⟶ Y.1) :
    mapsUnderFormsEquiv X.1 Y.1 (op ⦋0⦌) (homEquiv' X Y (homOfMap f)) =
      f ≫ constants Y.1 (op ⦋0⦌) :=
  constants_tensorFormsHom f (op ⦋0⦌)

variable [Algebra ℚ k] {A : CommDGAlgCat.{u} k} {q : X.1 ⟶ A} {q' : Y.1 ⟶ A}

/-- A map to `A` from a semifree algebra lifts to a resolution of `A`. -/
theorem exists_map_over (hsurj : Function.Surjective q'.hom.toAlgHom)
    (hker : ∀ a, q'.hom.toAlgHom a = 0 → Y.1.obj.d a = 0 →
      ∃ c, q'.hom.toAlgHom c = 0 ∧ Y.1.obj.d c = a)
    (q : X.1 ⟶ A) : ∃ f : X.1 ⟶ Y.1, f ≫ q' = q := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree X.2
  obtain ⟨f, hf⟩ := G.exists_lift (fun _ : Unit => q') (fun _ => q)
    (fun i => by
      obtain ⟨b, hb⟩ := hsurj (q.hom.toAlgHom (G.gen i))
      refine ⟨(decompose Y.1.obj.deg b (G.degree i : ℤ)).1,
        (decompose Y.1.obj.deg b (G.degree i : ℤ)).2, fun _ => ?_⟩
      rw [CommDGAlgCat.map_decompose, hb, decompose_of_mem_same _ (q.hom.map_mem (G.gen_mem i))])
    (fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hdc⟩ := hker b (hb₀ ()) hdb
      refine ⟨(decompose Y.1.obj.deg c (m : ℤ)).1, (decompose Y.1.obj.deg c (m : ℤ)).2,
        fun _ => ?_, ?_⟩
      · rw [CommDGAlgCat.map_decompose, hc, decompose_zero]
        rfl
      · rw [CommDGAlgCat.d_decompose, hdc, decompose_of_mem_same _ hb])
  exact ⟨f, hf ()⟩

/-- Two maps into a resolution of `A` that agree on `A` are joined by an edge. -/
theorem exists_edge_of_map_over (hsurj : Function.Surjective q'.hom.toAlgHom)
    (hker : ∀ a, q'.hom.toAlgHom a = 0 → Y.1.obj.d a = 0 →
      ∃ c, q'.hom.toAlgHom c = 0 ∧ Y.1.obj.d c = a)
    {f g : X.1 ⟶ Y.1} (h : f ≫ q' = g ≫ q') :
    ∃ γ : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 γ = homEquiv' X Y (homOfMap f) ∧
      (sHom X Y).δ 0 γ = homEquiv' X Y (homOfMap g) := by
  let e : X.1 ⟶ (tensorForms A).obj (op ⦋1⦌) := (f ≫ q') ≫ constants A (op ⦋1⦌)
  let ends : Fin 2 → (X.1 ⟶ (tensorForms Y.1).obj (op ⦋0⦌)) :=
    ![g ≫ constants Y.1 (op ⦋0⦌), f ≫ constants Y.1 (op ⦋0⦌)]
  obtain ⟨l, -, hl⟩ := exists_sphere_lift q' hsurj hker X.2 (n := 0) e ends
    (fun _ _ _ => trivial) (fun j => by
      rw [Category.assoc, constants_map]
      match j with
      | 0 => exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
          (constants_tensorFormsHom q' _)).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ constants A _) h.symm)))
      | 1 => exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
          (constants_tensorFormsHom q' _)).trans (Category.assoc _ _ _).symm))
  refine ⟨(mapsUnderFormsEquiv X.1 Y.1 (op ⦋1⦌)).symm l, ?_, ?_⟩
  all_goals
    apply (mapsUnderFormsEquiv X.1 Y.1 (op ⦋0⦌)).injective
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    rw [Equiv.apply_symm_apply, mapsUnderFormsEquiv_homOfMap]
    exact hl _

/-- **Resolutions of one algebra have the same mapping spaces.** Composition with a map over `A`
between semifree algebras resolving `A` is a homotopy equivalence of mapping spaces. -/
theorem isHomotopyEquivalence_sPrecomp_of_over (hsurj : Function.Surjective q.hom.toAlgHom)
    (hker : ∀ a, q.hom.toAlgHom a = 0 → X.1.obj.d a = 0 →
      ∃ c, q.hom.toAlgHom c = 0 ∧ X.1.obj.d c = a)
    (hsurj' : Function.Surjective q'.hom.toAlgHom)
    (hker' : ∀ a, q'.hom.toAlgHom a = 0 → Y.1.obj.d a = 0 →
      ∃ c, q'.hom.toAlgHom c = 0 ∧ Y.1.obj.d c = a)
    {f : X.1 ⟶ Y.1} (hf : f ≫ q' = q) (Z : (semifreeAlgebras k).Obj) :
    InfinityCat.IsHomotopyEquivalence (CoherentNerve.sPrecomp (homOfMap f) Z) := by
  obtain ⟨g, hg⟩ := exists_map_over hsurj hker q'
  obtain ⟨γ, hγ₁, hγ₀⟩ := exists_edge_of_map_over (X := X) hsurj hker
    (f := f ≫ g) (g := 𝟙 X.1) (by rw [Category.assoc, hg, hf, Category.id_comp])
  obtain ⟨δ, hδ₁, hδ₀⟩ := exists_edge_of_map_over (X := Y) hsurj' hker'
    (f := g ≫ f) (g := 𝟙 Y.1) (by rw [Category.assoc, hf, hg, Category.id_comp])
  rw [homOfMap_comp] at hγ₁ hδ₁
  rw [homOfMap_id] at hγ₀ hδ₀
  refine ⟨CoherentNerve.sPrecomp (homOfMap g) Z, ⟨?_⟩, ⟨?_⟩⟩
  · refine SSet.RelativeMorphism.Homotopy.mk (CoherentNerve.pathHomotopy δ Z) ?_ ?_
      (by ext d x; exact x.1.2.elim)
    · exact (CoherentNerve.ι₀_comp_pathHomotopy δ _ hδ₁ Z).trans (CoherentNerve.sPrecomp_comp _ _ Z)
    · exact (CoherentNerve.ι₁_comp_pathHomotopy δ _ hδ₀ Z).trans (CoherentNerve.sPrecomp_id Y Z)
  · refine SSet.RelativeMorphism.Homotopy.mk (CoherentNerve.pathHomotopy γ Z) ?_ ?_
      (by ext d x; exact x.1.2.elim)
    · exact (CoherentNerve.ι₀_comp_pathHomotopy γ _ hγ₁ Z).trans (CoherentNerve.sPrecomp_comp _ _ Z)
    · exact (CoherentNerve.ι₁_comp_pathHomotopy γ _ hγ₀ Z).trans (CoherentNerve.sPrecomp_id X Z)

end DerivedGeometry
