import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ResolutionClasses
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# The reduced point of a map from a resolution to a dg algebra

A map from the resolution of an algebra `B` of finite type to a semifree dg algebra `Z` is a
point of the slice of the resolutions over `Z`. Its map `B → red π₀ Z` is the given one exactly
when the class of the map is that of `B → red π₀ Z` on the cycles of degree zero.

## Main definitions and results

* `ReducedPoints.classTarget Z`: the map of `H₀` of `Z ⊗ Ω(Δ⁰)` to `red π₀ Z`, surjective
  with nilpotent kernel.
* `ReducedPoints.slicePoint_of_edge`: the point of a vertex given by a map from a resolution.
* `ReducedPoints.slicePoint_eq_iff`: the comparison.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet
open DerivedGeometry InfinityCat CommDGAlgCat

noncomputable section

namespace SSet

variable {W : SSet.{u}} (x : W _⦋0⦌)

omit x in
theorem comp_comp_app_eq {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W)
    {n : SimplexCategoryᵒᵖ} (z : X.obj n) {y : Z.obj n} (h : b.app n (a.app n z) = y) :
    (a ≫ b ≫ c).app n z = c.app n y :=
  h ▸ rfl

/-- The comparison of slices keeps the edge of a vertex. -/
theorem slimCocone_app_vertex (r : (overVertex x) _⦋0⦌) :
    (altSliceOver.ofSlim x ▷ Δ[1] ≫ altSliceOver.cocone x).app _
      (((overVertex x).σ 0 r, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :
        (overVertex x ⊗ Δ[1]) _⦋1⦌) = r.1 := by
  rw [altSliceOver.ofSlim_cocone]
  change W.map _ (W.map _ (W.map _ r.1)) = r.1
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  refine (congrArg (fun f => W.map (Quiver.Hom.op f) r.1) ?_).trans (Functor.map_id_apply W _ r.1)
  ext i : 3
  fin_cases i <;> rfl

end SSet

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The vertex of a semifree algebra. -/
abbrev algebraVertexOf (Z : (semifreeAlgebras k).Obj) : (DGAlgebra k) _⦋0⦌ :=
  (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (nerveEquiv.symm Z)

omit [Algebra ℚ k] in
/-- On semifree algebras the reduced `π₀` is the nerve of a functor. -/
theorem ofNerve_reducedPiZero :
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k ≫
        animatedAlgebras.reducedPiZero k =
      nerveMap (RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k) := by
  refine Eq.trans ?_ (congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k))
    (RanContractible.ofNerve_piZero k))
  rfl

omit [Algebra ℚ k] in
/-- An edge followed by an identification of its end. -/
theorem mk₁_comp_eqToHom_eq {C : Type*} [Category C] {a b b' : C} (f : a ⟶ b) (e : b = b') :
    ComposableArrows.mk₁ (f ≫ eqToHom e) = ComposableArrows.mk₁ f := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

omit [Algebra ℚ k] in
/-- The edge of a map of semifree algebras, in the reduced `π₀`. -/
theorem reducedPiZero_edge {Q Z : (semifreeAlgebras k).Obj} (φ : Q ⟶ Z) :
    (toAnimated k ≫ animatedAlgebras.reducedPiZero k).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ φ)) =
      ComposableArrows.mk₁
        ((CommAlgCat.nilradicalReduction k).map ((RanContractible.semifreePiZero k).map φ)) :=
  (NatTrans.comp_app_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) _ _ _).symm.trans
    ((congrArg (fun f => f.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) ofNerve_reducedPiZero).trans
      (nerveMap_app_mk₁ _ _))

variable (Z : (semifreeAlgebras k).Obj)

omit [Algebra ℚ k] in
theorem sliceTarget_algebraVertexOf :
    (CommAlgCat.nilradicalReduction k).obj ((RanContractible.semifreePiZero k).obj Z) =
      sliceTarget (algebraVertexOf Z) :=
  congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm Z)))
    ofNerve_reducedPiZero.symm

variable {A : CommAlgCat.{u} k} (t : (RanContractible.semifreePiZero k).obj Z ⟶ A)

/-- The map to `A` of the cycles of degree zero on the point given by one of `π₀ Z`. -/
def cycleTarget : zeroCycles ((tensorForms Z.1).obj (op ⦋0⦌)) →ₐ[k] A :=
  (t.hom.comp (RanContractible.cycleClass Z)).comp (zeroCyclesMap (pointValue Z.1))

theorem cycleTarget_boundary (z : zeroCycles ((tensorForms Z.1).obj (op ⦋0⦌)))
    (hz : z ∈ zeroBoundaries ((tensorForms Z.1).obj (op ⦋0⦌))) : cycleTarget Z t z = 0 := by
  obtain ⟨b, hb, e⟩ := hz
  have hmem : zeroCyclesMap (pointValue Z.1) z ∈ zeroBoundaries Z.1 :=
    ⟨(pointValue Z.1).hom.toAlgHom b, (pointValue Z.1).hom.map_mem hb,
      ((pointValue Z.1).hom.map_d b).symm.trans (congrArg (pointValue Z.1).hom.toAlgHom e)⟩
  have h0 : RanContractible.cycleClass Z (zeroCyclesMap (pointValue Z.1) z) = 0 :=
    RingHom.mem_ker.1 ((RanContractible.ker_cycleClass Z).symm ▸ hmem)
  exact (congrArg t.hom h0).trans (map_zero _)

/-- The map of `H₀` on the point to `A` given by one of `π₀ Z`. -/
def classTarget : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (cycleTarget Z t) (cycleTarget_boundary Z t)

omit [Algebra ℚ k] in
/-- The value on the point of a constant is that constant. -/
theorem pointValue_constants (z : zeroCycles Z.1) :
    zeroCyclesMap (pointValue Z.1) (zeroCyclesMap (constants Z.1 (op ⦋0⦌)) z) = z :=
  Subtype.ext ((AlgEquiv.ofBijective _ (bijective_constants_zero Z.1)).symm_apply_apply z.1)

omit [Algebra ℚ k] in
/-- A constant is determined by its value. -/
theorem constants_pointValue (z : zeroCycles ((tensorForms Z.1).obj (op ⦋0⦌))) :
    zeroCyclesMap (constants Z.1 (op ⦋0⦌)) (zeroCyclesMap (pointValue Z.1) z) = z :=
  Subtype.ext ((AlgEquiv.ofBijective _ (bijective_constants_zero Z.1)).apply_symm_apply z.1)

theorem surjective_classTarget (ht : Function.Surjective t.hom) :
    Function.Surjective (classTarget Z t) := fun a => by
  obtain ⟨c, rfl⟩ := ht a
  obtain ⟨z, rfl⟩ := RanContractible.surjective_cycleClass Z c
  exact ⟨toZeroHomology _ (zeroCyclesMap (constants Z.1 (op ⦋0⦌)) z),
    congrArg (fun y => t.hom (RanContractible.cycleClass Z y)) (pointValue_constants Z z)⟩

theorem isNilpotent_of_classTarget_eq_zero (ht : ∀ c, t.hom c = 0 → IsNilpotent c)
    (x : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology) (h : classTarget Z t x = 0) :
    IsNilpotent x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, hn⟩ := ht _ h
  refine ⟨n, ?_⟩
  have hc : RanContractible.cycleClass Z (zeroCyclesMap (pointValue Z.1) (y ^ n)) = 0 :=
    ((congrArg (RanContractible.cycleClass Z) (map_pow _ y n)).trans (map_pow _ _ n)).trans hn
  have hmem : zeroCyclesMap (pointValue Z.1) (y ^ n) ∈ zeroBoundaries Z.1 := by
    rw [← RanContractible.ker_cycleClass]
    exact RingHom.mem_ker.2 hc
  obtain ⟨b, hb, e⟩ := hmem
  refine (map_pow (Ideal.Quotient.mk _) y n).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2
    ⟨(constants Z.1 (op ⦋0⦌)).hom.toAlgHom b, (constants Z.1 (op ⦋0⦌)).hom.map_mem hb, ?_⟩)
  exact ((constants Z.1 (op ⦋0⦌)).hom.map_d b).symm.trans
    ((congrArg (constants Z.1 (op ⦋0⦌)).hom.toAlgHom e).trans
      (congrArg Subtype.val (constants_pointValue Z (y ^ n))))

/-- The reduction of an algebra to an identified target. -/
def reductionTo {B : CommAlgCat.{u} k} (e : (CommAlgCat.nilradicalReduction k).obj B = A) :
    B ⟶ A :=
  (CommAlgCat.toReduction k).app B ≫ eqToHom e

omit [Algebra ℚ k] in
theorem surjective_reductionTo {B : CommAlgCat.{u} k}
    (e : (CommAlgCat.nilradicalReduction k).obj B = A) :
    Function.Surjective (reductionTo e).hom := by
  subst e
  exact fun a => Ideal.Quotient.mk_surjective a

omit [Algebra ℚ k] in
theorem isNilpotent_of_reductionTo_eq_zero {B : CommAlgCat.{u} k}
    (e : (CommAlgCat.nilradicalReduction k).obj B = A) (c : B)
    (h : (reductionTo e).hom c = 0) : IsNilpotent c := by
  subst e
  exact mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)

/-- The reduction of `π₀ Z` to the target of the slice. -/
abbrev targetHom : (RanContractible.semifreePiZero k).obj Z ⟶ sliceTarget (algebraVertexOf Z) :=
  reductionTo (sliceTarget_algebraVertexOf Z)

omit [Algebra ℚ k] in
theorem surjective_targetHom : Function.Surjective (targetHom Z).hom :=
  surjective_reductionTo _

omit [Algebra ℚ k] in
theorem isNilpotent_of_targetHom_eq_zero (c : (RanContractible.semifreePiZero k).obj Z)
    (h : (targetHom Z).hom c = 0) : IsNilpotent c :=
  isNilpotent_of_reductionTo_eq_zero _ c h

variable {Z}

/-- The class on the point of a map of semifree algebras. -/
theorem classTarget_comp {Q : (semifreeAlgebras k).Obj} (φ : Q ⟶ Z) :
    (classTarget Z t).comp ((toZeroHomology _).comp
        (zeroCyclesMap (mapsUnderFormsEquiv Q.1 Z.1 (op ⦋0⦌) (homEquiv' Q Z φ)))) =
      ((RanContractible.semifreePiZero k).map φ ≫ t).hom.comp
        (RanContractible.cycleClass Q) := by
  have hφ : φ = homOfMap (underlyingAlgMap φ) := Subtype.ext (app_eq_tensorFormsHom φ)
  have hg : mapsUnderFormsEquiv Q.1 Z.1 (op ⦋0⦌) (homEquiv' Q Z φ) =
      underlyingAlgMap φ ≫ constants Z.1 (op ⦋0⦌) :=
    (congrArg (fun ψ => mapsUnderFormsEquiv Q.1 Z.1 (op ⦋0⦌) (homEquiv' Q Z ψ)) hφ).trans
      (mapsUnderFormsEquiv_homOfMap _)
  refine AlgHom.ext fun z => ?_
  rw [hg]
  refine (congrArg (fun y => t.hom (RanContractible.cycleClass Z y))
    (pointValue_constants Z (zeroCyclesMap (underlyingAlgMap φ) z))).trans ?_
  exact congrArg t.hom (RanContractible.semifreePiZero_map_cycleClass φ z).symm

/-- The reduction of a vertex given by a map of classes. -/
theorem slicePoint_reductionTo {B : RanContractible.Algebras k} {P A : CommAlgCat.{u} k}
    (m : (RanContractible.resolution k ⋙ RanContractible.semifreePiZero k).obj B ⟶ P)
    (e : (CommAlgCat.nilradicalReduction k).obj P = A) (g : (reducedClasses k).obj B ⟶ A)
    (hg : g = (CommAlgCat.nilradicalReduction k).map m ≫ eqToHom e) :
    (CommAlgCat.toReduction k).app B.obj ≫ (reducedClassesIso k).inv.app B ≫ g =
      (RanContractible.resolutionPiZeroIso k).inv.app B ≫ m ≫ reductionTo e := by
  subst hg e
  refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
  rfl

/-- The point of a vertex of the slice given by a map from a resolution. -/
theorem slicePoint_of_edge (l : (resolutionSlice (algebraVertexOf Z)) _⦋0⦌)
    (φ : (RanContractible.resolution k).obj (sliceAlgebra (algebraVertexOf Z) l) ⟶ Z)
    (h : (altSliceOver.cocone (algebraVertexOf Z)).app _
      (((altSliceOver _).σ 0 ((sliceMap (algebraVertexOf Z)).app _ l),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) : (altSliceOver _ ⊗ Δ[1]) _⦋1⦌) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) :
    slicePoint (algebraVertexOf Z) l =
      ((RanContractible.resolutionPiZeroIso k).inv.app (sliceAlgebra (algebraVertexOf Z) l) ≫
        (RanContractible.semifreePiZero k).map φ ≫ targetHom Z :) := by
  let S := algebraVertexOf Z
  have e : (sliceMap S ▷ Δ[1]).app _ (((resolutionSlice S).σ 0 l,
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) : (resolutionSlice S ⊗ Δ[1]) _⦋1⦌) =
      ((altSliceOver _).σ 0 ((sliceMap S).app _ l),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :=
    Prod.ext (σ_naturality_apply (sliceMap S) (n := 0) 0 l) rfl
  have hl : sliceLeg S l =
      (CommAlgCat.nilradicalReduction k).map ((RanContractible.semifreePiZero k).map φ) ≫
        eqToHom (sliceTarget_algebraVertexOf Z) := by
    apply mk₁_injective
    refine Eq.trans (sliceLeg_edge S l).symm ?_
    refine Eq.trans ?_ (mk₁_comp_eqToHom_eq _ _).symm
    refine (SSet.comp_comp_app_eq (sliceMap S ▷ Δ[1]) (altSliceOver.cocone S)
      (toAnimated k ≫ animatedAlgebras.reducedPiZero k) (n := op ⦋1⦌) _
      ((congrArg ((altSliceOver.cocone S).app _) e).trans h)).trans ?_
    exact reducedPiZero_edge φ
  exact slicePoint_reductionTo _ (sliceTarget_algebraVertexOf Z) _ hl

/-- **The composite to `A` is `a` exactly when the class is that of `a`.** -/
theorem slicePoint_eq_iff {B : RanContractible.Algebras k}
    (φ : (RanContractible.resolution k).obj B ⟶ Z) (a : B.obj ⟶ A) :
    ((RanContractible.resolutionPiZeroIso k).inv.app B ≫
        (RanContractible.semifreePiZero k).map φ ≫ t :) = a ↔
      (classTarget Z t).comp ((toZeroHomology _).comp
        (zeroCyclesMap (mapsUnderFormsEquiv ((RanContractible.resolution k).obj B).1 Z.1
          (op ⦋0⦌) (homEquiv' _ _ φ)))) = a.hom.comp (resolutionPoint B.obj) := by
  rw [classTarget_comp t φ, ← RanContractible.resolutionPiZeroIso_comp_cycleClass B]
  refine ⟨fun h => AlgHom.ext fun z => ?_, fun h => ?_⟩
  · subst h
    exact (congrArg (fun f => ((RanContractible.semifreePiZero k).map φ ≫ t).hom
      (f.hom (RanContractible.cycleClass _ z)))
        ((RanContractible.resolutionPiZeroIso k).hom_inv_id_app B)).symm
  · refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
    obtain ⟨z, rfl⟩ := resolutionPoint_surjective B.obj b
    refine Eq.trans ?_ ((AlgHom.congr_fun h z).trans (congrArg a.hom
      (AlgHom.congr_fun (RanContractible.resolutionPiZeroIso_comp_cycleClass B) z)))
    exact (congrArg (fun y => ((RanContractible.semifreePiZero k).map φ ≫ t).hom
      (((RanContractible.resolutionPiZeroIso k).inv.app B).hom y))
      (AlgHom.congr_fun (RanContractible.resolutionPiZeroIso_comp_cycleClass B) z).symm).trans
      (congrArg (fun f => ((RanContractible.semifreePiZero k).map φ ≫ t).hom
        (f.hom (RanContractible.cycleClass _ z)))
          ((RanContractible.resolutionPiZeroIso k).hom_inv_id_app B))

end ReducedPoints

end
