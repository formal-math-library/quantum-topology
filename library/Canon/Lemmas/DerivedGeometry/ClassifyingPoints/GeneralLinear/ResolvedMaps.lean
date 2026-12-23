import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareHomology
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# Maps into resolutions of ordinary algebras

The maps of a semifree algebra into the resolution of an ordinary algebra `C` form a space whose
components are the maps on homology in degree zero and whose spheres of positive dimension fill:
they map by a trivial fibration to the maps into `C`, which form a discrete space.

## Main definitions and results

* `DerivedGeometry.resolvedZeroIso`: homology in degree zero of the resolution, naturally.
* `DerivedGeometry.exists_hom_resolvedObj`, `DerivedGeometry.exists_edge_resolvedObj`,
  `DerivedGeometry.exists_sphere_filling_resolvedObj`: the mapping spaces.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet
open CommDGAlgCat (zeroCycles zeroBoundaries zeroCyclesMap zeroHomologyMap)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The value at a vertex of a constant. -/
theorem constants_map_pointValue (S : CommDGAlgCat.{u} k) {d : SimplexCategoryᵒᵖ}
    (θ : d ⟶ op ⦋0⦌) : constants S d ≫ (tensorForms S).map θ ≫ pointValue S = 𝟙 S := by
  rw [← Category.assoc, constants_map, constants_comp_pointValue]

/-- An algebra in degree zero with polynomial forms has nothing in positive degrees. -/
theorem eq_zero_of_mem_deg_pos {C : Type u} [CommRing C] [Algebra k C] {d : SimplexCategoryᵒᵖ}
    {n : ℤ} (hn : 0 < n) {x : ((tensorForms (CommDGAlgCat.ofAlgebra k C)).obj d).obj.carrier}
    (hx : x ∈ ((tensorForms (CommDGAlgCat.ofAlgebra k C)).obj d).obj.deg n) : x = 0 := by
  change x ∈ CommDGAlgCat.tensorDeg (CommDGAlgCat.ofAlgebra k C) ((polynomialForms k).obj d) n at hx
  induction hx using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
  | smul c x _ hx => exact (congrArg (c • ·) hx).trans (smul_zero c)
  | mem x hx =>
    obtain ⟨i, j, a, w, hij, ha, hw, rfl⟩ := hx
    by_cases hi : i = 0
    · obtain rfl : w = 0 := (Submodule.mem_bot k).1 ((PolynomialForm.deg_of_pos (k := k)
        (m := d.unop.len) (show 0 < j by omega)).le hw)
      rw [CommDGAlgCat.tm, GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]
      rfl
    · obtain rfl : a = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi ha
      rw [CommDGAlgCat.tm, GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]
      rfl

variable [Algebra ℚ k]

/-- A cycle with forms over an algebra in degree zero is the constant of its value at a vertex. -/
theorem zeroCycles_eq_constants {C : Type u} [CommRing C] [Algebra k C] {d : SimplexCategoryᵒᵖ}
    (θ : d ⟶ op ⦋0⦌) (z : zeroCycles ((tensorForms (CommDGAlgCat.ofAlgebra k C)).obj d)) :
    z = zeroCyclesMap (((tensorForms (CommDGAlgCat.ofAlgebra k C)).map θ ≫
      pointValue (CommDGAlgCat.ofAlgebra k C)) ≫ constants (CommDGAlgCat.ofAlgebra k C) d) z := by
  let B := CommDGAlgCat.ofAlgebra k C
  obtain ⟨c, y, hy, hyz⟩ := exists_constant_sub_mem_zeroBoundaries B d z
  obtain rfl : y = 0 := eq_zero_of_mem_deg_pos zero_lt_one hy
  have hz : z = zeroCyclesMap (constants B d) c :=
    sub_eq_zero.1 (Subtype.ext (hyz.symm.trans (map_zero _)))
  have hv := constants_map_pointValue B θ
  subst hz
  refine Subtype.ext ?_
  exact (congrArg (fun f : B ⟶ (tensorForms B).obj d => f.hom.toAlgHom c.1)
    (show constants B d ≫ ((tensorForms B).map θ ≫ pointValue B) ≫ constants B d = constants B d
      by rw [← Category.assoc, hv, Category.id_comp])).symm

/-- Maps out of a connective algebra into an algebra in degree zero with forms are constant. -/
theorem hom_eq_constants {C : Type u} [CommRing C] [Algebra k C] {P : CommDGAlgCat.{u} k}
    (hP : ∀ m < 0, P.obj.deg m = ⊥) {d : SimplexCategoryᵒᵖ} (θ : d ⟶ op ⦋0⦌)
    (f : P ⟶ (tensorForms (CommDGAlgCat.ofAlgebra k C)).obj d) :
    f = f ≫ ((tensorForms (CommDGAlgCat.ofAlgebra k C)).map θ ≫
      pointValue (CommDGAlgCat.ofAlgebra k C)) ≫ constants (CommDGAlgCat.ofAlgebra k C) d := by
  let g := ((tensorForms (CommDGAlgCat.ofAlgebra k C)).map θ ≫
    pointValue (CommDGAlgCat.ofAlgebra k C)) ≫ constants (CommDGAlgCat.ofAlgebra k C) d
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  show f.hom.toAlgHom x = g.hom.toAlgHom (f.hom.toAlgHom x)
  induction x using DirectSum.Decomposition.inductionOn P.obj.deg with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
  | @homogeneous i a =>
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [show (a : P.obj.carrier) = 0 from (Submodule.mem_bot k).1 (hP i hi ▸ a.2), map_zero,
        map_zero]
    · exact congrArg Subtype.val (zeroCycles_eq_constants θ
        (zeroCyclesMap f ⟨a.1, a.2, (Submodule.mem_bot k).1
          (hP (0 - 1) (by norm_num) ▸ P.obj.d_mem a.2)⟩))
    · rw [eq_zero_of_mem_deg_pos hi (f.hom.map_mem a.2), map_zero]

section Resolved

variable (C : CommAlgCat.{u} k)

/-- The map from the resolution with forms on a point to the algebra. -/
def resolvedPointProj : (tensorForms (resolvedObj k C).1).obj (op ⦋0⦌) ⟶
    (degreeZeroAlgebras k).obj C :=
  pointValue _ ≫ resolutionProj _

/-- Homology in degree zero of the resolution, evaluated in the algebra. -/
def resolvedZeroClass : (semifreeZeroHomology k).obj (resolvedObj k C) ⟶ C :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ (zeroBoundaries _)
    ((zeroCycles ((degreeZeroAlgebras k).obj C)).val.comp (zeroCyclesMap (resolvedPointProj C)))
    fun a ha => by
      obtain ⟨y, hy, e⟩ := CommDGAlgCat.zeroCyclesMap_mem_zeroBoundaries (resolvedPointProj C) ha
      obtain rfl : y = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg one_ne_zero hy
      exact e.symm.trans (map_zero _))

/-- Its value at a class. -/
theorem resolvedZeroClass_apply
    (z : zeroCycles ((tensorForms (resolvedObj k C).1).obj (op ⦋0⦌))) :
    (resolvedZeroClass C).hom (CommDGAlgCat.toZeroHomology _ z) = (resolvedPointProj C).hom.toAlgHom z.1 :=
  rfl

/-- It is bijective. -/
theorem bijective_resolvedZeroClass : Function.Bijective (resolvedZeroClass C).hom := by
  let Q := (resolvedObj k C).1
  have hQ : ∀ i : ℤ, i < 0 → ∀ x ∈ Q.obj.deg i, x = 0 := fun i hi x hx =>
    (Submodule.mem_bot k).1 ((resolvedObj k C).2.deg_eq_bot i hi ▸ hx)
  refine ⟨(injective_iff_map_eq_zero (resolvedZeroClass C).hom).2 fun q hq => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    let v := zeroCyclesMap (pointValue Q) z
    obtain ⟨b, -, hdb⟩ := resolutionProj_exists_primitive ((degreeZeroAlgebras k).obj C) v.1 hq v.2.2
    refine Ideal.Quotient.eq_zero_iff_mem.2
      ⟨(constants Q (op ⦋0⦌)).hom.toAlgHom (DirectSum.decompose Q.obj.deg b 1 : Q.obj.carrier),
        (constants Q (op ⦋0⦌)).hom.map_mem (SetLike.coe_mem _), ?_⟩
    rw [← (constants Q (op ⦋0⦌)).hom.map_d, CommDGAlgCat.d_decompose]
    rw [hdb, sub_self, DirectSum.decompose_of_mem_same _ v.2.1]
    exact congrArg (fun f : (tensorForms Q).obj (op ⦋0⦌) ⟶ _ => f.hom.toAlgHom z.1)
      (pointValue_comp_constants Q)
  · obtain ⟨x, hx⟩ := surjective_resolutionProj ((degreeZeroAlgebras k).obj C)
      (fun m hm a ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha) c
    let x₀ : Q.obj.carrier := DirectSum.decompose Q.obj.deg x 0
    have hx₀ : (resolutionProj _).hom.toAlgHom x₀ = c :=
      (CommDGAlgCat.map_decompose (resolutionProj ((degreeZeroAlgebras k).obj C)) x 0).trans
        ((congrArg (fun a => ((DirectSum.decompose _ a) 0).1) hx).trans
          (DirectSum.decompose_of_mem_same _ (CommDGAlgCat.mem_degreeZeroDeg_zero c)))
    refine ⟨CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (constants Q (op ⦋0⦌)) ⟨x₀, SetLike.coe_mem _,
      hQ _ (by norm_num) _ (Q.obj.d_mem (SetLike.coe_mem _))⟩), ?_⟩
    refine (resolvedZeroClass_apply C _).trans (Eq.trans ?_ hx₀)
    refine congrArg (resolutionProj _).hom.toAlgHom ?_
    exact (bijective_constants_zero Q).1 (congrArg
      (fun f : (tensorForms Q).obj (op ⦋0⦌) ⟶ _ =>
        f.hom.toAlgHom ((constants Q (op ⦋0⦌)).hom.toAlgHom x₀)) (pointValue_comp_constants Q))

instance isIso_resolvedZeroClass : IsIso (resolvedZeroClass C) :=
  ⟨⟨CommAlgCat.ofHom
      (AlgEquiv.ofBijective (resolvedZeroClass C).hom (bijective_resolvedZeroClass C)).symm.toAlgHom,
    CommAlgCat.hom_ext (AlgHom.ext fun x =>
      (AlgEquiv.ofBijective (resolvedZeroClass C).hom (bijective_resolvedZeroClass C)).symm_apply_apply x),
    CommAlgCat.hom_ext (AlgHom.ext fun x =>
      (AlgEquiv.ofBijective (resolvedZeroClass C).hom (bijective_resolvedZeroClass C)).apply_symm_apply x)⟩⟩

variable (k) in
/-- Homology in degree zero of the resolutions is the algebra, naturally. -/
def resolvedZeroIso : resolvedSemifree k ⋙ semifreeZeroHomology k ≅ 𝟭 (CommAlgCat.{u} k) :=
  NatIso.ofComponents (fun C => @asIso _ _ _ _ (resolvedZeroClass C) (isIso_resolvedZeroClass C)) fun {C D} f => by
    refine CommAlgCat.hom_ext (CommDGAlgCat.zeroHomology_hom_ext fun z => ?_)
    let r := resolutionMap ((degreeZeroAlgebras k).map f)
    have e₁ : (tensorFormsHom r).app (op ⦋0⦌) ≫ pointValue _ =
        pointValue (resolvedObj k C).1 ≫ r := by
      have := isIso_of_bijective_toAlgHom _ (bijective_constants_zero (resolvedObj k D).1)
      refine (cancel_mono (constants (resolvedObj k D).1 (op ⦋0⦌))).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointValue_comp_constants _)).trans ?_)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg (pointValue _ ≫ ·) (constants_tensorFormsHom r (op ⦋0⦌)))
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pointValue_comp_constants _)).trans (Category.id_comp _))).symm
    show (resolvedPointProj D).hom.toAlgHom
        (((tensorFormsHom r).app (op ⦋0⦌)).hom.toAlgHom z.1) =
      f.hom ((resolvedPointProj C).hom.toAlgHom z.1)
    exact congrArg
      (fun g : (tensorForms (resolvedObj k C).1).obj (op ⦋0⦌) ⟶ (degreeZeroAlgebras k).obj D =>
        g.hom.toAlgHom z.1)
      ((reassoc_of% e₁) (resolutionProj ((degreeZeroAlgebras k).obj D)) |>.trans
        ((congrArg (pointValue _ ≫ ·) (resolutionMap_proj ((degreeZeroAlgebras k).map f))).trans
          (Category.assoc _ _ _).symm))

variable {C} (X : (semifreeAlgebras k).Obj)

/-- The map to `C` of a map with forms on a point into the resolution. -/
abbrev pointToAlgebra (f : X.1 ⟶ (tensorForms (resolvedObj k C).1).obj (op ⦋0⦌)) :
    X.1 ⟶ (degreeZeroAlgebras k).obj C :=
  f ≫ resolvedPointProj C

/-- The class of a vertex determines its map to `C`. -/
theorem resolvedZeroClass_map (φ : (sHom X (resolvedObj k C)) _⦋0⦌) (z : zeroCycles X.1) :
    (resolvedZeroClass C).hom (((semifreeZeroHomology k).map ((homEquiv' _ _).symm φ)).hom
        (CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (constants X.1 (op ⦋0⦌)) z))) =
      (pointToAlgebra X (mapsUnderFormsEquiv X.1 _ (op ⦋0⦌) φ)).hom.toAlgHom z.1 := by
  rw [semifreeZeroHomology_map_vertex]
  rfl

omit [Algebra ℚ k] in
/-- Maps into an algebra in degree zero are known on cycles of degree zero. -/
theorem hom_degreeZero_ext {u v : X.1 ⟶ (degreeZeroAlgebras k).obj C}
    (h : ∀ z : zeroCycles X.1, u.hom.toAlgHom z.1 = v.hom.toAlgHom z.1) : u = v := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  induction x using DirectSum.Decomposition.inductionOn X.1.obj.deg with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | @homogeneous i a =>
    by_cases hi : i = 0
    · subst hi
      exact h ⟨a.1, a.2, (Submodule.mem_bot k).1
        (X.2.deg_eq_bot (0 - 1) (by norm_num) ▸ X.1.obj.d_mem a.2)⟩
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi (u.hom.map_mem a.2),
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi (v.hom.map_mem a.2)]

/-- Maps into the algebra are those with forms on a point. -/
theorem comp_proj_eq_constants (f : X.1 ⟶ (tensorForms (resolvedObj k C).1).obj (op ⦋0⦌)) :
    f ≫ (tensorFormsHom (resolutionProj ((degreeZeroAlgebras k).obj C))).app (op ⦋0⦌) =
      pointToAlgebra X f ≫ constants _ (op ⦋0⦌) := by
  have h := congrArg (pointValue (resolvedObj k C).1 ≫ ·)
    (constants_tensorFormsHom (resolutionProj ((degreeZeroAlgebras k).obj C)) (op ⦋0⦌))
  simp only at h
  rw [← Category.assoc, pointValue_comp_constants, Category.id_comp] at h
  rw [h]
  simp only [pointToAlgebra, resolvedPointProj, Category.assoc]

/-- **Every map on homology in degree zero is that of a map into the resolution.** -/
theorem exists_hom_resolvedObj
    (g : (semifreeZeroHomology k).obj X ⟶ (semifreeZeroHomology k).obj (resolvedObj k C)) :
    ∃ f : X ⟶ resolvedObj k C, (semifreeZeroHomology k).map f = g := by
  have hX : ∀ i : ℤ, i < 0 → ∀ x ∈ X.1.obj.deg i, x = 0 := fun i hi x hx =>
    (Submodule.mem_bot k).1 (X.2.deg_eq_bot i hi ▸ hx)
  let κ : X.1.zeroHomology →ₐ[k] C := (resolvedZeroClass C).hom.comp
    (g.hom.comp (zeroHomologyMap (constants X.1 (op ⦋0⦌))))
  let u : X.1 ⟶ (degreeZeroAlgebras k).obj C :=
    CommDGAlgCat.toHomologyAlgebra hX ≫ CommDGAlgCat.ofAlgebraMap κ
  obtain ⟨h, hh⟩ := exists_vertex_lift (resolutionProj ((degreeZeroAlgebras k).obj C))
    (surjective_resolutionProj _ fun m hm a ha =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha)
    (resolutionProj_exists_primitive _) X.2 (u ≫ constants _ (op ⦋0⦌))
  have hu : pointToAlgebra X h = u := by
    have := isIso_of_bijective_toAlgHom _
      (bijective_constants_zero ((degreeZeroAlgebras k).obj C))
    exact (cancel_mono (constants _ (op ⦋0⦌))).1 ((comp_proj_eq_constants X h).symm.trans hh)
  let φ := (mapsUnderFormsEquiv X.1 (resolvedObj k C).1 (op ⦋0⦌)).symm h
  refine ⟨(homEquiv' _ _).symm φ, CommAlgCat.hom_ext (CommDGAlgCat.zeroHomology_hom_ext fun w => ?_)⟩
  obtain ⟨v, rfl⟩ : ∃ v : zeroCycles X.1, zeroCyclesMap (constants X.1 (op ⦋0⦌)) v = w :=
    ⟨zeroCyclesMap (pointValue X.1) w, Subtype.ext (congrArg
      (fun f : (tensorForms X.1).obj (op ⦋0⦌) ⟶ _ => f.hom.toAlgHom w.1)
      (pointValue_comp_constants X.1))⟩
  refine (bijective_resolvedZeroClass C).1 ((resolvedZeroClass_map X φ v).trans ?_)
  rw [Equiv.apply_symm_apply, hu]
  exact congrArg (fun q => κ (CommDGAlgCat.toZeroHomology X.1 q)) (CommDGAlgCat.zeroPartHom_cycle hX v)

/-- **Two maps into the resolution with one map on homology in degree zero are joined by an
edge.** -/
theorem exists_edge_resolvedObj (f f' : X ⟶ resolvedObj k C)
    (e : (semifreeZeroHomology k).map f = (semifreeZeroHomology k).map f') :
    ∃ ε : (sHom X (resolvedObj k C)) _⦋1⦌,
      (sHom X (resolvedObj k C)).δ 1 ε = homEquiv' X _ f ∧
        (sHom X (resolvedObj k C)).δ 0 ε = homEquiv' X _ f' := by
  let Q := (resolvedObj k C).1
  let B := (degreeZeroAlgebras k).obj C
  let g : Fin 2 → (X.1 ⟶ (tensorForms Q).obj (op ⦋0⦌)) := fun j =>
    mapsUnderFormsEquiv X.1 Q (op ⦋0⦌) (if j = 0 then homEquiv' X _ f' else homEquiv' X _ f)
  have hg : ∀ j, pointToAlgebra X (g j) = pointToAlgebra X (g 1) := fun j => by
    refine hom_degreeZero_ext X fun z => ?_
    refine ((resolvedZeroClass_map X _ z).symm.trans ?_).trans (resolvedZeroClass_map X _ z)
    refine congrArg (fun m : (semifreeZeroHomology k).obj X ⟶
        (semifreeZeroHomology k).obj (resolvedObj k C) => (resolvedZeroClass C).hom
      (CommAlgCat.Hom.hom m (CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (constants X.1 (op ⦋0⦌)) z)))) ?_
    fin_cases j <;> simp [e]
  obtain ⟨h, -, hh⟩ := exists_sphere_lift (resolutionProj B)
    (surjective_resolutionProj _ fun m hm a ha =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha)
    (resolutionProj_exists_primitive _) X.2 (n := 0)
    (pointToAlgebra X (g 1) ≫ constants B (op ⦋1⦌)) g (fun _ _ _ => trivial)
    (fun j => by
      refine (comp_proj_eq_constants X (g j)).trans ?_
      rw [hg j]
      exact ((congrArg (pointToAlgebra X (g 1) ≫ ·) (constants_map _)).symm.trans
        (Category.assoc _ _ _).symm))
  refine ⟨(mapsUnderFormsEquiv X.1 Q (op ⦋1⦌)).symm h, ?_, ?_⟩ <;>
  · apply (mapsUnderFormsEquiv X.1 Q (op ⦋0⦌)).injective
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact (hh _).trans (by simp [g, Q])

/-- A simplex of maps into the resolution goes to the constant of any of its vertices in the maps
into the algebra. -/
theorem postcomp_eq_constants {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms X.1 (resolvedObj k C).1 : SSet.{u}).obj d) (θ : d ⟶ op ⦋0⦌) :
    mapsUnderFormsEquiv X.1 ((degreeZeroAlgebras k).obj C) d
        ((mapsPostcomp X.1 (resolutionProj ((degreeZeroAlgebras k).obj C))).app d φ) =
      pointToAlgebra X (mapsUnderFormsEquiv X.1 (resolvedObj k C).1 (op ⦋0⦌)
          ((mapsUnderForms X.1 (resolvedObj k C).1 : SSet.{u}).map θ φ)) ≫
        constants ((degreeZeroAlgebras k).obj C) d := by
  rw [mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_map]
  refine (hom_eq_constants X.2.deg_eq_bot θ _).trans ?_
  have h := comp_proj_eq_constants X
    (mapsUnderFormsEquiv X.1 (resolvedObj k C).1 d φ ≫ (tensorForms _).map θ)
  rw [Category.assoc, (tensorFormsHom _).naturality] at h
  refine Eq.trans ?_ (congrArg (fun q => (q ≫ pointValue _) ≫ constants _ d) h) |>.trans ?_
  · simp only [Category.assoc]
    rfl
  · refine congrArg (· ≫ constants _ d) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (constants_comp_pointValue _)).trans (Category.comp_id _))

/-- **The spheres of positive dimension fill.** -/
theorem exists_sphere_filling_resolvedObj (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ sHom X (resolvedObj k C)) :
    ∃ σ : Δ[n + 2] ⟶ sHom X (resolvedObj k C), ∂Δ[n + 2].ι ≫ σ = β := by
  let Q := (resolvedObj k C).1
  let B := (degreeZeroAlgebras k).obj C
  let p := mapsPostcomp X.1 (resolutionProj B)
  -- the values at the vertices agree
  let vert : Fin (n + 3) → (∂Δ[n + 2] : SSet.{u}) _⦋0⦌ := fun i =>
    ⟨stdSimplex.obj₀Equiv.symm i, fun h => by
      have := Fintype.card_le_of_surjective _ h
      simp at this⟩
  let val : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌ → (X.1 ⟶ B) := fun v =>
    pointToAlgebra X (mapsUnderFormsEquiv X.1 Q (op ⦋0⦌) (β.app _ v))
  have hconst : ∀ (d : SimplexCategoryᵒᵖ) (θ : d ⟶ op ⦋0⦌) (x : (∂Δ[n + 2] : SSet.{u}).obj d),
      mapsUnderFormsEquiv X.1 B d (p.app d (β.app d x)) =
        val ((∂Δ[n + 2] : SSet.{u}).map θ x) ≫ constants B d := fun d θ x => by
    refine (postcomp_eq_constants X (β.app d x) θ).trans ?_
    exact congrArg (fun φ => pointToAlgebra X (mapsUnderFormsEquiv X.1 Q (op ⦋0⦌) φ) ≫ constants B d)
      (NatTrans.naturality_apply β θ x).symm
  have hval : ∀ v, val v = val (vert 0) := fun v => by
    let i : Fin (n + 3) := stdSimplex.asOrderHom v.1 0
    let s : (Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
      stdSimplex.objMk ⟨![0, i], fun a b h => by
        fin_cases a <;> fin_cases b <;> simp_all⟩
    have hs : s ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := fun h => by
      have := Fintype.card_le_of_surjective _ h
      simp at this
    have hi : ∀ (j : Fin 2) (w : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌),
        stdSimplex.asOrderHom w.1 0 = ![0, i] j →
        (∂Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ⟨s, hs⟩ = w := fun j w hw => by
      refine Subtype.ext (stdSimplex.objEquiv.injective ?_)
      ext a
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg Fin.val hw.symm
    have h1 := hconst (op ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ⟨s, hs⟩
    rw [hconst (op ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ⟨s, hs⟩, hi 0 (vert 0) rfl,
      hi 1 v rfl] at h1
    have hv := constants_map_pointValue B (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    have h2 := congrArg (fun q => q ≫ (tensorForms B).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫
      pointValue B) h1
    simpa [hv] using h2.symm
  let t : Δ[n + 2] ⟶ (mapsUnderForms X.1 B : SSet.{u}) := SSet.yonedaEquiv.symm
    ((mapsUnderFormsEquiv X.1 B _).symm (val (vert 0) ≫ constants B (op ⦋n + 2⦌)))
  have sq : CommSq β ∂Δ[n + 2].ι p t := ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _
    fun x => by
      apply (mapsUnderFormsEquiv X.1 B d).injective
      refine (hconst d (SimplexCategory.const ⦋0⦌ d.unop 0).op x).trans ?_
      rw [hval]
      show _ = mapsUnderFormsEquiv X.1 B d ((mapsUnderForms X.1 B : SSet.{u}).map
        (stdSimplex.objEquiv x.1).op _)
      rw [mapsUnderFormsEquiv_map, Equiv.apply_symm_apply]
      exact (congrArg (val (vert 0) ≫ ·) (constants_map _)).symm.trans (Category.assoc _ _ _).symm⟩
  have := hasLiftingProperty_mapsPostcomp (resolutionProj B)
    (surjective_resolutionProj _ fun m hm a ha =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha)
    (resolutionProj_exists_primitive _) X.2 (n + 2)
  obtain ⟨⟨l⟩⟩ := this.sq_hasLift sq
  exact ⟨l.l, l.fac_left⟩

end Resolved

end DerivedGeometry

end
