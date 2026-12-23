import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Values

/-!
# The monoidal structure of the underlying infinity-category

Let `T` be a tensor product and `e` a unit object of a symmetric monoidal infinity-category `C` with
underlying infinity-category `U`.  There are homotopies `(x ⊗ y) ⊗ z ≃ x ⊗ (y ⊗ z)`, `e ⊗ x ≃ x`,
`x ⊗ e ≃ x` and `x ⊗ y ≃ y ⊗ x` with invertible components, and the classes of the components
satisfy the pentagon, the triangle, the hexagon and symmetry in the homotopy category of `U`.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20.

## Main definitions and results

* `ComplementaryLemmas.CoherentMonoidal.associator`, `leftUnitor`, `rightUnitor`, `braiding`: the
  homotopies.
* `ComplementaryLemmas.CoherentMonoidal.pentagon`, `triangle`, `hexagon`, `symmetry`: the laws.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace ComplementaryLemmas.CoherentMonoidal

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
  {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
  {e : (underlyingSSet C) _⦋0⦌} (he : C.IsUnitObject e)

/-- The associativity of the tensor product, as a homotopy. -/
noncomputable def associator : SSet.Homotopy
    ((α_ (underlyingSSet C) (underlyingSSet C) (underlyingSSet C)).inv ≫
      T ▷ underlyingSSet C ≫ T) (underlyingSSet C ◁ T ≫ T) :=
  toHomotopy (assocHomotopy hT) ((ι₀_homotopyOf _).trans (by
    rw [← Category.assoc]
    refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc]
      refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
    · simp)) ((ι₁_homotopyOf _).trans (by
    refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · rw [lift_snd, whiskerLeft_snd]
      refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp))

/-- The left unitality of the tensor product, as a homotopy. -/
noncomputable def leftUnitor :
    SSet.Homotopy (lift (SSet.const e) (𝟙 (underlyingSSet C)) ≫ T) (𝟙 (underlyingSSet C)) :=
  toHomotopy (leftHomotopy hT he) (ι₀_homotopyOf _) (ι₁_homotopyOf _)

/-- The right unitality of the tensor product, as a homotopy. -/
noncomputable def rightUnitor :
    SSet.Homotopy (lift (𝟙 (underlyingSSet C)) (SSet.const e) ≫ T) (𝟙 (underlyingSSet C)) :=
  toHomotopy (rightHomotopy hT he) (ι₀_homotopyOf _) (ι₁_homotopyOf _)

/-- The commutativity of the tensor product, as a homotopy. -/
noncomputable def braiding :
    SSet.Homotopy T ((β_ (underlyingSSet C) (underlyingSSet C)).hom ≫ T) :=
  toHomotopy (braidHomotopy hT)
    ((ι₀_homotopyOf _).trans (by rw [lift_fst_snd, Category.id_comp]))
    ((ι₁_homotopyOf _).trans (congrArg (· ≫ T)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))))

theorem associator_componentwiseInvertible : (associator hT).ComponentwiseInvertible :=
  componentwiseInvertible_toHomotopy _ _ _

theorem leftUnitor_componentwiseInvertible : (leftUnitor hT he).ComponentwiseInvertible :=
  componentwiseInvertible_toHomotopy _ _ _

theorem rightUnitor_componentwiseInvertible : (rightUnitor hT he).ComponentwiseInvertible :=
  componentwiseInvertible_toHomotopy _ _ _

theorem braiding_componentwiseInvertible : (braiding hT).ComponentwiseInvertible :=
  componentwiseInvertible_toHomotopy _ _ _

variable (T) in
/-- The tensor product of two objects. -/
noncomputable abbrev mulObj (x y : (underlyingSSet C) _⦋0⦌) : (underlyingSSet C) _⦋0⦌ :=
  T.app _ ((x, y) : (underlyingSSet C ⊗ underlyingSSet C : SSet.{u}) _⦋0⦌)

variable (T) in
/-- The tensor product of two edges. -/
noncomputable def mulEdge {x x' y y' : (underlyingSSet C) _⦋0⦌} (f : Edge x x') (g : Edge y y') :
    Edge (mulObj T x y) (mulObj T x' y') :=
  (Edge.mk (X := underlyingSSet C ⊗ underlyingSSet C) (x₀ := (x, y)) (x₁ := (x', y'))
    (f.edge, g.edge) (Prod.ext f.src_eq g.src_eq) (Prod.ext f.tgt_eq g.tgt_eq)).map T

/-- The associativity of the tensor product at three objects. -/
noncomputable def assocEdge (x y z : (underlyingSSet C) _⦋0⦌) :
    Edge (mulObj T (mulObj T x y) z) (mulObj T x (mulObj T y z)) :=
  (associator hT).component
    ((x, (y, z)) : (underlyingSSet C ⊗ (underlyingSSet C ⊗ underlyingSSet C) : SSet.{u}) _⦋0⦌)

/-- The left unitality of the tensor product at an object. -/
noncomputable def leftEdge (x : (underlyingSSet C) _⦋0⦌) : Edge (mulObj T e x) x :=
  Edge.mk ((leftUnitor hT he).component x).edge
    (((leftUnitor hT he).component x).src_eq.trans
      (congrArg (fun w => mulObj T w x) (SSet.const_app_vertex e x)))
    ((leftUnitor hT he).component x).tgt_eq

/-- The right unitality of the tensor product at an object. -/
noncomputable def rightEdge (x : (underlyingSSet C) _⦋0⦌) : Edge (mulObj T x e) x :=
  Edge.mk ((rightUnitor hT he).component x).edge
    (((rightUnitor hT he).component x).src_eq.trans
      (congrArg (mulObj T x) (SSet.const_app_vertex e x)))
    ((rightUnitor hT he).component x).tgt_eq

/-- The exchange of the factors at two objects. -/
noncomputable def braidEdge (x y : (underlyingSSet C) _⦋0⦌) : Edge (mulObj T x y) (mulObj T y x) :=
  (braiding hT).component ((x, y) : (underlyingSSet C ⊗ underlyingSSet C : SSet.{u}) _⦋0⦌)

theorem component_assocAt (p q r : K ⟶ underlyingSSet C) (k : K _⦋0⦌) :
    MapEdge.component (assocAt hT p q r) (ι₀_assocAt hT p q r) (ι₁_assocAt hT p q r) k =
      assocEdge hT (p.app _ k) (q.app _ k) (r.app _ k) := by
  refine Edge.ext ((congrArg SSet.yonedaEquiv ?_).trans
    (congrArg Edge.edge (toHomotopy_component _ _ _ _)).symm)
  rw [assocAt, lift_whiskerRight_assoc, const_comp]
  rfl

theorem component_braidAt (p q : K ⟶ underlyingSSet C) (k : K _⦋0⦌) :
    MapEdge.component (braidAt hT p q) (ι₀_braidAt hT p q) (ι₁_braidAt hT p q) k =
      braidEdge hT (p.app _ k) (q.app _ k) := by
  refine Edge.ext ((congrArg SSet.yonedaEquiv ?_).trans
    (congrArg Edge.edge (toHomotopy_component _ _ _ _)).symm)
  rw [braidAt, lift_whiskerRight_assoc, const_comp]
  rfl

theorem component_leftAt_edge (p : K ⟶ underlyingSSet C) (k : K _⦋0⦌) :
    (MapEdge.component (leftAt hT he p) (ι₀_leftAt hT he p) (ι₁_leftAt hT he p) k).edge =
      (leftEdge hT he (p.app _ k)).edge := by
  refine (congrArg SSet.yonedaEquiv ?_).trans
    (congrArg Edge.edge (toHomotopy_component _ _ _ _)).symm
  rw [leftAt, lift_whiskerRight_assoc, const_comp]

theorem component_rightAt_edge (p : K ⟶ underlyingSSet C) (k : K _⦋0⦌) :
    (MapEdge.component (rightAt hT he p) (ι₀_rightAt hT he p) (ι₁_rightAt hT he p) k).edge =
      (rightEdge hT he (p.app _ k)).edge := by
  refine (congrArg SSet.yonedaEquiv ?_).trans
    (congrArg Edge.edge (toHomotopy_component _ _ _ _)).symm
  rw [rightAt, lift_whiskerRight_assoc, const_comp]

/-- The class of a product of two homotopies at a vertex. -/
theorem cls_component_lift {p p' q q' : K ⟶ underlyingSSet C}
    {h h' : K ⊗ Δ[1] ⟶ underlyingSSet C} (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = p')
    (k₀ : ι₀ ≫ h' = q) (k₁ : ι₁ ≫ h' = q') (u₀ : ι₀ ≫ lift h h' ≫ T = lift p q ≫ T)
    (u₁ : ι₁ ≫ lift h h' ≫ T = lift p' q' ≫ T) (k : K _⦋0⦌) {f : Edge (p.app _ k) (p'.app _ k)}
    {g : Edge (q.app _ k) (q'.app _ k)} (hf : MapEdge.component h h₀ h₁ k = f)
    (hg : MapEdge.component h' k₀ k₁ k = g) :
    cls (MapEdge.component (lift h h' ≫ T) u₀ u₁ k) = cls (mulEdge T f g) := by
  subst hf hg
  rfl

/-- **The pentagon**, at four objects. -/
theorem pentagon (a b c d : (underlyingSSet C) _⦋0⦌) :
    cls (mulEdge T (assocEdge hT a b c) (Edge.id d)) ≫ cls (assocEdge hT a (mulObj T b c) d) ≫
        cls (mulEdge T (Edge.id a) (assocEdge hT b c d)) =
      cls (assocEdge hT (mulObj T a b) c d) ≫ cls (assocEdge hT a b (mulObj T c d)) := by
  let U := underlyingSSet C
  let z : (U ⊗ (U ⊗ (U ⊗ U)) : SSet.{u}) _⦋0⦌ := (a, (b, (c, d)))
  let p : U ⊗ (U ⊗ (U ⊗ U)) ⟶ U := fst _ _
  let q : U ⊗ (U ⊗ (U ⊗ U)) ⟶ U := snd _ _ ≫ fst _ _
  let r : U ⊗ (U ⊗ (U ⊗ U)) ⟶ U := snd _ _ ≫ snd _ _ ≫ fst _ _
  let s : U ⊗ (U ⊗ (U ⊗ U)) ⟶ U := snd _ _ ≫ snd _ _ ≫ snd _ _
  have h := congrArg (fun m => valueHom m z) (pentagon_assocAt hT p q r s)
  simp only [valueHom_comp, valueHom_diagramHom] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact (cls_component_lift (ι₀_assocAt hT p q r) (ι₁_assocAt hT p q r) (ι₀_fst_assoc _ _)
        (ι₁_fst_assoc _ _) _ _ z (component_assocAt hT p q r z)
        (MapEdge.component_fst s z _ _)).symm
    · exact congrArg cls (component_assocAt hT p (lift q r ≫ T) s z).symm
    · exact (cls_component_lift (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_assocAt hT q r s)
        (ι₁_assocAt hT q r s) _ _ z (MapEdge.component_fst p z _ _)
        (component_assocAt hT q r s z)).symm
  · exact congrArg₂ (· ≫ ·) (congrArg cls (component_assocAt hT (lift p q ≫ T) r s z))
      (congrArg cls (component_assocAt hT p q (lift r s ≫ T) z))

/-- The law of a triangle of classes only depends on the simplices of the edges. -/
theorem cls_comp_congr {x y z x' y' z' : (underlyingSSet C) _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {k : Edge x z} {f' : Edge x' y'} {g' : Edge y' z'} {k' : Edge x' z'} (hf : f.edge = f'.edge)
    (hg : g.edge = g'.edge) (hk : k.edge = k'.edge) (h : cls f' ≫ cls g' = cls k') :
    cls f ≫ cls g = cls k := by
  obtain rfl : x = x' := f.src_eq.symm.trans ((congrArg _ hf).trans f'.src_eq)
  obtain rfl : y = y' := f.tgt_eq.symm.trans ((congrArg _ hf).trans f'.tgt_eq)
  obtain rfl : z = z' := g.tgt_eq.symm.trans ((congrArg _ hg).trans g'.tgt_eq)
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hk
  exact h

/-- **The triangle**, at two objects. -/
theorem triangle (a b : (underlyingSSet C) _⦋0⦌) :
    cls (assocEdge hT a e b) ≫ cls (mulEdge T (Edge.id a) (leftEdge hT he b)) =
      cls (mulEdge T (rightEdge hT he a) (Edge.id b)) := by
  let U := underlyingSSet C
  let z : (U ⊗ U : SSet.{u}) _⦋0⦌ := (a, b)
  have h := congrArg (fun m => valueHom m z) (triangle_assocAt hT he (fst U U) (snd U U))
  simp only [valueHom_comp, valueHom_diagramHom] at h
  refine cls_comp_congr ?_ ?_ ?_ h
  · rw [component_assocAt]
    exact congrArg (fun w => (assocEdge hT a w b).edge) (SSet.const_app_vertex e z).symm
  · exact congrArg₂ (fun u v => T.app _ ((u, v) : (U ⊗ U : SSet.{u}) _⦋1⦌))
      (congrArg Edge.edge (MapEdge.component_fst (fst U U) z (ι₀_fst_assoc _ _)
        (ι₁_fst_assoc _ _)).symm) (component_leftAt_edge hT he (snd U U) z).symm
  · exact congrArg₂ (fun u v => T.app _ ((u, v) : (U ⊗ U : SSet.{u}) _⦋1⦌))
      (component_rightAt_edge hT he (fst U U) z).symm (congrArg Edge.edge
        (MapEdge.component_fst (snd U U) z (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).symm)

/-- **The hexagon**, at three objects. -/
theorem hexagon (a b c : (underlyingSSet C) _⦋0⦌) :
    cls (assocEdge hT a b c) ≫ cls (braidEdge hT a (mulObj T b c)) ≫ cls (assocEdge hT b c a) =
      cls (mulEdge T (braidEdge hT a b) (Edge.id c)) ≫ cls (assocEdge hT b a c) ≫
        cls (mulEdge T (Edge.id b) (braidEdge hT a c)) := by
  let U := underlyingSSet C
  let z : (U ⊗ (U ⊗ U) : SSet.{u}) _⦋0⦌ := (a, (b, c))
  let p : U ⊗ (U ⊗ U) ⟶ U := fst _ _
  let q : U ⊗ (U ⊗ U) ⟶ U := snd _ _ ≫ fst _ _
  let r : U ⊗ (U ⊗ U) ⟶ U := snd _ _ ≫ snd _ _
  have h := congrArg (fun m => valueHom m z) (hexagon_braidAt hT p q r)
  simp only [valueHom_comp, valueHom_diagramHom] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg₂ (· ≫ ·) (congrArg cls (component_assocAt hT p q r z).symm)
      (congrArg₂ (· ≫ ·) (congrArg cls (component_braidAt hT p (lift q r ≫ T) z).symm)
        (congrArg cls (component_assocAt hT q r p z).symm))
  · refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact cls_component_lift (ι₀_braidAt hT p q) (ι₁_braidAt hT p q) (ι₀_fst_assoc _ _)
        (ι₁_fst_assoc _ _) _ _ z (component_braidAt hT p q z) (MapEdge.component_fst r z _ _)
    · exact congrArg cls (component_assocAt hT q p r z)
    · exact cls_component_lift (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_braidAt hT p r)
        (ι₁_braidAt hT p r) _ _ z (MapEdge.component_fst q z _ _) (component_braidAt hT p r z)

/-- Two exchanges cancel, at two objects. -/
theorem symmetry (a b : (underlyingSSet C) _⦋0⦌) :
    cls (braidEdge hT a b) ≫ cls (braidEdge hT b a) = 𝟙 _ := by
  let U := underlyingSSet C
  let z : (U ⊗ U : SSet.{u}) _⦋0⦌ := (a, b)
  have h := congrArg (fun m => valueHom m z) (symmetry_braidAt hT (fst U U) (snd U U))
  simp only [valueHom_comp, valueHom_diagramHom, valueHom_id] at h
  refine Eq.trans ?_ h
  exact congrArg₂ (· ≫ ·) (congrArg cls (component_braidAt hT (fst U U) (snd U U) z).symm)
    (congrArg cls (component_braidAt hT (snd U U) (fst U U) z).symm)

end ComplementaryLemmas.CoherentMonoidal
