import Canon.Lemmas.DerivedGeometry.HomotopyGroups.PointedSimplices
import Canon.Lemmas.FurtherNotions.AffineLine.Subtraction

/-!
# The homotopy groups of an animated algebra are those of its space

The space `X` of an animated algebra at one variable has a base point in the component of `0`.  A
simplex of `X` with boundary at the base point gives a sphere, which is the simplex on the first
face and constant on the other faces.  This is an isomorphism from the homotopy groups of `X` at
the base point to the homotopy groups of the animated algebra.

## Main results

* `SSet.PtSimplex.sphereMap`: the sphere of a pointed simplex.
* `DerivedGeometry.animatedAlgebras.exists_pi_addEquiv_homotopyGroup`: the isomorphism, with the
  action of `π₀` by multiplication.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped Topology

noncomputable section

namespace SSet

variable {X : SSet.{u}} {n : ℕ} {z : X _⦋0⦌}

/-- A simplex of the first face in the first horn lies on the boundary of the face. -/
theorem mem_boundary_of_δ_zero_mem_horn {m : SimplexCategoryᵒᵖ} {x : (Δ[n] : SSet.{u}).obj m}
    (h : (stdSimplex.δ (0 : Fin (n + 2))).app m x ∈
      (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m) :
    x ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m := fun hx =>
  h (Set.eq_univ_iff_forall.2 fun j => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact Or.inr rfl
    · obtain ⟨i, hi⟩ := hx j
      exact Or.inl ⟨i, (asOrderHom_δ_zero x i).trans (congrArg Fin.succ hi)⟩)

namespace PtSimplex

/-- A pointed simplex is constant on the first horn of the next simplex. -/
theorem const_eq_map (f : X.PtSimplex n z) (d : SimplexCategoryᵒᵖ) (b : (∂Δ[n] : SSet.{u}).obj d)
    (t : (Δ[0] : SSet.{u}).obj d) :
    (const z : (Λ[n + 1, 0] : SSet.{u}) ⊗ Δ[0] ⟶ X).app d (⟨_, δ_zero_mem_horn b⟩, t) =
      (fst _ _ ≫ f.map : Δ[n] ⊗ Δ[0] ⟶ X).app d (b.1, t) :=
  (f.map_eq_of_mem b.1 b.2).symm

/-- The sphere that is a given pointed simplex on the first face and constant on the others. -/
def sphereMap (f : X.PtSimplex n z) : (∂Δ[n + 1] : SSet.{u}) ⟶ X :=
  lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
    glueFirstFace (const z) (fst _ _ ≫ f.map) f.const_eq_map

/-- The sphere of a pointed simplex on the first horn. -/
theorem sphereMap_horn (f : X.PtSimplex n z) {d : SimplexCategoryᵒᵖ}
    (x : (∂Δ[n + 1] : SSet.{u}).obj d)
    (hx : x.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d) :
    f.sphereMap.app d x = (const z : (∂Δ[n + 1] : SSet.{u}) ⟶ X).app d x :=
  glueFirstFace_horn (const z) (fst _ _ ≫ f.map) f.const_eq_map x hx _

/-- The sphere of a pointed simplex off the first horn. -/
theorem sphereMap_face (f : X.PtSimplex n z) {d : SimplexCategoryᵒᵖ}
    (x : (∂Δ[n + 1] : SSet.{u}).obj d)
    (hx : x.1 ∉ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d) :
    f.sphereMap.app d x =
      f.map.app d ((SSet.stdSimplex.{u}.map (SimplexCategory.σ 0)).app d x.1) :=
  glueFirstFace_face (const z) (fst _ _ ≫ f.map) f.const_eq_map x hx _

/-- The sphere of a pointed simplex on the first face. -/
theorem ι_sphereMap (f : X.PtSimplex n z) : boundary.ι 0 ≫ f.sphereMap = f.map := by
  ext d x
  by_cases hx : (stdSimplex.δ (0 : Fin (n + 2))).app d x ∈
      (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
  · exact (f.sphereMap_horn _ hx).trans
      (f.map_eq_of_mem x (mem_boundary_of_δ_zero_mem_horn hx)).symm
  · refine (f.sphereMap_face _ hx).trans (congrArg (f.map.app d) ?_)
    refine stdSimplex.ext _ _ fun i => ?_
    exact (asOrderHom_σ_zero _ i).trans
      ((congrArg (Fin.predAbove 0) (asOrderHom_δ_zero x i)).trans Fin.predAbove_zero_succ)

/-- A simplex of a face other than the first lies in the first horn. -/
theorem ι_succ_mem_horn (j : Fin (n + 1)) {d : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj d) :
    ((boundary.ι j.succ).app d x).1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d :=
  fun h => by
    rcases Set.eq_univ_iff_forall.1 h j.succ with ⟨i, hi⟩ | h0
    · exact Fin.succAbove_ne j.succ _ hi
    · exact Fin.succ_ne_zero j h0

/-- A sphere that is constant on all faces but the first is the sphere of its first face. -/
theorem eq_sphereMap (f : X.PtSimplex n z) {p : (∂Δ[n + 1] : SSet.{u}) ⟶ X}
    (h₀ : boundary.ι 0 ≫ p = f.map) (h : ∀ j : Fin (n + 1), boundary.ι j.succ ≫ p = const z) :
    p = f.sphereMap := by
  refine boundary.hom_ext fun j => ?_
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [h₀, ι_sphereMap]
  · rw [h j]
    ext d x
    exact (f.sphereMap_horn _ (ι_succ_mem_horn j x)).symm

/-- The sphere of a pointed simplex is constant on all faces but the first. -/
theorem ι_succ_sphereMap (f : X.PtSimplex n z) (j : Fin (n + 1)) :
    boundary.ι j.succ ≫ f.sphereMap = const z := by
  ext d x
  exact f.sphereMap_horn _ (ι_succ_mem_horn j x)

/-- Homotopic pointed simplices have homotopic spheres. -/
theorem nonempty_homotopy_sphereMap {f g : X.PtSimplex n z} (H : f.Homotopy g) :
    Nonempty (SSet.Homotopy f.sphereMap g.sphereMap) := by
  have hG : ∀ (d : SimplexCategoryᵒᵖ) (b : (∂Δ[n] : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      (SSet.const z : (Λ[n + 1, 0] : SSet.{u}) ⊗ Δ[1] ⟶ X).app d (⟨_, SSet.δ_zero_mem_horn b⟩, t) =
        H.h.app d (b.1, t) := fun d b t => (congrArg (fun φ => φ.app d (b, t)) H.rel).symm
  refine ⟨{ h := SSet.glueFirstFace (SSet.const z) H.h hG, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · ext d x
    by_cases hx : x.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
    · exact (SSet.glueFirstFace_horn _ _ hG x hx _).trans (f.sphereMap_horn x hx).symm
    · exact ((SSet.glueFirstFace_face _ _ hG x hx _).trans (congrArg (fun φ => φ.app d
        ((SSet.stdSimplex.{u}.map (SimplexCategory.σ 0)).app d x.1)) H.h₀)).trans
          (f.sphereMap_face x hx).symm
  · ext d x
    by_cases hx : x.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
    · exact (SSet.glueFirstFace_horn _ _ hG x hx _).trans (g.sphereMap_horn x hx).symm
    · exact ((SSet.glueFirstFace_face _ _ hG x hx _).trans (congrArg (fun φ => φ.app d
        ((SSet.stdSimplex.{u}.map (SimplexCategory.σ 0)).app d x.1)) H.h₁)).trans
          (g.sphereMap_face x hx).symm
  · ext d ⟨⟨_, hx⟩, _⟩
    exact hx.elim

end PtSimplex

end SSet

namespace DerivedGeometry.animatedAlgebras

open FurtherNotions SSet SSet.PtSimplex SSet.KanHomotopy InfinityCat Published3

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ} {σ : (animatedAlgebras k).obj m}
  {i : Fin (m.unop.len + 1)} {n : ℕ} {z : (lineValue σ i) _⦋0⦌}

instance : KanComplex (lineValue σ i) :=
  (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).property

/-- The class of a constant map at a vertex of the component of `0` is `0`. -/
theorem classElement_const (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) (K : SSet.{u}) :
    classElement σ i (const z : K ⟶ _) = 0 :=
  (congrArg (constantClass K) hz).trans
    (map_zero ((invariantAlgebraHom isProductInvariant_componentsFunctor
      (isProductInvariant_homotopyClassesFunctor K) (constantClasses K) σ).app i).hom)

/-- Homotopic maps have one class. -/
theorem classElement_eq {K : SSet.{u}} {g g' : K ⟶ lineValue σ i} (H : SSet.Homotopy g g') :
    classElement σ i g = classElement σ i g' :=
  classOf_eq_of_homotopy K H

/-- The class of the sphere of a pointed simplex. -/
def sphereOf (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) (f : (lineValue σ i).PtSimplex n z) :
    homotopyGroup n σ i :=
  ⟨classElement σ i f.sphereMap, RingHom.mem_ker.2 <|
    (evaluateClass_classOf (basePoint.{u} n) f.sphereMap).trans <|
      (congrArg π₀.mk ((f.sphereMap_horn (basePoint.{u} n) fun h => by
        rcases Set.eq_univ_iff_forall.1 h (Fin.last (n + 1)) with ⟨j, hj⟩ | h
        · exact Fin.last_pos.ne hj
        · exact Fin.last_pos.ne' h).trans (SSet.const_app_vertex z _))).trans hz⟩

/-- Pointed simplices whose spheres have one class are homotopic relative to the boundary. -/
theorem homotopyClass_eq_of_sphereOf_eq (hz : π₀.mk z = (0 : (piZeroChain σ).obj i))
    {f g : (lineValue σ i).PtSimplex n z} (h : sphereOf hz f = sphereOf hz g) :
    f.homotopyClass = g.homotopyClass := by
  obtain ⟨Φ, h₀, h₁, hΦ⟩ := exists_homotopy_rel_face (hasSubtraction_lineValue σ i)
    (mk_eq_of_classElement_eq σ i (congrArg Subtype.val h)) fun d x hx =>
      (f.sphereMap_horn x hx).trans (g.sphereMap_horn x hx).symm
  rw [ι_sphereMap] at h₀ h₁ hΦ
  exact RelativeMorphism.Homotopy.eq ⟨Φ, h₀, h₁, hΦ.trans (congrArg _ f.comm)⟩

/-- Every class in the homotopy group is that of the sphere of a pointed simplex. -/
theorem exists_sphereOf_eq (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) (c : homotopyGroup n σ i) :
    ∃ f, sphereOf hz f = c := by
  obtain ⟨p, hp⟩ : ∃ p, classElement σ i p = c.1 := classOf_surjective (sphere.{u} n) c.1
  have hle : (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 1] := fun _ _ ha h =>
    ha (Set.eq_univ_iff_forall.2 fun j => Or.inl (h j))
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (Subcomplex.homOfLE hle ≫ p)
  have h0 : π₀.mk (τ.app _ (stdSimplex.obj₀Equiv.symm 0)) = (0 : (piZeroChain σ).obj i) := by
    refine Eq.trans ?_ (((evaluateClass_classOf (basePoint.{u} n) p).symm.trans
      (congrArg (evaluateClass (basePoint.{u} n)) hp)).trans (RingHom.mem_ker.1 c.2))
    exact congrArg (fun φ => π₀.mk (φ.app _ ⟨stdSimplex.obj₀Equiv.symm 0, fun h => by
      rcases Set.eq_univ_iff_forall.1 h (Fin.last (n + 1)) with ⟨j, hj⟩ | h
      · exact Fin.last_pos.ne hj
      · exact Fin.last_pos.ne' h⟩)) hτ.symm
  have hj : classElement σ i (Subcomplex.homOfLE hle ≫ p) = classElement σ i (const z) := by
    rw [hτ, ← restrictAlgebra_classElement, ← classElement_eq (firstVertexHomotopy τ),
      classElement_const h0, map_zero, classElement_const hz]
  obtain ⟨H⟩ := nonempty_homotopy_of_classOf_eq (X := lineValue σ i) hj
  obtain ⟨p', hp', ⟨H'⟩⟩ := exists_homotopy_extension_of_mono (Subcomplex.homOfLE hle) p H
  have hΛ : ∀ {d : SimplexCategoryᵒᵖ} (x : (∂Δ[n + 1] : SSet.{u}).obj d),
      x.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d →
        p'.app d x = (const z : (∂Δ[n + 1] : SSet.{u}) ⟶ _).app d x := fun x hx =>
    congrArg (fun φ => φ.app _ ⟨x.1, hx⟩) hp'
  let f : (lineValue σ i).PtSimplex n z :=
    { map := boundary.ι 0 ≫ p'
      comm := by
        ext d x
        exact hΛ _ (δ_zero_mem_horn x) }
  refine ⟨f, Subtype.ext (Eq.trans ?_ hp)⟩
  rw [classElement_eq H', f.eq_sphereMap (p := p') rfl fun j => by
    ext d x
    exact hΛ _ (ι_succ_mem_horn j x)]
  rfl

/-- A class that is `0` at a point has a member that takes the point to the base point. -/
theorem exists_classElement_eq (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) {A : SSet.{u}}
    (j : Δ[0] ⟶ A) {c : classesAlgebra σ i A} (hc : restrictAlgebra σ i j c = 0) :
    ∃ μ : A ⟶ lineValue σ i, j ≫ μ = const z ∧ classElement σ i μ = c := by
  obtain ⟨a, rfl⟩ : ∃ a, classElement σ i a = c := classOf_surjective _ _
  have : Mono j := stdSimplex.isTerminalObj₀.mono_from j
  obtain ⟨H⟩ := nonempty_homotopy_of_classOf_eq (X := lineValue σ i)
    ((restrictAlgebra_classElement σ i j a).symm.trans (hc.trans (classElement_const hz _).symm))
  obtain ⟨μ, hμ, ⟨H'⟩⟩ := exists_homotopy_extension_of_mono j a H
  exact ⟨μ, hμ, (classElement_eq H').symm⟩

/-- The space has an addition that fixes the base point. -/
theorem exists_addition (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) :
    ∃ μ : lineValue σ i ⊗ lineValue σ i ⟶ lineValue σ i,
      (∀ K : SSet.{u}, lift (const z) (const z) ≫ μ = (const z : K ⟶ _)) ∧
        classElement σ i μ = classElement σ i (fst _ _) + classElement σ i (snd _ _) := by
  obtain ⟨μ, hμ, hc⟩ := exists_classElement_eq hz (lift (const z) (const z))
    (c := classElement σ i (fst _ _) + classElement σ i (snd _ _)) (by
      rw [map_add, restrictAlgebra_classElement, restrictAlgebra_classElement, lift_fst, lift_snd,
        classElement_const hz, add_zero])
  refine ⟨μ, fun K => ?_, hc⟩
  have e := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) hμ
  simpa only [comp_lift_assoc, comp_const] using e

/-- For every vertex `w` there is a multiplication with `w` that fixes the base point. -/
theorem exists_multiplication (hz : π₀.mk z = (0 : (piZeroChain σ).obj i))
    (w : (lineValue σ i) _⦋0⦌) :
    ∃ μ : lineValue σ i ⟶ lineValue σ i, μ.app _ z = z ∧
      classElement σ i μ = classElement σ i (const w) * classElement σ i (𝟙 _) := by
  obtain ⟨μ, hμ, hc⟩ := exists_classElement_eq hz (const z)
    (c := classElement σ i (const w) * classElement σ i (𝟙 _)) (by
      rw [map_mul, restrictAlgebra_classElement, restrictAlgebra_classElement, Category.comp_id,
        classElement_const hz, mul_zero])
  refine ⟨μ, ?_, hc⟩
  rw [const_comp] at hμ
  simpa only [SSet.const_app_vertex] using
    congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hμ

/-- The pointwise sum of two pointed simplices, for an addition that fixes the base point. -/
def pointwiseSum {X : SSet.{u}} {x : X _⦋0⦌} (μ : X ⊗ X ⟶ X)
    (hμ : ∀ K : SSet.{u}, lift (const x) (const x) ≫ μ = (const x : K ⟶ _))
    (f g : X.PtSimplex n x) : X.PtSimplex n x where
  map := lift f.map g.map ≫ μ
  comm := by
    rw [comp_lift_assoc, f.comm, g.comm]
    exact hμ _

/-- The sphere of a pointwise sum is the pointwise sum of the spheres. -/
theorem sphereMap_pointwiseSum {X : SSet.{u}} {x : X _⦋0⦌} (μ : X ⊗ X ⟶ X)
    (hμ : ∀ K : SSet.{u}, lift (const x) (const x) ≫ μ = (const x : K ⟶ _))
    (f g : X.PtSimplex n x) :
    (pointwiseSum μ hμ f g).sphereMap = lift f.sphereMap g.sphereMap ≫ μ := by
  refine ((pointwiseSum μ hμ f g).eq_sphereMap ?_ fun j => ?_).symm
  · rw [comp_lift_assoc, ι_sphereMap, ι_sphereMap]
    rfl
  · rw [comp_lift_assoc, ι_succ_sphereMap, ι_succ_sphereMap, hμ]

/-- For an addition, the product of two pointed simplices with constant ones is the sum. -/
def mulStructPointwiseSum {X : SSet.{u}} {x : X _⦋0⦌} (μ : X ⊗ X ⟶ X)
    (hμ : ∀ K : SSet.{u}, lift (const x) (const x) ≫ μ = (const x : K ⟶ _))
    (f g : X.PtSimplex n x) (j : Fin n) :
    PtSimplex.MulStruct (pointwiseSum μ hμ f .const) (pointwiseSum μ hμ .const g)
      (pointwiseSum μ hμ f g) j where
  map := lift (PtSimplex.MulStruct.mulOne f j).map (PtSimplex.MulStruct.oneMul g j).map ≫ μ
  δ_castSucc_castSucc_map := by
    rw [comp_lift_assoc, (PtSimplex.MulStruct.mulOne f j).δ_castSucc_castSucc_map,
      (PtSimplex.MulStruct.oneMul g j).δ_castSucc_castSucc_map]
    rfl
  δ_succ_castSucc_map := by
    rw [comp_lift_assoc, (PtSimplex.MulStruct.mulOne f j).δ_succ_castSucc_map,
      (PtSimplex.MulStruct.oneMul g j).δ_succ_castSucc_map]
    rfl
  δ_succ_succ_map := by
    rw [comp_lift_assoc, (PtSimplex.MulStruct.mulOne f j).δ_succ_succ_map,
      (PtSimplex.MulStruct.oneMul g j).δ_succ_succ_map]
    rfl
  δ_map_of_lt l hl := by
    rw [comp_lift_assoc, (PtSimplex.MulStruct.mulOne f j).δ_map_of_lt l hl,
      (PtSimplex.MulStruct.oneMul g j).δ_map_of_lt l hl, hμ]
  δ_map_of_gt l hl := by
    rw [comp_lift_assoc, (PtSimplex.MulStruct.mulOne f j).δ_map_of_gt l hl,
      (PtSimplex.MulStruct.oneMul g j).δ_map_of_gt l hl, hμ]

/-- The sphere of the constant simplex. -/
theorem sphereOf_const (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) :
    sphereOf hz (.const : (lineValue σ i).PtSimplex n z) = 0 := by
  refine Subtype.ext (Eq.trans ?_ (classElement_const hz (sphere.{u} n)))
  refine congrArg (classElement σ i) (PtSimplex.eq_sphereMap .const ?_ fun j => ?_).symm
  · exact comp_const _ _
  · exact comp_const _ _

/-- The simplicial homotopy classes of pointed simplices are the classes in the homotopy group. -/
def sphereOfClass (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) :
    RelativeMorphism.HomotopyClass (boundary n) (Subcomplex.ofSimplex z)
      (SSet.const ⟨z, Subcomplex.mem_ofSimplex_obj z⟩) ≃ homotopyGroup n σ i :=
  Equiv.ofBijective (Quot.lift (sphereOf hz) fun _ _ ⟨H⟩ =>
      Subtype.ext (classElement_eq (nonempty_homotopy_sphereMap H).some)) <| by
    refine ⟨fun c d h => ?_, fun c => ?_⟩
    · obtain ⟨f, rfl⟩ := c.eq_homotopyClass
      obtain ⟨g, rfl⟩ := d.eq_homotopyClass
      exact homotopyClass_eq_of_sphereOf_eq hz h
    · obtain ⟨f, rfl⟩ := exists_sphereOf_eq hz c
      exact ⟨f.homotopyClass, rfl⟩

/-- The class of a pointwise sum is the sum. -/
theorem sphereOf_pointwiseSum (hz : π₀.mk z = (0 : (piZeroChain σ).obj i))
    (μ : lineValue σ i ⊗ lineValue σ i ⟶ lineValue σ i)
    (hμ : ∀ K : SSet.{u}, lift (const z) (const z) ≫ μ = (const z : K ⟶ _))
    (h : classElement σ i μ = classElement σ i (fst _ _) + classElement σ i (snd _ _))
    (f g : (lineValue σ i).PtSimplex n z) :
    sphereOf hz (pointwiseSum μ hμ f g) = sphereOf hz f + sphereOf hz g := by
  refine Subtype.ext ((congrArg (classElement σ i) (sphereMap_pointwiseSum μ hμ f g)).trans ?_)
  rw [← restrictAlgebra_classElement, h, map_add, restrictAlgebra_classElement,
    restrictAlgebra_classElement, lift_fst, lift_snd]
  rfl

/-- The component of a vertex `w` acts by multiplication with `w`. -/
theorem smul_sphereOf (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) (w : (lineValue σ i) _⦋0⦌)
    (μ : lineValue σ i ⟶ lineValue σ i) (hμ : μ.app _ z = z)
    (h : classElement σ i μ = classElement σ i (const w) * classElement σ i (𝟙 _))
    {f g : (lineValue σ i).PtSimplex n z} (hfg : f.map ≫ μ = g.map) :
    (show (piZeroChain σ).obj i from π₀.mk w) • sphereOf hz f = sphereOf hz g := by
  have e : f.sphereMap ≫ μ = g.sphereMap := g.eq_sphereMap
    (by rw [← Category.assoc, ι_sphereMap, hfg]) fun j => by
      rw [← Category.assoc, ι_succ_sphereMap, const_comp, hμ]
  refine Subtype.ext (Eq.trans ?_ (congrArg (classElement σ i) e))
  rw [← restrictAlgebra_classElement, h, map_mul, restrictAlgebra_classElement,
    restrictAlgebra_classElement, comp_const, Category.comp_id]
  rfl

/-- **The homotopy groups of an animated algebra are those of its space at `0`.**  Let `z` be a
vertex in the component of `0` of the space at one variable.  The homotopy groups of positive
degree of the realization of the space at `z` are isomorphic to those of the animated algebra: a
simplex with boundary at `z` goes to the class of the sphere `p` that is the simplex on the first
face and constant on the others.  The component of a vertex `w` acts through a map `μ` of the space
that fixes `z` and is homotopic to the multiplication with `w`. -/
theorem exists_pi_addEquiv_homotopyGroup (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) :
    ∃ e : Additive (π_ (n + 1) |lineValue σ i| (realizationPoint z)) ≃+ homotopyGroup (n + 1) σ i,
      (∀ f : (lineValue σ i).PtSimplex (n + 1) z, ∃ p : sphere.{u} (n + 1) ⟶ lineValue σ i,
        boundary.ι 0 ≫ p = f.map ∧ (∀ j : Fin (n + 2), boundary.ι j.succ ≫ p = const z) ∧
          (e (.ofMul (simplicialHomotopyToTop _ _ z f.homotopyClass))).1 = classElement σ i p) ∧
      ∀ w : (lineValue σ i) _⦋0⦌, ∃ μ : lineValue σ i ⟶ lineValue σ i, μ.app _ z = z ∧
        classElement σ i μ = classElement σ i (const w) * classElement σ i (𝟙 _) ∧
          ∀ f g : (lineValue σ i).PtSimplex (n + 1) z, f.map ≫ μ = g.map →
            (show (piZeroChain σ).obj i from π₀.mk w) •
                e (.ofMul (simplicialHomotopyToTop _ _ z f.homotopyClass)) =
              e (.ofMul (simplicialHomotopyToTop _ _ z g.homotopyClass)) := by
  let s := Equiv.ofBijective (simplicialHomotopyToTop (lineValue σ i) (n + 1) z)
    simplicialHomotopyToTop_bijective
  let E : π_ (n + 1) |lineValue σ i| (realizationPoint z) ≃ homotopyGroup (n + 1) σ i :=
    s.symm.trans (sphereOfClass hz)
  have hE : ∀ f : (lineValue σ i).PtSimplex (n + 1) z, E (s f.homotopyClass) = sphereOf hz f :=
    fun f => congrArg (sphereOfClass hz) (s.symm_apply_apply _)
  obtain ⟨μ, hμ, hc⟩ := exists_addition hz
  refine ⟨{ toEquiv := Additive.toMul.trans E, map_add' := fun a b => ?_ },
    fun f => ⟨f.sphereMap, f.ι_sphereMap, f.ι_succ_sphereMap, congrArg Subtype.val (hE f)⟩,
    fun w => ?_⟩
  on_goal 2 =>
    obtain ⟨ν, hν, hw⟩ := exists_multiplication hz w
    exact ⟨ν, hν, hw, fun f g hfg => (congrArg _ (hE f)).trans
      ((smul_sphereOf hz w ν hν hw hfg).trans (hE g).symm)⟩
  change E (a.toMul * b.toMul) = E a.toMul + E b.toMul
  obtain ⟨c, hc'⟩ := s.surjective a.toMul
  obtain ⟨d, hd'⟩ := s.surjective b.toMul
  obtain ⟨f, rfl⟩ := c.eq_homotopyClass
  obtain ⟨g, rfl⟩ := d.eq_homotopyClass
  have h := simplicialHomotopyToTop_eq_mul_of_mulStruct
    (mulStructPointwiseSum μ hμ g f (Fin.last n))
  rw [homotopyClass_eq_of_sphereOf_eq hz ((sphereOf_pointwiseSum hz μ hμ hc .const f).trans
      ((congrArg (· + _) (sphereOf_const hz)).trans (zero_add _))),
    homotopyClass_eq_of_sphereOf_eq hz ((sphereOf_pointwiseSum hz μ hμ hc g .const).trans
      ((congrArg (_ + ·) (sphereOf_const hz)).trans (add_zero _)))] at h
  rw [← hc', ← hd']
  refine (congrArg E h.symm).trans ((hE _).trans ?_)
  rw [sphereOf_pointwiseSum hz μ hμ hc, hE, hE]
  exact add_comm _ _

end DerivedGeometry.animatedAlgebras
