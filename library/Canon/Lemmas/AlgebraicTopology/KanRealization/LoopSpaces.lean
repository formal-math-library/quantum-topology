/-
Iterated loop spaces of a Kan complex and the homotopy groups of its realisation.
-/
import Canon.Lemmas.CobordismProgram.Realization.SimplexCube
import Canon.Lemmas.Links2.SimplicialSphere
import Canon.Lemmas.FurtherNotions.KanRealization.HomotopyAlongEdge
import Canon.Lemmas.SSet.LoopSpacesDiscrete
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Iterated loops and the homotopy groups of the realisation

A vertex of the iterated loop space `Ωⁿ(X, x)` is a map from the simplicial cube `(Δ¹)ⁿ` to `X` that
is constant at `x` on the boundary of the cube, and an edge is a homotopy of such maps relative to
the boundary.  The realisation of the simplicial cube is the cube, so for a Kan complex `X` the set
`π₀(Ωⁿ(X, x))` is the homotopy group `πₙ` of the realisation of `X`.

* `PointedSSet.evalLoops`: the value of an iterated loop at a point of the cube.
* `PointedSSet.exists_homotopyGroup_equiv`: the homotopy groups of a pointed Kan complex are those
  of its realisation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open scoped Topology

open Published2.SimplicialSphere (cube cubeBoundary cubeSuccIso cubeZeroIso)

namespace PointedSSet

/-- The first interval of a cube as a separate factor. -/
def cubeSplit (n : ℕ) (Z : SSet.{u}) : cube (n + 1) ⊗ Z ≅ cube n ⊗ (Δ[1] ⊗ Z) :=
  whiskerRightIso (cubeSuccIso n ≪≫ β_ _ _) Z ≪≫ α_ _ _ _

variable (X : PointedSSet.{u})

/-- The base point of a pointed simplicial set. -/
abbrev basePoint : X.right _⦋0⦌ :=
  X.right.unitHomEquiv X.hom

/-- The simplicial set of loops at the base point. -/
abbrev loops : SSet.{u} :=
  homSpace X.right (basePoint X) (basePoint X)

/-- The value of an iterated loop at a point of the cube: the loop is evaluated at the first
coordinate, and its value, a loop of one dimension less, at the others. -/
def evalLoops (n : ℕ) : cube n ⊗ (iteratedLoopSpace X n).right ⟶ X.right :=
  match n with
  | 0 => snd _ _
  | n + 1 => (cubeSplit n _).hom ≫
      cube n ◁ homSpaceCylinder (𝟙 (loops (iteratedLoopSpace X n))) ≫ evalLoops n

variable {X} {Z : SSet.{u}} {n : ℕ}

/-- The values of loops of iterated loops. -/
theorem whiskerLeft_evalLoops_succ (k : Z ⟶ loops (iteratedLoopSpace X n)) :
    cube (n + 1) ◁ k ≫ evalLoops X (n + 1) =
      (cubeSplit n Z).hom ≫ cube n ◁ homSpaceCylinder k ≫ evalLoops X n := by
  have h : homSpaceCylinder k = Δ[1] ◁ k ≫ homSpaceCylinder (𝟙 _) := by
    rw [← homSpaceCylinder_comp, Category.comp_id]
  rw [h]
  rfl

/-- A constant map at the value of a point factors through the point. -/
theorem toUnit_comp_eq_const {K : SSet.{u}} (φ : 𝟙_ SSet.{u} ⟶ K) :
    toUnit Z ≫ φ = const (K.unitHomEquiv φ) := by
  rw [← (K.unitHomEquiv).symm_apply_apply φ, Equiv.apply_symm_apply]
  rfl

/-- The loop at the base point of a loop space is constant. -/
theorem homSpaceCylinder_const_basePoint :
    homSpaceCylinder (const (basePoint (loopSpace X)) : Z ⟶ loops X) = const (basePoint X) := by
  let φ : 𝟙_ SSet.{u} ⟶ loops X := (loopSpace X).hom
  have h : φ ≫ homSpacePaths X.right (basePoint X) (basePoint X) =
      const (basePoint X) ≫ MonoidalClosed.curry (snd Δ[1] _) := Limits.pullback.lift_fst _ _ _
  refine (congrArg homSpaceCylinder (toUnit_comp_eq_const φ).symm).trans ?_
  rw [homSpaceCylinder_comp, homSpaceCylinder, h, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, whiskerLeft_snd, comp_const, comp_const]

/-- The constant loop has the base point as its only value. -/
theorem whiskerLeft_const_basePoint_evalLoops :
    cube n ◁ (const (basePoint (iteratedLoopSpace X n)) : Z ⟶ _) ≫ evalLoops X n =
      const (basePoint X) := by
  induction n generalizing Z with
  | zero => exact whiskerLeft_snd _ _
  | succ n ih =>
    refine (whiskerLeft_evalLoops_succ _).trans ((congrArg (fun l => (cubeSplit n Z).hom ≫
      cube n ◁ l ≫ evalLoops X n) homSpaceCylinder_const_basePoint).trans ?_)
    exact congrArg ((cubeSplit n Z).hom ≫ ·) ih

/-- A map to an iterated loop space is determined by its values at the points of the cube. -/
theorem evalLoops_hom_ext {k k' : Z ⟶ (iteratedLoopSpace X n).right}
    (h : cube n ◁ k ≫ evalLoops X n = cube n ◁ k' ≫ evalLoops X n) : k = k' := by
  induction n generalizing Z with
  | zero =>
    ext m z
    exact congrArg (fun φ => φ.app m ((fun i => i.elim0 : (cube 0).obj m), z)) h
  | succ n ih =>
    refine homSpaceCylinder_injective (ih ?_)
    have h' := (whiskerLeft_evalLoops_succ k).symm.trans (h.trans (whiskerLeft_evalLoops_succ k'))
    exact (cancel_epi (cubeSplit n Z).hom).1 h'

/-- The values of the loops over a simplex in the boundary of the cube are the base point. -/
theorem whiskerLeft_evalLoops_app_of_mem (k : Z ⟶ (iteratedLoopSpace X n).right)
    {m : SimplexCategoryᵒᵖ} {q : (cube n).obj m} (hq : q ∈ (cubeBoundary n).obj m) (z : Z.obj m) :
    (cube n ◁ k ≫ evalLoops X n).app m (q, z) = (const (basePoint X) : Z ⟶ X.right).app m z := by
  induction n generalizing Z with
  | zero => exact hq.choose.elim0
  | succ n ih =>
    refine (congrArg (fun φ => φ.app m (q, z)) (whiskerLeft_evalLoops_succ k)).trans ?_
    rcases Fin.exists_fin_succ.1 hq with hs | hq
    · obtain ⟨i, hi⟩ := HomSpaceKan.exists_boundary_eq ⟨q 0, hs⟩
      have h : (homSpaceCylinder k).app m (q 0, z) =
          (const (basePoint (iteratedLoopSpace X n)) : Z ⟶ _).app m z := by
        rw [HomSpaceKan.eq_const_app (q 0) i hi z]
        fin_cases i
        · exact congrArg (fun φ => φ.app m z) (lift_const_zero_homSpaceCylinder k)
        · exact congrArg (fun φ => φ.app m z) (lift_const_one_homSpaceCylinder k)
      exact (congrArg (fun l => (evalLoops X n).app m (Fin.tail q, l)) h).trans
        (congrArg (fun φ => φ.app m (Fin.tail q, z))
          (whiskerLeft_const_basePoint_evalLoops (X := X)))
    · exact ih (homSpaceCylinder k) hq (q 0, z)

/-- A map on the product with a cube that is constant on the boundary of the cube is given by a map
to the iterated loop space. -/
theorem exists_whiskerLeft_evalLoops_eq (c : cube n ⊗ Z ⟶ X.right)
    (hc : ∀ (m : SimplexCategoryᵒᵖ) (q : (cube n).obj m) (z : Z.obj m),
      q ∈ (cubeBoundary n).obj m →
        c.app m (q, z) = (const (basePoint X) : Z ⟶ X.right).app m z) :
    ∃ k : Z ⟶ (iteratedLoopSpace X n).right, cube n ◁ k ≫ evalLoops X n = c := by
  induction n generalizing Z with
  | zero =>
    refine ⟨(whiskerRightIso cubeZeroIso Z ≪≫ λ_ Z).inv ≫ c, ?_⟩
    exact Iso.hom_inv_id_assoc (whiskerRightIso cubeZeroIso Z ≪≫ λ_ Z) c
  | succ n ih =>
    obtain ⟨h, hh⟩ := ih ((cubeSplit n Z).inv ≫ c) fun m q w hq =>
      hc m (Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj m) w.1 q) w.2
        (Fin.exists_fin_succ.2 (Or.inr hq))
    have hend : ∀ i : Fin 2, lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z) ≫ h =
        const (basePoint (iteratedLoopSpace X n)) := fun i => by
      refine evalLoops_hom_ext ?_
      rw [whiskerLeft_const_basePoint_evalLoops]
      ext m ⟨q, z⟩
      exact (congrArg (fun φ => φ.app m (q,
        ((const (stdSimplex.obj₀Equiv.symm i) : Z ⟶ Δ[1]).app m z, z))) hh).trans
          (hc m (Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj m) _ q) z
            (Fin.exists_fin_succ.2 (Or.inl (not_surjective_const (w := z) i))))
    obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq h (hend 0) (hend 1)
    refine ⟨k, (whiskerLeft_evalLoops_succ k).trans ?_⟩
    exact (congrArg (fun l => (cubeSplit n Z).hom ≫ l)
      ((congrArg (fun l => cube n ◁ l ≫ evalLoops X n) hk).trans hh)).trans
        (Iso.hom_inv_id_assoc (cubeSplit n Z) c)

/-- The map from the cube given by an iterated loop. -/
def loopCube (a : (iteratedLoopSpace X n).right _⦋0⦌) : cube n ⟶ X.right :=
  lift (𝟙 _) (const a) ≫ evalLoops X n

/-- The values of a constant family of loops. -/
theorem whiskerLeft_const_evalLoops (a : (iteratedLoopSpace X n).right _⦋0⦌) :
    cube n ◁ (const a : Z ⟶ _) ≫ evalLoops X n = fst _ _ ≫ loopCube a := by
  have h : cube n ◁ (const a : Z ⟶ _) = fst _ _ ≫ lift (𝟙 _) (const a) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [h, Category.assoc]
  rfl

/-- The map from the cube given by the constant loop. -/
theorem loopCube_basePoint :
    loopCube (basePoint (iteratedLoopSpace X n)) = const (basePoint X) := by
  have h := congrArg (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
    ((whiskerLeft_const_evalLoops (Z := Δ[0]) _).symm.trans
      (whiskerLeft_const_basePoint_evalLoops (X := X) (n := n)))
  simpa only [lift_fst_assoc, Category.id_comp, comp_const] using h

/-- An iterated loop is determined by the map from the cube. -/
theorem loopCube_injective :
    Function.Injective (loopCube : (iteratedLoopSpace X n).right _⦋0⦌ → _) := fun a b h => by
  have h' : (const a : Δ[0] ⟶ (iteratedLoopSpace X n).right) = const b := evalLoops_hom_ext (by
    rw [whiskerLeft_const_evalLoops, whiskerLeft_const_evalLoops, h])
  rw [← const_app_vertex a (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), h',
    const_app_vertex]

/-- The map from the cube given by an iterated loop is constant on the boundary. -/
theorem cubeBoundary_ι_loopCube (a : (iteratedLoopSpace X n).right _⦋0⦌) :
    (cubeBoundary n).ι ≫ loopCube a = const (basePoint X) := by
  ext m ⟨q, hq⟩
  exact whiskerLeft_evalLoops_app_of_mem (const a : cube n ⟶ _) hq q

/-- A map from the cube that is constant on the boundary is given by an iterated loop. -/
theorem exists_loopCube_eq (c : cube n ⟶ X.right)
    (hc : (cubeBoundary n).ι ≫ c = const (basePoint X)) :
    ∃ a : (iteratedLoopSpace X n).right _⦋0⦌, loopCube a = c := by
  obtain ⟨k, hk⟩ := exists_whiskerLeft_evalLoops_eq (X := X) (Z := Δ[0]) (fst _ _ ≫ c)
    fun m q z hq => congrArg (fun φ => φ.app m ⟨q, hq⟩) hc
  refine ⟨k.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  have h : lift (𝟙 _) (const (k.app _ (stdSimplex.obj₀Equiv.symm 0))) =
      lift (𝟙 (cube n)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ cube n ◁ k := by
    rw [lift_whiskerLeft, const_comp]
  rw [loopCube, h, Category.assoc, hk, lift_fst_assoc, Category.id_comp]

/-- Two iterated loops are joined by an edge when their maps from the cube are homotopic relative to
the boundary. -/
theorem nonempty_edge_iff_exists_homotopy (a b : (iteratedLoopSpace X n).right _⦋0⦌) :
    Nonempty (Edge a b) ↔ ∃ K : cube n ⊗ Δ[1] ⟶ X.right, ι₀ ≫ K = loopCube a ∧
      ι₁ ≫ K = loopCube b ∧
        (cubeBoundary n).ι ▷ Δ[1] ≫ K = fst _ _ ≫ (cubeBoundary n).ι ≫ loopCube a := by
  have hend : ∀ (i : Fin 2) (k : Δ[1] ⟶ (iteratedLoopSpace X n).right),
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ cube n ◁ k ≫ evalLoops X n =
        loopCube (k.app _ (stdSimplex.obj₀Equiv.symm i)) := fun i k => by
    rw [← Category.assoc, lift_whiskerLeft, const_comp, loopCube]
  constructor
  · rintro ⟨e⟩
    refine ⟨cube n ◁ yonedaEquiv.symm e.edge ≫ evalLoops X n, ?_, ?_, ?_⟩
    · exact (hend 0 _).trans (congrArg loopCube (Edge.yonedaEquiv_symm_app_zero e))
    · exact (hend 1 _).trans (congrArg loopCube (Edge.yonedaEquiv_symm_app_one e))
    · rw [cubeBoundary_ι_loopCube]
      ext m ⟨⟨q, hq⟩, z⟩
      exact whiskerLeft_evalLoops_app_of_mem (yonedaEquiv.symm e.edge) hq z
  · rintro ⟨K, h₀, h₁, hK⟩
    rw [cubeBoundary_ι_loopCube] at hK
    obtain ⟨k, rfl⟩ := exists_whiskerLeft_evalLoops_eq K fun m q z hq =>
      congrArg (fun φ => φ.app m ((⟨q, hq⟩ : (cubeBoundary n : SSet.{u}).obj m), z)) hK
    have ha := loopCube_injective ((hend 0 k).symm.trans h₀)
    have hb := loopCube_injective ((hend 1 k).symm.trans h₁)
    rw [← ha, ← hb]
    exact ⟨Edge.mk (yonedaEquiv k)
      ((NatTrans.naturality_apply k (SimplexCategory.δ 1).op _).symm.trans
        (congrArg (k.app _) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)))
      ((NatTrans.naturality_apply k (SimplexCategory.δ 0).op _).symm.trans
        (congrArg (k.app _) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)))⟩

/-- A coordinate of the simplicial cube. -/
def coordinate (i : Fin n) : cube.{u} n ⟶ Δ[1] where
  app k := ↾fun x => x i

/-- The coordinates of a point of the realised cube. -/
def coordinates (z : |cube.{u} n|) (i : Fin n) : unitInterval :=
  stdSimplexHomeomorphUnitInterval
    ((⦋1⦌ : SimplexCategory).toTopHomeo (SSet.toTop.map (coordinate i) z))

variable (n) in
/-- The realised simplicial cube is the cube. -/
theorem exists_homeomorph_eq_coordinates :
    ∃ h : |cube.{u} n| ≃ₜ (Fin n → unitInterval), ⇑h = coordinates := by
  induction n with
  | zero =>
    let e : cube.{u} 0 ≅ Δ[0] :=
      cubeZeroIso ≪≫ isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
    exact ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso e)).trans ((⦋0⦌ : SimplexCategory).toTopHomeo.trans
      (Homeomorph.homeomorphOfUnique _ _)), funext fun z => funext fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h, hh⟩ := ih
    let e := cubeSuccIso.{u} n ≪≫ β_ _ _
    let f : unitInterval × (Fin n → unitInterval) ≃ₜ (Fin (n + 1) → unitInterval) :=
      { toEquiv := Fin.consEquiv fun _ => unitInterval
        continuous_toFun := Continuous.finCons (A := fun _ => unitInterval) continuous_fst
          continuous_snd
        continuous_invFun := (continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ) }
    refine ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso e)).trans ((cylinderHomeomorph (cube n)).trans
      (((Homeomorph.refl unitInterval).prodCongr h).trans f)), funext fun z => funext fun i => ?_⟩
    have hcomp {W : SSet.{u}} (g : cube n ⊗ Δ[1] ⟶ W) :
        SSet.toTop.map g (SSet.toTop.map e.hom z) = SSet.toTop.map (e.hom ≫ g) z := by
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
    induction i using Fin.cases with
    | zero =>
      refine congrArg (fun p => stdSimplexHomeomorphUnitInterval
        ((⦋1⦌ : SimplexCategory).toTopHomeo p)) ?_
      exact (congrArg Prod.snd (prodHomeomorph_apply (cube n) 1 _)).trans (hcomp (snd _ _))
    | succ i =>
      refine (congrFun (congrFun hh _) i).trans (congrArg (fun p =>
        stdSimplexHomeomorphUnitInterval ((⦋1⦌ : SimplexCategory).toTopHomeo p)) ?_)
      refine (congrArg (SSet.toTop.map (coordinate i)) (cylinderHomeomorph_snd _)).trans ?_
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact hcomp (fst _ _ ≫ coordinate i)

/-- A simplex with an interior point in the realisation of a subcomplex is in the subcomplex. -/
theorem mem_of_simplexMap_mem_range {K : SSet.{u}} {A : K.Subcomplex} {y : K _⦋n⦌}
    {t : _root_.stdSimplex ℝ (Fin (n + 1))} (ht : ∀ j, 0 < t j)
    (h : simplexMap y t ∈ Set.range (SSet.toTop.map A.ι)) : y ∈ A.obj (op ⦋n⦌) := by
  obtain ⟨m, e, he, y', rfl⟩ := K.exists_nonDegenerate y
  rw [simplexMap_map] at h
  exact A.map e.op
    ((simplexMap_mem_range_toTop_map_iff A y' _ (stdSimplex_map_pos_of_epi e ht)).1 h)

/-- A point of the realised cube is in the realised boundary when one of its coordinates is at an
end. -/
theorem coordinates_mem_boundary_iff (z : |cube.{u} n|) :
    coordinates z ∈ Cube.boundary (Fin n) ↔
      z ∈ Set.range (SSet.toTop.map (cubeBoundary n).ι) := by
  have hz (i : Fin n) : coordinates z i = 0 ∨ coordinates z i = 1 ↔
      SSet.toTop.map (coordinate i) z ∈
        Set.range (SSet.toTop.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
    rw [CobordismProgram.Realization.mem_range_toTop_boundary, Fin.exists_fin_two, or_comm]
    have h := _root_.stdSimplex.sum_eq_one
      ((⦋1⦌ : SimplexCategory).toTopHomeo (SSet.toTop.map (coordinate i) z))
    rw [Fin.sum_univ_two] at h
    have h1 : (coordinates z i : ℝ) =
      (⦋1⦌ : SimplexCategory).toTopHomeo (SSet.toTop.map (coordinate i) z) 1 := rfl
    rw [← h1] at h ⊢
    rw [Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_one, Set.Icc.coe_zero]
    exact or_congr_left ⟨fun h' => by linarith, fun h' => by linarith⟩
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨y, t, ht, hy⟩ := exists_cell z
    have hi' := (hz i).1 hi
    rw [← hy, toTop_map_simplexMap] at hi'
    rw [← hy]
    exact simplexMap_mem_range (A := cubeBoundary n) ⟨i, mem_of_simplexMap_mem_range ht hi'⟩ t
  · rintro ⟨w, rfl⟩
    obtain ⟨m, ⟨s, i, hi⟩, t, rfl⟩ := exists_simplexMap_eq w
    refine ⟨i, (hz i).2 ?_⟩
    have h := (congrArg (SSet.toTop.map (coordinate i)) (toTop_map_simplexMap (cubeBoundary n).ι
      ⟨s, i, hi⟩ t)).trans (toTop_map_simplexMap (coordinate i) s t)
    exact h.symm ▸ simplexMap_mem_range hi t

variable (X) in
/-- **The homotopy groups of a pointed Kan complex are those of its realisation.**  The component of
an iterated loop goes to the class of the realised map from the cube that the loop gives, and the
component of the constant loop to the class of the constant map. -/
theorem exists_homotopyGroup_equiv [KanComplex X.right] {v : X.right _⦋0⦌}
    (hv : basePoint X = v) (n : ℕ) :
    ∃ e : (homotopyGroup X n).X ≃ π_ n |X.right| (realizationPoint v),
      e (homotopyGroup X n).point = ⟦GenLoop.const⟧ ∧
        ∀ (a : (iteratedLoopSpace X n).right _⦋0⦌)
          (γ : GenLoop (Fin n) |X.right| (realizationPoint v)),
          (∀ z, γ (coordinates z) = SSet.toTop.map (loopCube a) z) → e (π₀.mk a) = ⟦γ⟧ := by
  subst hv
  obtain ⟨h, hh⟩ := exists_homeomorph_eq_coordinates.{u} n
  let S := Set.range (SSet.toTop.map (cubeBoundary.{u} n).ι)
  have hS : ∀ t, h.symm t ∈ S ↔ t ∈ Cube.boundary (Fin n) := fun t => by
    rw [← coordinates_mem_boundary_iff, ← hh, h.apply_symm_apply]
  have hconst : ∀ c : cube.{u} n ⟶ X.right, (cubeBoundary n).ι ≫ c = const (basePoint X) →
      ∀ z ∈ S, SSet.toTop.map c z = realizationPoint (basePoint X) := by
    rintro c hc _ ⟨w, rfl⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hc, SSet.toTop_map_const,
      realizationPoint_eq_simplexMap]
  let γ (a : (iteratedLoopSpace X n).right _⦋0⦌) :
      GenLoop (Fin n) |X.right| (realizationPoint (basePoint X)) :=
    ⟨(SSet.toTop.map (loopCube a)).hom.comp (h.symm : C(Fin n → unitInterval, |cube.{u} n|)),
      fun t ht => hconst _ (cubeBoundary_ι_loopCube a) _ ((hS t).2 ht)⟩
  have hγ : ∀ a b, GenLoop.Homotopic (γ a) (γ b) ↔ Nonempty (Edge a b) := fun a b => by
    rw [nonempty_edge_iff_exists_homotopy, ← homotopicRel_toTop_map_iff]
    constructor
    · rintro ⟨H⟩
      exact ⟨{ toFun := fun p => H (p.1, h p.2)
               continuous_toFun := by fun_prop
               map_zero_left := fun z => (H.map_zero_left (h z)).trans
                (congrArg (SSet.toTop.map (loopCube a)) (h.symm_apply_apply z))
               map_one_left := fun z => (H.map_one_left (h z)).trans
                (congrArg (SSet.toTop.map (loopCube b)) (h.symm_apply_apply z))
               prop' := fun r z hz =>
                (H.prop' r (h z) (hh ▸ (coordinates_mem_boundary_iff z).2 hz)).trans
                  (congrArg (SSet.toTop.map (loopCube a)) (h.symm_apply_apply z)) }⟩
    · rintro ⟨H⟩
      exact ⟨{ toFun := fun p => H (p.1, h.symm p.2)
               continuous_toFun := by fun_prop
               map_zero_left := fun t => H.map_zero_left (h.symm t)
               map_one_left := fun t => H.map_one_left (h.symm t)
               prop' := fun r t ht => H.prop' r (h.symm t) ((hS t).2 ht) }⟩
  let F : π₀ (iteratedLoopSpace X n).right → π_ n |X.right| (realizationPoint (basePoint X)) :=
    π₀.lift (fun a => ⟦γ a⟧) fun a b e => Quotient.sound ((hγ a b).2 ⟨e⟩)
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      induction x with | mk a => ?_
      induction y with | mk b => ?_
      obtain ⟨e⟩ := (hγ a b).1 (Quotient.exact hxy)
      exact π₀.sound e
    · intro x
      induction x using Quotient.inductionOn with | h δ => ?_
      obtain ⟨c, hc, ⟨H⟩⟩ := exists_hom_homotopicRel (cubeBoundary.{u} n) (const (basePoint X))
        (δ.1.comp (h : C(|cube.{u} n|, Fin n → unitInterval))) fun z => by
          rw [SSet.toTop_map_const, ← realizationPoint_eq_simplexMap]
          exact δ.2 _ (hh ▸ (coordinates_mem_boundary_iff _).2 ⟨z, rfl⟩)
      obtain ⟨a, rfl⟩ := exists_loopCube_eq c hc
      refine ⟨π₀.mk a, Quotient.sound (GenLoop.Homotopic.symm ?_)⟩
      exact ⟨{ toFun := fun p => H (p.1, h.symm p.2)
               continuous_toFun := by fun_prop
               map_zero_left := fun t => (H.map_zero_left (h.symm t)).trans
                (congrArg δ.1 (h.apply_symm_apply t))
               map_one_left := fun t => H.map_one_left (h.symm t)
               prop' := fun r t ht => (H.prop' r (h.symm t) ((hS t).2 ht)).trans
                (congrArg δ.1 (h.apply_symm_apply t)) }⟩
  have key : ∀ (a : (iteratedLoopSpace X n).right _⦋0⦌)
      (δ : GenLoop (Fin n) |X.right| (realizationPoint (basePoint X))),
      (∀ z, δ (coordinates z) = SSet.toTop.map (loopCube a) z) → F (π₀.mk a) = ⟦δ⟧ :=
    fun a δ hδ => by
      refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
      rw [← hh] at hδ
      exact (hδ (h.symm t)).symm.trans (congrArg δ (h.apply_symm_apply t))
  refine ⟨Equiv.ofBijective F hF, key _ _ fun t => ?_, key⟩
  rw [loopCube_basePoint, SSet.toTop_map_const, ← realizationPoint_eq_simplexMap]
  rfl

end PointedSSet
