import Canon.AlgebraicTopology.ObstructionTheory.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.CategoryTheory.Category.Pointed

universe u v

open CategoryTheory Limits Opposite Set Topology unitInterval TopCat

noncomputable section

namespace ObstructionTheory.Sanity

/-- An honest retract (`r ∘ i = 1_Y` exactly) is dominated.
Catalogue: ht-def-dominated-by-a-space. -/
theorem isDominatedBy_of_retract {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    (i : C(Y, X)) (r : C(X, Y)) (h : r.comp i = ContinuousMap.id Y) :
    ContinuousMap.IsDominatedBy Y X :=
  ⟨i, r, by rw [h]⟩

/-- A space is dominated by a point iff it is contractible.
Catalogue: ht-def-dominated-by-a-space. -/
theorem isDominatedBy_unit_iff (Y : Type u) [TopologicalSpace Y] :
    ContinuousMap.IsDominatedBy Y Unit ↔ ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  constructor
  · rintro ⟨i, r, h⟩
    exact ⟨r (), h.symm⟩
  · rintro ⟨y, h⟩
    exact ⟨ContinuousMap.const _ (), ContinuousMap.const _ y, h.symm⟩

/-- `S⁰ = Bool` is not dominated by a point (maps both ways exist).
Catalogue: ht-def-dominated-by-a-space. -/
theorem not_isDominatedBy_bool_unit : ¬ ContinuousMap.IsDominatedBy Bool Unit := by
  rintro ⟨i, r, ⟨F⟩⟩
  have key (b : Bool) : r (i b) = b := by
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
      (F.continuous.comp (continuous_id.prodMk continuous_const : Continuous fun t : I ↦ (t, b)))
      (x := 0) (y := 1)
    simpa using this
  have h := key false
  rw [Subsingleton.elim (i false) (i true), key true] at h
  exact absurd h (by decide)

/-- `(K, 𝟙 K)` is universal for the represented functor `yoneda K`.
Catalogue: ht-def-universal-pair-for-a-functor. -/
theorem isRepresentedBy_yoneda {C : Type u} [Category.{v} C] (K : C) :
    (yoneda.obj K).IsRepresentedBy (𝟙 K) :=
  ⟨fun {_} ↦ ⟨fun f g hfg ↦ by simpa using hfg, fun f ↦ ⟨f, by simp⟩⟩⟩

/-- The constant endomap `true` of `Bool` is not a universal element of `yoneda Bool`.
Catalogue: ht-def-universal-pair-for-a-functor. -/
theorem not_isRepresentedBy_yoneda_const :
    ¬ (yoneda.obj Bool).IsRepresentedBy (X := Bool) (TypeCat.ofHom fun _ ↦ true) := by
  intro H
  have := (H.map_bijective (Y := Bool)).1 (a₁ := 𝟙 Bool) (a₂ := TypeCat.ofHom fun _ ↦ false) rfl
  have := congrArg (fun h : Bool ⟶ Bool ↦ h true) this
  simp at this

namespace Brown

open PointedTopCat PointedTopCat.ConnectedCWHomotopyCat

/-- `S⁰ = (Bool, true)` is not an object of the category of connected based CW complexes.
Catalogue: ht-def-n-universal-and-universal-pair. -/
theorem not_obj_bool :
    ¬ ∃ X : ConnectedCWHomotopyCat, X.obj = ⟨PointedTopCat.of Bool true⟩ := by
  rintro ⟨X, hX⟩
  have h := X.property.2
  rw [hX] at h
  have h' : PreconnectedSpace Bool := h.toPreconnectedSpace
  exact absurd (PreconnectedSpace.constant h' (f := id) continuous_id (x := true) (y := false))
    (by decide)

/-- The sphere object `sphere i` is the unit sphere of `ℝⁱ⁺¹`.
Catalogue: ht-def-n-universal-and-universal-pair. -/
theorem sphere_homeomorph (i : ℕ) (hi : 1 ≤ i) :
    Nonempty ((sphere i hi).obj.as.right ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1) :=
  ⟨Homeomorph.ulift⟩

/-- Every pair is `0`-universal (no condition in degrees `1 ≤ i ≤ 0`).
Catalogue: ht-def-n-universal-and-universal-pair. -/
theorem isNUniversal_zero (h : ConnectedCWHomotopyCatᵒᵖ ⥤ Type) (K : ConnectedCWHomotopyCat)
    (u : h.obj (op K)) : IsNUniversal h K u 0 :=
  fun _ _ ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (by omega)⟩

/-- A universal pair (`h` represented by `K` with universal element `u`) is `π*`-universal.
Catalogue: ht-def-n-universal-and-universal-pair. -/
theorem isPiStarUniversal_of_isRepresentedBy (h : ConnectedCWHomotopyCatᵒᵖ ⥤ Type)
    (K : ConnectedCWHomotopyCat) (u : h.obj (op K)) (H : h.IsRepresentedBy u) :
    IsPiStarUniversal h K u :=
  fun _ _ _ ↦ ⟨fun _ ↦ H.map_bijective, fun _ ↦ H.map_bijective.2⟩

/-- Hatcher's instance: for a pointed-set-valued `h`, a universal pair `(K, u)`, i.e.
`(h ⋙ forget Pointed).IsRepresentedBy u`, is `π*`-universal.
Catalogue: ht-def-universal-pair-for-a-functor. -/
theorem isPiStarUniversal_of_isRepresentedBy_forget (h : ConnectedCWHomotopyCatᵒᵖ ⥤ Pointed.{0})
    (K : ConnectedCWHomotopyCat) (u : (h ⋙ forget Pointed).obj (op K))
    (H : (h ⋙ forget Pointed).IsRepresentedBy u) :
    IsPiStarUniversal (h ⋙ forget Pointed) K u :=
  isPiStarUniversal_of_isRepresentedBy _ K u H

/-- For the constant functor at a two-point set no pair is `1`-universal (`T_u` is constant).
Catalogue: ht-def-n-universal-and-universal-pair. -/
theorem not_isNUniversal_const_one (K : ConnectedCWHomotopyCat) (u : Bool) :
    ¬ IsNUniversal ((Functor.const _).obj Bool) K u 1 := by
  intro H
  obtain ⟨f, hf⟩ := (H 1 le_rfl).2 rfl (!u)
  cases u <;> simp at hf

/-- For the constant functor at a two-point set no pair is `π*`-universal.
Catalogue: ht-def-n-universal-and-universal-pair. -/
theorem not_isPiStarUniversal_const (K : ConnectedCWHomotopyCat) (u : Bool) :
    ¬ IsPiStarUniversal ((Functor.const _).obj Bool) K u := by
  intro H
  obtain ⟨f, hf⟩ := (H 1 1 le_rfl).2 rfl (!u)
  cases u <;> simp at hf

end Brown

/-- In `attachCells Y q` every map `∂D^{q+1} → Y` extends over `D^{q+1}`.
Catalogue: ht-con-killing-higher-homotopy-groups-by-attaching-cells. -/
theorem attachCells_kills (Y : TopCat.{u}) (q : ℕ) (f : ∂𝔻 (q + 1) ⟶ Y) :
    ∃ g : 𝔻 (q + 1) ⟶ attachCells Y q,
      diskBoundaryInclusion (q + 1) ≫ g =
        f ≫ (SmallObject.ιFunctorObj _ _ : Y ⟶ attachCells Y q) := by
  obtain ⟨g, hg, -⟩ := SmallObject.ιFunctorObj_extension
    (fun _ : PUnit.{u + 1} ↦ diskBoundaryInclusion.{u} (q + 1)) (i := PUnit.unit)
    (πX := terminal.from Y) f (terminal.from _) ⟨Subsingleton.elim _ _⟩
  exact ⟨g, hg⟩

/-- In `killHigherHomotopy Y m` every map `∂D^{m+k+2} → Y` extends over `D^{m+k+2}`: the image of
`π_q(Y)`, `q > m`, is killed.
Catalogue: ht-con-killing-higher-homotopy-groups-by-attaching-cells. -/
theorem killHigherHomotopy_kills (Y : TopCat.{u}) (m k : ℕ) (f : ∂𝔻 (m + k + 1 + 1) ⟶ Y) :
    ∃ g : 𝔻 (m + k + 1 + 1) ⟶ (killHigherHomotopy Y m).right,
      diskBoundaryInclusion _ ≫ g = f ≫ (killHigherHomotopy Y m).hom := by
  obtain ⟨g, hg⟩ := attachCells_kills (killingStage Y m k) (m + k + 1)
    (f ≫ (killingTower Y m).map (homOfLE (Nat.zero_le k)))
  have hinl : (killingTower Y m).map (homOfLE (Nat.le_add_right k 1)) =
      (SmallObject.ιFunctorObj _ _ :
        killingStage Y m k ⟶ attachCells (killingStage Y m k) (m + k + 1)) :=
    Functor.ofSequence_map_homOfLE_succ _ k
  refine ⟨g ≫ (colimit.ι (killingTower Y m) (k + 1) :
    attachCells (killingStage Y m k) (m + k + 1) ⟶ _), ?_⟩
  have hw := colimit.w (killingTower Y m) (homOfLE (Nat.le_add_right k 1))
  rw [hinl] at hw
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (colimit.ι (killingTower Y m) (k + 1) :
    attachCells (killingStage Y m k) (m + k + 1) ⟶ _)) hg)).trans
    (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (congrArg (f ≫ ·)
      ((congrArg ((killingTower Y m).map (homOfLE (Nat.zero_le k)) ≫ ·) hw).trans
        (colimit.w _ _))))

namespace Cochain

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- With discrete coefficients, `c(f)(e)` is the class of the constant map at `y` iff `f = y` on
the boundary of `e`.
Catalogue: ht-def-obstruction-cochain. -/
theorem obstructionCochain_eq_const_iff {n : ℕ} (f : C(skeletonLT C (n + 1 : ℕ), Bool))
    (j : cell C (n + 1)) (y : Bool) :
    obstructionCochain C f j = Quot.mk _ (ContinuousMap.const _ y) ↔
      ∀ (p : Fin (n + 1) → ℝ) (hp : p ∈ Metric.sphere 0 1),
        f ⟨map (n + 1) j p, cellFrontier_subset_skeletonLT (n + 1) j ⟨p, hp, rfl⟩⟩ = y := by
  constructor
  · intro h p hp
    obtain ⟨F⟩ :=
      (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1 (Quot.eqvGen_exact h)
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
      (F.continuous.comp (continuous_id.prodMk continuous_const :
        Continuous fun t : I ↦ (t, (⟨p, hp⟩ : Metric.sphere (0 : Fin (n + 1) → ℝ) 1))))
      (x := 0) (y := 1)
    simpa using this
  · intro h
    exact congrArg (Quot.mk _) (ContinuousMap.ext fun p ↦ h p.1 p.2)

/-- Catalogue: ht-def-obstruction-cochain. -/
theorem obstructionCochain_restrict {Y : Type v} [TopologicalSpace Y] {n : ℕ} (g : C(X, Y))
    (j : cell C (n + 1)) :
    obstructionCochain C (g.restrict (skeletonLT C (n + 1 : ℕ))) j =
      Quot.mk _ (ContinuousMap.const _ (g (map (n + 1) j 0))) := by
  refine Quot.sound ⟨{
    toFun := fun q ↦ g (map (n + 1) j ((1 - (q.1 : ℝ)) • (q.2 : Fin (n + 1) → ℝ)))
    continuous_toFun := g.continuous.comp ((continuousOn (n + 1) j).comp_continuous
      (by fun_prop) fun q ↦ mem_closedBall_zero_iff.2 (by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 q.2.2, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
        linarith [q.1.2.1]))
    map_zero_left := fun p ↦ by simp; rfl
    map_one_left := fun p ↦ by simp }⟩

/-- Catalogue: ht-def-obstruction-cochain. -/
theorem obstructionCochain_eq_const_of_extends {Y : Type v} [TopologicalSpace Y] {n : ℕ}
    (f : C(skeletonLT C (n + 1 : ℕ), Y)) (g : C(skeletonLT C (n + 2 : ℕ), Y))
    (hle : (skeletonLT C (n + 1 : ℕ) : Set X) ⊆ skeletonLT C (n + 2 : ℕ))
    (hg : g.comp ⟨Set.inclusion hle, continuous_inclusion hle⟩ = f) (j : cell C (n + 1)) :
    ∃ y, obstructionCochain C f j = Quot.mk _ (ContinuousMap.const _ y) := by
  subst hg
  have hsub : closedCell (n + 1) j ⊆ skeletonLT C (n + 2 : ℕ) := by
    rw [show ((n + 2 : ℕ) : ℕ∞) = (n + 1 : ℕ) + 1 by norm_cast]
    exact closedCell_subset_skeletonLT (n + 1) j
  have hmem (t : I) (p : Metric.sphere (0 : Fin (n + 1) → ℝ) 1) :
      map (n + 1) j ((1 - (t : ℝ)) • (p : Fin (n + 1) → ℝ)) ∈ skeletonLT C (n + 2 : ℕ) :=
    hsub ⟨_, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 t.2.2)]
      linarith [t.2.1]), rfl⟩
  refine ⟨g ⟨map (n + 1) j 0, by simpa using hmem 1 ⟨fun _ ↦ 1,
    mem_sphere_zero_iff_norm.2 (by simp [pi_norm_const])⟩⟩, Quot.sound ⟨{
    toFun := fun q ↦ g ⟨_, hmem q.1 q.2⟩
    continuous_toFun := g.continuous.comp (((continuousOn (n + 1) j).comp_continuous
      (by fun_prop) fun q ↦ mem_closedBall_zero_iff.2 (by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 q.2.2, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
        linarith [q.1.2.1])).subtype_mk _)
    map_zero_left := fun p ↦ by simp
    map_one_left := fun p ↦ by simp }⟩⟩

end Cochain

end ObstructionTheory.Sanity
