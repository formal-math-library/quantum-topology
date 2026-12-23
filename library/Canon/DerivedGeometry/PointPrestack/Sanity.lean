import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# Tests for the point

The point has exactly one point over every animated algebra and receives exactly one map from
every prestack.  The prestack without points receives no map from it, so is not final.

The canonical maps to the point form a cone over all maps of prestacks, are the terminal maps of
Mathlib's terminal objects, and merge the two sheets of the constant prestack with two points,
which is therefore neither final nor sent to the point by an isomorphism.  The map from `Spec k`
has a section through the identity point, as `pt = Spec k` requires.
-/

namespace DerivedGeometry.PointPrestackSanity

universe u

open CategoryTheory Simplicial Limits Opposite

variable (k : Type u) [CommRing k]

/-- Over every animated algebra there is exactly one point. -/
theorem existsUnique_point_over (A : (animatedAlgebras k) _⦋0⦌) :
    ∃! x : (Prestack.point k).points _⦋0⦌, (Prestack.point k).proj.app _ x = A :=
  ⟨A, rfl, fun _ h => h⟩

/-- The ground ring is a point of the point. -/
theorem exists_ground_point :
    ∃ x : (Prestack.point k).points _⦋0⦌,
      (Prestack.point k).proj.app _ x = animatedAlgebras.ofAlgebra (k := k) k :=
  ⟨animatedAlgebras.ofAlgebra (k := k) k, rfl⟩

variable {k}

/-- Every map to the point is the canonical one. -/
theorem eq_toPoint {Y : Prestack k} (g : Y ⟶ Prestack.point k) : g = Prestack.toPoint Y := by
  ext1
  ext1
  exact (Category.comp_id _).symm.trans (Prestack.Hom.points_proj g)

/-- The point is final: every prestack has exactly one map to it. -/
theorem exists_unique_map (Y : Prestack k) :
    ∃ f : Y ⟶ Prestack.point k, ∀ g : Y ⟶ Prestack.point k, g = f := by
  exact ⟨Prestack.toPoint Y, fun g => eq_toPoint g⟩

/-- The canonical map takes a point to the algebra it lies over. -/
theorem toPoint_points (Y : Prestack k) : Prestack.Hom.points (Prestack.toPoint Y) = Y.proj :=
  rfl

/-- In particular any two maps to the point agree. -/
theorem map_unique {Y : Prestack k} (f g : Y ⟶ Prestack.point k) : f = g := by
  obtain ⟨h, hh⟩ := exists_unique_map Y
  exact (hh f).trans (hh g).symm

/-- A prestack without points is not final: the point does not map to it. -/
theorem not_map_to_empty (Y : Prestack k) (hY : IsEmpty (Y.points _⦋0⦌)) :
    IsEmpty (Prestack.point k ⟶ Y) :=
  ⟨fun f => hY.false ((Prestack.Hom.points f).app _ (animatedAlgebras.ofAlgebra (k := k) k))⟩

/-- The prestack without points. -/
theorem exists_empty : ∃ Y : Prestack k, IsEmpty (Y.points _⦋0⦌) := by
  refine ⟨⟨Over.mk ((⊥ : (animatedAlgebras k).Subcomplex).ι), ?_⟩, ⟨fun x => x.2⟩⟩
  intro A B f hf
  cases hf with
  | @intro n i hn =>
    refine ⟨fun {g h} _ => ?_⟩
    exfalso
    refine (g.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm i, ?_⟩).2
    rw [SSet.mem_horn_iff_notMem_range]
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨j, hj, fun hr => ?_⟩
    obtain ⟨x, hx⟩ := hr
    fin_cases x
    exact hj hx.symm

/-- The canonical maps commute with every map of prestacks. -/
theorem comp_toPoint {Y Z : Prestack k} (f : Y ⟶ Z) :
    f ≫ Prestack.toPoint Z = Prestack.toPoint Y :=
  eq_toPoint _

/-- The canonical map of the point to itself is the identity. -/
theorem toPoint_point : Prestack.toPoint (Prestack.point k) = 𝟙 (Prestack.point k) :=
  (eq_toPoint _).symm

/-- The point is terminal in Mathlib's sense and the canonical maps are its terminal maps. -/
theorem exists_isTerminal : ∃ h : IsTerminal (Prestack.point k),
    ∀ Y : Prestack k, h.from Y = Prestack.toPoint Y :=
  ⟨IsTerminal.ofUniqueHom Prestack.toPoint fun _ g => eq_toPoint g, fun _ => eq_toPoint _⟩

/-- The canonical map of `Spec A` sends the identity point to `A`. -/
theorem toPoint_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Hom.points (Prestack.toPoint (Prestack.Spec A))).app _
      (Prestack.Spec.identityPoint A) = A :=
  Prestack.Spec.proj_identityPoint A

variable (k) in
/-- The canonical map of `Spec k` has a section, through the identity point of the ground ring. -/
theorem exists_section_toPoint_ground :
    ∃ s : Prestack.point k ⟶ Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) k),
      s ≫ Prestack.toPoint _ = 𝟙 _ ∧
      (Prestack.Hom.points s).app _ (animatedAlgebras.ofAlgebra (k := k) k) =
        Prestack.Spec.identityPoint _ := by
  let A : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := k) k
  obtain ⟨f, hf, hx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (Prestack.Spec A).property (𝟙 (animatedAlgebras k))
    animatedAlgebras.isStronglyInitial_ofAlgebra (Prestack.Spec.identityPoint A)
    (Prestack.Spec.proj_identityPoint A)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), map_unique _ _, hx⟩

variable (k) in
/-- The constant prestack with two points has two sheets over the point, distinct and both sent
to the identity by the canonical map. -/
theorem toPoint_two_sheets :
    twoPointPrestack.sect k false ≫ Prestack.toPoint _ = 𝟙 _ ∧
      twoPointPrestack.sect k true ≫ Prestack.toPoint _ = 𝟙 _ ∧
      twoPointPrestack.sect k false ≠ twoPointPrestack.sect k true := by
  refine ⟨map_unique _ _, map_unique _ _, fun h => ?_⟩
  have h0 : (nerveEquiv.symm (Discrete.mk (ULift.up false)) :
      (nerve (Discrete (ULift.{u + 1} Bool))) _⦋0⦌) =
        nerveEquiv.symm (Discrete.mk (ULift.up true)) :=
    congrArg (fun f : Prestack.point k ⟶ twoPointPrestack k =>
      ((Prestack.Hom.points f).app (op ⦋0⦌)
        (animatedAlgebras.ofAlgebra (k := k) k)).2) h
  exact absurd (congrArg (fun d => d.as.down) (nerveEquiv.symm.injective h0)) Bool.false_ne_true

variable (k) in
/-- A prestack with two points over every algebra is not the point: its canonical map has no
inverse. -/
theorem not_isIso_toPoint_twoPoints : ¬ IsIso (Prestack.toPoint (twoPointPrestack k)) := by
  intro h
  obtain ⟨h0, h1, hne⟩ := toPoint_two_sheets k
  exact hne ((cancel_mono (Prestack.toPoint (twoPointPrestack k))).1 (h0.trans h1.symm))

end DerivedGeometry.PointPrestackSanity
