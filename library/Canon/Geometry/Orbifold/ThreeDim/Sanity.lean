import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.Geometry.Orbifold.ThreeDim
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Shell
import Canon.Lemmas.ComplementaryLemmas.ProjectiveThree.BallNeighbourhood
import Canon.Lemmas.ComplementaryLemmas.ProjectiveThree.TwoSidedPlane
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Topology.InvolutionCover
import Canon.Manifold3.Irreducible.Sanity
import Canon.Published2.ProjectiveSpace.Orientation

/-!
# Tests for irreducible three-orbifolds

* `isIrreducible_iff_of_isManifold`: a three-manifold is irreducible as an orbifold exactly when it
  is irreducible and `P²`-irreducible in the usual terminology, that is, when every two-sphere
  bounds a ball and there is no two-sided projective plane.  This is the remark of the source.
* `isIrreducible_iff_of_orientation`: for an orientable three-manifold the usual notion is enough.
* The three-sphere and projective three-space are irreducible; the product of the circle and the
  two-sphere is not.
-/

namespace ComplementaryLemmas.ThreeOrbifold

open Set Metric Topology TopologicalSpace ComplementaryLemmas.FreeChart ComplementaryLemmas.Shell

universe u

variable {X : Type u} [TopologicalSpace X] {A : Orbifold 3 X} {D S : Set X}

/-- In a manifold an elliptic three-ball is an embedded ball with a neighbourhood that is a ball. -/
theorem isEllipticBall_iff_of_isManifold (hA : A.IsManifold) :
    A.IsEllipticBall 3 D S ↔ ∃ g : ball (0 : E 3) 2 → X, IsOpenEmbedding g ∧
      D = g '' {y | ‖(y : E 3)‖ ≤ 1} ∧ S = g '' {y | ‖(y : E 3)‖ = 1} := by
  have hcoord : ∀ v : E 3, ∀ i : Fin 3, 3 ≤ i.val → v i = 0 := fun v i hi => absurd i.2 hi.not_gt
  constructor
  · rintro ⟨-, c, hc, hsource, hlin, -, rfl, rfl⟩
    have hfree := isotropy_eq_bot hA hc
    obtain ⟨source, group, hfin, hmem, heff, proj, hproj, hopen, hiff⟩ := c
    obtain rfl : source = ⟨ball 0 2, isOpen_ball⟩ := SetLike.coe_injective hsource
    have h1 : ∀ g ∈ group, g = 1 := fun g hg => by
      obtain ⟨L, hL, -⟩ := hlin g hg
      exact isotropy_eq_bot_iff.1 (hfree ⟨0, mem_ball_self two_pos⟩) g hg
        (Subtype.ext ((hL _).trans (map_zero L)))
    refine ⟨proj, .of_continuous_injective_isOpenMap hproj (fun x y h => ?_) hopen, ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := (hiff x y).1 h
      rw [h1 g hg]
      rfl
    · exact congrArg (proj '' ·) (ext fun y => and_iff_left (hcoord _))
    · exact congrArg (proj '' ·) (ext fun y => and_iff_left (hcoord _))
  · rintro ⟨g, hg, rfl, rfl⟩
    refine ⟨le_rfl, freeChart ⟨ball 0 2, isOpen_ball⟩ g hg, (isChart_iff hA).2 isotropy_freeChart,
      rfl, fun k hk => ⟨.refl ℝ _, fun y => by rw [Subgroup.mem_bot.1 hk]; rfl,
        fun v hv => hcoord _⟩, fun k hk _ => Subgroup.mem_bot.1 hk, ?_, ?_⟩
    · exact congrArg (g '' ·) (ext fun y => (and_iff_left (hcoord _)).symm)
    · exact congrArg (g '' ·) (ext fun y => (and_iff_left (hcoord _)).symm)

/-- In a manifold a two-sided elliptic surface is a sphere or a projective plane, with a product
neighbourhood. -/
theorem isEllipticShell_iff_of_isManifold (hA : A.IsManifold) :
    A.IsEllipticShell S ↔ ∃ f : shell → X, Continuous f ∧ IsOpenMap f ∧
      (Function.Injective f ∨ ∀ y z, f y = f z ↔ z.1 = y.1 ∨ z.1 = -y.1) ∧
        S = f '' {y | ‖(y : E 3)‖ = 1} := by
  constructor
  · rintro ⟨c, hc, hsource, hlin, rfl⟩
    have hfree := isotropy_eq_bot hA hc
    obtain ⟨source, group, hfin, hmem, heff, proj, hproj, hopen, hiff⟩ := c
    obtain rfl : source = shell := SetLike.coe_injective hsource
    refine ⟨proj, hproj, hopen, ?_, rfl⟩
    have hfix : ∀ g ∈ group, ∀ y, g y = y → g = 1 := fun g hg y =>
      isotropy_eq_bot_iff.1 (hfree y) g hg
    have h1 : ∀ g ∈ group, g ≠ 1 → ∀ y, (g y : E 3) = -y := by
      intro g hg hne
      obtain ⟨L, hL⟩ := hlin g hg
      obtain ⟨v, hv, hLv⟩ := exists_apply_apply_eq L
      have hgg : g * g = 1 := hfix _ (group.mul_mem hg hg) ⟨v, mem_shell_of_norm_eq_one hv⟩
        (Subtype.ext ((hL _).trans ((congrArg L (hL _)).trans hLv)))
      have hsq : ∀ u : E 3, ‖u‖ = 1 → L (L u) = u := fun u hu => by
        have h := congrArg Subtype.val
          (DFunLike.congr_fun hgg (⟨u, mem_shell_of_norm_eq_one hu⟩ : shell))
        exact (congrArg L (hL _)).symm.trans ((hL _).symm.trans h)
      have hsq' : ∀ u : E 3, L (L u) = u := fun u => by
        rcases eq_or_ne u 0 with rfl | hu
        · rw [map_zero, map_zero]
        · have h := hsq (‖u‖⁻¹ • u) (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)])
          rw [map_smul, map_smul] at h
          exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hu)) h
      intro y
      rw [hL]
      exact apply_eq_neg L hsq' (fun u hu h => hne (hfix g hg ⟨u, mem_shell_of_norm_eq_one hu⟩
        (Subtype.ext ((hL _).trans h)))) y
    by_cases hbot : ∀ g ∈ group, g = 1
    · refine Or.inl fun x y h => ?_
      obtain ⟨g, hg, rfl⟩ := (hiff x y).1 h
      rw [hbot g hg]
      rfl
    · push Not at hbot
      obtain ⟨g₀, hg₀, hne⟩ := hbot
      refine Or.inr fun y z => (hiff y z).trans ⟨?_, ?_⟩
      · rintro ⟨g, hg, rfl⟩
        by_cases h : g = 1
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (h1 g hg h y)
      · rintro (h | h)
        · exact ⟨1, group.one_mem, Subtype.ext h.symm⟩
        · exact ⟨g₀, hg₀, Subtype.ext ((h1 g₀ hg₀ hne y).trans h.symm)⟩
  · rintro ⟨f, hf, hfo, h | h, rfl⟩
    · exact ⟨freeChart shell f (.of_continuous_injective_isOpenMap hf h hfo),
        (isChart_iff hA).2 isotropy_freeChart, rfl,
        fun g hg => ⟨.refl ℝ _, fun y => by rw [Subgroup.mem_bot.1 hg]; rfl⟩, rfl⟩
    · refine ⟨antipodalChart f hf hfo h, (isChart_iff hA).2 fun y => isotropy_eq_bot_iff.2 ?_, rfl,
        ?_, rfl⟩
      · rintro g (rfl | rfl) hy
        · rfl
        · exact absurd hy (antipode_ne y)
      · rintro g (rfl | rfl)
        · exact ⟨.refl ℝ _, fun y => rfl⟩
        · exact ⟨.neg ℝ, fun y => rfl⟩

/-- A suborbifold of a manifold is a manifold. -/
theorem isManifold_of_isInducedStructure {n d : ℕ} {A : Orbifold n X} (hA : A.IsManifold)
    {B : Orbifold d S} (h : A.IsInducedStructure d S B) : B.IsManifold := by
  obtain ⟨⟨hd, -⟩, h⟩ := h
  refine isManifold_of_forall_exists fun s => ?_
  obtain ⟨c, e, hc, he, ⟨x, rfl⟩, -, φ, hφ, -, -, -, -, hgroup⟩ := h s
  have hinj : Function.Injective φ := fun y z hyz => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have h1 := hφ y ⟨i, i.2.trans_le hd⟩
    rw [hyz, hφ, dif_pos i.2, dif_pos i.2] at h1
    exact h1.symm
  refine ⟨e, he, x, rfl, isotropy_eq_bot_iff.2 fun g' hg' hx => ?_⟩
  obtain ⟨g, hg, hgφ⟩ := hgroup g' hg'
  have h1 := isotropy_eq_bot_iff.1 (isotropy_eq_bot hA hc (φ x)) g hg
    ((hgφ x).symm.trans (congrArg φ hx))
  exact Homeomorph.ext fun z => hinj ((hgφ z).trans (by rw [h1]; rfl))

/-- **The remark of the source.**  A three-manifold is irreducible as an orbifold exactly when it is
irreducible and `P²`-irreducible in the usual terminology: every two-sphere in it bounds a ball, and
it contains no two-sided projective plane. -/
theorem isIrreducible_iff_of_isManifold (hA : A.IsManifold) :
    A.IsIrreducible ↔ Manifold3.IsIrreducible X ∧ ¬ ∃ f : shell → X, Continuous f ∧ IsOpenMap f ∧
      ∀ y z, f y = f z ↔ z.1 = y.1 ∨ z.1 = -y.1 := by
  have := A.t2Space
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · have hf := hc.comp isOpenEmbedding_polar
      have hS : (range fun x => c (x, 0)) = (c ∘ polar) '' {y | ‖(y : E 3)‖ = 1} := by
        rw [image_comp, image_polar, ← range_comp]
        rfl
      obtain ⟨D, hD⟩ := hb _ ((isEllipticShell_iff_of_isManifold hA).2
        ⟨_, hf.continuous, hf.isOpenMap, Or.inl hf.injective, hS⟩)
      obtain ⟨g, hg, -, hS'⟩ := (isEllipticBall_iff_of_isManifold hA).1 hD
      exact hS' ▸ boundsBall_image hg
    · rintro ⟨f, hf, hfo, h⟩
      obtain ⟨D, hD⟩ := hb _ ((isEllipticShell_iff_of_isManifold hA).2 ⟨f, hf, hfo, Or.inr h, rfl⟩)
      obtain ⟨g, hg, -, hS⟩ := (isEllipticBall_iff_of_isManifold hA).1 hD
      exact image_ne_of_antipodal hf h hg hS
  · rintro ⟨hX, hP⟩
    refine ⟨fun S B hB => isGood_of_isManifold (isManifold_of_isInducedStructure hA hB),
      fun S hS => ?_⟩
    obtain ⟨f, hf, hfo, h | h, rfl⟩ := (isEllipticShell_iff_of_isManifold hA).1 hS
    · obtain ⟨c, hc, hc0⟩ := exists_cylinder
      have hfc := (IsOpenEmbedding.of_continuous_injective_isOpenMap hf h hfo).comp hc
      obtain ⟨g, hg, hgS⟩ :=
        ProjectiveThree.exists_isOpenEmbedding_ball_of_boundsBall hfc (hX _ hfc) one_lt_two
      refine ⟨_, (isEllipticBall_iff_of_isManifold hA).2 ⟨g, hg, rfl, hgS.symm ▸ ?_⟩⟩
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, congrArg f (Subtype.ext (hc0 _))⟩
      · rintro ⟨x, rfl⟩
        exact ⟨c (x, 0), by
          change ‖(c (x, 0) : E 3)‖ = 1
          rw [hc0, mem_sphere_zero_iff_norm.1 x.2], rfl⟩
    · exact absurd ⟨f, hf, hfo, h⟩ hP

/-- An orientable three-manifold is irreducible as an orbifold exactly when every two-sphere in it
bounds a ball. -/
theorem isIrreducible_iff_of_orientation {X : Type} [TopologicalSpace X] {A : Orbifold 3 X}
    (hA : A.IsManifold) (o : TopManifold.Orientation 3 X) :
    A.IsIrreducible ↔ Manifold3.IsIrreducible X := by
  have := A.t2Space
  rw [isIrreducible_iff_of_isManifold hA]
  refine and_iff_left ?_
  rintro ⟨f, hf, hfo, h⟩
  let i : {y : E 3 // 1 / 2 < ‖y‖ ∧ ‖y‖ < 2} ≃ₜ shell :=
    .subtype (.refl _) fun y => by
      rw [one_div]
      rfl
  exact ProjectiveThree.not_isOpenMap_of_apply_eq_iff o (hf.comp i.continuous)
    (fun y z => h (i y) (i z)) (hfo.comp i.isOpenMap)

section Examples

/-- Euclidean four-space has dimension four. -/
local instance : Fact (Module.finrank ℝ (E 4) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The three-sphere is irreducible. -/
theorem isIrreducible_threeSphere :
    Orbifold.IsIrreducible (manifoldAtlas (sphere (0 : E 4) 1) (H := E 3)) := by
  obtain ⟨o, -⟩ := Published3.exists_orientation_eq_relChainClass finrank_euclideanSpace_fin
    three_ne_zero (Manifold.sphereOrientation 3)
  exact (isIrreducible_iff_of_orientation isManifold_manifoldAtlas o).2 fun c hc =>
    Manifold3.exists_ball_of_bicollar_sphere hc

/-- Every bicollared sphere in projective three-space bounds a ball. -/
theorem isIrreducible_finRealProjectiveSpace :
    Manifold3.IsIrreducible (FinRealProjectiveSpace 3) := by
  have : PreconnectedSpace (sphere (0 : E (3 + 1)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1)
  refine Manifold3.isIrreducible_of_regular_covering (p := FinRealProjectiveSpace.proj 3)
    (isCoveringMap_of_involution (FinRealProjectiveSpace.continuous_proj 3)
      (FinRealProjectiveSpace.surjective_proj 3) continuous_neg neg_involutive
      (fun x => (ne_neg_of_mem_unit_sphere ℝ x).symm) fun a b => by
        rw [eq_comm, FinRealProjectiveSpace.proj_eq_proj_iff])
    (FinRealProjectiveSpace.surjective_proj 3) (fun a b hab => ?_)
    fun c hc => Manifold3.exists_ball_of_bicollar_sphere hc
  rcases FinRealProjectiveSpace.proj_eq_proj_iff.1 hab with rfl | rfl
  · exact ⟨.refl _, rfl, rfl⟩
  · exact ⟨.neg _, funext fun x => FinRealProjectiveSpace.proj_eq_proj_iff.2 (Or.inr rfl),
      neg_neg b⟩

/-- Projective three-space is irreducible, although it contains one-sided projective planes. -/
theorem isIrreducible_realProjectiveSpace :
    Orbifold.IsIrreducible (manifoldAtlas (FinRealProjectiveSpace 3) (H := E 3)) := by
  obtain ⟨o, -⟩ := Published3.exists_orientation_eq_relChainClass finrank_euclideanSpace_fin
    three_ne_zero (Published2.ProjectiveSpace.orientation 3 (by decide))
  exact (isIrreducible_iff_of_orientation isManifold_manifoldAtlas o).2
    isIrreducible_finRealProjectiveSpace

/-- The product of the circle and the two-sphere is not irreducible. -/
theorem not_isIrreducible_circle_prod_sphere :
    ∃ A : Orbifold 3 (Circle × sphere (0 : E 3) 1), A.IsManifold ∧ ¬ A.IsIrreducible := by
  have : Fact (Module.finrank ℝ (E 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e : (E 1 × E 2) ≃L[ℝ] E 3 := .ofFinrankEq (by simp)
  let _ : ChartedSpace (E 3) (ModelProd (E 1) (E 2)) :=
    e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ := ChartedSpace.comp (E 3) (ModelProd (E 1) (E 2)) (Circle × sphere (0 : E 3) 1)
  refine ⟨manifoldAtlas _ (H := E 3), isManifold_manifoldAtlas, fun h => ?_⟩
  refine Manifold3.not_isIrreducible_circle_prod_sphere
    (((isIrreducible_iff_of_isManifold isManifold_manifoldAtlas).1 h).1.of_homeomorph
      ((Homeomorph.refl _).prodCongr (.setCongr ?_)))
  ext x
  exact mem_sphere_zero_iff_norm

end Examples

end ComplementaryLemmas.ThreeOrbifold
