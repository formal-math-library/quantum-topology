/-
Tests for the peripheral structure.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.HeisenbergCollar
import Canon.Lemmas.FundamentalGroup.PantsCircle
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.TopManifold.Corner
import Canon.Manifold3.Models.SolidTorus

/-!
# Tests for the peripheral structure

Properties: the members of the peripheral structure are the sets of the subgroups carried by the
boundary along all paths from one boundary point to the base point, and such a subgroup consists
of the classes of the loops of the boundary, conjugated by the path; every member is one full
conjugacy class of subgroups; boundary points in one path component of the boundary give the
same class, so a path-connected boundary gives at most one class, and an empty boundary none;
homeomorphisms and changes of base point carry peripheral structures to peripheral structures;
for a manifold with boundary in Mathlib's sense the boundary is Mathlib's.

Values: the 3-torus and Euclidean space (no boundary); the interval and the 3-ball (trivial
group); the annulus `S¹ × [0, 1]`, the thickened torus `T² × [0, 1]` and the solid torus, where
every boundary component carries the whole group; the product of a pair of pants with the
circle, a compact 3-manifold whose three boundary tori give three different classes; a collar
over the Heisenberg nilmanifold, a 4-manifold whose two boundary components give two different
classes, one of them with more than one member.
-/

namespace FundamentalGroup

open unitInterval

open scoped Manifold

section Properties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) [NeZero n]

/-- Property: the members of the peripheral structure are the sets of the subgroups carried by the
boundary along all paths from one boundary point to the base point, for the boundary points that
can be joined to the base point. -/
theorem mem_peripheralStructure_iff_paths (x : X) (S : Set (Subgroup (FundamentalGroup X x))) :
    S ∈ peripheralStructureB n X x ↔ ∃ a : TopManifold.boundary n X, Nonempty (Path (a : X) x) ∧
      S = {K | ∃ γ : Path (a : X) x, K = peripheralSubgroupB (TopManifold.boundary n X) a γ} :=
  mem_peripheralClasses_iff

/-- Property, without helpers: a set `S` of subgroups belongs to the peripheral structure exactly
when, for some boundary point `a` that can be joined to the base point, `S` consists of the
subgroups `{[γ⁻¹ · l · γ] | l a loop of the boundary at a}`, one for each path `γ` from `a` to
the base point. -/
theorem mem_peripheralStructure_iff_loops (x : X) (S : Set (Subgroup (FundamentalGroup X x))) :
    S ∈ peripheralStructureB n X x ↔ ∃ a : TopManifold.boundary n X, Nonempty (Path (a : X) x) ∧
      ∀ K : Subgroup (FundamentalGroup X x), K ∈ S ↔ ∃ γ : Path (a : X) x,
        ∀ g : FundamentalGroup X x, g ∈ K ↔ ∃ l : Path a a,
          g = fromPath (Path.Homotopic.Quotient.mk
            (γ.symm.trans ((l.map continuous_subtype_val).trans γ))) := by
  rw [mem_peripheralStructure_iff_paths]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have key : ∀ K : Subgroup (FundamentalGroup X x),
      (∃ γ : Path (a : X) x, K = peripheralSubgroupB (TopManifold.boundary n X) a γ) ↔
      ∃ γ : Path (a : X) x, ∀ g : FundamentalGroup X x, g ∈ K ↔ ∃ l : Path a a,
        g = fromPath (Path.Homotopic.Quotient.mk
          (γ.symm.trans ((l.map continuous_subtype_val).trans γ))) := by
    intro K
    refine exists_congr fun γ => ?_
    constructor
    · rintro rfl g
      exact mem_peripheralSubgroup_iff_exists_loop _ a γ g
    · intro h
      ext g
      rw [h g, mem_peripheralSubgroup_iff_exists_loop]
  constructor
  · rintro rfl K
    exact key K
  · intro h
    ext K
    rw [h K]
    exact (key K).symm

/-- Property: each member of the peripheral structure is closed under conjugation. -/
theorem map_conj_mem_of_mem (x : X) (S : Set (Subgroup (FundamentalGroup X x)))
    (hS : S ∈ peripheralStructureB n X x) (K : Subgroup (FundamentalGroup X x)) (hK : K ∈ S)
    (g : FundamentalGroup X x) : K.map (MulAut.conj g).toMonoidHom ∈ S :=
  map_conj_mem_of_mem_peripheralClasses hS hK g

/-- Property: any two subgroups in one member of the peripheral structure are conjugate, and a
member is never empty: the members are conjugacy classes of subgroups. -/
theorem exists_conj_of_mem (x : X) (S : Set (Subgroup (FundamentalGroup X x)))
    (hS : S ∈ peripheralStructureB n X x) :
    S.Nonempty ∧ ∀ K ∈ S, ∀ K' ∈ S, ∃ g : FundamentalGroup X x,
      K' = K.map (MulAut.conj g).toMonoidHom :=
  ⟨nonempty_of_mem_peripheralClasses hS,
    fun _ hK _ hK' => exists_eq_map_conj_of_mem_peripheralClasses hS hK hK'⟩

/-- Property: one class for each path component of the boundary.  If two boundary points are
joined by a path in the boundary, then the subgroups that they carry along any paths to the base
point lie in the same member of the peripheral structure. -/
theorem eq_of_joined_of_mem (x : X) {a a' : TopManifold.boundary n X} (h : Joined a a')
    (γ : Path (a : X) x) (γ' : Path (a' : X) x) (S S' : Set (Subgroup (FundamentalGroup X x)))
    (hS : S ∈ peripheralStructureB n X x) (hS' : S' ∈ peripheralStructureB n X x)
    (hK : peripheralSubgroupB (TopManifold.boundary n X) a γ ∈ S)
    (hK' : peripheralSubgroupB (TopManifold.boundary n X) a' γ' ∈ S') : S = S' := by
  have key : ∀ T : Set (Subgroup (FundamentalGroup X x)), T ∈ peripheralStructureB n X x →
      ∀ K ∈ T, T = {K' | ∃ g : FundamentalGroup X x,
        K' = K.map (MulAut.conj g).toMonoidHom} := by
    intro T hT K hK
    ext K'
    constructor
    · intro hK'
      exact exists_eq_map_conj_of_mem_peripheralClasses hT hK hK'
    · rintro ⟨g, rfl⟩
      exact map_conj_mem_of_mem_peripheralClasses hT hK g
  rw [key S hS _ hK, key S' hS' _ hK']
  exact setOf_conj_peripheralSubgroup_of_joined _ h.some γ γ'

/-- Property: a path-connected boundary gives at most one class. -/
theorem subsingleton_peripheralStructure_of_pathConnected (x : X)
    [PathConnectedSpace (TopManifold.boundary n X)] : (peripheralStructureB n X x).Subsingleton := by
  rintro S ⟨a, γ, rfl⟩ S' hS'
  rw [peripheralStructure_eq, peripheralClasses_eq_singleton_of_isPathConnected a γ] at hS'
  exact hS'.symm

/-- Property: a space without boundary points has the empty peripheral structure. -/
theorem peripheralStructure_eq_empty_of_boundary_eq_empty (h : TopManifold.boundary n X = ∅)
    (x : X) : peripheralStructureB n X x = ∅ :=
  peripheralStructure_eq_empty n h x

/-- Property: boundary points that cannot be joined to the base point contribute nothing. -/
theorem peripheralStructure_eq_empty_of_not_joined (x : X)
    (h : ∀ a ∈ TopManifold.boundary n X, ¬ Joined a x) : peripheralStructureB n X x = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, γ, -⟩
  exact h a a.2 ⟨γ⟩

/-- Property: a homeomorphism `h` carries the peripheral structure of `X` at `x` onto the
peripheral structure of `Y` at `h x`. -/
theorem image_peripheralStructure_of_homeomorph (h : X ≃ₜ Y) (x : X) :
    (fun S => (fun K : Subgroup (FundamentalGroup X x) => K.map (map (h : C(X, Y)) x)) '' S) ''
      peripheralStructureB n X x = peripheralStructureB n Y (h x) :=
  image_peripheralStructure_homeomorph n h x

/-- Property: the change of base point along a path carries the peripheral structure at its
initial point onto the peripheral structure at its end point. -/
theorem image_peripheralStructure_of_path {x y : X} (δ : Path x y) :
    (fun S => (fun K : Subgroup (FundamentalGroup X x) =>
      K.map (fundamentalGroupMulEquivOfPath δ).toMonoidHom) '' S) ''
      peripheralStructureB n X x = peripheralStructureB n X y :=
  image_peripheralStructure_path n δ

/-- Property: for a manifold with boundary in Mathlib's sense, charted over the half-space, the
peripheral structure is the set of the classes determined by Mathlib's boundary. -/
theorem peripheralStructure_eq_peripheralClasses_modelBoundary (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (x : M) :
    peripheralStructureB n M x = peripheralClassesB ((𝓡∂ n).boundary M) x := by
  rw [peripheralStructure_eq, TopManifold.boundary_eq_modelBoundary]

end Properties

section Examples

/-- Value: the 3-torus is closed, so its peripheral structure is empty. -/
theorem peripheralStructure_threeTorus (x : (Circle × Circle) × Circle) :
    peripheralStructureB 3 ((Circle × Circle) × Circle) x = ∅ :=
  peripheralStructure_eq_empty 3 TopManifold.boundary_torus_prod_circle x

/-- Value: Euclidean space has no boundary, so its peripheral structure is empty. -/
theorem peripheralStructure_euclideanSpace (x : EuclideanSpace ℝ (Fin 3)) :
    peripheralStructureB 3 (EuclideanSpace ℝ (Fin 3)) x = ∅ :=
  peripheralStructure_eq_empty 3 TopManifold.boundary_euclideanSpace x

/-- Value: the interval has trivial fundamental group and two boundary points, which both give
the class of the trivial subgroup. -/
theorem peripheralStructure_unitInterval (x : I) : peripheralStructureB 1 I x = {{⊥}} := by
  have := simplyConnectedSpace_unitInterval
  refine peripheralStructure_of_subsingleton_group 1 ?_ x
  rw [TopManifold.boundary_unitInterval]
  exact Set.insert_nonempty 0 {1}

/-- Value: the 3-ball has trivial fundamental group, and its boundary sphere gives the class of
the trivial subgroup. -/
theorem peripheralStructure_closedBall (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    peripheralStructureB 3 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) x = {{⊥}} := by
  have := Metric.simplyConnectedSpace_closedBall (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one
  refine peripheralStructure_of_subsingleton_group 3 ?_ x
  rw [TopManifold.boundary_closedBall]
  exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩

/-- Value: both boundary circles of the annulus `S¹ × [0, 1]` carry the whole fundamental group,
so the peripheral structure is the single class of the whole group. -/
theorem peripheralStructure_annulus (x : Circle × I) :
    peripheralStructureB 2 (Circle × I) x = {{⊤}} :=
  peripheralStructure_prod_unitInterval 2 TopManifold.boundary_circle_prod_unitInterval x

/-- Value: the thickened torus `T² × [0, 1]`, a compact 3-manifold with incompressible boundary,
has two boundary tori, which give the same class, that of the whole group. -/
theorem peripheralStructure_thickenedTorus (x : (Circle × Circle) × I) :
    peripheralStructureB 3 ((Circle × Circle) × I) x = {{⊤}} :=
  peripheralStructure_prod_unitInterval 3 TopManifold.boundary_torus_prod_unitInterval x

/-- The fundamental group of the thickened torus is not trivial. -/
theorem bot_ne_top_thickenedTorus (x : (Circle × Circle) × I) :
    (⊥ : Subgroup (FundamentalGroup ((Circle × Circle) × I) x)) ≠ ⊤ := by
  obtain ⟨⟨u, v⟩, t⟩ := x
  have := simplyConnectedSpace_unitInterval
  have hnt : Nontrivial (FundamentalGroup Circle u) :=
    (Circle.fundamentalGroupEquiv u).toEquiv.nontrivial
  have h2 : Nontrivial (FundamentalGroup (Circle × Circle) (u, v)) :=
    (prodMulEquiv u v).toEquiv.nontrivial
  have h3 : Nontrivial (FundamentalGroup ((Circle × Circle) × I) ((u, v), t)) :=
    (fstMulEquiv (u, v) t).toEquiv.nontrivial
  exact bot_ne_top

/-- Non-example: the class of the trivial subgroup is not in the peripheral structure of the
thickened torus. -/
theorem singleton_bot_notMem_peripheralStructure_thickenedTorus (x : (Circle × Circle) × I) :
    ({⊥} : Set (Subgroup (FundamentalGroup ((Circle × Circle) × I) x))) ∉
      peripheralStructureB 3 ((Circle × Circle) × I) x := by
  rw [peripheralStructure_thickenedTorus, Set.mem_singleton_iff, Set.singleton_eq_singleton_iff]
  exact bot_ne_top_thickenedTorus x

/-- Value: the boundary torus of the solid torus `D² × S¹` carries the whole fundamental group,
so the peripheral structure is the single class of the whole group. -/
theorem peripheralStructure_solidTorus (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    peripheralStructureB 3 (Metric.closedBall (0 : ℂ) 1 × Circle) x = {{⊤}} := by
  have hD : SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  rw [peripheralStructure_eq, TopManifold.boundary_solidTorus]
  apply peripheralClasses_eq_top_of_homeomorph (Homeomorph.prodComm _ _)
  have himg : (Homeomorph.prodComm (Metric.closedBall (0 : ℂ) 1) Circle) ''
      {p | ‖(p.1 : ℂ)‖ = 1} = Set.univ ×ˢ {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext ⟨w, z⟩
    constructor
    · rintro ⟨p, hp, hpz⟩
      have hz : z = p.1 := (congrArg Prod.snd hpz).symm
      exact ⟨trivial, by rw [Set.mem_ofPred_eq, hz]; exact hp⟩
    · rintro ⟨-, hz⟩
      exact ⟨(z, w), hz, rfl⟩
  rw [himg]
  exact peripheralClasses_univ_prod ⟨⟨1, by simp⟩, by simp⟩ _

/-- Value on a 3-manifold with boundary in Mathlib's sense: for the solid torus charted over the
half-space the peripheral structure is again the single class of the whole group. -/
theorem peripheralStructure_manifold_solidTorus (x : Manifold3.SolidTorus) :
    peripheralStructureB 3 Manifold3.SolidTorus x = {{⊤}} :=
  peripheralStructure_eq_top_of_homeomorph 3 Manifold3.SolidTorus.toComplexModel x
    (peripheralStructure_solidTorus _)

/-- Example in dimension 3 with three classes.  Let `P` be the pair of pants, the closed disc of
radius `3` in the plane with the open discs of radius `1/2` about `1` and `-1` removed.  The
product `P × S¹` is compact, its boundary consists of the three tori over the bounding circles of
`P`, and they give three different classes: the peripheral structure has exactly three elements,
at every base point. -/
theorem ncard_peripheralStructure_pants_prod_circle
    (x : {z : ℂ // ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖} × Circle) :
    CompactSpace ({z : ℂ // ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖} × Circle) ∧
      (∀ p : {z : ℂ // ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖} × Circle,
        p ∈ TopManifold.boundary 3 _ ↔
          ‖(p.1 : ℂ)‖ = 3 ∨ ‖(p.1 : ℂ) - 1‖ = 1 / 2 ∨ ‖(p.1 : ℂ) + 1‖ = 1 / 2) ∧
      (peripheralStructureB 3 _ x).ncard = 3 :=
  have := PantsCircle.compactSpace_pants
  ⟨inferInstance, PantsCircle.mem_boundary_iff, PantsCircle.ncard_peripheralStructure x⟩

/-- Example with two classes, and with a peripheral subgroup that is not normal.  Let `r` be the
orbit relation of the integral Heisenberg group acting on `ℝ³` by
`(x, y, z) ↦ (x + a, y + b, z + c + a y)`, let `N = ℝ³ / r` be the Heisenberg nilmanifold, and
let `T` be the tube around the circle covered by the first coordinate axis given by `|y| < 1/4`
and `|z - x y| < 1/4`.  The open subset of `N × [0, 1]` that consists of `N × [0, 1)` and of
`T × {1}` is a 4-manifold with two boundary components.  They give two different classes, and
the class of the top has more than one member: conjugation matters. -/
theorem exists_ne_not_subsingleton_mem_peripheralStructure_collar
    (r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop)
    (hr : ∀ p q, r p q ↔ ∃ a b c : ℤ, p = (q.1 + a, q.2.1 + b, q.2.2 + c + a * q.2.1))
    (x₀ : {p : Quot r × I // p.2 = 1 →
      ∃ x y z : ℝ, p.1 = Quot.mk r (x, y, z) ∧ |y| < 1 / 4 ∧ |z - x * y| < 1 / 4})
    (hx₀ : x₀.1 = (Quot.mk r (0, 0, 0), 1)) :
    ∃ S₀ ∈ peripheralStructureB 4 _ x₀, ∃ S₁ ∈ peripheralStructureB 4 _ x₀,
      S₀ ≠ S₁ ∧ ¬ S₁.Subsingleton := by
  obtain rfl : r = (MulAction.orbitRel HeisenbergInt (ℝ × ℝ × ℝ)).r := by
    funext p q
    refine propext ((hr p q).trans ⟨?_, ?_⟩)
    · rintro ⟨a, b, c, h⟩
      exact ⟨⟨a, b, c⟩, h.symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨g.a, g.b, g.c, hg.symm⟩
  obtain rfl : x₀ = HeisenbergNilmanifold.top := Subtype.ext hx₀
  exact HeisenbergNilmanifold.exists_ne_not_subsingleton_mem_peripheralStructure_collar

end Examples

end FundamentalGroup
