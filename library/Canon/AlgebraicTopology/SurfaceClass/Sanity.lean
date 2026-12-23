/-
Tests for the homology classes carried by closed surfaces.
-/
import Canon.AlgebraicTopology.SurfaceClass
import Canon.AlgebraicTopology.SurfaceClass.Witnesses.TouchingTori
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.SingularHomology.SurfaceClassPieces
import Canon.Lemmas.SingularHomology.SphereClass
import Canon.Lemmas.SingularHomology.GenusTwoClass
import Canon.Lemmas.SingularHomology.StandardSurfaceClass
import Canon.Lemmas.SingularHomology.TorusClass
import Canon.Lemmas.SingularHomology.Basic

/-!
# Tests for `AlgebraicTopology.IsSurfaceClass`

Examples: the torus and its slices in a product, and the standard surface of genus two, which
carry a non-zero class; the connected closed orientable surfaces of every genus; the round sphere,
which in itself carries exactly the two generators of its second homology group and in Euclidean
space, where it bounds, the class `0`.
Properties: a set that carries a class is a compact Hausdorff surface; a closed surface that is
the whole space carries only primitive classes, so the torus carries neither `0` nor the double
of a class; the opposite class, disjoint unions, images under embeddings; the empty surface;
contractible ambient spaces; the class of a surface is the sum of the classes carried by the
pieces of a partition into open subsets.
Non-examples: a point, a segment of the real line, the real line, the plane (a surface that is
not compact), a closed disc (a surface with boundary), two spheres or two tori that touch at a
point (pinched surfaces).
-/

namespace AlgebraicTopology.SurfaceClassSanity

universe u

open CategoryTheory

variable {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

/-- Example. The torus `S¹ × S¹`, cut into eight triangles, carries a non-zero class of its
second homology group: its fundamental class. -/
theorem torus_carries_nonzero :
    ∃ α, α ≠ 0 ∧ IsSurfaceClass (Set.univ : Set (Circle × Circle)) α :=
  exists_isSurfaceClass_torus

/-- Example. In the product of the torus with the real line, the slice at height `t` carries a
non-zero class. -/
theorem torus_slice_carries_nonzero (t : ℝ) :
    ∃ α, α ≠ 0 ∧ IsSurfaceClass ((Set.univ : Set (Circle × Circle)) ×ˢ ({t} : Set ℝ)) α :=
  exists_isSurfaceClass_torus_prod_singleton t

/-- Example. The standard surface of genus two in `ℝ³`, cut into `32` triangles, carries a
non-zero class of its second homology group. -/
theorem genusTwo_carries_nonzero :
    ∃ α, α ≠ 0 ∧ IsSurfaceClass (Set.univ : Set (Surface.standard 2)) α := by
  obtain ⟨z, -, h⟩ := exists_isSurfaceClass_genusTwo
  have : Nonempty (Surface.standard 2) := ⟨genusTwoTriangle 1 0 (stdSimplex.vertex 0)⟩
  exact ⟨_, h.ne_zero_of_univ, h⟩

/-- Example. A subset of a space that is a connected closed orientable surface carries a class,
whatever its genus `g`. -/
theorem exists_isSurfaceClass_of_closed_surface {X : Type} [TopologicalSpace X] (S : Set X) (g : ℕ)
    (h : Surface.IsOfType S g 0 0) : ∃ α, IsSurfaceClass S α :=
  exists_isSurfaceClass_of_isOfType h

/-- Example. The second homology group of the unit sphere of `ℝ³` is infinite cyclic, and the
classes carried by the sphere, as a closed surface in itself, are exactly its two generators:
the classes of its two orientations. -/
theorem sphere_carries_exactly_generators :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ x, ∃ m : ℤ, x = m • g) ∧
        ∀ α, IsSurfaceClass (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) α ↔
          α = g ∨ α = -g :=
  exists_isSurfaceClass_sphere_iff

/-- Example. Inside `ℝ³` the unit sphere bounds the ball, and it carries the class `0`. -/
theorem sphere_in_space_carries_zero :
    IsSurfaceClass (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 := by
  obtain ⟨α, hα⟩ := exists_isSurfaceClass_range_of_isEmbedding
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 3)))
    Topology.IsEmbedding.subtypeVal
  have h0 : α = 0 := (subsingleton_singularHomology_of_contractibleSpace
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (by norm_num : (2 : ℕ) ≠ 0)
    (EuclideanSpace ℝ (Fin 3))).elim α 0
  have hr : Set.range (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Subtype.range_coe
  rw [h0] at hα
  exact hr ▸ hα

/-- Property. The class matters: the torus carries a class that the empty surface does not
carry. -/
theorem torus_class_not_carried_by_empty :
    ∃ α, IsSurfaceClass (Set.univ : Set (Circle × Circle)) α ∧
      ¬ IsSurfaceClass (∅ : Set (Circle × Circle)) α := by
  obtain ⟨α, hα, h⟩ := exists_isSurfaceClass_torus
  exact ⟨α, h, fun h0 => hα (isSurfaceClass_empty_iff.1 h0)⟩

/-- Property. Each triangle is counted once: if a non-empty space is itself a closed surface
and carries the class `α`, and `α` is `n` times a class, then `n = ±1`. -/
theorem primitive_of_univ [Nonempty X]
    (α β : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (n : ℤ)
    (h : IsSurfaceClass (Set.univ : Set X) α) (hn : α = n • β) : n = 1 ∨ n = -1 :=
  h.eq_one_or_eq_neg_one_of_univ hn

/-- Property. The torus does not bound in itself: it does not carry the class `0`. -/
theorem not_isSurfaceClass_torus_zero :
    ¬ IsSurfaceClass (Set.univ : Set (Circle × Circle)) 0 :=
  fun h => h.ne_zero_of_univ rfl

/-- Property. The torus does not carry the double of a class. -/
theorem not_isSurfaceClass_torus_add_self
    (β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))) :
    ¬ IsSurfaceClass (Set.univ : Set (Circle × Circle)) (β + β) := by
  intro h
  rcases h.eq_one_or_eq_neg_one_of_univ (two_zsmul β).symm with h2 | h2
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)

/-- Property. A set that carries a class is a surface: each of its points has a neighbourhood in
the set that is homeomorphic to an open subset of the plane. -/
theorem exists_chart_of_isSurfaceClass (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (h : IsSurfaceClass S α) (x : S) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source :=
  h.2.1 x

/-- Property. A set that carries a class is a Hausdorff space. -/
theorem t2Space_of_isSurfaceClass (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (h : IsSurfaceClass S α) : T2Space S :=
  h.1

/-- Property. A set that carries a class is compact. -/
theorem isCompact_of_isSurfaceClass (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (h : IsSurfaceClass S α) : IsCompact S :=
  h.isCompact

/-- Property. No orientation is recorded: a set carries a class exactly when it carries the
opposite class. -/
theorem neg_iff (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    IsSurfaceClass S (-α) ↔ IsSurfaceClass S α :=
  isSurfaceClass_neg_iff

/-- Property. The empty surface carries the class `0` and nothing else. -/
theorem empty_iff
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    IsSurfaceClass (∅ : Set X) α ↔ α = 0 :=
  isSurfaceClass_empty_iff

/-- Property. In a Hausdorff space, the class of a disjoint union of two surfaces is the sum of
their classes. -/
theorem union_of_disjoint [T2Space X] (S₁ S₂ : Set X)
    (α₁ α₂ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (h₁ : IsSurfaceClass S₁ α₁) (h₂ : IsSurfaceClass S₂ α₂) (hd : Disjoint S₁ S₂) :
    IsSurfaceClass (S₁ ∪ S₂) (α₁ + α₂) :=
  h₁.union h₂ hd

/-- Property. An embedding, for instance a homeomorphism or the inclusion of a subspace,
carries a surface with its class to the image surface with the image class. -/
theorem image_of_isEmbedding (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (h : IsSurfaceClass S α) (f : C(X, Y)) (hf : Topology.IsEmbedding f) :
    IsSurfaceClass (f '' S) ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom α) :=
  h.map f hf

/-- Property. In a contractible space, such as Euclidean space, every closed surface is
null-homologous: the only class carried by a set is `0`. -/
theorem eq_zero_of_contractibleSpace [ContractibleSpace X] (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (_h : IsSurfaceClass S α) : α = 0 :=
  (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{u} ℤ))
    (by norm_num : (2 : ℕ) ≠ 0) X).elim α 0

/-- Property. The class of a disconnected surface is the sum of the classes of its pieces: if
a surface that carries `α` is cut into finitely many pairwise disjoint open subsets, for
instance its connected components, then each piece, as a space of its own, carries a class of
its second homology group, and `α` is the sum of the images of these classes under the
inclusions of the pieces. -/
theorem sum_of_partition (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (h : IsSurfaceClass S α) {κ : Type*} [Fintype κ] (C : κ → Set S)
    (hopen : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = Set.univ) :
    ∃ γ : ∀ j, ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(C j)),
      (∀ j, IsSurfaceClass (Set.univ : Set ↥(C j)) (γ j)) ∧
        α = ∑ j, (((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨fun x : ↥(C j) => ((x : S) : X),
              continuous_subtype_val.comp continuous_subtype_val⟩ : C(↥(C j), X)))).hom
                (γ j) :=
  h.exists_sum_of_partition C hopen hdisj hcover

/-- Non-example. A point is not a surface: it carries no class, not even `0`. -/
theorem not_isSurfaceClass_singleton (x : X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    ¬ IsSurfaceClass ({x} : Set X) α := by
  intro h
  obtain ⟨σ, hσ, hsub⟩ := h.exists_isEmbedding_of_nonempty (Set.singleton_nonempty x)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (stdSimplex ℝ (Fin 3))
  have hp : σ p = x := hsub (Set.mem_range_self p)
  have hq : σ q = x := hsub (Set.mem_range_self q)
  exact hpq (hσ.injective (hp.trans hq.symm))

/-- Non-example. A segment of the real line is not a surface: a triangle does not embed in the
line. -/
theorem not_isSurfaceClass_Icc
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ)) :
    ¬ IsSurfaceClass (Set.Icc (-1 : ℝ) 1) α := by
  intro h
  obtain ⟨σ, hσ, -⟩ := h.exists_isEmbedding_of_nonempty ⟨0, by norm_num⟩
  exact not_injective_of_stdSimplex_real σ hσ.injective

/-- Non-example. The real line is not a closed surface: it is not compact. -/
theorem not_isSurfaceClass_univ_real
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ)) :
    ¬ IsSurfaceClass (Set.univ : Set ℝ) α := by
  intro h
  exact noncompact_univ ℝ h.isCompact

/-- Non-example. The plane is a surface, but not a closed one: it is not compact, and it carries
no class. -/
theorem not_isSurfaceClass_univ_plane
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (EuclideanSpace ℝ (Fin 2)))) :
    ¬ IsSurfaceClass (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) α := by
  intro h
  exact noncompact_univ (EuclideanSpace ℝ (Fin 2)) h.isCompact

/-- Non-example. A closed disc of the plane is a surface with boundary, not a closed surface: it
carries no class. -/
theorem not_isSurfaceClass_closedDisc
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℂ)) :
    ¬ IsSurfaceClass (Metric.closedBall (0 : ℂ) 1) α :=
  not_isSurfaceClass_closedBall α

/-- Non-example. The unit spheres about `(1, 0, 0)` and `(-1, 0, 0)` touch at the origin; their
union is a pinched surface, not a surface at the origin, and it carries no class. -/
theorem not_isSurfaceClass_touching_spheres
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) :
    ¬ IsSurfaceClass (Metric.sphere (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1 ∪
      Metric.sphere (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1) α := by
  have ha : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hneg : (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = -!₂[1, 0, 0] := by
    ext i
    fin_cases i <;> simp
  rw [hneg]
  exact not_isSurfaceClass_sphere_union_sphere_neg ha α

/-- Non-example. In the square of the torus two tori touch at the point `(1, 1)`; their union is a
pinched surface and carries no class, although it has a triangulation with coherent signs. -/
theorem not_isSurfaceClass_touching_tori
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ((Circle × Circle) × (Circle × Circle)))) :
    ¬ IsSurfaceClass {p : (Circle × Circle) × (Circle × Circle) | p.1 = 1 ∨ p.2 = 1} α :=
  fun h => not_exists_chart_touching_tori (h.2.1 _)

end AlgebraicTopology.SurfaceClassSanity
