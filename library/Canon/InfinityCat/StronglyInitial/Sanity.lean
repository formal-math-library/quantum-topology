import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.OrientedPairs
import Canon.Lemmas.InfinityCat.Slice
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Tests for strongly initial vertices

* A strongly initial vertex has an edge to every vertex, and any two such edges are homotopic.
* In the nerve of a category the strongly initial vertices are exactly the initial objects.
* Examples: `0` in the nerve of the ordered set of natural numbers, the empty type in the nerve
  of the category of types.  Non-examples: `1` in the nerve of the natural numbers, and the
  base point of the nerve of a monoid with two distinct elements, which has an edge to every
  vertex but not a unique one up to homotopy.
* Strong initiality is invariant under isomorphisms; the vertex `0` of a standard simplex is
  strongly initial.
* The extension conditions in dimensions `1` and `2` do not suffice: the vertex `0` of the
  boundary of the `3`-simplex satisfies them but is not strongly initial.
* Extensions need not be unique: there is a strongly initial vertex with two edges to itself.
* No bound on the dimension suffices: the vertex `0` is strongly initial in no boundary of a
  simplex.
* In a quasicategory the strongly initial vertices are those from which all mapping spaces are
  contractible.
-/

namespace InfinityCat.StronglyInitialSanity

open CategoryTheory SSet Simplicial Limits

universe v u

/-- A strongly initial vertex has an edge to every vertex. -/
theorem nonempty_edge_of_isStronglyInitial {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : IsStronglyInitial x) (y : X _⦋0⦌) : Nonempty (Edge x y) := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one x y
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hx 0 σ h₀)
  rw [h₀, h₁] at e
  exact ⟨e⟩

/-- Any two edges from a strongly initial vertex to the same vertex are homotopic: together
with the degenerate edge at the target they bound a `2`-simplex. -/
theorem nonempty_compStruct_of_isStronglyInitial {X : SSet.{u}} {x y : X _⦋0⦌}
    (hx : IsStronglyInitial x) (e e' : Edge x y) :
    Nonempty (Edge.CompStruct e (Edge.id y) e') := by
  obtain ⟨σ, h₀, hσ⟩ := exists_boundary_two e (Edge.id y) e'
  exact hσ.1 (hx 1 σ h₀)

/-- In the nerve of a category, the strongly initial vertices are the initial objects. -/
theorem isStronglyInitial_nerve_iff {C : Type u} [Category.{v} C] (X : C) :
    IsStronglyInitial (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsInitial X) := by
  constructor
  · intro h
    have h₁ := nonempty_hom_of_nerve_boundary_one_extension (h 0)
    exact ⟨IsInitial.ofUniqueHom (fun Y ↦ (h₁ Y).some)
      (fun Y f ↦ hom_ext_of_nerve_boundary_two_extension (h 1) _ _)⟩
  · rintro ⟨hX⟩ n σ hσ
    exact nerve_boundary_extension_of_isInitial hX n σ hσ

/-- The least natural number is a strongly initial vertex of the nerve of the ordered set of
natural numbers. -/
theorem isStronglyInitial_nerve_nat_zero :
    IsStronglyInitial (X := nerve ℕ) (nerveEquiv.symm 0) :=
  (isStronglyInitial_nerve_iff (0 : ℕ)).2 ⟨IsInitial.ofUniqueHom
    (fun n ↦ homOfLE (Nat.zero_le n)) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- The natural number `1` is not a strongly initial vertex of the nerve of the ordered set of
natural numbers: there is no edge from `1` to `0`. -/
theorem not_isStronglyInitial_nerve_nat_one :
    ¬ IsStronglyInitial (X := nerve ℕ) (nerveEquiv.symm 1) := by
  intro h
  obtain ⟨hX⟩ := (isStronglyInitial_nerve_iff (1 : ℕ)).1 h
  exact absurd (leOfHom (hX.to 0)) (by decide)

/-- The empty type is a strongly initial vertex of the nerve of the category of types. -/
theorem isStronglyInitial_nerve_type_pempty :
    IsStronglyInitial (X := nerve (Type u)) (nerveEquiv.symm PEmpty) :=
  (isStronglyInitial_nerve_iff PEmpty.{u + 1}).2 ⟨Types.isInitialPEmpty⟩

/-- The base point of the nerve of the multiplicative monoid of natural numbers is not
strongly initial: it has an edge to every vertex, but the edges given by `0` and `1` are not
homotopic. -/
theorem not_isStronglyInitial_nerve_singleObj_nat :
    ¬ IsStronglyInitial (X := nerve (SingleObj ℕ)) (nerveEquiv.symm (SingleObj.star ℕ)) := by
  intro h
  obtain ⟨hX⟩ := (isStronglyInitial_nerve_iff (SingleObj.star ℕ)).1 h
  have h01 : SingleObj.toEnd ℕ 0 = SingleObj.toEnd ℕ 1 := hX.hom_ext _ _
  exact absurd ((SingleObj.toEnd ℕ).injective h01) (by decide)

/-- Strong initiality is invariant under isomorphisms of simplicial sets. -/
theorem isStronglyInitial_app_iff_of_isIso {X Y : SSet.{u}} (φ : X ⟶ Y) [IsIso φ]
    (x : X _⦋0⦌) : IsStronglyInitial (φ.app _ x) ↔ IsStronglyInitial x :=
  InfinityCat.isStronglyInitial_app_iff_of_isIso φ x

/-- The vertex `0` of the standard simplex `Δ[m]` is strongly initial. -/
theorem isStronglyInitial_stdSimplex_zero (m : ℕ) :
    IsStronglyInitial (X := (Δ[m] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← isStronglyInitial_app_iff_of_isIso (stdSimplex.isoNerve.{u} m).hom]
  exact (isStronglyInitial_nerve_iff (ULift.up.{u} (0 : Fin (m + 1)))).2
    ⟨IsInitial.ofUniqueHom (fun n ↦ homOfLE (Fin.zero_le n.down))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- The vertex `0` of the boundary of the `3`-simplex is not strongly initial, although every
map to it from the boundary of an edge or of a triangle that sends the vertex `0` to this
vertex extends: the extension condition in dimension `3` does not follow from the conditions
in dimensions `1` and `2`. -/
theorem not_isStronglyInitial_boundary_three :
    (∀ n ≤ 1, ∀ σ : (∂Δ[n + 1] : SSet.{u}) ⟶ ∂Δ[3],
      σ.app _ (boundaryVertex n 0) = boundaryVertex 2 0 →
        ∃ τ : Δ[n + 1] ⟶ (∂Δ[3] : SSet.{u}), ∂Δ[n + 1].ι ≫ τ = σ) ∧
      ¬ IsStronglyInitial (X := (∂Δ[3] : SSet.{u})) (boundaryVertex 2 0) := by
  constructor
  · intro n hn σ hσ
    have key : ∃ τ₂ : Δ[n + 1] ⟶ (Δ[3] : SSet.{u}), ∂Δ[n + 1].ι ≫ τ₂ = σ ≫ ∂Δ[3].ι := by
      suffices ∃ τ₁ : Δ[n + 1] ⟶ nerve (ULift.{u} (Fin 4)),
          ∂Δ[n + 1].ι ≫ τ₁ = (σ ≫ ∂Δ[3].ι) ≫ (stdSimplex.isoNerve.{u} 3).hom by
        obtain ⟨τ₁, h₁⟩ := this
        exact ⟨τ₁ ≫ (stdSimplex.isoNerve.{u} 3).inv, by
          rw [← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
      obtain _ | n := n
      · rw [nerve_preorder_boundary_one_extension_iff]
        have h0 : nerveEquiv (((σ ≫ ∂Δ[3].ι) ≫ (stdSimplex.isoNerve.{u} 3).hom).app _
            (boundaryVertex 0 0)) = ULift.up 0 := by
          change nerveEquiv ((stdSimplex.isoNerve.{u} 3).hom.app _
            (∂Δ[3].ι.app _ (σ.app _ (boundaryVertex 0 0)))) = _
          rw [hσ]
          rfl
        rw [h0]
        exact Fin.zero_le _
      · obtain rfl : n = 0 := by omega
        exact nerve_preorder_boundary_extension 0 _
    obtain ⟨τ₂, h₂⟩ := key
    obtain ⟨τ, hτ⟩ := exists_boundary_lift (m := 3) (k := n + 1) (by omega) τ₂
    refine ⟨τ, ?_⟩
    rw [← cancel_mono (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).ι, Category.assoc, hτ, h₂]
  · intro h
    obtain ⟨τ, hτ⟩ := h 2 (𝟙 _) rfl
    have h₁ : τ ≫ (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).ι = 𝟙 _ := by
      refine stdSimplex_hom_ext fun x ↦ ?_
      obtain ⟨x', rfl⟩ := (boundary_ι_app_bijective (m := 3) (k := 0) (by omega)).2 x
      exact congrArg (fun f : (∂Δ[3] : SSet.{u}) ⟶ ∂Δ[3] ↦ ∂Δ[3].ι.app _ (f.app _ x')) hτ
    have h₂ : SSet.yonedaEquiv (𝟙 (Δ[3] : SSet.{u})) ∈
        (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).obj _ := by
      rw [← h₁, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv τ).2
    exact stdSimplex.notMem_boundary 3 h₂

/-- In every dimension, the vertex `0` of the boundary `∂Δ[n + 1]` is not strongly initial: the
identity of the boundary does not extend to the simplex.  So the extension condition cannot be
cut off at any dimension. -/
theorem not_isStronglyInitial_boundary (n : ℕ) :
    ¬ IsStronglyInitial (X := (∂Δ[n + 1] : SSet.{u})) (boundaryVertex n 0) := by
  intro h
  obtain ⟨τ, hτ⟩ := h n (𝟙 _) rfl
  have h₁ : τ ≫ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι = 𝟙 _ := by
    refine stdSimplex_hom_ext fun x ↦ ?_
    obtain ⟨x', rfl⟩ := (boundary_ι_app_bijective (m := n + 1) (k := 0) (by omega)).2 x
    exact congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ ∂Δ[n + 1] ↦
      ∂Δ[n + 1].ι.app _ (f.app _ x')) hτ
  have h₂ : SSet.yonedaEquiv (𝟙 (Δ[n + 1] : SSet.{u})) ∈
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
    rw [← h₁, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv τ).2
  exact stdSimplex.notMem_boundary (n + 1) h₂

/-- Extensions are not asked to be unique: a strongly initial vertex may have two different
edges to itself, which extend the same map of the boundary of an edge. -/
theorem exists_isStronglyInitial_two_extensions :
    ∃ (X : SSet.{0}) (x : X _⦋0⦌), IsStronglyInitial x ∧ ∃ τ τ' : Δ[1] ⟶ X,
      (∂Δ[1].ι ≫ τ).app _ (boundaryVertex 0 0) = x ∧ ∂Δ[1].ι ≫ τ = ∂Δ[1].ι ≫ τ' ∧ τ ≠ τ' := by
  refine ⟨orientedPairs, orientedPairs.vertex, isStronglyInitial_orientedPairs,
    SSet.yonedaEquiv.symm ⟨fun _ _ => false, fun _ _ _ => rfl⟩,
    SSet.yonedaEquiv.symm ⟨fun i j => decide (i < j), fun i j h => decide_eq_false (not_lt.2 h)⟩,
    orientedPairs.eq_vertex _, ?_, fun h => ?_⟩
  · refine boundary.hom_ext fun i => ?_
    refine SSet.yonedaEquiv.injective (orientedPairs.eq_vertex _ |>.trans
      (orientedPairs.eq_vertex _).symm)
  · have h1 := congrArg (fun y => y.1 0 1) (SSet.yonedaEquiv.symm.injective h)
    exact Bool.false_ne_true h1

/-- Link: in a quasicategory the strongly initial vertices are the vertices from which all mapping
spaces are contractible, `SSet.IsHomInitial`. -/
theorem isStronglyInitial_iff_isHomInitial {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) :
    IsStronglyInitial x ↔ SSet.IsHomInitial X x :=
  ⟨IsStronglyInitial.isHomInitial, isStronglyInitial_of_isHomInitial⟩

end InfinityCat.StronglyInitialSanity
