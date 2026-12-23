import Canon.Lemmas.Topology.HomotopyGroupTrivial
import Canon.Topology.Category.DeltaGenerated
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The simplicial space of real functions on the vertices of simplices

The simplicial space `[k] ↦ ℝ^{[k]}` of real functions on the vertices of `[k]`, the Čech nerve
of the map from the real line to a point, and its analogue with `n` simplicial directions
`(k_1, …, k_n) ↦ ℝ^{[k_1] × ⋯ × [k_n]}`. Every level is a real vector space, so every structure
map is a weak homotopy equivalence, while the degeneracy map from level `0` to level `1`, the
diagonal `ℝ → ℝ²`, is not an isomorphism.

## Main definitions

* `DeltaGenerated.euclideanCech`: the simplicial space `[k] ↦ ℝ^{[k]}`.
* `DeltaGenerated.euclideanCechNFold n`: the functor `(k_1, …, k_n) ↦ ℝ^{[k_1] × ⋯ × [k_n]}`
  on `(Δᵒᵖ)ⁿ`.

## Main statements

* `DeltaGenerated.weakHomotopyEquivalences_of_subsingleton`: a map from a nonempty space between
  spaces with one path component and homotopy groups of one element is a weak homotopy
  equivalence.
* `DeltaGenerated.weakHomotopyEquivalences_euclideanCech_map`,
  `DeltaGenerated.weakHomotopyEquivalences_euclideanCechNFold_map`: every structure map of the
  two functors is a weak homotopy equivalence.
* `DeltaGenerated.not_isIso_euclideanCech_map_const`,
  `DeltaGenerated.not_isIso_euclideanCechNFold_two_map`: the degeneracy maps from level `0` to
  level `1`, respectively `(1, 1)`, are not isomorphisms.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory Topology

namespace DeltaGenerated

/-- A map out of a nonempty delta-generated space is a weak homotopy equivalence as soon as its
source and target have at most one path component and all their homotopy groups have one
element. -/
theorem weakHomotopyEquivalences_of_subsingleton {X Y : DeltaGenerated.{u}} (f : X ⟶ Y)
    [Nonempty X] (hX₀ : Subsingleton (ZerothHomotopy X)) (hY₀ : Subsingleton (ZerothHomotopy Y))
    (hX : ∀ (n : ℕ) (x : X), Subsingleton (HomotopyGroup.Pi n X x))
    (hY : ∀ (n : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi n Y y)) :
    weakHomotopyEquivalences f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨fun a b _ => Subsingleton.elim a b,
      fun b => ⟨ZerothHomotopy.mk x₀, Subsingleton.elim _ b⟩⟩,
    fun n x => ⟨fun a b _ => (hX n x).elim a b, fun b => ⟨default, (hY n _).elim _ b⟩⟩⟩

/-- The simplicial space `[k] ↦ ℝ^{[k]}` of real functions on the vertices of `[k]`, with the
product topology; a monotone map `f : [m] → [k]` acts by precomposition `x ↦ x ∘ f`. It is the
Čech nerve of the map from the real line to a point. -/
def euclideanCech : SimplicialObject DeltaGenerated.{0} where
  obj k := DeltaGenerated.of (Fin (k.unop.len + 1) → ℝ)
  map f := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => x ∘ f.unop.toOrderHom, continuous_pi fun _ => continuous_apply _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every structure map of `[k] ↦ ℝ^{[k]}` is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_euclideanCech_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    weakHomotopyEquivalences (euclideanCech.map f) :=
  haveI : Nonempty (euclideanCech.obj a) := ⟨fun _ => (0 : ℝ)⟩
  weakHomotopyEquivalences_of_subsingleton _
    (ZerothHomotopy.subsingleton_of_pathConnectedSpace (Fin (a.unop.len + 1) → ℝ))
    (ZerothHomotopy.subsingleton_of_pathConnectedSpace (Fin (b.unop.len + 1) → ℝ))
    (fun n (x : Fin (a.unop.len + 1) → ℝ) => HomotopyGroup.subsingleton_of_module (Fin n) x)
    (fun n (y : Fin (b.unop.len + 1) → ℝ) => HomotopyGroup.subsingleton_of_module (Fin n) y)

/-- The degeneracy map from level `0` to level `1` of `[k] ↦ ℝ^{[k]}`, the diagonal `ℝ → ℝ²`, is
not surjective: the pair `(0, 1)` is not on the diagonal. -/
theorem not_surjective_euclideanCech_map_const :
    ¬ Function.Surjective (euclideanCech.map (const ⦋1⦌ ⦋0⦌ 0).op).hom.hom := by
  intro h
  obtain ⟨x, hx⟩ := h (fun i => ((i : Fin 2).val : ℝ))
  have h0 := congrFun hx (0 : Fin 2)
  have h1 := congrFun hx (1 : Fin 2)
  have h01 : (((0 : Fin 2)).val : ℝ) = ((1 : Fin 2).val : ℝ) := h0.symm.trans h1
  norm_num at h01

/-- The degeneracy map from level `0` to level `1` of `[k] ↦ ℝ^{[k]}` is not an isomorphism. -/
theorem not_isIso_euclideanCech_map_const :
    ¬ IsIso (euclideanCech.map (const ⦋1⦌ ⦋0⦌ 0).op) := by
  intro h
  obtain ⟨g, _, hgf⟩ := h.out
  exact not_surjective_euclideanCech_map_const fun y =>
    ⟨g.hom.hom y, congrArg (fun f => f.hom.hom y) hgf⟩

/-- The functor `(k_1, …, k_n) ↦ ℝ^{[k_1] × ⋯ × [k_n]}` on `(Δᵒᵖ)ⁿ`: real functions on the
vertex tuples of `[k_1] × ⋯ × [k_n]`, with the product topology; a morphism `(f_1, …, f_n)` acts
by precomposition with `f_1 × ⋯ × f_n`. -/
def euclideanCechNFold (n : ℕ) : (Fin n → SimplexCategoryᵒᵖ) ⥤ DeltaGenerated.{0} where
  obj k :=
    letI : DeltaGeneratedSpace (((j : Fin n) → Fin ((k j).unop.len + 1)) → ℝ) :=
      (Homeomorph.piCongrLeft (Y := fun _ => ℝ)
        (Fintype.equivFin _).symm).isQuotientMap.isGeneratedBy
    DeltaGenerated.of (((j : Fin n) → Fin ((k j).unop.len + 1)) → ℝ)
  map f := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => x ∘ fun v j => (f j).unop.toOrderHom (v j),
      continuous_pi fun _ => continuous_apply _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every structure map of `(k_1, …, k_n) ↦ ℝ^{[k_1] × ⋯ × [k_n]}` is a weak homotopy
equivalence. -/
theorem weakHomotopyEquivalences_euclideanCechNFold_map (n : ℕ)
    {a b : Fin n → SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    weakHomotopyEquivalences ((euclideanCechNFold n).map f) :=
  haveI : Nonempty ((euclideanCechNFold n).obj a) := ⟨fun _ => (0 : ℝ)⟩
  weakHomotopyEquivalences_of_subsingleton _
    (ZerothHomotopy.subsingleton_of_pathConnectedSpace
      (((j : Fin n) → Fin ((a j).unop.len + 1)) → ℝ))
    (ZerothHomotopy.subsingleton_of_pathConnectedSpace
      (((j : Fin n) → Fin ((b j).unop.len + 1)) → ℝ))
    (fun m (x : ((j : Fin n) → Fin ((a j).unop.len + 1)) → ℝ) =>
      HomotopyGroup.subsingleton_of_module (Fin m) x)
    (fun m (y : ((j : Fin n) → Fin ((b j).unop.len + 1)) → ℝ) =>
      HomotopyGroup.subsingleton_of_module (Fin m) y)

/-- For two simplicial directions the degeneracy map from level `(0, 0)` to level `(1, 1)`, the
diagonal `ℝ → ℝ^{[1] × [1]} = ℝ⁴`, is not an isomorphism: the function `(v_1, v_2) ↦ v_1` on the
vertex pairs is not constant. -/
theorem not_isIso_euclideanCechNFold_two_map :
    ¬ IsIso ((euclideanCechNFold 2).map
      (fun _ => (const ⦋1⦌ ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ fun _ => op ⦋1⦌)) := by
  intro h
  obtain ⟨g, _, hgf⟩ := h.out
  let y : ((euclideanCechNFold 2).obj fun _ => op ⦋1⦌) := fun v => (((v 0 : Fin 2)).val : ℝ)
  have hx := congrArg (fun f => f.hom.hom y) hgf
  have h0 := congrFun hx (fun _ => (0 : Fin 2))
  have h1 := congrFun hx (fun _ => (1 : Fin 2))
  have h01 : (((0 : Fin 2)).val : ℝ) = ((1 : Fin 2).val : ℝ) := h0.symm.trans h1
  norm_num at h01

end DeltaGenerated
