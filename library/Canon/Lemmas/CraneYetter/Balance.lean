/-
The tetrahedra of an oriented triangulation of dimension four cancel in pairs.
-/
import Canon.SimplicialComplex.OrdFourSimplex
import Canon.Triangulation.Simplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Cancellation over the tetrahedra of an oriented triangulation

In an oriented triangulation of dimension four the signed sum of the 4-simplices is a cycle:
every tetrahedron occurs as often as an even face of a positive 4-simplex or an odd face of
a negative one as it occurs as an odd face of a positive 4-simplex or an even face of a
negative one.  So a product over the 4-simplices of `r(∂₀) r(∂₁)⁻¹ r(∂₂) r(∂₃)⁻¹ r(∂₄)`, or
its inverse for a negative 4-simplex, is `1`, whatever the function `r` on the tetrahedra
with values in a commutative group.

* `CraneYetter.ordFourSimplexEquiv`, `CraneYetter.ordTetrahedronEquiv`: the simplices of a
  triangulation with five and four vertices are the ordered 4-simplices and the ordered
  tetrahedra of its complex.
* `CraneYetter.finprod_dumbbell_eq_one`: the cancellation.
-/

namespace CraneYetter

open PreAbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The vertices of a simplex in increasing order are given by any strictly increasing
enumeration of them. -/
theorem vertex_eq_of_strictMono {d : ℕ} (s : T.Simplex d) (f : Fin (d + 1) → Fin T.numVertices)
    (hf : StrictMono f) (hmem : ∀ i, f i ∈ s.1) (i : Fin (d + 1)) : s.vertex i = f i :=
  (congrFun (Finset.orderEmbOfFin_unique s.2.2 hmem hf) i).symm

/-- The set of vertices of a simplex is the image of its increasing enumeration. -/
theorem image_vertex {d : ℕ} (s : T.Simplex d) : Finset.univ.image s.vertex = s.1 :=
  Finset.image_orderEmbOfFin_univ s.1 s.2.2

/-- A simplex is determined by its increasing enumeration. -/
theorem simplex_eq_of_vertex_eq {d : ℕ} {s s' : T.Simplex d}
    (h : ∀ i, s.vertex i = s'.vertex i) : s = s' := by
  refine Subtype.ext ?_
  rw [← image_vertex s, ← image_vertex s']
  exact Finset.image_congr fun i _ => h i

/-- The vertices of the `i`-th face of a simplex, in increasing order, are the vertices of
the simplex other than the `i`-th. -/
theorem vertex_face {d : ℕ} (s : T.Simplex (d + 1)) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (s.face i).vertex j = s.vertex (i.succAbove j) :=
  vertex_eq_of_strictMono (s.face i) (fun j => s.vertex (i.succAbove j))
    (s.vertex.strictMono.comp (Fin.strictMono_succAbove i))
    (fun j => Finset.mem_erase.2
      ⟨fun h => Fin.succAbove_ne i j (s.vertex.injective h), Finset.orderEmbOfFin_mem _ _ _⟩) j

/-- The image of a function on `Fin 5`. -/
theorem image_univ_five {α : Type*} [DecidableEq α] (f : Fin 5 → α) :
    Finset.univ.image f = {f 0, f 1, f 2, f 3, f 4} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, eq_comm (a := x)]
  rfl

/-- The image of a function on `Fin 4`. -/
theorem image_univ_four {α : Type*} [DecidableEq α] (f : Fin 4 → α) :
    Finset.univ.image f = {f 0, f 1, f 2, f 3} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, eq_comm (a := x)]
  rfl

/-- The enumeration of an ordered 4-simplex is strictly increasing. -/
theorem strictMono_toFun {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (ξ : K.OrdFourSimplex) : StrictMono ξ.toFun := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact ξ.2.1
  · exact ξ.2.2.1
  · exact ξ.2.2.2.1
  · exact ξ.2.2.2.2.1

/-- The enumeration `(a, b, c, d)` of an ordered tetrahedron, as a function on `Fin 4`. -/
def tetFun {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (τ : K.OrdTetrahedron) : Fin 4 → V :=
  ![τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2]

/-- The enumeration of an ordered tetrahedron is strictly increasing. -/
theorem strictMono_tetFun {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (τ : K.OrdTetrahedron) : StrictMono (tetFun τ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact τ.2.1
  · exact τ.2.2.1
  · exact τ.2.2.2.1

/-- The 4-simplices of a triangulation are the ordered 4-simplices of its complex: a simplex
with five vertices corresponds to the quintuple of its vertices in increasing order. -/
def ordFourSimplexEquiv :
    T.Simplex 4 ≃ T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex where
  toFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3, s.vertex 4),
    s.vertex.strictMono (by decide), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), s.vertex.strictMono (by decide), by
      have h := image_univ_five (s.vertex : Fin 5 → Fin T.numVertices)
      rw [image_vertex] at h
      exact h ▸ s.2.1⟩
  invFun ξ := ⟨Finset.univ.image ξ.toFun, by
      rw [image_univ_five]
      exact ξ.2.2.2.2.2, by
      rw [Finset.card_image_of_injective _ (strictMono_toFun ξ).injective]
      rfl⟩
  left_inv s := by
    refine Subtype.ext ?_
    change Finset.univ.image ![s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3, s.vertex 4] = s.1
    rw [← image_vertex s]
    refine Finset.image_congr fun i _ => ?_
    fin_cases i <;> rfl
  right_inv ξ := by
    refine Subtype.ext ?_
    have h := vertex_eq_of_strictMono
      (⟨Finset.univ.image ξ.toFun, by
        rw [image_univ_five]
        exact ξ.2.2.2.2.2, by
        rw [Finset.card_image_of_injective _ (strictMono_toFun ξ).injective]
        rfl⟩ : T.Simplex 4) ξ.toFun (strictMono_toFun ξ)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change (_, _, _, _, _) = (ξ.toFun 0, ξ.toFun 1, ξ.toFun 2, ξ.toFun 3, ξ.toFun 4)
    rw [h 0, h 1, h 2, h 3, h 4]

/-- The enumeration of the ordered 4-simplex of a simplex is its increasing enumeration. -/
theorem toFun_ordFourSimplexEquiv (s : T.Simplex 4) (i : Fin 5) :
    (ordFourSimplexEquiv s).toFun i = s.vertex i := by
  fin_cases i <;> rfl

/-- The tetrahedra of a triangulation are the ordered tetrahedra of its complex: a simplex
with four vertices corresponds to the quadruple of its vertices in increasing order. -/
def ordTetrahedronEquiv :
    T.Simplex 3 ≃ T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron where
  toFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3),
    s.vertex.strictMono (by decide), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), by
      have h := image_univ_four (s.vertex : Fin 4 → Fin T.numVertices)
      rw [image_vertex] at h
      exact h ▸ s.2.1⟩
  invFun τ := ⟨Finset.univ.image (tetFun τ), by
      rw [image_univ_four]
      exact τ.2.2.2.2, by
      rw [Finset.card_image_of_injective _ (strictMono_tetFun τ).injective]
      rfl⟩
  left_inv s := by
    refine Subtype.ext ?_
    change Finset.univ.image ![s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3] = s.1
    rw [← image_vertex s]
    refine Finset.image_congr fun i _ => ?_
    fin_cases i <;> rfl
  right_inv τ := by
    refine Subtype.ext ?_
    have h := vertex_eq_of_strictMono
      (⟨Finset.univ.image (tetFun τ), by
        rw [image_univ_four]
        exact τ.2.2.2.2, by
        rw [Finset.card_image_of_injective _ (strictMono_tetFun τ).injective]
        rfl⟩ : T.Simplex 3) (tetFun τ) (strictMono_tetFun τ)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change (_, _, _, _) = (tetFun τ 0, tetFun τ 1, tetFun τ 2, tetFun τ 3)
    rw [h 0, h 1, h 2, h 3]

/-- The five faces of the ordered 4-simplex of a simplex are the ordered tetrahedra of its
faces. -/
theorem face_ordFourSimplexEquiv (s : T.Simplex 4) :
    (ordFourSimplexEquiv s).face0 = ordTetrahedronEquiv (s.face 0) ∧
      (ordFourSimplexEquiv s).face1 = ordTetrahedronEquiv (s.face 1) ∧
      (ordFourSimplexEquiv s).face2 = ordTetrahedronEquiv (s.face 2) ∧
      (ordFourSimplexEquiv s).face3 = ordTetrahedronEquiv (s.face 3) ∧
      (ordFourSimplexEquiv s).face4 = ordTetrahedronEquiv (s.face 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext ?_ <;>
    change (_, _, _, _) = ((s.face _).vertex 0, (s.face _).vertex 1, (s.face _).vertex 2,
      (s.face _).vertex 3) <;>
    rw [vertex_face, vertex_face, vertex_face, vertex_face] <;> rfl

/-- The ordered 4-simplex of a simplex belongs to the set `P` of the 4-simplices of sign `1`
exactly when the simplex has sign `1`. -/
theorem ordFourSimplexEquiv_mem_iff (oT : T.Orientation 4)
    (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (s : T.Simplex 4) : ordFourSimplexEquiv s ∈ P ↔ oT.sign s = 1 := by
  rw [hP]
  constructor
  · rintro ⟨s', hs', h1⟩
    have : s' = s := simplex_eq_of_vertex_eq fun i => by rw [hs', toFun_ordFourSimplexEquiv]
    exact this ▸ h1
  · intro h1
    exact ⟨s, fun i => (toFun_ordFourSimplexEquiv s i).symm, h1⟩

/-- A product of integer powers of one element is the power by the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum {ι A : Type*} [CommGroup A] (s : Finset ι) (b : A) (f : ι → ℤ) :
    ∏ i ∈ s, b ^ f i = b ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- A product of equal factors over a finite type is a power. -/
theorem finprod_const_eq_pow_card {α M : Type*} [CommMonoid M] [Finite α] (a : M) :
    ∏ᶠ _ : α, a = a ^ Nat.card α := by
  have := Fintype.ofFinite α
  rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- A sum of equal terms over a finite type is a multiple. -/
theorem finsum_const_eq_card_nsmul {α M : Type*} [AddCommMonoid M] [Finite α] (a : M) :
    ∑ᶠ _ : α, a = Nat.card α • a := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

open Classical in
/-- Cancellation. Let `r` be a function on the tetrahedra of an oriented triangulation of
dimension four with values in a commutative group, and `P` the set of the 4-simplices of
sign `1`.  The product over the 4-simplices `ξ` of
`r(∂₄ ξ) r(∂₂ ξ) r(∂₀ ξ) r(∂₃ ξ)⁻¹ r(∂₁ ξ)⁻¹` for `ξ` in `P`, and of its inverse for the
others, is `1`: the signed sum of the 4-simplices is a cycle. -/
theorem finprod_dumbbell_eq_one {A : Type*} [CommGroup A] (oT : T.Orientation 4)
    (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (r : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → A) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      (if ξ ∈ P then r ξ.face4 * r ξ.face2 * r ξ.face0 * (r ξ.face3)⁻¹ * (r ξ.face1)⁻¹
        else (r ξ.face4 * r ξ.face2 * r ξ.face0 * (r ξ.face3)⁻¹ * (r ξ.face1)⁻¹)⁻¹) = 1 := by
  rw [← finprod_comp_equiv ordFourSimplexEquiv, finprod_eq_prod_of_fintype]
  have hmem : ∀ s : T.Simplex 4, ordFourSimplexEquiv s ∈ P ↔ oT.sign s = 1 :=
    ordFourSimplexEquiv_mem_iff oT P hP
  have hterm : ∀ s : T.Simplex 4,
      (if ordFourSimplexEquiv s ∈ P then
          r (ordFourSimplexEquiv s).face4 * r (ordFourSimplexEquiv s).face2 *
            r (ordFourSimplexEquiv s).face0 * (r (ordFourSimplexEquiv s).face3)⁻¹ *
            (r (ordFourSimplexEquiv s).face1)⁻¹
        else (r (ordFourSimplexEquiv s).face4 * r (ordFourSimplexEquiv s).face2 *
            r (ordFourSimplexEquiv s).face0 * (r (ordFourSimplexEquiv s).face3)⁻¹ *
            (r (ordFourSimplexEquiv s).face1)⁻¹)⁻¹) =
        ∏ i : Fin 5, ∏ t : T.Simplex 3,
          (if s.face i = t then
            r (ordTetrahedronEquiv t) ^ ((-1 : ℤ) ^ (i : ℕ) * ((oT.sign s : ℤˣ) : ℤ)) else 1) := by
    intro s
    obtain ⟨h0, h1, h2, h3, h4⟩ := face_ordFourSimplexEquiv s
    simp only [Finset.prod_ite_eq, Finset.mem_univ, if_true]
    rw [h0, h1, h2, h3, h4, Fin.prod_univ_five]
    rcases Int.units_eq_one_or (oT.sign s) with h | h
    · rw [if_pos ((hmem s).2 h), h]
      norm_num
      ac_rfl
    · rw [if_neg (fun h' => by rw [(hmem s).1 h'] at h; exact absurd h (by decide)), h]
      norm_num
      ac_rfl
  simp_rw [hterm]
  rw [Finset.prod_congr rfl fun s _ => Finset.prod_comm, Finset.prod_comm]
  refine Finset.prod_eq_one fun t _ => ?_
  have h0 := oT.boundary_eq_zero t.1 t.2.1
  rw [finsum_eq_sum_of_fintype] at h0
  calc ∏ s : T.Simplex 4, ∏ i : Fin 5,
        (if s.face i = t then
          r (ordTetrahedronEquiv t) ^ ((-1 : ℤ) ^ (i : ℕ) * ((oT.sign s : ℤˣ) : ℤ)) else 1)
      = ∏ s : T.Simplex 4, ∏ i : Fin 5, r (ordTetrahedronEquiv t) ^
          (if s.1.erase (s.vertex i) = t.1 then
            (-1 : ℤ) ^ (i : ℕ) * ((oT.sign s : ℤˣ) : ℤ) else 0) := by
        refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun i _ => ?_
        by_cases h : s.face i = t
        · have h' : s.1.erase (s.vertex i) = t.1 := congrArg Subtype.val h
          rw [if_pos h, if_pos h']
        · have h' : ¬ s.1.erase (s.vertex i) = t.1 := fun h' => h (Subtype.ext h')
          rw [if_neg h, if_neg h', zpow_zero]
    _ = 1 := by
        simp_rw [prod_zpow_eq_zpow_sum]
        rw [h0, zpow_zero]

end CraneYetter
