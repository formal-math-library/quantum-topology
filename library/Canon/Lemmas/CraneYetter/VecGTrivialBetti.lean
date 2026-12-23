/-
The Crane–Yetter state sum of trivially braided ℤ/2-graded vector spaces and homology mod 2.
-/
import Canon.Lemmas.CraneYetter.VecGTrivial
import Canon.Lemmas.Triangulation.CocycleCount
import Canon.Lemmas.Triangulation.OrdSimplex
import Mathlib.FieldTheory.Finite.Basic

/-!
# The state sum of trivially braided `ℤ/2`-graded vector spaces

The 2-cocycles of a triangulation with values in the group with two elements are the simplicial
2-cocycles over the field with two elements.  So the state sum of the graded vector spaces of
this group with trivial braiding and twist is `2 ^ (b₀ - b₁ + b₂)`, with `bᵢ` the Betti numbers
modulo 2 of the triangulated space.

## Main results

* `CraneYetter.ordTriangleEquivSimplex`: the ordered triangles are the simplices of dimension 2.
* `CraneYetter.IsStateSum.eq_two_zpow_bettiModTwo`: the value of every state sum.
-/

universe u

open CategoryTheory AlgebraicTopology Module PreAbstractSimplicialComplex TensorCat TensorCat.VecG
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold

namespace CraneYetter

section Triangle

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The ordered triangles of the complex of a triangulation are its simplices of dimension 2: a
simplex corresponds to the triple of its vertices in increasing order. -/
def ordTriangleEquivSimplex :
    T.Simplex 2 ≃ T.complex.toPreAbstractSimplicialComplex.OrdTriangle where
  toFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), by
      have h := image_vertex s
      have hu : (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} := rfl
      rw [hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at h
      exact h ▸ s.2.1⟩
  invFun t := ⟨{t.1.1, t.1.2.1, t.1.2.2}, t.2.2.2, by
      rw [Finset.card_insert_of_notMem, Finset.card_pair t.2.2.1.ne]
      simp [t.2.1.ne, (t.2.1.trans t.2.2.1).ne]⟩
  left_inv s := by
    refine Subtype.ext ?_
    have h := image_vertex s
    have hu : (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} := rfl
    rw [hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at h
    exact h
  right_inv t := by
    refine Subtype.ext ?_
    have hmono : StrictMono ![t.1.1, t.1.2.1, t.1.2.2] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact t.2.1
        | exact t.2.2.1
        | exact t.2.1.trans t.2.2.1
        | exact absurd hij (by decide)
    have h := vertex_eq_of_strictMono
      (⟨{t.1.1, t.1.2.1, t.1.2.2}, t.2.2.2, by
        rw [Finset.card_insert_of_notMem, Finset.card_pair t.2.2.1.ne]
        simp [t.2.1.ne, (t.2.1.trans t.2.2.1).ne]⟩ : T.Simplex 2) ![t.1.1, t.1.2.1, t.1.2.2]
      hmono (fun i => by fin_cases i <;> simp)
    change (_, _, _) = (![t.1.1, t.1.2.1, t.1.2.2] 0, ![t.1.1, t.1.2.1, t.1.2.2] 1,
      ![t.1.1, t.1.2.1, t.1.2.2] 2)
    rw [h 0, h 1, h 2]

/-- The faces of the ordered tetrahedron of a simplex are the ordered triangles of its faces. -/
theorem face_ordTetrahedronEquiv (s : T.Simplex 3) :
    (ordTetrahedronEquiv s).face0 = ordTriangleEquivSimplex (s.face 0) ∧
      (ordTetrahedronEquiv s).face1 = ordTriangleEquivSimplex (s.face 1) ∧
      (ordTetrahedronEquiv s).face2 = ordTriangleEquivSimplex (s.face 2) ∧
      (ordTetrahedronEquiv s).face3 = ordTriangleEquivSimplex (s.face 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext ?_ <;>
    change (_, _, _) = ((s.face _).vertex 0, (s.face _).vertex 1, (s.face _).vertex 2) <;>
    rw [vertex_face, vertex_face, vertex_face] <;> rfl

end Triangle

/-- In `ℤ/2`, four numbers have vanishing alternating sum exactly when the sum of the even ones
is the sum of the odd ones. -/
theorem alternating_four_eq_zero_iff : ∀ a b c d : ZMod 2,
    a + (-1 : ℤ) • b + c + (-1 : ℤ) • d = 0 ↔ a + c = b + d := by
  decide

variable {M : Type} [TopologicalSpace M]

/-- The 2-cocycles with values in the group with two elements are the kernel of the simplicial
coboundary over the field with two elements. -/
noncomputable def cocycleEquivKer (T : TriangulationB M) :
    {f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → Multiplicative (ZMod 2) //
        ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
          f τ.face0 * f τ.face2 = f τ.face1 * f τ.face3} ≃
      LinearMap.ker (T.simplicialCoboundaryTwo (ZMod 2)) := by
  refine (Equiv.arrowCongr ordTriangleEquivSimplex.symm Multiplicative.toAdd).subtypeEquiv
    fun f => ?_
  rw [LinearMap.mem_ker, funext_iff,
    (ordTetrahedronEquiv (T := T)).symm.forall_congr_left]
  refine forall_congr' fun s => ?_
  rw [TriangulationB.simplicialCoboundaryTwo_apply, Fin.sum_univ_four, Pi.zero_apply]
  obtain ⟨h0, h1, h2, h3⟩ := face_ordTetrahedronEquiv s
  simp only [Equiv.symm_symm, h0, h1, h2, h3, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.symm_symm, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul]
  norm_num
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_mul]
  exact (alternating_four_eq_zero_iff _ _ _ _).symm.trans (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {T : TriangulationB M}

/-- **The state sum of trivially braided `ℤ/2`-graded vector spaces.**  Every state sum of a
triangulation of a manifold is `2 ^ (b₀ - b₁ + b₂)` for the Betti numbers modulo 2. -/
theorem IsStateSum.eq_two_zpow_bettiModTwo {k : Type u} [Field k] [CharZero k] {z : k}
    (h : IsStateSum k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) M o T z) :
    z = (2 : k) ^
      ((finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) : ℤ) -
        finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) +
        finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M))) := by
  rw [h.eq_natCard_cocycle_vecGTrivial, Nat.card_congr (cocycleEquivKer T),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (T.simplicialCoboundaryTwo (ZMod 2))),
    Nat.card_zmod]
  have hG : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hv : Set.ncard {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} =
      Nat.card (T.Simplex 0) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ((Equiv.ofBijective (fun v => ⟨{v.1}, v.2, Finset.card_singleton _⟩)
      ⟨fun v w hvw => Subtype.ext (Finset.singleton_inj.1 (congrArg Subtype.val hvw)),
        fun s => ?_⟩))
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
    exact ⟨⟨v, (hv ▸ s.2.1 : ({v} : Finset _) ∈ T.complex.faces)⟩, Subtype.ext hv.symm⟩
  have he : Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge = Nat.card (T.Simplex 1) :=
    Nat.card_congr T.ordEdgeEquiv
  have hd := TriangulationB.finrank_simplicialCocycles_two_add (ZMod 2) T
  rw [hG, hv, he]
  push_cast
  rw [← zpow_natCast (2 : k), ← zpow_add₀ (two_ne_zero)]
  congr 1
  omega

end CraneYetter
