import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.Components
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.BoundaryExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# The homotopy groups of Eilenberg–MacLane spaces

A map from the boundary of a simplex to the Eilenberg–MacLane space `K(A, d)` extends to the
simplex if the dimension is not `d + 1`, and in the dimension `d + 1` exactly when the alternating
sum of its values on the faces vanishes.  For cocycles that vanish on degenerate simplices the
extension by zero is a cocycle, and every cocycle is cohomologous to such a one.  So the homotopy
group of `K(A, d)` in the dimension `d` is `A`, at every base point, and the others are trivial.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.simplexValue`: the element of `A` of a pointed simplex of dimension
  `d`, with `simplexValue_surjective`.
* `ComplementaryLemmas.EilenbergMacLane.nonempty_mulStruct_iff_value`: the product of the homotopy group is
  the sum in `A`.
* `ComplementaryLemmas.EilenbergMacLane.nonempty_mulStruct_of_ne`: the other homotopy groups are trivial.
-/

open CategoryTheory Limits Simplicial SSet AlgebraicTopology.DoldKan Opposite
open DerivedGeometry (ExtendsToSimplex boundaryFace)

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable {A : AddCommGrpCat.{0}} {X : SSet.{0}} {d n : ℕ}

/-! ### Cocycles that vanish on degenerate simplices -/

/-- If a cochain vanishes on degenerate simplices, so does its coboundary. -/
theorem sum_eq_zero_of_degenerate {u : X _⦋d⦌ → A} (hu : ∀ x ∈ X.degenerate d, u x = 0)
    {x : X _⦋d + 1⦌} (hx : x ∈ X.degenerate (d + 1)) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • u (X.δ i x) = 0 := by
  let c : Cofan fun _ : X.nonDegenerate d => AddCommGrpCat.of ℤ :=
    Cofan.mk A fun y => AddCommGrpCat.ofHom (zmultiplesHom A (u y.1))
  let G := (X.isColimitCofanNormalizedChainComplex (AddCommGrpCat.of ℤ) d).desc c
  have hG (y : X _⦋d⦌) : evalOne A (X.ιNormalizedChainComplex y ≫ G) = u y := by
    by_cases hy : y ∈ X.degenerate d
    · rw [X.ιNormalizedChainComplex_eq_zero y hy, zero_comp, map_zero, hu y hy]
    · have h := (X.isColimitCofanNormalizedChainComplex (AddCommGrpCat.of ℤ) d).fac c ⟨⟨y, hy⟩⟩
      exact (congrArg (evalOne A) h).trans (one_zsmul _)
  have h := congrArg (fun f => evalOne A (f ≫ G))
    (X.ιNormalizedChainComplex_d (R := AddCommGrpCat.of ℤ) x)
  rw [X.ιNormalizedChainComplex_eq_zero x hx] at h
  simp only [zero_comp, map_zero, Preadditive.sum_comp, map_sum, Preadditive.zsmul_comp, map_zsmul,
    hG] at h
  exact h.symm

/-- Every map to `K(A, d)` is homotopic to one whose cocycle vanishes on degenerate simplices. -/
theorem exists_homotopy_normalised (f : X ⟶ shiftedSpace A d) :
    ∃ g : X ⟶ shiftedSpace A d, Nonempty (SSet.Homotopy g f) ∧
      ∀ x ∈ X.degenerate d, universalCocycle A d (g.app _ x) = 0 := by
  let E := ComplexShape.embeddingDownNat.extendFunctor AddCommGrpCat.{0}
  let F := (adj.homEquiv X (shifted A d)).symm f
  let P : X.chainComplex (AddCommGrpCat.of ℤ) ⟶ X.chainComplex (AddCommGrpCat.of ℤ) := PInfty
  let Q : chains.obj X ⟶ chains.obj X := E.map P
  have hP : Homotopy (Q ≫ F) F :=
    (((homotopyPInftyToId (freeGroup.obj X)).extend ComplexShape.embeddingDownNat).compRight
      F).trans (Homotopy.ofEq ((congrArg (· ≫ F) (E.map_id _)).trans (Category.id_comp F)))
  refine ⟨adj.homEquiv X _ (Q ≫ F), ?_, fun x hx => ?_⟩
  · have h := (nonempty_homotopy_iff _ _).2 ⟨hP⟩
    rwa [Equiv.apply_symm_apply] at h
  · have hQ : Q.f (-(d : ℤ)) = (chainsXIso X d).hom ≫ P.f d ≫ (chainsXIso X d).inv :=
      HomologicalComplex.extendMap_f P _ (ComplexShape.embeddingDownNat_f d)
    have h : X.ιChainComplex x ≫ P.f d = 0 := by
      rw [← X.ιNormalizedChainComplex_fromNormalizedChainComplex_f x,
        X.ιNormalizedChainComplex_eq_zero x hx, zero_comp]
    rw [← cocycle_homEquiv_symm, Equiv.symm_apply_apply, cocycle, HomologicalComplex.comp_f, hQ,
      simplexChain]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h, zero_comp, map_zero]

/-- The cocycle of a map to `K(A, d)` is a cocycle. -/
theorem sum_universalCocycle_app (f : X ⟶ shiftedSpace A d) (x : X _⦋d + 1⦌) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • universalCocycle A d (f.app _ (X.δ i x)) = 0 := by
  simpa only [cocycle_homEquiv_symm] using sum_cocycle ((adj.homEquiv X _).symm f) x

/-! ### Maps from the boundary of a simplex -/

/-- The alternating sum over the faces of a map from the boundary of a simplex depends only on the
homotopy class. -/
theorem sum_boundaryFace_eq_of_homotopy {f g : (∂Δ[d + 1] : SSet.{0}) ⟶ shiftedSpace A d}
    (h : SSet.Homotopy f g) :
    ∑ j : Fin (d + 2), (-1 : ℤ) ^ (j : ℕ) • universalCocycle A d (f.app _ (boundaryFace d j)) =
      ∑ j : Fin (d + 2), (-1 : ℤ) ^ (j : ℕ) •
        universalCocycle A d (g.app _ (boundaryFace d j)) := by
  obtain _ | d := d
  · rw [eq_of_homotopy_zero h]
  · obtain ⟨h'⟩ := (nonempty_homotopy_iff ((adj.homEquiv _ _).symm f)
      ((adj.homEquiv _ _).symm g)).1 ⟨by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
    obtain ⟨t, ht⟩ := exists_cocycle_eq_add h'
    let t' : (Δ[d + 2] : SSet.{0}) _⦋d⦌ → A := fun y =>
      t ⟨y, (boundary_obj_eq_univ d (d + 2)).symm ▸ Set.mem_univ y⟩
    simp_rw [← cocycle_homEquiv_symm, ht, smul_add, Finset.sum_add_distrib]
    exact (congrArg (· + _) (AlgebraicTopology.alternating_faces_sq _ d t'
      (stdSimplex.objEquiv.symm (𝟙 _)))).trans (zero_add _)

/-- The faces of a nondegenerate simplex of the standard simplex lie in the boundary. -/
theorem δ_mem_boundary {x : (Δ[n] : SSet.{0}) _⦋d + 1⦌} (hx : x ∈ SSet.nonDegenerate _ (d + 1))
    (i : Fin (d + 2)) : (Δ[n] : SSet.{0}).δ i x ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _ := by
  have := SSet.dim_le_of_nonDegenerate _ ⟨x, hx⟩ n
  exact (boundary_obj_eq_univ d n).symm ▸ Set.mem_univ _

/-- A map from the boundary of a simplex to `K(A, d)` whose cocycle vanishes on degenerate simplices
extends to the simplex if its alternating sums over the faces of nondegenerate simplices vanish. -/
theorem extendsToSimplex_of_normalised {f : (∂Δ[n] : SSet.{0}) ⟶ shiftedSpace A d}
    (hf : ∀ x ∈ SSet.degenerate _ d, universalCocycle A d (f.app _ x) = 0)
    (h : ∀ (x : (Δ[n] : SSet.{0}) _⦋d + 1⦌) (hx : x ∈ SSet.nonDegenerate _ (d + 1)),
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
        universalCocycle A d (f.app _ ⟨_, δ_mem_boundary hx i⟩) = 0) : ExtendsToSimplex f := by
  classical
  let B : (Δ[n] : SSet.{0}).Subcomplex := ∂Δ[n]
  let u (y : (Δ[n] : SSet.{0}) _⦋d⦌) : A :=
    if hy : y ∈ B.obj _ then universalCocycle A d (f.app _ ⟨y, hy⟩) else 0
  have hu : ∀ y ∈ SSet.degenerate _ d, u y = 0 := fun y hy => by
    by_cases hB : y ∈ B.obj _
    · exact (dif_pos hB).trans (hf _ ((B.mem_degenerate_iff ⟨y, hB⟩).2 hy))
    · exact dif_neg hB
  obtain ⟨F, hF⟩ := exists_universalCocycle_eq u fun x => by
    by_cases hx : x ∈ SSet.degenerate _ (d + 1)
    · exact sum_eq_zero_of_degenerate hu hx
    · exact (Finset.sum_congr rfl fun i _ => congrArg _ (dif_pos (δ_mem_boundary hx i))).trans
        (h x hx)
  exact ⟨F, hom_ext_universalCocycle fun y => (hF y.1).trans (dif_pos y.2)⟩

/-- Maps to `K(A, d)` from the boundary of a simplex of a dimension other than `d + 1` extend to the
simplex. -/
theorem extendsToSimplex_of_ne (h : n ≠ d + 1) (f : (∂Δ[n] : SSet.{0}) ⟶ shiftedSpace A d) :
    ExtendsToSimplex f := by
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopy_normalised f
  have := kanComplex_space (shifted A d)
  refine (DerivedGeometry.extendsToSimplex_iff_of_classOf_eq
    (DerivedGeometry.classOf_eq_of_homotopy _ H)).1
      (extendsToSimplex_of_normalised hg fun x hx => ?_)
  have hn := SSet.dim_le_of_nonDegenerate _ ⟨x, hx⟩ n
  have hB : x ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _ :=
    (boundary_obj_eq_univ (d + 1) n).symm ▸ Set.mem_univ _
  exact sum_universalCocycle_app g ⟨x, hB⟩

/-- A map to `K(A, d)` from the boundary of a simplex of dimension `d + 1` extends to the simplex if
the alternating sum over the faces vanishes. -/
theorem extendsToSimplex_of_sum_eq_zero {f : (∂Δ[d + 1] : SSet.{0}) ⟶ shiftedSpace A d}
    (h : ∑ j : Fin (d + 2), (-1 : ℤ) ^ (j : ℕ) •
      universalCocycle A d (f.app _ (boundaryFace d j)) = 0) : ExtendsToSimplex f := by
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopy_normalised f
  have := kanComplex_space (shifted A d)
  refine (DerivedGeometry.extendsToSimplex_iff_of_classOf_eq
    (DerivedGeometry.classOf_eq_of_homotopy _ H)).1
      (extendsToSimplex_of_normalised hg fun x hx => ?_)
  rw [stdSimplex.nonDegenerate_top_dim] at hx
  subst hx
  exact (sum_boundaryFace_eq_of_homotopy H).trans h

/-! ### Pointed simplices -/

section PointedSimplices

variable {K : SSet.{0}} {k : K _⦋0⦌}

/-- Pointed simplices are the faces of a map from the boundary of a simplex. -/
theorem exists_boundary_hom (s : Fin (n + 2) → K.PtSimplex n k) :
    ∃ φ : (∂Δ[n + 1] : SSet.{0}) ⟶ K, ∀ j, boundary.ι j ≫ φ = (s j).map := by
  obtain _ | n := n
  · exact boundary.exists_desc₁ fun j => (s j).map
  · exact boundary.exists_desc _ fun j k _ => by rw [PtSimplex.δ_map, PtSimplex.δ_map]

/-- The faces of a simplex that makes `fg` the product of `f` and `g`. -/
def mulFaces (f g fg : K.PtSimplex n k) (i : Fin n) (j : Fin (n + 2)) : K.PtSimplex n k :=
  if j = i.castSucc.castSucc then g else if j = i.castSucc.succ then fg else
    if j = i.succ.succ then f else .const

/-- The product of homotopy groups in terms of the faces of a simplex. -/
theorem nonempty_mulStruct_iff {f g fg : K.PtSimplex n k} {i : Fin n} :
    Nonempty (PtSimplex.MulStruct f g fg i) ↔
      ∃ F : Δ[n + 1] ⟶ K, ∀ j, stdSimplex.δ j ≫ F = (mulFaces f g fg i j).map := by
  constructor
  · rintro ⟨m⟩
    refine ⟨m.map, fun j => ?_⟩
    unfold mulFaces
    split_ifs with h h' h''
    · exact h ▸ m.δ_castSucc_castSucc_map
    · exact h' ▸ m.δ_succ_castSucc_map
    · exact h'' ▸ m.δ_succ_succ_map
    · obtain hj | hj := lt_or_gt_of_ne h
      · exact m.δ_map_of_lt j hj
      · exact m.δ_map_of_gt j (by grind)
  · rintro ⟨F, hF⟩
    have h (j : Fin (n + 2)) (hj : j < i.castSucc.castSucc ∨ i.succ.succ < j) :
        stdSimplex.δ j ≫ F = const k := by
      rw [hF, mulFaces, if_neg (by grind), if_neg (by grind), if_neg (by grind)]
      rfl
    exact ⟨{
      map := F
      δ_castSucc_castSucc_map := by rw [hF, mulFaces, if_pos rfl]
      δ_succ_castSucc_map := by rw [hF, mulFaces, if_neg (by grind), if_pos rfl]
      δ_succ_succ_map := by rw [hF, mulFaces, if_neg (by grind), if_neg (by grind), if_pos rfl]
      δ_map_of_lt := fun j hj => h j (.inl hj)
      δ_map_of_gt := fun j hj => h j (.inr hj) }⟩

end PointedSimplices

variable {x : (shiftedSpace A d) _⦋0⦌}

/-- The element of `A` of a pointed simplex of dimension `d` of `K(A, d)`. -/
def simplexValue (f : (shiftedSpace A d).PtSimplex d x) : A :=
  universalCocycle A d (yonedaEquiv f.map) -
    universalCocycle A d (yonedaEquiv (const x : Δ[d] ⟶ _))

/-- The alternating sum over the faces of a simplex of `K(A, d)` vanishes. -/
theorem sum_faces (F : Δ[d + 1] ⟶ shiftedSpace A d) : ∑ j : Fin (d + 2), (-1 : ℤ) ^ (j : ℕ) •
    universalCocycle A d (yonedaEquiv (stdSimplex.δ j ≫ F)) = 0 := by
  simpa only [stdSimplex.yonedaEquiv_δ_comp] using sum_universalCocycle (yonedaEquiv F)

/-- Pointed simplices of dimension `d` are the faces of a simplex of `K(A, d)` exactly when the
alternating sum of their elements of `A` vanishes. -/
theorem exists_faces_iff (s : Fin (d + 2) → (shiftedSpace A d).PtSimplex d x) :
    (∃ F : Δ[d + 1] ⟶ shiftedSpace A d, ∀ j, stdSimplex.δ j ≫ F = (s j).map) ↔
      ∑ j : Fin (d + 2), (-1 : ℤ) ^ (j : ℕ) • simplexValue (s j) = 0 := by
  have hc := sum_faces (const x : Δ[d + 1] ⟶ shiftedSpace A d)
  simp only [comp_const] at hc
  simp only [simplexValue, smul_sub, Finset.sum_sub_distrib, hc, sub_zero]
  constructor
  · rintro ⟨F, hF⟩
    simpa only [hF] using sum_faces F
  · intro h
    obtain ⟨φ, hφ⟩ := exists_boundary_hom s
    obtain ⟨F, rfl⟩ := extendsToSimplex_of_sum_eq_zero (f := φ) (by
      simp only [← hφ] at h
      exact h)
    exact ⟨F, fun j => by rw [← hφ, boundary.ι_ι_assoc]⟩

/-- The product of the homotopy group of `K(A, d)` in the dimension `d` is the sum in `A`. -/
theorem nonempty_mulStruct_iff_value {f g fg : (shiftedSpace A d).PtSimplex d x} {i : Fin d} :
    Nonempty (PtSimplex.MulStruct f g fg i) ↔
      simplexValue fg = simplexValue f + simplexValue g := by
  have h (j : Fin (d + 2)) : (-1 : ℤ) ^ (j : ℕ) • simplexValue (mulFaces f g fg i j) =
      (-1 : ℤ) ^ (i : ℕ) • ((if j = i.castSucc.castSucc then simplexValue g else 0) -
        (if j = i.castSucc.succ then simplexValue fg else 0) +
          (if j = i.succ.succ then simplexValue f else 0)) := by
    have h₀ : simplexValue (.const : (shiftedSpace A d).PtSimplex d x) = 0 := sub_self _
    have h₁ : i.castSucc.succ ≠ i.castSucc.castSucc := by grind
    have h₂ : i.succ.succ ≠ i.castSucc.castSucc := by grind
    have h₃ : i.succ.succ ≠ i.castSucc.succ := by grind
    unfold mulFaces
    split_ifs <;> simp_all [pow_succ]
  rw [nonempty_mulStruct_iff, exists_faces_iff]
  simp only [h, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [(isUnit_neg_one.pow _).smul_eq_zero, sub_add_eq_add_sub, sub_eq_zero, add_comm, eq_comm]

/-- Every element of `A` is that of a pointed simplex. -/
theorem simplexValue_surjective :
    Function.Surjective (simplexValue (A := A) (d := d) (x := x)) := by
  classical
  intro a
  let ι : (Δ[d] : SSet.{0}) _⦋d⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hι : ι ∈ SSet.nonDegenerate _ d := by
    rw [stdSimplex.nonDegenerate_top_dim]
    rfl
  let u (y : (Δ[d] : SSet.{0}) _⦋d⦌) : A := if y = ι then a else 0
  have hu (y : (Δ[d] : SSet.{0}) _⦋d + 1⦌) :
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • u ((Δ[d] : SSet.{0}).δ i y) = 0 := by
    refine sum_eq_zero_of_degenerate (fun z hz => if_neg fun h : z = ι => hι (h ▸ hz)) ?_
    rw [SSet.degenerate_eq_univ_of_hasDimensionLT Δ[d] (d + 1) (d + 1)]
    exact Set.mem_univ y
  obtain ⟨F, hF⟩ := exists_universalCocycle_eq (X := Δ[d])
    (fun y => u y + universalCocycle A d ((const x : Δ[d] ⟶ shiftedSpace A d).app _ y)) fun y => by
      simp only [smul_add, Finset.sum_add_distrib, hu, zero_add]
      exact sum_universalCocycle_app (const x : Δ[d] ⟶ shiftedSpace A d) y
  refine ⟨⟨F, hom_ext_universalCocycle fun y => (hF y.1).trans ?_⟩, ?_⟩
  · have hy : y.1 ≠ ι := fun h => stdSimplex.notMem_boundary d
      (show ι ∈ (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).obj _ from h ▸ y.2)
    exact (congrArg (· + _) (if_neg hy)).trans (zero_add _)
  · exact (congrArg (· - _) ((hF ι).trans (congrArg (· + _) (if_pos rfl)))).trans
      (add_sub_cancel_right _ _)

/-- The homotopy groups of `K(A, d)` in the dimensions other than `d` are trivial. -/
theorem nonempty_mulStruct_of_ne (h : n ≠ d) (f g fg : (shiftedSpace A d).PtSimplex n x)
    (i : Fin n) : Nonempty (PtSimplex.MulStruct f g fg i) := by
  obtain ⟨φ, hφ⟩ := exists_boundary_hom (mulFaces f g fg i)
  obtain ⟨F, rfl⟩ := extendsToSimplex_of_ne (by omega) φ
  exact nonempty_mulStruct_iff.2 ⟨F, fun j => by rw [← hφ, boundary.ι_ι_assoc]⟩

end ComplementaryLemmas.EilenbergMacLane
