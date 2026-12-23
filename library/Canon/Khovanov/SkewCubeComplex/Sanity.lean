import Canon.Khovanov.SkewCubeComplex
import Canon.Lemmas.Khovanov.CubeSign
import Canon.Topology.Knot.Khovanov.Cube
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Tests for the complex of a skew-commutative cube

The complex vanishes in negative degrees and in degrees above the number of elements of the index
set; in degree `0` it is the object at the empty subset.  The component of the differential from
the summand at `L` to the summand at `La` is the structure map, the other components vanish.
For the sign square over the abelian groups, with the integers at every vertex, the components
are `1`, `1` out of the empty subset and `-1`, `1` into the whole set.  For index sets in
`Type`, the complex is the one of `CategoryTheory.SkewCube.complex`.
-/

namespace KhovanovB

namespace SkewCubeComplexSanity

universe u v w

open CategoryTheory Limits

variable {I : Type u} [DecidableEq I] [Fintype I] {B : Type v} [Category.{w} B] [Preadditive B]
  [HasFiniteBiproducts B]

/-! ### The objects of the complex -/

/-- The complex of a skew cube vanishes in negative degrees. -/
theorem isZero_totalComplex_X_of_neg (V : SkewCube I B) (i : ℤ) (hi : i < 0) :
    IsZero (V.totalComplex.X i) := by
  have : IsEmpty {L : Finset I // (L.card : ℤ) = i} :=
    ⟨fun L => absurd (L.2 ▸ Int.natCast_nonneg L.1.card) (not_le.2 hi)⟩
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun L => isEmptyElim L)

/-- The complex of a skew cube vanishes in the degrees above the number of elements of the index
set. -/
theorem isZero_totalComplex_X_of_card_lt (V : SkewCube I B) (i : ℤ)
    (hi : (Fintype.card I : ℤ) < i) : IsZero (V.totalComplex.X i) := by
  have : IsEmpty {L : Finset I // (L.card : ℤ) = i} :=
    ⟨fun L => absurd (L.2 ▸ Int.ofNat_le.2 (Finset.card_le_univ L.1)) (not_le.2 hi)⟩
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun L => isEmptyElim L)

/-- In degree `0` the complex of a skew cube is the object at the empty subset. -/
theorem nonempty_totalComplex_X_zero_iso (V : SkewCube I B) :
    Nonempty (V.totalComplex.X 0 ≅ V.obj ∅) := by
  let _ : Unique {L : Finset I // (L.card : ℤ) = 0} :=
    ⟨⟨⟨∅, by rw [Finset.card_empty, Nat.cast_zero]⟩⟩, fun L =>
      Subtype.ext (Finset.card_eq_zero.1 (Int.ofNat_eq_zero.1 L.2))⟩
  exact ⟨biproductUniqueIso fun L : {L : Finset I // (L.card : ℤ) = 0} => V.obj L.1⟩

/-! ### The components of the differential -/

/-- On the summand `V(L)` the differential is the sum, over the elements `a` outside `L`, of the
structure maps `ξ_a(L)` into the summands `V(La)`. -/
theorem ι_d (V : SkewCube I B) (i : ℤ) (L : {L : Finset I // (L.card : ℤ) = i}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = i} => V.obj L.1) L ≫
      V.totalComplex.d i (i + 1) = ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = i + 1} => V.obj L.1)
          ⟨insert a.1 L.1, SkewCube.natCast_card_insert a.2 L.2⟩ := by
  unfold SkewCube.totalComplex
  dsimp only [CochainComplex.of]
  rw [CochainComplex.of_d]
  exact biproduct.ι_desc _ L

/-- The component of the differential from the summand `V(L)` to the summand `V(La)` is the
structure map `ξ_a(L)`. -/
theorem ι_d_π_insert (V : SkewCube I B) (i : ℤ) (L : {L : Finset I // (L.card : ℤ) = i}) (a : I)
    (ha : a ∉ L.1) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = i} => V.obj L.1) L ≫
      V.totalComplex.d i (i + 1) ≫
        biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = i + 1} => V.obj L.1)
          ⟨insert a L.1, SkewCube.natCast_card_insert ha L.2⟩ = V.map L.1 a ha :=
  V.ι_comp_π_insert (fun _ _ ha h => SkewCube.natCast_card_insert ha h) _ (ι_d V i) L a ha

/-- The component of the differential from the summand `V(L)` to the summand `V(L')` vanishes
when `L'` is not `La` for an element `a` outside `L`. -/
theorem ι_d_π_eq_zero (V : SkewCube I B) (i : ℤ) (L : {L : Finset I // (L.card : ℤ) = i})
    (L' : {L : Finset I // (L.card : ℤ) = i + 1}) (h : ∀ a, a ∉ L.1 → insert a L.1 ≠ L'.1) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = i} => V.obj L.1) L ≫
      V.totalComplex.d i (i + 1) ≫
        biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = i + 1} => V.obj L.1) L' = 0 :=
  V.ι_comp_π_eq_zero (fun _ _ ha h => SkewCube.natCast_card_insert ha h) _ (ι_d V i) L L' h

/-! ### The sign square -/

/-- The sign cube at an object `X` on a linearly ordered index set: `X` at every vertex, and on
the edge from `L` to `La` the identity of `X` multiplied by the sign `cubeSign L a`, which is
`-1` to the number of elements of `L` below `a`. -/
def signCube (I : Type u) [LinearOrder I] (X : B) : SkewCube I B where
  obj _ := X
  map L a _ := cubeSign L a • 𝟙 X
  anticomm L a b ha hb hab hba := by
    have hne : a ≠ b := fun e => hab (e ▸ Finset.mem_insert_self _ _)
    simp only [eqToHom_refl, Category.comp_id, Preadditive.comp_zsmul, smul_smul]
    rw [← add_smul, mul_comm, mul_comm (cubeSign (insert b L) a),
      cubeSign_mul_insert L hne ha hb, neg_add_cancel, zero_smul]

/-- In the complex of the sign square over the abelian groups, with the integers at every
vertex, the components of the differential from the summand at the empty subset to the summands
at `{0}` and at `{1}` are the identity. -/
theorem signCube_ι_d_π_empty :
    (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 0} =>
        (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨∅, by decide⟩ ≫
      (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).totalComplex.d 0 (0 + 1) ≫
        biproduct.π (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 0 + 1} =>
          (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨insert 0 ∅, by decide⟩).hom
      (1 : ℤ) = (1 : ℤ) ∧
    (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 0} =>
        (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨∅, by decide⟩ ≫
      (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).totalComplex.d 0 (0 + 1) ≫
        biproduct.π (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 0 + 1} =>
          (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨insert 1 ∅, by decide⟩).hom
      (1 : ℤ) = (1 : ℤ) := by
  rw [ι_d_π_insert (signCube (Fin 2) (ModuleCat.of ℤ ℤ)) 0 ⟨∅, by decide⟩ 0 (by decide),
    ι_d_π_insert (signCube (Fin 2) (ModuleCat.of ℤ ℤ)) 0 ⟨∅, by decide⟩ 1 (by decide)]
  exact ⟨rfl, rfl⟩

/-- In the same complex the component of the differential from the summand at `{0}` to the
summand at `{0, 1}` is multiplication by `-1`. -/
theorem signCube_ι_d_π_neg :
    (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} =>
        (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨{0}, by decide⟩ ≫
      (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).totalComplex.d 1 (1 + 1) ≫
        biproduct.π (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1 + 1} =>
          (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨insert 1 {0}, by decide⟩).hom
      (1 : ℤ) = (-1 : ℤ) := by
  rw [ι_d_π_insert (signCube (Fin 2) (ModuleCat.of ℤ ℤ)) 1 ⟨{0}, by decide⟩ 1 (by decide)]
  rfl

/-- In the same complex the component of the differential from the summand at `{1}` to the
summand at `{0, 1}` is the identity. -/
theorem signCube_ι_d_π_pos :
    (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} =>
        (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨{1}, by decide⟩ ≫
      (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).totalComplex.d 1 (1 + 1) ≫
        biproduct.π (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1 + 1} =>
          (signCube (Fin 2) (ModuleCat.of ℤ ℤ)).obj L.1) ⟨insert 0 {1}, by decide⟩).hom
      (1 : ℤ) = (1 : ℤ) := by
  rw [ι_d_π_insert (signCube (Fin 2) (ModuleCat.of ℤ ℤ)) 1 ⟨{1}, by decide⟩ 0 (by decide)]
  rfl

/-! ### The older form of the notion -/

/-- The complex of a skew cube is the complex `CategoryTheory.SkewCube.complex` of the same
objects and structure maps. -/
theorem totalComplex_eq_complex {I : Type} [DecidableEq I] [Fintype I] (V : SkewCube I B) :
    V.totalComplex = CategoryTheory.SkewCube.complex ⟨V.obj, V.map, V.anticomm⟩ := by
  have hd : ∀ i : ℤ, (biproduct.desc fun L : {L : Finset I // (L.card : ℤ) = i} =>
      ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = i + 1} => V.obj L.1)
          ⟨insert a.1 L.1, SkewCube.natCast_card_insert a.2 L.2⟩) =
      CategoryTheory.SkewCube.complexD ⟨V.obj, V.map, V.anticomm⟩ i := by
    intro i
    refine biproduct.hom_ext' _ _ fun L => biproduct.hom_ext _ _ fun L' => ?_
    rw [biproduct.ι_desc, CategoryTheory.SkewCube.complexD, biproduct.ι_matrix, biproduct.lift_π,
      Preadditive.sum_comp]
    have hedge : ∀ a : I, a ∉ Finset.univ.filter (· ∉ L.1) →
        CategoryTheory.SkewCube.edge ⟨V.obj, V.map, V.anticomm⟩ a L.1 L'.1 = 0 := fun a ha =>
      dif_neg fun h => ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h.1⟩)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ L.1)))
      fun a _ ha => hedge a ha, Finset.sum_subtype (Finset.univ.filter (· ∉ L.1))
        (fun a => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ a)])
        fun a => CategoryTheory.SkewCube.edge ⟨V.obj, V.map, V.anticomm⟩ a L.1 L'.1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Category.assoc, biproduct.ι_π, CategoryTheory.SkewCube.edge]
    by_cases h : insert a.1 L.1 = L'.1
    · rw [dif_pos (Subtype.ext h), dif_pos ⟨a.2, h⟩]
    · rw [dif_neg fun e => h (congrArg Subtype.val e), dif_neg fun e => h e.2, comp_zero]
  unfold SkewCube.totalComplex CategoryTheory.SkewCube.complex
  congr 1
  funext i
  exact hd i

end SkewCubeComplexSanity

end KhovanovB
