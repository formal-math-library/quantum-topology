import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The tower of a unipotent group on a two-chart covering

The truncations of a group with positively graded functions form a tower of central extensions by
vector groups, on whose layers a character of the grading group acts diagonally. On a two-chart
covering, twisted by such a character, the double cosets of the whole group are therefore
presented, in the dimension given by the sum over the coordinates of `h¹ - h⁰` of their lines.

## Main results

* `Generators.truncationExtension`: one step of the tower.
* `Generators.twist`: the twist by a character.
* `Generators.presented_truncation`: the double cosets of every truncation are presented.
* `Generators.toTruncation_bijective`: a high truncation is the whole group.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u w u'

namespace PositiveGradedBialgebra.Generators

open HopfAlgebra BunUnipotent

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  [GradedAlgebra 𝒜] {I : Type u'} [Finite I] (G : Generators (k := k) 𝒜 I)
  (hA : IsPositiveGrading deg 𝒜)

omit [CharZero k] [Finite I] in
/-- A change of algebra preserves the levels. -/
theorem level_le_comap {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (n : ℤ) (φ : A →ₐ[k] B) :
    G.level (R := A) hA n ≤ (G.level (R := B) hA n).comap (pointsMap k H φ) := fun g hg =>
  (G.mem_level_iff hA).mpr fun i hi => by
    rw [G.coord_pointsMap, (G.mem_level_iff hA).mp hg i hi, map_zero]

omit [CharZero k] [Finite I] in
/-- Two points have the same class in a truncation if they agree below its level. -/
theorem mk_eq_mk_iff {A : Type*} [CommRing A] [Algebra k A] {n : ℤ} {g g' : Points k H A} :
    (g : Points k H A ⧸ G.level hA n) = (g' : Points k H A ⧸ G.level hA n) ↔
      G.Agree (deg := deg) n g g' := by
  rw [QuotientGroup.eq, G.agree_iff_inv_mul_mem hA]

/-- The truncation at level `m`: the group of points modulo those with vanishing coordinates of
level at most `m`. -/
def truncation (m : ℕ) : GroupFunctor k where
  obj A := GrpCat.of (Points k H A ⧸ G.level (R := A) hA ((m : ℤ) + 1))
  map f := GrpCat.ofHom (QuotientGroup.map _ _ (pointsMap k H f.hom) (G.level_le_comap hA _ f.hom))
  map_id A := by
    ext g
    exact (G.mk_eq_mk_iff hA).mpr fun i _ => rfl
  map_comp f f' := by
    ext g
    exact (G.mk_eq_mk_iff hA).mpr fun i _ => rfl

/-- The class of a point in a truncation. -/
def toTruncation (m : ℕ) (A : CommAlgCat.{u} k) :
    Points k H A →* (G.truncation hA m).obj A :=
  QuotientGroup.mk' _

omit [CharZero k] [Finite I] in
/-- The classes of points are natural. -/
theorem map_toTruncation (m : ℕ) {A B : CommAlgCat.{u} k} (f : A ⟶ B) (g : Points k H A) :
    (G.truncation hA m).map f (G.toTruncation hA m A g) =
      G.toTruncation hA m B (pointsMap k H f.hom g) := rfl

omit [CharZero k] [Finite I] in
/-- Every class comes from a point. -/
theorem toTruncation_surjective (m : ℕ) (A : CommAlgCat.{u} k) :
    Function.Surjective (G.toTruncation hA m A) :=
  QuotientGroup.mk_surjective

omit [CharZero k] [Finite I] in
/-- Classes in a truncation are equal when the coordinates up to its level are. -/
theorem toTruncation_eq_iff (m : ℕ) {A : CommAlgCat.{u} k} {g g' : Points k H A} :
    G.toTruncation hA m A g = G.toTruncation hA m A g' ↔
      G.Agree (deg := deg) ((m : ℤ) + 1) g g' :=
  G.mk_eq_mk_iff hA

omit [CharZero k] [Finite I] in
/-- A truncation above the levels of all coordinates is the whole group. -/
theorem toTruncation_bijective (m : ℕ) (hm : ∀ i, deg (G.degree i) ≤ m)
    (A : CommAlgCat.{u} k) : Function.Bijective (G.toTruncation hA m A) := by
  refine ⟨fun g g' h => G.ext_coord hA fun i => (G.toTruncation_eq_iff hA m).mp h i ?_,
    G.toTruncation_surjective hA m A⟩
  have := hm i
  omega

/-- The truncation at level zero is trivial. -/
instance subsingleton_truncation_zero (A : CommAlgCat.{u} k) :
    Subsingleton ((G.truncation hA 0).obj A) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨g, rfl⟩ := G.toTruncation_surjective hA 0 A x
  obtain ⟨g', rfl⟩ := G.toTruncation_surjective hA 0 A y
  rw [G.toTruncation_eq_iff, G.agree_iff_inv_mul_mem hA, G.level_eq_top hA (by simp)]
  exact Subgroup.mem_top _

include hA in
omit [Finite I] in
/-- The levels of the coordinates are positive. -/
theorem deg_degree_pos (i : I) : 0 < deg (G.degree i) :=
  hA.deg_pos (G.degree_ne_zero i) (G.elem_mem i) ((G.algebraicIndependent hA).ne_zero i)

/-- The number of coordinates of level `m + 1`. -/
abbrev layerCard (deg : X →+ ℤ) (G : Generators (k := k) 𝒜 I) (m : ℕ) : ℕ :=
  Nat.card {i : I // deg (G.degree i) = (m : ℤ) + 1}

/-- A numbering of the coordinates of level `m + 1`. -/
def layerIndex (deg : X →+ ℤ) (G : Generators (k := k) 𝒜 I) (m : ℕ) :
    {i : I // deg (G.degree i) = (m : ℤ) + 1} ≃ Fin (layerCard deg G m) :=
  Finite.equivFin _

/-- The point with the coordinates `y` in level `m + 1` and zero elsewhere. -/
def layerPoint (m : ℕ) {A : CommAlgCat.{u} k} (y : Fin (layerCard deg G m) → A) :
    Points k H A :=
  (G.pointsEquiv hA).symm fun i =>
    if h : deg (G.degree i) = (m : ℤ) + 1 then y (layerIndex deg G m ⟨i, h⟩) else 0

/-- The coordinates of a layer point outside its level. -/
theorem coord_layerPoint_of_ne {m : ℕ} {A : CommAlgCat.{u} k}
    (y : Fin (layerCard deg G m) → A) {i : I} (hi : deg (G.degree i) ≠ (m : ℤ) + 1) :
    G.coord (G.layerPoint hA m y) i = 0 := by
  simp [layerPoint, hi]

/-- The coordinates of a layer point in its level. -/
theorem coord_layerPoint {m : ℕ} {A : CommAlgCat.{u} k}
    (y : Fin (layerCard deg G m) → A) {i : I} (hi : deg (G.degree i) = (m : ℤ) + 1) :
    G.coord (G.layerPoint hA m y) i = y (layerIndex deg G m ⟨i, hi⟩) := by
  simp [layerPoint, hi]

/-- A layer point vanishes below its level. -/
theorem layerPoint_mem_level {m : ℕ} {A : CommAlgCat.{u} k}
    (y : Fin (layerCard deg G m) → A) :
    G.layerPoint hA m y ∈ G.level hA ((m : ℤ) + 1) :=
  (G.mem_level_iff hA).mpr fun _ hi => G.coord_layerPoint_of_ne hA y hi.ne

/-- The projection between consecutive truncations. -/
def truncationProj (m : ℕ) : G.truncation hA (m + 1) ⟶ G.truncation hA m where
  app A := GrpCat.ofHom (QuotientGroup.map _ _ (MonoidHom.id _) fun g hg =>
    (G.mem_level_iff hA).mpr fun i hi =>
      (G.mem_level_iff hA).mp hg i (by push_cast; omega))
  naturality A B f := by
    ext g
    induction g using QuotientGroup.induction_on with
    | H g => rfl

omit [CharZero k] [Finite I] in
/-- The projection on the class of a point. -/
theorem truncationProj_toTruncation (m : ℕ) (A : CommAlgCat.{u} k) (g : Points k H A) :
    (G.truncationProj hA m).app A (G.toTruncation hA (m + 1) A g) = G.toTruncation hA m A g := rfl

/-- The coordinates of an element of a layer. -/
def layerCoord (m : ℕ) {A : CommAlgCat.{u} k} (z : A ⊗[k] (Fin (layerCard deg G m) → k))
    (j : Fin (layerCard deg G m)) : A :=
  BunUnipotent.coord
    (LinearMap.proj (R := k) (φ := fun _ : Fin (layerCard deg G m) => k) j) z

omit [CharZero k] [DecidableEq X] [GradedAlgebra 𝒜] [Finite I] in
/-- The coordinates of a combination. -/
theorem layerCoord_combine (m : ℕ) {A : CommAlgCat.{u} k}
    (y : Fin (layerCard deg G m) → A) :
    layerCoord (deg := deg) G m (combine (fun i => (Pi.single i 1 : _ → k)) y) = y :=
  funext fun j => coord_combine (fun a b => by simp [Pi.single_apply]) y j

/-- The inclusion of a layer. -/
def layerIncl (m : ℕ) (A : CommAlgCat.{u} k) (z : A ⊗[k] (Fin (layerCard deg G m) → k)) :
    (G.truncation hA (m + 1)).obj A :=
  G.toTruncation hA (m + 1) A (G.layerPoint hA m (layerCoord G m z))

/-- The inclusion of a layer is additive. -/
theorem layerIncl_add (m : ℕ) (A : CommAlgCat.{u} k)
    (z z' : A ⊗[k] (Fin (layerCard deg G m) → k)) :
    G.layerIncl hA m A (z + z') = G.layerIncl hA m A z * G.layerIncl hA m A z' := by
  simp only [layerIncl]
  rw [← map_mul, G.toTruncation_eq_iff]
  intro i hi
  rw [G.coord_mul_left hA (G.layerPoint_mem_level hA _) _ (by push_cast at hi; omega)]
  by_cases h : deg (G.degree i) = (m : ℤ) + 1
  · simp [G.coord_layerPoint hA _ h, layerCoord]
  · simp [G.coord_layerPoint_of_ne hA _ h]

/-- The inclusion of a layer is injective. -/
theorem layerIncl_injective (m : ℕ) (A : CommAlgCat.{u} k) :
    Function.Injective (G.layerIncl hA m A) := by
  intro z z' h
  obtain ⟨y, rfl⟩ := combine_single_surjective A z
  obtain ⟨y', rfl⟩ := combine_single_surjective A z'
  congr 1
  funext j
  obtain ⟨⟨i, hi⟩, rfl⟩ := (layerIndex deg G m).surjective j
  have := (G.toTruncation_eq_iff hA (m + 1)).mp h i (by push_cast; omega)
  rwa [G.coord_layerPoint hA _ hi, G.coord_layerPoint hA _ hi, layerCoord_combine,
    layerCoord_combine] at this

/-- The inclusion of a layer is natural. -/
theorem map_layerIncl (m : ℕ) {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (z : A ⊗[k] (Fin (layerCard deg G m) → k)) :
    (G.truncation hA (m + 1)).map f (G.layerIncl hA m A z) =
      G.layerIncl hA m B (tensorMap _ f z) := by
  simp only [layerIncl]
  rw [G.map_toTruncation, G.toTruncation_eq_iff]
  intro i _
  rw [G.coord_pointsMap]
  by_cases h : deg (G.degree i) = (m : ℤ) + 1
  · rw [G.coord_layerPoint hA _ h, G.coord_layerPoint hA _ h, layerCoord, layerCoord,
      coord_tensorMap]
  · rw [G.coord_layerPoint_of_ne hA _ h, G.coord_layerPoint_of_ne hA _ h, map_zero]

/-- The image of a layer is the kernel of the projection. -/
theorem truncationProj_eq_one_iff (m : ℕ) (A : CommAlgCat.{u} k)
    (x : (G.truncation hA (m + 1)).obj A) :
    (G.truncationProj hA m).app A x = 1 ↔ ∃ z, G.layerIncl hA m A z = x := by
  obtain ⟨g, rfl⟩ := G.toTruncation_surjective hA (m + 1) A x
  rw [G.truncationProj_toTruncation, ← map_one (G.toTruncation hA m A), G.toTruncation_eq_iff]
  constructor
  · intro hg
    refine ⟨combine (fun j => Pi.single j 1) fun j => G.coord g
      ((layerIndex deg G m).symm j).1, ?_⟩
    simp only [layerIncl, layerCoord_combine]
    refine (G.toTruncation_eq_iff hA (m + 1)).mpr fun i hi => ?_
    by_cases h : deg (G.degree i) = (m : ℤ) + 1
    · rw [G.coord_layerPoint hA _ h, Equiv.symm_apply_apply]
    · rw [G.coord_layerPoint_of_ne hA _ h, hg i (by push_cast at hi; omega), G.coord_one hA]
  · rintro ⟨z, hz⟩
    exact (((G.toTruncation_eq_iff hA (m + 1)).mp hz).mono G (by push_cast; omega)).symm.trans G
      (G.layerPoint_mem_level hA _)

/-- A layer is central. -/
theorem layerIncl_mul_comm (m : ℕ) (A : CommAlgCat.{u} k)
    (z : A ⊗[k] (Fin (layerCard deg G m) → k)) (x : (G.truncation hA (m + 1)).obj A) :
    G.layerIncl hA m A z * x = x * G.layerIncl hA m A z := by
  obtain ⟨g, rfl⟩ := G.toTruncation_surjective hA (m + 1) A x
  simp only [layerIncl]
  rw [← map_mul, ← map_mul, G.toTruncation_eq_iff]
  exact (G.agree_mul_comm hA (G.layerPoint_mem_level hA _) g).mono G (by push_cast; omega)

/-- One step of the tower: a central extension by the coordinates of one level. -/
def truncationExtension (m : ℕ) :
    VectorExtension (G.truncation hA (m + 1)) (G.truncation hA m)
      (Fin (layerCard deg G m) → k) where
  proj := G.truncationProj hA m
  incl := G.layerIncl hA m
  incl_add := G.layerIncl_add hA m
  incl_injective := G.layerIncl_injective hA m
  map_incl := G.map_layerIncl hA m
  proj_surjective A x := by
    obtain ⟨g, rfl⟩ := G.toTruncation_surjective hA m A x
    exact ⟨G.toTruncation hA (m + 1) A g, rfl⟩
  proj_eq_one_iff := G.truncationProj_eq_one_iff hA m
  commute := G.layerIncl_mul_comm hA m

/-- The inclusion of a layer in coordinates. -/
theorem inclCoord_truncationExtension (m : ℕ) {A : CommAlgCat.{u} k}
    (y : Fin (layerCard deg G m) → A) :
    (G.truncationExtension hA m).inclCoord y =
      G.toTruncation hA (m + 1) A (G.layerPoint hA m y) := by
  change G.layerIncl hA m A (combine (fun i => Pi.single i 1) y) = _
  simp only [layerIncl, layerCoord_combine]

variable {R : CommAlgCat.{u} k} (t : Multiplicative X →* R)

/-- A character with values in `R`, with values in `R ⊗ A`. -/
def chartCharacter (A : CommAlgCat.{u} k) : Multiplicative X →* (chartFunctor R).obj A :=
  (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A).toMonoidHom.comp t

/-- The automorphism of a truncation on a chart by a character. -/
def twist (m : ℕ) : chartFunctor R ⋙ G.truncation hA m ⟶ chartFunctor R ⋙ G.truncation hA m where
  app A := GrpCat.ofHom (QuotientGroup.map _ _ (G.scale hA (chartCharacter t A))
    fun _ hg => G.scale_mem_level hA _ hg)
  naturality A B f := by
    ext g
    induction g using QuotientGroup.induction_on with
    | H g =>
      refine (G.mk_eq_mk_iff hA).mpr fun i _ => ?_
      rw [G.coord_scale, G.coord_pointsMap, G.coord_pointsMap, G.coord_scale, map_mul]
      congr 1
      simp [chartCharacter, chartFunctor]

omit [Finite I] in
/-- The twist on the class of a point. -/
theorem twist_toTruncation (m : ℕ) (A : CommAlgCat.{u} k)
    (g : Points k H ((chartFunctor R).obj A)) :
    (G.twist hA t m).app A (G.toTruncation hA m _ g) =
      G.toTruncation hA m _ (G.scale hA (chartCharacter t A) g) := rfl

/-- The twist commutes with the projections. -/
theorem proj_twist (m : ℕ) (A : CommAlgCat.{u} k)
    (x : (G.truncation hA (m + 1)).obj ((chartFunctor R).obj A)) :
    (G.truncationExtension hA m).proj.app _ ((G.twist hA t (m + 1)).app A x) =
      (G.twist hA t m).app A ((G.truncationExtension hA m).proj.app _ x) := by
  induction x using QuotientGroup.induction_on with
  | H g => rfl

/-- The twist multiplies the coordinates of a layer by the values of the character. -/
theorem twist_inclCoord (m : ℕ) (A : CommAlgCat.{u} k)
    (y : Fin (layerCard deg G m) → R ⊗[k] A) :
    (G.twist hA t (m + 1)).app A ((G.truncationExtension hA m).inclCoord
      (A := (chartFunctor R).obj A) y) = (G.truncationExtension hA m).inclCoord
        (A := (chartFunctor R).obj A) fun j =>
          (t (Multiplicative.ofAdd (G.degree ((layerIndex deg G m).symm j).1)) ⊗ₜ[k] (1 : A)) *
            y j := by
  rw [G.inclCoord_truncationExtension, G.inclCoord_truncationExtension, G.twist_toTruncation,
    G.toTruncation_eq_iff]
  intro i _
  rw [G.coord_scale]
  by_cases h : deg (G.degree i) = (m : ℤ) + 1
  · rw [G.coord_layerPoint hA _ h, G.coord_layerPoint hA _ h]
    simp [chartCharacter]
  · rw [G.coord_layerPoint_of_ne hA _ h, G.coord_layerPoint_of_ne hA _ h, mul_zero]

variable {R₀ R₁ : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) [Fintype I]

/-- The double cosets of every truncation on a two-chart covering are presented. -/
theorem presented_truncation
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i)))))]
    [∀ i, FiniteDimensional k (R ⧸ LinearMap.range (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i)))))] (m : ℕ) :
    (chartCospan (G.truncation hA m) a₀ a₁ (G.twist hA t m)).Presented
      (∑ i with deg (G.degree i) ≤ m,
        ((Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁
          (t (Multiplicative.ofAdd (G.degree i))))) : ℤ) -
        Module.finrank k (LinearMap.ker (lineDifference a₀ a₁
          (t (Multiplicative.ofAdd (G.degree i))))))) := by
  classical
  induction m with
  | zero =>
    rw [Finset.filter_false_of_mem fun i _ => by simpa using G.deg_degree_pos hA i,
      Finset.sum_empty]
    have : ∀ A, Subsingleton ((chartCospan (G.truncation hA 0) a₀ a₁ (G.twist hA t 0)).L.obj A) :=
      fun A => G.subsingleton_truncation_zero hA _
    have : ∀ A, Subsingleton ((chartCospan (G.truncation hA 0) a₀ a₁ (G.twist hA t 0)).R.obj A) :=
      fun A => G.subsingleton_truncation_zero hA _
    have : ∀ A, Subsingleton ((chartCospan (G.truncation hA 0) a₀ a₁ (G.twist hA t 0)).M.obj A) :=
      fun A => G.subsingleton_truncation_zero hA _
    exact Cospan.presented_of_subsingleton
  | succ m ih =>
    let e := layerIndex deg G m
    have := presented_chartCospan (G.truncationExtension hA m) a₀ a₁ (G.twist hA t (m + 1))
      (G.twist hA t m) (G.proj_twist hA t m)
      (fun j => t (Multiplicative.ofAdd (G.degree (e.symm j).1))) (G.twist_inclCoord hA t m) ih
    convert this using 2
    have hsplit : (Finset.univ.filter fun i => deg (G.degree i) ≤ ((m + 1 : ℕ) : ℤ)) =
        (Finset.univ.filter fun i => deg (G.degree i) ≤ (m : ℤ)) ∪
          (Finset.univ.filter fun i => deg (G.degree i) = (m : ℤ) + 1) := by
      ext i
      simp
      omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun i _ h h' => by omega)]
    congr 1
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact Fintype.sum_equiv e _ _ fun x => congrArg
      (fun y : {i // deg (G.degree i) = (m : ℤ) + 1} =>
        (Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁
            (t (Multiplicative.ofAdd (G.degree y.1))))) : ℤ) -
          Module.finrank k (LinearMap.ker (lineDifference a₀ a₁
            (t (Multiplicative.ofAdd (G.degree y.1)))))) (e.symm_apply_apply x).symm

end PositiveGradedBialgebra.Generators
