/-
The homology of a space that is split symmetrically along a subspace.
-/
import Canon.Lemmas.Covering.SymmetricSplitting
import Canon.Lemmas.SingularHomology.IntToRat

/-!
# The homology of a symmetric splitting

Let `S` be a symmetric splitting of a space `U` along a path connected space `Y`: two open pieces
exchanged by a reflection, meeting in a set that deforms onto `Y`.  Suppose that the first
integral homology groups of `Y` and of the upper piece are infinite cyclic, and that `Y` carries
the first homology of the upper piece.  The Mayer–Vietoris sequence of the two pieces then
computes the homology of `U` in low degrees:

* the upper piece and `Y` carry the first integral homology of `U`, which is infinite cyclic
  (`SymmetricSplitting.bijective_homology_upper`, `SymmetricSplitting.bijective_homology_incl`,
  `SymmetricSplitting.nonempty_homology_addEquiv_int`);
* the second integral homology of `U` vanishes when that of the upper piece does
  (`SymmetricSplitting.subsingleton_homology_two`);
* the rational homology of `U` vanishes in the degrees `k ≥ 2` when the integral homology of the
  upper piece and the rational homology of `Y` do (`SymmetricSplitting.subsingleton_homology_rat`).

The model is the complement of the double of a slice disc in the double of a homology ball: the
upper piece deforms onto the complement of the disc in the ball, and `Y` is the complement of the
knot in the boundary.
-/

open Set CategoryTheory AlgebraicTopology SingularHomology

namespace SingularHomology

/-- A surjective additive map between infinite cyclic groups is injective. -/
theorem injective_of_surjective_of_addEquiv_int {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ ℤ) (e' : H ≃+ ℤ) (φ : G →+ H) (hφ : Function.Surjective φ) :
    Function.Injective φ := by
  have hθ : Function.Surjective ((e.symm.toAddMonoidHom.comp e'.toAddMonoidHom).comp φ) :=
    (e.symm.surjective.comp e'.surjective).comp hφ
  have hinj : Function.Injective ((e.symm.toAddMonoidHom.comp e'.toAddMonoidHom).comp φ) := by
    rcases eq_self_or_eq_neg_of_addEquiv_int e _ hθ with h | h
    · intro x y hxy
      rwa [h, h] at hxy
    · intro x y hxy
      rw [h, h] at hxy
      exact neg_injective hxy
  intro x y hxy
  exact hinj (by simp only [AddMonoidHom.comp_apply, hxy])

/-- A space whose integral homology vanishes in some degree has no rational homology in that
degree. -/
theorem subsingleton_homology_rat_of_int (X : Type) [TopologicalSpace X] (k : ℕ)
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X)) := by
  refine ⟨fun v w => ?_⟩
  obtain ⟨n, hn, z, hz⟩ := exists_int_smul_eq_singularHomologyIntToRat (v - w)
  rw [Subsingleton.elim z 0, map_zero] at hz
  have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.2 hn
  exact sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_left hn')

section Homeomorph

universe w v t

variable {X : Type w} [TopologicalSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- A homeomorphism of the ambient space that carries the subset `A` onto the subset `B` induces
a bijection between the homology of `A` and that of `B`. -/
theorem bijective_subspaceHomologyMap_of_image_eq (ρ : X ≃ₜ X) {A B : Set X}
    (hAB : Set.MapsTo (ρ : C(X, X)) A B) (hBA : Set.MapsTo (ρ.symm : C(X, X)) B A) (k : ℕ) :
    Function.Bijective (subspaceHomologyMap M (ρ : C(X, X)) hAB k) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨subspaceHomologyMap M (ρ.symm : C(X, X)) hBA k, fun x => ?_, fun x => ?_⟩
  · rw [subspaceHomologyMap_comp_apply, subspaceHomologyMap_congr M
      (f := (ρ.symm : C(X, X)).comp (ρ : C(X, X))) (g := ContinuousMap.id X) (hBA.comp hAB)
      (Set.mapsTo_id A) (fun x _ => ρ.symm_apply_apply x) k, subspaceHomologyMap_id]
    rfl
  · rw [subspaceHomologyMap_comp_apply, subspaceHomologyMap_congr M
      (f := (ρ : C(X, X)).comp (ρ.symm : C(X, X))) (g := ContinuousMap.id X) (hAB.comp hBA)
      (Set.mapsTo_id B) (fun x _ => ρ.apply_symm_apply x) k, subspaceHomologyMap_id]
    rfl

end Homeomorph

end SingularHomology

namespace SymmetricSplitting

variable {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y] (S : SymmetricSplitting U Y)

/-- The two pieces of a symmetric splitting form a square of subsets. -/
theorem isCoverSquare : IsCoverSquare (S.upper ∩ S.lower) S.upper S.lower univ :=
  ⟨S.isOpen_upper, S.isOpen_lower, rfl, S.upper_union_lower⟩

/-- The reflection maps the upper piece into the lower piece. -/
theorem mapsTo_reflect_upper : Set.MapsTo (S.reflect : C(U, U)) S.upper S.lower :=
  fun _ hx => S.reflect_image_upper ▸ Set.mem_image_of_mem S.reflect hx

/-- The reflection maps the lower piece into the upper piece. -/
theorem mapsTo_reflect_lower : Set.MapsTo (S.reflect : C(U, U)) S.lower S.upper :=
  fun _ hx => S.reflect_image_lower ▸ Set.mem_image_of_mem S.reflect hx

/-- The inverse of the reflection maps the lower piece into the upper piece. -/
theorem mapsTo_reflect_symm_lower : Set.MapsTo (S.reflect.symm : C(U, U)) S.lower S.upper := by
  intro y hy
  have hy' : y ∈ S.reflect '' S.upper := S.reflect_image_upper.symm ▸ hy
  obtain ⟨x, hx, rfl⟩ := hy'
  simpa using hx

/-- The inverse of the reflection maps the upper piece into the lower piece. -/
theorem mapsTo_reflect_symm_upper : Set.MapsTo (S.reflect.symm : C(U, U)) S.upper S.lower := by
  intro y hy
  have hy' : y ∈ S.reflect '' S.lower := S.reflect_image_lower.symm ▸ hy
  obtain ⟨x, hx, rfl⟩ := hy'
  simpa using hx

/-- The inclusion of the middle into the upper piece. -/
def inclUpper : C(Y, ↥S.upper) :=
  ⟨fun y => ⟨S.incl y, (S.incl_mem y).1⟩, S.incl.continuous.subtype_mk _⟩

section Coefficients

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- The reflection induces a bijection from the homology of the upper piece to that of the lower
piece. -/
theorem bijective_subspaceHomologyMap_reflect_upper (k : ℕ) :
    Function.Bijective (subspaceHomologyMap M (S.reflect : C(U, U)) S.mapsTo_reflect_upper k) :=
  bijective_subspaceHomologyMap_of_image_eq M S.reflect S.mapsTo_reflect_upper
    S.mapsTo_reflect_symm_lower k

/-- The reflection maps the intersection of the two pieces into itself. -/
theorem mapsTo_reflect_inter :
    Set.MapsTo (S.reflect : C(U, U)) (S.upper ∩ S.lower) (S.upper ∩ S.lower) :=
  fun _ hx => ⟨S.mapsTo_reflect_lower hx.2, S.mapsTo_reflect_upper hx.1⟩

/-- The inverse of the reflection maps the intersection of the two pieces into itself. -/
theorem mapsTo_reflect_symm_inter :
    Set.MapsTo (S.reflect.symm : C(U, U)) (S.upper ∩ S.lower) (S.upper ∩ S.lower) :=
  fun _ hx => ⟨S.mapsTo_reflect_symm_lower hx.2, S.mapsTo_reflect_symm_upper hx.1⟩

/-- The lower piece has no homology in a degree in which the upper piece has none. -/
theorem subsingleton_subspaceHomology_lower (k : ℕ)
    [Subsingleton (subspaceHomology M S.upper k)] : Subsingleton (subspaceHomology M S.lower k) :=
  ⟨fun x y => by
    obtain ⟨x', rfl⟩ := (S.bijective_subspaceHomologyMap_reflect_upper M k).2 x
    obtain ⟨y', rfl⟩ := (S.bijective_subspaceHomologyMap_reflect_upper M k).2 y
    rw [Subsingleton.elim x' y']⟩

/-- If the intersection of the two pieces injects into the homology of the upper piece, it
injects into the homology of the lower piece. -/
theorem injective_incl_inter_lower (k : ℕ)
    (ha : Function.Injective (subspaceHomologyIncl M S.isCoverSquare.subset_left k)) :
    Function.Injective (subspaceHomologyIncl M S.isCoverSquare.subset_right k) := by
  intro z w hzw
  obtain ⟨z', rfl⟩ := (bijective_subspaceHomologyMap_of_image_eq M S.reflect
    S.mapsTo_reflect_inter S.mapsTo_reflect_symm_inter k).2 z
  obtain ⟨w', rfl⟩ := (bijective_subspaceHomologyMap_of_image_eq M S.reflect
    S.mapsTo_reflect_inter S.mapsTo_reflect_symm_inter k).2 w
  rw [← subspaceHomologyMap_incl M (S.reflect : C(U, U)) S.isCoverSquare.subset_left
      S.isCoverSquare.subset_right S.mapsTo_reflect_inter S.mapsTo_reflect_upper k z',
    ← subspaceHomologyMap_incl M (S.reflect : C(U, U)) S.isCoverSquare.subset_left
      S.isCoverSquare.subset_right S.mapsTo_reflect_inter S.mapsTo_reflect_upper k w'] at hzw
  rw [ha ((S.bijective_subspaceHomologyMap_reflect_upper M k).1 hzw)]

/-- If the intersection of the two pieces carries the homology of the upper piece, it carries
the homology of the lower piece. -/
theorem surjective_incl_inter_lower (k : ℕ)
    (ha : Function.Surjective (subspaceHomologyIncl M S.isCoverSquare.subset_left k)) :
    Function.Surjective (subspaceHomologyIncl M S.isCoverSquare.subset_right k) := by
  intro v
  obtain ⟨u, rfl⟩ := (S.bijective_subspaceHomologyMap_reflect_upper M k).2 v
  obtain ⟨z, rfl⟩ := ha u
  exact ⟨_, (subspaceHomologyMap_incl M (S.reflect : C(U, U)) S.isCoverSquare.subset_left
    S.isCoverSquare.subset_right S.mapsTo_reflect_inter S.mapsTo_reflect_upper k z).symm⟩

/-- **The upper piece carries the first homology.**  If the intersection of the two pieces is
path connected and its first homology maps bijectively to that of the upper piece, then the
first homology of the upper piece maps bijectively to that of the whole space. -/
theorem bijective_incl_upper [PathConnectedSpace ↥(S.upper ∩ S.lower)]
    (ha : Function.Bijective (subspaceHomologyIncl M S.isCoverSquare.subset_left 1)) :
    Function.Bijective (subspaceHomologyIncl M S.isCoverSquare.left_subset 1) := by
  have h := S.isCoverSquare
  have hb₁ := S.injective_incl_inter_lower M 1 ha.1
  have hb₂ := S.surjective_incl_inter_lower M 1 ha.2
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    obtain ⟨z, hz, hz'⟩ := (h.incl_eq_incl_iff M 1 u 0).1 (hu.trans (map_zero _).symm)
    have hz0 : z = 0 := hb₁ (hz'.trans (map_zero _).symm)
    rw [← hz, hz0, map_zero]
  · intro x
    obtain ⟨u, v, rfl⟩ := (h.bd_eq_zero_iff M 0 x).1 (h.bd_zero_eq_zero M x)
    obtain ⟨z, rfl⟩ := hb₂ v
    refine ⟨u - subspaceHomologyIncl M h.subset_left 1 z, ?_⟩
    rw [map_sub, subspaceHomologyIncl_incl, subspaceHomologyIncl_incl]

/-- **Vanishing in the next degree.**  If the homology of the intersection of the two pieces in
degree `k` injects into that of the upper piece, and the upper piece has no homology in degree
`k + 1`, then the whole space has no homology in degree `k + 1`. -/
theorem subsingleton_subspaceHomology_univ_succ (k : ℕ)
    (ha : Function.Injective (subspaceHomologyIncl M S.isCoverSquare.subset_left k))
    [Subsingleton (subspaceHomology M S.upper (k + 1))] :
    Subsingleton (subspaceHomology M (univ : Set U) (k + 1)) := by
  have h := S.isCoverSquare
  have := S.subsingleton_subspaceHomology_lower M (k + 1)
  refine ⟨fun x y => ?_⟩
  have key : ∀ x : subspaceHomology M (univ : Set U) (k + 1), x = 0 := by
    intro x
    have h0 : h.bd M k x = 0 := ha ((h.incl_left_bd M k x).trans (map_zero _).symm)
    obtain ⟨u, v, rfl⟩ := (h.bd_eq_zero_iff M k x).1 h0
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, sub_zero]
  rw [key x, key y]

end Coefficients

section Integral

/-- The homology of the middle maps bijectively to that of the intersection of the pieces. -/
theorem bijective_homology_inclHomotopyEquiv {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (k : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
      (TopCat.ofHom S.inclHomotopyEquiv.toFun)).hom :=
  (singularHomologyLinearEquivOfHomotopyEquiv M k S.inclHomotopyEquiv).bijective

/-- The map induced on homology by the inclusion of the middle into the upper piece factors
through the intersection of the two pieces. -/
theorem homology_inclUpper_apply {R : Type} [CommRing R] (M : ModuleCat.{0} R) (k : ℕ)
    (y : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).obj (TopCat.of Y)) :
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom S.inclUpper)).hom y =
      subspaceHomologyIncl M S.isCoverSquare.subset_left k
        ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
          (TopCat.ofHom S.inclHomotopyEquiv.toFun)).hom y) := by
  have e : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom S.inclUpper) =
      ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
          (TopCat.ofHom S.inclHomotopyEquiv.toFun) ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
          (subspaceInclusion S.isCoverSquare.subset_left) := by
    rw [← Functor.map_comp]
    rfl
  rw [e, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

/-- The map induced on homology by the inclusion of the middle factors through the upper
piece. -/
theorem homology_incl_apply {R : Type} [CommRing R] (M : ModuleCat.{0} R) (k : ℕ)
    (y : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).obj (TopCat.of Y)) :
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom S.incl)).hom y =
      (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S.upper, U)))).hom
          ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
            (TopCat.ofHom S.inclUpper)).hom y) := by
  have e : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom S.incl) =
      ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (TopCat.ofHom S.inclUpper) ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S.upper, U))) := by
    rw [← Functor.map_comp]
    rfl
  rw [e, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The inclusion of the upper piece, on homology, in terms of the homology of the subspace
`Set.univ`. -/
theorem univHomologyEquiv_incl_upper {R : Type} [CommRing R] (M : ModuleCat.{0} R) (k : ℕ)
    (u : subspaceHomology M S.upper k) :
    univHomologyEquiv M k (subspaceHomologyIncl M S.isCoverSquare.left_subset k u) =
      (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S.upper, U)))).hom u := by
  have e : (subspaceInclusion S.isCoverSquare.left_subset : TopCat.of ↥S.upper ⟶ _) ≫
      (TopCat.isoOfHomeo (Homeomorph.Set.univ U)).hom =
      TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S.upper, U)) := rfl
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map φ) u) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  exact h1

variable (hY : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y) ≃+ ℤ))
  (hup : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥S.upper) ≃+ ℤ))
  (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom S.inclUpper)).hom)

include hY hup hsurj

/-- The first integral homology of the middle maps bijectively to that of the upper piece, when
both are infinite cyclic and the map is surjective. -/
theorem bijective_homology_inclUpper :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom S.inclUpper)).hom := by
  obtain ⟨e⟩ := hY
  obtain ⟨e'⟩ := hup
  exact ⟨injective_of_surjective_of_addEquiv_int e e'
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom S.inclUpper)).hom.toAddMonoidHom hsurj, hsurj⟩

/-- The first integral homology of the intersection of the two pieces maps bijectively to that
of the upper piece. -/
theorem bijective_incl_inter_upper :
    Function.Bijective (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) S.isCoverSquare.subset_left 1) := by
  have h1 := S.bijective_homology_inclUpper hY hup hsurj
  have h2 := S.bijective_homology_inclHomotopyEquiv (ModuleCat.of ℤ ℤ) 1
  have h3 : (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) S.isCoverSquare.subset_left 1 :
      subspaceHomology (ModuleCat.of ℤ ℤ) (S.upper ∩ S.lower) 1 →
        subspaceHomology (ModuleCat.of ℤ ℤ) S.upper 1) ∘
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom S.inclHomotopyEquiv.toFun)).hom =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom S.inclUpper)).hom :=
    funext fun y => (S.homology_inclUpper_apply (ModuleCat.of ℤ ℤ) 1 y).symm
  exact (Function.Bijective.of_comp_iff _ h2).1 (h3 ▸ h1)

variable [PathConnectedSpace Y]

/-- **The upper piece carries the first homology of a symmetric splitting.**  Suppose that the
first integral homology groups of the middle `Y` and of the upper piece are infinite cyclic and
that the first maps onto the second.  Then the first integral homology of the upper piece maps
bijectively to that of the whole space. -/
theorem bijective_homology_upper :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S.upper, U)))).hom := by
  have : PathConnectedSpace ↥(S.upper ∩ S.lower) :=
    isPathConnected_iff_pathConnectedSpace.1 S.isPathConnected_inter
  have h1 := S.bijective_incl_upper (ModuleCat.of ℤ ℤ) (S.bijective_incl_inter_upper hY hup hsurj)
  have h2 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S.upper, U)))).hom =
      (univHomologyEquiv (ModuleCat.of ℤ ℤ) 1 :
        subspaceHomology (ModuleCat.of ℤ ℤ) (univ : Set U) 1 → _) ∘
      subspaceHomologyIncl (ModuleCat.of ℤ ℤ) S.isCoverSquare.left_subset 1 :=
    funext fun u => (S.univHomologyEquiv_incl_upper (ModuleCat.of ℤ ℤ) 1 u).symm
  rw [h2]
  exact (univHomologyEquiv (ModuleCat.of ℤ ℤ) 1).bijective.comp h1

/-- **The first homology of a symmetric splitting is infinite cyclic**, when the first integral
homology groups of the middle and of the upper piece are infinite cyclic and the first maps onto
the second. -/
theorem nonempty_homology_addEquiv_int :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U) ≃+ ℤ) := by
  have h := S.bijective_homology_upper hY hup hsurj
  obtain ⟨e'⟩ := hup
  exact ⟨(AddEquiv.ofBijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥S.upper, U)))).hom.toAddMonoidHom h).symm.trans e'⟩

/-- **The middle carries the first homology of a symmetric splitting**: the inclusion of `Y`
induces a bijection on first integral homology, when the first integral homology groups of `Y`
and of the upper piece are infinite cyclic and the first maps onto the second. -/
theorem bijective_homology_incl :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom S.incl)).hom := by
  have h1 := S.bijective_homology_upper hY hup hsurj
  have h2 := S.bijective_homology_inclUpper hY hup hsurj
  have h3 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom S.incl)).hom =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S.upper, U)))).hom ∘
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom S.inclUpper)).hom :=
    funext fun y => S.homology_incl_apply (ModuleCat.of ℤ ℤ) 1 y
  rw [h3]
  exact h1.comp h2

omit [PathConnectedSpace Y] in
/-- **The second homology of a symmetric splitting vanishes** when that of the upper piece does,
the first integral homology groups of the middle and of the upper piece are infinite cyclic and
the first maps onto the second. -/
theorem subsingleton_homology_two
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥S.upper))] :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U)) := by
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) S.upper (1 + 1)) := ‹_›
  have := S.subsingleton_subspaceHomology_univ_succ (ModuleCat.of ℤ ℤ) 1
    (S.bijective_incl_inter_upper hY hup hsurj).1
  exact (univHomologyEquiv (ModuleCat.of ℤ ℤ) 2).symm.toEquiv.subsingleton

omit [PathConnectedSpace Y] in
/-- **The rational homology of a symmetric splitting vanishes above degree one** when the
integral homology of the upper piece and the rational homology of the middle vanish above degree
one, the first integral homology groups of the middle and of the upper piece are infinite cyclic
and the first maps onto the second. -/
theorem subsingleton_homology_rat
    (hup₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥S.upper)))
    (hY₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)))
    (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of U)) := by
  rcases hk.eq_or_lt with rfl | hk'
  · have := hup₂ 2 le_rfl
    have := S.subsingleton_homology_two hY hup hsurj
    exact subsingleton_homology_rat_of_int U 2
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    have := hup₂ (m + 1) (by omega)
    have h1 : Subsingleton (subspaceHomology (ModuleCat.of ℚ ℚ) S.upper (m + 1)) :=
      subsingleton_homology_rat_of_int ↥S.upper (m + 1)
    have h2 := S.subsingleton_subspaceHomology_lower (ModuleCat.of ℚ ℚ) (m + 1)
    have := hY₂ m hm
    have h3 : Subsingleton (subspaceHomology (ModuleCat.of ℚ ℚ) (S.upper ∩ S.lower) m) :=
      (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℚ ℚ) m
        S.inclHomotopyEquiv).symm.toEquiv.subsingleton
    have := S.isCoverSquare.subsingleton_succ (ModuleCat.of ℚ ℚ) m
    exact (univHomologyEquiv (ModuleCat.of ℚ ℚ) (m + 1)).symm.toEquiv.subsingleton

end Integral

end SymmetricSplitting
