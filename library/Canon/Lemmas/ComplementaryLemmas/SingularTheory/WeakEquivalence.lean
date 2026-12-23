import Canon.Lemmas.ComplementaryLemmas.SingularTheory.SimplexRetract
import Canon.Lemmas.ComplementaryLemmas.SingularTheory.SimplicialMaps
import Canon.Lemmas.EilenbergMacLane.Faces
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Weak homotopy equivalences induce isomorphisms in singular cohomology

Let `f : X → Y` be a weak homotopy equivalence. The space of points of `X` with a path that ends at
their image is homotopy equivalent to `X`, and the start of the path is a map to `Y` whose map of
singular complexes lifts against the boundaries of simplices. So this map is a weak homotopy
equivalence of simplicial sets, and `f` induces isomorphisms in singular cohomology.

## Main result

* `ComplementaryLemmas.SingularTheory.bijective_map_of_isWeakHomotopyEquiv`
-/

universe u v w

open CategoryTheory Simplicial Opposite AlgebraicTopology DeltaGeneratedQuillen unitInterval
open stdSimplex (faceInclusion exists_common_face exists_glue_faces)
open SingularKan (map_succAbove_apply_self map_faceProj)

namespace ComplementaryLemmas.SingularTheory

/-- The boundary of the standard simplex. -/
abbrev bdry (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) := {x | ∃ a, x.1 a = 0}

section Faces

variable {Z : Type u} [TopologicalSpace Z] {n : ℕ}

/-- The singular simplices on the faces of a boundary. -/
noncomputable def faceMap (s : (∂Δ[n + 1] : SSet.{u}) ⟶ sing Z) (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), Z) :=
  (TopCat.of Z).toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (SSet.boundary.ι i ≫ s))

/-- They agree where two faces meet. -/
theorem faceMap_eq (s : (∂Δ[n + 1] : SSet.{u}) ⟶ sing Z) {i j : Fin (n + 2)}
    {y y' : stdSimplex ℝ (Fin (n + 1))}
    (h : stdSimplex.map i.succAbove y = stdSimplex.map j.succAbove y') :
    faceMap s i y = faceMap s j y' := by
  by_cases hij : i = j
  · subst hij
    exact congrArg _ (stdSimplex.map_injective_of_injective Fin.succAbove_right_injective h)
  cases n with
  | zero => exact absurd (stdSimplex.eq_of_map_succAbove_eq_zero h) hij
  | succ m =>
    obtain ⟨a, b, z, e, rfl, rfl⟩ := exists_common_face hij h
    have he : SimplexCategory.δ a ≫ SimplexCategory.δ i =
        SimplexCategory.δ b ≫ SimplexCategory.δ j :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e)
    have hδ : (SSet.stdSimplex.δ a ≫ SSet.boundary.ι i : (Δ[m] : SSet.{u}) ⟶ _) =
        SSet.stdSimplex.δ b ≫ SSet.boundary.ι j := by
      rw [← cancel_mono (SSet.Subcomplex.ι _), Category.assoc, Category.assoc, SSet.boundary.ι_ι,
        SSet.boundary.ι_ι]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        ((congrArg SSet.stdSimplex.map he).trans (SSet.stdSimplex.map_comp _ _))
    have hs := congrArg (fun g => SSet.yonedaEquiv (g ≫ s)) hδ
    simp only [Category.assoc, InfinityCat.yonedaEquiv_δ_comp] at hs
    exact congrArg (fun t => (TopCat.of Z).toSSetObjEquiv (op ⦋m⦌) t z) hs

end Faces

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- A simplex of `Y` with a given lift of its boundary has a lift with this boundary. -/
theorem exists_lift_simplex (hf : f.IsWeakHomotopyEquiv) {n : ℕ} (g : C(bdry n, EndPaths f))
    (b : C(stdSimplex ℝ (Fin (n + 1)), Y)) (hb : ∀ x, endPathsStart f (g x) = b x) :
    ∃ L : C(stdSimplex ℝ (Fin (n + 1)), EndPaths f),
      (∀ x : bdry n, L x = g x) ∧ (endPathsStart f).comp L = b := by
  obtain ⟨c, Γ, hc, h₀, h₁, hΓ⟩ := liftsUpToHomotopy_simplex hf
    (⟨fun x => (g x).1.1, by fun_prop⟩ : C(bdry n, X)) b ⟨fun q => (g q.1).1.2 (σ q.2), by fun_prop⟩
    (fun x => by
      change (g x).1.2 (σ 0) = f (g x).1.1
      rw [symm_zero]
      exact (g x).2)
    fun x => by
      change (g x).1.2 (σ 1) = b x
      rw [symm_one]
      exact hb x
  let G : C(stdSimplex ℝ (Fin (n + 1)) × I, Y) := ⟨fun q => Γ (q.1, σ q.2), by fun_prop⟩
  have hG (x) : G.curry x 1 = f (c x) := by
    change Γ (x, σ 1) = f (c x)
    rw [symm_one, h₀]
  refine ⟨⟨fun x => ⟨(c x, G.curry x), hG x⟩,
    (c.continuous.prodMk G.curry.continuous).subtype_mk hG⟩, fun x => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (hc x) (ContinuousMap.ext fun t => ?_))
    change Γ (x, σ t) = (g x).1.2 t
    rw [hΓ]
    change (g x).1.2 (σ (σ t)) = (g x).1.2 t
    rw [symm_symm]
  · ext x
    change Γ (x, σ 0) = b x
    rw [symm_zero, h₁]

/-- The start of the paths that end in the image of a weak homotopy equivalence lifts against the
boundaries of simplices. -/
theorem hasLiftingProperty_endPathsStart (hf : f.IsWeakHomotopyEquiv) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (TopCat.toSSet.map (TopCat.ofHom (endPathsStart f))) := by
  refine ⟨fun {a b} sq => ?_⟩
  let b' : C(stdSimplex ℝ (Fin (n + 1)), Y) :=
    (TopCat.of Y).toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv b)
  suffices h : ∃ L : C(stdSimplex ℝ (Fin (n + 1)), EndPaths f), (endPathsStart f).comp L = b' ∧
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm
        (((TopCat.of (EndPaths f)).toSSetObjEquiv (op ⦋n⦌)).symm L) = a by
    obtain ⟨L, hL, ha⟩ := h
    refine ⟨⟨⟨_, ha, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ((TopCat.of Y).toSSetObjEquiv (op ⦋n⦌)).injective hL
  cases n with
  | zero =>
    have : IsEmpty (bdry 0) := ⟨by
      rintro ⟨x, i, hi⟩
      have h := x.2.2
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      rw [Fin.sum_univ_one, hi] at h
      exact zero_ne_one h⟩
    obtain ⟨L, -, hL⟩ := exists_lift_simplex hf ⟨isEmptyElim, continuous_of_const isEmptyElim⟩ b'
      isEmptyElim
    exact ⟨L, hL, SSet.boundary.hom_ext₀⟩
  | succ n =>
    obtain ⟨g, hg⟩ := exists_glue_faces (faceMap a) fun i j y y' h => faceMap_eq a h
    have hb (i) (y) : endPathsStart f (faceMap a i y) = b' (faceInclusion i y) := by
      have h := congrArg (fun t => SSet.yonedaEquiv (SSet.boundary.ι i ≫ t)) sq.w
      simp only [SSet.boundary.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp] at h
      rw [← Category.assoc, SSet.yonedaEquiv_comp] at h
      exact congrArg (fun t => (TopCat.of Y).toSSetObjEquiv (op ⦋n⦌) t y) h
    obtain ⟨L, hL, hL'⟩ := exists_lift_simplex hf g b' fun ⟨x, i, hi⟩ => by
      obtain ⟨y, rfl⟩ : ∃ y, faceInclusion i y = x := ⟨_, map_faceProj i x hi⟩
      exact (congrArg (endPathsStart f) (hg i y)).trans (hb i y)
    refine ⟨L, hL', (InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun i => ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ((TopCat.of (EndPaths f)).toSSetObjEquiv (op ⦋n⦌)).injective (ContinuousMap.ext fun y =>
      (hL ⟨faceInclusion i y, i, map_succAbove_apply_self i y⟩).trans (hg i y))

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The points of `X` with a constant path are a deformation retract of the points with a path that
ends at their image. -/
def endPathsEquiv (f : C(X, Y)) : ContinuousMap.HomotopyEquiv X (EndPaths f) where
  toFun := ⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)).subtype_mk _⟩
  invFun := ⟨fun p => p.1.1, by fun_prop⟩
  left_inv := .refl _
  right_inv :=
    let G : C((I × EndPaths f) × I, Y) := ⟨fun q => q.1.2.1.2 (max q.2 (σ q.1.1)), by fun_prop⟩
    have hG (q : I × EndPaths f) : G.curry q 1 = f q.2.1.1 := by
      change q.2.1.2 (max 1 (σ q.1)) = f q.2.1.1
      rw [max_eq_left le_one']
      exact q.2.2
    ⟨{  toFun := fun q => ⟨(q.2.1.1, G.curry q), hG q⟩
        continuous_toFun := ((by fun_prop : Continuous fun q : I × EndPaths f => q.2.1.1).prodMk
          G.curry.continuous).subtype_mk hG
        map_zero_left := fun p => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => by
          change p.1.2 (max t (σ 0)) = f p.1.1
          rw [symm_zero, max_eq_right le_one']
          exact p.2))
        map_one_left := fun p => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => by
          change p.1.2 (max t (σ 1)) = p.1.2 t
          rw [symm_one, max_eq_left nonneg'])) }⟩

/-- A weak homotopy equivalence induces isomorphisms in singular cohomology. -/
theorem bijective_map_of_isWeakHomotopyEquiv (hf : f.IsWeakHomotopyEquiv) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R A n f) := by
  have hp : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (endPathsStart f))) := by
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_endPathsStart hf n
  have h : singularCohomologyB.map R A n f =
      (singularCohomologyB.map R A n (endPathsEquiv f).toFun).comp
        (singularCohomologyB.map R A n (endPathsStart f)) :=
    singularCohomologyB.map_comp R A n (endPathsStart f) (endPathsEquiv f).toFun
  rw [h]
  exact (singularCohomologyB.equivOfHomotopyEquiv R A n (endPathsEquiv f)).bijective.comp
    (bijective_map_of_isWeakEquivalence R A hp n)

end ComplementaryLemmas.SingularTheory
