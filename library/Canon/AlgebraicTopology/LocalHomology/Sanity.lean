import Canon.AlgebraicTopology.LocalHomology
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.LocalPair
import Canon.Lemmas.SingularHomology.LocalHomologyFree

/-!
# Tests for local homology

The local homology `H_n(X ‖ A; G)` vanishes at the empty subset and in negative degrees, is the
singular homology of `X` at the whole space (so it is `G` in degree `0` and zero in the other
degrees for a point), satisfies excision for a subset whose interior contains the closure of
`A`, is for integer coefficients the relative homology `H_n(X, X − A; ℤ)` of the library, and
for `ℝⁿ` at the origin it is zero outside degree `n` and `ℤ` in degree `n`.
-/

namespace AlgebraicTopology.LocalHomologySanity

open CategoryTheory Limits Metric

universe u v

variable (G : Type v) [AddCommGroup G] (X : Type u) [TopologicalSpace X]

/-- At the empty subset the complement is the whole space, and the local homology vanishes in
every degree. -/
theorem localHomology_empty (n : ℤ) : IsZero (localHomology G X ∅ n) := by
  match n with
  | Int.ofNat k =>
    let e : ↥(∅ : Set X)ᶜ ≃ₜ X :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, id⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : IsIso (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(∅ : Set X)ᶜ, X))) :=
      inferInstanceAs (IsIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of X) e).hom)
    exact isZero_homology_cokernel_map_of_isIso _ _ k
  | Int.negSucc _ => exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)

/-- In negative degrees the local homology vanishes. -/
theorem localHomology_neg (A : Set X) {n : ℤ} (hn : n < 0) : IsZero (localHomology G X A n) := by
  match n, hn with
  | Int.negSucc _, _ => exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)

/-- At the whole space the complement is empty, and the local homology is the singular homology
of `X` with coefficients in `G`. -/
theorem localHomology_univ (k : ℕ) :
    Nonempty (localHomology G X Set.univ k ≅
      ((singularHomologyFunctor (ModuleCat.{max u v} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} G))).obj (TopCat.of X)) :=
  have : IsEmpty (TopCat.of ↥(Set.univ : Set X)ᶜ) := ⟨fun x => x.2 trivial⟩
  ⟨homologyCokernelIsoOfIsEmpty _ _ k⟩

/-- For a path-connected space, the local homology at the whole space in degree `0` is the
coefficient group. -/
theorem localHomology_univ_zero [PathConnectedSpace X] :
    Nonempty (localHomology G X Set.univ 0 ≃ₗ[ℤ] G) :=
  have : IsEmpty (TopCat.of ↥(Set.univ : Set X)ᶜ) := ⟨fun x => x.2 trivial⟩
  ⟨(homologyCokernelZeroLinearEquivOfIsEmpty (ModuleCat.of ℤ (ULift.{u} G)) _).trans
    ULift.moduleEquiv⟩

/-- For a contractible space, the local homology at the whole space vanishes in positive
degrees. -/
theorem localHomology_univ_pos [ContractibleSpace X] {k : ℕ} (hk : k ≠ 0) :
    IsZero (localHomology G X Set.univ k) := by
  obtain ⟨e⟩ := localHomology_univ G X k
  exact (isZero_singularHomologyFunctor_of_contractibleSpace _ hk X).of_iso e

/-- The local homology of a point at itself with integer coefficients: `ℤ` in degree `0`, and
zero in degree `1`. -/
theorem localHomology_point :
    Nonempty (localHomology ℤ PUnit Set.univ 0 ≃ₗ[ℤ] ℤ) ∧
      IsZero (localHomology ℤ PUnit Set.univ 1) :=
  ⟨localHomology_univ_zero ℤ PUnit, localHomology_univ_pos ℤ PUnit one_ne_zero⟩

/-- **Excision.** The local homology at `A` is determined by any subset `U` of `X` whose
interior contains the closure of `A`: it is the local homology of the subspace `U` at `A`. -/
theorem localHomology_excision (A U : Set X) (h : closure A ⊆ interior U) (n : ℤ) :
    Nonempty (localHomology G U (Subtype.val ⁻¹' A) n ≅ localHomology G X A n) := by
  match n with
  | Int.ofNat k => exact nonempty_homology_cokernel_iso_of_closure_subset_interior _ A U h k
  | Int.negSucc _ => exact ⟨Iso.refl _⟩

/-- With integer coefficients the local homology is the relative homology `H_k(X, X − A; ℤ)` of
the library, formed there for the pair of subsets `X − A ⊆ X` of `X`. -/
theorem localHomology_int_iso_relativeHomology (A : Set X) (k : ℕ) :
    Nonempty (localHomology ℤ X A k ≅
      relativeHomology ℤ Set.univ Aᶜ (Set.subset_univ _) k) := by
  let F := (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))
  let q : TopCat.of X ≅ TopCat.of ↥(Set.univ : Set X) :=
    TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of ↥(Set.univ : Set X))
      (Homeomorph.Set.univ X).symm
  refine ⟨(HomologicalComplex.homologyFunctor _ _ k).mapIso
    (cokernel.mapIso _ _ (Iso.refl _) (F.mapIso q) ?_)⟩
  rw [Iso.refl_hom, Category.id_comp]
  exact (F.map_comp _ _).symm

/-- The local homology of `ℝⁿ` at the origin with integer coefficients is the relative homology
of the open unit ball modulo the punctured open unit ball, by excision of the complement of the
open unit ball. The ball is presented as the image of the open cell of the inclusion `Ψ` of the
closed unit ball, which is injective and open on the open ball. -/
theorem exists_unitCell_iso (n k : ℕ) :
    ∃ (Ψ : C(closedBall (0 : Fin n → ℝ) 1, Fin n → ℝ))
      (_ : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ < 1 →
        ‖(y : Fin n → ℝ)‖ < 1 → Ψ x = Ψ y → x = y)
      (_ : ∀ U : Set (closedBall (0 : Fin n → ℝ) 1), IsOpen U →
        (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ '' U))
      (h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
        Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1}),
      Nonempty (localHomology ℤ (Fin n → ℝ) {0} k ≅ relativeHomology ℤ _ _ h' k) := by
  obtain ⟨e⟩ := localHomology_int_iso_relativeHomology (Fin n → ℝ) {0} k
  let Ψ : C(closedBall (0 : Fin n → ℝ) 1, Fin n → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} :=
    Set.image_mono fun x hx => hx.1
  have hA' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} =
      Set.univ \ (ball (0 : Fin n → ℝ) 1)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨trivial, fun h => h hx⟩
    · rintro ⟨-, hy⟩
      have hy' : y ∈ ball (0 : Fin n → ℝ) 1 := not_not.1 hy
      exact ⟨⟨y, ball_subset_closedBall hy'⟩, hy', rfl⟩
  have hB' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} =
      ({0} : Set (Fin n → ℝ))ᶜ \ (ball (0 : Fin n → ℝ) 1)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, fun h => h hx.1⟩
    · rintro ⟨hy0, hy⟩
      have hy' : y ∈ ball (0 : Fin n → ℝ) 1 := not_not.1 hy
      exact ⟨⟨y, ball_subset_closedBall hy'⟩, ⟨hy', hy0⟩, rfl⟩
  have hB : Set.MapsTo (ContinuousMap.id (Fin n → ℝ))
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) ({0} : Set (Fin n → ℝ))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  -- excision of the complement of the open unit ball
  have hexc := relativeHomology.isIso_map_excision' ℤ (Set.subset_univ ({0} : Set (Fin n → ℝ))ᶜ)
    h' hA' hB' isOpen_compl_singleton
    (by
      rw [isOpen_ball.isClosed_compl.closure_eq]
      rintro y ⟨hy, -⟩ hy0
      exact hy (by rw [Set.mem_singleton_iff.1 hy0]; exact mem_ball_self one_pos))
    (fun y hy => hy.1) (Set.mapsTo_univ _ _) hB k
  exact ⟨Ψ, fun x y _ _ h => Subtype.ext h,
    fun U hU hUb => isOpen_image_val_of_subset_ball U hU hUb, h',
    ⟨e ≪≫ (asIso (relativeHomology.map ℤ (ContinuousMap.id (Fin n → ℝ)) h'
      (Set.subset_univ ({0} : Set (Fin n → ℝ))ᶜ) (Set.mapsTo_univ _ _) hB k)).symm⟩⟩

/-- The local homology of `ℝⁿ` at the origin with integer coefficients vanishes in every degree
other than `n`, and does not vanish in degree `n`. -/
theorem isZero_localHomology_pi_origin_iff (n k : ℕ) :
    IsZero (localHomology ℤ (Fin n → ℝ) {0} k) ↔ k ≠ n := by
  obtain ⟨Ψ, hinj, hopen, h', ⟨e⟩⟩ := exists_unitCell_iso n k
  constructor
  · intro hz hkn
    subst hkn
    exact relativeHomology.not_isZero_cell_diff_zero ℤ Ψ hinj hopen h' (hz.of_iso e.symm)
  · intro hkn
    exact (relativeHomology.isZero_cell_diff_zero ℤ Ψ hinj hopen h' hkn).of_iso e

/-- The local homology of `ℝⁿ` at the origin in degree `n` with integer coefficients is free of
rank one: it is isomorphic to `ℤ`. -/
theorem nonempty_linearEquiv_localHomology_pi_origin (n : ℕ) :
    Nonempty (ℤ ≃ₗ[ℤ] localHomology ℤ (Fin n → ℝ) {0} n) := by
  obtain ⟨Ψ, hinj, hopen, h', ⟨e⟩⟩ := exists_unitCell_iso n n
  obtain ⟨c⟩ := relativeHomology.nonempty_linearEquiv_cell_diff_zero ℤ Ψ hinj hopen h'
  exact ⟨c.trans e.symm.toLinearEquiv⟩

end AlgebraicTopology.LocalHomologySanity
