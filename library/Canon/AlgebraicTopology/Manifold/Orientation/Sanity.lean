/-
Tests for `TopCat.localHomologyRestrict`.
-/
import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.LocalChart

/-!
# Tests for the restriction homomorphism `ρ_K`

* The restriction along `K ⊆ K` is the identity and restrictions compose, so the groups
  `H_n(X, X − K)` form a functor of `K` in the direction that reverses inclusions.
* The restriction is the map on homology of the chain map `C_*(X)/C_*(X − L) → C_*(X)/C_*(X − K)`
  induced by the identity of `C_*(X)`.
* The image in `H_n(X, X − L)` of a class of `H_n(X)` restricts to its image in `H_n(X, X − K)`.
* At `K = ∅` the target `H_n(X, X)` vanishes, so every class restricts to `0` there.
* Values in Euclidean `n`-space: the local homology at a point and the homology along an open
  ball are free of rank one in degree `n`; the restriction from a ball to each of its points,
  and to a smaller concentric ball, is an isomorphism; the restriction from a ball to the empty
  set is not injective.  They are read off the homology of all singular chains, with which the
  restriction is compared by `restrict_comp_pairIso`.
-/

namespace TopCat.localHomologyRestrict.Sanity

open CategoryTheory Limits TopCat

/-! ### Functoriality -/

section Functoriality

universe u

variable (R : Type u) [CommRing R]

/-- The restriction along `K ⊆ K` is the identity of `H_n(X, X − K)`. -/
theorem restrict_refl (X : TopCat.{u}) (K : Set X) (n : ℤ) :
    localHomologyRestrict R X (subset_refl K) n =
      𝟙 ((relativeSingularHomologyFunctor R n).obj (pair X Kᶜ)) := by
  rw [localHomologyRestrict]
  exact (congrArg _ (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl))).trans
    ((relativeSingularHomologyFunctor R n).map_id _)

/-- Restrictions compose: for `K ⊆ L ⊆ N`, restricting from `N` to `L` and then to `K` is the
restriction from `N` to `K`. -/
theorem restrict_comp (X : TopCat.{u}) {K L N : Set X} (hKL : K ⊆ L) (hLN : L ⊆ N) (n : ℤ) :
    localHomologyRestrict R X hLN n ≫ localHomologyRestrict R X hKL n =
      localHomologyRestrict R X (hKL.trans hLN) n := by
  rw [localHomologyRestrict, localHomologyRestrict, localHomologyRestrict, ← Functor.map_comp]
  exact congrArg _ (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl))

/-- The restriction is induced on homology by the chain map
`C_*(X)/C_*(X − L) → C_*(X)/C_*(X − K)` that the identity of `C_*(X)` gives. -/
theorem restrict_eq_homologyMap (X : TopCat.{u}) {K L : Set X} (h : K ⊆ L) (n : ℤ) :
    localHomologyRestrict R X h n =
      HomologicalComplex.homologyMap
        (relativeChainsRestrict R X (Set.compl_subset_compl.2 h)) n := by
  have key : (coker _).map ((normalizedSingularChainFunctor R).mapArrow.map
      (pairRestrict X (Set.compl_subset_compl.2 h))) =
      relativeChainsRestrict R X (Set.compl_subset_compl.2 h) := by
    refine coequalizer.hom_ext ?_
    simp only [coequalizer_as_cokernel, coker, relativeChainsRestrict, cokernel.map,
      cokernel.π_desc]
    refine Eq.trans ?_ (cokernel.π_desc (inclusionChains R X Lᶜ) _ _).symm
    exact congrArg (· ≫ cokernel.π (inclusionChains R X Kᶜ))
      ((normalizedSingularChainFunctor R).map_id X)
  exact congrArg (fun φ => HomologicalComplex.homologyMap φ n) key

/-- Restriction of the class of an absolute cycle: the image in `H_n(X, X − L)` of a class of
`H_n(X)` restricts to the image of the same class in `H_n(X, X − K)`. In particular the classes
that a homology class of `X` induces along the subsets of `X` are compatible under restriction,
which is how a fundamental class gives its local orientations. -/
theorem homologyMap_π_comp_restrict (X : TopCat.{u}) {K L : Set X} (h : K ⊆ L) (n : ℤ) :
    HomologicalComplex.homologyMap (cokernel.π (inclusionChains R X Lᶜ)) n ≫
        localHomologyRestrict R X h n =
      HomologicalComplex.homologyMap (cokernel.π (inclusionChains R X Kᶜ)) n := by
  rw [restrict_eq_homologyMap]
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  refine congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_
  rw [relativeChainsRestrict, cokernel.map, cokernel.π_desc, Category.id_comp]

/-- `H_n(X, X − ∅) = H_n(X, X)` vanishes. -/
theorem isZero_localHomology_empty (X : TopCat.{u}) (n : ℤ) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair X ∅ᶜ)) := by
  have h : inclusionChains R X (∅ : Set X)ᶜ = ((normalizedSingularChainFunctor R).mapIso
      (isoOfHomeo ((Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ X)))).hom :=
    congrArg (normalizedSingularChainFunctor R).map (TopCat.ext fun _ => rfl)
  have hC : IsZero (cokernel (inclusionChains R X (∅ : Set X)ᶜ)) := by
    rw [h]; exact isZero_cokernel_of_epi _
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    ((HomologicalComplex.eval _ _ n).map_isZero hC)

/-- Every class restricts to `0` on the empty set. -/
theorem restrict_empty (X : TopCat.{u}) (L : Set X) (n : ℤ) :
    localHomologyRestrict R X (Set.empty_subset L) n = 0 :=
  (isZero_localHomology_empty R X n).eq_of_tgt _ _

end Functoriality

/-! ### Values in Euclidean space -/

section Euclidean

open Metric Set AlgebraicTopology

variable (R : Type) [CommRing R]

/-- The restriction of local homology is the restriction of the homology along subsets computed
from all singular chains, under the comparison of the two models of relative homology. -/
theorem restrict_comp_pairIso (X : TopCat.{0}) {K L : Set X} (h : K ⊆ L) (n : ℕ) :
    localHomologyRestrict R X h n ≫ (relativeSingularHomologyPairIso R X Kᶜ n).hom =
      (relativeSingularHomologyPairIso R X Lᶜ n).hom ≫ homologyAlong.restrict R h n :=
  relativeSingularHomologyPairIso_hom_naturality R X (compl_subset_compl.2 h) n

/-- **Ball to point.** In Euclidean `n`-space the restriction `H_i(ℝⁿ | B) → H_i(ℝⁿ | x)` from
an open ball `B` to any of its points is an isomorphism. -/
theorem isIso_restrict_ball_singleton (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c r) (i : ℕ) :
    IsIso (localHomologyRestrict R (of (EuclideanSpace ℝ (Fin n)))
      (K := ({x} : Set (EuclideanSpace ℝ (Fin n))))
      (L := (ball c r : Set (EuclideanSpace ℝ (Fin n)))) (singleton_subset_iff.2 hx) i) := by
  have key : ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S = ball c r) (hy : x ∈ S),
      IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i) →
        IsIso (homologyAlong.restrict R (Y := EuclideanSpace ℝ (Fin n))
          (singleton_subset_iff.2 hx) i) := by
    rintro S rfl hy h
    exact h
  have hmem : x ∈ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm '' ball c r :=
    ⟨x, hx, rfl⟩
  have h1 : IsIso (homologyAlong.restrict R (Y := EuclideanSpace ℝ (Fin n))
      (singleton_subset_iff.2 hx) i) :=
    key _ (by simp) hmem
      (homologyAlong.isIso_restrict_singleton_of_mem_symm_image R
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (isCompact_closedBall c r)
        (subset_univ _) (convex_ball c r) ball_subset_closedBall hmem i)
  have h2 := restrict_comp_pairIso R (of (EuclideanSpace ℝ (Fin n)))
    (K := ({x} : Set (EuclideanSpace ℝ (Fin n))))
    (L := (ball c r : Set (EuclideanSpace ℝ (Fin n)))) (singleton_subset_iff.2 hx) i
  have h3 := (Iso.eq_comp_inv _).2 h2
  rw [h3]
  infer_instance

/-- **The value at a point.** The local homology of Euclidean `n`-space at a point is free of
rank one in degree `n`. -/
theorem nonempty_iso_localHomology_singleton (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Nonempty ((relativeSingularHomologyFunctor R n).obj (pair (of (EuclideanSpace ℝ (Fin n)))
      ({x} : Set (EuclideanSpace ℝ (Fin n)))ᶜ) ≅ ModuleCat.of R R) := by
  have h := nonempty_iso_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (x := x) (mem_univ x) rfl
  rwa [finrank_euclideanSpace_fin] at h

/-- The local homology of Euclidean `n`-space at a point vanishes in every degree `i ≠ n`. -/
theorem isZero_localHomology_singleton (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) {i : ℕ}
    (hi : i ≠ n) :
    IsZero ((relativeSingularHomologyFunctor R i).obj (pair (of (EuclideanSpace ℝ (Fin n)))
      ({x} : Set (EuclideanSpace ℝ (Fin n)))ᶜ)) :=
  isZero_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (x := x) (mem_univ x) rfl
    (by rwa [finrank_euclideanSpace_fin])

/-- **The value along a ball.** The homology of Euclidean `n`-space along an open ball of
positive radius is free of rank one in degree `n`: the restriction to the centre identifies it
with the local homology there. -/
theorem nonempty_iso_localHomology_ball (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    Nonempty ((relativeSingularHomologyFunctor R n).obj (pair (of (EuclideanSpace ℝ (Fin n)))
      (ball c r : Set (EuclideanSpace ℝ (Fin n)))ᶜ) ≅ ModuleCat.of R R) := by
  have := isIso_restrict_ball_singleton R n c r (mem_ball_self hr) n
  obtain ⟨e⟩ := nonempty_iso_localHomology_singleton R n c
  exact ⟨asIso (localHomologyRestrict R (of (EuclideanSpace ℝ (Fin n)))
    (K := ({c} : Set (EuclideanSpace ℝ (Fin n))))
    (L := (ball c r : Set (EuclideanSpace ℝ (Fin n))))
    (singleton_subset_iff.2 (mem_ball_self hr)) n) ≪≫ e⟩

/-- **Ball to smaller ball.** The restriction from an open ball of Euclidean space to a smaller
concentric ball of positive radius is an isomorphism: followed by the restriction to the
centre it is the restriction of the large ball to the centre. -/
theorem isIso_restrict_ball_ball (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) {r r' : ℝ}
    (hr' : 0 < r') (h : r' ≤ r) (i : ℕ) :
    IsIso (localHomologyRestrict R (of (EuclideanSpace ℝ (Fin n)))
      (K := (ball c r' : Set (EuclideanSpace ℝ (Fin n))))
      (L := (ball c r : Set (EuclideanSpace ℝ (Fin n)))) (ball_subset_ball h) i) := by
  have h1 := isIso_restrict_ball_singleton R n c r' (mem_ball_self hr') i
  have h2 := isIso_restrict_ball_singleton R n c r (mem_ball_self (hr'.trans_le h)) i
  have h3 := restrict_comp R (of (EuclideanSpace ℝ (Fin n)))
    (K := ({c} : Set (EuclideanSpace ℝ (Fin n))))
    (L := (ball c r' : Set (EuclideanSpace ℝ (Fin n))))
    (N := (ball c r : Set (EuclideanSpace ℝ (Fin n))))
    (singleton_subset_iff.2 (mem_ball_self hr')) (ball_subset_ball h) i
  rw [← h3] at h2
  exact IsIso.of_isIso_comp_right _ (localHomologyRestrict R (of (EuclideanSpace ℝ (Fin n)))
    (K := ({c} : Set (EuclideanSpace ℝ (Fin n))))
    (L := (ball c r' : Set (EuclideanSpace ℝ (Fin n))))
    (singleton_subset_iff.2 (mem_ball_self hr')) i)

/-- **A restriction that loses everything.** Over a nontrivial ring the restriction from a ball
of Euclidean `n`-space to the empty set is not injective in degree `n`: the source is free of
rank one and the target vanishes. -/
theorem not_injective_restrict_ball_empty [Nontrivial R] (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ¬ Function.Injective (localHomologyRestrict R (of (EuclideanSpace ℝ (Fin n)))
      (K := (∅ : Set (EuclideanSpace ℝ (Fin n))))
      (L := (ball c r : Set (EuclideanSpace ℝ (Fin n)))) (empty_subset _) n).hom := by
  intro hinj
  obtain ⟨e⟩ := nonempty_iso_localHomology_ball R n c hr
  have h0 := restrict_empty R (of (EuclideanSpace ℝ (Fin n)))
    (ball c r : Set (EuclideanSpace ℝ (Fin n))) n
  have h1 : e.inv.hom (1 : R) = e.inv.hom (0 : R) :=
    hinj (by rw [h0]; rfl)
  have h2 : ∀ a : R, e.hom.hom (e.inv.hom a) = a := fun a =>
    congrArg (fun f => f.hom a) e.inv_hom_id
  exact one_ne_zero ((h2 1).symm.trans ((congrArg e.hom.hom h1).trans (h2 0)))

end Euclidean

end TopCat.localHomologyRestrict.Sanity
