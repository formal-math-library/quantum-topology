import Canon.Lemmas.Checks.PointedMorita.OpenLifts
import Canon.Lemmas.Checks.PointedMorita.ShapeZero
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagGridAlgebras
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagGridInvertible
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Factorization algebras that are constructible for a flag are iterated bimodules

A factorization algebra on `ℝⁿ` that is constructible for the flag of the subspaces on which the
first `r` coordinates vanish, `r ≤ k`, is an algebra over the globular morphisms to the shape
`([1], …, [1], [0], …, [0])`, with `k` entries `[1]`.  So it is a composite algebra of this shape
whose faces are degenerate as those of a `k`-morphism.

## Main results

* `InfinityCat.IsPointedObjects.exists_isComposite_of_isFlagConstructible`
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat HigherCat FactorizationHomology
open ComparisonTheorems.TCPresentation Checks.PointedMorita

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {V C : SSet.{u}} {q : V ⟶ NFin.{u}}
  {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- Every morphism of elements is coCartesian. -/
theorem isCoCartesianEdge_elements {B : Type u} [Category.{0} B] (F : B ⥤ Type)
    (e : (nerve F.Elements) _⦋1⦌) : IsCoCartesianEdge (nerveMap (CategoryOfElements.π F)) e := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ f).2 fun Z g w hw => ?_
  have h : (ConcreteCategory.hom (F.map w)) Y.2 = Z.2 := by
    rw [← f.2, ← g.2]
    exact (congrArg (fun φ => (ConcreteCategory.hom φ) X.2) (F.map_comp f.1 w)).symm.trans
      (congrArg (fun φ => (ConcreteCategory.hom (F.map φ)) X.2) hw)
  exact ⟨⟨w, h⟩, ⟨rfl, Subtype.ext hw⟩, fun φ hφ => Subtype.ext hφ.1⟩

/-- An algebra over the globular morphisms to `K` is an algebra over the morphisms to `K`. -/
theorem isDeltaAlg_toGlobular {M : nerve (Globular.{u} K) ⟶ C}
    (hM : IsDeltaAlg (nerveMap (CategoryOfElements.π (globularMaps.{u} K))) p M) :
    IsDeltaAlg (NDelta.overProj K) p (nerveMap (toGlobular K) ≫ M) :=
  ⟨by rw [Category.assoc, hM.1]; rfl, fun _ _ hi => hM.2 _ (isCoCartesianEdge_elements _ _) hi⟩

/-- In a shape with all sides of length at most one, every algebra is the value at the identity of a
composite algebra, if there are good relative tensor products.  If the algebra is given on a
quotient of the category over the shape, so is the composite algebra. -/
theorem exists_isComposite_evalOne (hq : InfinityCat.IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (ht : IsCutPullback q p t) (hK : ∀ k, (K k).len ≤ 1) {D : SSet.{u}} {r : NDelta.over.{u} K ⟶ D}
    {M : D ⟶ C} (hM : IsDeltaAlg (NDelta.overProj K) p (r ≫ M)) :
    ∃ X : D ⟶ (deltaPower q n (1 : ℕ) : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) K (r ≫ X) ∧
        X ≫ evalOne q n = M ≫ t := by
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration ht
  obtain ⟨X, -, hX⟩ := exists_lift_of_rlp_mono hr (⊥ : D.Subcomplex).ι
    (Subcomplex.isInitialBot.to _) M (Subcomplex.isInitialBot.hom_ext _ _)
  have hp := isDeltaMonoidal_of_isPullback_cut ht hq
  refine ⟨X, ?_, ?_⟩
  · rw [← he]
    refine isComposite_of_le_one (isDeltaMonoidal_comp_of_rlp hr hp)
      (fun _ _ _ => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_comp hr hp
        fun D r h => hg D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, ht⟩ h)) hK ?_
    rwa [isDeltaAlg_comp_iff_of_rlp hr, Category.assoc, hX]
  · rw [← hX, Category.assoc, het]
    rfl

/-- The shape of a `k`-morphism has sides of length at most one. -/
theorem length_flagIndex_le (n k : ℕ) (d : Fin n) : (flagIndex n k d).len ≤ 1 := by
  rw [flagIndex]
  split_ifs
  exacts [le_rfl, Nat.zero_le 1]

/-- The intervals to which the flag grids in the cube are subordinate are not empty. -/
theorem lt_flagUpper (n k : ℕ) (d : Fin n) (j : Fin ((flagIndex n k d).len + 1)) :
    (j : ℝ) - 1 < flagUpper n k d j := by
  rw [flagUpper]
  split_ifs with hd
  · linarith
  · have : (flagIndex n k d).len = 0 := congrArg SimplexCategory.len (if_neg hd)
    have hj : (j : ℕ) = 0 := by omega
    rw [hj]
    norm_num

theorem monotone_flagUpper (n k : ℕ) (d : Fin n) : Monotone (flagUpper n k d) := fun i j h => by
  rw [flagUpper, flagUpper]
  split_ifs
  exacts [Nat.cast_le.2 h, le_rfl]

end FactorizationHomology

namespace InfinityCat

variable {n k : ℕ} {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- **Factorization algebras that are constructible for a flag are iterated pointed bimodules.** The
pointings of their values are the values at the inclusions of the empty family. -/
theorem IsPointedObjects.exists_isComposite_of_isFlagConstructible (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q' r → HasGoodRelativeTensorProducts r)
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V}
    (hF : IsFlagConstructible k ⟨V, q, hq⟩ F) :
    ∃ (X : nerve (Globular.{u} (flagIndex n k)) ⟶ (deltaPower q' n (1 : ℕ) : SSet.{u}))
      (F' : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V'),
      DeltaAlg.IsComposite (deltaPower.proj q' n (1 : ℕ)) _ (nerveMap (toGlobular _) ≫ X) ∧
        IsOperadMap (OpenFam.proj _) q' F' ∧ F' ≫ U = F ∧ AreNaturallyEquivalentOver q'
          (nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n k ⥤ _) ≫ X ≫ evalOne q' n)
          (nerveMap FlagGrid.toFam ≫ F') := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  obtain ⟨F', hF', e, -⟩ := h.exists_isOperadMap_lift hq hF.1.1
  have ht : IsCutPullback q' _ _ := IsPullback.of_hasPullback q' (NDelta.cut n)
  obtain ⟨M, hM, hE⟩ := FlagGrid.exists_isDeltaAlg (lt_flagUpper n k)
    (fun _ _ _ h => sub_le_sub_right (Nat.cast_le.2 h) 1) (monotone_flagUpper n k)
    h.1.isCoCartesianFibration ht hF' fun g g' f ⟨h₁, hf⟩ => by
      refine h.isInvertibleEdge_of_app hq ?_
      have h₃ := (FlagGrid.isInvertibleEdge_toFam hF f h₁ hf).nonempty_invStruct
      rwa [← e] at h₃
  obtain ⟨X, hX, hXM⟩ := exists_isComposite_evalOne h.1 hg ht (length_flagIndex_le n k)
    (isDeltaAlg_toGlobular hM)
  exact ⟨X, F', hX, hF', e, hXM ▸ hE⟩

end InfinityCat
