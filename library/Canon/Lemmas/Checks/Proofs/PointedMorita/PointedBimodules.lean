import Canon.Lemmas.Checks.PointedMorita.Presentations
import Canon.Lemmas.Checks.Proofs.PointedMorita.CellAlgebras
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagAlgebras

/-!
# The k-morphisms of the pointed Morita category are pointed bimodules

The pointed Morita category of a symmetric monoidal `(∞, 1 + m)`-category `S` has as `k`-morphisms
the iterated bimodules between algebras in `S` with a pointing. A pointing of an iterated bimodule
is one of its value at the identity of the shape `([1], …, [1], [0], …, [0])`. For `k = n` this is
the underlying object of the bimodule; for `k < n` it is the empty tensor product, and the pointing
is no further datum.

## Main results

* `HigherCat.IsPointedMoritaGamma.exists_isComposite_isCellOf`
* `HigherCat.IsPointedMoritaGamma.exists_isComposite_of_pointing`
* `HigherCat.IsPointedMoritaGamma.exists_isComposite_of_lt`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat HigherCat FactorizationHomology
open ComparisonTheorems.TCPresentation StrongArrows Checks.PointedMorita

namespace InfinityCat

variable {n : ℕ} {K : Fin n → SimplexCategory} {V V' C : SSet.{u}} {q : V ⟶ NFin.{u}}
  {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- The identity of a shape, as an object of the opposite of the category over it. -/
def overIdVertex (K : Fin n → SimplexCategory) : (NDelta.over.{u} K) _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} K))))

/-- The identity of a shape is initial in the opposite of the category over it. -/
noncomputable def overIdInitial (K : Fin n → SimplexCategory) :
    IsInitial (op (Over.mk (𝟙 (DeltaN.of.{u} K)))) :=
  initialOpOfTerminal Over.mkIdTerminal

/-- A shape with a side of length zero has no cells. -/
theorem cut_app_pt_of_eq_zero {d : Fin n} (hd : K d = ⦋0⦌) :
    (NDelta.cut.{u} n).app _ (NDelta.pt K) = NFin.pt 0 :=
  ComposableArrows.ext₀ (congrArg FinPtd.of.{u} (Finset.prod_eq_zero
    (f := fun i => (K i).len) (Finset.mem_univ d) (congrArg SimplexCategory.len hd)))

/-- **A pointing of an iterated bimodule is one of its value at the identity of the shape**: if all
sides of a shape have length at most one, an algebra of this shape and a pointing `o` of its value
at the identity come from a composite algebra in the pointed objects, which is unique up to
equivalence. -/
theorem IsPointedObjects.exists_isComposite_of_pointing (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q' r → HasGoodRelativeTensorProducts r)
    (ht : IsCutPullback q p t) (hK : ∀ k, (K k).len ≤ 1) {A : NDelta.over.{u} K ⟶ C}
    (hA : IsDeltaAlg (NDelta.overProj K) p A) {o : V' _⦋0⦌}
    (ho : U.app _ o = (A ≫ t).app _ (overIdVertex K)) :
    ∃ X, DeltaAlg.IsComposite (deltaPower.proj q' n (1 : ℕ)) K X ∧
      (X ≫ evalOne q' n) ≫ U = A ≫ t ∧ (X ≫ evalOne q' n).app _ (overIdVertex K) = o ∧
        ∀ X' : NDelta.over.{u} K ⟶ V', X' ≫ U = A ≫ t → X'.app _ (overIdVertex K) = o →
          AreNaturallyEquivalentOver U (X ≫ evalOne q' n) X' := by
  have w : (A ≫ t) ≫ q = NDelta.overProj K ≫ NDelta.cut n := by
    rw [Category.assoc, ht.w, ← Category.assoc, hA.1]
  obtain ⟨B, hB, hBo, hB'⟩ := h.exists_lift_of_vertex (overIdInitial K) (A ≫ t) ho
  have ht' : IsCutPullback q' _ _ := IsPullback.of_hasPullback q' (NDelta.cut n)
  have w' : B ≫ q' = NDelta.overProj K ≫ NDelta.cut n := by
    rw [← h.2.1.1, ← Category.assoc, hB, w]
  have hA' : IsDeltaAlg (NDelta.overProj K) _ (ht'.lift _ _ w') :=
    ⟨ht'.lift_snd _ _ w', fun e he hi => IsCoCartesianEdge.of_isPullback ht' <| by
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (ht'.lift_fst _ _ w') _) e
      exact e₁ ▸ hB' e ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
        hq.isCoCartesianFibration ht _).2 (hA.2 e he hi))⟩
  obtain ⟨X, hX, hXA⟩ := exists_isComposite_evalOne h.1 hg ht' hK (r := 𝟙 _)
    ((Category.id_comp (ht'.lift _ _ w')).symm ▸ hA')
  rw [ht'.lift_fst] at hXA
  rw [Category.id_comp] at hX
  refine ⟨X, hX, by rw [hXA, hB], by rw [hXA]; exact hBo, fun X' hX' hXo => ?_⟩
  have := Operators.quasicategory_total ⟨V, q, hq⟩
  have hU := FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge h.2.2.1 h.2.2.2.1
  have : InnerFibration U := h.2.2.1.1
  have hv : IsStronglyInitial (overIdVertex K) :=
    fun m σ hσ => nerve_boundary_extension_of_isInitial (overIdInitial K) m σ hσ
  rw [hXA]
  refine hU.areNaturallyEquivalentOver_of_vertex (overIdVertex K)
    (SSet.yonedaEquiv_symm_zero _ ▸ hv.leftAnodyne) (hB.trans hX'.symm) ?_
  rw [hXo, show B.app _ (overIdVertex K) = o from hBo]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- **Bimodules of low degree have one pointing**: if a shape has a side of length zero, and all
sides have length at most one, then every algebra of this shape comes from a composite algebra in
the pointed objects, which is unique up to equivalence. -/
theorem IsPointedObjects.exists_isComposite_of_eq_zero (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q' r → HasGoodRelativeTensorProducts r)
    (ht : IsCutPullback q p t) (hK : ∀ k, (K k).len ≤ 1) {d : Fin n} (hd : K d = ⦋0⦌)
    {A : NDelta.over.{u} K ⟶ C} (hA : IsDeltaAlg (NDelta.overProj K) p A) :
    ∃ X, DeltaAlg.IsComposite (deltaPower.proj q' n (1 : ℕ)) K X ∧
      (X ≫ evalOne q' n) ≫ U = A ≫ t ∧
        ∀ X' : NDelta.over.{u} K ⟶ V', AreNaturallyEquivalentOver q (A ≫ t) (X' ≫ U) →
          AreNaturallyEquivalentOver q' (X ≫ evalOne q' n) X' := by
  have w : (A ≫ t) ≫ q = NDelta.overProj K ≫ NDelta.cut n := by
    rw [Category.assoc, ht.w, ← Category.assoc, hA.1]
  have hc : q.app _ ((A ≫ t).app _ (overIdVertex K)) = NFin.pt 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app w _) _).trans (cut_app_pt_of_eq_zero hd)
  obtain ⟨o, ho⟩ := h.exists_app_eq_of_zero hq hc
  obtain ⟨X, hX, hXA, -, -⟩ := h.exists_isComposite_of_pointing hq hg ht hK hA ho
  refine ⟨X, hX, hXA, fun X' hX' => h.areNaturallyEquivalentOver_of_forget hq (overIdInitial K) ?_
    (hXA.symm ▸ hX')⟩
  have w' : (X ≫ evalOne q' n) ≫ q' = NDelta.overProj K ≫ NDelta.cut n := by
    rw [← w, ← hXA, Category.assoc _ U, h.2.1.1]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app w' _) _).trans (cut_app_pt_of_eq_zero hd)

end InfinityCat

namespace HigherCat

variable {m n k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- **The `k`-morphisms of the pointed Morita category of `S` are iterated bimodules with a
pointing**: each of them is given by a composite algebra in the pointed objects of `S`. -/
theorem IsPointedMoritaGamma.exists_isComposite_isCellOf (h : IsPointedMoritaGamma S n B) (k : ℕ)
    (f : ((B.obj (1 : ℕ)).obj (op (flagIndex (n + 1 + m) k))) _⦋0⦌) :
    ∃ X, DeltaAlg.IsComposite
        (deltaPower.proj (h.presentation.pointedProj.app (op (zeroIndex m))) n (1 : ℕ)) _ X ∧
      IsCellOf (K := flagIndex (n + 1 + m) k) h.presentation.embedding h.presentation.completion
        (X ≫ evalOne _ n) f :=
  Checks.PointedMorita.exists_isComposite_isCellOf h.presentation.isAlgRowsEmbedding
    (h.presentation.isCompletion _) k f

/-- **A pointing of an `n`-morphism is a map from the unit to its underlying object**, its value at
the identity of the shape. For every `k` an algebra in `S` of the shape of a `k`-morphism and a
pointing `o` of its value at the identity come from a composite algebra in the pointed objects,
which is unique up to equivalence. -/
theorem IsPointedMoritaGamma.exists_isComposite_of_pointing (h : IsPointedMoritaGamma S n B)
    {t : C ⟶ h.presentation.values.total} (ht : IsCutPullback h.presentation.values.proj p t)
    {A : NDelta.over.{u} (flagIndex n k) ⟶ C} (hA : IsDeltaAlg (NDelta.overProj _) p A)
    {o : (h.presentation.pointedRows.obj (op (zeroIndex m))) _⦋0⦌}
    (ho : (h.presentation.forget.app _).app _ o = (A ≫ t).app _ (overIdVertex _)) :
    ∃ X, DeltaAlg.IsComposite
        (deltaPower.proj (h.presentation.pointedProj.app (op (zeroIndex m))) n (1 : ℕ)) _ X ∧
      (X ≫ evalOne _ n) ≫ h.presentation.forget.app _ = A ≫ t ∧
        (X ≫ evalOne _ n).app _ (overIdVertex _) = o ∧
          ∀ X', X' ≫ h.presentation.forget.app _ = A ≫ t → X'.app _ (overIdVertex _) = o →
            AreNaturallyEquivalentOver (h.presentation.forget.app _) (X ≫ evalOne _ n) X' :=
  (h.presentation.isPointedMoritaRows.1 _).exists_isComposite_of_pointing
    h.presentation.values.isSymmetricMonoidal h.presentation.isPointedMoritaRows.2.1 ht
    (length_flagIndex_le n k) hA ho

/-- **For `k < n` the pointing of a `k`-morphism is no further datum**: every algebra in `S` of the
shape of a `k`-morphism comes from a composite algebra in the pointed objects, which is unique up
to equivalence. -/
theorem IsPointedMoritaGamma.exists_isComposite_of_lt (h : IsPointedMoritaGamma S n B) (hk : k < n)
    {t : C ⟶ h.presentation.values.total} (ht : IsCutPullback h.presentation.values.proj p t)
    {A : NDelta.over.{u} (flagIndex n k) ⟶ C} (hA : IsDeltaAlg (NDelta.overProj _) p A) :
    ∃ X, DeltaAlg.IsComposite
        (deltaPower.proj (h.presentation.pointedProj.app (op (zeroIndex m))) n (1 : ℕ)) _ X ∧
      (X ≫ evalOne _ n) ≫ h.presentation.forget.app _ = A ≫ t ∧
        ∀ X', AreNaturallyEquivalentOver h.presentation.values.proj (A ≫ t)
            (X' ≫ h.presentation.forget.app _) →
          AreNaturallyEquivalentOver (h.presentation.pointedProj.app _) (X ≫ evalOne _ n) X' :=
  (h.presentation.isPointedMoritaRows.1 _).exists_isComposite_of_eq_zero
    h.presentation.values.isSymmetricMonoidal h.presentation.isPointedMoritaRows.2.1 ht
    (length_flagIndex_le n k) (d := ⟨k, hk⟩) (if_neg (lt_irrefl k)) hA

end HigherCat
