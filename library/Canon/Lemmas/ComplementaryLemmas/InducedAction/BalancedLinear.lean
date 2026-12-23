import Canon.Lemmas.ComplementaryLemmas.InducedAction.Action
import Canon.Lemmas.ComplementaryLemmas.InducedAction.FibreProduct
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Balanced functors that act on pairs are linear

Let `B` act on the right module `M` over `A`, commuting with the action of `A`.  A functor that
inverts the coCartesian edges of the bar construction of the families `(b₁, …, bᵢ, m, a₁, …, aⱼ)`
with a left module, and that on pairs is given by the action of `A`, preserves the coCartesian edges
over `B`.

## Main results

* `ComplementaryLemmas.InducedAction.isCoCartesianEdge_balanced`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace ComplementaryLemmas.InducedAction

/-- Every linear order has a map from the point. -/
theorem nonempty_edge_zero (s : (NDelta.{u} 1) _⦋0⦌) :
    Nonempty (Edge s (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = NDelta.pt fun _ => ⦋n⦌ :=
    ⟨((nerveEquiv s).unop.shape 0).len, nerveEquiv.injective (by
      refine Eq.trans ?_ (nerveEquiv.apply_symm_apply _).symm
      refine congrArg (fun I => op (DeltaN.of I)) (funext fun k => ?_)
      rw [Subsingleton.elim k 0]
      exact (SimplexCategory.mk_len _).symm)⟩
  exact ⟨NDelta.lastVertexEdge n⟩

variable {A B M N : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {l : N ⟶ A} (c : ActionOnModule q p r)

/-- **Balanced functors that act on pairs are linear.** -/
theorem isCoCartesianEdge_balanced (hl : IsLeftTensored p l)
    {P : pullback c.toRight l ⟶ (tensoredUnderlying p c.toRight : SSet.{u})}
    (hP : ∀ e, IsCoCartesianEdge (barToBase p c.toRight l) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' (P.app _ e)))
    {S : (tensoredUnderlying p l : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p c.toRight : SSet.{u}) ⟶
      (tensoredUnderlying p c.toRight : SSet.{u})}
    (hT : ∀ z, (deltaUnderlying 1 p : SSet.{u}).IsInvertibleEdge z.1 →
      IsCoCartesianEdge (c.toLeft ≫ q) z.2.1 → IsCoCartesianEdge (c.toLeft ≫ q) (T.app _ z).1)
    (hPT : AreNaturallyEquivalent
      ((fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      (barEnds p c.toRight l ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T))
    {e : (pullback c.toRight l) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst c.toRight l ≫ c.toLeft ≫ q) e) :
    IsCoCartesianEdge (c.toLeft ≫ q) (P.app _ e).1 := by
  have := quasicategory_nDelta_one.{u}
  have ha := c.isLeftTensored.isCoCartesianFibration
  have hb := FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored
  have hab := isInvertibleEdge_right c
  have hba := isInvertibleEdge_left c
  have hlc := hl.isCoCartesianFibration
  obtain ⟨hbar, hcomp⟩ :=
    FurtherTheory.StableRelativeTensor.isCoCartesianFibration_and_components
      hl.isDeltaMonoidal.isCoCartesianFibration hb hlc
      (FurtherTheory.RightTensored.isCoCartesianEdge_map c.isRightTensored)
      hl.isCoCartesianEdge_map hl.isIsofibration
  have := hl.isIsofibration.2.1
  obtain ⟨hU, hUc⟩ := isCoCartesianFibration_fibreProduct_of_constant
    (IsPullback.of_hasPullback c.toRight l).flip hl.isIsofibration ha fun e he =>
      (isInvertibleEdge_iff_edge _).1 (c.isInvertibleEdge_toRight e he)
  have hU₁ : ∀ e, IsCoCartesianEdge (pullback.fst c.toRight l ≫ c.toLeft ≫ q) e →
      (NDelta.{u} 1).IsInvertibleEdge ((barToBase p c.toRight l).app _ e) := fun e he =>
    hab _ (hUc e he).1
  have hU₂ : ∀ e, IsCoCartesianEdge (barToBase p c.toRight l) e →
      (NDelta.{u} 1).IsInvertibleEdge
        ((pullback.fst c.toRight l ≫ c.toLeft ≫ q).app _ e) := fun e he =>
    hba _ (hcomp e he).1
  obtain ⟨hF, hFc⟩ := isCoCartesianFibration_fibre ha hab (NDelta.pt fun _ => ⦋0⦌)
  have := hF.1
  -- the edge lies over one family of scalars, which then acts
  let s := (barToBase p c.toRight l).app _ ((pullback c.toRight l).δ 1 e)
  have hs : (barToBase p c.toRight l).app _ e = (NDelta.{u} 1).σ 0 s :=
    (eq_σ_of_isInvertibleEdge (hU₁ e he)).trans
      (congrArg ((NDelta.{u} 1).σ 0) (δ_naturality_apply (barToBase p c.toRight l) 1 e).symm)
  let e' : (fibre (barToBase p c.toRight l) s : SSet.{u}) _⦋1⦌ :=
    ⟨e, mem_fibre_of_app_eq (SimplexCategory.σ 0) hs⟩
  obtain ⟨φ⟩ := nonempty_edge_zero s
  obtain ⟨R, hR⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hbar φ
  have hRP : AreNaturallyEquivalent ((fibre (barToBase p c.toRight l) s).ι ≫ P)
      (R ≫ (fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P) := by
    obtain ⟨η, ⟨-, hηc⟩, h₀, h₁⟩ := id hR
    refine ⟨η ≫ P, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁, Category.assoc],
      fun k => ?_⟩
    have := hP _ (hηc k)
    rwa [← yonedaEquiv_comp, Category.assoc] at this
  obtain ⟨hRe₁, hRe₂⟩ := hUc _ ((comp_eq_of_isAssociatedFunctor hU hU₂ hR).2 e' he)
  have := hlc.1
  have := hl.isDeltaMonoidal.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  have hN := hl.isIsofibration.1
  let y := (barEnds p c.toRight l).app _ (R.app _ e')
  have hy : InfinityCat.IsInvertibleEdge (Edge.mk' y.2) := by
    obtain ⟨d, hd, hd'⟩ := exists_invertible_fibre_edge (q := l ≫ p) (s := NDelta.pt fun _ => ⦋0⦌)
      (CobordismGeneral.Localisation.isInvertibleEdge_mk' hRe₂)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (l ≫ p) _) (op ⦋1⦌)) y.2).trans
        (const_app_one _ _))
    obtain rfl : d = y.2 := Subtype.ext hd
    exact hd'
  have hTy := hT ((lift (snd _ _ ≫ S) (fst _ _)).app _ y)
    ((isInvertibleEdge_iff_edge _).1 (hy.map S)) hRe₁
  rw [← hFc] at hTy ⊢
  have h₁ := (CatTransfer.isCoCartesianEdge_app_iff hF
    (FurtherTheory.areNaturallyEquivalentOver_nDelta hPT) (R.app _ e')).2 hTy
  exact (CatTransfer.isCoCartesianEdge_app_iff hF
    (FurtherTheory.areNaturallyEquivalentOver_nDelta hRP) e').2 h₁

end ComplementaryLemmas.InducedAction
