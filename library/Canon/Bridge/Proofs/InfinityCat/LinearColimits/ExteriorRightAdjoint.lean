import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Right adjoints of balanced functors with one variable fixed

Let `P` be a balanced functor out of a bar construction `M ×_A N` into `T` and fix an object `n`
of the underlying infinity-category of `N`.  If the underlying infinity-category of `M` and `T` are
stable and compactly generated and `b ↦ P (b, n)` keeps a set of compact generators compact, then
this functor preserves small colimits and has a right adjoint that preserves them too.  The
underlying infinity-category of `M` may be replaced by one equivalent to it.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Theorem 4.7.

## Main results

* `InfinityCat.exists_rightAdjoint_partialValue`: the adjoint and restriction along it.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped Cardinal

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {B T : SSet.QCat.{u}}
  [Quasicategory (tensoredUnderlying p r : SSet.{u})]

/-- **Right adjoints of a balanced functor with one variable fixed.**  If `s` inserts a fixed
object `n` over `[0]`, the first end being an equivalence `u` out of `B`, and `P (s b)` is compact
for `b` in a set of compact objects that detects invertible edges, then `b ↦ P (s b)` preserves
small colimits and has a right adjoint that
preserves them, restriction along which keeps cocontinuous functors cocontinuous. -/
theorem exists_rightAdjoint_partialValue {P : pullback r l ⟶ T.obj}
    (hP : IsBalancedCocontinuous.{w} p r l P)
    (hM : IsCompactlyGenerated.{w} B.obj) (hMs : IsStableCategory B.obj)
    {v : B.obj ⟶ (tensoredUnderlying p r : SSet.{u})} (hv : IsEquivalence v)
    (hT : IsCompactlyGenerated.{w} T.obj) (hTs : IsStableCategory T.obj)
    {n : (tensoredUnderlying p l : SSet.{u}) _⦋0⦌}
    {s : B.obj ⟶ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    (hs : AreNaturallyEquivalent (s ≫ barEnds p r l) (lift v (SSet.const n)))
    (S : Set (B.obj _⦋0⦌))
    (hS : ∀ b ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ b) (hSdet : DetectsInvertible S)
    (hPS : ∀ b ∈ S, SSet.IsCardinalCompact.{w} ℵ₀
      ((s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P).app _ b)) :
    SSet.PreservesSmallColimits.{w}
        (s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P) ∧
      ∃ K : T ⟶ B,
        Nonempty (InfinityCat.Adjunction
          (ObjectProperty.homMk (s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P) :
            B ⟶ T) K) ∧
        SSet.PreservesSmallColimits.{w} K.hom ∧
        ∀ (E : SSet.QCat.{u}),
          ∀ g ∈ (cocontinuousFunctors.{w} B.obj E.obj).obj (op ⦋0⦌),
            (funQCatPre E K).hom.app _ g ∈
              (cocontinuousFunctors.{w} T.obj E.obj).obj (op ⦋0⦌) := by
  have := T.property
  have := B.property
  obtain ⟨-, H, hH, e⟩ := hP
  have hTcol : ∀ (K : SSet.{u}) (_ : ∀ m, Small.{w} (K.obj m)), HasColimitsOfShape K T.obj :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hT.2.1 hK
  have h : AreNaturallyEquivalent (lift v (SSet.const n) ≫ H)
      (s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P) :=
    ((e.comp_left s).trans
      ((congrArg (AreNaturallyEquivalent · _) (Category.assoc s (barEnds p r l) H)).mp
        (hs.comp_right H))).symm
  have hvH : SSet.PreservesSmallColimits.{w} (lift v (SSet.const n) ≫ H) := by
    rw [show lift v (SSet.const n) = v ≫ lift (𝟙 _) (SSet.const n) by
      rw [comp_lift, Category.comp_id, comp_const], Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp hv.preservesSmallColimits (hH.1 n)
  have hF := preservesSmallColimits_of_areNaturallyEquivalent hTcol hvH h
  obtain ⟨-, hMc, hMl, S₀, hS₀, hcpt, hgen⟩ := id hM
  have hMp : IsPresentable.{w} B.obj :=
    ⟨hMc, hMl, ℵ₀, S₀, Cardinal.isRegular_aleph0, hS₀, hcpt, hgen⟩
  obtain ⟨K, ⟨adj⟩⟩ := exists_adjunction_of_overObjects
    (ObjectProperty.homMk (s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P) :
      B ⟶ T) fun d =>
    exists_isStronglyFinal_overObjects hMp (hasSmallFillers_of_locallySmall hT.2.2.1) _
      ((preservesSmallColimits_iff _).1 hF) d
  obtain ⟨-, -, -, U, _, hU, hUgen⟩ := id hT
  have hK : SSet.PreservesSmallColimits.{w} K.hom :=
    adj.preservesSmallColimits_of_detectsInvertible hMs hTs hMc hT.2.1 hMl hT.2.2.1 hS hPS hSdet
      U hU (DetectsInvertible.of_generates fun x => by
        obtain ⟨J, -, q, c, -, hq, hc, hx⟩ := hUgen x
        exact ⟨J, coconeCylinder c, hx ▸ isColimitCocone_of_sset hc, fun j => by
          rw [ι₀_coconeCylinder]; exact hq j⟩)
  refine ⟨hF, K, ⟨adj⟩, hK, fun E g hg => ?_⟩
  refine (vertex_mem_fullSubcomplex_iff _).2 ?_
  replace hg := (vertex_mem_fullSubcomplex_iff _).1 hg
  change SSet.PreservesSmallColimits.{w}
    (homOfVertex (((MonoidalClosed.pre K.hom).app E.obj).app _ g))
  change SSet.PreservesSmallColimits.{w} (homOfVertex g) at hg
  rw [SSet.homOfVertex_pre_app_vertex]
  exact PresentableObj.preservesSmallColimits_comp hK hg

end InfinityCat
