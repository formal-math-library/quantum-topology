import Canon.Lemmas.Checks.ExcisionAlone.Weights
import Canon.Lemmas.FactorizationHomology.IntervalRestriction
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.SmallShapes
import Canon.Lemmas.FurtherNotions.CollarCocone
import Canon.Lemmas.StratifiedFactorization.ExhaustiveEdge

/-!
# Functors of properties that are seen at the ends are excisive

If a manifold of a collar-gluing has the property of a functor as soon as its part over the ends
lies in a piece with it, then the relative tensor product of the values on the pieces is the value
on the whole manifold.

## Main definitions and results

* `Checks.ExcisionAlone.IsSeenAtEnds`: the property is seen at the ends of every collar-gluing.
* `Checks.ExcisionAlone.isExcisive_theory`: its functor is ⊗-excisive.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat Set BManifold
  Limits
open FactorizationHomology (IntervalOp)
open FactorizationHomology.IntervalOp (Disc)
open FurtherNotions.OneMember FurtherNotions.CollarCocone
open FoundationalLemmas.TensorPresentable

noncomputable section

namespace Checks.ExcisionAlone

/-- A constant cocone on a nonempty diagram in a partial order is a colimit cocone. -/
theorem isColimitCocone_const {L : Type 1} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]
    {K : SSet.{1}} [Nonempty (K _⦋0⦌)] (w : (underlying (SumFam.proj L) : SSet.{1}) _⦋0⦌) :
    InfinityCat.IsColimitCocone
      (SSet.const w : K ⊗ Δ[1] ⟶ (underlying (SumFam.proj L) : SSet.{1})) w := by
  obtain ⟨z, rfl⟩ : ∃ z, SumTensor.underlyingIso.inv.app (op ⦋0⦌) z = w :=
    ⟨SumTensor.underlyingIso.hom.app _ w, by simp⟩
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  have key (v : (nerve L) _⦋0⦌) (k : K _⦋0⦌) :
      (ι₀ ≫ (SSet.const v : K ⊗ Δ[1] ⟶ nerve L)).app (op ⦋0⦌) k = v :=
    (congrArg (fun φ : K ⟶ nerve L => φ.app (op ⦋0⦌) k) (SSet.comp_const ι₀ v)).trans
      (SSet.const_app_vertex v k)
  have h : InfinityCat.IsColimitCocone (SSet.const (nerveEquiv.symm z) : K ⊗ Δ[1] ⟶ nerve L)
      (nerveEquiv.symm z) := by
    refine (isColimitCocone_nerve_iff _ z).2 ⟨SSet.comp_const _ _, ?_⟩
    have e : (fun k : K _⦋0⦌ => nerveEquiv ((ι₀ ≫ (SSet.const (nerveEquiv.symm z) :
        K ⊗ Δ[1] ⟶ nerve L)).app _ k)) = fun _ => z := funext fun k =>
      (congrArg nerveEquiv (key _ k)).trans (nerveEquiv.apply_symm_apply z)
    rw [e, Set.range_const]
    exact isLUB_singleton
  exact SSet.const_comp _ (SumTensor.underlyingIso (L := L)).inv ▸
    h.comp_iso SumTensor.underlyingIso.symm

instance : Nonempty (InfinityCat.NDelta.{1} 1 _⦋0⦌) :=
  ⟨nerveEquiv.symm (op (DeltaN.of fun _ => ⦋0⦌))⟩

variable {p : SnglrInfty → Prop} (hp : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → p X → p Y)

/-- The property `p` of singular manifolds is *seen at the ends*: let `g` be a real function on `X`
that is the projection of a product over the open interval from `-1` to `1`, and `Y ⊆ Z` open parts
of `X`.  If `Y` contains all points of `Z` outside the open interval, then `Y` has the property when
`Z` has it. -/
def IsSeenAtEnds (p : SnglrInfty → Prop) : Prop :=
  ∀ {X Y Z : SnglrInfty} {F : Type} [TopologicalSpace F] (g : X.space.carrier → ℝ)
    (e : g ⁻¹' Ioo (-1) 1 ≃ₜ Ioo (-1 : ℝ) 1 × F), (∀ x, ((e x).1 : ℝ) = g x.1) →
      ∀ (a : Y ⟶ Z) (b : Z ⟶ X),
        (∀ z, g (b.1 (0, z)) ∉ Ioo (-1) 1 → z ∈ range fun y => a.1 (0, y)) → p Z → p Y

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  [IsManifoldProperty P]

/-- If a part has the property when the whole has it, then their weights are equal. -/
theorem isInvertibleEdge_weightOf {Y Z : SnglrInfty} (a : Y ⟶ Z) (h : p Z → p Y) :
    IsInvertibleEdge (nerve.edgeMk ((weightOf p hp).map a)) := by
  have : IsIso ((weightOf p hp).map a) :=
    ⟨⟨fun _ => weight_mono h⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact isInvertibleEdge_edgeMk_of_isIso _

/-- The functor of a property that is seen at the ends is ⊗-excisive. -/
theorem isExcisive_theory
    (hF : IsSymMonFunctor (mfldTensor.proj B P) (SumFam.proj Weight) (theory p hp B P))
    (hends : IsSeenAtEnds p) : IsExcisive B (SumFam.proj Weight) (theory p hp B P) := by
  refine ⟨hF, fun M f _ T d hd => ?_⟩
  obtain ⟨D, leg, hs, hr'⟩ := exists_strictCocone hd.2.2.2.2.2.2
  have hr U := (hr' U).trans (congrArg (point M ⁻¹' ·) (hd.2.2.2.1 (nerveEquiv.symm U)))
  obtain ⟨F₀, _, e, he⟩ := exists_homeomorph hd.1
  obtain ⟨hf, -, -, -, φ, -⟩ := hd.1
  let Ψ : nerve SnglrInfty ⟶ (underlying (SumFam.proj Weight) : SSet.{1}) :=
    nerveMap (weightOf p hp) ≫ (SumFam.fibreIso 1).hom
  let c : Cocone D := ⟨manifold M, leg⟩
  have hc : (nerveCocone c ≫ Ψ) ≫ (underlying (SumFam.proj Weight)).ι =
      (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫
        theory p hp B P := by
    refine Eq.trans ?_ (congrArg (· ≫ weightMap p hp) hs)
    rw [← nerveCocone_comp_nerveMap _ single]
    exact congrArg (nerveCocone c ≫ ·) (nerveMap_single_comp_weightMap p hp).symm
  have h₀ : ι₀ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫
      theory p hp B P = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T ≫ theory p hp B P := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, altSliceOver.ι₀_cocone]
    exact congrArg (· ≫ theory p hp B P) hd.2.2.1
  have hleg {W W' : Disc.{0} (Icc (-1 : ℝ) 1)} (a : W ⟶ W') (hW : ∀ x ∈ W'.down.1,
      x ∉ Ioo (-1) 1 → x ∈ W.down.1) : p (D.obj W') → p (D.obj W) := by
    refine hends (f.comp (point M)) e he (D.map a) (leg.app W') fun z hz => ?_
    have hz' : (leg.app W').1 (0, z) ∈ range fun x => (leg.app W).1 (0, x) :=
      (hr W).ge (hW _ ((hr W').le ⟨z, rfl⟩) hz)
    obtain ⟨y, hy⟩ := hz'
    exact ⟨y, (isOpenEmbedding_space_map (leg.app W')).injective
      ((ConcreteCategory.congr_hom ((space.mapCocone c).ι.naturality a) y).trans hy)⟩
  have hT : IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) (SumFam.proj Weight) (T ≫ theory p hp B P) := by
    refine ⟨inferInstance, ⟨(Category.assoc _ _ _).trans ((congrArg (T ≫ ·) hF.1).trans hd.2.1),
      fun e he => hF.2 _ (isCoCartesianEdge_of_isExhaustive _ (hd.2.2.2.2.2.1 e he))⟩,
      fun W W' h => ?_⟩
    let A : Disc.{0} (Icc (-1 : ℝ) 1) := ULift.up ⟨W, h.isDiscLike_left⟩
    let A' : Disc.{0} (Icc (-1 : ℝ) 1) := ULift.up ⟨W', h.isDiscLike_right⟩
    let a : A ⟶ A' := ⟨⟨h.subset⟩⟩
    refine isInvertibleEdge_of_edge_eq ?_
      ((isInvertibleEdge_weightOf hp (D.map a) (hleg a ?_)).map
        ((SumFam.fibreIso 1).hom ≫ (underlying (SumFam.proj Weight)).ι))
    · have h₂ : nerveMap D ≫ Ψ ≫ (underlying (SumFam.proj Weight)).ι =
          nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T ≫ theory p hp B P := by
        rw [← h₀, ← hc]
        exact congrArg (· ≫ Ψ ≫ (underlying (SumFam.proj Weight)).ι) (ι₀_nerveCocone c).symm
      refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ a)) h₂).trans
        (congrArg ((T ≫ theory p hp B P).app (op ⦋1⦌)) (nerveMap_app_mk₁ (Disc.single _) a)))
      exact (congrArg (((SumFam.fibreIso 1).hom ≫ (underlying (SumFam.proj Weight)).ι).app _)
        (nerveMap_app_mk₁ (D ⋙ weightOf p hp) a)).symm
    · obtain ⟨k, I, I', hI, -, rfl, rfl⟩ := h
      intro x hx hx'
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨i, (hI i).2.2.2 x hi ?_⟩
      have hx₁ : x ∈ Icc (-1 : ℝ) 1 := (hI i).2.1.1 hi
      rcases hx₁.1.eq_or_lt with h₁ | h₁
      · exact Or.inl (h₁ ▸ isLeast_Icc (by norm_num))
      · rcases hx₁.2.eq_or_lt with h₂ | h₂
        · exact Or.inr (by rw [h₂]; exact isGreatest_Icc (by norm_num))
        · exact absurd ⟨h₁, h₂⟩ hx'
  refine ⟨IntervalOp.reparam φ ≫ T ≫ theory p hp B P, ?_, h₀, nerveCocone c ≫ Ψ,
    Ψ.app _ (nerveEquiv.symm c.pt), hc, ?_, SSet.const (Ψ.app _ (nerveEquiv.symm c.pt)),
    _, isColimitCocone_const _, ?_⟩
  · exact hT.isModulePair_reparam_comp φ
  · exact (congrArg (· ≫ Ψ) (ι₁_nerveCocone c)).trans (SSet.const_comp _ _)
  · have key : (nerveMap Disc.containsEnds.{0}.ι ▷ Δ[1]) ≫ nerveCocone c ≫
        nerveMap (weightOf p hp) =
          SSet.const ((nerveMap (weightOf p hp)).app _ (nerveEquiv.symm c.pt)) := by
      refine nerve_hom_ext_of_isThin fun ⟨U, t⟩ => nerveEquiv.injective ?_
      refine Eq.trans ?_ (congrArg nerveEquiv (SSet.const_app_vertex _ _)).symm
      change (weightOf p hp).obj ((transformationFunctor c.ι).obj
        ((SSet.stdSimplex.objEquiv t).toOrderHom 0, (nerveEquiv U).obj)) =
          (weightOf p hp).obj (manifold M)
      generalize (SSet.stdSimplex.objEquiv t).toOrderHom 0 = b
      fin_cases b
      · let W := (nerveEquiv U).obj
        refine JoinFam.Fibre.ext (funext fun _ => congrArg weight (propext
          ⟨hp (leg.app W), hends (f.comp (point M)) e he (leg.app W) (𝟙 (manifold M))
            fun z hz => (hr W).ge ?_⟩))
        obtain ⟨h₁, h₂⟩ := (nerveEquiv U).property
        have hz₁ := hf (point M z)
        change f (point M z) ∈ W.down.1
        rcases hz₁.1.eq_or_lt with h | h
        · exact mem_of_eq_of_mem h.symm h₁
        · rcases hz₁.2.eq_or_lt with h' | h'
          · exact mem_of_eq_of_mem h' h₂
          · exact absurd ⟨h, h'⟩ hz
      · rfl
    refine (congrArg (AreNaturallyEquivalent _) ?_).mp (areNaturallyEquivalent_refl _)
    refine (congrArg (· ≫ (SumFam.fibreIso 1).hom) key).trans ?_
    exact (SSet.const_comp _ _).trans (SSet.comp_const _ _).symm

end Checks.ExcisionAlone
