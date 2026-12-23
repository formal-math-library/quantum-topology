import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Evaluation
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Stages

/-!
# Families of strings that come from long manifolds

Chains of smooth families of bordisms over an extended simplex, evaluated at the points of the
topological simplex, are families of strings of embedded bordisms.  These families come from long
manifolds in one euclidean space that are collared at the cuts.  For every space of structures and
every dimension, the chains are a model of the Kan complex of such families of strings.

## Main definitions

* `ComparisonTheorems.StringFamilies.stringClass θ p`: the families of strings with `p + 1` cuts that come
  from long manifolds.
* `ComparisonTheorems.StringFamilies.evaluateClass θ n`: the strings of chains of families of bordisms.

## Main results

* `ComparisonTheorems.StringFamilies.isWeakEquivalence_evaluateClass`
-/

open CategoryTheory Limits Opposite Set Simplicial CobordismProgram.Submanifolds
open CobordismProgram.CutsResolution CobordismProgram.LongManifold CobordismProgram.Stages
open CobordismProgram.Bisimplicial CobordismProgram.Topological HigherBord HigherCat
open FurtherTheorems.TangentialFibration CobordismProgram
open Canon (TopologicalSimplex)

noncomputable section

namespace ComparisonTheorems.StringFamilies

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- Families of times and graphs that are, in all large euclidean spaces, the parts between the
outer cuts of families of long manifolds collared at the cuts and straight beyond the outer ones. -/
def stringClass (p : ℕ) :
    FamilyClass ((Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)) where
  IsMember {P} _ x := ∃ N₀, ∀ N ≥ N₀, ∃ v : P → (Fin (p + 1) → ℝ) × Member (kind θ (N + 1)),
    (straightClass (kind θ (N + 1)) d p).IsMember v ∧ ∀ s, cutGraph θ (v s) = x s
  comp := by
    rintro P Q _ _ x ⟨N₀, h⟩ φ
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨v, hv, hx⟩ := h N hN
    exact ⟨v ∘ φ, (straightClass _ d p).comp hv φ, fun s ↦ hx (φ s)⟩
  glue := by
    intro P ι _ _ x C hC hcov hx
    choose N₀ h using hx
    obtain ⟨B, hB⟩ := (finite_range N₀).bddAbove
    refine ⟨B, fun N hN ↦ ?_⟩
    choose v hv hvx using fun j ↦ h j N ((hB ⟨j, rfl⟩).trans hN)
    choose j hj using hcov
    have key : ∀ i (s : C i), v (j s) ⟨s, hj s⟩ = v i s := fun i s ↦
      eq_of_cutGraph_eq ((hv _).2 _) ((hv i).2 s) ((hv _).1.1.2.2.1 _).1
        (isAdmissible_of_isMember (hv _).1.1 _) (isAdmissible_of_isMember (hv i).1.1 s)
        ((hvx _ _).trans (hvx i s).symm)
    refine ⟨fun s ↦ v (j s) ⟨s, hj s⟩, (straightClass _ d p).glue C hC (fun s ↦ ⟨j s, hj s⟩)
      fun i ↦ ?_, fun s ↦ hvx _ _⟩
    simp only [key]
    exact hv i

variable {θ}

/-- The parts between the outer cuts of a straight family are a family of strings. -/
theorem isMember_stringClass {p N : ℕ} {P : Type} [TopologicalSpace P]
    {v : P → (Fin (p + 1) → ℝ) × Member (kind θ (N + 1))}
    (hv : (straightClass (kind θ (N + 1)) d p).IsMember v) :
    (stringClass θ p).IsMember fun s ↦ cutGraph θ (v s) := by
  refine ⟨N, fun M hM ↦ ?_⟩
  induction M, hM using Nat.le_induction with
  | base => exact ⟨v, hv, fun _ ↦ rfl⟩
  | succ M _ h =>
    obtain ⟨w, hw, h⟩ := h
    exact ⟨_, isMember_straight_stabilise hw, fun s ↦ (cutGraph_stabilise _).trans (h s)⟩

variable (θ)

/-- The strings of the straight families of all stages. -/
def classCocone (p : ℕ) : Cocone (straightSeq θ p) where
  pt := (stringClass θ p).space
  ι := NatTrans.ofSequence (F := straightSeq θ p) (G := (Functor.const ℕ).obj _)
    (fun N ↦ (straightClass (kind θ (N + 1)) d p).pushHom (stringClass θ p) (cutGraph θ)
      fun _ ↦ isMember_stringClass) fun N ↦ (congrArg (· ≫ FamilyClass.pushHom _ _ _ _)
      (Functor.ofSequence_map_homOfLE_succ _ N)).trans <| by
        ext L v
        exact Subtype.ext (funext fun s ↦ cutGraph_stabilise _)

/-- The strings are the union over the stages. -/
def isColimitClassCocone (p : ℕ) : IsColimit (classCocone θ p) :=
  isColimitOfUnion _ (fun N L v v' h ↦ Subtype.ext (funext fun s ↦
      eq_of_cutGraph_eq (v.2.2 s) (v'.2.2 s) (v.2.1.1.2.2.1 s).1
        (isAdmissible_of_isMember v.2.1.1 s) (isAdmissible_of_isMember v'.2.1.1 s)
          (congrFun (congrArg Subtype.val h) s)))
    fun L x ↦ by
      obtain ⟨N, h⟩ := x.2
      obtain ⟨v, hv, hvx⟩ := h N le_rfl
      exact ⟨N, ⟨v, hv⟩, Subtype.ext (funext hvx)⟩

variable {θ} in
/-- Chains of families of bordisms, evaluated at the points of the topological simplices, are
families of strings. -/
theorem isMember_chainGraph {l p : ℕ}
    (x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d l) p) :
    (stringClass θ p).IsMember fun t : TopologicalSimplex l ↦ chainGraph x (stdToExt t) := by
  obtain ⟨N, ⟨v, hv⟩, h⟩ := exists_graphCuts_eq θ (op ⦋p⦌) (op ⦋l⦌)
    ⟨(extendChain x).squashed fun _ ↦ 1, (extendChain x).isBoundedFamily_squashed_one⟩
  replace h : toLongCuts θ hv = _ := congrArg Subtype.val h
  rw [← funext fun s ↦ cutGraph_eq_chainGraph h s]
  exact isMember_stringClass (isMember_straight_comp_stdToExt h)

/-- The strings of the chains of families of bordisms. -/
def evaluateClass (n : SimplexCategoryᵒᵖ) :
    (nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj n ⟶
      (stringClass θ n.unop.len).space where
  app L := ↾fun x ↦ ⟨fun t ↦ chainGraph x (stdToExt t), isMember_chainGraph x⟩
  naturality L M α := by
    ext x
    refine Subtype.ext (funext fun t ↦ (chainGraph_pullback x _ _).trans ?_)
    exact congrArg (chainGraph x) (stdToExt_map α.unop t).symm

/-- The smooth families with cuts of all stages among the long manifolds with cuts in one euclidean
space. -/
def boundedCocone (n : SimplexCategoryᵒᵖ) : Cocone (smoothSeq θ n) where
  pt := (boundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj n
  ι := NatTrans.ofSequence (F := smoothSeq θ n) (G := (Functor.const ℕ).obj _)
    (fun N ↦ (graphCuts θ N).app n) fun N ↦ (congrArg (· ≫ (graphCuts θ (N + 1)).app n)
      (Functor.ofSequence_map_homOfLE_succ _ N)).trans
        ((NatTrans.congr_app (stabiliseCuts_graphCuts θ N) n).trans (Category.comp_id _).symm)

/-- The long manifolds with cuts in one euclidean space are the union of the stages. -/
def isColimitBoundedCocone (n : SimplexCategoryᵒᵖ) : IsColimit (boundedCocone θ n) :=
  isColimitOfUnion _ (fun N ↦ graphCuts_injective θ N n) (exists_graphCuts_eq θ n)

/-- **Evaluation at the points of the topological simplices is a weak equivalence** from the chains
of smooth families of bordisms to the families of strings that come from long manifolds. -/
theorem isWeakEquivalence_evaluateClass (n : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence (evaluateClass θ n) := by
  let F := EuclideanSpace ℝ (Fin d)
  let E := TangentialFibre θ
  let c := colimit.cocone (continuousSeq θ n.unop.len)
  let a := (Cocone.precompose (smoothToContinuous θ n)).obj c
  let b := (Cocone.precompose (straightToContinuous θ n.unop.len)).obj c
  let r := (isColimitBoundedCocone θ n).desc a
  let m := (isColimitClassCocone θ n.unop.len).desc b
  have hr : HigherCat.IsWeakEquivalence r := isWeakEquivalence_of_isColimit _
    (isWeakEquivalence_smoothToContinuous θ n) (isColimitBoundedCocone θ n) (colimit.isColimit _) r
    ((isColimitBoundedCocone θ n).fac a)
  have hm : HigherCat.IsWeakEquivalence m := isWeakEquivalence_of_isColimit _
    (isWeakEquivalence_straightToContinuous θ _) (isColimitClassCocone θ _) (colimit.isColimit _) m
    ((isColimitClassCocone θ _).fac b)
  have h₁ : HigherCat.IsWeakEquivalence (extendLevel F E d n) := by
    refine .of_comp_right (isWeakEquivalence_cutNerve F E d n) ?_
    rw [show extendLevel F E d n ≫ (cutNerve F E d).app n = 𝟙 _ by
      ext L x : 4
      exact cutChain_extendChain x]
    exact isWeakEquivalence_id _
  have h₂ : HigherCat.IsWeakEquivalence (squashLevel F E d n.unop.len) :=
    isWeakEquivalence_of_homotopyInverse _ ((boundedInclusion F E d).app n)
      (HomotopyClass.mk_eq_of_homotopy (squashHomotopy F E d n.unop.len)).symm
      (HomotopyClass.mk_eq_of_homotopy (boundedSquashHomotopy F E d n.unop.len)).symm
  refine .of_comp_right hm ?_
  rw [show evaluateClass θ n ≫ m = (extendLevel F E d n ≫ (straightInclusion F E d).app n ≫
      squashLevel F E d n.unop.len) ≫ r by
    ext L x
    obtain ⟨N, v, h⟩ := exists_graphCuts_eq θ n L ⟨_, (extendChain x).isBoundedFamily_squashed_one⟩
    have h' : toLongCuts θ v.2 = (extendChain x).squashed fun _ ↦ 1 := congrArg Subtype.val h
    let w : (straightClass (kind θ (N + 1)) d n.unop.len).space.obj L :=
      ⟨v.1 ∘ stdToExt, isMember_straight_comp_stdToExt h'⟩
    have hw : (evaluateClass θ n).app L x = ((classCocone θ n.unop.len).ι.app N).app L w :=
      Subtype.ext (funext fun t ↦ (cutGraph_eq_chainGraph h' t).symm)
    have e₁ := congrArg (fun f ↦ f.app L w) ((isColimitClassCocone θ n.unop.len).fac b N)
    have e₂ := congrArg (fun f ↦ f.app L v) ((isColimitBoundedCocone θ n).fac a N)
    exact (congrArg (m.app L) hw).trans (e₁.trans (e₂.symm.trans (congrArg (r.app L) h)))]
  exact (h₁.comp ((isWeakEquivalence_straightInclusion F E d n).comp h₂)).comp hr

end ComparisonTheorems.StringFamilies
