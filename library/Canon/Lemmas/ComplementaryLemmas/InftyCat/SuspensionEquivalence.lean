import Canon.HigherCat.CompositionFunctor
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.HigherCat.Suspension

/-!
# Suspension preserves levelwise weak equivalences

A level of the suspension of an n-uple simplicial space `Z` is the disjoint union, over the
monotone maps `c` to `⦋1⦌`, of a level of `Z` when `c` is not constant and of a point when it is.
So a map that is a weak homotopy equivalence in every level induces such a map of suspensions.

## Main results

* `ComplementaryLemmas.levelwiseWeakEquivalences_suspension_map`: the suspension of a levelwise weak
  equivalence is a levelwise weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

variable {n : ℕ} (Z : NUpleSimplicialSpace.{u} n) {Z' : NUpleSimplicialSpace.{u} n}
  (K : Fin (n + 1) → SimplexCategory) (c : ULift.{u} (K 0 ⟶ ⦋1⦌))

/-- The part of a level of the suspension over a monotone map to `⦋1⦌`. -/
def suspensionPart : SSet.{u} where
  obj j := { p : SuspensionSimplex Z K j // p.1.1 = c }
  map θ := ↾fun p => ⟨SuspensionSimplex.mapSimplex θ p.1, p.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (SuspensionSimplex.mapSimplex_id p.1)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (SuspensionSimplex.mapSimplex_comp θ θ' p.1)

/-- The level as the disjoint union of its parts. -/
def suspensionParts : sigmaSSet (suspensionPart Z K) ⟶ (suspension.obj Z).obj (op K) where
  app _ := ↾fun p => p.2.1
  naturality _ _ _ := rfl

instance : IsIso (suspensionParts Z K) := by
  have (j : SimplexCategoryᵒᵖ) : IsIso ((suspensionParts Z K).app j) := by
    rw [isIso_iff_bijective]
    refine ⟨fun p q h => ?_, fun p => ⟨⟨p.1.1, p, rfl⟩, rfl⟩⟩
    obtain ⟨_, p, rfl⟩ := p
    obtain ⟨_, q, rfl⟩ := q
    obtain rfl : p = q := h
    rfl
  exact NatIso.isIso_of_isIso_app _

variable {Z}

/-- The map of parts induced by a map of n-uple simplicial spaces. -/
def suspensionPartMap (φ : Z ⟶ Z') : suspensionPart Z K c ⟶ suspensionPart Z' K c where
  app _ := ↾fun p => ⟨SuspensionSimplex.mapSpace φ p.1, p.2⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (SuspensionSimplex.mapSpace_mapSimplex φ θ p.1)

/-- The inclusion of the level of `Z` as the part over a map that is not constant. -/
def suspensionPartIncl (hc : ¬ IsConstantMap c.down) :
    Z.obj (op (restIndex K)) ⟶ suspensionPart Z K c where
  app _ := ↾fun z => ⟨⟨(c, some z), iff_of_false (Option.some_ne_none z) hc⟩, rfl⟩
  naturality _ _ _ := rfl

theorem isIso_suspensionPartIncl (hc : ¬ IsConstantMap c.down) :
    IsIso (suspensionPartIncl (Z := Z) K c hc) := by
  have (j : SimplexCategoryᵒᵖ) : IsIso ((suspensionPartIncl (Z := Z) K c hc).app j) := by
    rw [isIso_iff_bijective]
    refine ⟨fun z z' h => ?_, fun p => ?_⟩
    · exact Option.some_injective _ (congrArg (fun p => p.1.1.2) h)
    · obtain ⟨⟨⟨_, z⟩, hp⟩, rfl⟩ := p
      cases z with
      | none => exact absurd (hp.1 rfl) hc
      | some z => exact ⟨z, rfl⟩
  exact NatIso.isIso_of_isIso_app _

theorem isIso_suspensionPartMap (φ : Z ⟶ Z') (hc : IsConstantMap c.down) :
    IsIso (suspensionPartMap K c φ) := by
  have (j : SimplexCategoryᵒᵖ) : IsIso ((suspensionPartMap K c φ).app j) := by
    rw [isIso_iff_bijective]
    refine ⟨fun p q _ => ?_, fun p => ?_⟩
    · obtain ⟨p, rfl⟩ := p
      obtain ⟨q, hq⟩ := q
      refine Subtype.ext (SuspensionSimplex.ext (congrArg ULift.down hq).symm ?_)
      exact (p.2.2 hc).trans (q.2.2 (hq ▸ hc)).symm
    · obtain ⟨p, rfl⟩ := p
      exact ⟨⟨⟨(p.1.1, none), iff_of_true rfl hc⟩, rfl⟩,
        Subtype.ext (SuspensionSimplex.ext rfl (p.2.2 hc).symm)⟩
  exact NatIso.isIso_of_isIso_app _

/-- **The suspension of a levelwise weak equivalence** is a levelwise weak equivalence. -/
theorem levelwiseWeakEquivalences_suspension_map {φ : Z ⟶ Z'}
    (hφ : levelwiseWeakEquivalences n φ) :
    levelwiseWeakEquivalences (n + 1) (suspension.map φ) := fun K => by
  refine (isWeakEquivalence_of_isIso (suspensionParts Z K.unop)).of_comp_left
    (g := (suspension.map φ).app K) ?_
  refine ((isWeakEquivalence_sigmaMap (suspensionPartMap K.unop · φ) fun c => ?_).comp
    (isWeakEquivalence_of_isIso (suspensionParts Z' K.unop)) :)
  by_cases hc : IsConstantMap c.down
  · have := isIso_suspensionPartMap K.unop c φ hc
    exact isWeakEquivalence_of_isIso _
  · have := isIso_suspensionPartIncl (Z := Z) K.unop c hc
    have := isIso_suspensionPartIncl (Z := Z') K.unop c hc
    refine (isWeakEquivalence_of_isIso (suspensionPartIncl (Z := Z) K.unop c hc)).of_comp_left ?_
    exact ((hφ (op (restIndex K.unop))).comp
      (isWeakEquivalence_of_isIso (suspensionPartIncl (Z := Z') K.unop c hc)) :)

end ComplementaryLemmas
