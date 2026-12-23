import Canon.HigherFusion.Condensation.Proofs.Existence.Generators
import Canon.HigherFusion.Condensation.Proofs.Existence.OverSmallObject
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerPowerRestriction
import Canon.HigherFusion.Condensation.Proofs.InjectiveCells.Criterion

/-!
# Replacement by right fibrations whose fibres invert given maps

Every map into an injectively fibrant base factors through a right fibration whose fibres at the
vertex of the first index invert a given small family of monomorphisms, by a monomorphism along
which restriction of maps over the base is trivial for every such right fibration.

## Main results

* `HigherFusion.Condensation.exists_replacement_of_tests`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- A map inverted by the values at the vertex is inverted by the diagram, read constant in the
first index. -/
theorem isWeakEquivalence_precomp_innerConst_iff {A A' : MultiSimplicialSpace.{u} n} (g : A ⟶ A')
    (P : MultiSimplicialSpace.{u} (n + 1)) :
    IsWeakEquivalence (mapSpace.precomp ((innerConst n).map g) P) ↔
      IsWeakEquivalence (mapSpace.precomp g ((vertexSlice n).obj P)) := by
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
      (mapSpace.adjointIso (innerConstAdjunction n) _ P).hom) (f := mapSpace.precomp g _),
    precomp_adjointIso, IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]
  rfl

/-- **Replacement by tests.** A map to an injectively fibrant base factors by a monomorphism
through a right fibration whose fibres invert the tests, and restriction along the monomorphism
is trivial for the right fibrations whose fibres invert them. -/
theorem exists_replacement_of_tests {σ : Type u} {A A' : σ → MultiSimplicialSpace.{u} n}
    (g : ∀ s, A s ⟶ A' s) [hg : ∀ s, Mono (g s)] {B X : MultiSimplicialSpace.{u} (n + 1)}
    (hB : IsInjectivelyFibrant B) (b : X ⟶ B) :
    ∃ (Z : MultiSimplicialSpace.{u} (n + 1)) (η : X ⟶ Z) (q : Z ⟶ B) (w : η ≫ q = b), Mono η ∧
      IsRightFibration q ∧
      (∀ s (t : pointDiagram (n + 1) ⟶ B),
        IsWeakEquivalence (mapSpace.precomp (g s) ((vertexSlice n).obj (pullback q t)))) ∧
      ∀ {E : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B), IsRightFibration p →
        (∀ s (t : pointDiagram (n + 1) ⟶ B),
          IsWeakEquivalence (mapSpace.precomp (g s) ((vertexSlice n).obj (pullback p t)))) →
        (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictOver p η w) := by
  let hom : ∀ {S T : MultiSimplicialSpace.{u} (n + 1)} (f : S ⟶ T), Mono f → (T ⟶ B) →
      Σ (S : MultiSimplicialSpace.{u} (n + 1)) (T : MultiSimplicialSpace.{u} (n + 1)),
        {f : S ⟶ T // Mono f} × (T ⟶ B) := fun {S T} f hf bT => ⟨S, T, ⟨f, hf⟩, bT⟩
  have hbox : ∀ (c : MultiSimplex (n + 1)) (m : ℕ) (k : Fin (m + 2)),
      Mono (mapSpace.box (cellBoundaryι.{u} c) (Λ[m + 1, k].ι : (Λ[m + 1, k] : SSet.{u}) ⟶ _)) :=
    fun c m k =>
      have := fun j => Canon.mono_of_anodyneExtensions
        (mapSpace.anodyneExtensions_box_app (cellBoundaryι.{u} c) (horn_ι_mem_J (m + 1) k) j)
      NatTrans.mono_of_mono_app _
  have hprod : ∀ (c : MultiSimplex (n + 1)) (m : ℕ) (k : Fin (m + 2)),
      Mono (Functor.whiskerLeft (cellBoundary.{u} c)
        ((tensoringRight SSet.{u}).map Λ[m + 1, k].ι)) :=
    fun c m k =>
      have : ∀ j, Mono ((Functor.whiskerLeft (cellBoundary.{u} c)
        ((tensoringRight SSet.{u}).map Λ[m + 1, k].ι)).app j) := fun j =>
        Canon.mono_of_anodyneExtensions
          ((SSet.anodyneExtensions.horn_ι.{u} k).whiskerLeft ((cellBoundary.{u} c).obj j))
      NatTrans.mono_of_mono_app _
  have hinner : ∀ s, Mono ((innerConst n).map (g s)) := fun s =>
    have : ∀ j, Mono (((innerConst n).map (g s)).app j) := fun j =>
      inferInstanceAs (Mono ((g s).app ((innerIndex n).op.obj j)))
    NatTrans.mono_of_mono_app _
  let F : ((Σ (c : MultiSimplex (n + 1)) (m : ℕ) (_ : Fin (m + 2)),
        (mapSpace.uliftCorep.{u} (op c) ⋙ tensorRight Δ[m + 1] ⟶ B)) ⊕
      (Σ (c : MultiSimplex (n + 1)) (m : ℕ) (_ : Fin (m + 2)),
        (cellBoundary.{u} c ⋙ tensorRight Δ[m + 1] ⟶ B))) ⊕
      ((Σ (l : MultiSimplex (n + 1)) (a : SimplexCategory) (m : ℕ),
        ((rowShape.{u} l).obj (SSet.stdSimplex.obj a) ⋙ tensorRight Δ[m] ⟶ B)) ⊕
      (Σ (_ : σ) (_ : ℕ), (pointDiagram.{u} (n + 1) ⟶ B))) →
      Σ (S : MultiSimplicialSpace.{u} (n + 1)) (T : MultiSimplicialSpace.{u} (n + 1)),
        {f : S ⟶ T // Mono f} × (T ⟶ B) := fun i => match i with
    | .inl (.inl ⟨c, m, k, bT⟩) => hom (mapSpace.box (cellBoundaryι c) Λ[m + 1, k].ι)
        (hbox c m k) bT
    | .inl (.inr ⟨c, m, k, bT⟩) => hom (Functor.whiskerLeft (cellBoundary.{u} c)
        ((tensoringRight SSet.{u}).map Λ[m + 1, k].ι)) (hprod c m k) bT
    | .inr (.inl ⟨l, a, m, bT⟩) => hom (mapSpace.box ((rowShape l).map (lastVertex a)) ∂Δ[m].ι)
        (have := mono_rowShape_map l (lastVertex.{u} a); mapSpace.mono_box _ _) bT
    | .inr (.inr ⟨s, m, t⟩) => hom (mapSpace.box ((innerConst n).map (g s)) ∂Δ[m].ι)
        (have := hinner s; mapSpace.mono_box _ _)
        ((isTerminalPointDiagram (n + 1)).from _ ≫ t)
  have : ∀ i, Mono (F i).2.2.1.1 := fun i => (F i).2.2.1.2
  obtain ⟨Z, η, q, w, hη, hl, hrestrict⟩ :=
    exists_factorization_over b (fun i => (F i).2.2.1.1) (fun i => (F i).2.2.2)
  have hlift : ∀ i, ∀ a : (F i).1 ⟶ Z, a ≫ q = (F i).2.2.1.1 ≫ (F i).2.2.2 →
      ∃ l, (F i).2.2.1.1 ≫ l = a ∧ l ≫ q = (F i).2.2.2 := hl
  have hcell : IsCellwiseFibration q :=
    ⟨fun c m k => ⟨fun {a bT} sq =>
      let ⟨l, h₁, h₂⟩ := hlift (.inl (.inl ⟨c, m, k, bT⟩)) a sq.w
      CommSq.HasLift.mk' ⟨l, h₁, h₂⟩⟩,
    fun c m k => ⟨fun {a bT} sq =>
      let ⟨l, h₁, h₂⟩ := hlift (.inl (.inr ⟨c, m, k, bT⟩)) a sq.w
      CommSq.HasLift.mk' ⟨l, h₁, h₂⟩⟩⟩
  have hq : IsRightFibration q := ⟨hcell.isInjectiveFibration hB.kanComplex_obj, fun l a => by
    rw [RestrictsTrivially, SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine hasLiftingProperty_relativeRestriction_of_box q _ _ ⟨fun {x bT} sq => ?_⟩
    obtain ⟨L, h₁, h₂⟩ := hlift (.inr (.inl ⟨l, a, m, bT⟩)) x sq.w
    exact CommSq.HasLift.mk' ⟨L, h₁, h₂⟩⟩
  refine ⟨Z, η, q, w, hη, hq, fun s t => ?_, fun {E} p hp hp' => hrestrict p fun i => ?_⟩
  · rw [← isWeakEquivalence_precomp_innerConst_iff]
    refine .of_rlp ?_
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine mapSpace.hasLiftingProperty_of_box _ _ fun x => ?_
    have hx : (x ≫ pullback.fst q t) ≫ q = mapSpace.box ((innerConst n).map (g s)) ∂Δ[m].ι ≫
        (isTerminalPointDiagram (n + 1)).from _ ≫ t := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ t) ((isTerminalPointDiagram (n + 1)).hom_ext _ _)
    obtain ⟨L, h₁, h₂⟩ := hlift (.inr (.inr ⟨s, m, t⟩)) _ hx
    refine ⟨pullback.lift L ((isTerminalPointDiagram (n + 1)).from _) h₂, pullback.hom_ext ?_
      ((isTerminalPointDiagram (n + 1)).hom_ext _ _)⟩
    rw [Category.assoc, pullback.lift_fst]
    exact h₁
  · match i with
    | .inl (.inl ⟨c, m, k, bT⟩) =>
      have := hbox c m k
      exact (RestrictsTrivially.of_levelwise hp.isInjectiveFibration fun j => .of_anodyne
        (mapSpace.anodyneExtensions_box_app _ (horn_ι_mem_J (m + 1) k) j)).rlp_restrictOver rfl
    | .inl (.inr ⟨c, m, k, bT⟩) =>
      have := hprod c m k
      exact (RestrictsTrivially.of_levelwise hp.isInjectiveFibration fun j => .of_anodyne
        ((SSet.anodyneExtensions.horn_ι.{u} k).whiskerLeft _)).rlp_restrictOver rfl
    | .inr (.inl ⟨l, a, m, bT⟩) =>
      have := mono_rowShape_map l (lastVertex.{u} a)
      exact ((hp.lastVertex l a).box hp.isInjectiveFibration hB ∂Δ[m].ι).rlp_restrictOver rfl
    | .inr (.inr ⟨s, m, t⟩) =>
      have := hinner s
      have hπ := hp.isInjectiveFibration.of_isPullback (IsPullback.of_hasPullback p t)
      exact rlp_restrictOver_of_fibre p t ((restrictsTrivially_toPoint hπ
        ((isWeakEquivalence_precomp_innerConst_iff _ _).2 (hp' s t))).box hπ
          isInjectivelyFibrant_pointDiagram ∂Δ[m].ι)

end HigherFusion.Condensation
