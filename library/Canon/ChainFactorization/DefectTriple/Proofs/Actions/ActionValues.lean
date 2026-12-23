/-
Pairs of a family of module and algebra colours and an object, reached from single colours.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.SectionDetection
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitFamilies

/-!
# The values of a functor of two variables on left modules

Pushing forward from its splitting reaches every family of colours of left modules, and a split
family paired with an object has, along an inert partition, the pairs of its single colours: each
is the module colour or has no module colour.  So a property of pairs that passes along pairs of
coCartesian edges and along jointly invertible transports holds everywhere when it holds at the
module colour and at the families of algebra colours.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19 and 4.2.1.4.

## Main results

* `FieldTheoryResults.DefectTriple.forall_modulePairs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.LocalizationExistence ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} (p : E ⟶ NFin.{u})

/-- The pairs of coCartesian edges. -/
abbrev coCartesianEdgePairs : Set ((nerve ModuleFamily.{u} ⊗ E) _⦋1⦌) :=
  {e | IsCoCartesianEdge moduleEnvelope e.1 ∧ IsCoCartesianEdge p e.2}

/-- The projection to a member smashed with the identity. -/
def rhoSmash (m l : ℕ) (j : Fin m) : FinPtd.of.{u} (m * l) ⟶ FinPtd.of (1 * l) :=
  FinPtd.smash.{u}.map ((FinPtd.rho.{u} m j, 𝟙 (FinPtd.of.{u} l)) :
    (FinPtd.of.{u} m, FinPtd.of.{u} l) ⟶ (FinPtd.of 1, FinPtd.of l))

/-- Its value at a point. -/
theorem rhoSmash_apply (m l : ℕ) (i j : Fin m) (y : Fin l) :
    rhoSmash.{u} m l i (finProdFinEquiv (j, y) : Fin (m * l)) =
      if j = i then some (finProdFinEquiv ((0 : Fin 1), y) : Fin (1 * l)) else none := by
  change ((FinPtd.rho.{u} m i (finProdFinEquiv.symm (finProdFinEquiv (j, y))).1).bind fun x =>
    (some (finProdFinEquiv.symm (finProdFinEquiv (j, y))).2).map fun y' =>
      finProdFinEquiv (x, y')) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : j = i <;> simp [FinPtd.rho, h]

/-- A smashed projection to a member is inert. -/
theorem isInert_rhoSmash (m l : ℕ) (i : Fin m) : FinPtd.IsInert (rhoSmash.{u} m l i) := by
  intro (z : Fin (1 * l))
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain rfl : x = 0 := Subsingleton.elim _ _
  refine ⟨(finProdFinEquiv (i, y) : Fin (m * l)),
    (rhoSmash_apply m l i i y).trans (if_pos rfl), ?_⟩
  intro (w : Fin (m * l)) hw
  obtain ⟨⟨j, y'⟩, rfl⟩ := finProdFinEquiv.surjective w
  rw [rhoSmash_apply] at hw
  by_cases hj : j = i
  · rw [if_pos hj] at hw
    rw [(Prod.mk.inj (finProdFinEquiv.injective (Option.some.inj hw))).2, hj]
  · rw [if_neg hj] at hw
    exact absurd hw nofun

/-- Every point survives exactly one smashed projection. -/
theorem existsUnique_rhoSmash (m l : ℕ) (z : Fin (m * l)) :
    ∃! i : ULift.{u} (Fin m), rhoSmash.{u} m l i.down z ≠ none := by
  obtain ⟨⟨j, y⟩, rfl⟩ := finProdFinEquiv.surjective z
  refine ⟨⟨j⟩, fun h => ?_, fun i hi => ?_⟩
  · rw [rhoSmash_apply, if_pos rfl] at h
    exact Option.some_ne_none _ h
  · by_contra hne
    exact hi ((rhoSmash_apply m l i.down j y).trans
      (if_neg fun e => hne (ULift.ext _ _ e.symm)))

variable {p} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- Edges over an inert partition have jointly invertible transports. -/
theorem isEquivalence_pi_lift_of_edges {K : Type u} {m : ℕ} {k : K → ℕ}
    {α : ∀ c, FinPtd.of.{u} m ⟶ FinPtd.of (k c)} (hα : ∀ c, FinPtd.IsInert (α c))
    (hpart : ∀ j : Fin m, ∃! c, α c j ≠ none) {s : NFin.{u} _⦋0⦌} {t : K → NFin.{u} _⦋0⦌}
    (hs : s = NFin.pt m) (ht : ∀ c, t c = NFin.pt (k c)) (ε : ∀ c, Edge s (t c))
    (hε : ∀ c, (ε c).edge = (nerve.edgeMk (α c)).edge)
    {G : ∀ c, (fibre q s : SSet.{u}) ⟶ fibre q (t c)}
    (hG : ∀ c, IsAssociatedFunctor q (ε c) (G c)) : IsEquivalence (Pi.lift G) := by
  subst hs
  obtain rfl : t = fun c => NFin.pt (k c) := funext ht
  exact isEquivalence_pi_lift_of_partition hα hpart fun c =>
    (show ε c = nerve.edgeMk (α c) from Edge.ext (hε c)) ▸ hG c

/-- The edge of a morphism of families beside an object lies over the smashed map of indices. -/
theorem smashProj_app_pairEdge {X Y : ModuleFamily.{u}} (f : X ⟶ Y) (c : E _⦋0⦌) {l : ℕ}
    (hc : p.app _ c = NFin.pt l) :
    (smashProj moduleEnvelope p).app _ (pairEdge (nerve.edgeMk f) (Edge.id c)).edge =
      (nerve.edgeMk (FinPtd.smash.{u}.map ((f.1.2, 𝟙 (FinPtd.of.{u} l)) :
        (ModuleFamily.indexFunctor.obj X, FinPtd.of.{u} l) ⟶
          (ModuleFamily.indexFunctor.obj Y, FinPtd.of l)))).edge := by
  have h : p.app _ (E.σ 0 c) = NFin.σ 0 (NFin.pt l) := by rw [σ_naturality_apply, hc]
  change (smashNFin.app _ (moduleEnvelope.app _ (nerve.edgeMk f).edge, p.app _ (E.σ 0 c))) = _
  rw [h]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg FinPtd.smash.{u}.map
    (Prod.ext rfl ((NFin.pt.{u} l : ComposableArrows FinPtd.{u} 0).map_id 0))

/-- **A property of pairs given at the module colour and at the families of algebra colours
holds everywhere** when it passes along coCartesian pairs and jointly invertible transports. -/
theorem forall_modulePairs (hp : InnerFibration p)
    {P : (nerve ModuleFamily.{u} ⊗ E) _⦋0⦌ → Prop}
    (halg : ∀ (X : hasNoModulePoint.{u}.FullSubcategory) (c : E _⦋0⦌),
      P (nerveEquiv.symm X.obj, c))
    (hmod : ∀ c, P (nerveEquiv.symm ModuleFamily.module, c))
    (hpush : ∀ {v w} (φ : Edge v w), φ.edge ∈ coCartesianEdgePairs p → P v → P w)
    (hsegal : ∀ {K : Type u} {v} {a : K → (nerve ModuleFamily.{u} ⊗ E) _⦋0⦌}
      (φ : ∀ i, Edge v (a i)), (∀ i, (φ i).edge ∈ coCartesianEdgePairs p) →
      (∀ G, (∀ i, IsAssociatedFunctor q ((φ i).map (smashProj moduleEnvelope p)) (G i)) →
        IsEquivalence (Pi.lift G)) → (∀ i, P (a i)) → P v)
    (v : (nerve ModuleFamily.{u} ⊗ E) _⦋0⦌) : P v := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨x, c⟩ := v
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  have hid : IsCoCartesianEdge p (Edge.id c).edge := isCoCartesianEdge_σ (p := p) hp _
  refine hpush (v := (nerveEquiv.symm (split.obj X).obj, c))
    (pairEdge (nerve.edgeMk (splitCounit.app X)) (Edge.id c))
    ⟨isCoCartesianEdge_splitCounit X, hid⟩ ?_
  generalize split.obj X = Y
  let l := (nerveEquiv (p.app _ c)).card
  have hc : p.app _ c = NFin.pt l := ComposableArrows.ext₀ rfl
  classical
  have key : ∀ j : Fin Y.obj.card, ∃ (Z : ModuleFamily.{u}) (f : Y.obj ⟶ Z),
      Z.card = 1 ∧ IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) ∧
      ((nerve.edgeMk (FinPtd.smash.{u}.map ((f.1.2, 𝟙 (FinPtd.of.{u} l)) :
        (ModuleFamily.indexFunctor.obj Y.obj, FinPtd.of.{u} l) ⟶
          (ModuleFamily.indexFunctor.obj Z, FinPtd.of l)))).edge =
        (nerve.edgeMk (rhoSmash.{u} Y.obj.card l j)).edge) ∧
      P (nerveEquiv.symm Z, c) := fun j => by
    by_cases hj : (Y.member.symm j) ∈ Y.obj.points.2
    · have e : (toModule Y hj).hom.1.2 = FinPtd.rho.{u} Y.obj.card j := funext fun a =>
        if_congr (by rw [Equiv.apply_symm_apply]) rfl rfl
      refine ⟨_, (toModule Y hj).hom, rfl, isCoCartesianEdge_toModule Y hj, ?_, hmod c⟩
      rw [e]
      rfl
    · let α : Fin Y.obj.card → Option (Fin 1) := FinPtd.rho.{u} Y.obj.card j
      have hα : ∀ a, (α a).isSome → a = j := fun a ha => by
        by_contra hne
        simp [α, FinPtd.rho, hne] at ha
      let W := ModuleFamily.pushforward Y.obj α
      have hW : hasNoModulePoint W := Set.eq_empty_iff_forall_notMem.2 fun t ht => hj (by
        have e := hα _ ((Fintype.equivFin (ModuleFamily.Kept Y.obj α)).symm t).2
        rw [← e, show Y.member.symm (Y.obj.index _) = _ from Equiv.symm_apply_apply Y.member _]
        exact ht)
      exact ⟨W, ModuleFamily.toPushforward Y.obj α, rfl,
        ModuleFamily.isCoCartesianEdge_toPushforward _ _, rfl, halg ⟨W, hW⟩ c⟩
  choose Z f hZ hf hρ hPZ using key
  refine hsegal (K := ULift.{u} (Fin Y.obj.card))
    (fun i => pairEdge (nerve.edgeMk (f i.down)) (Edge.id c)) (fun i => ⟨hf i.down, hid⟩)
    (fun G hG => ?_) fun i => hPZ i.down
  refine isEquivalence_pi_lift_of_edges (m := Y.obj.card * l) (k := fun _ => 1 * l)
    (α := fun i => rhoSmash Y.obj.card l i.down) (fun i => isInert_rhoSmash _ _ _)
    (existsUnique_rhoSmash _ _) ?_ (fun i => ?_) _ (fun i => ?_) hG
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ (congrArg (fun k => FinPtd.of.{u} (k * l)) (hZ i.down))
  · exact (smashProj_app_pairEdge _ c hc).trans (hρ i.down)

end FieldTheoryResults.DefectTriple

end
