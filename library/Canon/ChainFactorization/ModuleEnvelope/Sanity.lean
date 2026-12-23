import Canon.ChainFactorization.ModuleEnvelope
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeSegal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Tests for the envelope of the left module operad

The objects of the envelope over `⟨1⟩`, its coCartesian edges and the order of multiplication.  It is
symmetric monoidal, the operad maps to it and generates it, and its objects are those of the pullback
`SSet.symmetricMonoidalEnvelope`.
-/

namespace ChainFactorization

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

/-! ### The envelope -/

/-- An object lies over the number of its members. -/
theorem moduleEnvelope_app_vertex (X : ModuleFamily.{u}) :
    moduleEnvelope.app (op ⦋0⦌) (ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌) =
      (ComposableArrows.mk₀ (FinPtd.of.{u} X.card) : NFin.{u} _⦋0⦌) :=
  ComposableArrows.ext₀ rfl

/-- An edge lies over the pointed map of its indices. -/
theorem moduleEnvelope_app_edge {X Y : ModuleFamily.{u}} (f : X ⟶ Y) :
    moduleEnvelope.app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve ModuleFamily.{u}) _⦋1⦌) =
      (ComposableArrows.mk₁ (ModuleFamily.indexFunctor.map f) :
        NFin.{u} _⦋1⦌) :=
  nerveMap_app_mk₁ (F := ModuleFamily.indexFunctor) f

/-- A member may hold several points: two algebra colours side by side in one member. -/
theorem exists_member_two_points :
    ∃ (X : ModuleFamily.{u}) (i j : Fin X.points.1), i ≠ j ∧ X.index i = X.index j :=
  ⟨⟨1, leftModuleOperad.Pair.mk 2 ∅, fun _ => 0⟩, (0 : Fin 2), (1 : Fin 2), by decide, rfl⟩

/-- The module colour has one marked point and the algebra colour one unmarked point: no
morphism from the module to the algebra keeps the point. -/
theorem map_module_algebra (f : ModuleFamily.module.{u} ⟶ ModuleFamily.algebra) :
    f.1.1.map (0 : Fin 1) = none := by
  cases h : f.1.1.map (0 : Fin 1) with
  | none => rfl
  | some j => exact (f.1.1.mem_of_map_eq (Set.mem_univ _) h).elim

/-- A point that a morphism keeps goes into the member to which its own member goes. -/
theorem map_index {X Y : ModuleFamily.{u}} (f : X ⟶ Y) (i : Fin X.points.1) (j : Fin Y.points.1)
    (h : f.1.1.map i = some j) : f.1.2 (X.index i) = some (Y.index j) :=
  (f.2 i).trans (by rw [h]; rfl)

/-- The algebra has no map to the unit over the identity: a morphism that drops a point drops the
member in which it lies. -/
theorem indexFunctor_map_algebra_unit_ne_id
    (f : (⟨1, leftModuleOperad.Pair.mk 1 ∅, fun _ => 0⟩ : ModuleFamily.{u}) ⟶
      ⟨1, leftModuleOperad.Pair.mk 0 ∅, fun i => i.elim0⟩) :
    ModuleFamily.indexFunctor.map f ≠ 𝟙 (FinPtd.of 1) := fun hf => by
  cases h : f.1.1.map (0 : Fin 1) with
  | none =>
    have h0 : f.1.2 (0 : Fin 1) = none := (f.2 (0 : Fin 1)).trans (by rw [h]; rfl)
    exact Option.some_ne_none _ ((congrFun hf (0 : Fin 1)).symm.trans h0)
  | some j => exact Fin.elim0 j

/-- Putting families side by side or grouping their points is coCartesian, and so is the
projection of an algebra and module pair to the algebra. -/
theorem isCoCartesianEdge_regroup_and_toAlgebra (X : ModuleFamily.{u}) {k : ℕ}
    (α : Fin X.card → Fin k) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (ModuleFamily.regroup X α)) ∧
      IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ ModuleFamily.toAlgebra.{u}) :=
  ⟨ModuleFamily.isCoCartesianEdge_regroup X α, ModuleFamily.isCoCartesianEdge_toAlgebra⟩

/-- The action, a morphism over the identity, is not coCartesian: the tensor product of the
algebra and the module is not the module. -/
theorem not_isCoCartesianEdge_act :
    ¬ IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ ModuleFamily.act.{u}) := by
  intro h
  obtain ⟨g, ⟨-, hg⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor
    ModuleFamily.act.{u}).1 h (𝟙 ModuleFamily.algebraModule.{u})
      (some : Fin 1 → Option (Fin 1)) (funext fun (a : Fin 1) =>
        congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  have h0 := congrArg (fun f => f.1.1.map (0 : Fin 2)) hg
  have h1 := congrArg (fun f => f.1.1.map (1 : Fin 2)) hg
  change g.1.1.map (0 : Fin 1) = some (0 : Fin 2) at h0
  change g.1.1.map (0 : Fin 1) = some (1 : Fin 2) at h1
  exact absurd (Option.some_injective _ (h0.symm.trans h1)) (show (0 : Fin 2) ≠ 1 by decide)

/-- The two orders of two algebra elements give two multiplications. -/
theorem exists_two_multiplications :
    ∃ f g : (⟨1, leftModuleOperad.Pair.mk 2 ∅, fun _ => 0⟩ : ModuleFamily.{u}) ⟶
        ModuleFamily.algebra,
      f.1.1.fibre (0 : Fin 1) = [(0 : Fin 2), 1] ∧
        g.1.1.fibre (0 : Fin 1) = [(1 : Fin 2), 0] := by
  have hh : ∀ l : List (Fin 2), l.Nodup → (∀ i, i ∈ l) → leftModuleOperad.Pair.IsHom
      (leftModuleOperad.Pair.mk 2 ∅) (leftModuleOperad.Pair.mk 1 ∅)
      ((fun _ => some (0 : Fin 1)), (fun _ => l : Fin 1 → List (Fin 2))) := fun l hl hm =>
    ⟨fun _ => hl, fun i (j : Fin 1) => ⟨fun _ => congrArg some (Subsingleton.elim _ _),
      fun _ => hm i⟩, fun _ h => h.elim, fun _ h => h.elim⟩
  exact ⟨⟨(⟨_, hh [0, 1] (by decide) (by decide)⟩, fun _ => some (0 : Fin 1)), fun _ => rfl⟩,
    ⟨(⟨_, hh [1, 0] (by decide) (by decide)⟩, fun _ => some (0 : Fin 1)), fun _ => rfl⟩, rfl, rfl⟩

/-- The envelope of `LM` is a symmetric monoidal ∞-category: every pointed map lifts to a
coCartesian edge, the partial maps too, and a family is the tuple of its members. -/
theorem isCoCartesianFibration_and_isSymmetricMonoidal :
    IsCoCartesianFibration moduleEnvelope.{u} ∧ IsSymmetricMonoidal moduleEnvelope.{u} := by
  refine ⟨ModuleFamily.isCoCartesianFibration_moduleEnvelope,
    ⟨ModuleFamily.isCoCartesianFibration_moduleEnvelope, fun n => ?_⟩⟩
  refine ⟨fun i => ModuleFamily.Members.pushMap.{u} (m := n) (k := 1) (FinPtd.rho.{u} n i),
    fun i => ModuleFamily.Members.isAssociatedFunctor_pushMap _, ?_⟩
  have := ModuleFamily.Members.isEquivalence_membersFunctor.{u} n
  have := isIso_pi_lift_nerveMap_eval (fun _ : Fin n => ModuleFamily.Members.{u} 1)
  have h2 : (Limits.Pi.lift fun i : Fin n =>
      ModuleFamily.Members.pushMap.{u} (m := n) (k := 1) (FinPtd.rho.{u} n i)) =
        (ModuleFamily.Members.fibreIso.{u} n).inv ≫
          nerveMap (ModuleFamily.Members.membersFunctor.{u} n) ≫
          (asIso (Limits.Pi.lift fun i =>
              nerveMap (Pi.eval (fun _ : Fin n => ModuleFamily.Members.{u} 1) i)) ≪≫
            Limits.Pi.mapIso fun _ : Fin n => ModuleFamily.Members.fibreIso.{u} 1).hom := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    rw [Limits.Pi.lift_π]
    simp [ModuleFamily.Members.pushMap]
    rfl
  rw [h2]
  exact (EquivalenceSanity.isEquivalence_nerveMap
    (ModuleFamily.Members.membersFunctor.{u} n).asEquivalence).iso_comp_iso
      (ModuleFamily.Members.fibreIso.{u} n).symm _

/-- An object of `LM` as the family of its points, one in each member. -/
def operadUnit : leftModuleOperad.Pair ⥤ ModuleFamily.{0} where
  obj P := ⟨P.1, P, id⟩
  map f := ⟨(f, f.map), fun _ => Option.map_id'.symm⟩

/-- The operad maps to its envelope by a map of operads, so that a symmetric monoidal functor on
the envelope restricts to an algebra, and it generates the envelope: every family is the target of
a coCartesian edge from the family of its points. -/
theorem isOperadMap_operadUnit_and_generates {V : SSet.{0}} (q : V ⟶ NFin.{0})
    (F : nerve ModuleFamily.{0} ⟶ V) (hF : IsSymMonFunctor moduleEnvelope q F) :
    IsOperadMap InfinityCat.leftModuleOperad moduleEnvelope (nerveMap operadUnit) ∧
      IsOperadMap InfinityCat.leftModuleOperad q (nerveMap operadUnit ≫ F) ∧
      ∀ X : ModuleFamily.{0}, ∃ f : operadUnit.obj X.points ⟶ X,
        IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) := by
  have h : IsOperadMap InfinityCat.leftModuleOperad moduleEnvelope (nerveMap operadUnit) := by
    refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
    obtain ⟨P, Q, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hi : ∀ j, ∃! i, f.map i = some j := he.1
    have h1 : ∀ j, ∃ i, f.fibre j = [i] := fun j => by
      obtain ⟨i, hi, huniq⟩ := hi j
      have hm := (f.mem_fibre i j).2 hi
      have hn := f.nodup_fibre j
      have hall : ∀ a ∈ f.fibre j, a = i := fun a ha => huniq a ((f.mem_fibre a j).1 ha)
      rcases hl : f.fibre j with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rw [hl] at hm hn hall
      · exact absurd hm List.not_mem_nil
      · exact ⟨a, rfl⟩
      · exact absurd ((hall a List.mem_cons_self).trans
          (hall b (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
            (fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self))
    choose ι hι using h1
    rw [nerveMap_app_mk₁]
    exact ModuleFamily.isCoCartesianEdge_of_fibre_singleton (operadUnit.map f) ι hι
  exact ⟨h, ⟨by rw [Category.assoc, hF.1, h.1], fun e he => ⟨by
      have h' := (h.2 e he).1
      rw [← hF.1] at h'
      exact h', hF.2 _ (h.2 e he).2⟩⟩,
    fun X => ⟨ModuleFamily.regroup (operadUnit.obj X.points) X.index,
      ModuleFamily.isCoCartesianEdge_regroup _ _⟩⟩

/-- A symmetric monoidal functor from the envelope into a join-semilattice is determined by its
restriction to the operad, as the universal property of the envelope asks. -/
theorem eq_of_operadUnit_comp_eq {L : Type} [SemilatticeSup L] [OrderBot L]
    (F G : nerve ModuleFamily.{0} ⟶ nerve (JoinFam L))
    (hF : IsSymMonFunctor moduleEnvelope (JoinFam.proj L) F)
    (hG : IsSymMonFunctor moduleEnvelope (JoinFam.proj L) G)
    (h : nerveMap operadUnit ≫ F = nerveMap operadUnit ≫ G) : F = G := by
  refine JoinFam.hom_ext (hF.1.trans hG.1.symm) fun a => ?_
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective a
  let f := ModuleFamily.regroup (operadUnit.obj X.points) X.index
  obtain ⟨A, B, g, hg⟩ := ComposableArrows.mk₁_surjective (F.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  obtain ⟨A', B', g', hg'⟩ := ComposableArrows.mk₁_surjective (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  have hc := hF.2 _ (ModuleFamily.isCoCartesianEdge_regroup (operadUnit.obj X.points) X.index)
  have hc' := hG.2 _ (ModuleFamily.isCoCartesianEdge_regroup (operadUnit.obj X.points) X.index)
  rw [hg] at hc
  rw [hg'] at hc'
  have src : ∀ (H : nerve ModuleFamily.{0} ⟶ nerve (JoinFam L)),
      (nerve (JoinFam L)).δ 1 (H.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        (nerveMap operadUnit ≫ H).app (op ⦋0⦌)
          (ComposableArrows.mk₀ X.points : (nerve leftModuleOperad.Pair) _⦋0⦌) := fun H =>
    (δ_naturality_apply H 1 _).symm.trans (congrArg (H.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have tgt : ∀ (H : nerve ModuleFamily.{0} ⟶ nerve (JoinFam L)),
      H.app (op ⦋0⦌) (ComposableArrows.mk₀ X : (nerve ModuleFamily.{0}) _⦋0⦌) =
        (nerve (JoinFam L)).δ 0 (H.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := fun H =>
    (congrArg (H.app (op ⦋0⦌)) (show (ComposableArrows.mk₀ X : (nerve ModuleFamily.{0}) _⦋0⦌) =
      (nerve ModuleFamily.{0}).δ 0 (ComposableArrows.mk₁ f) from ComposableArrows.ext₀ rfl)).trans
      (δ_naturality_apply H 0 (ComposableArrows.mk₁ f : (nerve ModuleFamily.{0}) _⦋1⦌))
  have h₁ := (src F).trans ((congrArg (fun φ => φ.app (op ⦋0⦌)
    (ComposableArrows.mk₀ X.points : (nerve leftModuleOperad.Pair) _⦋0⦌)) h).trans (src G).symm)
  rw [hg, hg'] at h₁
  obtain rfl : A = A' := congrArg (fun z : ComposableArrows (JoinFam L) 0 => z.obj 0) h₁
  have hp := congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (hF.1.trans hG.1.symm)
  change (JoinFam.proj L).app _ (F.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
    (JoinFam.proj L).app _ (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) at hp
  rw [hg, hg'] at hp
  obtain ⟨e₁, e₂, he⟩ := (mk₁_eq_mk₁_iff _ _).1
    ((nerveMap_app_mk₁ (F := JoinFam.index L) g).symm.trans
      (hp.trans (nerveMap_app_mk₁ (F := JoinFam.index L) g')))
  obtain ⟨k, x⟩ := B
  obtain ⟨k', x'⟩ := B'
  obtain rfl : k = k' := congrArg ULift.down e₂
  have he' : g.1 = g'.1 := by
    have e1 : eqToHom e₁ = 𝟙 _ := rfl
    have e2 : eqToHom e₂.symm = 𝟙 _ := rfl
    exact he.trans ((congrArg₂ (fun a b => a ≫ (JoinFam.index L).map g' ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  rw [tgt F, tgt G, hg, hg']
  refine ComposableArrows.ext₀ (congrArg (JoinFam.mk k) (funext fun b => ?_))
  refine le_antisymm ((JoinFam.le_push_of_isCoCartesianEdge g hc b).trans
    (JoinFam.push_le _ _ fun a ha => g'.2 a b (he' ▸ ha))) ?_
  exact (JoinFam.le_push_of_isCoCartesianEdge g' hc' b).trans
    (JoinFam.push_le _ _ fun a ha => g.2 a b (he'.symm ▸ ha))

/-! ### The envelope as a pullback -/

/-- `LM` over the nerve of pointed finite sets with pointed maps. -/
def lmFinPointed : nerve leftModuleOperad.Pair ⟶ finPointedNerve.{0} :=
  InfinityCat.leftModuleOperad ≫ nfinIso.{0}.hom

/-- The pointed map of the indices of a family, as an edge. -/
def indexEdge (X : ModuleFamily.{0}) : finPointedNerve.{0} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (FinPointed.ofPartial fun i => some (X.index i)))

/-- The pointed map of the indices of a family is active. -/
theorem isActive_indexEdge (X : ModuleFamily.{0}) :
    IsActiveOver (𝟙 finPointedNerve.{0}) (indexEdge X) := by
  rintro (_ | i) hi
  · rfl
  · exact absurd (show some (X.index i) = none from hi) (Option.some_ne_none _)

/-- The object of the envelope of `LM` given by a family. -/
def envelopeVertex (X : ModuleFamily.{0}) : (symmetricMonoidalEnvelope lmFinPointed) _⦋0⦌ :=
  ArrowVertex.pullbackMk (f := lmFinPointed) (g := Subcomplex.ι _ ≫ evalArrow _ 0)
    (ComposableArrows.mk₀ X.points)
    (⟨ArrowVertex.ofEdge (indexEdge X), ArrowVertex.mem_largestWith_zero.2
      ((ArrowVertex.edgeOfArrowVertex_ofEdge (indexEdge X)).symm ▸ isActive_indexEdge X)⟩ :
      (activeArrowCategory (𝟙 finPointedNerve.{0})).toSSet _⦋0⦌)
    ((show lmFinPointed.app (op ⦋0⦌) (ComposableArrows.mk₀ X.points) =
        finPointedNerve.{0}.δ 1 (indexEdge X) from ULift.ext _ _ (ComposableArrows.ext₀ rfl)).trans
      ((congrArg (finPointedNerve.{0}.δ 1)
          (ArrowVertex.edgeOfArrowVertex_ofEdge (indexEdge X))).symm.trans
        (ArrowVertex.evalAt_zero_app (ArrowVertex.ofEdge (indexEdge X))).symm))

/-- The object of `LM` under the object given by a family is its object of points. -/
theorem envelopeVertex_fst (X : ModuleFamily.{0}) :
    (Limits.pullback.fst lmFinPointed (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌)
        (envelopeVertex X) =
      ComposableArrows.mk₀ X.points :=
  ArrowVertex.fst_pullbackMk _ _ _

/-- The arrow of the object given by a family is the map of its indices. -/
theorem envelopeVertex_edge (X : ModuleFamily.{0}) :
    edgeOfArrowVertex ((Limits.pullback.snd lmFinPointed
      (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) (envelopeVertex X)).1 = indexEdge X :=
  (congrArg (fun b : (activeArrowCategory (𝟙 finPointedNerve.{0})).toSSet _⦋0⦌ =>
    edgeOfArrowVertex b.1) (ArrowVertex.snd_pullbackMk (f := lmFinPointed)
      (g := Subcomplex.ι _ ≫ evalArrow _ 0) _ _ _)).trans (ArrowVertex.edgeOfArrowVertex_ofEdge _)

/-- The objects of `moduleEnvelope` are those of the envelope of `LM` as a pullback, over the
same pointed finite sets. -/
theorem bijective_envelopeVertex :
    Function.Bijective envelopeVertex ∧ ∀ X : ModuleFamily.{0},
      (symmetricMonoidalEnvelope.proj lmFinPointed).app _ (envelopeVertex X) =
        nfinIso.hom.app _ (moduleEnvelope.app (op ⦋0⦌) (ComposableArrows.mk₀ X)) := by
  refine ⟨⟨fun X Y h => ?_, fun v => ?_⟩, fun X => ?_⟩
  · have h₁ := (envelopeVertex_fst X).symm.trans ((congrArg _ h).trans (envelopeVertex_fst Y))
    have h₂ : indexEdge X = indexEdge Y :=
      (envelopeVertex_edge X).symm.trans
        ((congrArg (fun w => edgeOfArrowVertex ((Limits.pullback.snd
            lmFinPointed (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) w).1) h).trans
          (envelopeVertex_edge Y))
    obtain ⟨n, P, i⟩ := X
    obtain ⟨m, Q, j⟩ := Y
    obtain rfl : P = Q := congrArg (fun F : ComposableArrows leftModuleOperad.Pair 0 => F.obj 0) h₁
    obtain rfl : n = m := congrArg (fun F : finPointedNerve.{0} _⦋1⦌ => (F.down.obj 1 : ℕ)) h₂
    have h₃ : ∀ a, (some (i a) : Option (Fin n)) = some (j a) := fun a => by
      have := ULift.up_inj.1 h₂
      have := Functor.congr_hom this (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      simp at this
      exact congrArg (fun g => g.hom.toFun (some a)) this
    exact congrArg _ (funext fun a => Option.some_injective _ (h₃ a))
  · obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective
      ((Limits.pullback.fst lmFinPointed (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) v)
    obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective
      (edgeOfArrowVertex ((Limits.pullback.snd lmFinPointed
        (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) v).1).down
    have hs : finPointedNerve.{0}.δ 1 (edgeOfArrowVertex ((Limits.pullback.snd lmFinPointed
        (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) v).1) = lmFinPointed.app _
          ((Limits.pullback.fst lmFinPointed (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) v) :=
      (ArrowVertex.evalAt_zero_app _).symm.trans
        (ArrowVertex.pullback_vertex_condition (f := lmFinPointed)
          (g := Subcomplex.ι _ ≫ evalArrow _ 0) v).symm
    have ha : a = FinPointed.of x.1 := by
      have := congrArg (fun F : finPointedNerve.{0} _⦋0⦌ => F.down.obj 0) hs
      rw [hx] at this
      exact (congrArg (fun F : ComposableArrows FinPointed 1 => F.obj 0) hf).symm.trans this
    subst ha
    have act : FinPointed.IsActive f := by
      have := ArrowVertex.mem_largestWith_zero.1 ((Limits.pullback.snd lmFinPointed
        (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) v).2
      change FinPointed.IsActive (edgeOfArrowVertex ((Limits.pullback.snd lmFinPointed
        (Subcomplex.ι _ ≫ evalArrow _ 0)).app (op ⦋0⦌) v).1).down.hom at this
      rw [hf] at this
      exact this
    have hne : ∀ i : Fin x.1, f.hom.toFun (some i) ≠ none := fun i hi =>
      Option.some_ne_none i (act (some i) hi)
    refine ⟨⟨b, x, fun i => (f.hom.toFun (some i)).get (Option.ne_none_iff_isSome.1 (hne i))⟩,
      ArrowVertex.pullback_vertex_ext ((envelopeVertex_fst _).trans hx.symm)
        (Subtype.ext (ArrowVertex.equivEdge.injective ((envelopeVertex_edge _).trans
          (ULift.ext _ _ (Eq.trans (congrArg ComposableArrows.mk₁ ?_) hf.symm)))))⟩
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => ?_))
    cases y with
    | none => exact f.hom.map_point.symm
    | some i => exact Option.some_get _
  · refine Eq.trans ?_ (ULift.ext (ULift.up (ComposableArrows.mk₀ (FinPointed.of X.card))) _
      (ComposableArrows.ext₀ rfl))
    refine (ArrowVertex.evalAt_one_app _).trans ?_
    exact (congrArg (finPointedNerve.{0}.δ 0) (envelopeVertex_edge X)).trans
      (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

end

end ChainFactorization
