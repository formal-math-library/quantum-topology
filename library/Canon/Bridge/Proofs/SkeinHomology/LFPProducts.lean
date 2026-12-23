/-
Universal functors of several variables on locally finitely presentable categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.PowerTensor
import Canon.Bridge.Proofs.SkeinHomology.LFPPair

/-!
# Products of locally finitely presentable categories

The universal functor of several variables of a finite family of locally finitely presentable
linear categories has a locally finitely presentable target and sends compact tuples to compact
objects, and a functor out of the target preserves compact objects as soon as it does so after
the universal functor on compact tuples.

## Main results

* `FactorizationHomology.Bridge.IsCompactlyUniversal`: these three properties.
* `FactorizationHomology.Bridge.exists_isUniversal_compact`: a universal functor with them.
* `FactorizationHomology.Bridge.IsUniversal.isCompactlyUniversal`: every universal functor has
  them.
-/

universe w

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type w} [CommRing k]

/-- A functor of several variables with a locally finitely presentable target which sends compact
tuples to compact objects, and on whose values at compact tuples compactness of the functors out
of the target is detected. -/
structure IsCompactlyUniversal {J : Type} {C : J → Pr.{w, w, w+1} k} {P : Pr.{w, w, w+1} k}
    (T : (∀ j, (C j).carrier) ⥤ P.carrier) : Prop where
  isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{w} P.carrier
  isFinitelyPresentable_obj : ∀ x, (∀ j, IsFinitelyPresentable.{w} (x j)) →
    IsFinitelyPresentable.{w} (T.obj x)
  detect : ∀ {E : Pr.{w, w, w+1} k} (G : P.carrier ⥤ E.carrier), Canon.IsCocontinuousLinear k G →
    (∀ x, (∀ j, IsFinitelyPresentable.{w} (x j)) → IsFinitelyPresentable.{w} (G.obj (T.obj x))) →
      G.IsCompact.{w}

variable (k) in
/-- Maps between modules are the natural maps between their points. -/
theorem linearNerve_ring_full_faithful :
    (Canon.linearNerve k (inducedFunctor fun _ : PUnit.{w + 1} => ModuleCat.of k k)).Full ∧
      (Canon.linearNerve k
        (inducedFunctor fun _ : PUnit.{w + 1} => ModuleCat.of k k)).Faithful := by
  let P := InducedCategory (ModuleCat.{w} k) fun _ : PUnit.{w + 1} => ModuleCat.of k k
  refine ⟨⟨fun {V W} τ => ?_⟩, ⟨fun {V W f g} h => ?_⟩⟩
  · let x : Pᵒᵖ := op PUnit.unit
    let f : V →ₗ[k] W :=
      { toFun := fun v => ((τ.app x).hom (ringPoint V v)).hom (1 : k)
        map_add' := fun v v' => by
          rw [show ringPoint V (v + v') = ringPoint V v + ringPoint V v' by ext; simp]
          exact congrArg (fun u : ModuleCat.of k k ⟶ W => u.hom (1 : k)) ((τ.app x).hom.map_add _ _)
        map_smul' := fun r v => by
          rw [show ringPoint V (r • v) = r • ringPoint V v by ext; simp]
          exact congrArg (fun u : ModuleCat.of k k ⟶ W => u.hom (1 : k))
            ((τ.app x).hom.map_smul r _) }
    refine ⟨ModuleCat.ofHom f, NatTrans.ext (funext fun z => ModuleCat.hom_ext
      (LinearMap.ext fun u => ?_))⟩
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change f (u.hom (1 : k)) = ((τ.app z).hom u).hom (1 : k)
    exact congrArg (fun v : ModuleCat.of k k ⟶ V => ((τ.app x).hom v).hom (1 : k))
      (ringPoint_hom_one u)
  · refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    have h' : ringPoint V v ≫ f = ringPoint V v ≫ g :=
      congrArg (fun τ => (τ.app (op (PUnit.unit : P))).hom (ringPoint V v)) h
    rw [ringPoint_comp, ringPoint_comp] at h'
    simpa using congrArg (fun u : ModuleCat.of k k ⟶ W => u.hom (1 : k)) h'

/-- The ring is the empty tuple, and it generates. -/
theorem isCompactlyUniversal_const_moduleCat (J : Type) [IsEmpty J]
    (C : J → Pr.{w, w, w+1} k) [IsLocallyPresentable.{w} (ModuleCat.{w} k)] :
    IsCompactlyUniversal (P := ⟨ModuleCat.{w} k⟩)
      ((Functor.const (∀ j, (C j).carrier)).obj (ModuleCat.of k k)) where
  isLocallyFinitelyPresentable := PrTensor.isLocallyFinitelyPresentable_moduleCat.{w} k
  isFinitelyPresentable_obj _ _ := PrTensor.isFinitelyPresentable_moduleCat_self k
  detect {E} G hG h d hd := by
    obtain ⟨_, _, _⟩ := hG
    have := hasColimitsOfSize_carrier E
    have : IsLocallyFinitelyPresentable.{w} (ModuleCat.{w} k) :=
      PrTensor.isLocallyFinitelyPresentable_moduleCat.{w} k
    obtain ⟨ℬ, _, j, _, _, _, -, -⟩ := exists_compact_dense (ModuleCat.{w} k)
    have : G.IsLeftAdjoint := Canon.isLeftAdjoint_of_isDense j G
    obtain ⟨_, _⟩ := linearNerve_ring_full_faithful k
    exact isFinitelyPresentable_map_of_linearNerve k
      (inducedFunctor fun _ : PUnit.{w + 1} => ModuleCat.of k k)
      (fun _ => h isEmptyElim isEmptyElim) hd

/-- Components moved along an equality of indices keep their compactness. -/
theorem isFinitelyPresentable_eqToEquivalence {I : Type} (C : I → Type (w + 1))
    [∀ i, Category.{w} (C i)] {a b : I} (h : a = b) {x : C a}
    (hx : IsFinitelyPresentable.{w} x) :
    IsFinitelyPresentable.{w} ((Pi.eqToEquivalence C h).functor.obj x) := by
  subst h
  exact hx

/-- **A universal functor of several variables with compact values**: every finite family of
locally finitely presentable categories has one. -/
theorem exists_isUniversal_compact (J : Type) [Finite J] [DecidableEq J]
    (C : J → Pr.{w, w, w+1} k) (hC : ∀ j, IsLocallyFinitelyPresentable.{w} (C j).carrier) :
    ∃ (P : Pr.{w, w, w+1} k) (T : (∀ j, (C j).carrier) ⥤ P.carrier),
      IsUniversal (piTests fun j => idTests (C j)) (idTests P) T ∧ IsCompactlyUniversal T := by
  revert C
  rename DecidableEq J => hdec
  revert hdec
  induction J using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro _ C hC
    classical
    obtain ⟨P, T, hT, hT'⟩ := ih (fun a => C (e a)) fun a => hC (e a)
    refine ⟨P, _, (IsUniversal.of_equivalence
      (Pi.equivalenceOfEquiv (fun b => (C b).carrier) e).symm
      fun D G => isTested_comap_iff e fun b => idTests (C b)).comp hT,
      hT'.isLocallyFinitelyPresentable, fun x hx => ?_,
      fun G hG h => hT'.detect G hG fun y hy => ?_⟩
    · exact hT'.isFinitelyPresentable_obj _ fun a => hx (e a)
    · let E₀ := Pi.equivalenceOfEquiv (fun b => (C b).carrier) e
      refine (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
        ((T ⋙ G).mapIso (E₀.unitIso.app y).symm) (h (E₀.functor.obj y) fun b => ?_)
      exact isFinitelyPresentable_eqToEquivalence (fun b => (C b).carrier) _ (hy _)
  | h_empty =>
    intro _ C _
    have := isLocallyPresentable_moduleCat k
    exact ⟨_, _, isUniversal_const_moduleCat _ C, isCompactlyUniversal_const_moduleCat _ C⟩
  | @h_option α _ ih =>
    intro hdec C hC
    classical
    obtain rfl : hdec = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
    obtain ⟨Q, T, hT, hT'⟩ := ih (fun i => C (some i)) fun i => hC (some i)
    obtain ⟨P, S, hS, hP, hSc, hSd⟩ :=
      exists_isUniversal_pair_compact (hC none) hT'.isLocallyFinitelyPresentable
    refine ⟨P, _, ((IsUniversal.of_equivalence (Pi.optionEquivalence fun o => (C o).carrier)
      fun D G => isTested_option_iff fun o => idTests (C o)).comp
        ((IsUniversal.id _).prod hT)).comp hS, hP,
      fun x hx => hSc _ _ (hx none) (hT'.isFinitelyPresentable_obj _ fun i => hx (some i)),
      fun {E} G hG h => hSd G hG fun a q ha hq => ?_⟩
    have hb : Canon.IsCocontinuousLinear k (Prod.sectR a Q.carrier ⋙ (S ⋙ G)) :=
      isTested_id_iff.1 ((isTested_prod_iff.1 (hS.tested (isTested_id_iff.2 hG))).2 a)
    refine hT'.detect (Prod.sectR a Q.carrier ⋙ (S ⋙ G)) hb (fun y hy => ?_) q hq
    refine h ((Pi.optionEquivalence fun o => (C o).carrier).inverse.obj (a, y)) fun o => ?_
    cases o with
    | none => exact ha
    | some i => exact hy i

/-- **Every universal functor of several variables of locally finitely presentable categories**
has compact values which detect compactness. -/
theorem IsUniversal.isCompactlyUniversal {J : Type} [Finite J] [DecidableEq J]
    {C : J → Pr.{w, w, w+1} k} {P : Pr.{w, w, w+1} k} {T : (∀ j, (C j).carrier) ⥤ P.carrier}
    (hT : IsUniversal (piTests fun j => idTests (C j)) (idTests P) T)
    (hC : ∀ j, IsLocallyFinitelyPresentable.{w} (C j).carrier) : IsCompactlyUniversal T := by
  obtain ⟨Q, T', hT', h⟩ := exists_isUniversal_compact J C hC
  obtain ⟨F, hF, _, ⟨e⟩⟩ := hT'.exists_equivalence hT
  let E₀ := F.asEquivalence
  have := h.isLocallyFinitelyPresentable
  have hcompact : ∀ {q : Q.carrier}, IsFinitelyPresentable.{w} q →
      IsFinitelyPresentable.{w} (F.obj q) := fun {q} hq =>
    have : IsCardinalPresentable q Cardinal.aleph0.{w} := hq
    E₀.toAdjunction.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{w} q
  refine ⟨E₀.isCardinalLocallyPresentable Cardinal.aleph0.{w}, fun x hx => ?_,
    fun G hG hGT p hp => ?_⟩
  · exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso (e.app x)
      (hcompact (h.isFinitelyPresentable_obj x hx))
  · have hFG : Canon.IsCocontinuousLinear k (F ⋙ G) := by
      obtain ⟨_, _, _⟩ := hF
      obtain ⟨_, _, _⟩ := hG
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    have hd := h.detect (F ⋙ G) hFG fun x hx => (isCardinalPresentable _
      Cardinal.aleph0.{w}).prop_of_iso (G.mapIso (e.app x)).symm (hGT x hx)
    have hp' : IsFinitelyPresentable.{w} (E₀.inverse.obj p) :=
      have : IsCardinalPresentable p Cardinal.aleph0.{w} := hp
      E₀.symm.toAdjunction.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{w} p
    exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
      (G.mapIso (E₀.counitIso.app p)) (hd _ hp')

end FactorizationHomology.Bridge
