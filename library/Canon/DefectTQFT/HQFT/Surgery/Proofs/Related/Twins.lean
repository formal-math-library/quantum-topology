/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Criterion
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DefectTQFT.HQFT.Extended.VectorSystem

/-!
# Colourings that the surgery theory does not tell apart

Let a relation between the colourings of one graph in a filling be carried to glued fillings, to
disjoint unions and back to their parts, and let related colourings have surgery presentations of
the same signature and value.  Then a surgery theory with gluing anomaly gives the filling the same
vector for related colourings.

## Main definitions

* `ShortProofs.SurgeryHQFT.withColouring`: a filling with another colouring of its graph.
* `ShortProofs.SurgeryHQFT.IsTwinRelation`: the conditions on the relation.

## Main results

* `ShortProofs.SurgeryHQFT.IsTwinRelation.vector_eq`: related colourings have one vector.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT AlgebraicTopology
open FieldTheoryResults.HQFTUnique FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A filling with another colouring of its graph. -/
@[reducible] def withColouring (P : Filling S φ) (u : Colouring S φ P.graph P.map) :
    Filling S φ where
  bare := P.bare
  isEmpty₀ := P.isEmpty₀
  graph := P.graph
  map := P.map
  map_basepoint := P.map_basepoint
  colouring := u

/-- An extended filling with another colouring of its graph. -/
@[reducible] def extendedWithColouring (P : ExtendedFilling S φ)
    (u : Colouring S φ P.toFilling.graph P.toFilling.map) : ExtendedFilling S φ where
  toFilling := withColouring P.toFilling u
  lagrangian := P.lagrangian
  isLagrangian := P.isLagrangian
  weight := P.weight

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- A relation between the colourings of one graph that passes to glued fillings, to disjoint
unions and to their parts, and keeps the values of surgery presentations. -/
structure IsTwinRelation (T : ∀ P : Filling S φ, Colouring S φ P.graph P.map → Prop) : Prop where
  refl : ∀ P, T P P.colouring
  glue : ∀ {P Q : Filling S φ} {j : P.bare.W → Q.bare.W} (F : P.GraphImage Q j),
    Function.Bijective F.index → ∀ u, T P u → ∃ u', T Q u' ∧
      ∃ F' : (withColouring P u).GraphImage (withColouring Q u') j, F'.index = F.index
  union : ∀ {P P' Q : Filling S φ} {i : P.bare.W → Q.bare.W} {j : P'.bare.W → Q.bare.W}
    (F : P.GraphImage Q i) (F' : P'.GraphImage Q j), IsCompl (range F.index) (range F'.index) →
    ∀ u u', T P u → T P' u' → ∃ t, T Q t ∧
      (∃ F₁ : (withColouring P u).GraphImage (withColouring Q t) i, F₁.index = F.index) ∧
      ∃ F₁' : (withColouring P' u').GraphImage (withColouring Q t) j, F₁'.index = F'.index
  part : ∀ {P P' Q : Filling S φ} {i : P.bare.W → Q.bare.W} {j : P'.bare.W → Q.bare.W}
    (F : P.GraphImage Q i) (F' : P'.GraphImage Q j), IsCompl (range F.index) (range F'.index) →
    ∀ t, T Q t → ∃ u u', T P u ∧ T P' u' ∧
      (∃ F₁ : (withColouring P u).GraphImage (withColouring Q t) i, F₁.index = F.index) ∧
      ∃ F₁' : (withColouring P' u').GraphImage (withColouring Q t) j, F₁'.index = F'.index
  presentation : ∀ (P : Filling S φ) u, T P u → ∀ Q : SurgeryPresentation P,
    ∃ Q' : SurgeryPresentation (withColouring P u), linkSignature Q' = linkSignature Q ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i)),
        Q'.value D N R hR = Q.value D N R hR

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A graph without coupons has one colouring. -/
theorem colouring_ext_of_isEmpty {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    {g : C(↥Γ.supportᶜ, X)} (hΓ : IsEmpty (Fin Γ.coupons)) (u u' : Colouring S φ Γ g) : u = u' := by
  have : IsEmpty Γ.Arc := ⟨fun a => hΓ.elim a.1⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := u
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := u'
  congr!

variable {E : ExtendedHQFT X x k} {D : k}

/-- **Related colourings of a filling have the same vector** in a surgery theory. -/
theorem IsTwinRelation.vector_eq {T : ∀ P : Filling S φ, Colouring S φ P.graph P.map → Prop}
    (hT : IsTwinRelation T) (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (v : ∀ P : ExtendedFilling S φ, E.space P.surface)
    (hspan : ∀ M : ExtendedXSurface X x, Submodule.span k
      {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (v P)} = ⊤)
    (hpush : ∀ (P : ExtendedFilling S φ) (W : WeightedXCobordism X x) (Q : ExtendedFilling S φ)
      (f : P.surface.Iso W.base₀)
      (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
        (P.attachIso W f).toXHomeomorph)
      (e : W.base₁.Iso Q.surface) (F : P.toFilling.GraphImage Q.toFilling g.j₀),
      (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) →
      Function.Bijective F.index →
      (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) →
      WeightedXCobordism.IsGluing P.bare W.forgetTarget Q.bare (P.attachIso W f) g →
      v Q = E.act e (E.τ W (E.act f (v P))))
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) →
      Q.weight = P.weight + P'.weight → E.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
    (hclosed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
        E.unitIso P.surface h (v P) = P.presentedValue Q D N R fun a => (hR a).mem)
    (hpres : ∀ P : Filling S φ, IsEmpty P.surface.M → ConnectedSpace P.bare.W →
      Nonempty (SurgeryPresentation P))
    (P : ExtendedFilling S φ) (u : Colouring S φ P.toFilling.graph P.toFilling.map)
    (hu : T P.toFilling u) : v (extendedWithColouring P u) = v P := by
  have := hX.1
  obtain ⟨N, R, hR⟩ := hS.1.exists_representativeSet
  have hR' := fun a => hR.isRepresentativeSimples a
  let R' : ∀ P : ExtendedFilling S φ, E.space P.surface → Prop := fun P y =>
    ∃ u, T P.toFilling u ∧ y = v (extendedWithColouring P u)
  have hval : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M) y y', R' P y →
      R' P y' → E.unitIso P.surface h y = E.unitIso P.surface h y' := by
    refine unitIso_eq_of_related ?_ ?_ ?_
    · rintro P P' Q D₀ D₁ F F' h h' hi hj hcompl hw _ ⟨t, ht, rfl⟩
      obtain ⟨u, u', hu, hu', ⟨F₁, h₁⟩, F₁', h₁'⟩ := hT.part F F' hcompl t ht
      refine ⟨_, _, ⟨u, hu, rfl⟩, ⟨u', hu', rfl⟩, ?_⟩
      exact hunion (extendedWithColouring P u) (extendedWithColouring P' u')
        (extendedWithColouring Q t) D₀ D₁ F₁ F₁' hi hj (by rw [h₁, h₁']; exact hcompl) hw
    · rintro P h hW _ _ ⟨u, -, rfl⟩ ⟨u', -, rfl⟩
      obtain rfl : u = u' := colouring_ext_of_isEmpty
        ⟨fun c => hW.elim (P.toFilling.graph.coupon c 0)⟩ u u'
      rfl
    · have key : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
          ConnectedSpace P.toFilling.bare.W → ∀ y, R' P y →
          E.unitIso P.surface h y = E.unitIso P.surface h (v P) := by
        rintro P h hc _ ⟨u, hu, rfl⟩
        obtain ⟨Q⟩ := hpres P.toFilling h hc
        obtain ⟨Q', hσ, hv⟩ := hT.presentation P.toFilling u hu Q
        rw [hclosed P h hc Q N R hR']
        refine (hclosed (extendedWithColouring P u) h hc Q' N R hR').trans ?_
        rw [ExtendedFilling.presentedValue, ExtendedFilling.presentedValue, hσ, hv]
      exact fun P h hc y y' hy hy' => (key P h hc y hy).trans (key P h hc y' hy').symm
  let I : Type _ := Σ' P : ExtendedFilling S φ,
    {u : Colouring S φ P.toFilling.graph P.toFilling.map // T P.toFilling u}
  have h : IsVectorSystem (E := E) (E' := E) (fun i : I => i.1.surface) (fun i => v i.1)
      (fun i => v (extendedWithColouring i.1 i.2.1)) :=
    { glue := by
        rintro ⟨P, u, hu⟩ W f
        obtain ⟨Q, g, e, F, he, hb, hmap, hgl⟩ := exists_extendedFilling_glued P W f
        obtain ⟨u', hu', F', hF⟩ := hT.glue F hb u hu
        exact ⟨⟨Q, u', hu'⟩, e, hpush P W Q f g e F he hb hmap hgl,
          hpush (extendedWithColouring P u) W (extendedWithColouring Q u') f g e F' he
            (hF ▸ hb) hmap hgl⟩
      union := by
        rintro ⟨P, u, hu⟩ ⟨P', u', hu'⟩
        obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl, hw⟩ := exists_extendedFilling_sum P P'
        obtain ⟨t, ht, ⟨F₁, h₁⟩, F₁', h₁'⟩ := hT.union F F' hcompl u u' hu hu'
        exact ⟨⟨Q, t, ht⟩, D₁, hunion P P' Q D₀ D₁ F F' hi hj hcompl hw,
          hunion (extendedWithColouring P u) (extendedWithColouring P' u')
            (extendedWithColouring Q t) D₀ D₁ F₁ F₁' hi hj (by rw [h₁, h₁']; exact hcompl) hw⟩
      closed := fun ⟨P, u, hu⟩ h =>
        hval P h _ _ ⟨P.toFilling.colouring, hT.refl _, rfl⟩ ⟨u, hu, rfl⟩ }
  have hspan' : ∀ M, Submodule.span k {y | ∃ (i : I) (e : i.1.surface.Iso M),
      y = E.act e (v (extendedWithColouring i.1 i.2.1))} = ⊤ := fun M => by
    refine le_antisymm le_top ((hspan M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, e, rfl⟩
    exact ⟨⟨P, P.toFilling.colouring, hT.refl _⟩, e, rfl⟩
  have h₁ := mk_mem_systemPairs (E := E) (E' := E) (s := fun i : I => i.1.surface)
    (a := fun i => v i.1) (b := fun i => v (extendedWithColouring i.1 i.2.1))
    (⟨P, u, hu⟩ : I) (isoRefl P.surface)
  have h₂ := mk_mem_systemPairs (E := E) (E' := E) (s := fun i : I => i.1.surface)
    (a := fun i => v i.1) (b := fun i => v (extendedWithColouring i.1 i.2.1))
    (⟨P, P.toFilling.colouring, hT.refl _⟩ : I) (isoRefl P.surface)
  have h₃ := h.snd_eq_zero hspan' (M := P.surface) (by simpa using Submodule.sub_mem _ h₁ h₂)
  exact (E.act (isoRefl P.surface)).injective (sub_eq_zero.1 h₃)

end ShortProofs.SurgeryHQFT

end
