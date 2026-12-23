/-
Patterns of configurations of squares over two pairs of components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.OppositeSide
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SphereSwap

/-!
# Patterns

The first handle of a side identifies the components of its pair, so the configuration of a side
of a square over two pairs has the first pair and a second one with the same images.  When a side
of one square has the configuration of a side of another, their other sides are sides of one
composite, and the second pairs agree up to exchanges of spheres.

## Main results

* `BordismPresentation.Surgery.exists_configuredSquare`: squares over two pairs with configuration.
* `ConfiguredSquare.false_of_loop_of_join`, `ConfiguredSquare.spheres_of_ne`: distinctness.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z} {K L M : ClosedOrientedManifold 2}

/-- Two pairs of points as four. -/
def pairPoints {α : Type*} (p q : Bool → α) : Bool × Bool → α :=
  fun c => bif c.1 then q c.2 else p c.2

/-- Two pairs meet the same components. -/
def SameComponents (p q : Bool → K.carrier) : Prop :=
  (∀ i, ∃ j, p i ∈ connectedComponent (q j)) ∧ ∀ j, ∃ i, p i ∈ connectedComponent (q j)

/-- The point lies on a component of the pair. -/
def OnPair (p : Bool → K.carrier) (z : K.carrier) : Prop :=
  ∃ i, z ∈ connectedComponent (p i)

/-- A point on a pair stays there within its component. -/
theorem OnPair.congr {p : Bool → K.carrier} {z z' : K.carrier} (h : OnPair p z)
    (h' : z' ∈ connectedComponent z) : OnPair p z' :=
  h.imp fun _ hi => mem_connectedComponent_trans hi h'

/-- A handle identifies two components only if they are those of its pair. -/
theorem StandsOn.mem_or_onPair {x : K ⟶ L} {a : C(Circle, L.carrier)} {p : Bool → K.carrier}
    (h : StandsOn x a p) (hx : IsBelt x a) {z z' : K.carrier} {w : L.carrier}
    (hz : Linked x z w) (hz' : Linked x z' w) :
    z' ∈ connectedComponent z ∨ (OnPair p z ∧ OnPair p z') := by
  by_cases hb : Linked x z (a 1)
  · exact .inr ⟨(h z).1 hb,
      (h z').1 (hz'.congr mem_connectedComponent (hz.mem hx.separated hb))⟩
  · exact .inl (hx.mem_of_linked hz hz' hb)

/-- The points of the pair of a handle have one image. -/
theorem StandsOn.linked_of_onPair {x : K ⟶ L} {a : C(Circle, L.carrier)} {p : Bool → K.carrier}
    (h : StandsOn x a p) {z z' : K.carrier} {w : L.carrier} (hx : IsBelt x a)
    (hz : Linked x z w) (hp : OnPair p z) (hp' : OnPair p z') : Linked x z' w :=
  ((h z').2 hp').congr mem_connectedComponent (((h z).2 hp).mem hx.separated hz)

/-- A handle with a sphere under one foot and another component under the other has a
null-homotopic belt. -/
theorem StandsOn.nullhomotopic {x : K ⟶ L} {a : C(Circle, L.carrier)} {p : Bool → K.carrier}
    (h : StandsOn x a p) (hx : IsBelt x a) {i : Bool}
    (hs : Surface.IsOfType (connectedComponent (p i)) 0 0 0)
    (hne : p (!i) ∉ connectedComponent (p i)) : a.Nullhomotopic := by
  obtain ⟨W, d, e, k, rfl, H, hγ, hd⟩ := hx.exists_feet_standsOn
  obtain ⟨j, hj⟩ := (hd (p i)).1 (h.linked i)
  refine H.nullhomotopic_belt hγ (i := j) (connectedComponent_eq hj ▸ hs) fun hm => hne ?_
  obtain ⟨j', hj'⟩ := (hd (p (!i))).1 (h.linked (!i))
  have hall : d j' 0 ∈ connectedComponent (d j 0) := by
    obtain rfl | rfl : j' = j ∨ j' = !j := by cases j <;> cases j' <;> simp
    exacts [mem_connectedComponent, hm]
  exact mem_connectedComponent_trans (mem_connectedComponent_symm hj)
    (mem_connectedComponent_trans hall hj')

/-- A null-homotopic belt has a sphere under a foot. -/
theorem StandsOn.exists_isOfType_zero {x : K ⟶ L} {a : C(Circle, L.carrier)}
    {p : Bool → K.carrier} (h : StandsOn x a p) (hx : IsBelt x a) (ha : a.Nullhomotopic) :
    ∃ i, Surface.IsOfType (connectedComponent (p i)) 0 0 0 := by
  obtain ⟨W, d, e, k, rfl, H, hγ, hd⟩ := hx.exists_feet_standsOn
  obtain ⟨j, hj⟩ := H.exists_isOfType_zero hγ ha
  obtain ⟨i, hi⟩ := (h (d j 0)).1 (hd.linked j)
  exact ⟨i, (connectedComponent_eq hi).symm ▸ hj⟩

namespace Side

variable {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- The points of the other side lie over feet of the second handle. -/
theorem linked_snd_of_linked (A : Side X a b) (B : Side X b a) {r : Bool → K.carrier}
    (hr : StandsOn B.fst B.belt₁ r) {i : Bool} {l : A.middle.carrier}
    (hl : Linked A.fst (r i) l) : Linked A.snd l (A.belt₂ 1) := by
  have h : Linked X (r i) (A.belt₂ 1) :=
    (B.comp_eq ▸ (hr.linked i).comp B.linked_belt₁ : Linked X (r i) (a 1)).congr
      mem_connectedComponent (mem_connectedComponent_of_sameCircle A.sameCircle)
  exact Linked.of_comp A.isBelt_fst.separated hl (A.comp_eq.symm ▸ h)

end Side

/-- A square over two pairs with the configuration of its first side. -/
structure ConfiguredSquare (S : StandardPieces D Z) (p r q : Bool → K.carrier) where
  /-- The top surface. -/
  top : ClosedOrientedManifold 2
  /-- The composite. -/
  X : K ⟶ top
  /-- The circle of the first side. -/
  u : C(Circle, top.carrier)
  /-- The circle of the other side. -/
  v : C(Circle, top.carrier)
  /-- The first side. -/
  A : Side X u v
  /-- The other side. -/
  B : Side X v u
  /-- The circles are apart. -/
  apart : Apart (some u) (some v)
  /-- One value. -/
  value_eq : A.value S = B.value S
  /-- The sides pass. -/
  mixed : Side.IsMixed S A B
  /-- The sides pass the other way. -/
  mixed' : Side.IsMixed S B A
  /-- The first pair. -/
  standsOn_fst : StandsOn A.fst A.belt₁ p
  /-- The second pair. -/
  standsOn_snd : StandsOn B.fst B.belt₁ r
  /-- The configuration. -/
  config : IsConfiguration A.fst A.snd A.belt₁ A.belt₂ v (pairPoints p q)

/-- **Squares with configurations.**  The second pair of the configuration has the images of the
second pair of the square. -/
theorem exists_configuredSquare
    (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
    (p r : Bool → K.carrier) :
    ∃ q, Nonempty (ConfiguredSquare S p r q) ∧
      (∀ i, ∃ j, q i ∈ connectedComponent (r j) ∨ (OnPair p (q i) ∧ OnPair p (r j))) ∧
      ∀ j, ∃ i, q i ∈ connectedComponent (r j) ∨ (OnPair p (q i) ∧ OnPair p (r j)) := by
  obtain ⟨M, X, u, v, A, B, hab, hV, -, hm, hm', hp, hr⟩ := hsq K p r
  obtain ⟨pts, hc⟩ := exists_isConfiguration A.isBelt_fst A.isBelt_snd A.carried
    (hab.symm.congr (SameCircle.refl v) A.sameCircle)
  let q : Bool → K.carrier := fun i => pts (true, i)
  have hc' : IsConfiguration A.fst A.snd A.belt₁ A.belt₂ v (pairPoints p q) := by
    refine hc.congr (fun c i => ?_) fun c j => ?_
    · cases c
      · exact (hc.standsOn (p i)).1 (hp.linked i)
      · exact ⟨i, mem_connectedComponent⟩
    · cases c
      · obtain ⟨i, hi⟩ := (hp _).1 (hc.standsOn.linked j)
        exact ⟨i, mem_connectedComponent_symm hi⟩
      · exact ⟨j, mem_connectedComponent⟩
  refine ⟨q, ⟨⟨M, X, u, v, A, B, hab, hV, hm, hm', hp, hr, hc'⟩⟩, fun i => ?_, fun j => ?_⟩
  · obtain ⟨l, hl, hst⟩ := hc.exists_standsOn A.isBelt_snd
    obtain ⟨j, hj⟩ := A.exists_linked_of_linked_snd B hm.1 hr (hst.linked i)
    exact ⟨j, (hp.mem_or_onPair A.isBelt_fst hj (hl i)).imp id And.symm⟩
  · obtain ⟨l, hl, hst⟩ := hc.exists_standsOn A.isBelt_snd
    obtain ⟨y, hy⟩ := A.isBelt_fst.exists_linked (r j)
    obtain ⟨i, hi⟩ := (hst y).1 (A.linked_snd_of_linked B hr hy)
    exact ⟨i, (hp.mem_or_onPair A.isBelt_fst hy
      ((hl i).congr mem_connectedComponent hi)).imp id And.symm⟩

namespace ConfiguredSquare

variable {p r₁ r₂ q₁ q₂ : Bool → K.carrier}

/-- Squares with corresponding configurations have second sides of one composite. -/
theorem exists_side (s : ConfiguredSquare S p r₁ q₁) (s' : ConfiguredSquare S p r₂ q₂)
    (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) (hf : K.orientation.Preserves K.orientation f)
    (hp : SameComponents (f ∘ p) p) (hq : SameComponents (f ∘ q₁) q₂) :
    ∃ N : Side s.X s.v s.u,
      StandsOn N.fst N.belt₁ (f.symm ∘ r₂) := by
  obtain ⟨N, -, -, -, hN⟩ := Side.exists_opposite_of_isConfiguration s.A s.config s'.value_eq
    s'.mixed s'.mixed' (s'.config.congr (pts' := fun c => f (pairPoints p q₁ c))
      (fun c i => by cases c; exacts [hp.1 i, hq.1 i])
      fun c j => by cases c; exacts [hp.2 j, hq.2 j]) f hf fun c => mem_connectedComponent
  refine ⟨N, fun z => (hN z).trans ((s'.standsOn_snd (f z)).trans (exists_congr fun i => ?_))⟩
  have h := apply_mem_connectedComponent f.toHomeomorph (x := f.symm (r₂ i)) (y := z)
  rw [show f.toHomeomorph (f.symm (r₂ i)) = r₂ i from f.apply_symm_apply _] at h
  exact h

/-- **A loop and a join have different configurations.** -/
theorem false_of_loop_of_join (s : ConfiguredSquare S p r₁ q₁)
    (hq₁ : ∀ i, OnPair p (q₁ i)) {N : Side s.X s.v s.u} {r : Bool → K.carrier}
    (hN : StandsOn N.fst N.belt₁ r) (hne : p true ∉ connectedComponent (p false))
    (hr : ∀ i, OnPair r (p i)) (hloop : r₁ true ∈ connectedComponent (r₁ false))
    (h₁ : ∀ i, OnPair p (r₁ i)) : False := by
  -- the components over the belt lie in the pair
  have hu : ∀ {z}, Linked s.X z (s.A.belt₂ 1) → OnPair p z := fun {z} hz => by
    obtain ⟨y, hy⟩ := s.A.isBelt_fst.exists_linked z
    obtain ⟨l, hl, hst⟩ := s.config.exists_standsOn s.A.isBelt_snd
    obtain ⟨i, hi⟩ := (hst y).1 (Linked.of_comp s.A.isBelt_fst.separated hy
      (s.A.comp_eq.symm ▸ hz))
    rcases s.standsOn_fst.mem_or_onPair s.A.isBelt_fst hy
      ((hl i).congr mem_connectedComponent hi) with h | h
    exacts [(hq₁ i).congr (mem_connectedComponent_symm h), h.1]
  obtain ⟨k, hk, h, -⟩ := s.B.exists_middle N
  -- both components of the pair are linked to it
  have hX : ∀ i, Linked s.X (p i) (s.A.belt₂ 1) := fun i => by
    obtain ⟨y, hy⟩ := s.A.isBelt_fst.exists_linked (r₁ false)
    have hy' : Linked s.A.fst (p i) y :=
      s.standsOn_fst.linked_of_onPair s.A.isBelt_fst hy (h₁ false) ⟨i, mem_connectedComponent⟩
    exact (congrArg (fun Y : K ⟶ s.top => Linked Y (p i) (s.A.belt₂ 1)) s.A.comp_eq).mp
      (hy'.comp (s.A.linked_snd_of_linked s.B s.standsOn_snd hy))
  choose n hn using fun i => s.B.isBelt_fst.exists_linked (p i)
  have hw : ∀ i, Linked N.snd (k (n i)) (s.A.belt₂ 1) := fun i =>
    (Linked.of_comp s.B.isBelt_fst.separated (hn i) (s.B.comp_eq.symm ▸ hX i)).translate h.comm
  have hmerge : ∀ i, Linked N.fst (p false) (k (n i)) := fun i => by
    obtain ⟨z, hz⟩ := N.isBelt_fst.exists_linked_out (k (n i))
    obtain ⟨j, hj⟩ := hu (N.comp_eq ▸ hz.comp (hw i))
    exact hN.linked_of_onPair N.isBelt_fst hz ((hr j).congr hj) (hr false)
  have hmem : k (n true) ∈ connectedComponent (k (n false)) :=
    (hmerge false).mem N.isBelt_fst.separated (hmerge true)
  exact hne (s.standsOn_snd.mem s.B.isBelt_fst hloop (hn false)
    ((hn true).congr mem_connectedComponent
      (mem_connectedComponent_symm ((apply_mem_connectedComponent k.toHomeomorph).1 hmem))))

/-- **Different pairs have different configurations, spheres apart.** -/
theorem spheres_of_ne {X : K ⟶ M} {a b : C(Circle, M.carrier)} (B N : Side X a b)
    (hB : StandsOn B.fst B.belt₁ r₁) (hN : StandsOn N.fst N.belt₁ r₂) {z z' : K.carrier}
    (hz : OnPair r₁ z) (hz₂ : ¬OnPair r₂ z) (hz' : OnPair r₂ z') (hz'₁ : ¬OnPair r₁ z')
    (h₁ : ∀ i, Surface.IsOfType (connectedComponent (r₁ i)) 0 0 0 → r₁ i ∈ connectedComponent z)
    (h₂ : ∀ i, Surface.IsOfType (connectedComponent (r₂ i)) 0 0 0 →
      r₂ i ∈ connectedComponent z') :
    Surface.IsOfType (connectedComponent z) 0 0 0 ∧
      Surface.IsOfType (connectedComponent z') 0 0 0 := by
  obtain ⟨k, hk, h, hc⟩ := B.exists_middle N
  rcases N.sameCircle_or_nullhomotopic hc with hs | ⟨hcB, hcN⟩
  · obtain ⟨f₀, hf₀, h₀⟩ := exists_isTranslate_one_of_sameCircle B.isBelt_fst N.isBelt_fst k hk hs
    have hfX : (Hom.ofDiffeo f₀ hf₀ : K ⟶ K) ≫ X = X := by
      have e := B.comp_eq_of_translate N h₀.comm h.comm
      rw [show (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) : M ⟶ M) =
        𝟙 M from Hom.ofDiffeo_refl _, Category.comp_id] at e
      exact e.symm
    have hiff : ∀ t, OnPair r₁ t ↔ OnPair r₂ (f₀ t) := fun t => by
      refine ((hB t).symm.trans (linked_iff_of_comm h₀.comm t (B.belt₁ 1)).symm).trans ?_
      refine Iff.trans ⟨fun h' => ?_, fun h' => ?_⟩ (hN (f₀ t))
      · exact h'.congr mem_connectedComponent (mem_connectedComponent_of_sameCircle hs)
      · exact h'.congr mem_connectedComponent (mem_connectedComponent_of_sameCircle hs.symm)
    refine ⟨by_contra fun hns => hz₂ (((hiff z).1 hz).congr (mem_connectedComponent_symm
      (B.mem_connectedComponent_of_comp_eq hfX hns))), by_contra fun hns => hz'₁ ?_⟩
    have hk' := B.mem_connectedComponent_of_comp_eq hfX hns
    exact (hiff z').2 (hz'.congr hk')
  · have hnull : B.belt₁.Nullhomotopic := by
      have h' := hcB.comp_right (k.symm.toHomeomorph : C(N.middle.carrier, B.middle.carrier))
      rwa [← ContinuousMap.comp_assoc, show
        (k.symm.toHomeomorph : C(N.middle.carrier, B.middle.carrier)).comp
          (k.toHomeomorph : C(B.middle.carrier, N.middle.carrier)) = ContinuousMap.id _ from
        ContinuousMap.ext k.symm_apply_apply, ContinuousMap.id_comp] at h'
    obtain ⟨i, hi⟩ := hB.exists_isOfType_zero B.isBelt_fst hnull
    obtain ⟨j, hj⟩ := hN.exists_isOfType_zero N.isBelt_fst hcN
    exact ⟨(connectedComponent_eq (h₁ i hi)).symm ▸ hi,
      (connectedComponent_eq (h₂ j hj)).symm ▸ hj⟩

end ConfiguredSquare

end BordismPresentation.Surgery
