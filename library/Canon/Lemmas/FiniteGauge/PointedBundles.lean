/-
The integral over flat bundles as a sum over the bundles framed at finitely many points.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Covering.OrbitCount
import Canon.Lemmas.Covering.TransportGluing

/-!
# Flat bundles framed at points

The integral `FiniteGauge.bundleIntegral B C F` gives a bundle the mass `1 / #Aut`.  If finitely
many points outside `B` are added to `B`, so that every connected component of the space has a
point of the enlarged set, then the bundles relative to it have no automorphisms, and the group
of the families of elements of `G` at the new points permutes their classes with the automorphism
groups relative to `B` as stabilisers.  So the integral is the plain sum over the framed bundles,
divided by `|G|` for every new point.

## Main results

* `PathTransport.eq_one_of_gauge_eq_self`: a bundle framed in every component has no
  automorphisms.
* `FiniteGauge.bundleIntegral_eq_finsum_pointed`: the integral as a sum over framed bundles.
-/

open Set Function

noncomputable section

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- A gauge transformation that fixes a path transport of a locally path-connected space and is
`1` at a point of every connected component is trivial. -/
theorem PathTransport.eq_one_of_gauge_eq_self [LocallyPathConnectedSpace X] {D : Set X}
    (hD : ∀ a, ∃ p ∈ D, p ∈ connectedComponent a) (ρ : PathTransport X G) {k : X → G}
    (hk : ρ.gauge k = ρ) (h1 : ∀ p ∈ D, k p = 1) : k = fun _ => 1 := by
  funext a
  obtain ⟨p, hp, hpa⟩ := hD a
  rw [← pathComponent_eq_connectedComponent] at hpa
  obtain ⟨q⟩ := hpa
  have h := congrArg (fun σ : PathTransport X G => σ.toFun q) hk
  simp only [PathTransport.gauge_toFun, h1 p hp, mul_one] at h
  simpa using h

namespace FiniteGauge

/-- If the bundles relative to `B` form finitely many classes and finitely many points are
added to `B`, then the classes relative to the larger set are finitely many, for a finite
group. -/
theorem finite_quotient_gaugeSetoid_pointed [Finite G] {P : Type*} [Finite P] (B : Set X)
    (pt : P → X) (hpt : Injective pt) (hdisj : ∀ i, pt i ∉ B) (C : Set (PathTransport X G))
    (hC : ∀ ρ k, ρ ∈ C → (∀ x ∈ B, k x = 1) → ρ.gauge k ∈ C)
    [Finite (Quotient (gaugeSetoid B C))] :
    Finite (Quotient (gaugeSetoid (B ∪ Set.range pt) C)) := by
  classical
  have hext : ∀ g : P → G, ∀ x ∈ B, Function.extend pt g (fun _ => (1 : G)) x = 1 := fun g x hx =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hdisj i (hi ▸ hx)
  refine Finite.of_surjective (fun p : Quotient (gaugeSetoid B C) × (P → G) =>
    Quotient.mk (gaugeSetoid (B ∪ Set.range pt) C)
      ⟨p.1.out.1.gauge (Function.extend pt p.2 fun _ => 1), hC _ _ p.1.out.2 (hext _)⟩) fun q => ?_
  induction q using Quotient.inductionOn with
  | _ c =>
    obtain ⟨k, hk, e⟩ : (gaugeSetoid B C).r (Quotient.mk (gaugeSetoid B C) c).out c :=
      Quotient.exact (Quotient.out_eq _)
    refine ⟨(Quotient.mk (gaugeSetoid B C) c, fun i => k (pt i)), Quotient.sound
      ⟨fun x => (Function.extend pt (fun i => k (pt i)) (fun _ => 1) x)⁻¹ * k x, ?_, ?_⟩⟩
    · rintro x (hx | ⟨i, rfl⟩)
      · simp only [hext _ x hx, hk x hx, inv_one, one_mul]
      · simp only [hpt.extend_apply, inv_mul_cancel]
    · rw [e, PathTransport.gauge_gauge]
      congr 1
      funext x
      rw [mul_inv_cancel_left]

/-- **The integral over flat bundles as a sum over framed bundles.**  For points `pt i` outside
`B`, finitely many and distinct, which meet every connected component that `B` misses, the
integral over the bundles in `C` relative to `B` is the sum over the classes relative to `B` and
the points, divided by the order of `G` once for every point. -/
theorem bundleIntegral_eq_finsum_pointed [LocallyPathConnectedSpace X] [Finite G] {P : Type*}
    [Finite P] (B : Set X) (pt : P → X) (hpt : Injective pt) (hdisj : ∀ i, pt i ∉ B)
    (hmeet : ∀ a, ∃ p ∈ B ∪ Set.range pt, p ∈ connectedComponent a)
    (C : Set (PathTransport X G))
    (hC : ∀ ρ k, ρ ∈ C → (∀ x ∈ B, k x = 1) → ρ.gauge k ∈ C)
    (F : PathTransport X G → ℂ)
    (hF : ∀ ρ k, ρ ∈ C → (∀ x ∈ B, k x = 1) → F (ρ.gauge k) = F ρ)
    [Finite (Quotient (gaugeSetoid B C))] :
    bundleIntegral B C F =
      (∑ᶠ c : Quotient (gaugeSetoid (B ∪ Set.range pt) C), F c.out.1) /
        (Nat.card (P → G) : ℂ) := by
  classical
  set D : Set X := B ∪ Set.range pt with hDdef
  let ext : (P → G) → X → G := fun g => Function.extend pt g fun _ => 1
  have hextB : ∀ g, ∀ x ∈ B, ext g x = 1 := fun g x hx =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hdisj i (hi ▸ hx)
  have hextpt : ∀ g i, ext g (pt i) = g i := fun g i => hpt.extend_apply g _ i
  -- the groups elements act on the framed classes
  have hclass : ∀ (c : C) (k : X → G) (hk : ∀ x ∈ B, k x = 1) (c' : C) (k' : X → G)
      (hk' : ∀ x ∈ B, k' x = 1), (gaugeSetoid D C).r c c' → (∀ i, k (pt i) = k' (pt i)) →
      Quotient.mk (gaugeSetoid D C) ⟨c.1.gauge k, hC _ _ c.2 hk⟩ =
        Quotient.mk _ ⟨c'.1.gauge k', hC _ _ c'.2 hk'⟩ := by
    rintro c k hk c' k' hk' ⟨m, hm, e⟩ hkk
    refine Quotient.sound ⟨fun x => (k x)⁻¹ * m x * k' x, ?_, ?_⟩
    · rintro x (hx | ⟨i, rfl⟩)
      · simp only [hk x hx, hm x (Or.inl hx), hk' x hx, inv_one, one_mul]
      · simp only [hkk i, hm _ (Or.inr ⟨i, rfl⟩), mul_one, inv_mul_cancel]
    · change c'.1.gauge k' = (c.1.gauge k).gauge fun x => (k x)⁻¹ * m x * k' x
      rw [e, PathTransport.gauge_gauge, PathTransport.gauge_gauge]
      congr 1
      funext x
      group
  let act : (P → G) → Quotient (gaugeSetoid D C) → Quotient (gaugeSetoid D C) := fun g =>
    Quotient.lift (fun c => Quotient.mk _ ⟨c.1.gauge (ext g⁻¹), hC _ _ c.2 (hextB _)⟩)
      fun c c' h => hclass c _ (hextB _) c' _ (hextB _) h fun i => rfl
  let _ : MulAction (P → G) (Quotient (gaugeSetoid D C)) :=
    { smul := act
      one_smul := fun q => by
        induction q using Quotient.inductionOn with
        | _ c =>
          change Quotient.mk _ _ = _
          refine (hclass c _ (hextB _) c (fun _ => 1) (fun _ _ => rfl)
            ((gaugeSetoid D C).refl c) fun i => ?_).trans ?_
          · rw [hextpt, inv_one, Pi.one_apply]
          · congr 1
            exact Subtype.ext c.1.gauge_one
      mul_smul := fun g h q => by
        induction q using Quotient.inductionOn with
        | _ c =>
          change Quotient.mk _ _ = Quotient.mk _ _
          refine (hclass c _ (hextB _) c (fun x => ext h⁻¹ x * ext g⁻¹ x)
            (fun x hx => by rw [hextB _ x hx, hextB _ x hx, one_mul])
            ((gaugeSetoid D C).refl c) fun i => ?_).trans ?_
          · simp only [hextpt, mul_inv_rev, Pi.mul_apply]
          · congr 1
            exact Subtype.ext (c.1.gauge_gauge _ _).symm }
  have hsmul : ∀ (g : P → G) (c : C), g • (Quotient.mk (gaugeSetoid D C) c) =
      Quotient.mk _ ⟨c.1.gauge (ext g⁻¹), hC _ _ c.2 (hextB _)⟩ := fun g c => rfl
  have hone : ∀ (c : C) (k : X → G) (hk : ∀ x ∈ B, k x = 1) (g : P → G),
      (∀ i, k (pt i) = (g i)⁻¹) →
      Quotient.mk (gaugeSetoid D C) ⟨c.1.gauge k, hC _ _ c.2 hk⟩ =
        g • Quotient.mk (gaugeSetoid D C) c := by
    intro c k hk g h
    rw [hsmul]
    exact hclass c k hk c _ (hextB _) ((gaugeSetoid D C).refl c) fun i => by
      rw [h i, hextpt, Pi.inv_apply]
  let f : Quotient (gaugeSetoid D C) → Quotient (gaugeSetoid B C) :=
    Quotient.lift (fun c => Quotient.mk _ c) fun c c' ⟨m, hm, e⟩ =>
      Quotient.sound ⟨m, fun x hx => hm x (Or.inl hx), e⟩
  have hsurj : Surjective f := fun q => by
    induction q using Quotient.inductionOn with
    | _ c => exact ⟨Quotient.mk _ c, rfl⟩
  have hfiber : ∀ q q', f q = f q' ↔ q ∈ MulAction.orbit (P → G) q' := by
    intro q q'
    induction q using Quotient.inductionOn with
    | _ c =>
    induction q' using Quotient.inductionOn with
    | _ c' =>
    constructor
    · intro h
      obtain ⟨k, hk, e⟩ : (gaugeSetoid B C).r c' c := Quotient.exact (s := gaugeSetoid B C) h.symm
      refine ⟨fun i => (k (pt i))⁻¹, ?_⟩
      change (fun i => (k (pt i))⁻¹) • Quotient.mk _ c' = Quotient.mk _ c
      rw [← hone c' k hk _ fun i => (inv_inv _).symm]
      congr 1
      exact Subtype.ext e.symm
    · rintro ⟨g, hg⟩
      change g • Quotient.mk _ c' = Quotient.mk _ c at hg
      rw [hsmul] at hg
      have h2 := congrArg f hg
      change Quotient.mk (gaugeSetoid B C) _ = Quotient.mk _ c at h2
      refine h2.symm.trans (Quotient.sound ?_)
      exact (gaugeSetoid B C).symm ⟨ext g⁻¹, hextB _, rfl⟩
  have hfinD := finite_quotient_gaugeSetoid_pointed B pt hpt hdisj C hC
  have hn : ∀ q, Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧
      (f q).out.1.gauge k = (f q).out.1} = Nat.card (MulAction.stabilizer (P → G) q) := by
    intro q
    obtain ⟨g₀, hg₀⟩ := (hfiber (Quotient.mk (gaugeSetoid D C) (f q).out) q).1
      (Quotient.out_eq (f q))
    refine Eq.trans ?_ (Nat.card_congr
      (MulAction.stabilizerEquivStabilizer (G := P → G) hg₀.symm).toEquiv).symm
    set c := (f q).out
    refine Nat.card_congr (Equiv.ofBijective (fun k => ⟨fun i => (k.1 (pt i))⁻¹, ?_⟩)
      ⟨fun k k' h => ?_, fun g => ?_⟩)
    · rw [MulAction.mem_stabilizer_iff, ← hone c k.1 k.2.1 _ fun i => (inv_inv _).symm]
      congr 1
      exact Subtype.ext k.2.2
    · have h0 := congrFun (congrArg Subtype.val h)
      have e1 : c.1.gauge (fun x => k'.1 x * (k.1 x)⁻¹) = c.1 := by
        have e2 := congrArg (fun σ : PathTransport X G => σ.gauge fun x => (k.1 x)⁻¹) k.2.2
        simp only [PathTransport.gauge_gauge, mul_inv_cancel] at e2
        rw [PathTransport.gauge_one] at e2
        rw [← PathTransport.gauge_gauge, k'.2.2]
        exact e2.symm
      have e3 := PathTransport.eq_one_of_gauge_eq_self hmeet c.1 e1 fun p hp => by
        rcases hp with hp | ⟨i, rfl⟩
        · rw [k.2.1 p hp, k'.2.1 p hp, inv_one, mul_one]
        · rw [inv_injective (h0 i), mul_inv_cancel]
      exact Subtype.ext (funext fun x => (mul_inv_eq_one.1 (congrFun e3 x)).symm)
    · obtain ⟨g, hg⟩ := g
      rw [MulAction.mem_stabilizer_iff, hsmul] at hg
      obtain ⟨m, hm, e⟩ : (gaugeSetoid D C).r ⟨c.1.gauge (ext g⁻¹), hC _ _ c.2 (hextB _)⟩ c :=
        Quotient.exact hg
      refine ⟨⟨fun x => ext g⁻¹ x * m x, fun x hx => ?_, ?_⟩, Subtype.ext (funext fun i => ?_)⟩
      · simp only [hextB _ x hx, hm x (Or.inl hx), one_mul]
      · exact (c.1.gauge_gauge _ _).symm.trans e.symm
      · change (ext g⁻¹ (pt i) * m (pt i))⁻¹ = g i
        rw [hextpt, hm _ (Or.inr ⟨i, rfl⟩), mul_one, Pi.inv_apply, inv_inv]
  have key := MulAction.finsum_div_eq_finsum_comp_div_card (P → G) (Quotient (gaugeSetoid D C)) ℂ
    f hsurj hfiber (fun c => Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧
      c.out.1.gauge k = c.out.1}) hn (fun c => F c.out.1)
  unfold bundleIntegral
  rw [key]
  congr 1
  refine finsum_congr fun q => ?_
  induction q using Quotient.inductionOn with
  | _ c =>
    obtain ⟨k, hk, e⟩ : (gaugeSetoid B C).r c (Quotient.mk (gaugeSetoid B C) c).out :=
      Quotient.exact (Quotient.out_eq _).symm
    obtain ⟨m, hm, e'⟩ : (gaugeSetoid D C).r c (Quotient.mk (gaugeSetoid D C) c).out :=
      Quotient.exact (Quotient.out_eq _).symm
    change F (Quotient.mk (gaugeSetoid B C) c).out.1 = _
    rw [e, e', hF _ _ c.2 hk, hF _ _ c.2 fun x hx => hm x (Or.inl hx)]

end FiniteGauge
