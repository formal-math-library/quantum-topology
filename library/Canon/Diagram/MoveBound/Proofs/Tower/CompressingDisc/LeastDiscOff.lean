/-
Disc patterns off given edges, whose rim is odd for one of some cocycles mod 2.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.LeastPlaced
import Canon.Bridge.Proofs.SmithConjecture.Exchange.HasExchange
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.GroupPotential
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.CapEdges

/-!
# Disc patterns off given edges

Cocycles mod 2 on the boundary triangles, taken together, are a cocycle with values in a group.
In an acyclic connected pattern the boundary arcs are connected, so the rim of a disc pattern is
essential for this cocycle exactly when it is odd for one of the cocycles.  Being odd survives
the removal of a pair, and the disc patterns with no point on given edges keep the exchange
property.

## Main definitions

* `LowDimensionalTopology.Tower.parityLabel`: some cocycles mod 2 as one.
* `LowDimensionalTopology.Tower.IsDiscOff`: disc patterns with no point on given edges.

## Main results

* `LowDimensionalTopology.Tower.exists_countOn_eq_one`: an essential rim is odd for one of the cocycles.
* `LowDimensionalTopology.Tower.IsDiscOff.isReduced_of_least`: least members are reduced.
* `LowDimensionalTopology.Tower.hasExchange_isDiscOff`: the exchange property.
-/

open Canon Canon.TetraComplex SmithConjecture.Engine SmithConjecture.Exchange
open Canon.TetraComplex.Pattern hiding IsLeast

namespace LowDimensionalTopology.Tower

variable {V ι : Type*} [LinearOrder V] {K : TetraComplex V} {W : ι → V → V → ZMod 2}
  {P : K.Pattern} {Z : Set (Finset V)}

/-- Some values mod 2 on the pairs of vertices, taken together in one group. -/
def parityLabel (W : ι → V → V → ZMod 2) (a b : V) : ι → Multiplicative (ZMod 2) :=
  fun i => Multiplicative.ofAdd (W i a b)

/-- Values mod 2 that add up on each boundary triangle make a boundary cocycle. -/
theorem isBoundaryCocycle_parityLabel (hW : ∀ i F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F,
    ∀ c ∈ F, W i a b + W i b c = W i a c) : IsBoundaryCocycle K (parityLabel W) :=
  fun F hF a ha b hb c hc => funext fun i =>
    congrArg Multiplicative.ofAdd (hW i F hF a ha b hb c hc)

/-- The values of a boundary cocycle of parities add up on each boundary triangle. -/
theorem add_eq_of_isBoundaryCocycle (hW : IsBoundaryCocycle K (parityLabel W)) (i : ι)
    {F : Finset V} (hF : K.IsBoundaryTriangle F) :
    ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, W i a b + W i b c = W i a c :=
  fun a ha b hb c hc => congrArg Multiplicative.toAdd (congrFun (hW F hF a ha b hb c hc) i)

/-- An edge on the boundary lies in two boundary triangles. -/
theorem card_boundary_trianglesAt_eq (hK : K.IsPseudoManifold) {x : Finset V × ℤ}
    (hx : x ∈ P.pts) (he : K.IsBoundaryEdge x.1) :
    {F ∈ K.trianglesAt x.1 | (K.tetsAt F).card = 1}.card = 2 := by
  classical
  have e : {F ∈ K.trianglesAt x.1 | (K.tetsAt F).card = 1} =
      {F ∈ K.trianglesAt x.1 | K.IsBoundaryTriangle F} :=
    Finset.filter_congr fun F hF => ⟨fun h => ⟨(Finset.mem_filter.1 hF).1, h⟩, fun h => h.2⟩
  obtain ⟨F, hF, hb⟩ := he
  have h₂ := card_boundary_trianglesAt_le hK (P.mem_edges x hx)
  have h₁ : 0 < {F ∈ K.trianglesAt x.1 | K.IsBoundaryTriangle F}.card :=
    Finset.card_pos.2 ⟨F, Finset.mem_filter.2 ⟨hF, hb⟩⟩
  have h₀ := ZMod.natCast_eq_zero_iff_even.1 (hK.even_boundary_trianglesAt (P.card_fst hx))
  rw [e]
  obtain ⟨k, hk⟩ := h₀
  omega

/-- In an acyclic connected pattern the boundary arcs are connected. -/
theorem eq_of_constant_boundary (hK : K.IsPseudoManifold) (hc : P.IsConnected)
    (ha : P.IsAcyclic) {f : Finset V × ℤ → ZMod 2}
    (hf : ∀ F x, K.IsBoundaryTriangle F → P.IsIncidence F x → f (P.partner F x) = f x)
    {x y : Finset V × ℤ} (hx : x ∈ P.pts) (hxe : K.IsBoundaryEdge x.1) (hy : y ∈ P.pts)
    (hye : K.IsBoundaryEdge y.1) : f x = f y := by
  classical
  let R := Relation.EqvGen fun v w => ∃ F, (F, v) ∈ P.incidences ∧ w = P.partner F v
  have hR : R x y := by
    have h := hc.2 (fun u => if R x u then 1 else 0) (fun F u hi => by
      have hr : R u (P.partner F u) :=
        Relation.EqvGen.rel _ _ ⟨F, mem_incidences.2 hi, rfl⟩
      exact if_congr ⟨fun h => .trans _ _ _ h (.symm _ _ hr), fun h => .trans _ _ _ h hr⟩
        rfl rfl) x hx y hy
    simp only [if_pos (show R x x from .refl _)] at h
    by_contra hn
    rw [if_neg hn] at h
    exact one_ne_zero h
  obtain ⟨γ, hγ, -, hγb⟩ := NormalSurfaces.Haken.exists_chain_of_eqvGen
    (fun i hi => mem_incidences.1 hi)
    (fun i hi => mem_incidences.2 (mem_incidences.1 hi).partner) hR
  obtain ⟨X, hX, hXγ⟩ := exists_region_of_relCycle hK ha hc hγ fun u hu => by
    have h₁ : u ≠ x := fun e => hu (e ▸ hxe)
    have h₂ : u ≠ y := fun e => hu (e ▸ hye)
    simp [hγb, h₁, h₂]
  obtain ⟨hfc, hfb⟩ := frontier_mem_cycles hX
  have hsum := NormalSurfaces.Haken.sum_mul_boundary_eq_zero (P := P) (A := P.boundaryIncidences)
    (fun i hi => (mem_boundaryIncidences.1 hi).1)
    (fun i hi => mem_boundaryIncidences.2
      ⟨(mem_boundaryIncidences.1 hi).1.partner, (mem_boundaryIncidences.1 hi).2⟩)
    (c := γ + P.frontier X) (add_mem hγ hfc) (fun F u hn => by
      by_cases hi : P.IsIncidence F u
      · rw [Pi.add_apply, Pi.add_apply,
          hXγ F u hi fun hb => hn (mem_boundaryIncidences.2 ⟨hi, hb⟩)]
        exact CharTwo.add_self_eq_zero _
      · simp [hγ.1 F u hi, Pattern.frontier, hi])
    (φ := f) fun i hi => hf _ _ (mem_boundaryIncidences.1 hi).2 (mem_boundaryIncidences.1 hi).1
  rw [map_add, hγb, LinearMap.mem_ker.1 hfb, add_zero,
    NormalSurfaces.Haken.sum_mul_single_add_single hx hy] at hsum
  exact CharTwo.add_eq_zero.1 hsum

/-- **An essential rim is odd for one of the cocycles.** -/
theorem exists_countOn_eq_one (hK : K.IsPseudoManifold)
    (hW : IsBoundaryCocycle K (parityLabel W)) (hP : IsDisc (parityLabel W) P) :
    ∃ i, (P.countOn (K.capEdges (W i)) : ZMod 2) = 1 := by
  by_contra hno
  push Not at hno
  choose ψ hψ using fun i => exists_potential (P := P) (w := W i)
    (fun x hx => card_boundary_trianglesAt_eq hK hx)
    (fun f hf x hx hxe y hy hye => eq_of_constant_boundary hK hP.isConnected hP.isAcyclic hf hx
      hxe hy hye)
    (by
      have h := hno i
      generalize (P.countOn (K.capEdges (W i)) : ZMod 2) = n at h ⊢
      revert n
      decide)
  refine hP.essential (fun x i => Multiplicative.ofAdd (ψ i x)) fun F x hi hb a b hxa hyb =>
    funext fun i => congrArg Multiplicative.ofAdd ?_
  have h := rimValue_add_rimValue (add_eq_of_isBoundaryCocycle hW i hb) ⟨a, hxa.1⟩ ⟨b, hyb.1⟩
    hi.2.2 hi.partner.2.2
  rw [(x.1.isLeast_min' ⟨a, hxa.1⟩).unique hxa,
    ((P.partner F x).1.isLeast_min' ⟨b, hyb.1⟩).unique hyb, hψ i F x hb hi] at h
  change ψ i (P.partner F x) = ψ i x + W i a b
  rw [← h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- A rim that is odd for one of the cocycles is essential. -/
theorem isEssentialRim_of_countOn_eq_one (hK : K.IsPseudoManifold)
    (hW : IsBoundaryCocycle K (parityLabel W)) {i : ι}
    (h : (P.countOn (K.capEdges (W i)) : ZMod 2) = 1) : IsEssentialRim P (parityLabel W) := by
  intro f hf
  refine one_ne_zero (h.symm.trans
    (countOn_capEdges_eq_zero hK (fun x => Multiplicative.toAdd (f x i)) fun F x hb hi => ?_))
  have hxn : x.1.Nonempty := Finset.card_pos.1 (by rw [P.card_fst hi.2.1]; norm_num)
  have hyn : (P.partner F x).1.Nonempty :=
    Finset.card_pos.1 (by rw [P.card_fst hi.partner.2.1]; norm_num)
  rw [rimValue_add_rimValue (add_eq_of_isBoundaryCocycle hW i hb) hxn hyn hi.2.2 hi.partner.2.2]
  have e := congrArg Multiplicative.toAdd (congrFun (hf F x hi hb _ _
    (x.1.isLeast_min' hxn) ((P.partner F x).1.isLeast_min' hyn)) i)
  change _ = Multiplicative.toAdd (f x i) + W i _ _ at e
  rw [e, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Removing a pair of neighbours keeps the parity of the points on a set of edges. -/
theorem countOn_deletePair_eq {a b : Finset V × ℤ} (h : P.IsAdjacent a b)
    (m : Finset (Finset V)) :
    ((deletePair h).countOn m : ZMod 2) = P.countOn m := by
  rw [← countOn_deletePair h m, Nat.cast_add]
  split_ifs
  · exact (add_eq_left.2 rfl).symm
  · rw [Nat.cast_zero, add_zero]

variable {G : Type*} [Group G] {g : V → V → G}

/-- A disc pattern with no point on the given edges. -/
structure IsDiscOff (g : V → V → G) (Z : Set (Finset V)) (P : K.Pattern) : Prop where
  isDisc : IsDisc g P
  fst_notMem : ∀ x ∈ P.pts, x.1 ∉ Z

/-- An acyclic pattern with essential rim off some edges has a disc among its parts, lighter
unless it is one itself. -/
theorem exists_isDiscOff_weight_le (hP : P.IsAcyclic) (hE : IsEssentialRim P g)
    (hZ : ∀ x ∈ P.pts, x.1 ∉ Z) :
    ∃ Q : K.Pattern, IsDiscOff g Z Q ∧ (Q.weight < P.weight ∨ Q = P) := by
  classical
  by_cases hc : P.IsConnected
  · exact ⟨P, ⟨⟨hc, hP, hE⟩, hZ⟩, Or.inr rfl⟩
  -- otherwise a part with essential rim is lighter
  induction hn : P.weight using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    obtain ⟨x₀, hx₀⟩ : P.pts.Nonempty := by
      obtain ⟨F, x, hi, -⟩ := hE.exists_boundary_incidence
      exact ⟨x, hi.2.1⟩
    simp only [Pattern.IsConnected, not_and, not_forall] at hc
    obtain ⟨f, hf, x, hx, y, hy, hxy⟩ := hc ⟨x₀, hx₀⟩
    let R : ZMod 2 → K.Pattern := fun v =>
      P.ofClosed {z ∈ P.pts | f z = v} (Finset.filter_subset _ _) fun F z hi hz =>
        Finset.mem_filter.2 ⟨hi.partner.2.1, (hf F z hi).trans (Finset.mem_filter.1 hz).2⟩
    obtain ⟨v, hv⟩ : ∃ v, IsEssentialRim (R v) g := by
      by_contra hno
      simp only [IsEssentialRim, not_exists, not_forall, not_not] at hno
      choose l hl using hno
      exact hE (fun z => l (f z) z) fun F z hi hb p q hp hq =>
        (congrArg (fun u => l u (P.partner F z)) (hf F z hi)).trans
          (hl (f z) F z ⟨hi.1, Finset.mem_filter.2 ⟨hi.2.1, rfl⟩, hi.2.2⟩ hb p q hp hq)
    have hlt : (R v).weight < n := hn ▸ Finset.card_lt_card
      (Finset.filter_ssubset.2 (by
        by_contra h
        push Not at h
        exact hxy ((h x hx).trans (h y hy).symm)))
    have hZv : ∀ z ∈ (R v).pts, z.1 ∉ Z := fun z hz => hZ z (Finset.mem_filter.1 hz).1
    by_cases hc' : (R v).IsConnected
    · exact ⟨R v, ⟨⟨hc', hP.ofClosed, hv⟩, hZv⟩, Or.inl hlt⟩
    obtain ⟨Q, hQ, hle⟩ := ih _ hlt hP.ofClosed hv hZv hc' rfl
    refine ⟨Q, hQ, Or.inl ?_⟩
    rcases hle with hle | rfl
    exacts [hle.trans hlt, hlt]

/-- A disc pattern off some edges of least weight is reduced. -/
theorem IsDiscOff.isReduced_of_least (hK : K.IsPseudoManifold)
    (hW : IsBoundaryCocycle K (parityLabel W)) (hP : IsDiscOff (parityLabel W) Z P)
    (hmin : ∀ Q : K.Pattern, IsDiscOff (parityLabel W) Z Q → P.weight ≤ Q.weight) :
    P.IsReduced := by
  by_contra hred
  obtain ⟨a, b, h, hr⟩ := exists_isRemovable hred
  obtain ⟨i, hi⟩ := exists_countOn_eq_one hK hW hP.isDisc
  obtain ⟨Q, hQ, hle⟩ := exists_isDiscOff_weight_le
    (isAcyclic_deletePair hK hP.isDisc.isAcyclic h hr)
    (isEssentialRim_of_countOn_eq_one hK hW (i := i) (by rw [countOn_deletePair_eq h, hi]))
    (Z := Z) fun x hx => hP.fst_notMem x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have := hmin Q hQ
  have := weight_deletePair h
  rcases hle with hle | rfl <;> omega

/-- One exchange at an innermost candidate stays off the given edges: it gives a disc pattern that
is lighter, or no heavier and shorter by the saving at a crossing. -/
theorem exists_isDiscOff_exchanged {Q : K.Pattern} {t s : Finset V × ℤ → ℝ}
    {γ : Finset (ArcPair V)} {b : Finset V × ℤ → ZMod 2} {d : ℝ}
    (hI : IsInnermost P t Q s γ b) (h : Setting P t Q s) (hg : IsBoundaryCocycle K g)
    (hP : IsDiscOff g Z P) (hQ : IsDiscOff g Z Q) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hsP : IsSeparated P t d) (hsQ : IsSeparated Q s d) :
    ∃ R : K.Pattern, IsDiscOff g Z R ∧ (R.weight < P.weight ∨ ∃ r F x z q, IsPlacing R r ∧
      R.weight ≤ P.weight ∧ Crosses P t Q s F x z q ∧
        energy R r + d * arcSaving P t Q s F x z q ≤ energy P t) := by
  classical
  obtain ⟨f, hf, hno⟩ := exists_no_endLabel hI h hg hP.isDisc.essential
  have hS := hI.splice h hf.isColour
  have hrim : (∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1) →
      (∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → f x + 1 = 1) ∧
        ∀ F x, Q.IsIncidence F x → K.IsBoundaryTriangle F → b x = 0 :=
    fun hb => ⟨fun F x hi hF => by rw [hf.rim hb F x hi hF, zero_add],
      hI.isCandidate.rim fun c hc => by
        obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
        exact hb c' hc'⟩
  obtain ⟨F₀, x₀, hx₀, hF₀⟩ := hQ.isDisc.essential.exists_boundary_incidence
  have hZ : ∀ e ∈ hS.exchanged.pts, e.1 ∉ Z := fun e he => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
    rcases u with x | x
    · exact hP.fst_notMem x (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hu)).1
    · exact hQ.fst_notMem x (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hu)).1
  obtain ⟨R, hR, hR'⟩ := exists_isDiscOff_weight_le
    (hS.isAcyclic_exchanged hrim ⟨F₀, x₀, hx₀, hx₀.1, hF₀⟩)
    (hS.isEssentialRim_exchanged hno) hZ
  have hw := hS.weight_exchanged_eq
  have hf₁ := colourWeight_add_compl P f
  have hcost := Prod.Lex.le_iff.1 (hI.cost_le f hf)
  simp only [colourCost, ofLex_toLex] at hcost
  rcases hR' with hlt | rfl
  · exact ⟨R, hR, Or.inl (by omega)⟩
  rcases hcost with hlt | ⟨heq, hrest⟩
  · exact ⟨_, hR, Or.inl (by omega)⟩
  obtain ⟨F, x, z, q, hX, hsave⟩ := hS.exists_saving d hd hd₁ hsP hsQ
  refine ⟨_, hR, Or.inr ⟨_, F, x, z, q, hS.isPlacing_exchanged, by omega, hX, ?_⟩⟩
  have hE : colourEnergy Q s P t b (jumpOf (γ.image flipPair)) ≤
      colourEnergy P t Q s f (jumpOf γ) := by
    rcases Prod.Lex.le_iff.1 hrest with h' | ⟨h', -⟩
    exacts [le_of_lt h', le_of_eq h']
  have hsum := h.colourEnergy_add_compl f (jumpOf γ)
  simp only [colourEnergy] at hE hsum
  rw [hS.energy_exchanged]
  linarith

/-- **Disc patterns off given edges have the exchange property.** -/
theorem hasExchange_isDiscOff (hK : K.IsPseudoManifold)
    (hW : IsBoundaryCocycle K (parityLabel W)) :
    HasExchange (IsDiscOff (parityLabel W) Z : K.Pattern → Prop) := by
  rintro P t Q s hP hQ hPmin hQmin ht hs hno d hd hd₁ hsP hsQ ⟨F, x, z, q, hX⟩
  have h : Setting P t Q s := ⟨hK, hP.isReduced_of_least hK hW hPmin,
    hQ.isReduced_of_least hK hW hQmin, hP.isDisc.isConnected, hQ.isDisc.isConnected,
    hP.isDisc.isAcyclic, hQ.isDisc.isAcyclic, ht, hs, hno⟩
  have rimOf : ∀ {P : K.Pattern}, IsDiscOff (parityLabel W) Z P →
      ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F := fun hP => by
    obtain ⟨F, x, hi, hb⟩ := hP.isDisc.essential.exists_boundary_incidence
    exact ⟨F, x, hi, hi.1, hb⟩
  rcases exists_isInnermost h (h.crossings_nonempty hX) (rimOf hP) (rimOf hQ) with
    ⟨γ, b, hI⟩ | ⟨γ, b, hI⟩
  · obtain ⟨R, hR, hlt | ⟨r, F, x, z, q, hr, hw, hX, he⟩⟩ :=
      exists_isDiscOff_exchanged hI h hW hP hQ hd hd₁ hsP hsQ
    exacts [⟨R, hR, Or.inl hlt⟩,
      ⟨R, hR, Or.inr ⟨r, F, x, z, q, hr, hw, hX, he.trans (le_max_left _ _)⟩⟩]
  · have hwQ : Q.weight = P.weight := le_antisymm (hQmin P hP) (hPmin Q hQ)
    obtain ⟨R, hR, hlt | ⟨r, F, x, z, q, hr, hw, ⟨hz, hx, hq⟩, he⟩⟩ :=
      exists_isDiscOff_exchanged hI h.symm hW hQ hP hd hd₁ hsQ hsP
    · exact ⟨R, hR, Or.inl (hwQ ▸ hlt)⟩
    · refine ⟨R, hR, Or.inr ⟨r, F, z, x, q, hr, hwQ ▸ hw, ⟨hx, hz, hq.mem_snd, hq.mem_fst⟩,
        le_trans (le_of_eq ?_) (he.trans (le_max_right _ _))⟩⟩
      rw [arcSaving, arcSaving, saving_swap]

end LowDimensionalTopology.Tower
