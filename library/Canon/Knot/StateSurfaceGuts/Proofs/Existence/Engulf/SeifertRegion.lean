/-
Regions of components whose loops have cyclic words.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Sections
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Word
import Canon.Lemmas.SkeinStructure.Guts.CyclicWords

/-!
# A component with cyclic words has two sections in a region

Permute the half-edges of each region without a fixed one and follow the crossings of the discs:
every half-edge begins a closed walk, whose word is cyclically reduced as a region holds one
section on a side.  If the words of the loops are powers of one element, two of any three such
walks from one region begin alike, so the region has two sections at most.

## Main results

* `SkeinStructure.Guts.exists_perm_of_key`: a permutation moving every point within its class.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.joinedIn_region`: regions are path connected.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.not_three_sides`: two sections at most.
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A finite type whose classes have two members or more has a permutation that moves every
member within its class. -/
theorem exists_perm_of_key {H K : Type*} [Finite H] (key : H → K)
    (h : ∀ a, ∃ b, b ≠ a ∧ key b = key a) :
    ∃ π : Equiv.Perm H, ∀ a, π a ≠ a ∧ key (π a) = key a := by
  classical
  have := Fintype.ofFinite H
  have hf : ∀ k, ∃ π : Equiv.Perm {a // key a = k}, ∀ a, π a ≠ a := by
    intro k
    let e := Fintype.equivFin {a // key a = k}
    refine ⟨e.trans ((finRotate _).trans e.symm), fun a ha => ?_⟩
    obtain ⟨b, hb, hbk⟩ := h a.1
    have hcard : 2 ≤ Fintype.card {a // key a = k} :=
      Fintype.one_lt_card_iff.2 ⟨a, ⟨b, hbk.trans a.2⟩, fun e => hb (congrArg Subtype.val e).symm⟩
    have hfix : finRotate (Fintype.card {a // key a = k}) (e a) = e a := by
      simpa using congrArg e ha
    revert hfix hcard
    generalize e a = j
    generalize Fintype.card {a // key a = k} = n at j
    intro hcard hfix
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [finRotate_apply] at hfix
    simp at hfix
  choose π hπ using hf
  let e := Equiv.sigmaFiberEquiv key
  refine ⟨e.symm.trans ((Equiv.sigmaCongrRight π).trans e), fun a => ?_⟩
  have hval : e.symm.trans ((Equiv.sigmaCongrRight π).trans e) a = (π (key a) ⟨a, rfl⟩).1 := rfl
  rw [hval]
  exact ⟨fun ha => hπ _ _ (Subtype.ext ha), (π (key a) ⟨a, rfl⟩).2⟩

namespace DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}
  (T : D.ThinPosition C)
include T

/-- Two points of a region are joined in it. -/
theorem joinedIn_region (hX : IsPared P) (hm : 0 < m) {x a b : X} (ha : a ∈ D.region C x)
    (hb : b ∈ D.region C x) : JoinedIn (D.region C x) a b := by
  have := hX.connectedSpace
  have hx : x ∈ C ∩ D.cut := connectedComponentIn_nonempty_iff.1 ⟨a, ha⟩
  obtain ⟨𝒦, h𝒦⟩ := T.walls.exists_regions T.isNormal.isFibred.2.1 T.slab_mem_iff isClosed_empty
    (disjoint_empty _) hX.isManifold hm hx.2
  obtain ⟨f, -⟩ := (h𝒦 x ⟨hx.1, mem_connectedComponentIn hx.2⟩).2.1
  have : PathConnectedSpace (closedBall (0 : ℂ × ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ × ℝ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  let γ := (PathConnectedSpace.somePath (f ⟨a, ha⟩) (f ⟨b, hb⟩)).map
    (continuous_subtype_val.comp f.symm.continuous)
  exact ⟨γ.cast (by simp) (by simp), fun t => (f.symm _).2⟩

/-- **In a component with cyclic words a region meets two sides at most.** -/
theorem not_three_sides (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {y : X} {g : FreeGroup (Fin m)}
    (hg : ∀ γ : Path y y, (∀ t, γ t ∈ connectedComponentIn C y) →
      D.word γ ∈ Subgroup.zpowers g)
    (w : Fin 3 → Fin m × Bool) (hw : Function.Injective w) (z : Fin 3 → closedBall (0 : ℂ) 1) :
    ¬ ∀ n, D.side (w n).1 (w n).2 (z n) ∈ D.region C y := by
  classical
  intro hz
  have := hX.connectedSpace
  set O := connectedComponentIn C y with hO
  have hregC : ∀ x, D.region C x ⊆ C := fun x v hv => (connectedComponentIn_subset _ _ hv).1
  have hRO : ∀ {x}, x ∈ O → D.region C x ⊆ O := fun {x} hx v hv => by
    rw [hO, connectedComponentIn_eq hx]
    exact connectedComponentIn_mono x inter_subset_left hv
  -- the half-edges: a side and a region at it
  let H := {p : (Fin m × Bool) × Set X // ∃ v, D.side p.1.1 p.1.2 v ∈ p.2 ∧
    p.2 = D.region C (D.side p.1.1 p.1.2 v) ∧ D.side p.1.1 p.1.2 v ∈ O}
  have : Finite H := by
    have := (T.walls.finite_regions T.isNormal.isFibred.2.1 T.slab_mem_iff isClosed_empty
      (disjoint_empty _) hX.isManifold hm).to_subtype
    refine Finite.of_injective (fun p : H => (⟨p.1.1, ⟨p.1.2, ?_⟩⟩ :
      (Fin m × Bool) × ↥(D.region C '' (C ∩ D.cut)))) fun p q e => ?_
    · obtain ⟨v, hv, e, hvO⟩ := p.2
      exact ⟨_, ⟨connectedComponentIn_subset C y hvO, side_mem_cut _ _ _⟩, e.symm⟩
    · simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      exact Subtype.ext (Prod.ext e.1 e.2)
  choose v hv hvR hvO using fun p : H => p.2
  have hvT : ∀ p : H, v p ∈ D.middleTrace C p.1.1.1 := fun p =>
    (T.isNormal.side_mem_iff _ _ _).1 (connectedComponentIn_subset C y (hvO p))
  have hcross : ∀ p : H, ∀ r : ℝ, |r| ≤ 1 → D.slab p.1.1.1 (v p, r) ∈ O := fun p r hr => by
    have hsub : (fun s => D.slab p.1.1.1 (v p, s)) '' Icc (-1) 1 ⊆ C := by
      rintro _ ⟨s, hs, rfl⟩
      exact (T.isNormal.slab_mem_iff _ _ s (abs_le.2 hs)).2 (hvT p)
    refine (connectedComponentIn_eq (hvO p)).symm.subset ?_
    refine (isPreconnected_Icc.image _ ((D.isOpenEmbedding_slab _).continuous.comp
      (Continuous.prodMk_right _)).continuousOn).subset_connectedComponentIn
        ⟨height p.1.1.2, by cases p.1.1.2 <;> simp [height], rfl⟩ hsub ⟨r, abs_le.1 hr, rfl⟩
  let opp : H → H := fun p => ⟨((p.1.1.1, !p.1.1.2),
    D.region C (D.side p.1.1.1 (!p.1.1.2) (v p))), v p,
    mem_connectedComponentIn ⟨(T.isNormal.side_mem_iff _ _ _).2 (hvT p), side_mem_cut _ _ _⟩, rfl,
    hcross p (height (!p.1.1.2)) (by cases p.1.1.2 <;> simp [height])⟩
  -- a half-edge is fixed by its side and a point of its section
  have hext : ∀ p q : H, p.1.1 = q.1.1 → D.side q.1.1.1 q.1.1.2 (v q) ∈ p.1.2 → p = q :=
    fun p q e hq => by
      refine Subtype.ext (Prod.ext e ?_)
      rw [hvR p] at hq ⊢
      rw [hvR q]
      exact connectedComponentIn_eq hq
  have hoppopp : Function.Involutive opp := fun p => by
    refine (hext _ p (by simp [opp]) ?_)
    -- the section of the opposite half-edge
    have h1 : D.side p.1.1.1 (!p.1.1.2) (v (opp p)) ∈
        D.region C (D.side p.1.1.1 (!p.1.1.2) (v p)) := hv (opp p)
    have h2 := (T.side_mem_region_iff hX hm (mem_connectedComponentIn
      (show D.side p.1.1.1 (!p.1.1.2) (v p) ∈ C ∩ D.cut from
        ⟨(T.isNormal.side_mem_iff _ _ _).2 (hvT p), side_mem_cut _ _ _⟩))).1 h1
    have h3 := T.side_mem_region_of_mem_component (b := p.1.1.2)
      (connectedComponentIn_subset (D.middleTrace C p.1.1.1) (v p) h2)
      (show v p ∈ connectedComponentIn (D.middleTrace C p.1.1.1) (v (opp p)) by
        rw [← connectedComponentIn_eq h2]
        exact mem_connectedComponentIn (hvT p))
    simpa [opp] using h3
  have hex : ∀ p : H, ∃ q : H, q ≠ p ∧ q.1.2 = p.1.2 := by
    intro p
    obtain ⟨j, ⟨u, hu, huj⟩, -⟩ := T.exists_meetingEdges_ne hX hD (hvT p)
    have huT := connectedComponentIn_subset _ _ hu
    obtain ⟨i', b', u', -, hne, hu', -, -⟩ :=
      T.exists_side_mem_face hX hP hm hD h2 (b := p.1.1.2) huT huj
    have hR : D.region C (D.side p.1.1.1 p.1.1.2 u) = p.1.2 := by
      rw [hvR p]
      exact (connectedComponentIn_eq (T.side_mem_region_of_mem_component (hvT p) hu)).symm
    rw [hR] at hu'
    refine ⟨⟨((i', b'), p.1.2), u', hu', ?_, hRO (hvO p) (hvR p ▸ hu')⟩,
      fun e => hne (congrArg (fun q : H => q.1.1) e), rfl⟩
    rw [hvR p] at hu' ⊢
    exact connectedComponentIn_eq hu'
  obtain ⟨π, hπ⟩ := exists_perm_of_key (fun p : H => p.1.2) hex
  let next : Equiv.Perm H := (hoppopp.toPerm opp).trans π
  let letter : H → Fin m × Bool := fun p => (p.1.1.1, !p.1.1.2)
  have hnext : ∀ p, ((letter p).1 = (letter (next p)).1 → (letter p).2 = (letter (next p)).2) := by
    intro p h1
    by_contra h2'
    refine (hπ (opp p)).1 (Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (hπ (opp p)).2))
    · exact h1.symm
    · show (next p).1.1.2 = !p.1.1.2
      simp only [letter] at h2'
      revert h2'
      cases (next p).1.1.2 <;> cases p.1.1.2 <;> simp
  -- the walk and its word
  have hwalk : ∀ (p : H) (n : ℕ), ∃ γ : Path (D.side p.1.1.1 p.1.1.2 (v p))
      (D.side ((next^[n]) p).1.1.1 ((next^[n]) p).1.1.2 (v ((next^[n]) p))),
      (∀ t, γ t ∈ O) ∧
        D.word γ = FreeGroup.mk ((List.range n).map fun s => letter ((next^[s]) p)) := by
    intro p n
    induction n with
    | zero =>
      refine ⟨Path.refl _, fun t => hvO p, ?_⟩
      exact (D.word_eq_one_of_forall_notMem (Path.refl _) fun t =>
        notMem_middle_of_mem_cut (side_mem_cut _ _ _)).trans rfl
    | succ n ih =>
      revert ih
      rw [Function.iterate_succ_apply']
      generalize hq : (next^[n]) p = q
      rintro ⟨γ, hγO, hγw⟩
      let δ : Path (D.side q.1.1.1 q.1.1.2 (v q)) (D.side q.1.1.1 (!q.1.1.2) (v q)) :=
        ⟨⟨fun t => D.slab q.1.1.1 (v q, height q.1.1.2 * (1 - 2 * (t : ℝ))),
          (D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)⟩, by simp [side],
          by cases q.1.1.2 <;> norm_num [side, height]⟩
      have hδO : ∀ t, δ t ∈ O := fun t => hcross q _ (by
        rw [abs_le]
        cases q.1.1.2 <;> simp [height] <;> constructor <;> linarith [t.2.1, t.2.2])
      have hδw : D.word δ = FreeGroup.mk [letter q] := by
        rw [word, D.crossings.hol_eq_of_forall_mem (some q.1.1.1) δ fun t => mem_range_self _]
        rw [side, side, crossings_g_slab, crossings_g_slab]
        cases hb : q.1.1.2 <;> norm_num [letter, height, hb] <;> rfl
      have hmem : D.side q.1.1.1 (!q.1.1.2) (v q) ∈ C ∩ D.cut :=
        ⟨connectedComponentIn_subset C y (δ.target ▸ hδO 1), side_mem_cut _ _ _⟩
      have hR : (next q).1.2 = D.region C (D.side q.1.1.1 (!q.1.1.2) (v q)) := (hπ (opp q)).2
      obtain ⟨ρ, hρ⟩ := T.joinedIn_region hX hm (mem_connectedComponentIn hmem)
        (show D.side (next q).1.1.1 (next q).1.1.2 (v (next q)) ∈
          D.region C (D.side q.1.1.1 (!q.1.1.2) (v q)) from hR ▸ hv (next q))
      refine ⟨(γ.trans δ).trans ρ, fun t => ?_, ?_⟩
      · have : range ((γ.trans δ).trans ρ) ⊆ O := by
          simp only [Path.trans_range, union_subset_iff, range_subset_iff]
          refine ⟨⟨hγO, hδO⟩, fun t => hRO ?_ (hρ t)⟩
          exact δ.target ▸ hδO 1
        exact this (mem_range_self t)
      · rw [word_trans, word_trans, hγw, hδw, D.word_eq_one_of_forall_notMem ρ fun t =>
          notMem_middle_of_mem_cut (connectedComponentIn_subset _ _ (hρ t)).2, mul_one,
          FreeGroup.mul_mk, List.range_succ, List.map_append, List.map_singleton, hq]
  -- three closed walks from the region
  have hyR : y ∈ C ∩ D.cut := connectedComponentIn_nonempty_iff.1 ⟨_, hz 0⟩
  let h₀ : Fin 3 → H := fun n => ⟨(w n, D.region C y), z n, hz n, connectedComponentIn_eq (hz n),
    hRO (mem_connectedComponentIn hyR.1) (hz n)⟩
  have hper : ∀ q, (next^[orderOf next]) q = q := fun q => by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hpos : 0 < orderOf next := orderOf_pos next
  let L : Fin 3 → List (Fin m × Bool) := fun n =>
    (List.range (orderOf next)).map fun s => letter ((next^[s]) (h₀ n))
  have hhead : ∀ n, (L n).head? = some (letter (h₀ n)) := fun n => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp [L, hk, List.range_succ_eq_map]
  obtain ⟨a, b, hab, he⟩ := exists_head_eq_of_mem_zpowers L (g := g)
    (fun n e => by simpa [e] using hhead n)
    (fun n => by
      refine FreeGroup.isCyclicallyReduced_iff.2 ⟨?_, ?_⟩
      · refine List.isChain_map _ |>.2 ((List.isChain_range _ _).2 fun s _ => ?_)
        rw [Function.iterate_succ_apply']
        exact hnext _
      · intro a ha c hc
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hhead] at hc
        obtain rfl : letter (h₀ n) = c := by simpa using hc
        obtain rfl : letter ((next^[k]) (h₀ n)) = a := by
          simpa [L, hk, List.range_succ] using ha
        have := hnext ((next^[k]) (h₀ n))
        rwa [show next ((next^[k]) (h₀ n)) = h₀ n by
          rw [← Function.iterate_succ_apply' (⇑next), ← hk, hper]] at this)
    fun n => by
      obtain ⟨γ, hγO, hγw⟩ := hwalk (h₀ n) (orderOf next)
      have hend : D.side ((next^[orderOf next]) (h₀ n)).1.1.1
          ((next^[orderOf next]) (h₀ n)).1.1.2 (v ((next^[orderOf next]) (h₀ n))) =
          D.side (h₀ n).1.1.1 (h₀ n).1.1.2 (v (h₀ n)) := by rw [hper]
      obtain ⟨α, hα⟩ := T.joinedIn_region hX hm (mem_connectedComponentIn hyR)
        (show D.side (h₀ n).1.1.1 (h₀ n).1.1.2 (v (h₀ n)) ∈ D.region C y from hv (h₀ n))
      have hαw : D.word α = 1 := D.word_eq_one_of_forall_notMem α fun t =>
        notMem_middle_of_mem_cut (connectedComponentIn_subset _ _ (hα t)).2
      have := hg ((α.trans (γ.cast rfl hend.symm)).trans α.symm) (fun t => by
        have : range ((α.trans (γ.cast rfl hend.symm)).trans α.symm) ⊆ O := by
          simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
          exact ⟨⟨fun t => hRO (mem_connectedComponentIn hyR.1) (hα t), fun t => hγO t⟩,
            fun t => hRO (mem_connectedComponentIn hyR.1) (hα t)⟩
        exact this (mem_range_self t))
      rw [word_trans, word_trans, word_symm, hαw,
        word_congr (γ := γ.cast rfl hend.symm) (γ' := γ) fun t => rfl, hγw] at this
      simpa [L] using this
  rw [hhead, hhead] at he
  have := Option.some.inj he
  simp only [letter, h₀, Prod.mk.injEq, Bool.not_inj_iff] at this
  exact hab (hw (Prod.ext this.1 this.2))

end DiscSystem.ThinPosition

end SkeinStructure.Guts

end
