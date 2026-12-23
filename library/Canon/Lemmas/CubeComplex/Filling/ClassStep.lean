/-
One class of the induction for images of deep fillings.
-/
import Canon.Lemmas.CubeComplex.Agol.ProperCofiniteSystem
import Canon.Lemmas.CubeComplex.Combination.Stages
import Canon.Lemmas.CubeComplex.Combination.Theorem
import Canon.Lemmas.CubeComplex.Filling.ComponentImage
import Canon.Lemmas.CubeComplex.Filling.ComponentPairs
import Canon.Lemmas.CubeComplex.Filling.LinkedWall
import Canon.Lemmas.CubeComplex.Filling.ParityClass
import Canon.Lemmas.CubeComplex.Filling.RegionPieces

/-!
# One class

Let `K` be the kernel of a deep family of a prepared system, with a word-hyperbolic cubulated
quotient. If for one class the images of the stabilisers of regions and of hyperplanes have
separable quasiconvex subgroups when they are quasiconvex, then so has the quotient: it acts on
the tree of regions and components modulo `K`, the regions coloured by the parity of the class,
and combination in two stages applies.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.hasSeparableQuasiconvexSubgroups_quotient_of_class`.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L n : ℕ} {N : ι → Subgroup G}

/-- An element crosses a class evenly. -/
theorem IsPrepared.parityBetween_classSet_smul (hS : S.IsPrepared G δ B R) (g : G) (v : V) :
    S.X.parityBetween (S.classSet n) v (g • v) = 0 := by
  obtain ⟨m, hm⟩ := hS.even g v n
  rw [parityBetween]
  change (({q | S.cls q = n ∧ S.X.side q v ≠ S.X.side q (g • v)}.ncard : ℕ) : ZMod 2) = 0
  rw [hm, Nat.cast_add, CharTwo.add_self_eq_zero]

omit [Group G] [MulAction G V] [MulAction G P] [MulAction G ι] in
/-- Vertices of one region cross a class evenly. -/
theorem parityBetween_classSet_of_regionNode_eq {v w : V}
    (h : S.regionNode n v = S.regionNode n w) : S.X.parityBetween (S.classSet n) v w = 0 := by
  have he : {q | q ∈ S.classSet n ∧ S.X.side q v ≠ S.X.side q w} = ∅ :=
    Set.eq_empty_of_forall_notMem fun q hq => hq.2 (regionOf_eq_iff.1 (Sum.inl.inj h) q hq.1)
  rw [parityBetween, he, Set.ncard_empty, Nat.cast_zero]

/-- **One class.** The quotient by the kernel of a deep family has separable quasiconvex
subgroups when it is word-hyperbolic and cubulated and, for some class, the images of the
stabilisers of regions and hyperplanes have them. -/
theorem IsPrepared.hasSeparableQuasiconvexSubgroups_quotient_of_class (hS : S.IsPrepared G δ B R)
    (hR : IsRadius δ B R) (hN : S.IsDeep G N L) (hL : 1000 * (δ + B + 1) ≤ L) (n : ℕ)
    {K : Subgroup G} [K.Normal] (hK : K = ⨆ i, N i) (hQ : Group.IsWordHyperbolic (G ⧸ K))
    (hamb : Agol.HasProperCofiniteSystem (G ⧸ K)) {T : Set (G ⧸ K)} (hT : T.Finite)
    (hTg : Subgroup.closure T = ⊤)
    (hregion : ∀ v : V, letI := hS.classAction n
      ((stabilizer G (S.regionNode n v)).map (QuotientGroup.mk' K)).IsQuasiconvex T →
        Group.HasSeparableQuasiconvexSubgroups
          ((stabilizer G (S.regionNode n v)).map (QuotientGroup.mk' K)))
    (hwall : ∀ (p : P) (v w : V), S.cls p = n → S.X.Step v p w →
      ((stabilizer G p).map (QuotientGroup.mk' K)).IsQuasiconvex T →
        Group.HasSeparableQuasiconvexSubgroups ((stabilizer G p).map (QuotientGroup.mk' K))) :
    Group.HasSeparableQuasiconvexSubgroups (G ⧸ K) := by
  classical
  let _ := hS.classAction n
  have hκ := fun κ : S.ClassComponent n =>
    hS.isQuasiconvex_map_stabilizer_component hR hN hL κ hK hQ hT hTg
  have := hS.finite_orbits_classNode n
  have hK' : K ≤ Subgroup.closure {g | g ∈ K ∧ ∃ x : S.ClassNode n, g • x = x} := by
    subst hK
    exact hS.iSup_le_closure_fixed n hN
  have hadj₀ : ∀ (g : G) a b, (S.classTree n).Adj a b → (S.classTree n).Adj (g • a) (g • b) :=
    fun g _ _ h => hS.classTree_adj_smul n g h
  set U := orbitTree (S.classTree n) K
  have hU : U.IsTree := isTree_orbitTree hS.isTree_classTree hadj₀ hK'
  have hadj : ∀ (q : G ⧸ K) a b, U.Adj a b → U.Adj (q • a) (q • b) :=
    fun q _ _ h => orbitTree_adj_smul hadj₀ q h
  have hinv : ∀ (q : G ⧸ K) a b, U.Adj a b → q • a = b → q • b ≠ a := fun q _ _ h =>
    smul_ne_of_orbitTree_adj hS.isTree_classTree hadj₀ hK'
      (fun g _ _ h e _ => hS.classTree_smul_ne n g h e) q h
  have := finite_orbits_orbitNode (K := K) (α := S.ClassNode n) (G := G)
  have hloc := exists_finite_neighbours_orbitNode (K := K) hadj₀
    (hS.exists_finite_neighbours_classNode n)
  -- an edge joins the orbit of a region and that of a component
  have hlift : ∀ {a} {y}, U.Adj (orbitNode K a) y →
      ∃ b, (S.classTree n).Adj a b ∧ orbitNode K b = y :=
    fun h => exists_adj_of_orbitTree_adj hadj₀ h
  let Reg : Set (OrbitNode K (S.ClassNode n)) := {x | ∃ v, x = orbitNode K (S.regionNode n v)}
  have hcompNot : ∀ κ, orbitNode K (Sum.inr κ : S.ClassNode n) ∉ Reg := by
    rintro κ ⟨v, h⟩
    obtain ⟨k, -, hk⟩ := SimpleGraph.orbit_mk_eq_iff.1 h
    rw [hS.smul_regionNode] at hk
    exact Sum.inl_ne_inr hk
  have hnode : ∀ x, (∃ v, x = orbitNode K (S.regionNode n v)) ∨
      ∃ κ, x = orbitNode K (Sum.inr κ : S.ClassNode n) := fun x => by
    obtain ⟨A | κ, rfl⟩ := orbitNode_surjective x
    · obtain ⟨v, rfl⟩ := regionOf_surjective A
      exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨κ, rfl⟩
  have hregAdj : ∀ {v y}, U.Adj (orbitNode K (S.regionNode n v)) y →
      ∃ κ, (S.classTree n).Adj (S.regionNode n v) (Sum.inr κ) ∧ orbitNode K (Sum.inr κ) = y := by
    intro v y h
    obtain ⟨b, hb, rfl⟩ := hlift h
    rcases classTree_adj_cases hb with ⟨A, κ, -, rfl⟩ | ⟨A, κ, e, -⟩
    · exact ⟨κ, hb, rfl⟩
    · exact absurd e Sum.inl_ne_inr
  have hcompAdj : ∀ {κ y}, U.Adj (orbitNode K (Sum.inr κ : S.ClassNode n)) y →
      ∃ v, (S.classTree n).Adj (S.regionNode n v) (Sum.inr κ) ∧
        orbitNode K (S.regionNode n v) = y := by
    intro κ y h
    obtain ⟨b, hb, rfl⟩ := hlift h
    rcases classTree_adj_cases hb with ⟨A, κ', e, -⟩ | ⟨A, κ', -, rfl⟩
    · exact absurd e Sum.inr_ne_inl
    · obtain ⟨v, rfl⟩ := regionOf_surjective A
      exact ⟨v, hb.symm, rfl⟩
  have hbip : ∀ a b, U.Adj a b → (a ∈ Reg ↔ b ∉ Reg) := by
    intro a b h
    rcases hnode a with ⟨v, rfl⟩ | ⟨κ, rfl⟩
    · obtain ⟨κ, -, rfl⟩ := hregAdj h
      exact iff_of_true ⟨v, rfl⟩ (hcompNot κ)
    · obtain ⟨v, -, rfl⟩ := hcompAdj h
      exact iff_of_false (hcompNot κ) fun h => h ⟨v, rfl⟩
  -- the parity from a fixed vertex
  obtain ⟨o⟩ := hS.nonempty
  have hpar : ∀ {v w}, orbitNode K (S.regionNode n v) = orbitNode K (S.regionNode n w) →
      S.X.parityBetween (S.classSet n) o v = S.X.parityBetween (S.classSet n) o w := by
    intro v w h
    obtain ⟨k, -, hk⟩ := SimpleGraph.orbit_mk_eq_iff.1 h
    rw [hS.smul_regionNode] at hk
    rw [← parityBetween_add (S.classSet n) o (k • w) v,
      parityBetween_classSet_of_regionNode_eq hk, add_zero,
      ← parityBetween_add (S.classSet n) o w (k • w), hS.parityBetween_classSet_smul, add_zero]
  let odd : OrbitNode K (S.ClassNode n) → Prop := fun x =>
    ∃ v, x = orbitNode K (S.regionNode n v) ∧ S.X.parityBetween (S.classSet n) o v = 1
  have hoddReg : ∀ v, odd (orbitNode K (S.regionNode n v)) ↔
      S.X.parityBetween (S.classSet n) o v = 1 :=
    fun v => ⟨fun ⟨w, hw, h1⟩ => (hpar hw).trans h1, fun h => ⟨v, rfl, h⟩⟩
  have hmove : ∀ (q : G ⧸ K) x, odd x → odd (q • x) := by
    rintro q x ⟨v, rfl, h⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨g • v, by rw [coe_smul_orbitNode, hS.smul_regionNode], ?_⟩
    rw [← parityBetween_add (S.classSet n) o v (g • v), hS.parityBetween_classSet_smul, add_zero, h]
  -- stabilisers in the quotient
  have hUedge : ∀ a b, U.Adj a b →
      (stabilizer (G ⧸ K) a ⊓ stabilizer (G ⧸ K) b).IsQuasiconvex T := by
    have key : ∀ v κ, (S.classTree n).Adj (S.regionNode n v) (Sum.inr κ) →
        (stabilizer (G ⧸ K) (orbitNode K (S.regionNode n v)) ⊓
          stabilizer (G ⧸ K) (orbitNode K (Sum.inr κ : S.ClassNode n))).IsQuasiconvex T :=
      fun v κ h => by
        rw [stabilizer_orbitNode_inf hS.isTree_classTree hadj₀ hK' h]
        exact hS.isQuasiconvex_map_stabilizer_region_component hR hN hL hK hQ hT hTg h
    intro a b h
    rcases hnode a with ⟨v, rfl⟩ | ⟨κ, rfl⟩
    · obtain ⟨κ, hc, rfl⟩ := hregAdj h
      exact key v κ hc
    · obtain ⟨v, hc, rfl⟩ := hcompAdj h
      rw [inf_comm]
      exact key v κ hc
  obtain ⟨W, P', _, _, X, hstep, _, _, hnext, hstab, -⟩ := hamb
  have hcc : ∀ {J : Subgroup (G ⧸ K)}, J.IsQuasiconvex T → Agol.IsConvexCocompact X J :=
    Agol.isConvexCocompact_of_isQuasiconvex hQ hstep hnext hstab hT hTg
  have hcomb := Agol.hasCombinations hstep hnext hstab hQ
  refine Agol.hasSeparableQuasiconvexSubgroups_of_parity_tree hQ hstep hnext hstab hcomb hT hTg
    hU hadj hinv hloc hUedge Reg ?_ hbip odd
    (fun q x => ⟨fun h => by simpa using hmove q⁻¹ _ h, hmove q x⟩) ?_ ?_ ?_
  · rintro q _ ⟨v, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g • v, by rw [coe_smul_orbitNode, hS.smul_regionNode]⟩
  · rintro _ ⟨v, rfl⟩ b c hb hc hbc
    obtain ⟨κ, -, rfl⟩ := hregAdj hb
    obtain ⟨κ', -, rfl⟩ := hregAdj hc
    exact (hS.finite_inf_stabilizer_orbitNode_component hR hN hL hK hbc).subset
      fun q hq => ⟨hq.1.2, hq.2⟩
  · intro a ha b c hb hc hbc hodd
    obtain ⟨κ, rfl⟩ := (hnode a).resolve_left ha
    refine hS.finite_stabilizer_component_region_region hR hN
      ((Nat.mul_le_mul_right _ (by norm_num)).trans hL) hK hb hc hbc fun v w p hp hs hv hw => ?_
    -- the regions beside a hyperplane of the class have different parities
    subst hv hw
    have h2 : S.X.parityBetween (S.classSet n) o v = S.X.parityBetween (S.classSet n) o w := by
      revert hodd
      rw [hoddReg, hoddReg]
      generalize S.X.parityBetween (S.classSet n) o v = s
      generalize S.X.parityBetween (S.classSet n) o w = t
      revert s t
      decide
    refine hs.parityBetween_eq_zero_iff.1 ?_ hp
    rw [← parityBetween_add (S.classSet n) v o w, parityBetween_comm, h2,
      CharTwo.add_self_eq_zero]
  · intro a
    rcases hnode a with ⟨v, rfl⟩ | ⟨κ, rfl⟩
    · obtain ⟨B', hB', hB''⟩ := hloc (orbitNode K (S.regionNode n v))
      have hq := isQuasiconvex_stabilizer_of_tree hQ hT hTg hU hadj hB' hB'' (hUedge _)
      rw [stabilizer_orbitNode] at hq ⊢
      exact hregion v hq
    · rw [stabilizer_orbitNode]
      refine hS.good_map_stabilizer_component κ hR hN
        ((Nat.mul_le_mul_right _ (by norm_num)).trans hL) hK hcomb (fun J hJ => ?_) (hcc (hκ κ))
        fun p hp => ?_
      · have := hJ.to_subtype
        exact ⟨fun _ _ _ H _ => Subgroup.IsSeparable.of_finiteIndex H,
          hcc (Subgroup.isQuasiconvex_of_finite hTg)⟩
      · have hq := hS.isQuasiconvex_map_stabilizer_wall κ hR hN
          ((Nat.mul_le_mul_right _ (by norm_num)).trans hL) hK hQ hT hTg (hκ κ) hp
        obtain ⟨v, w, hs⟩ := hp.1.2
        exact ⟨hwall p v w hp.1.1 hs hq, hcc hq⟩

end CubeComplex.Filling.Setting
