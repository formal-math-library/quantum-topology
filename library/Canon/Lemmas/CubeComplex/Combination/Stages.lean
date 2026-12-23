/-
Combination in two stages over a tree with two-coloured regions.
-/
import Canon.Lemmas.CubeComplex.Combination.Trees
import Canon.Lemmas.GroupTheory.TreeSeparability.Contraction
import Canon.Lemmas.GroupTheory.TreeSeparability.Hyperbolic

/-!
# Combination in two stages

The trees of regions and components of a filled group are not acylindrical: the two regions
beside a hyperplane that is alone in its component have an infinite common stabiliser with the
component. Regions beside one hyperplane have different parities, though. Contracting what is
left of the tree without the regions of one parity gives an acylindrical tree, and so does the
other parity; a stabiliser of a node in both contracted trees fixes a node of the tree. So two
combinations suffice.

## Main results

* `CubeComplex.Agol.acylindrical_contraction`: the contracted tree is acylindrical.
* `CubeComplex.Agol.hasSeparableQuasiconvexSubgroups_of_parity_tree`: the two stages.
-/

open MulAction SimpleGraph SimpleGraph.IsTree

universe u

namespace CubeComplex.Agol

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

/-- The tree without the edges at a set of nodes. -/
def forestAvoiding (T : SimpleGraph α) (O : Set α) : SimpleGraph α where
  Adj a b := T.Adj a b ∧ a ∉ O ∧ b ∉ O
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [MulAction G α] in
/-- It is a subgraph of the tree. -/
theorem forestAvoiding_le (T : SimpleGraph α) (O : Set α) : forestAvoiding T O ≤ T :=
  fun _ _ h => h.1

omit [MulAction G α] in
/-- The avoided nodes stay alone. -/
theorem eq_of_reachable_forestAvoiding {O : Set α} {a b : α} (ha : a ∈ O)
    (h : (forestAvoiding T O).Reachable a b) : a = b := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hac _ => exact absurd ha hac.2.1

/-- It is invariant when the set is. -/
theorem forestAvoiding_adj_smul (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    {O : Set α} (hO : ∀ (g : G) a, a ∈ O → g • a ∈ O) (g : G) (a b : α)
    (h : (forestAvoiding T O).Adj a b) : (forestAvoiding T O).Adj (g • a) (g • b) :=
  ⟨hadj g a b h.1, fun hm => h.2.1 (by simpa using hO g⁻¹ _ hm),
    fun hm => h.2.2 (by simpa using hO g⁻¹ _ hm)⟩

/-- Contracting all but a set of regions gives an acylindrical tree, when two edges at a region
and two edges from a component to regions of the set have finite common stabiliser. -/
theorem acylindrical_contraction (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b)) {R : Set α}
    (hbip : ∀ a b, T.Adj a b → (a ∈ R ↔ b ∉ R))
    (hregion : ∀ a ∈ R, ∀ b c, T.Adj a b → T.Adj a c → b ≠ c →
      ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G).Finite)
    {O : Set α} (hOR : O ⊆ R) (hO : ∀ (g : G) a, a ∈ O → g • a ∈ O)
    (hcomp : ∀ a ∉ R, ∀ b ∈ O, ∀ c ∈ O, T.Adj a b → T.Adj a c → b ≠ c →
      ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G).Finite) :
    letI := componentAction (forestAvoiding_adj_smul hadj hO)
    ∀ A B C, (T.map (forestAvoiding T O).connectedComponentMk).Adj A B →
      (T.map (forestAvoiding T O).connectedComponentMk).Adj A C → B ≠ C →
      ((stabilizer G A ⊓ stabilizer G B ⊓ stabilizer G C : Subgroup G) : Set G).Finite := by
  have hD := forestAvoiding_adj_smul hadj hO
  let _ := componentAction hD
  rintro A B C ⟨hne, a, b, hab, rfl, rfl⟩ ⟨hne', a', c, hac, ha', rfl⟩ hBC
  have hab' : ¬(forestAvoiding T O).Reachable a b := fun h => hne (ConnectedComponent.sound h)
  have hac' : ¬(forestAvoiding T O).Reachable a' c := fun h =>
    hne' (ha'.symm.trans (ConnectedComponent.sound h))
  have e₁ := hT.stabilizer_inf_contracted hadj (forestAvoiding_le T O) hD hab hab'
  have e₂ := hT.stabilizer_inf_contracted hadj (forestAvoiding_le T O) hD hac hac'
  rw [ha'] at e₂
  have hfix : ∀ g ∈ stabilizer G ((forestAvoiding T O).connectedComponentMk a) ⊓
      stabilizer G ((forestAvoiding T O).connectedComponentMk b) ⊓
      stabilizer G ((forestAvoiding T O).connectedComponentMk c),
      (g • a = a ∧ g • b = b) ∧ g • a' = a' ∧ g • c = c := fun g hg =>
    ⟨e₁.le hg.1, e₂.le ⟨hg.1.1, hg.2⟩⟩
  rcases eq_or_ne a a' with rfl | haa
  · have hbc : b ≠ c := fun h => hBC (congrArg _ h)
    have hsub : ∀ g ∈ ((stabilizer G ((forestAvoiding T O).connectedComponentMk a) ⊓
      stabilizer G ((forestAvoiding T O).connectedComponentMk b) ⊓
      stabilizer G ((forestAvoiding T O).connectedComponentMk c) : Subgroup G) : Set G),
        g ∈ ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G) :=
      fun g hg => ⟨(hfix g hg).1, (hfix g hg).2.2⟩
    refine Set.Finite.subset ?_ hsub
    by_cases ha : a ∈ R
    · exact hregion a ha b c hab hac hbc
    · have hin : ∀ {z}, T.Adj a z → ¬(forestAvoiding T O).Reachable a z → z ∈ O := fun hz h => by
        by_contra hzO
        exact h (Adj.reachable ⟨hz, fun h => ha (hOR h), hzO⟩)
      exact hcomp a ha b (hin hab hab') c (hin hac hac') hab hac hbc
  -- two edges at different nodes of one class: a turn at a region in between is fixed
  have hr : (forestAvoiding T O).Reachable a a' := ConnectedComponent.exact ha'.symm
  have hout : ∀ {x y z}, x ≠ y → (forestAvoiding T O).Reachable x y → T.Adj x z →
      ¬(forestAvoiding T O).Reachable x z → x ∉ R := fun {x y z} hxy hr hz h hxR => by
    have hxO : x ∉ O := fun h => hxy (eq_of_reachable_forestAvoiding h hr)
    exact h (Adj.reachable ⟨hz, hxO, fun hzO => (hbip x z hz).1 hxR (hOR hzO)⟩)
  have ha := hout haa hr hab hab'
  have ha₂ := hout haa.symm hr.symm hac hac'
  obtain ⟨e, hae, hfe, h⟩ := exists_fixed_first_step (G := G) hT hadj haa
  have heR : e ∈ R := by
    by_contra he
    exact ha ((hbip a e hae).2 he)
  obtain ⟨f, hef, hfa, hff⟩ := h.resolve_left fun h => ha₂ (h ▸ heR)
  refine Set.Finite.subset (hregion e heR a f hae.symm hef hfa.symm) fun g hg => ?_
  obtain ⟨⟨h1, -⟩, h2, -⟩ := hfix g hg
  exact ⟨⟨hfe g h1 h2, h1⟩, hff g h1 h2⟩

end CubeComplex.Agol

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  [Finite (orbitRel.Quotient G V)] [Nonempty V]

/-- **Two stages.** A word-hyperbolic group, acting properly and cofinitely on a halfspace system
with combinations, acts cofinitely on a tree of regions and components, the regions of two
parities. Edge stabilisers are quasiconvex, the node stabilisers have separable quasiconvex
subgroups, and two edges at a region, or from a component to regions of one parity, have finite
common stabiliser. Then the group has separable quasiconvex subgroups. -/
theorem hasSeparableQuasiconvexSubgroups_of_parity_tree (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite)
    (hcomb : HasCombinations X fun H : Subgroup G => Group.HasSeparableQuasiconvexSubgroups H)
    {S : Set G} (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) {α : Type u} [MulAction G α]
    [Finite (orbitRel.Quotient G α)] {T : SimpleGraph α} (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    (hedge : ∀ a b, T.Adj a b → (stabilizer G a ⊓ stabilizer G b).IsQuasiconvex S)
    (R : Set α) (hR : ∀ (g : G) a, a ∈ R → g • a ∈ R)
    (hbip : ∀ a b, T.Adj a b → (a ∈ R ↔ b ∉ R))
    (odd : α → Prop) (hodd : ∀ (g : G) a, odd (g • a) ↔ odd a)
    (hregion : ∀ a ∈ R, ∀ b c, T.Adj a b → T.Adj a c → b ≠ c →
      ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G).Finite)
    (hcomp : ∀ a ∉ R, ∀ b c, T.Adj a b → T.Adj a c → b ≠ c → (odd b ↔ odd c) →
      ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G).Finite)
    (hgood : ∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizer G a)) :
    Group.HasSeparableQuasiconvexSubgroups G := by
  classical
  let O : Set α := {a | a ∈ R ∧ odd a}
  let E : Set α := {a | a ∈ R ∧ ¬odd a}
  have hO : ∀ (g : G) a, a ∈ O → g • a ∈ O := fun g a h => ⟨hR g a h.1, (hodd g a).2 h.2⟩
  have hE : ∀ (g : G) a, a ∈ E → g • a ∈ E :=
    fun g a h => ⟨hR g a h.1, fun h' => h.2 ((hodd g a).1 h')⟩
  have hDO := forestAvoiding_adj_smul hadj hO
  have hDE := forestAvoiding_adj_smul hadj hE
  let _ := componentAction hDO
  let _ := componentAction hDE
  have hedge' : ∀ {D : SimpleGraph α} (hD : ∀ (g : G) (a b : α), D.Adj a b → D.Adj (g • a) (g • b)),
      D ≤ T → ∀ A B, (T.map D.connectedComponentMk).Adj A B →
      letI := componentAction hD
      (stabilizer G A ⊓ stabilizer G B).IsQuasiconvex S := by
    rintro D hD hle A B ⟨hne, a, b, hab, rfl, rfl⟩
    let _ := componentAction hD
    rw [hT.stabilizer_inf_contracted hadj hle hD hab fun h => hne (ConnectedComponent.sound h)]
    exact hedge a b hab
  -- what fixes a node has separable quasiconvex subgroups
  have hbottom : ∀ (H : Subgroup G) (a : α), H ≤ stabilizer G a → H.IsQuasiconvex S →
      Group.HasSeparableQuasiconvexSubgroups H := by
    intro H a hle hH
    obtain ⟨B, hB, hBa⟩ := hloc a
    have hqc := Filling.isQuasiconvex_stabilizer_of_tree hG hfin hS hT hadj hB hBa (hedge a)
    obtain ⟨S₁, hS₁, hS₁g, -⟩ := hqc.exists_comparison hS hfin
    have hh := hqc.isWordHyperbolic hG hS hfin
    have hq := hH.subgroupOf hG hS hfin hqc hle hS₁ hS₁g
    exact ((hgood a).subgroup hh hS₁ hS₁g hq).of_mulEquiv (hq.isWordHyperbolic hh hS₁g hS₁)
      (Subgroup.subgroupOfEquivOfLe hle)
  refine (hasSeparableQuasiconvexSubgroups_of_tree hG hstep hnext hstab hcomb hfin hS
    (hT.isTree_map_connectedComponentMk (forestAvoiding_le T O)) (contracted_adj_smul hadj hDO)
    (hT.contracted_no_inversion hadj (forestAvoiding_le T O) hDO hinv)
    (exists_finite_contracted_neighbours hadj hDO hloc) (hedge' hDO (forestAvoiding_le T O))
    (acylindrical_contraction hT hadj hbip hregion (fun _ h => h.1) hO
      fun a ha b hb c hc h1 h2 h3 =>
      hcomp a ha b c h1 h2 h3 (iff_of_true hb.2 hc.2))
    (Subgroup.isQuasiconvex_of_finiteIndex (H := ⊤) hS) fun A hA => ?_).of_mulEquiv
      (Group.IsWordHyperbolic.of_mulEquiv Subgroup.topEquiv.symm hG) Subgroup.topEquiv
  refine hasSeparableQuasiconvexSubgroups_of_tree hG hstep hnext hstab hcomb hfin hS
    (hT.isTree_map_connectedComponentMk (forestAvoiding_le T E)) (contracted_adj_smul hadj hDE)
    (hT.contracted_no_inversion hadj (forestAvoiding_le T E) hDE hinv)
    (exists_finite_contracted_neighbours hadj hDE hloc) (hedge' hDE (forestAvoiding_le T E))
    (acylindrical_contraction hT hadj hbip hregion (fun _ h => h.1) hE
      fun a ha b hb c hc h1 h2 h3 =>
      hcomp a ha b c h1 h2 h3 (iff_of_false hb.2 hc.2)) hA fun B hB => ?_
  induction A using ConnectedComponent.ind with | h x =>
  induction B using ConnectedComponent.ind with | h y =>
  obtain ⟨z, hz⟩ := hT.exists_fixed_of_two_components hadj (forestAvoiding_le T O) hDO
    (forestAvoiding_le T E) hDE (fun a b h h' => by
      have hR' : ∀ {u}, u ∉ O → u ∉ E → u ∉ R := fun h1 h2 hu =>
        (em (odd _)).elim (fun ho => h1 ⟨hu, ho⟩) fun ho => h2 ⟨hu, ho⟩
      exact hR' h.2.1 h'.2.1 ((hbip a b h.1).2 (hR' h.2.2 h'.2.2))) x y
  refine hbottom _ z (fun g hg => hz g ?_ ?_) hB
  · exact (ConnectedComponent.exact (mem_stabilizer_iff.1 hg.1.2)).symm
  · exact (ConnectedComponent.exact (mem_stabilizer_iff.1 hg.2)).symm

end CubeComplex.Agol
