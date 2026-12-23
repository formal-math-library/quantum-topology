import Canon.FiniteTypeFoundations.FiniteType.Filtration.Sanity
import Canon.FiniteTypeFoundations.FiniteType.YSurgery.Sanity
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.FurtherTheorems.LMOFunctor.TwoYGraphs
import Canon.FurtherTheorems.LMOFunctor.ClasperBracket
import Canon.Models.FurtherTheorems.LMOFunctor.FamilyBracket

/-!
# Tests for the surgery bracket of a graph clasper

* The bracket of the empty clasper is the cobordism, that of a connected clasper is the cobordism
  minus the result of the surgery, that of two connected claspers `G₁`, `G₂` is
  `M - M₁ - M₂ + M₁₂`.
* A clasper has at most one bracket, whatever solid tori and results of surgeries are used.
* A clasper whose components are Y-graphs has the bracket of the family of these, so its bracket
  lies in the step of the Y-filtration given by the number of components.
* On the class of the cube there are claspers with one and with two components and a non-zero
  bracket, and every member has a connected clasper with two nodes and bracket zero.
* A single member is the bracket of no non-empty clasper, and a clasper without nodes has no
  bracket.
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor.ClasperBracketSanity

open Set Clasper ClasperComponents FiniteTypeFoundations FurtherTheory.SurgeryBracket
open scoped Manifold ContDiff

variable {g f : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece}
  {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} {x y : yGraphClass M₀ →₀ ℚ}

/-! ### Values -/

/-- Value: the bracket of a connected clasper is the cobordism minus the result of the surgery. -/
theorem isClasperBracket_iff_of_isConnected (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    (hc : IsConnected G.carrier) (hA : G.IsAllowable) :
    IsClasperBracket M₀ P G x ↔
      ∃ (U : Set P.space.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier)
        (N : Cobordism g f) (d : yGraphClass M₀), G.IsSurgeryTube U κ ∧ M.IsSurgeryAlong P κ N ∧
          Quot.mk _ N = d.1.1 ∧ x = Finsupp.single c 1 - Finsupp.single d 1 := by
  have hK : ∀ y ∈ G.carrier, connectedComponentIn G.carrier y = G.carrier := fun y hy =>
    hc.isPreconnected.connectedComponentIn hy
  have hE : ∀ e, G.edge e ⊆ G.carrier := fun e => (subset_iUnion G.edge e).trans subset_union_right
  have hne : (∅ : Finset (Set P.space.carrier)) ≠ {G.carrier} := (Finset.singleton_ne_empty _).symm
  have hpow : ({G.carrier} : Finset (Set P.space.carrier)).powerset = {∅, {G.carrier}} := by
    ext p
    simp [Finset.subset_singleton_iff]
  have hfull : ∀ {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} {N : Cobordism g f},
      M.IsSurgeryAlong P (fun e : {e : Fin G.numEdges × Bool //
        ∃ K ∈ ({G.carrier} : Finset (Set P.space.carrier)), G.edge e.1 ⊆ K} => κ e) N ↔
        M.IsSurgeryAlong P κ N := fun {κ N} =>
    isSurgeryAlong_iff_of_bijective (e := Subtype.val) ⟨Subtype.val_injective, fun e =>
      ⟨⟨e, _, Finset.mem_singleton_self _, hE e.1⟩, rfl⟩⟩ fun _ => rfl
  have hempty : ∀ {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} {N : Cobordism g f},
      M.IsSurgeryAlong P (fun e : {e : Fin G.numEdges × Bool //
        ∃ K ∈ (∅ : Finset (Set P.space.carrier)), G.edge e.1 ⊆ K} => κ e) N ↔ M.Equivalent N := by
    intro κ N
    have : IsEmpty {e : Fin G.numEdges × Bool //
        ∃ K ∈ (∅ : Finset (Set P.space.carrier)), G.edge e.1 ⊆ K} := ⟨by simp⟩
    exact YSurgerySanity.isSurgeryAlong_iff_equivalent_of_isEmpty P _
  classical
  constructor
  · rintro ⟨-, C, U, κ, W, hC, hκ, hW, rfl⟩
    obtain rfl : C = {G.carrier} := by
      ext K
      rw [hC, Finset.mem_singleton]
      exact ⟨fun ⟨y, hy, e⟩ => e.trans (hK y hy), fun e => let ⟨y, hy⟩ := hc.nonempty
        ⟨y, hy, e.trans (hK y hy).symm⟩⟩
    obtain ⟨R₀, hR₀, h₀⟩ := hW ∅ (Finset.empty_subset _)
    obtain ⟨R, hR, h⟩ := hW _ subset_rfl
    have e₀ : W ∅ = c := Subtype.ext (Subtype.ext
      (hR₀.symm.trans ((Quot.sound (hempty.1 h₀)).symm.trans hM)))
    refine ⟨U, κ, R, W {G.carrier}, hκ, hfull.1 h, hR, ?_⟩
    rw [hpow, Finset.sum_pair hne, e₀]
    simp [sub_eq_add_neg]
  · rintro ⟨U, κ, N, d, hκ, hN, hd, rfl⟩
    let W : Finset (Set P.space.carrier) → yGraphClass M₀ := fun p => if p = ∅ then c else d
    have W₀ : W ∅ = c := if_pos rfl
    have W₁ : W {G.carrier} = d := if_neg hne.symm
    refine ⟨hA, {G.carrier}, U, κ, W, fun K => ?_, hκ, fun p hp => ?_, ?_⟩
    · rw [Finset.mem_singleton]
      exact ⟨fun e => let ⟨y, hy⟩ := hc.nonempty; ⟨y, hy, e.trans (hK y hy).symm⟩,
        fun ⟨y, hy, e⟩ => e.trans (hK y hy)⟩
    · rcases Finset.subset_singleton_iff.1 hp with rfl | rfl
      · exact ⟨M, W₀ ▸ hM, hempty.2 (Cobordism.Equivalent.refl _)⟩
      · exact ⟨N, W₁ ▸ hd, hfull.2 hN⟩
    · rw [hpow, Finset.sum_pair hne, W₀, W₁]
      simp [sub_eq_add_neg]

/-- Value: the bracket of two disjoint connected claspers `G₁`, `G₂`, taken as one clasper, is
`M - M₁ - M₂ + M₁₂`. -/
theorem isClasperBracket_sum {G₁ G₂ : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U₁ U₂ : Set P.space.carrier} {κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    {κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hc₁ : IsConnected G₁.carrier) (hc₂ : IsConnected G₂.carrier)
    (hA₁ : G₁.IsAllowable) (hA₂ : G₂.IsAllowable)
    (hκ₁ : G₁.IsSurgeryTube U₁ κ₁) (hκ₂ : G₂.IsSurgeryTube U₂ κ₂) (hd : Disjoint U₁ U₂)
    {N₁ N₂ N : Cobordism g f} (h₁ : M.IsSurgeryAlong P κ₁ N₁) (h₂ : M.IsSurgeryAlong P κ₂ N₂)
    (h : M.IsSurgeryAlong P (Sum.elim κ₁ κ₂) N) {c c₁ c₂ c₁₂ : yGraphClass M₀}
    (hM : Quot.mk _ M = c.1.1) (hN₁ : Quot.mk _ N₁ = c₁.1.1) (hN₂ : Quot.mk _ N₂ = c₂.1.1)
    (hN : Quot.mk _ N = c₁₂.1.1) :
    IsClasperBracket M₀ P (G₁.sum G₂ ⟨U₁, κ₁, U₂, κ₂, hκ₁, hκ₂, hd⟩)
      (Finsupp.single c 1 - Finsupp.single c₁ 1 - Finsupp.single c₂ 1 + Finsupp.single c₁₂ 1) := by
  classical
  set G := G₁.sum G₂ ⟨U₁, κ₁, U₂, κ₂, hκ₁, hκ₂, hd⟩ with hGdef
  have hG : G.carrier = G₁.carrier ∪ G₂.carrier := GraphClasper.carrier_sum _
  have hs₁ := hκ₁.carrier_subset_tube
  have hs₂ := hκ₂.carrier_subset_tube
  have hK₁ : ∀ y ∈ G₁.carrier, connectedComponentIn G.carrier y = G₁.carrier := fun y hy => by
    rw [hG]
    exact connectedComponentIn_union_left hc₁.isPreconnected hκ₁.isOpen hκ₂.isOpen hd hs₁ hs₂ hy
  have hK₂ : ∀ y ∈ G₂.carrier, connectedComponentIn G.carrier y = G₂.carrier := fun y hy => by
    rw [hG]
    exact connectedComponentIn_union_right hc₂.isPreconnected hκ₁.isOpen hκ₂.isOpen hd hs₁ hs₂ hy
  have hE₁ : ∀ e, G₁.edge e ⊆ G₁.carrier := fun e =>
    (subset_iUnion G₁.edge e).trans subset_union_right
  have hE₂ : ∀ e, G₂.edge e ⊆ G₂.carrier := fun e =>
    (subset_iUnion G₂.edge e).trans subset_union_right
  have hd' : ∀ {z}, z ∈ G₁.carrier → z ∈ G₂.carrier → False := fun h h' =>
    disjoint_left.1 hd (hs₁ h) (hs₂ h')
  have hne : G₁.carrier ≠ G₂.carrier := fun e =>
    let ⟨y, hy⟩ := hc₁.nonempty; hd' hy (e ▸ hy)
  have hl : ∀ e, G.edge (Fin.castAdd _ e) = G₁.edge e := fun e => Fin.append_left _ _ e
  have hr : ∀ e, G.edge (Fin.natAdd _ e) = G₂.edge e := fun e => Fin.append_right _ _ e
  let κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier := sumTube κ₁ κ₂
  let W : Finset (Set P.space.carrier) → yGraphClass M₀ := fun p =>
    if G₁.carrier ∈ p then if G₂.carrier ∈ p then c₁₂ else c₁ else if G₂.carrier ∈ p then c₂ else c
  refine ⟨?_, {G₁.carrier, G₂.carrier}, U₁ ∪ U₂, κ, W, fun K => ?_, hκ₁.sum _ hκ₂ hd,
    fun p hp => ?_, ?_⟩
  · refine ⟨?_, fun x hx => ?_⟩
    · show G₁.numDiskLeaves + G₂.numDiskLeaves = 0
      rw [hA₁.1, hA₂.1]
    · rcases hG ▸ hx with hx | hx
      · obtain ⟨v, hv⟩ := hA₁.2 x hx
        refine ⟨Fin.castAdd _ v, ?_⟩
        show Fin.append G₁.node G₂.node _ ⊆ _
        rw [Fin.append_left, hK₁ x hx]
        exact hv.trans (connectedComponentIn_subset _ _)
      · obtain ⟨v, hv⟩ := hA₂.2 x hx
        refine ⟨Fin.natAdd _ v, ?_⟩
        show Fin.append G₁.node G₂.node _ ⊆ _
        rw [Fin.append_right, hK₂ x hx]
        exact hv.trans (connectedComponentIn_subset _ _)
  · rw [Finset.mem_insert, Finset.mem_singleton, hG]
    constructor
    · rintro (rfl | rfl)
      · obtain ⟨y, hy⟩ := hc₁.nonempty
        exact ⟨y, .inl hy, hG ▸ (hK₁ y hy).symm⟩
      · obtain ⟨y, hy⟩ := hc₂.nonempty
        exact ⟨y, .inr hy, hG ▸ (hK₂ y hy).symm⟩
    · rintro ⟨y, hy | hy, rfl⟩
      · exact .inl (hG ▸ hK₁ y hy)
      · exact .inr (hG ▸ hK₂ y hy)
  · -- the solid tori in the components of `p`, seen in the two claspers
    let Q : (Fin G₁.numEdges × Bool) ⊕ (Fin G₂.numEdges × Bool) → Prop :=
      Sum.elim (fun _ => G₁.carrier ∈ p) fun _ => G₂.carrier ∈ p
    have hQ : ∀ z, Q z ↔ ∃ K ∈ p, G.edge (edgeSplit.symm z).1 ⊆ K := by
      have hp' : ∀ K ∈ p, K = G₁.carrier ∨ K = G₂.carrier := fun K hK => by simpa using hp hK
      rintro (⟨e, t⟩ | ⟨e, t⟩)
      · refine ⟨fun h => ⟨_, h, (hl e).trans_subset (hE₁ e)⟩, fun ⟨K, hK, he⟩ => ?_⟩
        obtain ⟨z, hz⟩ := (isConnected_clasperEdge G₁ e).nonempty
        rcases hp' K hK with rfl | rfl
        exacts [hK, (hd' (hE₁ e hz) (he ((hl e).symm ▸ hz))).elim]
      · refine ⟨fun h => ⟨_, h, (hr e).trans_subset (hE₂ e)⟩, fun ⟨K, hK, he⟩ => ?_⟩
        obtain ⟨z, hz⟩ := (isConnected_clasperEdge G₂ e).nonempty
        rcases hp' K hK with rfl | rfl
        exacts [(hd' (he ((hr e).symm ▸ hz)) (hE₂ e hz)).elim, hK]
    have key : ∀ {R : Cobordism g f},
        M.IsSurgeryAlong P (fun z : {z // Q z} => Sum.elim κ₁ κ₂ z) R ↔ M.IsSurgeryAlong P
          (fun e : {e : Fin G.numEdges × Bool // ∃ K ∈ p, G.edge e.1 ⊆ K} => κ e) R :=
      fun {R} => isSurgeryAlong_iff_of_bijective (κ := fun e => κ e.1)
        (edgeSplit.symm.subtypeEquiv hQ).bijective fun z =>
          congrArg (Sum.elim κ₁ κ₂) (edgeSplit.apply_symm_apply z.1)
    by_cases h1 : G₁.carrier ∈ p <;> by_cases h2 : G₂.carrier ∈ p
    · refine ⟨N, ?_, key.1 ((isSurgeryAlong_iff_of_bijective (e := Subtype.val)
        ⟨Subtype.val_injective, ?_⟩ fun _ => rfl).2 h)⟩
      · simp only [W, if_pos h1, if_pos h2]
        exact hN
      · rintro (z | z)
        exacts [⟨⟨.inl z, h1⟩, rfl⟩, ⟨⟨.inr z, h2⟩, rfl⟩]
    · refine ⟨N₁, ?_, key.1 ((isSurgeryAlong_iff_of_bijective (κ' := κ₁)
        (e := fun z => (⟨.inl z, h1⟩ : {z // Q z})) ⟨fun x y e => ?_, ?_⟩ fun _ => rfl).1 h₁)⟩
      · simp only [W, if_pos h1, if_neg h2]
        exact hN₁
      · exact Sum.inl_injective (Subtype.mk.inj e)
      · rintro ⟨z | z, hz⟩
        exacts [⟨z, rfl⟩, (h2 hz).elim]
    · refine ⟨N₂, ?_, key.1 ((isSurgeryAlong_iff_of_bijective (κ' := κ₂)
        (e := fun z => (⟨.inr z, h2⟩ : {z // Q z})) ⟨fun x y e => ?_, ?_⟩ fun _ => rfl).1 h₂)⟩
      · simp only [W, if_neg h1, if_pos h2]
        exact hN₂
      · exact Sum.inr_injective (Subtype.mk.inj e)
      · rintro ⟨z | z, hz⟩
        exacts [(h1 hz).elim, ⟨z, rfl⟩]
    · have : IsEmpty {z // Q z} := ⟨by rintro ⟨z | z, hz⟩; exacts [h1 hz, h2 hz]⟩
      refine ⟨M, ?_, key.1 ((YSurgerySanity.isSurgeryAlong_iff_equivalent_of_isEmpty P _).2
        (Cobordism.Equivalent.refl _))⟩
      simp only [W, if_neg h1, if_neg h2]
      exact hM
  · have h1 : G₁.carrier ∉ ({G₂.carrier} : Finset (Set P.space.carrier)) := by simpa using hne
    have h2 : ({G₂.carrier} : Finset (Set P.space.carrier)).powerset = {∅, {G₂.carrier}} := by
      ext p
      simp [Finset.subset_singleton_iff]
    rw [Finset.sum_powerset_insert h1, h2, Finset.sum_pair (Finset.singleton_ne_empty _).symm,
      Finset.sum_pair (Finset.singleton_ne_empty _).symm]
    simp [W, hne, hne.symm]
    abel

/-! ### Uniqueness, and the bracket of a family of Y-graphs -/

/-- **The bracket is determined by the clasper**, whatever solid tori and results of surgeries are
used. -/
theorem eq_of_isClasperBracket (hx : IsClasperBracket M₀ P G x) (hy : IsClasperBracket M₀ P G y) :
    x = y :=
  ClasperComponents.eq_of_isClasperBracket hx hy

/-- **Link with the bracket of a family**: a clasper whose components are Y-graphs has the surgery
bracket of the family of its components. -/
theorem isClasperBracket_iff_isSurgeryBracket (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    {k : ℕ} {K : Fin k → Set P.space.carrier} (hK : AreComponents G.carrier K)
    (hY : ∀ i, (part G (K i) (hK.isComponentUnion i)).IsYGraph) :
    IsClasperBracket M₀ P G x ↔
      IsSurgeryBracket M₀ P (fun i => part G (K i) (hK.isComponentUnion i)) x :=
  ClasperComponents.isClasperBracket_iff_isSurgeryBracket c hM hK hY

/-- The bracket of a clasper whose components are `k` Y-graphs lies in the step `k` of the
Y-filtration. -/
theorem mem_yFiltration_of_isClasperBracket (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    {k : ℕ} {K : Fin k → Set P.space.carrier} (hK : AreComponents G.carrier K)
    (hY : ∀ i, (part G (K i) (hK.isComponentUnion i)).IsYGraph) (h : IsClasperBracket M₀ P G x) :
    x ∈ yFiltration M₀ k := by
  rw [yFiltration_eq_span]
  exact Submodule.subset_span ⟨c, M, hM, P, _, isSurgeryBracket_of_isClasperBracket hK hY h⟩

/-- Value: the bracket of the empty clasper is the cobordism. -/
theorem isClasperBracket_empty_iff (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1) :
    IsClasperBracket M₀ P (GraphClasper.empty P.space.orientation ∅) x ↔
      x = Finsupp.single c 1 := by
  suffices h : IsClasperBracket M₀ P (GraphClasper.empty P.space.orientation ∅)
      (Finsupp.single c 1) from ⟨fun hx => eq_of_isClasperBracket hx h, fun hx => hx ▸ h⟩
  refine ⟨GraphClasper.isAllowable_empty _ _, ∅, ∅, fun e => e.1.elim0, fun _ => c, fun K => ?_,
    ?_, fun p _ => ⟨M, hM, ?_⟩, by simp⟩
  · simp
  · obtain ⟨ends, twist, χ, hχ⟩ := (GraphClasper.empty P.space.orientation ∅).exists_atlas'
    have := GraphClasper.isEmpty_of_carrier_eq_empty _
      (GraphClasper.carrier_empty P.space.orientation ∅)
    exact ⟨ends, twist, χ, hχ, (iUnion_of_empty _).symm, fun x => (ends x).1.elim0⟩
  · have : IsEmpty {e : Fin (GraphClasper.empty P.space.orientation ∅).numEdges × Bool //
        ∃ K ∈ p, (GraphClasper.empty P.space.orientation ∅).edge e.1 ⊆ K} := ⟨fun e => e.1.1.elim0⟩
    exact (YSurgerySanity.isSurgeryAlong_iff_equivalent_of_isEmpty P _).2 (.refl M)

/-! ### Examples and non-examples -/

/-- The coefficients of the bracket of a non-empty clasper add up to zero. -/
theorem sum_eq_zero (hG : G.carrier.Nonempty) (h : IsClasperBracket M₀ P G x) :
    Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) x = 0 := by
  obtain ⟨-, C, U, κ, W, hC, -, -, rfl⟩ := h
  obtain ⟨y, hy⟩ := hG
  have hne : C.Nonempty := ⟨_, (hC _).2 ⟨y, hy, rfl⟩⟩
  have h0 := congrArg (Int.cast : ℤ → ℚ) (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
  push_cast at h0
  simpa using h0

/-- Non-example: a single member is the bracket of no non-empty clasper. -/
theorem not_isClasperBracket_single (hG : G.carrier.Nonempty) (d : yGraphClass M₀) :
    ¬ IsClasperBracket M₀ P G (Finsupp.single d 1) := fun h => by
  simpa using sum_eq_zero hG h

/-- Non-example: a clasper without nodes, such as two leaves joined by an edge, has no bracket. -/
theorem not_isClasperBracket_of_numNodes_eq_zero (hG : G.carrier.Nonempty) (hn : G.numNodes = 0) :
    ¬ IsClasperBracket M₀ P G x := fun h =>
  GraphClasper.not_isAllowable_of_numNodes_eq_zero hn hG h.1

/-- Example: a Y-graph in the cube with a non-zero bracket. -/
theorem exists_isClasperBracket_ne_zero :
    ∃ (P : cubeCobordism.InteriorPiece)
      (G : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (x : yGraphClass cubeClass →₀ ℚ), IsClasperBracket cubeClass P G x ∧ x ≠ 0 := by
  obtain ⟨N, hN, hL, hne⟩ := exists_isYGraphSurgery_not_equivalent_cube
  let a : yGraphClass cubeClass := ⟨cubeClass, YSurgerySanity.mem_yGraphClass_self _⟩
  let b : yGraphClass cubeClass := ⟨⟨Quot.mk _ N, N, rfl, hL⟩,
    YSurgerySanity.mem_yGraphClass_of_isYGraphSurgery a.2 rfl rfl hN⟩
  obtain ⟨P, G, ⟨hn, -, hd, hc⟩, U, κ, hκ, h⟩ := id hN
  refine ⟨P, G, _, (isClasperBracket_iff_of_isConnected a rfl hc
    ((GraphClasper.isAllowable_iff_of_isConnected hc).2 ⟨hd, by omega⟩)).2
      ⟨U, κ, N, b, hκ, h, rfl, rfl⟩, sub_ne_zero.2 fun e => hne ?_⟩
  exact Cobordism.equivalent_of_mk_eq (congrArg (fun c : yGraphClass cubeClass => c.1.1)
    (Finsupp.single_left_injective one_ne_zero e))

/-- Example: two disjoint Y-graphs, as one clasper, with a non-zero bracket. -/
theorem exists_isClasperBracket_sum_ne_zero :
    ∃ (M : Cobordism 0 0) (P : M.InteriorPiece)
      (G₁ G₂ G : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (x : yGraphClass cubeClass →₀ ℚ), G₁.IsYGraph ∧ G₂.IsYGraph ∧
        Disjoint G₁.carrier G₂.carrier ∧ G.carrier = G₁.carrier ∪ G₂.carrier ∧
          IsClasperBracket cubeClass P G x ∧ x ≠ 0 := by
  obtain ⟨N, hN, hL, hne⟩ := exists_isYGraphSurgery_not_equivalent_cube
  obtain ⟨M, hM⟩ := Cobordism.exists_isComposite cubeCobordism cubeCobordism
  obtain ⟨N₁, hN₁⟩ := Cobordism.exists_isComposite N cubeCobordism
  obtain ⟨N₂, hN₂⟩ := Cobordism.exists_isComposite cubeCobordism N
  obtain ⟨N₁₂, hN₁₂⟩ := Cobordism.exists_isComposite N N
  obtain ⟨P, G₁, G₂, U₁, U₂, κ₁, κ₂, h₁, h₂, hκ₁, hκ₂, hd, hs₁, hs₂, hs⟩ :=
    exists_two_yGraphs hN hN hM hN₁ hN₂ hN₁₂
  let a : yGraphClass cubeClass := ⟨cubeClass, YSurgerySanity.mem_yGraphClass_self _⟩
  let b : yGraphClass cubeClass := ⟨⟨Quot.mk _ N, N, rfl, hL⟩,
    YSurgerySanity.mem_yGraphClass_of_isYGraphSurgery a.2 rfl rfl hN⟩
  let c : yGraphClass cubeClass := ⟨LagrangianClass.comp b.1 b.1,
    YSurgerySanity.mem_yGraphClass_of_isYGraphSurgery b.2
      ((CobordismClass.comp_mk hN₂).symm.trans (cube_comp _)) (CobordismClass.comp_mk hN₁₂).symm
        (isYGraphSurgery_comp_left hN hN₂ hN₁₂)⟩
  have hab : a ≠ b := fun e => hne (Cobordism.equivalent_of_mk_eq
    (congrArg (fun c : yGraphClass cubeClass => c.1.1) e))
  refine ⟨M, P, G₁, G₂, _, _, h₁, h₂, hd.mono hκ₁.carrier_subset_tube hκ₂.carrier_subset_tube,
    GraphClasper.carrier_sum _, isClasperBracket_sum h₁.2.2.2 h₂.2.2.2
      ((GraphClasper.isAllowable_iff_of_isConnected h₁.2.2.2).2 ⟨h₁.2.2.1, by have := h₁.1; omega⟩)
      ((GraphClasper.isAllowable_iff_of_isConnected h₂.2.2.2).2 ⟨h₂.2.2.1, by have := h₂.1; omega⟩)
      hκ₁ hκ₂ hd hs₁ hs₂ hs (c := a) (c₁ := b) (c₂ := b) (c₁₂ := c)
      ((CobordismClass.comp_mk hM).symm.trans (cube_comp _))
      ((CobordismClass.comp_mk hN₁).symm.trans (comp_cube _))
      ((CobordismClass.comp_mk hN₂).symm.trans (cube_comp _)) (CobordismClass.comp_mk hN₁₂).symm,
    fun e => ?_⟩
  classical
  have h := DFunLike.congr_fun e a
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, if_neg hab.symm] at h
  split_ifs at h <;> norm_num at h

/-- Example: in every member there is a connected clasper with two nodes whose leaves are unknotted
and unlinked; its bracket is zero. -/
theorem exists_isClasperBracket_two_nodes (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1) :
    ∃ (P : M.InteriorPiece) (G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsConnected G.carrier ∧ G.numNodes = 2 ∧ IsClasperBracket M₀ P G 0 := by
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  obtain ⟨P, ⟨w⟩⟩ := YSurgerySanity.nonempty_interiorPiece M
  obtain ⟨G, U, κ, hc, hA, hn, hκ, h⟩ := exists_trivial_hTree_of_isOpenEmbedding
    P.isOrientedPiece.1 M.param (fun x => YSurgerySanity.param_notMem_range P x) w
  exact ⟨P, G, hc, hn, (isClasperBracket_iff_of_isConnected c hM hc hA).2
    ⟨U, κ, M, c, hκ, h, hM, (sub_self _).symm⟩⟩

end FurtherTheorems.LMOFunctor.ClasperBracketSanity

end
