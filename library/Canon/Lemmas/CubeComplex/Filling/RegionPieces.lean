/-
The pieces of a component at one region.
-/
import Canon.Lemmas.CubeComplex.Filling.ComponentImage
import Canon.Lemmas.CubeComplex.Filling.InvariantSubtree

/-!
# The pieces of a component at a region

The hyperplanes and absorbed cores of a component that meet one region form a subtree of the
tree of the component, on which the common stabiliser of the region and the component has
finitely many orbits; the stabiliser of such a hyperplane keeps its sides, so fixes the region.
Modulo the kernel of a deep family two regions that no hyperplane of the class joins have
subtrees without a common hyperplane, so their common stabiliser in that of the component fixes
a core or a bridge, and is finite.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.connected_regionPiece`.
* `CubeComplex.Filling.Setting.IsPrepared.stabilizer_le_stabilizer_region`.
* `CubeComplex.Filling.Setting.IsPrepared.isQuasiconvex_map_stabilizer_region_component`.
* `CubeComplex.Filling.Setting.IsPrepared.finite_stabilizer_component_region_region`.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

open HalfspaceSystem SimpleGraph

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L n : ℕ} {N : ι → Subgroup G}

variable (S) in
/-- The carrier of a hyperplane, or a core. -/
def nodeSet : P ⊕ ι → Set V :=
  Sum.elim (fun p => {v | ∃ w, S.X.Step v p w}) S.core

namespace IsPrepared

variable (hS : S.IsPrepared G δ B R) {κ : S.ClassComponent n}
include hS

/-- The stabiliser of a hyperplane of the class fixes the regions beside it. -/
theorem stabilizer_le_stabilizer_region {v w : V} {p : P} (hp : p ∈ S.classSet n)
    (h : S.X.Step v p w) :
    letI := hS.classAction n
    stabilizer G p ≤ stabilizer G (S.regionNode n v) := by
  let _ := hS.classAction n
  intro g hg
  have hno : ∀ q ∈ S.classSet n, ∀ r ∈ S.classSet n, ¬S.X.Crosses q r :=
    fun _ hq _ hr => hS.not_crosses hq hr
  have h' : S.X.Step (g • v) p (g • w) := mem_stabilizer_iff.1 hg ▸ hS.smul_step g h
  rw [mem_stabilizer_iff, hS.smul_regionNode]
  by_cases hs : S.X.side p v = S.X.side p (g • v)
  · exact congrArg Sum.inl (regionOf_eq_of_steps hno hp h h' hs).1.symm
  exfalso
  -- otherwise `p` alone of its class separates the vertex from its translate
  have hw : S.X.side p w = S.X.side p (g • v) := by
    rw [Bool.eq_not_of_ne (Ne.symm h.side_ne), Bool.eq_not_of_ne (Ne.symm hs)]
  have hr := regionOf_eq_iff.1 (regionOf_eq_of_steps hno hp h.symm h' hw).1
  have he := hS.even g v n
  rw [show {q | S.cls q = n ∧ S.X.side q v ≠ S.X.side q (g • v)} = {p} from
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨hp, hs⟩, fun q hq => by_contra fun hne =>
      hq.2 ((h.side_eq hne).trans (hr q hq.1))⟩] at he
  simp at he

/-- The set of a node is convex. -/
theorem isConvex_nodeSet (x : P ⊕ ι) : S.X.IsConvex (S.nodeSet x) := by
  rcases x with p | i
  · exact isConvex_carrier p
  · exact hS.convex_core i

/-- The set of a node of the tree of a component is not empty. -/
theorem nonempty_nodeSet (x : hS.componentNodes κ) : (S.nodeSet x).Nonempty := by
  obtain ⟨p | i, hx⟩ := x
  · obtain ⟨v, hv⟩ := (show InComponent κ p from hx).1.2
    exact ⟨v, hv⟩
  · exact hS.core_nonempty i

/-- A translate of the set of a node is the set of the translate. -/
theorem smul_mem_nodeSet (g : G) {x : P ⊕ ι} {v : V} (hv : v ∈ S.nodeSet x) :
    g • v ∈ S.nodeSet (g • x) := by
  rcases x with p | i
  · exact hv.elim fun w hw => ⟨g • w, hS.smul_step g hw⟩
  · exact hS.smul_mem_core g i v hv

/-- A convex set with vertices on both sides of a hyperplane meets each region beside it. -/
theorem exists_mem_region_of_side_ne {Z : Set V} (hZ : S.X.IsConvex Z) {p : P}
    (hp : p ∈ S.classSet n) {v w : V} (h : S.X.Step v p w)
    (hcut : ∃ a ∈ Z, ∃ b ∈ Z, S.X.side p a ≠ S.X.side p b) :
    ∃ z ∈ Z, S.X.regionOf (S.classSet n) z = S.X.regionOf (S.classSet n) v := by
  obtain ⟨x, hx, y, hy, hs⟩ := exists_step_mem (i := ()) (C := fun _ : Unit => Z) hZ hcut
  have hno : ∀ q ∈ S.classSet n, ∀ r ∈ S.classSet n, ¬S.X.Crosses q r :=
    fun _ hq _ hr => hS.not_crosses hq hr
  by_cases hside : S.X.side p v = S.X.side p x
  · exact ⟨x, hx, (regionOf_eq_of_steps hno hp h hs hside).1.symm⟩
  · refine ⟨y, hy, (regionOf_eq_of_steps hno hp h hs.symm ?_).1.symm⟩
    rw [Bool.eq_not_of_ne hside, Bool.eq_not_of_ne (Ne.symm hs.side_ne)]

omit [MulAction G V] [MulAction G P] [MulAction G ι] hS in
/-- A path leaving a region crosses a hyperplane beside it. -/
theorem exists_step_of_isPath {a z : V} {l : List P} (hl : S.X.IsPath a l z)
    (hne : S.X.regionOf (S.classSet n) a ≠ S.X.regionOf (S.classSet n) z) :
    ∃ u, ∃ e ∈ l, ∃ u', e ∈ S.classSet n ∧ S.X.Step u e u' ∧
      S.X.regionOf (S.classSet n) u = S.X.regionOf (S.classSet n) a := by
  induction hl with
  | nil => exact absurd rfl hne
  | @cons u v w p l hs _ ih =>
    by_cases hp : p ∈ S.classSet n
    · exact ⟨u, p, List.mem_cons_self, v, hp, hs, rfl⟩
    · have e := regionOf_eq_of_step hp hs
      obtain ⟨u₁, r, hr, u₂, h₁, h₂, h₃⟩ := ih (e ▸ hne)
      exact ⟨u₁, r, List.mem_cons_of_mem _ hr, u₂, h₁, h₂, h₃.trans e.symm⟩

/-- A convex set off a region lies beyond one hyperplane beside the region. -/
theorem exists_separating_of_isConvex {Z : Set V} (hZ : S.X.IsConvex Z) (hne : Z.Nonempty)
    {a : V} (hoff : ∀ z ∈ Z, S.X.regionOf (S.classSet n) z ≠ S.X.regionOf (S.classSet n) a) :
    ∃ u e u', e ∈ S.classSet n ∧ S.X.Step u e u' ∧
      S.X.regionOf (S.classSet n) u = S.X.regionOf (S.classSet n) a ∧
      ∀ z ∈ Z, S.X.side e z ≠ S.X.side e a := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := S.X) a z₀
  obtain ⟨u, e, hel, u', hn, hs, hu⟩ := exists_step_of_isPath hl (hoff z₀ hz₀).symm
  refine ⟨u, e, u', hn, hs, hu, fun z hz heq => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hS.exists_mem_region_of_side_ne hZ hn hs
    ⟨z, hz, z₀, hz₀, heq ▸ hl.side_ne_of_mem hnd hel⟩
  exact hoff y hy (hy'.trans hu)

/-- Only one hyperplane beside a region separates it from a given vertex. -/
theorem eq_of_separating {a z u u' v v' : V} {e f : P} (he : e ∈ S.classSet n)
    (hf : f ∈ S.classSet n) (hu : S.X.Step u e u') (hv : S.X.Step v f v')
    (hua : S.X.regionOf (S.classSet n) u = S.X.regionOf (S.classSet n) a)
    (hva : S.X.regionOf (S.classSet n) v = S.X.regionOf (S.classSet n) a)
    (hez : S.X.side e z ≠ S.X.side e a) (hfz : S.X.side f z ≠ S.X.side f a) : e = f := by
  by_contra hne
  refine hS.not_crosses he hf fun x y => ?_
  have h₁ : S.X.side e u' ≠ S.X.side e a := regionOf_eq_iff.1 hua e he ▸ hu.side_ne.symm
  have h₂ : S.X.side f u' = S.X.side f a :=
    (hu.side_eq (Ne.symm hne)).symm.trans (regionOf_eq_iff.1 hua f hf)
  have h₃ : S.X.side f v' ≠ S.X.side f a := regionOf_eq_iff.1 hva f hf ▸ hv.side_ne.symm
  have h₄ : S.X.side e v' = S.X.side e a :=
    (hv.side_eq hne).symm.trans (regionOf_eq_iff.1 hva e he)
  by_cases hx : x = S.X.side e a <;> by_cases hy : y = S.X.side f a
  · exact ⟨a, hx.symm, hy.symm⟩
  · exact ⟨v', hx ▸ h₄, by rw [Bool.eq_not_of_ne hy, Bool.eq_not_of_ne h₃]⟩
  · exact ⟨u', by rw [Bool.eq_not_of_ne hx, Bool.eq_not_of_ne h₁], hy ▸ h₂⟩
  · exact ⟨z, by rw [Bool.eq_not_of_ne hx, Bool.eq_not_of_ne hez],
      by rw [Bool.eq_not_of_ne hy, Bool.eq_not_of_ne hfz]⟩

variable (κ)

/-- The nodes of the tree of a component at a region. -/
def regionPiece (A : S.X.Region (S.classSet n)) : Set (hS.componentNodes κ) :=
  {x | ∃ v ∈ S.nodeSet x, S.X.regionOf (S.classSet n) v = A}

variable {κ} {A : S.X.Region (S.classSet n)}

/-- A core crossing a hyperplane beside a region meets the region. -/
theorem mem_regionPiece_of_adj {x y : hS.componentNodes κ} {p : P} (hx : (x : P ⊕ ι) = .inl p)
    (hA : x ∈ hS.regionPiece κ A) (hxy : (hS.componentTree κ).Adj x y) :
    y ∈ hS.regionPiece κ A := by
  obtain ⟨q, i, e, ey, hc⟩ | ⟨q, i, e, -⟩ := hS.componentTree_adj_cases hxy
  swap
  · exact absurd (hx.symm.trans e) Sum.inl_ne_inr
  obtain rfl : p = q := Sum.inl.inj (hx.symm.trans e)
  obtain ⟨v, hv, rfl⟩ := hA
  rw [hx] at hv
  obtain ⟨w, hw⟩ := hv
  have hp : InComponent κ p := by simpa [hx] using (show (x : P ⊕ ι).elim _ _ from x.2)
  obtain ⟨z, hz, hz'⟩ := hS.exists_mem_region_of_side_ne (hS.convex_core i) hp.1.1 hw hc
  exact ⟨z, by rw [ey]; exact hz, hz'⟩

/-- Adjacent nodes share a vertex. -/
theorem exists_mem_nodeSet_of_adj {x y : hS.componentNodes κ}
    (hxy : (hS.componentTree κ).Adj x y) : ∃ z, z ∈ S.nodeSet x ∧ z ∈ S.nodeSet y := by
  rcases hS.componentTree_adj_cases hxy with ⟨p, i, ex, ey, hc⟩ | ⟨p, i, ex, ey, hc⟩ <;>
    obtain ⟨z, hz, w, hw⟩ := hS.exists_step_of_cutsCore hc <;> rw [ex, ey]
  · exact ⟨z, ⟨w, hw⟩, hz⟩
  · exact ⟨z, hz, w, hw⟩

/-- The nodes at a region beside a component form a subtree of its tree. -/
theorem connected_regionPiece (hR : IsRadius δ B R) (hadj : (S.classTree n).Adj (.inl A) (.inr κ)) :
    ((hS.componentTree κ).induce (hS.regionPiece κ A)).Connected := by
  classical
  obtain ⟨a, p, a', hp, hs, rfl⟩ := classTree_adj_inl_inr.1 hadj
  set A := S.X.regionOf (S.classSet n) a
  have : Nonempty (hS.regionPiece κ A) := ⟨⟨⟨.inl p, hp⟩, a, ⟨a', hs⟩, rfl⟩⟩
  -- the hyperplane beside the region towards a node is carried along a walk
  have key : ∀ {x y : hS.componentNodes κ} (_ : (hS.componentTree κ).Walk x y)
      (hy : y ∈ hS.regionPiece κ A), ∃ u : hS.regionPiece κ A,
        ((hS.componentTree κ).induce (hS.regionPiece κ A)).Reachable u ⟨y, hy⟩ ∧
        (x = u ∨ x ∉ hS.regionPiece κ A ∧ ∃ e, ((u : hS.componentNodes κ) : P ⊕ ι) = .inl e ∧
          ∀ z ∈ S.nodeSet x, S.X.side e z ≠ S.X.side e a) := by
    intro x y w hy
    induction w with
    | nil => exact ⟨⟨_, hy⟩, .rfl, Or.inl rfl⟩
    | @cons x x₁ y hxx _ ih =>
      obtain ⟨u₁, hr, hu₁⟩ := ih hy
      obtain ⟨z, hz, hz₁⟩ := hS.exists_mem_nodeSet_of_adj hxx
      -- a node meeting the region and separated from it in a common vertex cuts the hyperplane
      have hedge : ∀ {x₀ x₂ : hS.componentNodes κ}, (hS.componentTree κ).Adj x₀ x₂ →
          x₀ ∈ hS.regionPiece κ A → x₂ ∉ hS.regionPiece κ A → ∀ {e}, e ∈ S.classSet n →
          (∀ z ∈ S.nodeSet x₂, S.X.side e z ≠ S.X.side e a) →
          ∃ i, (x₀ : P ⊕ ι) = .inr i ∧ Absorbs κ i ∧ S.CutsCore e i := by
        intro x₀ x₂ h h₀ h₂ e he hsep
        obtain ⟨q, i, e₀, -⟩ | ⟨q, i, e₀, -⟩ := hS.componentTree_adj_cases h
        · exact absurd (hS.mem_regionPiece_of_adj e₀ h₀ h) h₂
        obtain ⟨z₀, hz₀, hA₀⟩ := h₀
        obtain ⟨z₂, h₁, h₁'⟩ := hS.exists_mem_nodeSet_of_adj h
        rw [e₀] at hz₀ h₁
        exact ⟨i, e₀, by simpa [e₀] using (show (x₀ : P ⊕ ι).elim _ _ from x₀.2),
          z₀, hz₀, z₂, h₁, regionOf_eq_iff.1 hA₀ e he ▸ (hsep z₂ h₁').symm⟩
      by_cases hx : x ∈ hS.regionPiece κ A
      · refine ⟨⟨x, hx⟩, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr, Or.inl rfl⟩
        change (S.crossingGraph n).Adj (x : P ⊕ ι) ((u₁ : hS.componentNodes κ) : P ⊕ ι)
        rcases hu₁ with rfl | ⟨hx₁, e, eu, hsep⟩
        · exact hxx
        have he : InComponent κ e := by
          simpa [eu] using (show ((u₁ : hS.componentNodes κ) : P ⊕ ι).elim _ _ from u₁.1.2)
        obtain ⟨i, ei, -, hc⟩ := hedge hxx hx hx₁ he.1.1 hsep
        rw [ei, eu]
        exact (crossingGraph_adj he.1.1 hc).symm
      obtain ⟨u, e₀, u', he₀, hu, huA, hsep₀⟩ := hS.exists_separating_of_isConvex
        (hS.isConvex_nodeSet x) (hS.nonempty_nodeSet x) fun z hz h => hx ⟨z, hz, h⟩
      rcases hu₁ with rfl | ⟨hx₁, e, eu, hsep⟩
      · obtain ⟨i, ei, hi, hc⟩ := hedge hxx.symm u₁.2 hx he₀ hsep₀
        refine ⟨⟨⟨.inl e₀, hi.inComponent he₀ ⟨u, u', hu⟩ hc⟩, u, ⟨u', hu⟩, huA⟩,
          SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr,
          Or.inr ⟨hx, e₀, rfl, hsep₀⟩⟩
        change (S.crossingGraph n).Adj (.inl e₀) ((u₁ : hS.componentNodes κ) : P ⊕ ι)
        rw [ei]
        exact crossingGraph_adj he₀ hc
      · obtain ⟨v, hv, hvA⟩ := u₁.2
        rw [eu] at hv
        obtain ⟨v', hv⟩ := hv
        have he : InComponent κ e := by
          simpa [eu] using (show ((u₁ : hS.componentNodes κ) : P ⊕ ι).elim _ _ from u₁.1.2)
        obtain rfl := hS.eq_of_separating he₀ he.1.1 hu hv huA hvA (hsep₀ z hz) (hsep z hz₁)
        exact ⟨u₁, hr, Or.inr ⟨hx, e₀, eu, hsep₀⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := (hS.isTree_componentTree hR).connected x.1 y.1
  obtain ⟨u, hr, hu | ⟨hu, -⟩⟩ := key w y.2
  · obtain rfl : x = u := Subtype.ext hu
    exact hr
  · exact absurd x.2 hu

/-- The common stabiliser of a region and a component keeps the nodes at the region. -/
theorem smul_mem_regionPiece :
    letI := hS.classAction n
    ∀ (h : stabilizer G (Sum.inr κ : S.ClassNode n)) {x : hS.componentNodes κ},
      (h : G) ∈ stabilizer G (Sum.inl A : S.ClassNode n) → x ∈ hS.regionPiece κ A →
        h • x ∈ hS.regionPiece κ A := by
  let _ := hS.classAction n
  intro h x hA hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨(h : G) • v, hS.smul_mem_nodeSet (h : G) hv,
    Sum.inl.inj ((hS.smul_regionNode (h : G) v).symm.trans (mem_stabilizer_iff.1 hA))⟩

/-- Up to the common stabiliser of a region and a component there are finitely many nodes at the
region. -/
theorem exists_finite_regionPiece (A : S.X.Region (S.classSet n)) :
    letI := hS.classAction n
    ∃ F : Set (hS.componentNodes κ), F.Finite ∧ ∀ x ∈ hS.regionPiece κ A,
      ∃ h : stabilizer G (Sum.inr κ : S.ClassNode n),
        (h : G) ∈ stabilizer G (Sum.inl A : S.ClassNode n) ∧ h • x ∈ F := by
  classical
  let _ := hS.classAction n
  have := hS.finite_orbits
  let F₀ : Set V := Set.range (Quotient.out : orbitRel.Quotient G V → V)
  -- one translate into the region and the component of each pair of a vertex and a node at it
  choose r hr using fun x : V × (P ⊕ ι) => (⟨if h : ∃ g : G,
      S.X.regionOf (S.classSet n) (g • x.1) = A ∧ g • x.2 ∈ hS.componentNodes κ then h.choose
        else 1, fun h => by rw [dif_pos h]; exact h.choose_spec⟩ :
    ∃ r : G, (∃ g : G, S.X.regionOf (S.classSet n) (g • x.1) = A ∧
      g • x.2 ∈ hS.componentNodes κ) →
      S.X.regionOf (S.classSet n) (r • x.1) = A ∧ r • x.2 ∈ hS.componentNodes κ)
  refine ⟨Subtype.val ⁻¹' (⋃ f ∈ F₀, (fun y => r (f, y) • y) '' {y | f ∈ S.nodeSet y}),
    (Set.Finite.biUnion (Set.finite_range _) fun f _ => Set.Finite.image _ ?_).preimage
      Subtype.val_injective.injOn, fun x hx => ?_⟩
  · refine (((hS.finite_next f).image Sum.inl).union
      ((hS.finite_setOf_mem_core f).image Sum.inr)).subset ?_
    rintro (p | i) hy
    · exact Or.inl ⟨p, hy, rfl⟩
    · exact Or.inr ⟨i, hy, rfl⟩
  obtain ⟨v, hv, hvA⟩ := hx
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
  simp only at hg
  obtain ⟨h₁, h₂⟩ := hr (g • v, g • (x : P ⊕ ι))
    ⟨g⁻¹, by rwa [inv_smul_smul], by rw [inv_smul_smul]; exact x.2⟩
  rw [← mul_smul] at h₁ h₂
  set k := r (g • v, g • (x : P ⊕ ι)) * g
  have hk : k ∈ stabilizer G (Sum.inr κ : S.ClassNode n) := by
    obtain ⟨p | i, hy⟩ := x
    · exact hS.mem_stabilizer_of_inComponent k hy h₂
    · exact hS.mem_stabilizer_of_absorbs k hy h₂
  refine ⟨⟨k, hk⟩, ?_, Set.mem_iUnion₂.2 ⟨g • v, hg ▸ Set.mem_range_self _,
    g • (x : P ⊕ ι), hS.smul_mem_nodeSet g hv, (mul_smul _ _ _).symm⟩⟩
  have e : k • (Sum.inl A : S.ClassNode n) = Sum.inl A := by
    conv_lhs => rw [← hvA]
    exact (hS.smul_regionNode k v).trans (congrArg Sum.inl h₁)
  exact e

/-- Modulo the kernel an edge of the orbits of the tree of a component has a finite stabiliser. -/
theorem finite_stabilizer_edge_componentTree (hR : IsRadius δ B R) (hN : S.IsDeep G N L)
    (hL : 400 * (δ + B + 1) ≤ L) {K : Subgroup G} [K.Normal] (hK : K = ⨆ i, N i) :
    letI := hS.classAction n
    letI := imageAction K (stabilizer G (Sum.inr κ : S.ClassNode n)) (hS.componentNodes κ)
    ∀ x y, (orbitTree (hS.componentTree κ)
      (K.subgroupOf (stabilizer G (Sum.inr κ : S.ClassNode n)))).Adj x y →
      ((stabilizer ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K)) x ⊓
        stabilizer ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K)) y :
          Subgroup _) : Set ((stabilizer G (Sum.inr κ : S.ClassNode n)).map
            (QuotientGroup.mk' K))).Finite := by
  let _ := hS.classAction n
  let _ := imageAction K (stabilizer G (Sum.inr κ : S.ClassNode n)) (hS.componentNodes κ)
  intro x y hxy
  obtain ⟨a, rfl⟩ := orbitNode_surjective x
  obtain ⟨b, hab, rfl⟩ := exists_adj_of_orbitTree_adj hS.componentTree_adj_smul hxy
  refine ((hS.finite_map_stabilizerIn_edge hN hK hab).preimage
    Subtype.val_injective.injOn).subset fun q hq => ?_
  have := stabilizerIn_imageAction_inf (K := K) (hS.isTree_componentTree hR)
    hS.componentTree_adj_smul (hS.kernel_le_closure_componentNodes hR hN hL hK) hab
  exact this.le ⟨⟨q, hq.1, rfl⟩, ⟨q, hq.2, rfl⟩⟩

/-- Modulo the kernel the node of a core in the tree of a component has a finite stabiliser. -/
theorem finite_stabilizer_core_componentTree (hN : S.IsDeep G N L)
    {K : Subgroup G} [K.Normal] (hK : K = ⨆ i, N i) {i : ι} {a : hS.componentNodes κ}
    (ha : (a : P ⊕ ι) = .inr i) :
    letI := hS.classAction n
    letI := imageAction K (stabilizer G (Sum.inr κ : S.ClassNode n)) (hS.componentNodes κ)
    (stabilizer ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K))
      (orbitNode (K.subgroupOf (stabilizer G (Sum.inr κ : S.ClassNode n))) a) :
      Set ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K))).Finite := by
  let _ := hS.classAction n
  let _ := imageAction K (stabilizer G (Sum.inr κ : S.ClassNode n)) (hS.componentNodes κ)
  refine ((hN.finite_map_stabilizer hK i).preimage Subtype.val_injective.injOn).subset
    fun q hq => ?_
  obtain ⟨g, hg, e⟩ := (stabilizerIn_imageAction a).le ⟨q, hq, rfl⟩
  have hg := hS.mem_stabilizerIn_componentNodes.1 hg
  rw [ha] at hg
  exact ⟨g, Sum.inr.inj hg, e⟩

/-- Two regions beside a component with no hyperplane of the class between them modulo the
kernel have a finite common stabiliser with the component. -/
theorem finite_stabilizer_component_region_region (hR : IsRadius δ B R) (hN : S.IsDeep G N L)
    (hL : 400 * (δ + B + 1) ≤ L) {K : Subgroup G} [K.Normal] (hK : K = ⨆ i, N i) :
    letI := hS.classAction n
    ∀ {b c : OrbitNode K (S.ClassNode n)},
      (orbitTree (S.classTree n) K).Adj (orbitNode K (Sum.inr κ)) b →
      (orbitTree (S.classTree n) K).Adj (orbitNode K (Sum.inr κ)) c → b ≠ c →
      (∀ v w p, p ∈ S.classSet n → S.X.Step v p w →
        orbitNode K (S.regionNode n v) = b → orbitNode K (S.regionNode n w) ≠ c) →
      ((stabilizer (G ⧸ K) (orbitNode K (Sum.inr κ : S.ClassNode n)) ⊓ stabilizer (G ⧸ K) b ⊓
        stabilizer (G ⧸ K) c : Subgroup (G ⧸ K)) : Set (G ⧸ K)).Finite := by
  let _ := hS.classAction n
  intro b c hb hc hbc hno
  have hadjC := fun g x y (h : (S.classTree n).Adj x y) => hS.classTree_adj_smul n g h
  have hellC : K ≤ Subgroup.closure {g | g ∈ K ∧ ∃ x : S.ClassNode n, g • x = x} := by
    subst hK
    exact hS.iSup_le_closure_fixed n hN
  obtain ⟨yB, hB, rfl⟩ := exists_adj_of_orbitTree_adj hadjC hb
  obtain ⟨yC, hC, rfl⟩ := exists_adj_of_orbitTree_adj hadjC hc
  obtain ⟨B₀, κ', e, -⟩ | ⟨B₀, κ', -, rfl⟩ := classTree_adj_cases hB
  · exact absurd e Sum.inr_ne_inl
  obtain ⟨C₀, κ', e, -⟩ | ⟨C₀, κ', -, rfl⟩ := classTree_adj_cases hC
  · exact absurd e Sum.inr_ne_inl
  let H := stabilizer G (Sum.inr κ : S.ClassNode n)
  let _ := imageAction K H (hS.componentNodes κ)
  let Z := H.map (QuotientGroup.mk' K)
  let Nd := hS.componentNodes κ
  let π : Nd → OrbitNode (K.subgroupOf H) Nd := orbitNode _
  have hT := hS.isTree_componentTree (κ := κ) hR
  have hadj := hS.componentTree_adj_smul (κ := κ)
  have hell := hS.kernel_le_closure_componentNodes (κ := κ) hR hN hL hK
  -- what fixes a region keeps the orbits of the nodes at it
  have hkeep : ∀ {A}, (S.classTree n).Adj (Sum.inr κ) (Sum.inl A) → ∀ q : Z,
      (q : G ⧸ K) ∈ stabilizer (G ⧸ K) (orbitNode K (Sum.inr κ : S.ClassNode n)) →
      (q : G ⧸ K) ∈ stabilizer (G ⧸ K) (orbitNode K (Sum.inl A : S.ClassNode n)) →
      ∀ x ∈ π '' hS.regionPiece κ A, q • x ∈ π '' hS.regionPiece κ A := by
    rintro A hA q hqa hqA _ ⟨x, hx, rfl⟩
    obtain ⟨g, ⟨hga, hgA⟩, e⟩ := (stabilizer_orbitNode_inf hS.isTree_classTree hadjC hellC
      hA).le ⟨hqa, hqA⟩
    obtain rfl : (⟨QuotientGroup.mk' K g, g, hga, rfl⟩ : Z) = q := Subtype.ext e
    exact ⟨_, hS.smul_mem_regionPiece ⟨g, hga⟩ hgA hx, (imageAction_mk _ x).symm⟩
  -- no orbit of a hyperplane meets both pieces
  have hcore : ∀ x ∈ π '' hS.regionPiece κ B₀ ∩ π '' hS.regionPiece κ C₀,
      ∀ (a : Nd) p, π a = x → (a : P ⊕ ι) ≠ .inl p := by
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩ a p ea eap
    obtain ⟨k₁, hk₁, rfl⟩ := orbit_mk_eq_iff.1 ea.symm
    obtain ⟨k₂, hk₂, rfl⟩ := orbit_mk_eq_iff.1 (e.trans ea.symm)
    obtain ⟨v, hv, hvB⟩ := hx
    obtain ⟨v', hv', hvC⟩ := hy
    rw [show ((k₁ • a : Nd) : P ⊕ ι) = .inl ((k₁ : G) • p) from congrArg ((k₁ : G) • ·) eap] at hv
    rw [show ((k₂ • a : Nd) : P ⊕ ι) = .inl ((k₂ : G) • p) from congrArg ((k₂ : G) • ·) eap] at hv'
    obtain ⟨w, hw⟩ := hv
    obtain ⟨w', hw'⟩ := hv'
    set g : G := (k₂ : G) * (k₁ : G)⁻¹
    have hgK : g ∈ K := mul_mem (Subgroup.mem_subgroupOf.1 hk₂)
      (inv_mem (Subgroup.mem_subgroupOf.1 hk₁))
    have horb : ∀ u, orbitNode K (S.regionNode n (g • u)) = orbitNode K (S.regionNode n u) :=
      fun u => orbit_mk_eq_iff.2 ⟨g, hgK, hS.smul_regionNode g u⟩
    have hgw := hS.smul_step g hw
    rw [show g • (k₁ : G) • p = (k₂ : G) • p by simp [g, mul_smul]] at hgw
    have hap : InComponent κ p := by simpa [eap] using (show (a : P ⊕ ι).elim _ _ from a.2)
    have hp : (k₂ : G) • p ∈ S.classSet n := hS.smul_mem_classSet _ hap.1.1
    have hno' : ∀ q ∈ S.classSet n, ∀ r ∈ S.classSet n, ¬S.X.Crosses q r :=
      fun _ hq _ hr => hS.not_crosses hq hr
    have hC' : orbitNode K (Sum.inl C₀ : S.ClassNode n) = orbitNode K (S.regionNode n v') :=
      congrArg (orbitNode K) (congrArg Sum.inl hvC.symm)
    have hB' : orbitNode K (S.regionNode n v) = orbitNode K (Sum.inl B₀ : S.ClassNode n) :=
      congrArg (orbitNode K) (congrArg Sum.inl hvB)
    by_cases hside : S.X.side ((k₂ : G) • p) v' = S.X.side ((k₂ : G) • p) (g • v)
    · exact hbc (hB'.symm.trans ((horb v).symm.trans ((congrArg (orbitNode K)
        (congrArg Sum.inl (regionOf_eq_of_steps hno' hp hw' hgw hside).1.symm)).trans hC'.symm)))
    · refine hno v w _ ?_ hw hB' ((horb w).symm.trans ((congrArg (orbitNode K) (congrArg Sum.inl
        (regionOf_eq_of_steps hno' hp hw' hgw.symm ?_).1.symm)).trans hC'.symm))
      · exact hS.smul_mem_classSet _ hap.1.1
      · rw [Bool.eq_not_of_ne hside, Bool.eq_not_of_ne (Ne.symm hgw.side_ne)]
  let M : Subgroup Z := (stabilizer (G ⧸ K) (orbitNode K (Sum.inr κ : S.ClassNode n)) ⊓
    stabilizer (G ⧸ K) (orbitNode K (Sum.inl B₀ : S.ClassNode n)) ⊓
    stabilizer (G ⧸ K) (orbitNode K (Sum.inl C₀ : S.ClassNode n))).subgroupOf Z
  have hM : (M : Set Z).Finite := by
    refine finite_of_invariant_subtrees (isTree_orbitTree hT hadj hell)
      (fun q x y h => orbitTree_adj_smul hadj ((imageEquiv K H).symm q) h)
      (hS.finite_stabilizer_edge_componentTree hR hN hL hK)
      (connected_induce_image_orbitNode hT hadj hell (hS.connected_regionPiece hR hB.symm))
      (connected_induce_image_orbitNode hT hadj hell (hS.connected_regionPiece hR hC.symm))
      (fun x y hxy hx hy => ?_) (fun x hx => ?_) (fun q hq => hkeep hB q hq.1.1 hq.1.2)
      fun q hq => hkeep hC q hq.1.1 hq.2
    · obtain ⟨a, rfl⟩ := orbitNode_surjective x
      obtain ⟨b, hab, rfl⟩ := exists_adj_of_orbitTree_adj hadj hxy
      rcases hS.componentTree_adj_cases hab with ⟨p, i, ea, -, -⟩ | ⟨p, i, -, eb, -⟩
      · exact hcore _ hx a p rfl ea
      · exact hcore _ hy b p rfl eb
    · obtain ⟨a, rfl⟩ := orbitNode_surjective x
      cases e : (a : P ⊕ ι) with
      | inl p => exact absurd e (hcore _ hx a p rfl)
      | inr i => exact hS.finite_stabilizer_core_componentTree hN hK e
  refine (hM.image Subtype.val).subset fun q hq => ?_
  exact ⟨⟨q, (stabilizer_orbitNode (K := K) (Sum.inr κ : S.ClassNode n)).le hq.1.1⟩, hq, rfl⟩

/-- In a word-hyperbolic filled group the image of the common stabiliser of a region and a
component beside it is quasiconvex. -/
theorem isQuasiconvex_map_stabilizer_region_component (hR : IsRadius δ B R)
    (hN : S.IsDeep G N L) (hL : 1000 * (δ + B + 1) ≤ L) {K : Subgroup G} [K.Normal]
    (hK : K = ⨆ i, N i) (hQ : Group.IsWordHyperbolic (G ⧸ K)) {T : Set (G ⧸ K)} (hT : T.Finite)
    (hTg : Subgroup.closure T = ⊤) (hA : (S.classTree n).Adj (Sum.inl A) (Sum.inr κ)) :
    letI := hS.classAction n
    ((stabilizer G (Sum.inl A : S.ClassNode n) ⊓ stabilizer G (Sum.inr κ : S.ClassNode n)).map
      (QuotientGroup.mk' K)).IsQuasiconvex T := by
  let _ := hS.classAction n
  rw [inf_comm]
  have hL' : 400 * (δ + B + 1) ≤ L := le_trans (by omega) hL
  let H := stabilizer G (Sum.inr κ : S.ClassNode n)
  let _ := imageAction K H (hS.componentNodes κ)
  let Z := H.map (QuotientGroup.mk' K)
  let Nd := hS.componentNodes κ
  let π : Nd → OrbitNode (K.subgroupOf H) Nd := orbitNode _
  let E := (H ⊓ stabilizer G (Sum.inl A : S.ClassNode n)).map (QuotientGroup.mk' K)
  have hE : E ≤ Z := Subgroup.map_mono inf_le_left
  have hZ : Z.IsQuasiconvex T :=
    hS.isQuasiconvex_map_stabilizer_component hR hN hL κ hK hQ hT hTg
  obtain ⟨T', hT', hT'g, -⟩ := hZ.exists_comparison hTg hT
  rw [show (H ⊓ stabilizer G (Sum.inl A : S.ClassNode n)).map (QuotientGroup.mk' K) =
    (E.subgroupOf Z).map Z.subtype from (Subgroup.map_subgroupOf_eq_of_le hE).symm]
  refine hZ.map_subtype hQ hT hTg hT' hT'g ?_
  have htree := hS.isTree_componentTree (κ := κ) hR
  have hadj := hS.componentTree_adj_smul (κ := κ)
  have hell := hS.kernel_le_closure_componentNodes (κ := κ) hR hN hL' hK
  have hadj' : ∀ (q : Z) x y, (orbitTree (hS.componentTree κ) (K.subgroupOf H)).Adj x y →
      (orbitTree (hS.componentTree κ) (K.subgroupOf H)).Adj (q • x) (q • y) :=
    fun q x y h => orbitTree_adj_smul hadj ((imageEquiv K H).symm q) h
  -- an element fixing the region keeps the nodes at it
  have hkeep : ∀ q ∈ E.subgroupOf Z, ∀ x ∈ π '' hS.regionPiece κ A,
      q • x ∈ π '' hS.regionPiece κ A := by
    rintro q hq _ ⟨x, hx, rfl⟩
    obtain ⟨g, ⟨hgκ, hgA⟩, e⟩ := hq
    obtain rfl : (⟨QuotientGroup.mk' K g, g, hgκ, rfl⟩ : Z) = q := Subtype.ext e
    exact ⟨_, hS.smul_mem_regionPiece ⟨g, hgκ⟩ hgA hx, (imageAction_mk _ x).symm⟩
  -- the neighbours of a core modulo the kernel are finite
  have hnbr : ∀ {a : Nd} {i}, (a : P ⊕ ι) = .inr i →
      {y | (orbitTree (hS.componentTree κ) (K.subgroupOf H)).Adj (π a) y}.Finite := by
    intro a i ha
    obtain ⟨B₀, hB, hB'⟩ := exists_finite_neighbours_orbitNode (K := K.subgroupOf H) hadj
      hS.exists_finite_neighbours_componentNodes (π a)
    refine ((hS.finite_stabilizer_core_componentTree hN hK ha).biUnion fun q _ =>
      hB.image (q⁻¹ • ·)).subset fun y hy => ?_
    obtain ⟨g, hga, hgy⟩ := hB' y hy
    refine Set.mem_iUnion₂.2 ⟨imageEquiv K H g, ?_, g • y, hgy, ?_⟩
    · exact (imageEquiv_smul g (π a)).trans hga
    · exact inv_smul_eq_iff.2 (imageEquiv_smul g y).symm
  obtain ⟨F, hF, hF'⟩ := hS.exists_finite_regionPiece (κ := κ) A
  have hmem : ∀ h : H, (h : G) ∈ stabilizer G (Sum.inl A : S.ClassNode n) →
      (⟨QuotientGroup.mk' K h, h, h.2, rfl⟩ : Z) ∈ E.subgroupOf Z := fun h hh =>
    ⟨h, ⟨h.2, hh⟩, rfl⟩
  refine isQuasiconvex_of_invariant_subtree hT' hT'g (isTree_orbitTree htree hadj hell) hadj'
    (hS.finite_stabilizer_edge_componentTree hR hN hL' hK)
    (connected_induce_image_orbitNode htree hadj hell (hS.connected_regionPiece hR hA)) hkeep
    ⟨π '' F, hF.image π, ?_⟩ ⟨⋃ a ∈ {a ∈ F | ∃ i, (a : P ⊕ ι) = .inr i},
      (fun y => (π a, y)) '' {y | (orbitTree (hS.componentTree κ) (K.subgroupOf H)).Adj (π a) y},
      (hF.subset fun a ha => ha.1).biUnion fun a ha => ha.2.elim fun i hi => (hnbr hi).image _,
      ?_⟩ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, hhA, hhF⟩ := hF' x hx
    exact ⟨_, hmem h hhA, h • x, hhF, (imageAction_mk h x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy hxy
    obtain ⟨h, hhA, hhF⟩ := hF' x hx
    obtain ⟨b, hxb, rfl⟩ := exists_adj_of_orbitTree_adj hadj hxy
    -- only cores have edges leaving
    obtain ⟨p, i, ep, -⟩ | ⟨p, i, ei, -⟩ := hS.componentTree_adj_cases hxb
    · exact absurd ⟨b, hS.mem_regionPiece_of_adj ep hx hxb, rfl⟩ hy
    refine ⟨_, hmem h hhA, Set.mem_iUnion₂.2 ⟨h • x, ⟨hhF, (h : G) • i, ?_⟩, π (h • b), ?_, ?_⟩⟩
    · exact congrArg ((h : G) • ·) ei
    · have := hadj' ⟨QuotientGroup.mk' K h, h, h.2, rfl⟩ _ _ hxy
      rwa [imageAction_mk, imageAction_mk] at this
    · exact Prod.ext (imageAction_mk h x).symm (imageAction_mk h b).symm
  · rintro _ ⟨x, hx, rfl⟩
    cases e : (x : P ⊕ ι) with
    | inr i =>
      have : Finite (stabilizer Z (π x)) :=
        (hS.finite_stabilizer_core_componentTree hN hK e).to_subtype
      exact Subgroup.index_ne_zero_of_finite
    | inl p =>
      rw [Subgroup.relIndex_eq_one.2 fun q hq => ?_]
      · exact one_ne_zero
      obtain ⟨g, hg, e'⟩ := (stabilizerIn_imageAction x).le ⟨q, hq, rfl⟩
      have hg := hS.mem_stabilizerIn_componentNodes.1 hg
      rw [e] at hg
      obtain ⟨v, hv, rfl⟩ := hx
      rw [e] at hv
      obtain ⟨w, hw⟩ := hv
      have hp : InComponent κ p := by simpa [e] using (show (x : P ⊕ ι).elim _ _ from x.2)
      exact ⟨g, ⟨hS.mem_stabilizer_of_inComponent g hp
          (by rw [show g • p = p from Sum.inl.inj hg]; exact hp),
        hS.stabilizer_le_stabilizer_region hp.1.1 hw (Sum.inl.inj hg)⟩, e'⟩

end IsPrepared

end CubeComplex.Filling.Setting
