/-
The tree of a component in the filled group.
-/
import Canon.Lemmas.CubeComplex.Filling.FilledTree
import Canon.Lemmas.CubeComplex.Filling.KernelStabiliser
import Canon.Lemmas.CubeComplex.Filling.TreeCombination
import Canon.Lemmas.GroupTheory.QuasiconvexWalks
import Mathlib.Algebra.Group.Action.Sum

/-!
# The tree of a component

The hyperplanes and absorbed cores of a component form a tree, on which the stabiliser of the
component acts cofinitely. The kernel of a deep family meets that stabiliser in the rotations about
the absorbed cores, each fixing its core, and modulo the kernel the stabilisers of cores are
finite. So in a system of the filled group with combinations the image of the stabiliser of a
component is good when those of its hyperplanes are.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.finite_setOf_mem_core`.
* `CubeComplex.Filling.Setting.IsDeep.finite_map_stabilizer`.
* `CubeComplex.Filling.Setting.IsPrepared.componentTree`, `isTree_componentTree`.
* `CubeComplex.Filling.Setting.IsPrepared.good_map_stabilizer_component`.
* `CubeComplex.Filling.Setting.IsPrepared.isQuasiconvex_map_stabilizer_wall`.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L n : ℕ} {N : ι → Subgroup G}

omit [MulAction G P] in
/-- Modulo the kernel the stabiliser of a core is finite. -/
theorem IsDeep.finite_map_stabilizer (hN : S.IsDeep G N L) {K : Subgroup G} [K.Normal]
    (hK : K = ⨆ i, N i) (i : ι) :
    (((stabilizer G i).map (QuotientGroup.mk' K) : Subgroup (G ⧸ K)) : Set (G ⧸ K)).Finite := by
  have hfin : Finite (stabilizer G i ⧸ (N i).subgroupOf (stabilizer G i)) :=
    Nat.finite_of_card_ne_zero (hN.relIndex_ne_zero i)
  refine (Set.finite_range fun q : stabilizer G i ⧸ (N i).subgroupOf (stabilizer G i) =>
    QuotientGroup.mk' K (q.out : G)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨QuotientGroup.mk ⟨g, hg⟩, QuotientGroup.eq.2 ?_⟩
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq'
    (QuotientGroup.mk ⟨g, hg⟩ : stabilizer G i ⧸ (N i).subgroupOf (stabilizer G i)))
  exact hK ▸ Subgroup.mem_iSup_of_mem i (Subgroup.mem_subgroupOf.1 this)

namespace IsPrepared

variable (hS : S.IsPrepared G δ B R) {κ : S.ClassComponent n}
include hS

/-- A vertex lies in finitely many cores. -/
theorem finite_setOf_mem_core (v : V) : {j | v ∈ S.core j}.Finite := by
  have := hS.finite_cores
  choose F hF hF' using hS.core_cofinite
  refine Set.Finite.subset (s := ⋃ i ∈ Set.range (Quotient.out : orbitRel.Quotient G ι → ι),
      ⋃ f ∈ F i, {j | ∃ g : G, g • v = f ∧ g • j = i})
    ((Set.finite_range _).biUnion fun i _ => (hF i).biUnion fun f _ => ?_) fun j hj => ?_
  · refine Set.Subsingleton.finite fun j ⟨g, hg, hgj⟩ j' ⟨g', hg', hgj'⟩ => ?_
    have e : g⁻¹ * g' = 1 := hS.free _ v (by rw [mul_smul, hg', ← hg, inv_smul_smul])
    obtain rfl := inv_mul_eq_one.1 e
    exact smul_left_cancel g (hgj.trans hgj'.symm)
  · obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G ι) j)
    simp only at hg
    obtain ⟨h, hh, hhv⟩ := hF' _ _ (hg ▸ hS.smul_mem_core g j v hj)
    refine Set.mem_iUnion₂.2 ⟨_, Set.mem_range_self _, Set.mem_iUnion₂.2 ⟨_, hhv, h * g,
      mul_smul h g v, ?_⟩⟩
    rw [mul_smul, hg, mem_stabilizer_iff.1 hh]

/-- An element carrying a hyperplane of a component into it fixes the component. -/
theorem mem_stabilizer_of_inComponent (g : G) {p : P} (hp : InComponent κ p)
    (hgp : InComponent κ (g • p)) :
    letI := hS.classAction n
    g ∈ stabilizer G (Sum.inr κ : S.ClassNode n) := by
  obtain ⟨κ', hκ', e⟩ := hS.smul_inComponent g hp
  exact e.trans (congrArg Sum.inr (hκ'.unique hgp))

/-- An element carrying an absorbed core to an absorbed core fixes the component. -/
theorem mem_stabilizer_of_absorbs (g : G) {i : ι} (hi : Absorbs κ i)
    (hgi : Absorbs κ (g • i)) :
    letI := hS.classAction n
    g ∈ stabilizer G (Sum.inr κ : S.ClassNode n) := by
  obtain ⟨p, hp, hpi⟩ := hi
  obtain ⟨κ', hκ', e⟩ := hS.smul_inComponent g hp
  exact e.trans (congrArg Sum.inr
    (Absorbs.unique ⟨_, hκ', hS.cutsCore_smul g hpi⟩ hgi))

variable (κ)

/-- The hyperplanes and the absorbed cores of a component, under its stabiliser. -/
def componentNodes :
    letI := hS.classAction n
    SubMulAction (stabilizer G (Sum.inr κ : S.ClassNode n)) (P ⊕ ι) :=
  letI := hS.classAction n
  { carrier := {x | x.elim (InComponent κ ·) (Absorbs κ ·)}
    smul_mem' := by
      rintro ⟨g, hg⟩ (p | i) hx
      · obtain ⟨κ', hκ', e⟩ := hS.smul_inComponent g hx
        obtain rfl : κ = κ' := Sum.inr.inj (hg.symm.trans e)
        exact hκ'
      · obtain ⟨p, hp, hpi⟩ := hx
        obtain ⟨κ', hκ', e⟩ := hS.smul_inComponent g hp
        obtain rfl : κ = κ' := Sum.inr.inj (hg.symm.trans e)
        exact ⟨_, hκ', hS.cutsCore_smul g hpi⟩ }

/-- The tree of a component: its hyperplanes joined to the cores that they cross. -/
def componentTree : SimpleGraph (hS.componentNodes κ) :=
  (S.crossingGraph n).comap Subtype.val

variable {κ}

/-- An edge of the tree of a component joins a hyperplane and a core that it crosses. -/
theorem componentTree_adj_cases {a b : hS.componentNodes κ}
    (hab : (hS.componentTree κ).Adj a b) :
    (∃ p i, (a : P ⊕ ι) = .inl p ∧ (b : P ⊕ ι) = .inr i ∧ S.CutsCore p i) ∨
      ∃ p i, (a : P ⊕ ι) = .inr i ∧ (b : P ⊕ ι) = .inl p ∧ S.CutsCore p i := by
  obtain ⟨p | i, ha⟩ := a <;> obtain ⟨b, hb⟩ := b
  · obtain ⟨j, rfl, -, hc⟩ := crossingGraph_adj_inl hab
    exact Or.inl ⟨p, j, rfl, rfl, hc⟩
  · obtain ⟨q, rfl, -, hc⟩ := crossingGraph_adj_inr hab
    exact Or.inr ⟨q, i, rfl, rfl, hc⟩

/-- The stabiliser of a component acts on its tree. -/
theorem componentTree_adj_smul :
    letI := hS.classAction n
    ∀ (h : stabilizer G (Sum.inr κ : S.ClassNode n)) (a b : hS.componentNodes κ),
      (hS.componentTree κ).Adj a b → (hS.componentTree κ).Adj (h • a) (h • b) := by
  let _ := hS.classAction n
  have key : ∀ (h : stabilizer G (Sum.inr κ : S.ClassNode n)) (a b : hS.componentNodes κ) p i,
      (a : P ⊕ ι) = .inl p → (b : P ⊕ ι) = .inr i → S.CutsCore p i →
        (hS.componentTree κ).Adj (h • a) (h • b) := by
    intro h a b p i ea eb hc
    change (S.crossingGraph n).Adj ((h : G) • (a : P ⊕ ι)) ((h : G) • (b : P ⊕ ι))
    rw [ea, eb, Sum.smul_inl, Sum.smul_inr]
    have hp : InComponent κ p := by simpa [ea] using (show (a : P ⊕ ι).elim _ _ from a.2)
    exact crossingGraph_adj ((hS.cls_smul _ p).trans hp.1.1) (hS.cutsCore_smul _ hc)
  intro h a b hab
  rcases hS.componentTree_adj_cases hab with ⟨p, i, ea, eb, hc⟩ | ⟨p, i, ea, eb, hc⟩
  · exact key h a b p i ea eb hc
  · exact (key h b a p i eb ea hc).symm

/-- An element of the group fixes a node of the tree exactly when it fixes the hyperplane or
core. -/
theorem mem_stabilizerIn_componentNodes {a : hS.componentNodes κ} {g : G} :
    letI := hS.classAction n
    g ∈ Agol.stabilizerIn (stabilizer G (Sum.inr κ : S.ClassNode n)) a ↔
      g • (a : P ⊕ ι) = a := by
  let _ := hS.classAction n
  refine ⟨?_, fun hg => ⟨⟨g, ?_⟩, Subtype.ext hg, rfl⟩⟩
  · rintro ⟨h, hh, rfl⟩
    exact congrArg Subtype.val hh
  · obtain ⟨p | i, ha⟩ := a
    · exact hS.mem_stabilizer_of_inComponent g ha
        (by rw [show g • p = p from Sum.inl.inj hg]; exact ha)
    · exact hS.mem_stabilizer_of_absorbs g ha
        (by rw [show g • i = i from Sum.inr.inj hg]; exact ha)

/-- The stabiliser of a hyperplane of a component is that of its node. -/
theorem stabilizerIn_componentNodes_inl {p : P} (hp : InComponent κ p) :
    letI := hS.classAction n
    Agol.stabilizerIn (stabilizer G (Sum.inr κ : S.ClassNode n))
      (⟨.inl p, hp⟩ : hS.componentNodes κ) = stabilizer G p :=
  Subgroup.ext fun _ => hS.mem_stabilizerIn_componentNodes.trans
    ⟨fun e => Sum.inl.inj e, fun e => congrArg Sum.inl e⟩

/-- An edge of the tree of a component has a finite stabiliser modulo the kernel. -/
theorem finite_map_stabilizerIn_edge (hN : S.IsDeep G N L) {K : Subgroup G} [K.Normal]
    (hK : K = ⨆ i, N i) {a b : hS.componentNodes κ} (hab : (hS.componentTree κ).Adj a b) :
    letI := hS.classAction n
    (((Agol.stabilizerIn (stabilizer G (Sum.inr κ : S.ClassNode n)) a ⊓
      Agol.stabilizerIn (stabilizer G (Sum.inr κ : S.ClassNode n)) b).map
        (QuotientGroup.mk' K) : Subgroup (G ⧸ K)) : Set (G ⧸ K)).Finite := by
  let _ := hS.classAction n
  rcases hS.componentTree_adj_cases hab with ⟨p, i, -, eb, -⟩ | ⟨p, i, ea, -, -⟩
  · refine (hN.finite_map_stabilizer hK i).subset (Subgroup.map_mono fun g hg => ?_)
    have := hS.mem_stabilizerIn_componentNodes.1 hg.2
    rw [eb] at this
    exact Sum.inr.inj this
  · refine (hN.finite_map_stabilizer hK i).subset (Subgroup.map_mono fun g hg => ?_)
    have := hS.mem_stabilizerIn_componentNodes.1 hg.1
    rw [ea] at this
    exact Sum.inr.inj this

/-- The tree of a component is a tree. -/
theorem isTree_componentTree (hR : IsRadius δ B R) : (hS.componentTree κ).IsTree := by
  obtain ⟨p₀, hp₀⟩ := exists_inComponent κ
  have : Nonempty (hS.componentNodes κ) := ⟨⟨.inl p₀, hp₀⟩⟩
  refine ⟨⟨fun a b => ?_⟩, (isAcyclic_crossingGraph hS hR n).comap
    (G' := S.crossingGraph n) ⟨Subtype.val, fun h => h⟩ Subtype.val_injective⟩
  have hr : ∀ a : hS.componentNodes κ, (S.crossingGraph n).Reachable (.inl p₀) a := by
    rintro ⟨p | i, ha⟩
    · exact hp₀.reachable ha
    · obtain ⟨q, hq, hqi⟩ := ha
      exact (hp₀.reachable hq).trans (crossingGraph_adj hq.1.1 hqi).reachable
  have hin : ∀ (x y : P ⊕ ι) (_ : (S.crossingGraph n).Walk x y) (hx : x ∈ hS.componentNodes κ)
      (hy : y ∈ hS.componentNodes κ),
      (hS.componentTree κ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y w
    induction w with
    | nil => exact fun _ _ => SimpleGraph.Reachable.rfl
    | @cons x z y hxz w ih =>
      intro hx hy
      have hz : z ∈ hS.componentNodes κ := by
        rcases x with p | i
        · obtain ⟨j, rfl, -, hc⟩ := crossingGraph_adj_inl hxz
          exact ⟨p, hx, hc⟩
        · obtain ⟨q, rfl, hq, hc⟩ := crossingGraph_adj_inr hxz
          obtain ⟨v, -, w, hs⟩ := hS.exists_step_of_cutsCore hc
          exact Absorbs.inComponent hx hq ⟨v, w, hs⟩ hc
      have hadj : (hS.componentTree κ).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hxz
      exact hadj.reachable.trans (ih hz hy)
  obtain ⟨w⟩ := (hr a).symm.trans (hr b)
  exact hin _ _ w a.2 b.2

/-- The stabiliser of a component has finitely many orbits on the nodes of its tree. -/
theorem finite_orbits_componentNodes :
    letI := hS.classAction n
    Finite (orbitRel.Quotient (stabilizer G (Sum.inr κ : S.ClassNode n))
      (hS.componentNodes κ)) := by
  classical
  let _ := hS.classAction n
  let H := stabilizer G (Sum.inr κ : S.ClassNode n)
  let Nd := hS.componentNodes κ
  have := hS.finite_orbits
  have := hS.finite_cores
  let F : Set V := Set.range (Quotient.out : orbitRel.Quotient G V → V)
  have hF : F.Finite := Set.finite_range _
  have hrep : ∀ v : V, ∃ g : G, g • v ∈ F := fun v => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
    simp only at hg
    exact ⟨g, hg ▸ Set.mem_range_self _⟩
  choose r hr using fun x : P ⊕ ι => (⟨if h : ∃ g : G, g • x ∈ Nd then h.choose else 1,
    fun h => by rw [dif_pos h]; exact h.choose_spec⟩ :
      ∃ r : G, (∃ g : G, g • x ∈ Nd) → r • x ∈ Nd)
  let E : Set (P ⊕ ι) := (⋃ f ∈ F, Sum.inl '' {p | ∃ w, S.X.Step f p w}) ∪
    Set.range fun o : orbitRel.Quotient G ι => Sum.inr o.out
  have hE : E.Finite :=
    (hF.biUnion fun f _ => (hS.finite_next f).image _).union (Set.finite_range _)
  have : Finite (Subtype.val ⁻¹' ((fun x => r x • x) '' E) : Set Nd) :=
    ((hE.image _).preimage Subtype.val_injective.injOn).to_subtype
  refine Finite.of_surjective (fun a : (Subtype.val ⁻¹' ((fun x => r x • x) '' E) : Set Nd) =>
    (Quotient.mk'' a.1 : orbitRel.Quotient H Nd)) fun q => ?_
  induction q using Quotient.inductionOn' with
  | _ a => ?_
  obtain ⟨g, hg⟩ : ∃ g : G, g • (a : P ⊕ ι) ∈ E := by
    obtain ⟨p | i, ha⟩ := a
    · obtain ⟨v, w, hs⟩ := ha.1.2
      obtain ⟨g, hg⟩ := hrep v
      exact ⟨g, Or.inl (Set.mem_iUnion₂.2
        ⟨_, hg, g • p, ⟨g • w, hS.smul_step g hs⟩, rfl⟩)⟩
    · obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G ι) i)
      simp only at hg
      exact ⟨g, Or.inr ⟨⟦i⟧, congrArg Sum.inr hg.symm⟩⟩
  have hm : (r (g • (a : P ⊕ ι)) * g) • (a : P ⊕ ι) ∈ Nd := by
    rw [mul_smul]
    exact hr _ ⟨g⁻¹, by rw [inv_smul_smul]; exact a.2⟩
  have hmH : r (g • (a : P ⊕ ι)) * g ∈ H := by
    obtain ⟨p | i, ha⟩ := a
    · exact hS.mem_stabilizer_of_inComponent _ ha hm
    · exact hS.mem_stabilizer_of_absorbs _ ha hm
  refine ⟨⟨(⟨_, hmH⟩ : H) • a, ?_⟩, Quotient.eq''.2 ⟨⟨_, hmH⟩, rfl⟩⟩
  exact ⟨_, hg, (mul_smul _ _ _).symm⟩

/-- At a node of the tree of a component there are finitely many edges up to its stabiliser. -/
theorem exists_finite_neighbours_componentNodes :
    letI := hS.classAction n
    ∀ a : hS.componentNodes κ, ∃ E : Set (hS.componentNodes κ), E.Finite ∧
      ∀ b, (hS.componentTree κ).Adj a b →
        ∃ h : stabilizer G (Sum.inr κ : S.ClassNode n), h • a = a ∧ h • b ∈ E := by
  classical
  let _ := hS.classAction n
  have := hS.finite_orbits
  let F : Set V := Set.range (Quotient.out : orbitRel.Quotient G V → V)
  have hF : F.Finite := Set.finite_range _
  have hrep : ∀ v : V, ∃ g : G, g • v ∈ F := fun v => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
    simp only at hg
    exact ⟨g, hg ▸ Set.mem_range_self _⟩
  rintro ⟨p | i, ha⟩
  · -- one vertex in each orbit on the carrier
    choose r hr using fun x : V × P => (⟨if h : ∃ g : G, g • x.2 = p then h.choose else 1,
      fun h => by rw [dif_pos h]; exact h.choose_spec⟩ :
        ∃ r : G, (∃ g : G, g • x.2 = p) → r • x.2 = p)
    refine ⟨Subtype.val ⁻¹' (⋃ f ∈ F, ⋃ q ∈ {q | ∃ w, S.X.Step f q w},
      Sum.inr '' {j | r (f, q) • f ∈ S.core j}), (hF.biUnion fun f _ => (hS.finite_next f).biUnion
        fun q _ => (hS.finite_setOf_mem_core _).image _).preimage
          Subtype.val_injective.injOn, fun b hab => ?_⟩
    obtain ⟨j, hj, -, hc⟩ := crossingGraph_adj_inl hab
    obtain ⟨v, hv, w, hs⟩ := hS.exists_step_of_cutsCore hc
    obtain ⟨g, hg⟩ := hrep v
    have hrp : (r (g • v, g • p) * g) • p = p := by
      rw [mul_smul]
      exact hr (g • v, g • p) ⟨g⁻¹, inv_smul_smul g p⟩
    refine ⟨⟨_, hS.mem_stabilizer_of_inComponent _ ha (hrp.symm ▸ ha)⟩,
      Subtype.ext (congrArg Sum.inl hrp), ?_⟩
    refine Set.mem_iUnion₂.2 ⟨_, hg, Set.mem_iUnion₂.2 ⟨g • p, ⟨g • w, hS.smul_step g hs⟩,
      (r (g • v, g • p) * g) • j, ?_, ?_⟩⟩
    · simpa [mul_smul] using hS.smul_mem_core (r (g • v, g • p) * g) j v hv
    · exact (congrArg (fun x : P ⊕ ι => (r (g • v, g • p) * g) • x) hj).symm
  · obtain ⟨Fi, hFi, hFi'⟩ := hS.core_cofinite i
    refine ⟨Subtype.val ⁻¹' (⋃ f ∈ Fi, Sum.inl '' {q | ∃ w, S.X.Step f q w}),
      (hFi.biUnion fun f _ => (hS.finite_next f).image _).preimage
        Subtype.val_injective.injOn, fun b hab => ?_⟩
    obtain ⟨q, hq, -, hc⟩ := crossingGraph_adj_inr hab
    obtain ⟨v, hv, w, hs⟩ := hS.exists_step_of_cutsCore hc
    obtain ⟨g, hg, hgv⟩ := hFi' v hv
    refine ⟨⟨g, hS.stabilizer_le_of_absorbs ha hg⟩,
      Subtype.ext (congrArg Sum.inr (mem_stabilizer_iff.1 hg)), ?_⟩
    exact Set.mem_iUnion₂.2 ⟨_, hgv, g • q, ⟨g • w, hS.smul_step g hs⟩,
      (congrArg (fun x : P ⊕ ι => g • x) hq).symm⟩

/-- The kernel meets the stabiliser of a component in elements fixing nodes of its tree, up to
generation. -/
theorem kernel_le_closure_componentNodes (hR : IsRadius δ B R) (hN : S.IsDeep G N L)
    (hL : 400 * (δ + B + 1) ≤ L) {K : Subgroup G} (hK : K = ⨆ i, N i) :
    letI := hS.classAction n
    K.subgroupOf (stabilizer G (Sum.inr κ : S.ClassNode n)) ≤
      Subgroup.closure {h | h ∈ K.subgroupOf (stabilizer G (Sum.inr κ : S.ClassNode n)) ∧
        ∃ a : hS.componentNodes κ, h • a = a} := by
  let _ := hS.classAction n
  intro h hh
  let H := stabilizer G (Sum.inr κ : S.ClassNode n)
  let Nd := hS.componentNodes κ
  have hmem : (h : G) ∈ H ⊓ ⨆ i, N i := ⟨h.2, hK ▸ Subgroup.mem_subgroupOf.1 hh⟩
  replace hmem : (h : G) ∈ ⨆ i, ⨆ _ : Absorbs κ i, N i :=
    (hS.stabilizer_inf_iSup_component hN hL hR).le hmem
  suffices (h : G) ∈
      (Subgroup.closure {h : H | h ∈ K.subgroupOf H ∧ ∃ a : Nd, h • a = a}).map H.subtype by
    obtain ⟨h', hh', e⟩ := this
    rwa [← Subtype.ext (a1 := h') (a2 := h) e]
  refine (iSup₂_le fun i hi g hg => ?_ : (⨆ i, ⨆ _ : Absorbs κ i, N i) ≤ _) hmem
  exact ⟨⟨g, hS.stabilizer_le_of_absorbs hi (hN.le_stabilizer i hg)⟩,
    Subgroup.subset_closure ⟨hK ▸ Subgroup.mem_iSup_of_mem i hg, ⟨.inr i, hi⟩,
      Subtype.ext (congrArg Sum.inr (mem_stabilizer_iff.1 (hN.le_stabilizer i hg)))⟩, rfl⟩

variable (κ)

open Agol in
/-- **Component nodes.** In a system of the filled group with combinations, the image of the
stabiliser of a component is good when it is convex cocompact, the images of the stabilisers of
its hyperplanes are good and convex cocompact, and finite subgroups are. -/
theorem good_map_stabilizer_component (hR : IsRadius δ B R) (hN : S.IsDeep G N L)
    (hL : 400 * (δ + B + 1) ≤ L) {K : Subgroup G} [K.Normal]
    (hK : K = ⨆ i, N i) {W P' : Type u} [MulAction (G ⧸ K) W] {X : HalfspaceSystem W P'}
    {Good : Subgroup (G ⧸ K) → Prop} (hcomb : HasCombinations X Good)
    (hfinite : ∀ J : Subgroup (G ⧸ K), (J : Set (G ⧸ K)).Finite →
      Good J ∧ IsConvexCocompact X J)
    (hκ : letI := hS.classAction n
      IsConvexCocompact X
        ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K)))
    (hwall : ∀ p, InComponent κ p → Good ((stabilizer G p).map (QuotientGroup.mk' K)) ∧
      IsConvexCocompact X ((stabilizer G p).map (QuotientGroup.mk' K))) :
    letI := hS.classAction n
    Good ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K)) := by
  let _ := hS.classAction n
  have := hS.finite_orbits_componentNodes (κ := κ)
  refine good_map_of_tree hcomb (hS.isTree_componentTree hR) hS.componentTree_adj_smul
    (fun h a b hab e _ => ?_) hS.exists_finite_neighbours_componentNodes
    (hS.kernel_le_closure_componentNodes hR hN hL hK) hκ (fun a => ?_)
    (fun a b hab => (hfinite _ (hS.finite_map_stabilizerIn_edge hN hK hab)).2)
    fun a b c hab _ _ => ?_
  · have e' : (h : G) • (a : P ⊕ ι) = b := congrArg Subtype.val e
    rcases hS.componentTree_adj_cases hab with ⟨p, i, ea, eb, -⟩ | ⟨p, i, ea, eb, -⟩ <;>
      rw [ea, eb] at e' <;> simp at e'
  · obtain ⟨p | i, ha⟩ := a
    · rw [hS.stabilizerIn_componentNodes_inl ha]
      exact hwall p ha
    · refine hfinite _ ((hN.finite_map_stabilizer hK i).subset (Subgroup.map_mono fun g hg => ?_))
      exact Sum.inr.inj (hS.mem_stabilizerIn_componentNodes.1 hg)
  · rcases hS.componentTree_adj_cases hab with ⟨p, i, -, eb, -⟩ | ⟨p, i, ea, -, -⟩
    · refine (hN.finite_map_stabilizer hK i).subset fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := hx.1.2
      have := hS.mem_stabilizerIn_componentNodes.1 hg
      rw [eb] at this
      exact ⟨g, Sum.inr.inj this, rfl⟩
    · refine (hN.finite_map_stabilizer hK i).subset fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := hx.1.1
      have := hS.mem_stabilizerIn_componentNodes.1 hg
      rw [ea] at this
      exact ⟨g, Sum.inr.inj this, rfl⟩

open Agol in
/-- In a word-hyperbolic filled group the images of the stabilisers of the hyperplanes of a
component are quasiconvex when that of the stabiliser of the component is. -/
theorem isQuasiconvex_map_stabilizer_wall (hR : IsRadius δ B R) (hN : S.IsDeep G N L)
    (hL : 400 * (δ + B + 1) ≤ L) {K : Subgroup G} [K.Normal] (hK : K = ⨆ i, N i)
    (hQ : Group.IsWordHyperbolic (G ⧸ K)) {U : Set (G ⧸ K)} (hU : U.Finite)
    (hUg : Subgroup.closure U = ⊤)
    (hκ : letI := hS.classAction n
      ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K)).IsQuasiconvex U)
    {p : P} (hp : InComponent κ p) :
    ((stabilizer G p).map (QuotientGroup.mk' K)).IsQuasiconvex U := by
  let _ := hS.classAction n
  rw [← hS.stabilizerIn_componentNodes_inl hp]
  refine isQuasiconvex_map_of_tree hQ hU hUg (hS.isTree_componentTree hR)
    hS.componentTree_adj_smul hS.exists_finite_neighbours_componentNodes
    (hS.kernel_le_closure_componentNodes hR hN hL hK) hκ (fun a b hab => ?_) _
  have := (hS.finite_map_stabilizerIn_edge hN hK hab).to_subtype
  exact Subgroup.isQuasiconvex_of_finite hUg

end IsPrepared

end CubeComplex.Filling.Setting
