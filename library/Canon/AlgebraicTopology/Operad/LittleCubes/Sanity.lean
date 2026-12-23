import Canon.AlgebraicTopology.Operad.LittleCubes
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Canon.AlgebraicTopology.Operad.LittleCubes.Widening.FurtherChecks
import Canon.Models.MayLittleCubes
import Canon.Lemmas.Topology.UnorderedConfiguration
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.OrderClosed
import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Braid.Homological.PairConfig
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Separation.Hausdorff

section

universe u

open Function Operad

namespace LittleCubesSanity

theorem exists_littleCube_toFun_eq_id (n : ℕ) : ∃ c : LittleCube n, ∀ t, c.toFun t = t :=
  ⟨LittleCube.unit, fun t ↦ funext fun i ↦ by simp [LittleCube.toFun, LittleCube.unit]⟩

theorem not_exists_littleCube_toFun_eq_swap :
    ¬ ∃ c : LittleCube 2, ∀ t ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1,
      c.toFun t = t ∘ Equiv.swap 0 1 := by
  rintro ⟨c, hc⟩
  have h1 := congrFun (hc ![1 / 4, 1 / 2] (Set.mem_univ_pi.2 fun k ↦ by fin_cases k <;> norm_num)) 0
  have h2 := congrFun (hc ![1 / 2, 1 / 2] (Set.mem_univ_pi.2 fun k ↦ by fin_cases k <;> norm_num)) 0
  simp [LittleCube.toFun] at h1 h2
  linarith [c.lo_lt_hi 0]

theorem image_toFun_eq_openBox {n : ℕ} (c : LittleCube n) :
    c.toFun '' Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1) = c.openBox := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    refine Set.mem_univ_pi.2 fun k ↦ ?_
    have h := Set.mem_univ_pi.1 ht k; have hw := sub_pos.2 (c.lo_lt_hi k)
    simp only [LittleCube.toFun, Set.mem_Ioo] at h ⊢
    constructor <;> nlinarith [mul_pos hw h.1, mul_pos hw (sub_pos.2 h.2)]
  · intro hx
    refine ⟨fun k ↦ (x k - c.lo k) / (c.hi k - c.lo k), Set.mem_univ_pi.2 fun k ↦ ?_,
      funext fun k ↦ ?_⟩
    · have h := Set.mem_univ_pi.1 hx k; have hw := sub_pos.2 (c.lo_lt_hi k)
      simp only [Set.mem_Ioo] at h ⊢
      rw [lt_div_iff₀ hw, div_lt_iff₀ hw]; constructor <;> linarith
    · have hw := (sub_pos.2 (c.lo_lt_hi k)).ne'
      simp only [LittleCube.toFun]; field_simp; ring

theorem isEmpty_littleCubes_zero_two : IsEmpty ((littleCubes 0).ops 2) := ⟨fun c ↦
  Set.disjoint_left.1 (c.2 (show (0 : Fin 2) ≠ 1 by decide))
    (Set.mem_univ_pi.2 fun k ↦ k.elim0 : (Fin.elim0 : Fin 0 → ℝ) ∈ _)
    (Set.mem_univ_pi.2 fun k ↦ k.elim0)⟩

theorem exists_littleCubes_one_two_touching :
    ∃ c : (littleCubes 1).ops 2, (c.1 0).hi = (c.1 1).lo := by
  let a : LittleCube 1 := ⟨fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ le_rfl, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num⟩
  let b : LittleCube 1 := ⟨fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ le_rfl⟩
  have hab : Disjoint a.openBox b.openBox := Set.disjoint_left.2 fun x hx hx' ↦ by
    have h := Set.mem_univ_pi.1 hx 0; have h' := Set.mem_univ_pi.1 hx' 0
    simp only [a, b, Set.mem_Ioo] at h h'; linarith [h.2, h'.1]
  refine ⟨(⟨![a, b], ?_⟩ : {c : Fin 2 → LittleCube 1 //
    Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox}), rfl⟩
  intro r s hrs
  fin_cases r <;> fin_cases s
  · exact absurd rfl hrs
  · exact hab
  · exact hab.symm
  · exact absurd rfl hrs

theorem isSigmaFree_littleCubes (n : ℕ) : (littleCubes n).IsSigmaFree := by
  intro j g c hc
  refine Equiv.ext fun r ↦ Classical.byContradiction fun h ↦ ?_
  have hne : g r ≠ r := by simpa using h
  have h1 := congrFun (congrArg Subtype.val hc) (g r)
  change c.1 (g.symm (g r)) = c.1 (g r) at h1
  rw [Equiv.symm_apply_apply] at h1
  have hd : Disjoint (c.1 (g r)).openBox (c.1 r).openBox := c.2 hne
  rw [← h1] at hd
  have hmid : (fun k ↦ ((c.1 r).lo k + (c.1 r).hi k) / 2) ∈ (c.1 r).openBox :=
    Set.mem_univ_pi.2 fun k ↦ by
      have := (c.1 r).lo_lt_hi k; simp only [Set.mem_Ioo]; constructor <;> linarith
  exact Set.disjoint_left.1 hd hmid hmid

theorem LittleCubesColimit.isSigmaFree (C : LittleCubesColimit) : C.op.IsSigmaFree := by
  intro j g x hx
  obtain ⟨n, c, rfl⟩ := C.exists_ι j x
  refine isSigmaFree_littleCubes n j g c (C.injective_ι n j ?_)
  rw [(C.ι n).map_relabel]; exact hx

theorem nonempty_littleCubesInfty_ops (j : ℕ) : Nonempty (littleCubesInfty.ops j) := by
  have hj : ∀ r : Fin j, (0 : ℝ) < j := fun r ↦ by exact_mod_cast r.pos
  let c : Fin j → LittleCube 1 := fun r ↦
    ⟨fun _ ↦ r / j, fun _ ↦ (r + 1) / j, fun _ ↦ by positivity,
      fun _ ↦ by rw [div_lt_div_iff_of_pos_right (hj r)]; linarith,
      fun _ ↦ div_le_one_of_le₀ (by exact_mod_cast r.isLt) (hj r).le⟩
  have hc : Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox := fun r s hrs ↦
    Set.disjoint_left.2 fun x hx hx' ↦ hrs <| by
      have h := Set.mem_univ_pi.1 hx 0; have h' := Set.mem_univ_pi.1 hx' 0
      simp only [c, Set.mem_Ioo] at h h'
      have h1 : (r : ℝ) / j < (s + 1) / j := h.1.trans h'.2
      have h2 : (s : ℝ) / j < (r + 1) / j := h'.1.trans h.2
      rw [div_lt_div_iff_of_pos_right (hj r)] at h1 h2
      have h1' : (r : ℕ) < s + 1 := by exact_mod_cast h1
      have h2' : (s : ℕ) < r + 1 := by exact_mod_cast h2
      exact Fin.ext (by omega)
  exact ⟨(littleCubesInftyIncl 1).app j ⟨c, hc⟩⟩

theorem not_surjective_littleCubesInftyIncl_one_two :
    ¬ Surjective ((littleCubesInftyIncl 1).app 2) := by
  let a : LittleCubeInfty := ⟨0, fun i ↦ if i = 1 then 1 / 2 else 1, fun _ ↦ le_rfl,
    fun i ↦ by split_ifs <;> norm_num, fun i ↦ by split_ifs <;> norm_num,
    ⟨2, fun i hi ↦ ⟨rfl, if_neg (by omega)⟩⟩⟩
  let b : LittleCubeInfty := ⟨fun i ↦ if i = 1 then 1 / 2 else 0, 1,
    fun i ↦ by split_ifs <;> norm_num, fun i ↦ by split_ifs <;> norm_num, fun _ ↦ le_rfl,
    ⟨2, fun i hi ↦ ⟨if_neg (by omega), rfl⟩⟩⟩
  have hab : Disjoint a.openBox b.openBox := Set.disjoint_left.2 fun x hx hx' ↦ by
    have h := Set.mem_univ_pi.1 hx 1; have h' := Set.mem_univ_pi.1 hx' 1
    simp only [a, b, Set.mem_Ioo, if_true] at h h'; linarith [h.2, h'.1]
  let x : littleCubesInfty.ops 2 := (⟨![a, b], fun r s hrs ↦ by
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · exact hab
    · exact hab.symm
    · exact absurd rfl hrs⟩ : LittleCubesInftyOps 2)
  rintro hsurj
  obtain ⟨c, hc⟩ := hsurj x
  have h := congrArg (fun y : littleCubesInfty.ops 2 ↦ (y.1 0).hi 1) hc
  change (c.1 0).toInfty.hi 1 = a.hi 1 at h
  simp only [LittleCube.toInfty, lt_self_iff_false, dite_false, a] at h
  norm_num at h

theorem continuous_littleCubesInfty_lo (j : ℕ) (r : Fin j) (i : ℕ) :
    Continuous fun c : littleCubesInfty.ops j ↦ (c.1 r).lo i := by
  refine continuous_iSup_dom.2 fun n ↦ continuous_coinduced_dom.2 ?_
  have hc : Continuous fun c : LittleCube n ↦ (c.lo, c.hi) := continuous_induced_dom
  have h0 : Continuous fun c : LittleCube n ↦ c.lo := continuous_fst.comp hc
  by_cases hi : i < n
  · exact ((continuous_apply (⟨i, hi⟩ : Fin n)).comp (h0.comp ((continuous_apply r).comp
      continuous_subtype_val))).congr fun c ↦ by
        change (c.1 r).lo ⟨i, hi⟩ = (c.1 r).toInfty.lo i
        simp only [LittleCube.toInfty, dif_pos hi]
  · exact continuous_const.congr fun c ↦ (dif_neg hi).symm

def conf01 : TopCat.configurationSpace (Fin 2) ℝ :=
  Subtype.mk (p := Injective) ![0, 1] fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at h)

def conf10 : TopCat.configurationSpace (Fin 2) ℝ :=
  Subtype.mk (p := Injective) ![1, 0] fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at h)

def conf02 : TopCat.configurationSpace (Fin 2) ℝ :=
  Subtype.mk (p := Injective) ![0, 2] fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num at h)

theorem unordered_mk_conf01_eq :
    (Quot.mk _ conf01 : UnorderedConfigurationSpace (Fin 2) ℝ) = Quot.mk _ conf10 :=
  Quot.sound ⟨Equiv.swap 0 1, funext fun k ↦ by fin_cases k <;> simp [conf01, conf10]⟩

theorem unordered_mk_conf01_ne :
    (Quot.mk _ conf01 : UnorderedConfigurationSpace (Fin 2) ℝ) ≠ Quot.mk _ conf02 := by
  intro h
  have key : ∀ a b : TopCat.configurationSpace (Fin 2) ℝ,
      (∃ σ : Equiv.Perm (Fin 2), b.1 = a.1 ∘ σ) → Set.range a.1 = Set.range b.1 := by
    rintro a b ⟨σ, hσ⟩; rw [hσ, σ.surjective.range_comp]
  have hr := congrArg
    (Quot.lift (fun c : TopCat.configurationSpace (Fin 2) ℝ ↦ Set.range c.1) key) h
  change Set.range conf01.1 = Set.range conf02.1 at hr
  have h1 : (1 : ℝ) ∈ Set.range conf01.1 := ⟨1, rfl⟩
  rw [hr] at h1
  obtain ⟨k, hk⟩ := h1
  fin_cases k <;> norm_num [conf02] at hk

/-- Three points have three unordered configurations of two points. -/
theorem card_unorderedConfigurationSpace_fin_two_fin_three :
    Nat.card (UnorderedConfigurationSpace (Fin 2) (Fin 3)) = 3 := by
  let φ : UnorderedConfigurationSpace (Fin 2) (Fin 3) → {s : Finset (Fin 3) // s.card = 2} :=
    Quot.lift (fun f ↦ ⟨Finset.univ.image f.1,
        (Finset.card_image_of_injective _ f.2).trans (Fintype.card_fin 2)⟩)
      fun f g ⟨σ, h⟩ ↦ Subtype.ext (by
        simp only [h, ← Finset.image_image, Finset.image_univ_equiv σ])
  have hi : ∀ f g : Fin 2 → Fin 3, f 0 ≠ f 1 → g 0 ≠ g 1 →
      Finset.univ.image f = Finset.univ.image g → ∃ σ : Equiv.Perm (Fin 2), g = f ∘ σ := by decide
  have hs : ∀ s : Finset (Fin 3), s.card = 2 →
      ∃ f : Fin 2 → Fin 3, Injective f ∧ Finset.univ.image f = s := by decide
  have hφ : Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f⟩ ⟨g⟩ h
      exact Quot.sound (hi _ _ (f.2.ne (by decide)) (g.2.ne (by decide)) (congrArg Subtype.val h))
    · rintro ⟨s, h⟩
      obtain ⟨f, hf, hfs⟩ := hs s h
      exact ⟨Quot.mk _ ⟨f, hf⟩, Subtype.ext hfs⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card]
  decide

theorem connectedSpace_unorderedConfigurationSpace_fin_two_real :
    ConnectedSpace (UnorderedConfigurationSpace (Fin 2) ℝ) := by
  let f : ℝ × Set.Ioi (0 : ℝ) → TopCat.configurationSpace (Fin 2) ℝ := fun p ↦
    Subtype.mk (p := Injective) ![p.1, p.1 + p.2] fun a b h ↦ by
      have hp : (0 : ℝ) < p.2 := p.2.2
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> linarith
  have hf : Continuous f := Continuous.subtype_mk (continuous_pi fun k ↦ by
    fin_cases k
    · exact continuous_fst
    · exact continuous_fst.add (continuous_subtype_val.comp continuous_snd)) _
  have : ConnectedSpace ℝ := { toNonempty := ⟨0⟩ }
  have : ConnectedSpace (Set.Ioi (0 : ℝ)) := isConnected_iff_connectedSpace.1 isConnected_Ioi
  refine Surjective.connectedSpace (f := Quot.mk _ ∘ f) ?_ (continuous_quot_mk.comp hf)
  rintro ⟨c⟩
  rcases lt_or_gt_of_ne (c.2.ne (by decide : (0 : Fin 2) ≠ 1)) with h | h
  · refine ⟨(c.1 0, ⟨c.1 1 - c.1 0, sub_pos.2 h⟩), congrArg (Quot.mk _) ?_⟩
    exact Subtype.ext (funext fun k ↦ by fin_cases k <;> simp [f])
  · refine ⟨(c.1 1, ⟨c.1 0 - c.1 1, sub_pos.2 h⟩), Quot.sound ⟨Equiv.swap 0 1, ?_⟩⟩
    exact funext fun k ↦ by fin_cases k <;> simp [f]

theorem unorderedConfigurationSpace_topology_ne_bot :
    UnorderedConfigurationSpace.instTopologicalSpace (Fin 2) ℝ ≠ ⊥ := fun hb ↦ by
  have := connectedSpace_unorderedConfigurationSpace_fin_two_real
  have : DiscreteTopology (UnorderedConfigurationSpace (Fin 2) ℝ) := ⟨hb⟩
  have hs : Subsingleton (UnorderedConfigurationSpace (Fin 2) ℝ) :=
    subsingleton_of_preconnected_totallyDisconnected
  exact unordered_mk_conf01_ne (hs.elim _ _)

/-- Tuples of any number of points give one configuration exactly when they differ by a
permutation, and the permutations act freely. -/
theorem unordered_mk_eq_iff_and_free {I : Type} {M : Type} [TopologicalSpace M]
    (f g : TopCat.configurationSpace I M) (σ : Equiv.Perm I) :
    ((Quot.mk _ f : UnorderedConfigurationSpace I M) = Quot.mk _ g ↔
        ∃ τ : Equiv.Perm I, g.1 = f.1 ∘ τ) ∧
      (f.1 ∘ σ = f.1 → σ = 1) :=
  ⟨UnorderedConfigurationSpace.mk_eq_mk_iff, fun h ↦ Equiv.ext fun i ↦ f.2 (congrFun h i)⟩

/-- The configurations of `j` points are the subsets with `j` points. -/
theorem exists_bijective_subsets (j : ℕ) (M : Type) [TopologicalSpace M] :
    ∃ φ : UnorderedConfigurationSpace (Fin j) M → {s : Set M // s.ncard = j ∧ s.Finite},
      Bijective φ ∧ ∀ f, (φ (Quot.mk _ f)).1 = Set.range f.1 := by
  refine ⟨Quot.lift (fun f ↦ ⟨Set.range f.1,
    by rw [Set.ncard_range_of_injective f.2, Nat.card_eq_fintype_card, Fintype.card_fin],
    Set.finite_range _⟩) fun f g ⟨τ, h⟩ ↦ Subtype.ext (by
      simp only [h, τ.surjective.range_comp]), ⟨?_, ?_⟩, fun f ↦ rfl⟩
  · rintro ⟨f⟩ ⟨g⟩ h
    have h : Set.range f.1 = Set.range g.1 := congrArg Subtype.val h
    choose e he using fun i ↦ (h.symm ▸ Set.mem_range_self i : g.1 i ∈ Set.range f.1)
    have hb : Bijective e := Finite.injective_iff_bijective.1 fun a b hab ↦
      g.2 (by rw [← he a, ← he b, hab])
    exact Quot.sound ⟨Equiv.ofBijective e hb, funext fun i ↦ (he i).symm⟩
  · rintro ⟨s, hs, hf⟩
    have e : Fin j ≃ s := by
      have := hf.fintype
      exact (Fintype.equivFinOfCardEq (by rw [← hs, Set.ncard_eq_toFinset_card',
        Set.toFinset_card])).symm
    refine ⟨Quot.mk _ ⟨fun i ↦ (e i : M), Subtype.val_injective.comp e.injective⟩,
      Subtype.ext ?_⟩
    show Set.range (fun i ↦ (e i : M)) = s
    exact (e.surjective.range_comp (Subtype.val : s → M)).trans Subtype.range_coe

/-- The projection is an open quotient map. -/
theorem isOpen_unordered_iff {I : Type} {M : Type} [TopologicalSpace M]
    (U : Set (UnorderedConfigurationSpace I M)) :
    (IsOpen U ↔ IsOpen ((Quot.mk _ :
        TopCat.configurationSpace I M → UnorderedConfigurationSpace I M) ⁻¹' U)) ∧
      IsOpenMap (Quot.mk _ : TopCat.configurationSpace I M → UnorderedConfigurationSpace I M) :=
  ⟨UnorderedConfigurationSpace.isQuotientMap_mk.isOpen_preimage.symm,
    UnorderedConfigurationSpace.isOpenMap_mk⟩

/-- Two points of the line form the open half plane `x < y`. -/
theorem nonempty_homeomorph_halfPlane :
    Nonempty (UnorderedConfigurationSpace (Fin 2) ℝ ≃ₜ {p : ℝ × ℝ // p.1 < p.2}) := by
  let fwd : UnorderedConfigurationSpace (Fin 2) ℝ → {p : ℝ × ℝ // p.1 < p.2} :=
    UnorderedConfigurationSpace.descend
      (fun w ↦ ⟨(min (w.1 0) (w.1 1), max (w.1 0) (w.1 1)),
        min_lt_max.2 (w.2.ne (by decide))⟩)
      (fun τ w ↦ by
        obtain rfl | rfl : τ = 1 ∨ τ = Equiv.swap 0 1 := by revert τ; decide
        · rfl
        · refine Subtype.ext ?_
          simp [UnorderedConfigurationSpace.permute, min_comm, max_comm])
  let bwd : {p : ℝ × ℝ // p.1 < p.2} → UnorderedConfigurationSpace (Fin 2) ℝ := fun p ↦
    UnorderedConfigurationSpace.mk (Subtype.mk (p := Injective) ![p.1.1, p.1.2] fun a b h ↦ by
      have := p.2
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> linarith)
  refine ⟨{ toFun := fwd, invFun := bwd, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro x
    obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective x
    rcases lt_or_gt_of_ne (w.2.ne (by decide : (0 : Fin 2) ≠ 1)) with h | h
    · refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k ↦ ?_))
      fin_cases k <;> simp [fwd, UnorderedConfigurationSpace.descend_mk, h.le]
    · refine (UnorderedConfigurationSpace.mk_eq_mk_iff.2
        ⟨Equiv.swap 0 1, funext fun k ↦ ?_⟩)
      fin_cases k <;> simp [fwd, UnorderedConfigurationSpace.descend_mk, h.le]
  · intro p
    refine Subtype.ext ?_
    show (min p.1.1 p.1.2, max p.1.1 p.1.2) = p.1
    rw [min_eq_left p.2.le, max_eq_right p.2.le]
  · exact UnorderedConfigurationSpace.continuous_descend _ (Continuous.subtype_mk
      (((UnorderedConfigurationSpace.continuous_entry 0).min
        (UnorderedConfigurationSpace.continuous_entry 1)).prodMk
        ((UnorderedConfigurationSpace.continuous_entry 0).max
          (UnorderedConfigurationSpace.continuous_entry 1))) _)
  · exact UnorderedConfigurationSpace.continuous_mk.comp
      (UnorderedConfigurationSpace.continuous_tuple fun k ↦ by
        fin_cases k
        · exact continuous_fst.comp continuous_subtype_val
        · exact continuous_snd.comp continuous_subtype_val)

theorem continuous_configurationSpaceInfty_apply {I : Type u} [Finite I] (i : I) (k : ℕ) :
    Continuous fun c : ConfigurationSpaceInfty I ↦ c.1 i k := by
  refine continuous_iSup_dom.2 fun n ↦ continuous_coinduced_dom.2 ?_
  by_cases hk : k < n
  · have : ((fun c : ConfigurationSpaceInfty I ↦ c.1 i k) ∘
        ConfigurationSpaceInfty.ofEuclidean n) = fun c ↦ c.1 i ⟨k, hk⟩ := funext fun c ↦ by
      change Finsupp.embDomain Fin.valEmbedding (Finsupp.equivFunOnFinite.symm (c.1 i))
        (Fin.valEmbedding ⟨k, hk⟩) = _
      exact (Finsupp.embDomain_apply_self _ _ _).trans rfl
    rw [this]; exact (continuous_apply _).comp ((continuous_apply i).comp continuous_subtype_val)
  · have : ((fun c : ConfigurationSpaceInfty I ↦ c.1 i k) ∘
        ConfigurationSpaceInfty.ofEuclidean n) = fun _ ↦ 0 :=
      funext fun c ↦ Finsupp.embDomain_of_notMem_range _ _ _ <| by
      rintro ⟨a, rfl⟩; exact hk a.2
    rw [this]; exact continuous_const

theorem exists_ofEuclidean_eq {I : Type u} [Finite I] (c : ConfigurationSpaceInfty I) :
    ∃ n, ∃ c' : TopCat.configurationSpace I (Fin n → ℝ),
      ConfigurationSpaceInfty.ofEuclidean n c' = c := by
  cases nonempty_fintype I
  set N := (Finset.univ.biUnion fun i ↦ (c.1 i).support).sup id + 1
  have hrec : ∀ i k, euclideanToInfty N (fun m : Fin N ↦ c.1 i m) k = c.1 i k := by
    intro i k
    by_cases hk : k < N
    · change Finsupp.embDomain Fin.valEmbedding (Finsupp.equivFunOnFinite.symm _)
        (Fin.valEmbedding ⟨k, hk⟩) = _
      exact (Finsupp.embDomain_apply_self _ _ _).trans rfl
    · rw [euclideanToInfty, Finsupp.embDomain_of_notMem_range Fin.valEmbedding _ k (by
        rintro ⟨a, rfl⟩; exact hk a.2)]
      refine (Finsupp.notMem_support_iff.1 fun hmem ↦ hk ?_).symm
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id)
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hmem⟩))
  refine ⟨N, Subtype.mk (p := Injective) (fun i m ↦ c.1 i m) fun i i' h ↦ c.2 <|
    Finsupp.ext fun k ↦ by
      rw [← hrec i k, ← hrec i' k]; exact congrArg (fun v ↦ euclideanToInfty N v k) h,
    Subtype.ext (funext fun i ↦ Finsupp.ext (hrec i))⟩

end LittleCubesSanity

namespace LittleCubesSanity

open Operad Models.MayLittleCubes

noncomputable def mayGPlusCube : LittleCube 2 where
  lo i := gPlusLo i
  hi i := gPlusHi i
  zero_le_lo i := gPlus_zero_le_lo i
  lo_lt_hi i := gPlus_lo_lt_hi i
  hi_le_one i := gPlus_hi_le_one i

noncomputable def mayGMinusCube : LittleCube 2 where
  lo i := gMinusLo i
  hi i := gMinusHi i
  zero_le_lo i := gMinus_zero_le_lo i
  lo_lt_hi i := gMinus_lo_lt_hi i
  hi_le_one i := gMinus_hi_le_one i

def identityCube : LittleCube 2 := LittleCube.unit

noncomputable def mayPair : (littleCubes 2).ops 2 :=
  ⟨![mayGMinusCube, mayGPlusCube],
    pairwise_fin_two (disjoint_gMinus_gPlus (fun i : Fin 2 ↦ (i : ℕ)) 0 rfl)
      (disjoint_gMinus_gPlus (fun i : Fin 2 ↦ (i : ℕ)) 0 rfl).symm⟩

theorem mayGPlusCube_toFun (t : Fin 2 → ℝ) :
    mayGPlusCube.toFun t 0 = (1 + t 0) / 2 ∧ mayGPlusCube.toFun t 1 = t 1 :=
  ⟨gPlus_apply_zero (t 0), gPlus_apply_one (t 1)⟩

theorem mayGPlusCube_image :
    mayGPlusCube.toFun '' Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1) =
        {x | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} ∧
      identityCube.toFun '' Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1) ≠
        {x | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [image_toFun_eq_openBox]
    ext x
    simp only [LittleCube.openBox, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_ofPred_eq,
      mayGPlusCube, gPlusLo, gPlusHi]
    norm_num
  · rw [image_toFun_eq_openBox] at h
    have hx : (![1 / 4, 1 / 2] : Fin 2 → ℝ) ∈ identityCube.openBox :=
      Set.mem_univ_pi.2 fun k ↦ by
        fin_cases k <;> norm_num [identityCube, LittleCube.unit]
    rw [h] at hx
    norm_num at hx

theorem mayGPlusCube_alpha_beta :
    mayGPlusCube.toFun (fun _ ↦ 1 / 4) = ![5 / 8, 1 / 4] ∧
      mayGPlusCube.toFun (fun _ ↦ 3 / 4) = ![7 / 8, 3 / 4] := by
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;>
    fin_cases k <;> norm_num [LittleCube.toFun, mayGPlusCube, gPlusLo, gPlusHi]

theorem mayGPlusCube_comp_lo :
    (mayGPlusCube.comp mayGMinusCube).lo 0 = 1 / 2 ∧
      (mayGMinusCube.comp mayGPlusCube).lo 0 = 1 / 4 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [LittleCube.comp, mayGPlusCube, mayGMinusCube, gPlusLo, gPlusHi, gMinusLo, gMinusHi]

theorem mayGPlusCube_determined :
    mayGPlusCube.toFun 0 = mayGPlusCube.lo ∧ mayGPlusCube.toFun 1 = mayGPlusCube.hi ∧
      ∀ d : LittleCube 2, d.toFun 0 = mayGPlusCube.toFun 0 →
        d.toFun 1 = mayGPlusCube.toFun 1 → d = mayGPlusCube :=
  ⟨apply_zero _ _, apply_one _ _, fun d h0 h1 ↦ LittleCube.ext
    ((apply_zero d.lo d.hi).symm.trans (h0.trans (apply_zero _ _)))
    ((apply_one d.lo d.hi).symm.trans (h1.trans (apply_one _ _)))⟩

theorem mayGPlusCube_separation :
    Disjoint mayGMinusCube.openBox mayGPlusCube.openBox ∧
      ¬ Disjoint mayGMinusCube.openBox identityCube.openBox :=
  ⟨disjoint_gMinus_gPlus (fun i : Fin 2 ↦ (i : ℕ)) 0 rfl, not_disjoint_gMinus_unit _⟩

noncomputable def mayGPlusCubeInfty : LittleCubeInfty where
  lo := gPlusLo
  hi := gPlusHi
  zero_le_lo := gPlus_zero_le_lo
  lo_lt_hi := gPlus_lo_lt_hi
  hi_le_one := gPlus_hi_le_one
  exists_eq := gPlus_exists_eq

noncomputable def mayGMinusCubeInfty : LittleCubeInfty where
  lo := gMinusLo
  hi := gMinusHi
  zero_le_lo := gMinus_zero_le_lo
  lo_lt_hi := gMinus_lo_lt_hi
  hi_le_one := gMinus_hi_le_one
  exists_eq := gMinus_exists_eq

def identityCubeInfty : LittleCubeInfty := LittleCubeInfty.unit

theorem mayGPlusCube_toInfty : mayGPlusCube.toInfty = mayGPlusCubeInfty :=
  LittleCubeInfty.ext (funext gPlusLo_extend) (funext gPlusHi_extend)

theorem mayGPlusCubeInfty_stabilize :
    mayGPlusCube.stabilize.toInfty = mayGPlusCubeInfty ∧
      mayGPlusCubeInfty.restrict 2 = mayGPlusCube :=
  ⟨LittleCubeInfty.ext (funext gPlusLo_stabilize) (funext gPlusHi_stabilize), rfl⟩

theorem mayGPlusCubeInfty_separation :
    Disjoint mayGMinusCubeInfty.openBox mayGPlusCubeInfty.openBox ∧
      ¬ Disjoint mayGMinusCubeInfty.openBox identityCubeInfty.openBox :=
  ⟨disjoint_gMinus_gPlus id 0 rfl, not_disjoint_gMinus_unit id⟩

theorem injective_stabilize (n : ℕ) :
    Injective (LittleCube.stabilize : LittleCube n → LittleCube (n + 1)) := by
  intro a b h
  ext i
  · simpa only [LittleCube.stabilize, Fin.snoc_castSucc] using
      congrFun (congrArg LittleCube.lo h) i.castSucc
  · simpa only [LittleCube.stabilize, Fin.snoc_castSucc] using
      congrFun (congrArg LittleCube.hi h) i.castSucc

theorem injective_littleCubesStabilize (n j : ℕ) :
    Injective ((littleCubesStabilize n).app j) := fun _ _ h ↦
  Subtype.ext (funext fun r ↦ injective_stabilize n (congrFun (congrArg Subtype.val h) r))

theorem mayGPlusCubeInfty_not_stage_zero (c : LittleCube 0) : c.toInfty ≠ mayGPlusCubeInfty := by
  intro h
  have h0 := congrArg (fun d : LittleCubeInfty ↦ d.lo 0) h
  change (if h : 0 < 0 then c.lo ⟨0, h⟩ else 0) = gPlusLo 0 at h0
  rw [dif_neg (lt_irrefl 0)] at h0
  norm_num [gPlusLo] at h0

theorem mayGPlusCubeInfty_stage :
    (∃ d : LittleCube 1, d.toInfty = mayGPlusCubeInfty) ∧
      (¬ ∃ d : LittleCube 0, d.toInfty = mayGPlusCubeInfty) ∧
      (∀ _ : ℕ, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
      ¬ ∃ c : LittleCubeInfty, c.lo = fun _ ↦ 1 / 2 := by
  refine ⟨⟨mayGPlusCubeInfty.restrict 1, ?_⟩, fun ⟨d, hd⟩ ↦ mayGPlusCubeInfty_not_stage_zero d hd,
    fun _ ↦ by norm_num, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext i
    · change (if h : i < 1 then gPlusLo i else 0) = gPlusLo i
      split_ifs with h
      · rfl
      · rw [gPlusLo, if_neg (by omega)]
    · change (if h : i < 1 then gPlusHi i else 1) = gPlusHi i
      split_ifs <;> rfl
  · obtain ⟨N, hN⟩ := c.exists_eq
    have h := (hN N le_rfl).1
    rw [hc] at h
    norm_num at h

theorem not_exists_littleCubeInfty_lo_half : ¬ ∃ c : LittleCubeInfty, ∀ i, c.lo i = 1 / 2 :=
  fun ⟨c, hc⟩ ↦ mayGPlusCubeInfty_stage.2.2.2 ⟨c, funext hc⟩

noncomputable def mayColimit : LittleCubesColimit := littleCubesColimit

noncomputable def mayPairInfty : mayColimit.op.ops 2 := (mayColimit.ι 2).app 2 mayPair

theorem mayColimit_op : mayColimit.op = littleCubesInfty := rfl

theorem mayColimit_ident :
    mayColimit.op = littleCubesInfty ∧ mayPairInfty.1 0 = mayGMinusCubeInfty ∧
      mayPairInfty.1 1 = mayGPlusCubeInfty :=
  ⟨rfl, LittleCubeInfty.ext (funext gMinusLo_extend) (funext gMinusHi_extend),
    mayGPlusCube_toInfty⟩

theorem mayColimit_ident' :
    mayPairInfty.1 0 = mayGMinusCubeInfty ∧ mayPairInfty.1 1 = mayGPlusCubeInfty :=
  ⟨LittleCubeInfty.ext (funext gMinusLo_extend) (funext gMinusHi_extend), mayGPlusCube_toInfty⟩

theorem mayColimit_isSigmaFree :
    mayColimit.op.IsSigmaFree ∧
      mayColimit.op.relabel (Equiv.swap 0 1) mayPairInfty ≠ mayPairInfty :=
  ⟨LittleCubesColimit.isSigmaFree mayColimit,
    fun h ↦ gPlusLo_zero_ne (congrArg (fun y : mayColimit.op.ops 2 ↦ (y.1 0).lo 0) h)⟩

theorem mayColimit_separation :
    ¬ Surjective ((mayColimit.ι 0).app 2) ∧ ¬ Surjective ((mayColimit.ι 1).app 2) :=
  ⟨fun h ↦ (h mayPairInfty).elim fun a _ ↦ isEmpty_littleCubes_zero_two.false a,
    not_surjective_littleCubesInftyIncl_one_two⟩

noncomputable def halfCubeLow (n : ℕ) : LittleCubeInfty :=
  ⟨0, fun i ↦ if i = n then 1 / 2 else 1, fun _ ↦ le_rfl, fun i ↦ by split_ifs <;> norm_num,
    fun i ↦ by split_ifs <;> norm_num, ⟨n + 1, fun i hi ↦ ⟨rfl, if_neg (by omega)⟩⟩⟩

noncomputable def halfCubeHigh (n : ℕ) : LittleCubeInfty :=
  ⟨fun i ↦ if i = n then 1 / 2 else 0, 1, fun i ↦ by split_ifs <;> norm_num,
    fun i ↦ by split_ifs <;> norm_num, fun _ ↦ le_rfl,
    ⟨n + 1, fun i hi ↦ ⟨if_neg (by omega), rfl⟩⟩⟩

theorem disjoint_halfCubeLow_halfCubeHigh (n : ℕ) :
    Disjoint (halfCubeLow n).openBox (halfCubeHigh n).openBox :=
  Set.disjoint_left.2 fun x hx hx' ↦ by
    have h := Set.mem_univ_pi.1 hx n; have h' := Set.mem_univ_pi.1 hx' n
    simp only [halfCubeLow, halfCubeHigh, Set.mem_Ioo, if_true] at h h'; linarith [h.2, h'.1]

theorem toInfty_ne_halfCubeLow (n : ℕ) (c : LittleCube n) : c.toInfty ≠ halfCubeLow n := by
  intro h
  have h1 := congrArg (fun d : LittleCubeInfty ↦ d.hi n) h
  change (if h : n < n then c.hi ⟨n, h⟩ else 1) = if n = n then 1 / 2 else 1 at h1
  rw [dif_neg (lt_irrefl n), if_pos rfl] at h1
  norm_num at h1

theorem mayColimit_not_surjective (n : ℕ) :
    ¬ Surjective ((mayColimit.ι n).app 1) ∧ ¬ Surjective ((mayColimit.ι n).app 2) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hs (⟨![halfCubeLow n], fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩ :
      LittleCubesInftyOps 1)
    exact toInfty_ne_halfCubeLow n (c.1 0) (congrFun (congrArg Subtype.val hc) 0)
  · obtain ⟨c, hc⟩ := hs (⟨![halfCubeLow n, halfCubeHigh n], fun r s hrs ↦ by
      fin_cases r <;> fin_cases s
      · exact absurd rfl hrs
      · exact disjoint_halfCubeLow_halfCubeHigh n
      · exact (disjoint_halfCubeLow_halfCubeHigh n).symm
      · exact absurd rfl hrs⟩ : LittleCubesInftyOps 2)
    exact toInfty_ne_halfCubeLow n (c.1 0) (congrFun (congrArg Subtype.val hc) 0)

theorem LittleCubesColimit.exists_later (C D : LittleCubesColimit) (j n : ℕ)
    (c : (littleCubes n).ops j) (k : ℕ) (hk : n ≤ k) :
    ∃ e : (littleCubes k).ops j, (C.ι k).app j e = (C.ι n).app j c ∧
      (D.ι k).app j e = (D.ι n).app j c := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨c, rfl, rfl⟩
  | succ k _ ih =>
    obtain ⟨e, hC, hD⟩ := ih
    exact ⟨(littleCubesStabilize k).app j e, (C.ι_stabilize k j e).trans hC,
      (D.ι_stabilize k j e).trans hD⟩

theorem LittleCubesColimit.ι_eq_of_ι_eq (C D : LittleCubesColimit) (j n m : ℕ)
    (c : (littleCubes n).ops j) (c' : (littleCubes m).ops j)
    (h : (C.ι n).app j c = (C.ι m).app j c') : (D.ι n).app j c = (D.ι m).app j c' := by
  obtain ⟨e, hC, hD⟩ :=
    LittleCubesColimit.exists_later C D j n c (max n m) (le_max_left n m)
  obtain ⟨e', hC', hD'⟩ :=
    LittleCubesColimit.exists_later C D j m c' (max n m) (le_max_right n m)
  have he : e = e' := C.injective_ι _ j (hC.trans (h.trans hC'.symm))
  rw [← hD, ← hD', he]

noncomputable def LittleCubesColimit.compare (C D : LittleCubesColimit) (j : ℕ) :
    C.op.ops j → D.op.ops j := fun x ↦
  (D.ι (C.exists_ι j x).choose).app j (C.exists_ι j x).choose_spec.choose

theorem LittleCubesColimit.compare_ι (C D : LittleCubesColimit) (j n : ℕ)
    (c : (littleCubes n).ops j) :
    LittleCubesColimit.compare C D j ((C.ι n).app j c) = (D.ι n).app j c :=
  LittleCubesColimit.ι_eq_of_ι_eq C D j _ n _ c
    (C.exists_ι j ((C.ι n).app j c)).choose_spec.choose_spec

theorem LittleCubesColimit.continuous_compare (C D : LittleCubesColimit) (j : ℕ) :
    Continuous (LittleCubesColimit.compare C D j) := by
  refine continuous_def.2 fun U hU ↦ (C.isOpen_iff j _).2 fun n ↦ ?_
  have h : (C.ι n).app j ⁻¹' (LittleCubesColimit.compare C D j ⁻¹' U) =
      (D.ι n).app j ⁻¹' U := by
    ext c; simp only [Set.mem_preimage, LittleCubesColimit.compare_ι C D j n c]
  rw [h]; exact hU.preimage ((D.ι n).app j).continuous

theorem LittleCubesColimit.exists_homeomorph (C D : LittleCubesColimit) (j : ℕ) :
    ∃ e : C.op.ops j ≃ₜ D.op.ops j, (∀ n c, e ((C.ι n).app j c) = (D.ι n).app j c) ∧
      ∀ (σ : Fin j ≃ Fin j) x, e (C.op.relabel σ x) = D.op.relabel σ (e x) := by
  have inv : ∀ (A B : LittleCubesColimit) x,
      LittleCubesColimit.compare B A j (LittleCubesColimit.compare A B j x) = x := by
    intro A B x
    obtain ⟨n, c, rfl⟩ := A.exists_ι j x
    rw [LittleCubesColimit.compare_ι A B j n c, LittleCubesColimit.compare_ι B A j n c]
  let e : C.op.ops j ≃ₜ D.op.ops j :=
    { toFun := LittleCubesColimit.compare C D j
      invFun := LittleCubesColimit.compare D C j
      left_inv := inv C D
      right_inv := inv D C
      continuous_toFun := LittleCubesColimit.continuous_compare C D j
      continuous_invFun := LittleCubesColimit.continuous_compare D C j }
  refine ⟨e, LittleCubesColimit.compare_ι C D j, fun σ x ↦ ?_⟩
  obtain ⟨n, c, rfl⟩ := C.exists_ι j x
  change LittleCubesColimit.compare C D j _ =
    D.op.relabel σ (LittleCubesColimit.compare C D j _)
  rw [← (C.ι n).map_relabel, LittleCubesColimit.compare_ι C D j n,
    LittleCubesColimit.compare_ι C D j n, (D.ι n).map_relabel]

end LittleCubesSanity

namespace LittleCubesSanity

open Operad Models.MayLittleCubes

theorem mayGPlusCube_openBox :
    mayGPlusCube.openBox = {x | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} := by
  ext x
  simp only [LittleCube.openBox, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_ofPred_eq,
    mayGPlusCube, gPlusLo, gPlusHi]
  norm_num

theorem littleCube_unit_two_value :
    (LittleCube.unit : LittleCube 2).lo = 0 ∧ (LittleCube.unit : LittleCube 2).hi = 1 ∧
      (LittleCube.unit : LittleCube 2).toFun ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4] := by
  refine ⟨rfl, rfl, funext fun k ↦ ?_⟩
  fin_cases k <;> norm_num [LittleCube.toFun, LittleCube.unit]

theorem littleCubes_comp_mayPair :
    (((littleCubes 2).comp (fun _ ↦ 2) mayPair fun _ ↦ mayPair).1
        (finSigmaFinEquiv ⟨0, 1⟩)).lo 0 = 1 / 4 ∧
      (((littleCubes 2).comp (fun _ ↦ 2) mayPair fun _ ↦ mayPair).1
        (finSigmaFinEquiv ⟨1, 0⟩)).lo 0 = 1 / 2 := by
  refine ⟨?_, ?_⟩ <;>
    simp [littleCubes, mayPair, LittleCube.comp, mayGPlusCube, mayGMinusCube, gPlusLo, gPlusHi,
      gMinusLo, gMinusHi]
  norm_num

theorem littleCubesStabilize_mayPair :
    (((littleCubesStabilize 2).app 2 mayPair).1 1).lo = ![1 / 2, 0, 0] ∧
      (((littleCubesStabilize 2).app 2 mayPair).1 1).hi = ![1, 1, 1] := by
  change mayGPlusCube.stabilize.lo = _ ∧ mayGPlusCube.stabilize.hi = _
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;> fin_cases k <;>
    simp [LittleCube.stabilize, mayGPlusCube, gPlusLo, gPlusHi, Fin.snoc]

theorem mayGPlusCubeInfty_openBox :
    mayGPlusCubeInfty.openBox =
      {x | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ ∀ i, 0 < i → x i ∈ Set.Ioo (0 : ℝ) 1} := by
  ext x
  simp only [LittleCubeInfty.openBox, Set.mem_univ_pi, Set.mem_ofPred_eq, mayGPlusCubeInfty,
    gPlusLo, gPlusHi]
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i hi ↦ by simpa [hi.ne'] using h i⟩
  · rintro ⟨h0, h⟩ i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using h0
    · simpa [hi.ne'] using h i hi

theorem littleCubeInfty_unit_value :
    LittleCubeInfty.unit.lo = 0 ∧ LittleCubeInfty.unit.hi = 1 :=
  ⟨rfl, rfl⟩

theorem mayGPlusCubeInfty_comp_lo :
    (mayGPlusCubeInfty.comp mayGMinusCubeInfty).lo 0 = 1 / 2 ∧
      (mayGMinusCubeInfty.comp mayGPlusCubeInfty).lo 0 = 1 / 4 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [LittleCubeInfty.comp, mayGPlusCubeInfty, mayGMinusCubeInfty, gPlusLo, gPlusHi,
      gMinusLo, gMinusHi]

theorem littleCubesInftyOps_two_mayPair :
    (∃ c : LittleCubesInftyOps 2, c.1 0 = mayGMinusCubeInfty ∧ c.1 1 = mayGPlusCubeInfty) ∧
      ¬ ∃ c : LittleCubesInftyOps 2,
        c.1 0 = mayGMinusCubeInfty ∧ c.1 1 = LittleCubeInfty.unit := by
  refine ⟨⟨⟨![mayGMinusCubeInfty, mayGPlusCubeInfty], pairwise_fin_two
    mayGPlusCubeInfty_separation.1 mayGPlusCubeInfty_separation.1.symm⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨c, h0, h1⟩
  have hd : Disjoint (c.1 0).openBox (c.1 1).openBox := c.2 (show (0 : Fin 2) ≠ 1 by decide)
  rw [h0, h1] at hd
  exact mayGPlusCubeInfty_separation.2 hd

end LittleCubesSanity

namespace LittleCubesSanity

open Operad

variable {n : ℕ}

/-- The map of the composite cube `c ∘ d` is the map of `c` after the map of `d`, as in May's
`γ(c; d₁, …, dₖ) = c ∘ (d₁ + ⋯ + dₖ)`. -/
theorem toFun_comp (c d : LittleCube n) : (c.comp d).toFun = c.toFun ∘ d.toFun := by
  funext t i
  simp only [LittleCube.toFun, LittleCube.comp, Function.comp_apply]
  ring

/-- Composition of little cubes is associative. -/
theorem comp_assoc (a b c : LittleCube n) : (a.comp b).comp c = a.comp (b.comp c) := by
  ext i <;> simp only [LittleCube.comp] <;> ring

/-- The map of the unit cube is the identity: May's `1 ∈ 𝒞ₙ(1)` is the identity embedding. -/
theorem toFun_unit : (LittleCube.unit : LittleCube n).toFun = id := by
  funext t i
  simp [LittleCube.toFun, LittleCube.unit]

/-- The unit cube is a left unit for the composition. -/
theorem unit_comp (c : LittleCube n) : LittleCube.unit.comp c = c := by
  ext i <;> simp [LittleCube.comp, LittleCube.unit]

/-- The unit cube is a right unit for the composition. -/
theorem comp_unit (c : LittleCube n) : c.comp LittleCube.unit = c := by
  ext i <;> simp [LittleCube.comp, LittleCube.unit]

/-- A little cube is determined by its map: `c ↦ toFun c` is injective, the corners being the
values at `0` and at `1`. -/
theorem toFun_injective : Injective (LittleCube.toFun : LittleCube n → _) := by
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  ext i
  · simpa [LittleCube.toFun] using congrFun h0 i
  · have e0 := congrFun h0 i
    have e1 := congrFun h1 i
    simp only [LittleCube.toFun, Pi.zero_apply, Pi.one_apply, mul_zero, zero_add, mul_one,
      sub_add_cancel] at e0 e1
    exact e1

/-- The unit cube is the only little cube whose map is the identity. -/
theorem eq_unit_of_toFun_eq_id (c : LittleCube n) (h : c.toFun = id) : c = LittleCube.unit :=
  toFun_injective (h.trans toFun_unit.symm)

/-- The open box of the unit cube is the open unit cube `Jⁿ = (0, 1)ⁿ`. -/
theorem openBox_unit :
    (LittleCube.unit : LittleCube n).openBox = Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 := rfl

/-- The open box of a composite cube is the image of the inner box under the outer map: the
image of `Jⁿ` under `c ∘ d`. -/
theorem openBox_comp (c d : LittleCube n) : (c.comp d).openBox = c.toFun '' d.openBox := by
  rw [← image_toFun_eq_openBox, toFun_comp, Set.image_comp, image_toFun_eq_openBox]

/-- The open box of a composite cube lies in the open box of the outer cube. -/
theorem openBox_comp_subset (c d : LittleCube n) : (c.comp d).openBox ⊆ c.openBox := by
  rw [openBox_comp, ← image_toFun_eq_openBox c]
  exact Set.image_mono fun x hx ↦ by
    rw [← image_toFun_eq_openBox d] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    refine Set.mem_univ_pi.2 fun i ↦ ?_
    have h := Set.mem_univ_pi.1 ht i
    have hw := sub_pos.2 (d.lo_lt_hi i)
    simp only [LittleCube.toFun, Set.mem_Ioo] at h ⊢
    constructor <;> nlinarith [d.zero_le_lo i, d.hi_le_one i, mul_pos hw h.1,
      mul_pos hw (sub_pos.2 h.2)]

/-- The box of a little cube is open in `ℝⁿ`. -/
theorem isOpen_openBox (c : LittleCube n) : IsOpen c.openBox :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- The corners of a little cube of positive dimension do not lie in its box: the box is the
product of the open intervals `(xᵢ, yᵢ)`, not of the closed ones. -/
theorem lo_notMem_openBox (c : LittleCube (n + 1)) : c.lo ∉ c.openBox ∧ c.hi ∉ c.openBox :=
  ⟨fun h ↦ lt_irrefl _ (Set.mem_univ_pi.1 h 0).1, fun h ↦ lt_irrefl _ (Set.mem_univ_pi.1 h 0).2⟩

/-- A little cube has positive volume, at most one: its sides `yᵢ - xᵢ` are positive and the
cube lies in the unit cube. -/
theorem volume_mem_Ioc (c : LittleCube n) : ∏ i, (c.hi i - c.lo i) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Finset.prod_pos fun i _ ↦ sub_pos.2 (c.lo_lt_hi i),
    Finset.prod_le_one (fun i _ ↦ (sub_pos.2 (c.lo_lt_hi i)).le)
      fun i _ ↦ by linarith [c.zero_le_lo i, c.hi_le_one i]⟩

/-- The map of a little cube is injective: it is an embedding. -/
theorem injective_toFun (c : LittleCube n) : Injective c.toFun := fun _ _ h ↦ funext fun i ↦
  mul_left_cancel₀ (sub_pos.2 (c.lo_lt_hi i)).ne' (add_right_cancel (congrFun h i))

/-- A little cube is determined by its map on the open unit cube `Jⁿ = (0, 1)ⁿ`, on which May's
maps are defined. -/
theorem injective_restrict_toFun :
    Injective fun c : LittleCube n ↦
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).domRestrict c.toFun :=
  LittleCube.injective_restrict_toFun

/-- The maps of the little cubes on `Jⁿ` are exactly the linear embeddings of `Jⁿ` in `Jⁿ` with
parallel axes: the maps `Jⁿ → Jⁿ` of the form `g(t)ᵢ = aᵢ tᵢ + bᵢ` with every `aᵢ > 0`. -/
theorem range_restrict_toFun :
    Set.range (fun c : LittleCube n ↦
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).domRestrict c.toFun) =
    {g : (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) → Fin n → ℝ |
      (∀ t, g t ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ∧
      ∃ a b : Fin n → ℝ, (∀ i, 0 < a i) ∧ ∀ t, g t = fun i ↦ a i * t.1 i + b i} :=
  LittleCube.range_restrict_toFun

end LittleCubesSanity

namespace LittleCubesSanity

open Function Set Metric UnorderedConfigurationSpace
open scoped Topology

/-- For finitely many points of a Hausdorff space the orbit space is Hausdorff. -/
theorem t2Space_unordered {I : Type} [Finite I] (M : Type) [TopologicalSpace M] [T2Space M] :
    T2Space (UnorderedConfigurationSpace I M) := by
  have : T2Space (TopCat.configurationSpace I M) :=
    inferInstanceAs (T2Space {f : I → M // Injective f})
  rw [t2Space_iff_of_isOpenQuotientMap ⟨mk_surjective, continuous_mk, isOpenMap_mk⟩]
  have h : {q : TopCat.configurationSpace I M × TopCat.configurationSpace I M |
      mk q.1 = mk q.2} = ⋃ σ : Equiv.Perm I, {q | permute σ q.1 = q.2} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mk_eq_mk_iff]
    exact exists_congr fun σ =>
      ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun σ =>
    isClosed_eq ((continuous_permute σ).comp continuous_fst) continuous_snd

/-- One point moves in the space itself. -/
theorem nonempty_homeomorph_one (M : Type) [TopologicalSpace M] :
    Nonempty (UnorderedConfigurationSpace (Fin 1) M ≃ₜ M) :=
  ⟨{ toFun := descend (fun w => w.1 0) fun σ w => congrArg w.1 (Subsingleton.elim _ _)
     invFun := fun x => UnorderedConfigurationSpace.mk
       (Subtype.mk (p := Injective) (fun _ => x) (injective_of_subsingleton _))
     left_inv := fun c => by
       obtain ⟨w, rfl⟩ := mk_surjective c
       exact congrArg _ (Subtype.ext (funext fun i => congrArg w.1 (Subsingleton.elim _ _)))
     right_inv := fun _ => rfl
     continuous_toFun := continuous_descend _ (continuous_entry 0)
     continuous_invFun := continuous_mk.comp (continuous_tuple fun _ => continuous_id) }⟩

/-- Near a configuration whose points lie in disjoint open sets `A i` the orbit space is the
product of the `A i`; thus `n` points of the plane form a manifold of dimension `2n`. -/
theorem nonempty_homeomorph_slots {n : ℕ} {M : Type} [TopologicalSpace M] (A : Fin n → Set M)
    (hA : Pairwise (Function.onFun Disjoint A)) (ho : ∀ i, IsOpen (A i)) :
    IsOpen (slots A) ∧ Nonempty (slots A ≃ₜ ((i : Fin n) → A i)) := by
  refine ⟨isOpen_slots ho, ⟨(slotHomeo hA ho).symm.trans
    { toFun := fun w i => ⟨w.1.1 i, w.2 i⟩
      invFun := fun x => ⟨⟨fun i => (x i : M), fun i j h => by_contra fun hne => by
        have h' : (x i : M) = x j := h
        exact Set.disjoint_left.1 (hA hne) (x i).2 (h' ▸ (x j).2)⟩, fun i => (x i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i =>
        ((continuous_entry i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (continuous_tuple fun i =>
        continuous_subtype_val.comp (continuous_apply i)) _ }⟩⟩

/-- The configurations `X_n` of `n` points of the plane form a path connected Hausdorff space,
covered by the ordered configurations. -/
theorem planeConfiguration_covered (n : ℕ) :
    PathConnectedSpace (UnorderedConfigurationSpace (Fin n) ℂ) ∧
      T2Space (UnorderedConfigurationSpace (Fin n) ℂ) ∧
      IsCoveringMap (Quot.mk _ :
        TopCat.configurationSpace (Fin n) ℂ → UnorderedConfigurationSpace (Fin n) ℂ) :=
  ⟨pathConnectedSpace_complex n, t2Space_unordered ℂ, isCoveringMap_mk⟩

/-- Two points of the plane are their sum and the square of their difference: the orbit space is
`ℂ × (ℂ ∖ 0)`. -/
theorem nonempty_homeomorph_planePair :
    Nonempty (UnorderedConfigurationSpace (Fin 2) ℂ ≃ₜ ℂ × {z : ℂ // z ≠ 0}) := by
  have hne : ∀ w : TopCat.configurationSpace (Fin 2) ℂ, (w.1 0 - w.1 1) ^ 2 ≠ 0 := fun w =>
    pow_ne_zero 2 (sub_ne_zero.2 (w.2.ne (by decide)))
  let fwd : UnorderedConfigurationSpace (Fin 2) ℂ → ℂ × {z : ℂ // z ≠ 0} :=
    descend (fun w => (w.1 0 + w.1 1, ⟨(w.1 0 - w.1 1) ^ 2, hne w⟩)) fun σ w => by
      obtain rfl | rfl : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
      · rfl
      · refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [permute] <;> ring
  let pair (s : ℂ) (r : {r : ℂ // r ≠ 0}) : TopCat.configurationSpace (Fin 2) ℂ :=
    Subtype.mk (p := Injective) ![(s + r) / 2, (s - r) / 2] fun a b h => by
      have hr := r.2
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;>
        first | exact hr (by linear_combination h / 2) | exact hr (by linear_combination -h / 2)
  let root (z : {z : ℂ // z ≠ 0}) : {r : ℂ // r ≠ 0} :=
    ⟨(z : ℂ) ^ (1 / 2 : ℂ), by simp [Complex.cpow_eq_zero_iff, z.2]⟩
  have hroot : ∀ z : {z : ℂ // z ≠ 0}, (root z : ℂ) ^ 2 = z := fun z => by
    simp [root, ← Complex.cpow_nat_mul]
  have hsame : ∀ (s : ℂ) (r r' : {r : ℂ // r ≠ 0}), (r : ℂ) ^ 2 = (r' : ℂ) ^ 2 →
      UnorderedConfigurationSpace.mk (pair s r) = UnorderedConfigurationSpace.mk (pair s r') := by
    intro s r r' h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · rw [Subtype.ext h]
    · refine mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, funext fun k => ?_⟩
      fin_cases k <;> simp [pair, h] <;> ring
  let bwd : ℂ × {z : ℂ // z ≠ 0} → UnorderedConfigurationSpace (Fin 2) ℂ := fun p =>
    UnorderedConfigurationSpace.mk (pair p.1 (root p.2))
  refine ⟨{ toFun := fwd, invFun := bwd, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro c
    obtain ⟨w, rfl⟩ := mk_surjective c
    refine (hsame _ _ ⟨w.1 0 - w.1 1, sub_ne_zero.2 (w.2.ne (by decide))⟩ ?_).trans ?_
    · rw [hroot]; rfl
    · refine congrArg _ (Subtype.ext (funext fun k => ?_))
      fin_cases k <;> simp [pair, fwd]
  · intro p
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (p.1 + root p.2) / 2 + (p.1 - root p.2) / 2 = p.1
      ring
    · show ((p.1 + root p.2) / 2 - (p.1 - root p.2) / 2) ^ 2 = (p.2 : ℂ)
      rw [← hroot p.2]; ring
  · exact continuous_descend _ (((continuous_entry 0).add (continuous_entry 1)).prodMk
      ((((continuous_entry 0).sub (continuous_entry 1)).pow 2).subtype_mk _))
  · refine continuous_iff_continuousAt.2 fun p => ?_
    let z0 := p.2
    let rot : ℂ × {z : ℂ // z ≠ 0} → {r : ℂ // r ≠ 0} := fun q =>
      ⟨(root z0 : ℂ) * ((q.2 : ℂ) / z0) ^ (1 / 2 : ℂ),
        mul_ne_zero (root z0).2 (by simp [Complex.cpow_eq_zero_iff, q.2.2, z0.2])⟩
    have hrot : ContinuousAt (fun q => (rot q : ℂ)) p := by
      refine continuousAt_const.mul ?_
      refine ContinuousAt.comp' (f := fun q : ℂ × {z : ℂ // z ≠ 0} => (q.2 : ℂ) / z0)
        (g := fun z : ℂ => z ^ (1 / 2 : ℂ)) (continuousAt_cpow_const ?_) ?_
      · rw [div_self z0.2]; exact Complex.one_mem_slitPlane
      · exact ((continuous_subtype_val.comp continuous_snd).div_const _).continuousAt
    have heq : bwd = fun q => UnorderedConfigurationSpace.mk (pair q.1 (rot q)) := funext fun q => by
      refine hsame _ _ _ ?_
      simp only [rot]
      rw [hroot, mul_pow, hroot, ← Complex.cpow_nat_mul]
      norm_num
      field_simp [z0.2]
    rw [heq]
    refine continuous_mk.continuousAt.comp
      ((Topology.IsEmbedding.subtypeVal (p := Injective)).isInducing.continuousAt_iff.2 ?_)
    refine continuousAt_pi.2 fun k => ?_
    fin_cases k
    · exact (continuousAt_fst.add hrot).div_const 2
    · exact (continuousAt_fst.sub hrot).div_const 2

/-- The pairs of `D ∖ P` of the homological representation are the configurations of two points
of `D ∖ P`. -/
theorem nonempty_homeomorph_puncturedDiscPair (P : Finset (ball (0 : ℂ) 1)) :
    Nonempty (UnorderedConfigurationSpace (Fin 2)
      {z : closedBall (0 : ℂ) 1 // (z : ℂ) ∉ Braid.punctures P} ≃ₜ Braid.PairConfig P) := by
  let out : UnorderedConfigurationSpace (Fin 2)
      {z : closedBall (0 : ℂ) 1 // (z : ℂ) ∉ Braid.punctures P} → Braid.PairConfig P :=
    descend (fun t => Quotient.mk _ ⟨((t.1 0).1, (t.1 1).1), (t.1 0).2, (t.1 1).2,
        fun h => absurd (t.2 (Subtype.ext h)) (by decide)⟩) fun σ t => by
      apply Quotient.sound
      have h : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by revert σ; decide
      rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl (by simp [permute, h0, h1])
      · exact Or.inr (by simp [permute, h0, h1])
  let tup (w : Braid.orderedConfig P) : TopCat.configurationSpace (Fin 2)
      {z : closedBall (0 : ℂ) 1 // (z : ℂ) ∉ Braid.punctures P} :=
    Subtype.mk (p := Injective) ![⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2.1⟩] fun i j h => by
      have hne : w.1.1 ≠ w.1.2 := w.2.2.2
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val h) hne
      · exact absurd (congrArg Subtype.val h).symm hne
      · rfl
  refine ⟨{ toFun := out
            invFun := Quotient.lift (fun w => UnorderedConfigurationSpace.mk (tup w)) ?_
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · rintro a b (h | h)
    · rw [Subtype.ext h]
    · refine mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, funext fun i => ?_⟩
      fin_cases i <;> simp [tup, h]
  · intro c
    obtain ⟨t, rfl⟩ := mk_surjective c
    exact congrArg _ (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
  · intro x
    induction x using Quotient.inductionOn with
    | _ w => rfl
  · exact continuous_descend _ (continuous_quotient_mk'.comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp (continuous_entry 0)).prodMk
        (continuous_subtype_val.comp (continuous_entry 1))) _))
  · exact Continuous.quotient_lift (continuous_mk.comp (continuous_tuple fun i => by
      fin_cases i
      · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
      · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _)) _

/-- In a linearly ordered space a configuration of `k` points is one increasing tuple: the orbit
space is the space of these tuples. -/
theorem nonempty_homeomorph_increasing (k : ℕ) (M : Type) [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] :
    Nonempty (UnorderedConfigurationSpace (Fin k) M ≃ₜ {x : Fin k → M // StrictMono x}) := by
  let incl : {x : Fin k → M // StrictMono x} → TopCat.configurationSpace (Fin k) M := fun x =>
    ⟨x.1, x.2.injective⟩
  have hval : ∀ i, Continuous fun w : TopCat.configurationSpace (Fin k) M => (w.1 i : M) :=
    continuous_entry
  have hincl : Continuous incl :=
    continuous_tuple fun i => (continuous_apply i).comp continuous_subtype_val
  have hopen : IsOpenMap incl := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    have : incl '' (Subtype.val ⁻¹' V) =
        {w | w.1 ∈ V} ∩ ⋂ a : Fin k, ⋂ b : Fin k, ⋂ _ : a < b, {w | w.1 a < w.1 b} := by
      ext w
      simp only [mem_image, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, fun a b h => x.2 h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨w.1, fun a b h => h2 a b h⟩, h1, rfl⟩
    rw [this]
    exact (hV.preimage (continuous_pi hval)).inter (isOpen_iInter_of_finite fun a =>
      isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (hval a) (hval b))
  refine ⟨((Equiv.ofBijective (fun x => UnorderedConfigurationSpace.mk (incl x)) ⟨?_, ?_⟩)
    |>.toHomeomorphOfContinuousOpen (continuous_mk.comp hincl)
      (isOpenMap_mk.comp hopen)).symm⟩
  · intro x y h
    obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 h
    refine Subtype.ext ((x.2.range_inj y.2).1 ?_)
    exact (σ.surjective.range_comp x.1).symm.trans (congrArg Set.range hσ).symm
  · intro c
    obtain ⟨w, rfl⟩ := mk_surjective c
    exact ⟨⟨w.1 ∘ Tuple.sort w.1, (Tuple.monotone_sort w.1).strictMono_of_injective
      (w.2.comp (Equiv.injective _))⟩, mk_permute (Tuple.sort w.1) w⟩

/-- The configurations of `k` points of an interval form the open simplex of dimension `k`. -/
theorem nonempty_homeomorph_openSimplex (k : ℕ) :
    Nonempty (UnorderedConfigurationSpace (Fin k) (Set.Ioo (0 : ℝ) 1) ≃ₜ
      {x : Fin k → ℝ // StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}) := by
  obtain ⟨e⟩ := nonempty_homeomorph_increasing k (Set.Ioo (0 : ℝ) 1)
  exact ⟨e.trans
    { toFun := fun x => ⟨fun i => (x.1 i : ℝ), fun a b h => x.2 h, fun i => (x.1 i).2⟩
      invFun := fun x => ⟨fun i => ⟨x.1 i, x.2.2 i⟩, fun a b h => x.2.1 h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _).subtype_mk _ }⟩

/-- Only bijections reindex: infinitely many naturals form more than one configuration. -/
theorem nontrivial_unordered_nat : Nontrivial (UnorderedConfigurationSpace ℕ ℕ) := by
  refine ⟨UnorderedConfigurationSpace.mk (Subtype.mk (p := Injective) id fun _ _ e => e),
    UnorderedConfigurationSpace.mk (Subtype.mk (p := Injective) Nat.succ Nat.succ_injective),
    fun h => ?_⟩
  obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 h
  obtain ⟨n, hn⟩ := τ.surjective 0
  exact Nat.succ_ne_zero n ((congrFun hτ n).trans hn)

/-- With infinitely many points, that all of them be positive is not an open condition: the
tuples carry the product topology. -/
theorem not_isOpen_forall_pos :
    ¬ IsOpen {c : UnorderedConfigurationSpace ℕ ℝ |
      ∃ w : TopCat.configurationSpace ℕ ℝ, Quot.mk _ w = c ∧ ∀ i, (0 : ℝ) < w.1 i} := by
  intro h
  let f : TopCat.configurationSpace ℕ ℝ :=
    Subtype.mk (p := Injective) (fun i : ℕ => (i : ℝ) + 1) fun a b e => by simpa using e
  let g (k : ℕ) : TopCat.configurationSpace ℕ ℝ :=
    Subtype.mk (p := Injective) (Function.update (fun i : ℕ => (i : ℝ) + 1) k (-1)) fun a b e => by
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      by_cases hak : a = k <;> by_cases hbk : b = k <;> simp [hak, hbk] at e ⊢ <;>
        first | exact e | linarith
  have hlim : Filter.Tendsto g Filter.atTop (𝓝 f) := by
    refine (Topology.IsEmbedding.subtypeVal (p := Injective)).isInducing.tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun i => ?_)
    refine tendsto_nhds_of_eventually_eq ((Filter.eventually_gt_atTop i).mono fun k hk => ?_)
    simp [g, f, hk.ne]
  have hopen := h.preimage (continuous_mk (ι := ℕ) (M := ℝ))
  obtain ⟨k, w, hw, hpos⟩ := (hlim.eventually_mem
    (hopen.mem_nhds ⟨f, rfl, fun i => by positivity⟩)).exists
  obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 hw
  have h1 := hpos (σ k)
  have hk : (g k).1 k = w.1 (σ k) := congrFun hσ k
  simp [g] at hk
  linarith

end LittleCubesSanity

end
