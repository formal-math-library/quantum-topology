import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Path

/-!
# The group of geometric braids in `ℂ × [0, 1]`

A geometric braid on `n` strands is a subset of `ℂ × [0, 1]` made of `n` strands that meet every
slice once, are disjoint, and join the points `1, …, n` of the bottom and of the top. Braids are
taken up to continuous deformation through such braids; stacking makes the classes a group.

## Main definitions

* `Braid.PlaneBraid n`: the geometric braids.
* `Braid.PlaneBraid.Homotopic`, `Braid.PlaneBraid.stack`: deformation and stacking.
* `Braid.PlaneBraidGroup n`: the group of the classes.
-/

open Function Set unitInterval

noncomputable section

namespace Braid

variable {n : ℕ}

/-- The end points `1, …, n` in a slice. -/
def braidEnds (n : ℕ) : Set ℂ := Set.range fun k : Fin n => ((k : ℕ) : ℂ) + 1

/-- The maps `f i` are the strands of a geometric braid: at every time they are at distinct
points, and at both ends they fill the points `1, …, n`.

See more: egno-tensor-categories p.214
Convention: strands are only continuous; the end points are 1, …, n on the real line; only the sets of ends are fixed, the numbering of the strands being arbitrary, since a braid is their union and renumbering leaves it unchanged. -/
structure IsStrandFamily (f : Fin n → I → ℂ) : Prop where
  continuous : ∀ i, Continuous (f i)
  injective : ∀ t, Injective fun i => f i t
  range_zero : Set.range (fun i => f i 0) = braidEnds n
  range_one : Set.range (fun i => f i 1) = braidEnds n

/-- The subset of `ℂ × [0, 1]` swept out by strands. -/
def strandGraph (f : Fin n → I → ℂ) : Set (ℂ × I) := {p | ∃ i, f i p.2 = p.1}

/-- A geometric braid on `n` strands: a subset of `ℂ × [0, 1]` that is the union of `n` disjoint
arcs, each the graph over `[0, 1]` of a continuous function, whose bottom and top ends are the
points `1, …, n`.

See more: egno-tensor-categories p.214
Convention: strands are only continuous and lie in the product of ℂ and the closed unit interval, with no box around them; the end points are 1, …, n on the real line. -/
structure PlaneBraid (n : ℕ) where
  /-- The underlying subset of `ℂ × [0, 1]`. -/
  carrier : Set (ℂ × I)
  exists_strands : ∃ f : Fin n → I → ℂ, IsStrandFamily f ∧ strandGraph f = carrier

namespace PlaneBraid

@[ext]
theorem ext {β γ : PlaneBraid n} (h : β.carrier = γ.carrier) : β = γ := by
  cases β; cases γ; cases h; rfl

/-- The braid with given strands. -/
def ofStrands {f : Fin n → I → ℂ} (h : IsStrandFamily f) : PlaneBraid n :=
  ⟨strandGraph f, f, h, rfl⟩

theorem exists_eq_ofStrands (β : PlaneBraid n) :
    ∃ (f : Fin n → I → ℂ) (h : IsStrandFamily f), β = ofStrands h :=
  let ⟨f, h, e⟩ := β.exists_strands
  ⟨f, h, ext e.symm⟩

/-- Two braids are homotopic if one can be deformed continuously into the other through
geometric braids.

See more: egno-tensor-categories p.214
Convention: the deformation is continuous and keeps every stage a braid; no ambient isotopy is asked for. -/
def Homotopic (β γ : PlaneBraid n) : Prop :=
  ∃ g : Fin n → I × I → ℂ, (∀ i, Continuous (g i)) ∧
    (∀ s, IsStrandFamily fun i t => g i (s, t)) ∧
    strandGraph (fun i t => g i (0, t)) = β.carrier ∧
    strandGraph (fun i t => g i (1, t)) = γ.carrier

/-- The strands of a braid are determined up to their numbering. -/
theorem exists_perm_of_strandGraph_eq {f g : Fin n → I → ℂ} (hf : IsStrandFamily f)
    (hg : IsStrandFamily g) (h : strandGraph f = strandGraph g) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, f i = g (e i) := by
  have key : ∀ i, ∃ j, f i = g j := by
    intro i
    obtain ⟨j, hj⟩ : (f i 0, (0 : I)) ∈ strandGraph g := h ▸ ⟨i, rfl⟩
    refine ⟨j, ?_⟩
    have hc : IsClopen {t | f i t = g j t} := by
      refine ⟨isClosed_eq (hf.continuous i) (hg.continuous j), ?_⟩
      have : {t | f i t = g j t} = (⋃ l : {l : Fin n // l ≠ j}, {t | f i t = g l t})ᶜ := by
        ext t
        simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, Subtype.forall]
        refine ⟨fun e l hl e' => hl (hg.injective t (e'.symm.trans e)), fun e => ?_⟩
        obtain ⟨l, hl⟩ : (f i t, t) ∈ strandGraph g := h ▸ ⟨i, rfl⟩
        by_cases hlj : l = j
        · exact (hlj ▸ hl).symm
        · exact absurd hl.symm (e l hlj)
      rw [this]
      exact (isClosed_iUnion_of_finite fun l =>
        isClosed_eq (hf.continuous i) (hg.continuous _)).isOpen_compl
    exact funext fun t => Set.eq_univ_iff_forall.1 (hc.eq_univ ⟨0, hj.symm⟩) t
  choose e he using key
  have hinj : Injective e := fun a b hab =>
    hf.injective 0 (show f a 0 = f b 0 by rw [he a, he b, hab])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), he⟩

theorem Homotopic.refl (β : PlaneBraid n) : Homotopic β β := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  exact ⟨fun i p => f i p.2, fun i => (hf.continuous i).comp continuous_snd, fun _ => hf,
    rfl, rfl⟩

theorem Homotopic.symm {β γ : PlaneBraid n} : Homotopic β γ → Homotopic γ β :=
  fun ⟨g, hc, hg, h0, h1⟩ => ⟨fun i (p : I × I) => g i (σ p.1, p.2),
    fun i => (hc i).comp (by fun_prop : Continuous fun p : I × I => (σ p.1, p.2)), fun s => hg (σ s),
    by simp only [symm_zero]; exact h1, by simp only [symm_one]; exact h0⟩

theorem Homotopic.trans {β γ δ : PlaneBraid n} :
    Homotopic β γ → Homotopic γ δ → Homotopic β δ := by
  rintro ⟨g, hc, hg, h0, h1⟩ ⟨k, kc, hk, k0, k1⟩
  obtain ⟨e, he⟩ := exists_perm_of_strandGraph_eq (hg 1) (hk 0) (h1.trans k0.symm)
  let P : ∀ (i : Fin n) (t : I), Path (g i (0, t)) (g i (1, t)) := fun i t =>
    { toFun := fun s => g i (s, t)
      continuous_toFun := (hc i).comp (by fun_prop)
      source' := rfl
      target' := rfl }
  let Q : ∀ (i : Fin n) (t : I), Path (g i (1, t)) (k (e i) (1, t)) := fun i t =>
    { toFun := fun s => k (e i) (s, t)
      continuous_toFun := (kc _).comp (by fun_prop)
      source' := (congrFun (he i) t).symm
      target' := rfl }
  refine ⟨fun i p => (P i p.2).trans (Q i p.2) p.1, fun i => ?_, fun s => ?_, ?_, ?_⟩
  · exact (Path.trans_continuous_family (P i) ((hc i).comp continuous_swap) (Q i)
      ((kc _).comp continuous_swap)).comp continuous_swap
  · simp only [Path.trans_apply]
    split_ifs with hs
    · exact hg _
    · have hs' := hk ⟨2 * (s : ℝ) - 1, two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 hs).le, s.2.2⟩⟩
      exact ⟨fun i => hs'.continuous _, fun t => (hs'.injective t).comp e.injective,
        (e.surjective.range_comp fun i => k i (_, 0)).trans hs'.range_zero,
        (e.surjective.range_comp fun i => k i (_, 1)).trans hs'.range_one⟩
  · simpa only [Path.source] using h0
  · simp only [Path.target]
    rw [← k1]
    ext p
    exact e.exists_congr_left.trans (exists_congr fun i => by simp)

/-- Deformation is an equivalence relation. -/
instance setoid (n : ℕ) : Setoid (PlaneBraid n) :=
  ⟨Homotopic, Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

theorem homotopic_reparam {F : Fin n → I → ℂ} {a b : I → I} (hF : ∀ i, Continuous (F i))
    (hinj : ∀ t, Injective fun i => F i t) (ha : Continuous a) (hb : Continuous b)
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) (hA : IsStrandFamily fun i t => F i (a t))
    (hB : IsStrandFamily fun i t => F i (b t)) : Homotopic (ofStrands hA) (ofStrands hB) := by
  let φ : I × I → I := fun p => ⟨(1 - (p.1 : ℝ)) * a p.2 + p.1 * b p.2,
    (convex_Icc (0 : ℝ) 1) (a p.2).2 (b p.2).2 (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)⟩
  have hφ : Continuous φ := by fun_prop
  have e0 : ∀ t, φ (0, t) = a t := fun t => Subtype.ext (by simp [φ])
  have e1 : ∀ t, φ (1, t) = b t := fun t => Subtype.ext (by simp [φ])
  have eL : ∀ s, φ (s, 0) = a 0 := fun s => Subtype.ext (by simp [φ, h₀]; ring)
  have eR : ∀ s, φ (s, 1) = a 1 := fun s => Subtype.ext (by simp [φ, h₁]; ring)
  refine ⟨fun i p => F i (φ p), fun i => (hF i).comp hφ, fun s => ⟨fun i => ?_,
    fun t => hinj _, ?_, ?_⟩, ?_, ?_⟩
  · exact (hF i).comp (hφ.comp (by fun_prop))
  · simp only [eL]; exact hA.range_zero
  · simp only [eR]; exact hA.range_one
  · simp only [e0]; rfl
  · simp only [e1]; rfl

theorem isStrandFamily_const :
    IsStrandFamily fun (k : Fin n) (_ : I) => ((k : ℕ) : ℂ) + 1 :=
  ⟨fun _ => continuous_const,
    fun _ _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) (add_right_cancel h)), rfl, rfl⟩

/-- The trivial braid: the straight segments over `1, …, n`.

See more: egno-tensor-categories p.214 -/
def straight (n : ℕ) : PlaneBraid n :=
  ofStrands (f := fun (k : Fin n) (_ : I) => ((k : ℕ) : ℂ) + 1) isStrandFamily_const

theorem isStrandFamily_symm {f : Fin n → I → ℂ} (h : IsStrandFamily f) :
    IsStrandFamily fun i t => f i (σ t) :=
  ⟨fun i => (h.continuous i).comp continuous_symm, fun t => h.injective _,
    by simp only [symm_zero]; exact h.range_one, by simp only [symm_one]; exact h.range_zero⟩

/-- The braid turned upside down. -/
def reverse (β : PlaneBraid n) : PlaneBraid n where
  carrier := {p | (p.1, σ p.2) ∈ β.carrier}
  exists_strands := by
    obtain ⟨f, h, e⟩ := β.exists_strands
    exact ⟨_, isStrandFamily_symm h, by rw [← e]; rfl⟩

theorem Homotopic.reverse {β γ : PlaneBraid n} :
    Homotopic β γ → Homotopic β.reverse γ.reverse :=
  fun ⟨g, hc, hg, h0, h1⟩ => ⟨fun i (p : I × I) => g i (p.1, σ p.2),
    fun i => (hc i).comp (by fun_prop : Continuous fun p : I × I => (p.1, σ p.2)), fun s => isStrandFamily_symm (hg s),
    by show _ = {p : ℂ × I | (p.1, σ p.2) ∈ β.carrier}; rw [← h0]; rfl,
    by show _ = {p : ℂ × I | (p.1, σ p.2) ∈ γ.carrier}; rw [← h1]; rfl⟩

/-- The renumbering of the strands of `g` that continues those of `f`. -/
theorem exists_perm_trans {f g : Fin n → I → ℂ} (hf : IsStrandFamily f) (hg : IsStrandFamily g) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, f i 1 = g (e i) 0 := by
  have key : ∀ i, ∃ j, f i 1 = g j 0 := fun i => by
    obtain ⟨j, hj⟩ : f i 1 ∈ Set.range fun j => g j 0 :=
      (hg.range_zero.trans hf.range_one.symm) ▸ ⟨i, rfl⟩
    exact ⟨j, hj.symm⟩
  choose e he using key
  have hinj : Injective e := fun a b hab =>
    hf.injective 1 (show f a 1 = f b 1 by rw [he a, he b, hab])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), he⟩

/-- The strands `f` followed by those of `g`. -/
def joinStrands {f g : Fin n → I → ℂ} (hf : IsStrandFamily f) (hg : IsStrandFamily g)
    (e : Equiv.Perm (Fin n)) (he : ∀ i, f i 1 = g (e i) 0) (i : Fin n) :
    Path (f i 0) (g (e i) 1) :=
  Path.trans ⟨⟨f i, hf.continuous i⟩, rfl, rfl⟩ ⟨⟨g (e i), hg.continuous _⟩, (he i).symm, rfl⟩

theorem isStrandFamily_join {f g : Fin n → I → ℂ} (hf : IsStrandFamily f) (hg : IsStrandFamily g)
    (e : Equiv.Perm (Fin n)) (he : ∀ i, f i 1 = g (e i) 0) :
    IsStrandFamily fun i => ⇑(joinStrands hf hg e he i) :=
  ⟨fun i => (joinStrands hf hg e he i).continuous, fun t a b h => by
      simp only [joinStrands, Path.trans_apply] at h
      split_ifs at h with ht
      · exact hf.injective _ h
      · exact e.injective (hg.injective _ h),
    by simp only [Path.source]; exact hf.range_zero,
    by simp only [Path.target]; exact (e.surjective.range_comp fun i => g i 1).trans hg.range_one⟩

/-- The doubled lower half of a time. -/
def firstHalf : I → I := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))

/-- The doubled upper half of a time. -/
def secondHalf : I → I := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)

theorem strandGraph_join {f g : Fin n → I → ℂ} (hf : IsStrandFamily f) (hg : IsStrandFamily g)
    (e : Equiv.Perm (Fin n)) (he : ∀ i, f i 1 = g (e i) 0) :
    strandGraph (fun i => ⇑(joinStrands hf hg e he i)) =
      {p | if (p.2 : ℝ) ≤ 1 / 2 then (p.1, firstHalf p.2) ∈ strandGraph f
        else (p.1, secondHalf p.2) ∈ strandGraph g} := by
  ext ⟨z, t⟩
  simp only [strandGraph, Set.mem_ofPred_eq, joinStrands, Path.trans_apply, firstHalf, secondHalf]
  split_ifs with ht
  · refine exists_congr fun i => ?_
    rw [Set.projIcc_of_mem _ ((mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩)]
    rfl
  · rw [Set.projIcc_of_mem _ (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩)]
    exact e.exists_congr_left.trans (exists_congr fun i => by simp)

/-- Stacking: the first braid squeezed into `ℂ × [0, 1/2]`, the second into `ℂ × [1/2, 1]`.

See more: egno-tensor-categories p.214
Convention: the first factor occupies the first half of the unit interval of time. -/
def stack (β γ : PlaneBraid n) : PlaneBraid n where
  carrier := {p | if (p.2 : ℝ) ≤ 1 / 2 then (p.1, firstHalf p.2) ∈ β.carrier
    else (p.1, secondHalf p.2) ∈ γ.carrier}
  exists_strands := by
    obtain ⟨f, hf, ef⟩ := β.exists_strands
    obtain ⟨g, hg, eg⟩ := γ.exists_strands
    obtain ⟨e, he⟩ := exists_perm_trans hf hg
    exact ⟨_, isStrandFamily_join hf hg e he, by rw [strandGraph_join, ef, eg]⟩

theorem stack_ofStrands {f g : Fin n → I → ℂ} (hf : IsStrandFamily f) (hg : IsStrandFamily g)
    (e : Equiv.Perm (Fin n)) (he : ∀ i, f i 1 = g (e i) 0) :
    stack (ofStrands hf) (ofStrands hg) = ofStrands (isStrandFamily_join hf hg e he) :=
  ext (strandGraph_join hf hg e he).symm

theorem Homotopic.stack {β β' γ γ' : PlaneBraid n} :
    Homotopic β β' → Homotopic γ γ' → Homotopic (β.stack γ) (β'.stack γ') := by
  rintro ⟨g, hc, hg, h0, h1⟩ ⟨k, kc, hk, k0, k1⟩
  obtain ⟨e, he⟩ := exists_perm_trans (hg 0) (hk 0)
  -- the meeting points of two stages stay fixed, so one renumbering serves all stages
  have hconst : ∀ (u : Fin n → I → ℂ), (∀ i, Continuous (u i)) →
      (∀ s, Set.range (fun i => u i s) = braidEnds n) → ∀ i s, u i s = u i 0 := by
    intro u hu hr i s
    refine (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds n)
      (Set.finite_range _).isDiscrete (hu i).continuousOn (fun x _ => ?_) (mem_univ _) (mem_univ _)
    exact hr x ▸ ⟨i, rfl⟩
  have he' : ∀ s i, g i (s, 1) = k (e i) (s, 0) := fun s i => by
    rw [hconst (fun i s => g i (s, 1)) (fun i => (hc i).comp (by fun_prop))
        (fun s => (hg s).range_one) i s,
      hconst (fun i s => k i (s, 0)) (fun i => (kc i).comp (by fun_prop))
        (fun s => (hk s).range_zero) (e i) s]
    exact he i
  refine ⟨fun i p => joinStrands (hg p.1) (hk p.1) e (he' p.1) i p.2, fun i => ?_,
    fun s => isStrandFamily_join (hg s) (hk s) e (he' s), ?_, ?_⟩
  · exact Path.trans_continuous_family
      (fun s : I => (⟨⟨fun t => g i (s, t), (hg s).continuous i⟩, rfl, rfl⟩ :
        Path (g i (s, 0)) (g i (s, 1)))) (hc i)
      (fun s : I => (⟨⟨fun t => k (e i) (s, t), (hk s).continuous _⟩, (he' s i).symm, rfl⟩ :
        Path (g i (s, 1)) (k (e i) (s, 1)))) (kc _)
  · refine (strandGraph_join (hg 0) (hk 0) e (he' 0)).trans ?_
    rw [h0, k0]; rfl
  · refine (strandGraph_join (hg 1) (hk 1) e (he' 1)).trans ?_
    rw [h1, k1]; rfl

theorem homotopic_assoc (β γ δ : PlaneBraid n) :
    Homotopic ((β.stack γ).stack δ) (β.stack (γ.stack δ)) := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  obtain ⟨g, hg, rfl⟩ := γ.exists_eq_ofStrands
  obtain ⟨h, hh, rfl⟩ := δ.exists_eq_ofStrands
  obtain ⟨a, ha⟩ := exists_perm_trans hf hg
  obtain ⟨b, hb⟩ := exists_perm_trans hg hh
  let p : ∀ i, Path (f i 0) (f i 1) := fun i => ⟨⟨f i, hf.continuous i⟩, rfl, rfl⟩
  let q : ∀ i, Path (f i 1) (g (a i) 1) := fun i =>
    ⟨⟨g (a i), hg.continuous _⟩, (ha i).symm, rfl⟩
  let r : ∀ i, Path (g (a i) 1) (h (b (a i)) 1) := fun i =>
    ⟨⟨h (b (a i)), hh.continuous _⟩, (hb _).symm, rfl⟩
  have hfg := isStrandFamily_join hf hg a ha
  have hgh := isStrandFamily_join hg hh b hb
  have he₁ : ∀ i, joinStrands hf hg a ha i 1 = h ((a.trans b) i) 0 := fun i => by
    rw [Path.target]; exact hb _
  have he₂ : ∀ i, f i 1 = joinStrands hg hh b hb (a i) 0 := fun i => by
    rw [Path.source]; exact ha i
  rw [stack_ofStrands hf hg a ha, stack_ofStrands hfg hh (a.trans b) he₁,
    stack_ofStrands hg hh b hb, stack_ofStrands hf hgh a he₂]
  have hL : ∀ i, ⇑(joinStrands hfg hh (a.trans b) he₁ i) = fun t =>
      (p i).trans ((q i).trans (r i)) ⟨Path.Homotopy.transAssocReparamAux t,
        Path.Homotopy.transAssocReparamAux_mem_I t⟩ := fun i =>
    congrArg DFunLike.coe (Path.Homotopy.trans_assoc_reparam (p i) (q i) (r i))
  have hR : ∀ i, ⇑(joinStrands hf hgh a he₂ i) = fun t =>
      (p i).trans ((q i).trans (r i)) (id t) := fun i => rfl
  have hA := isStrandFamily_join hfg hh (a.trans b) he₁
  have hB := isStrandFamily_join hf hgh a he₂
  simp only [hL] at hA
  simp only [hR] at hB
  have key := homotopic_reparam (F := fun i => ⇑((p i).trans ((q i).trans (r i))))
    (fun i => ((p i).trans ((q i).trans (r i))).continuous)
    (fun t => by
      have := (isStrandFamily_join hf hgh a he₂).injective t
      simpa only [hR, id] using this)
    (by fun_prop) continuous_id
    (by simp [Path.Homotopy.transAssocReparamAux_zero]) (by
      simp [Path.Homotopy.transAssocReparamAux_one]) hA hB
  convert key using 2 <;> simp only [hL, hR]

theorem homotopic_straight_stack (β : PlaneBraid n) : Homotopic ((straight n).stack β) β := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  obtain ⟨e, he⟩ := exists_perm_trans isStrandFamily_const hf
  rw [straight, stack_ofStrands _ hf e he]
  have hL : ∀ i, ⇑(joinStrands isStrandFamily_const hf e he i) = fun t => f (e i) (secondHalf t) :=
    fun i => funext fun t => by
      simp only [joinStrands, Path.trans_apply, secondHalf]
      split_ifs with ht
      · rw [Set.projIcc_of_le_left _ (by linarith)]; exact he i
      · rw [Set.projIcc_of_mem _ (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩)]; rfl
  have hA := isStrandFamily_join isStrandFamily_const hf e he
  simp only [hL] at hA
  have hB : IsStrandFamily fun i t => f (e i) (id t) :=
    ⟨fun i => hf.continuous _, fun t => (hf.injective t).comp e.injective,
      (e.surjective.range_comp fun i => f i 0).trans hf.range_zero,
      (e.surjective.range_comp fun i => f i 1).trans hf.range_one⟩
  have key := homotopic_reparam (F := fun i => f (e i)) (fun i => hf.continuous _)
    (fun t => (hf.injective t).comp e.injective) (by unfold secondHalf; fun_prop) continuous_id
    (by simp [secondHalf]) (by norm_num [secondHalf]) hA hB
  convert key using 1
  · exact ext (by simp only [ofStrands, hL])
  · exact ext (by
      ext p
      exact e.exists_congr_left.trans (exists_congr fun i => by simp) |>.symm)

theorem homotopic_stack_straight (β : PlaneBraid n) : Homotopic (β.stack (straight n)) β := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  obtain ⟨e, he⟩ := exists_perm_trans hf isStrandFamily_const
  rw [straight, stack_ofStrands hf _ e he]
  have hL : ∀ i, ⇑(joinStrands hf isStrandFamily_const e he i) = fun t => f i (firstHalf t) :=
    fun i => funext fun t => by
      simp only [joinStrands, Path.trans_apply, firstHalf]
      split_ifs with ht
      · rw [Set.projIcc_of_mem _ ((mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩)]; rfl
      · rw [Set.projIcc_of_right_le _ (by linarith)]; exact (he i).symm
  have hA := isStrandFamily_join hf isStrandFamily_const e he
  simp only [hL] at hA
  have key := homotopic_reparam (F := f) (b := id) hf.continuous hf.injective
    (by unfold firstHalf; fun_prop) continuous_id (by simp [firstHalf]) (by norm_num [firstHalf])
    hA hf
  convert key using 1
  exact ext (by simp only [ofStrands, hL])

theorem homotopic_reverse_stack (β : PlaneBraid n) :
    Homotopic (β.reverse.stack β) (straight n) := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  have he : ∀ i, (fun i t => f i (σ t)) i 1 = f (Equiv.refl _ i) 0 := fun i => by simp
  rw [show (ofStrands hf).reverse = ofStrands (isStrandFamily_symm hf) from ext rfl,
    stack_ofStrands _ hf _ he]
  let φ : I → I := fun t => if (t : ℝ) ≤ 1 / 2 then σ (firstHalf t) else secondHalf t
  have hL : ∀ i, ⇑(joinStrands (isStrandFamily_symm hf) hf (Equiv.refl _) he i) =
      fun t => f i (φ t) := fun i => funext fun t => by
    simp only [joinStrands, Path.trans_apply, φ, firstHalf, secondHalf]
    split_ifs with ht
    · rw [Set.projIcc_of_mem _ ((mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩)]; rfl
    · rw [Set.projIcc_of_mem _ (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩)]; rfl
  have hφ : Continuous φ := by
    refine Continuous.if_le (by unfold firstHalf; fun_prop) (by unfold secondHalf; fun_prop)
      continuous_subtype_val continuous_const fun t ht => ?_
    simp [firstHalf, secondHalf, ht]
  have hA := isStrandFamily_join (isStrandFamily_symm hf) hf (Equiv.refl _) he
  simp only [hL] at hA
  have hB : IsStrandFamily fun i (_ : I) => f i 1 :=
    ⟨fun _ => continuous_const, fun _ => hf.injective 1, hf.range_one, hf.range_one⟩
  have key := homotopic_reparam (F := f) (b := fun _ => 1) hf.continuous hf.injective hφ
    continuous_const (by norm_num [φ, firstHalf]) (by norm_num [φ, secondHalf]) hA hB
  convert key using 1
  · exact ext (by simp only [ofStrands, hL])
  · exact ext (Set.ext fun p => by
      show (∃ k : Fin n, ((k : ℕ) : ℂ) + 1 = p.1) ↔ ∃ i, f i 1 = p.1
      exact (Set.ext_iff.1 hf.range_one p.1).symm)

/-- The classes of geometric braids on `n` strands under deformation. -/
def Class (n : ℕ) : Type := Quotient (setoid n)

end PlaneBraid

namespace PlaneBraidGroup

open PlaneBraid

instance : Mul (PlaneBraid.Class n) :=
  ⟨Quotient.map₂ stack fun _ _ h _ _ h' => Homotopic.stack h h'⟩

instance : One (PlaneBraid.Class n) := ⟨Quotient.mk _ (straight n)⟩

instance : Inv (PlaneBraid.Class n) := ⟨Quotient.map reverse fun _ _ h => Homotopic.reverse h⟩

/-- The group law of the braid group of geometric braids: classes are multiplied by stacking,
the straight braid is the unit, and turning upside down gives inverses.

See more: egno-tensor-categories p.214
Convention: in a product the left factor occupies the first half of the unit interval of time. -/
instance group : Group (PlaneBraid.Class n) where
  mul_assoc := by rintro ⟨β⟩ ⟨γ⟩ ⟨δ⟩; exact Quotient.sound (homotopic_assoc β γ δ)
  one_mul := by rintro ⟨β⟩; exact Quotient.sound (homotopic_straight_stack β)
  mul_one := by rintro ⟨β⟩; exact Quotient.sound (homotopic_stack_straight β)
  inv_mul_cancel := by rintro ⟨β⟩; exact Quotient.sound (homotopic_reverse_stack β)

end PlaneBraidGroup

/-- The braid group `B_n` of geometric braids: the group of the classes of geometric braids on
`n` strands under deformation, multiplied by stacking (`Braid.PlaneBraidGroup.group`).

See more: egno-tensor-categories p.214
Convention: in a product the left factor occupies the first half of the unit interval of time. -/
abbrev PlaneBraidGroup (n : ℕ) : Type := GrpCat.of (PlaneBraid.Class n)

namespace PlaneBraidGroup

open PlaneBraid

/-- The class of a geometric braid.

See more: egno-tensor-categories p.214 -/
def mk (β : PlaneBraid n) : PlaneBraidGroup n := Quotient.mk (PlaneBraid.setoid n) β

theorem mk_mul_mk (β γ : PlaneBraid n) : mk β * mk γ = mk (β.stack γ) := rfl

theorem mk_eq_mk_iff {β γ : PlaneBraid n} : mk β = mk γ ↔ β.Homotopic γ := Quotient.eq''

end PlaneBraidGroup

end Braid
