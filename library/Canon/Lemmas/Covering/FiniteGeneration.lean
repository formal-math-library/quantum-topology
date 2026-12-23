/-
Finite generation of the fundamental group of a compact semilocally simply connected space.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UnitInterval

/-!
# The fundamental group of a compact manifold is finitely generated

Let `X` be a compact, path-connected, locally path-connected and semilocally simply connected
space (for example a compact connected topological manifold).  Then `π₁(X, x₀)` is finitely
generated, so that there are only finitely many homomorphisms from it to a finite group.

The proof covers `X` by finitely many path-connected open sets `V c` such that the union of any
two of them that meet is relatively simply connected (a Lebesgue-number argument), subdivides a
loop into pieces each inside one `V c`, and rewrites its class as a product of finitely many
transition classes.
-/

open Topology Set unitInterval Uniformity

variable {X : Type*} [TopologicalSpace X]

namespace SemilocallySimplyConnected

/-- A compact, locally path-connected, semilocally simply connected space has a finite cover
by path-connected open sets `V c`, each containing its label `c`, such that the union of any two
members that meet is relatively simply connected. -/
theorem exists_finite_cover [CompactSpace X] [R1Space X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) :
    ∃ (t : Finset X) (V : X → Set X), (∀ c, IsOpen (V c)) ∧ (∀ c, IsPathConnected (V c)) ∧
      (∀ c, c ∈ V c) ∧ (⋃ c ∈ t, V c) = univ ∧
      ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k) := by
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  choose U hU hUs using hX
  obtain ⟨n, hn, hnU⟩ := lebesgue_number_lemma_nhds isCompact_univ (fun x _ => hU x)
  obtain ⟨n₁, hn₁, -, hn₁s, hn₁n⟩ := comp_open_symm_mem_uniformity_sets hn
  obtain ⟨m, hm, hmo, hms, hmn⟩ := comp_open_symm_mem_uniformity_sets hn₁
  have hmn₁ : m ⊆ n₁ := fun p hp =>
    hmn (SetRel.prodMk_mem_comp (refl_mem_uniformity hm) hp)
  let V : X → Set X := fun x => pathComponentIn (UniformSpace.ball x m) x
  have hxb : ∀ x, x ∈ UniformSpace.ball x m := fun x => UniformSpace.mem_ball_self x hm
  have hVo : ∀ x, IsOpen (V x) := fun x => (UniformSpace.isOpen_ball x hmo).pathComponentIn x
  have hxV : ∀ x, x ∈ V x := fun x => mem_pathComponentIn_self (hxb x)
  have hVsub : ∀ x, V x ⊆ UniformSpace.ball x m := fun x => pathComponentIn_subset
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V fun x => (hVo x).mem_nhds (hxV x)
  refine ⟨t, V, hVo, fun x => isPathConnected_pathComponentIn (hxb x), hxV, by simpa using ht, ?_⟩
  rintro x y ⟨z, hzx, hzy⟩
  obtain ⟨w, hw⟩ := hnU x (mem_univ x)
  refine (hUs w).mono (Subset.trans ?_ hw)
  have hxz : (x, z) ∈ m := hVsub x hzx
  have hyz : (y, z) ∈ m := hVsub y hzy
  have hzy' : (z, y) ∈ m := hms.symm _ _ hyz
  have hxy : (x, y) ∈ n₁ := hmn (SetRel.prodMk_mem_comp hxz hzy')
  rintro a (ha | ha)
  · exact hn₁n (SetRel.prodMk_mem_comp (refl_mem_uniformity hn₁) (hmn₁ (hVsub x ha)))
  · exact hn₁n (SetRel.prodMk_mem_comp hxy (hmn₁ (hVsub y ha)))

end SemilocallySimplyConnected

namespace RelSimplyConnectedCover

/-- Cancelling a path class against its reverse on the left. -/
theorem symm_trans_trans {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Cancelling the reverse of a path class against the class on the left. -/
theorem trans_symm_trans {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient a c) : p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- The reverse of a composite of path classes is the composite of the reverses in the
opposite order. -/
theorem symm_trans_eq {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]

variable {V : X → Set X}

/-- A chosen path inside `V c` from the label `c` to a point `z` of `V c`. -/
noncomputable def refPath (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c) (c z : X)
    (hz : z ∈ V c) : Path c z :=
  ((hpc c).joinedIn c (hc c) z hz).somePath

/-- The chosen path stays inside `V c`. -/
theorem refPath_mem (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c) (c z : X)
    (hz : z ∈ V c) (s : I) : refPath hpc hc c z hz s ∈ V c :=
  ((hpc c).joinedIn c (hc c) z hz).somePath_mem s

variable [PathConnectedSpace X]

/-- The reference class from the base point `x₀` to a point `z` of `V c`: an arbitrary path
from `x₀` to the label `c` followed by a path inside `V c`. -/
noncomputable def refClass (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (c z : X) (hz : z ∈ V c) : Path.Homotopic.Quotient x₀ z :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ c)).trans
    (Path.Homotopic.Quotient.mk (refPath hpc hc c z hz))

/-- The transition class at a point `z` common to `V j` and `V k`, a loop class at `x₀`. -/
noncomputable def transition (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (j k z : X) (hj : z ∈ V j) (hk : z ∈ V k) : Path.Homotopic.Quotient x₀ x₀ :=
  (refClass x₀ hpc hc j z hj).trans (refClass x₀ hpc hc k z hk).symm

/-- Two reference classes at a common point differ by the transition class. -/
theorem refClass_eq_transition_trans (x₀ : X) (hpc : ∀ c, IsPathConnected (V c))
    (hc : ∀ c, c ∈ V c) (j k z : X) (hj : z ∈ V j) (hk : z ∈ V k) :
    refClass x₀ hpc hc j z hj =
      (transition x₀ hpc hc j k z hj hk).trans (refClass x₀ hpc hc k z hk) := by
  rw [transition, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

omit [PathConnectedSpace X] in
/-- Each member of the cover is relatively simply connected. -/
theorem isRelSimplyConnected_self (hc : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k)) (c : X) :
    IsRelSimplyConnected (V c) := by
  have := hV c c ⟨c, hc c, hc c⟩
  rwa [union_self] at this

/-- Following a path inside `V c` carries the reference class of its source to that of its
target. -/
theorem refClass_trans_mk (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k))
    (c : X) {z z' : X} (hz : z ∈ V c) (hz' : z' ∈ V c) (δ : Path z z')
    (hδ : ∀ s, δ s ∈ V c) :
    (refClass x₀ hpc hc c z hz).trans (Path.Homotopic.Quotient.mk δ) =
      refClass x₀ hpc hc c z' hz' := by
  rw [refClass, refClass, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.mk_trans]
  congr 1
  rw [Path.Homotopic.Quotient.eq]
  refine isRelSimplyConnected_self hc hV c _ _ (fun s => ?_) (refPath_mem hpc hc c z' hz')
  have : ((refPath hpc hc c z hz).trans δ) s ∈ range ((refPath hpc hc c z hz).trans δ) :=
    mem_range_self s
  rw [Path.trans_range] at this
  rcases this with ⟨s', hs'⟩ | ⟨s', hs'⟩
  · exact hs' ▸ refPath_mem hpc hc c z hz s'
  · exact hs' ▸ hδ s'

/-- The transition class does not depend on the common point. -/
theorem transition_eq (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k))
    (j k z z' : X) (hj : z ∈ V j) (hk : z ∈ V k) (hj' : z' ∈ V j) (hk' : z' ∈ V k) :
    transition x₀ hpc hc j k z hj hk = transition x₀ hpc hc j k z' hj' hk' := by
  have key : (Path.Homotopic.Quotient.mk (refPath hpc hc j z hj)).trans
      (Path.Homotopic.Quotient.mk (refPath hpc hc k z hk)).symm =
      (Path.Homotopic.Quotient.mk (refPath hpc hc j z' hj')).trans
      (Path.Homotopic.Quotient.mk (refPath hpc hc k z' hk')).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    have aux : ∀ (w : X) (hwj : w ∈ V j) (hwk : w ∈ V k) (s : I),
        ((refPath hpc hc j w hwj).trans (refPath hpc hc k w hwk).symm) s ∈ V j ∪ V k := by
      intro w hwj hwk s
      have : ((refPath hpc hc j w hwj).trans (refPath hpc hc k w hwk).symm) s ∈
          range ((refPath hpc hc j w hwj).trans (refPath hpc hc k w hwk).symm) :=
        mem_range_self s
      rw [Path.trans_range, Path.symm_range] at this
      rcases this with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · exact Or.inl (hs' ▸ refPath_mem hpc hc j w hwj s')
      · exact Or.inr (hs' ▸ refPath_mem hpc hc k w hwk s')
    exact hV j k ⟨z, hj, hk⟩ _ _ (aux z hj hk) (aux z' hj' hk')
  simp only [transition, refClass, symm_trans_eq, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (refPath hpc hc j z hj)),
    ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (refPath hpc hc j z' hj')), key]

/-- The candidate generators of `π₁(X, x₀)`: the transition classes between members of the
cover labelled by `t`, and the reference classes of the base point itself. -/
def generators (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (t : Finset X) : Set (FundamentalGroup X x₀) :=
  {g | ∃ j ∈ t, ∃ k ∈ t, ∃ (z : X) (hj : z ∈ V j) (hk : z ∈ V k),
      g = FundamentalGroup.fromPath (transition x₀ hpc hc j k z hj hk)} ∪
    {g | ∃ k ∈ t, ∃ h : x₀ ∈ V k, g = FundamentalGroup.fromPath (refClass x₀ hpc hc k x₀ h)}

/-- The candidate generators form a finite set. -/
theorem generators_finite (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k)) (t : Finset X) :
    (generators x₀ hpc hc t).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine (t.finite_toSet.biUnion fun j _ => t.finite_toSet.biUnion fun k _ =>
      Set.Subsingleton.finite (s := {g : FundamentalGroup X x₀ | ∃ (z : X) (hj : z ∈ V j)
        (hk : z ∈ V k), g = FundamentalGroup.fromPath (transition x₀ hpc hc j k z hj hk)})
        ?_).subset ?_
    · rintro g ⟨z, hj, hk, rfl⟩ g' ⟨z', hj', hk', rfl⟩
      exact congrArg FundamentalGroup.fromPath (transition_eq x₀ hpc hc hV j k z z' hj hk hj' hk')
    · rintro g ⟨j, hj, k, hk, z, hzj, hzk, rfl⟩
      exact mem_biUnion hj (mem_biUnion hk ⟨z, hzj, hzk, rfl⟩)
  · refine (t.finite_toSet.biUnion fun k _ =>
      Set.Subsingleton.finite (s := {g : FundamentalGroup X x₀ | ∃ h : x₀ ∈ V k,
        g = FundamentalGroup.fromPath (refClass x₀ hpc hc k x₀ h)}) ?_).subset ?_
    · rintro g ⟨h, rfl⟩ g' ⟨h', rfl⟩
      rfl
    · rintro g ⟨k, hk, h, rfl⟩
      exact mem_biUnion hk ⟨h, rfl⟩

/-- A path is *good* when, between reference classes of its end points, its class is a product
of the candidate generators. -/
def IsGood (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c) (t : Finset X)
    {a b : X} (γ : Path a b) : Prop :=
  ∃ j ∈ t, ∃ k ∈ t, ∃ (ha : a ∈ V j) (hb : b ∈ V k),
    ∃ h ∈ Subgroup.closure (generators x₀ hpc hc t),
      (refClass x₀ hpc hc j a ha).trans (Path.Homotopic.Quotient.mk γ) =
        (FundamentalGroup.toPath h).trans (refClass x₀ hpc hc k b hb)

/-- A path inside a single member of the cover is good. -/
theorem isGood_of_forall_mem (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k)) (t : Finset X)
    {a b : X} (γ : Path a b) {k : X} (hk : k ∈ t) (hγ : ∀ s, γ s ∈ V k) :
    IsGood x₀ hpc hc t γ := by
  have ha : a ∈ V k := γ.source ▸ hγ 0
  have hb : b ∈ V k := γ.target ▸ hγ 1
  refine ⟨k, hk, k, hk, ha, hb, 1, one_mem _, ?_⟩
  rw [refClass_trans_mk x₀ hpc hc hV k ha hb γ hγ]
  exact (Path.Homotopic.Quotient.refl_trans _).symm

/-- The concatenation of two good paths is good. -/
theorem IsGood.trans {x₀ : X} {hpc : ∀ c, IsPathConnected (V c)} {hc : ∀ c, c ∈ V c}
    {t : Finset X} {a b c : X} {γ : Path a b} {γ' : Path b c}
    (h : IsGood x₀ hpc hc t γ) (h' : IsGood x₀ hpc hc t γ') :
    IsGood x₀ hpc hc t (γ.trans γ') := by
  obtain ⟨j, hj, k, hk, ha, hb, g, hg, e⟩ := h
  obtain ⟨j', hj', k', hk', hb', hc', g', hg', e'⟩ := h'
  have hmem : FundamentalGroup.fromPath (transition x₀ hpc hc k j' b hb hb') ∈
      Subgroup.closure (generators x₀ hpc hc t) :=
    Subgroup.subset_closure (Or.inl ⟨k, hk, j', hj', b, hb, hb', rfl⟩)
  refine ⟨j, hj, k', hk', ha, hc',
    g' * FundamentalGroup.fromPath (transition x₀ hpc hc k j' b hb hb') * g,
    mul_mem (mul_mem hg' hmem) hg, ?_⟩
  rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, e,
    refClass_eq_transition_trans x₀ hpc hc k j' b hb hb', Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, e']
  simp only [FundamentalGroup.mul_def, Path.Homotopic.Quotient.trans_assoc]

/-- Goodness only depends on the homotopy class of a path. -/
theorem IsGood.of_homotopic {x₀ : X} {hpc : ∀ c, IsPathConnected (V c)} {hc : ∀ c, c ∈ V c}
    {t : Finset X} {a b : X} {γ γ' : Path a b} (h : IsGood x₀ hpc hc t γ)
    (hγ : γ.Homotopic γ') : IsGood x₀ hpc hc t γ' := by
  obtain ⟨j, hj, k, hk, ha, hb, g, hg, e⟩ := h
  exact ⟨j, hj, k, hk, ha, hb, g, hg, (Path.Homotopic.Quotient.eq.mpr hγ) ▸ e⟩

/-- Goodness is insensitive to a change of the names of the end points. -/
theorem IsGood.of_cast {x₀ : X} {hpc : ∀ c, IsPathConnected (V c)} {hc : ∀ c, c ∈ V c}
    {t : Finset X} {a b a' b' : X} {γ : Path a b} (ha : a' = a) (hb : b' = b)
    (h : IsGood x₀ hpc hc t (γ.cast ha hb)) : IsGood x₀ hpc hc t γ := by
  subst ha hb
  exact h

/-- Every path is good: subdivide it into pieces each inside one member of the cover. -/
theorem isGood_all (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k))
    (hVo : ∀ c, IsOpen (V c)) (t : Finset X) (ht : (⋃ c ∈ t, V c) = univ) {a b : X}
    (γ : Path a b) : IsGood x₀ hpc hc t γ := by
  obtain ⟨τ, hτ0, hmono, ⟨n, hn⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun c : t => γ ⁻¹' V c)
      (fun c => (hVo c).preimage γ.continuous) (by
        intro s _
        have : γ s ∈ ⋃ c ∈ t, V c := ht ▸ mem_univ _
        obtain ⟨c, hct, hc'⟩ := mem_iUnion₂.mp this
        exact mem_iUnion.mpr ⟨⟨c, hct⟩, hc'⟩)
  have piece : ∀ m, IsGood x₀ hpc hc t (γ.subpath (τ m) (τ (m + 1))) := by
    intro m
    obtain ⟨c, hc'⟩ := hτ m
    refine isGood_of_forall_mem x₀ hpc hc hV t _ c.2 fun s => ?_
    have : (γ.subpath (τ m) (τ (m + 1))) s ∈ range (γ.subpath (τ m) (τ (m + 1))) :=
      mem_range_self s
    rw [Path.range_subpath_of_le _ _ _ (hmono (Nat.le_succ m))] at this
    obtain ⟨u, hu, hu'⟩ := this
    exact hu' ▸ hc' hu
  have key : ∀ m, IsGood x₀ hpc hc t (γ.subpath (τ 0) (τ m)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨c, hc'⟩ := hτ 0
      rw [Path.subpath_self]
      exact isGood_of_forall_mem x₀ hpc hc hV t _ c.2
        fun s => hc' ⟨le_rfl, hmono (Nat.le_succ 0)⟩
    | succ m ih =>
      exact (ih.trans (piece m)).of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩
  have h := key n
  rw [hτ0, hn n le_rfl, Path.subpath_zero_one] at h
  exact h.of_cast _ _

/-- The candidate generators generate the fundamental group. -/
theorem closure_generators (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hc : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k))
    (hVo : ∀ c, IsOpen (V c)) (t : Finset X) (ht : (⋃ c ∈ t, V c) = univ) :
    Subgroup.closure (generators x₀ hpc hc t) = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨j, hj, k, hk, ha, hb, h, hh, e⟩ := isGood_all x₀ hpc hc hV hVo t ht γ
  have hj' : FundamentalGroup.fromPath (refClass x₀ hpc hc j x₀ ha) ∈
      Subgroup.closure (generators x₀ hpc hc t) :=
    Subgroup.subset_closure (Or.inr ⟨j, hj, ha, rfl⟩)
  have hk' : FundamentalGroup.fromPath (refClass x₀ hpc hc k x₀ hb) ∈
      Subgroup.closure (generators x₀ hpc hc t) :=
    Subgroup.subset_closure (Or.inr ⟨k, hk, hb, rfl⟩)
  have e' : Path.Homotopic.Quotient.mk γ = (refClass x₀ hpc hc j x₀ ha).symm.trans
      ((FundamentalGroup.toPath h).trans (refClass x₀ hpc hc k x₀ hb)) := by
    rw [← e, symm_trans_trans]
  have : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (refClass x₀ hpc hc k x₀ hb) * h *
        (FundamentalGroup.fromPath (refClass x₀ hpc hc j x₀ ha))⁻¹ := by
    rw [e']
    simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ _
  rw [this]
  exact mul_mem (mul_mem hk' hh) (inv_mem hj')

end RelSimplyConnectedCover

/-- The fundamental group of a compact, path-connected, locally path-connected, semilocally
simply connected space is finitely generated. -/
theorem SemilocallySimplyConnected.fundamentalGroup_fg [CompactSpace X] [R1Space X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (x₀ : X) : Group.FG (FundamentalGroup X x₀) := by
  obtain ⟨t, V, hVo, hpc, hc, ht, hV⟩ := hX.exists_finite_cover
  exact Group.fg_iff.mpr ⟨RelSimplyConnectedCover.generators x₀ hpc hc t,
    RelSimplyConnectedCover.closure_generators x₀ hpc hc hV hVo t ht,
    RelSimplyConnectedCover.generators_finite x₀ hpc hc hV t⟩

/-- A finitely generated group has only finitely many homomorphisms to a finite group. -/
theorem Group.FG.finite_monoidHom {G : Type*} [Group G] (hG : Group.FG G) (Γ : Type*)
    [Group Γ] [Finite Γ] : Finite (G →* Γ) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp hG
  have : Finite S := hfin.to_subtype
  refine Finite.of_injective (fun (f : G →* Γ) (s : S) => f s) fun f g hfg => ?_
  refine MonoidHom.eq_of_eqOn_dense hS fun s hs => ?_
  exact congrFun hfg ⟨s, hs⟩

/-- A compact, path-connected, locally path-connected, semilocally simply connected space has
only finitely many homomorphisms from its fundamental group to a finite group. -/
theorem SemilocallySimplyConnected.finite_monoidHom_fundamentalGroup [CompactSpace X]
    [R1Space X] [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (x₀ : X) (Γ : Type*) [Group Γ] [Finite Γ] :
    Finite (FundamentalGroup X x₀ →* Γ) :=
  (hX.fundamentalGroup_fg x₀).finite_monoidHom Γ

/-- A compact connected Hausdorff space modelled on a real normed space (a closed connected
topological manifold) has a finitely generated fundamental group. -/
theorem ChartedSpace.fundamentalGroup_fg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] (x : M) : Group.FG (FundamentalGroup M x) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (ChartedSpace.semilocallySimplyConnected E M).fundamentalGroup_fg x

/-- A compact connected Hausdorff space modelled on a real normed space (a closed connected
topological manifold) has only finitely many homomorphisms from its fundamental group to a
finite group. -/
theorem ChartedSpace.finite_monoidHom_fundamentalGroup (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
    [T2Space M] [ConnectedSpace M] (x : M) (Γ : Type*) [Group Γ] [Finite Γ] :
    Finite (FundamentalGroup M x →* Γ) :=
  (ChartedSpace.fundamentalGroup_fg E M x).finite_monoidHom Γ
