/-
Finger moves make finitely many meridian classes commute.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.ArcChart
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step

/-!
# Finger moves make meridian classes commute

Plumbed discs with one orientation are moved inside a compact subset of an open set `W`, off a
given finite set and off marked points, so that the fundamental group of the complement in `W`
maps onto the new one, free loops off the compact set are kept, and finitely many given meridian
classes at the marked points get commuting images.  The signed numbers of self pairs stay.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_fingerMove`: one pair of classes.
* `DiscEmbedding.PlumbedDiscs.exists_fingerMoves`: finitely many classes.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (box isCompact_box)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] {ι : Type*} [Finite ι]
  {D D' D'' : PlumbedDiscs J M ι} {W T K K' : Set M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M] [Finite ι] in
/-- Kept loops compose. -/
theorem keepsLoops_comp (h : D.IsMovedIn D' K) {y : ↥(W \ D.support)} {y' : ↥(W \ D'.support)}
    {y'' : ↥(W \ D''.support)}
    {φ : FundamentalGroup ↥(W \ D.support) y →* FundamentalGroup ↥(W \ D'.support) y'}
    {ψ : FundamentalGroup ↥(W \ D'.support) y' →* FundamentalGroup ↥(W \ D''.support) y''}
    (hφ : KeepsLoops K φ) (hψ : KeepsLoops K' ψ) : KeepsLoops (K ∪ K') (ψ.comp φ) := by
  intro g γ γ'' hγ hK hg
  have hmem : ∀ z, (γ z : M) ∈ W \ D'.support := fun z => ⟨(γ z).2.1, fun hs => (γ z).2.2
    ((Set.ext_iff.1 h.support_diff _).1 ⟨hs, fun hz => hK z (Or.inl hz)⟩).1⟩
  exact hψ (φ g) ⟨fun z => ⟨γ z, hmem z⟩, by fun_prop⟩ γ'' hγ (fun z hz => hK z (Or.inr hz))
    (hφ g γ _ (fun z => rfl) (fun z hz => hK z (Or.inl hz)) hg)

/-- **The finger move of one pair of classes.** -/
theorem exists_fingerMove (hdim : Module.finrank ℝ EM = 4) (hD : D.PreservesOrientation ν o)
    (hW : IsOpen W) (hint : W ⊆ J.interior M) (hS : IsPathConnected (W \ D.support))
    (hT : T.Finite) {i j : ι} {x₁ x₂ : ℂ} {y : ↥(W \ D.support)}
    {a b : FundamentalGroup ↥(W \ D.support) y} (ha : D.IsMeridianClass W i x₁ a)
    (hxa : D.IsSimple i x₁) (hb : D.IsMeridianClass W j x₂ b) (hxb : D.IsSimple j x₂) :
    ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ W \ T ∧ D.IsMovedIn D' K ∧
      D'.PreservesOrientation ν o ∧ (∀ k, D'.selfCount k = D.selfCount k) ∧
      IsPathConnected (W \ D'.support) ∧ ∃ (y' : ↥(W \ D'.support))
        (φ : FundamentalGroup ↥(W \ D.support) y →* FundamentalGroup ↥(W \ D'.support) y'),
        Function.Surjective φ ∧ KeepsLoops K φ ∧ Commute (φ a) (φ b) := by
  obtain ⟨e, he, hes, f, hf, κ, hκa, hκb⟩ :=
    exists_fingerChart hdim hW hint hS hT ha hxa hb hxb
  obtain ⟨D', hmove, hD', hcount, hS', y', φ, hφ, hkeep, hcomm⟩ := exists_move hD hW hS he hes f hf
  refine ⟨D', e '' box, isCompact_box.image he.isOpenEmbedding.continuous,
    (image_subset_range _ _).trans he.range_subset, hmove, hD', hcount, hS', y',
    φ.comp (fundamentalGroupMulEquivOfPath κ).toMonoidHom,
    hφ.comp (fundamentalGroupMulEquivOfPath κ).surjective, fun g γ γ' hγ hK hg => ?_, ?_⟩
  · exact hkeep _ γ γ' hγ hK ((FundamentalGroup.representsLoop_mulEquivOfPath_iff κ).2 hg)
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hκa
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hκb
    show Commute (φ (fundamentalGroupMulEquivOfPath κ a)) (φ (fundamentalGroupMulEquivOfPath κ b))
    rw [← hn, ← hm, map_zpow, map_zpow]
    exact hcomm.zpow_zpow n m

/-- The finger moves for a list of pairs, one after another. -/
theorem exists_fingerMoves_list (hdim : Module.finrank ℝ EM = 4) (hW : IsOpen W)
    (hint : W ⊆ J.interior M) (x : ι → ℂ) (hT : T.Finite) :
    ∀ (n : ℕ) (D : PlumbedDiscs J M ι), D.PreservesOrientation ν o →
      (∀ i, D.IsSimple i (x i)) → IsPathConnected (W \ D.support) →
      ∀ (y : ↥(W \ D.support))
        (L : List (FundamentalGroup ↥(W \ D.support) y × FundamentalGroup ↥(W \ D.support) y)),
        L.length = n → (∀ p ∈ L, (∃ i, D.IsMeridianClass W i (x i) p.1) ∧
          ∃ i, D.IsMeridianClass W i (x i) p.2) →
        ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ W \ T ∧
          (∀ i, D.toFun i (x i, 0) ∉ K) ∧ D.IsMovedIn D' K ∧ D'.PreservesOrientation ν o ∧
          (∀ i, D'.selfCount i = D.selfCount i) ∧
          (∀ i, D'.IsSimple i (x i)) ∧ IsPathConnected (W \ D'.support) ∧
          ∃ (y' : ↥(W \ D'.support))
            (φ : FundamentalGroup ↥(W \ D.support) y →* FundamentalGroup ↥(W \ D'.support) y'),
            Function.Surjective φ ∧ KeepsLoops K φ ∧
              ∀ p ∈ L, Commute (φ p.1) (φ p.2) := by
  intro n
  induction n with
  | zero =>
    intro D hD hx hS y L hL _
    refine ⟨D, ∅, isCompact_empty, empty_subset _, fun i => notMem_empty _, IsMovedIn.refl D ∅,
      hD, fun _ => rfl, hx, hS, y, MonoidHom.id _, Function.surjective_id, fun g γ γ' hγ _ hg => ?_,
      fun p hp => absurd hp (by simp [List.length_eq_zero_iff.1 hL])⟩
    have e : γ' = γ := ContinuousMap.ext fun z => Subtype.ext (hγ z)
    rw [e]
    exact hg
  | succ n ih =>
    intro D hD hx hS y L hL hmer
    obtain ⟨p, L', rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hmer p (by simp)
    obtain ⟨D₁, K₁, hK₁, hK₁W, hm₁, hD₁, hs₁, hS₁, y₁, φ₁, hφ₁, hk₁, hc₁⟩ :=
      exists_fingerMove hdim hD hW hint hS
        (hT.union (finite_range fun i => D.toFun i (x i, 0))) hi (hx i) hj (hx j)
    have hxK₁ : ∀ i, D.toFun i (x i, 0) ∉ K₁ := fun i h => (hK₁W h).2 (Or.inr ⟨i, rfl⟩)
    obtain ⟨D₂, K₂, hK₂, hK₂W, hxK₂, hm₂, hD₂, hs₂, hx₂, hS₂, y₂, φ₂, hφ₂, hk₂, hc₂⟩ :=
      ih D₁ hD₁ (fun i => hm₁.isSimple (hx i) (hxK₁ i)) hS₁ y₁
        (L'.map fun q => (φ₁ q.1, φ₁ q.2)) (by simpa using hL) (fun q hq => by
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
          obtain ⟨⟨i, hi⟩, j, hj⟩ := hmer q₀ (List.mem_cons_of_mem _ hq₀)
          exact ⟨⟨i, hi.map hm₁ hK₁.isClosed (hx i).1.le (hxK₁ i) hk₁⟩,
            j, hj.map hm₁ hK₁.isClosed (hx j).1.le (hxK₁ j) hk₁⟩)
    refine ⟨D₂, K₁ ∪ K₂, hK₁.union hK₂,
      union_subset (hK₁W.trans (sdiff_subset_sdiff_right subset_union_left)) hK₂W,
      fun i h => h.elim (hxK₁ i) fun h => hxK₂ i ?_, hm₁.trans hm₂, hD₂,
      fun i => (hs₂ i).trans (hs₁ i), hx₂, hS₂, y₂,
      φ₂.comp φ₁, hφ₂.comp hφ₁, keepsLoops_comp hm₁ hk₁ hk₂, fun q hq => ?_⟩
    · rw [(hm₁.eventuallyEq i (x i) (hx i).1.le (hxK₁ i)).eq_of_nhds]
      exact h
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hc₁.map φ₂
      · exact hc₂ _ (List.mem_map.2 ⟨q, hq, rfl⟩)

/-- **Finger moves.** Plumbed discs of one orientation can be moved inside a compact subset of `W`,
off a finite set and the marked points, so that finitely many meridian classes at the marked
points commute in the image of the group of the complement. -/
theorem exists_fingerMoves (hdim : Module.finrank ℝ EM = 4) (hD : D.PreservesOrientation ν o)
    (hW : IsOpen W) (hint : W ⊆ J.interior M) (hS : IsPathConnected (W \ D.support))
    (x : ι → ℂ) (hx : ∀ i, D.IsSimple i (x i)) (hT : T.Finite) {y : ↥(W \ D.support)}
    {F : Set (FundamentalGroup ↥(W \ D.support) y)} (hF : F.Finite)
    (hmer : ∀ a ∈ F, ∃ i, D.IsMeridianClass W i (x i) a) :
    ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ W \ T ∧
      (∀ i, D.toFun i (x i, 0) ∉ K) ∧ D.IsMovedIn D' K ∧ D'.PreservesOrientation ν o ∧
      (∀ i, D'.selfCount i = D.selfCount i) ∧
      (∀ i, D'.IsSimple i (x i)) ∧ IsPathConnected (W \ D'.support) ∧
      ∃ (y' : ↥(W \ D'.support))
        (φ : FundamentalGroup ↥(W \ D.support) y →* FundamentalGroup ↥(W \ D'.support) y'),
        Function.Surjective φ ∧ KeepsLoops K φ ∧ ∀ a ∈ F, ∀ b ∈ F, Commute (φ a) (φ b) := by
  obtain ⟨D', K, h1, h2, h3, h4, h5, h5', h6, h7, y', φ, h8, h9, h10⟩ :=
    exists_fingerMoves_list hdim hW hint x hT _ D hD hx hS y
      (hF.prod hF).toFinset.toList rfl (fun p hp => by
        have hp' : p.1 ∈ F ∧ p.2 ∈ F := by simpa using hp
        exact ⟨hmer _ hp'.1, hmer _ hp'.2⟩)
  exact ⟨D', K, h1, h2, h3, h4, h5, h5', h6, h7, y', φ, h8, h9,
    fun a ha b hb => h10 (a, b) (by simpa using And.intro ha hb)⟩

end DiscEmbedding.PlumbedDiscs
