/-
A surgery of degree `k` carried over a surgery of degree `m`, up to degree `m`.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer.CommonPiece
import Canon.Lemmas.FiniteTypeFoundations.Topology.DisjointSpines

/-!
# The transfer of a surgery over another one

Two claspers of one cobordism are made smooth in one piece, squeezed to their spines and pushed
into disjoint open parts without changing their surgeries.  Surgeries along claspers in disjoint
parts may be done in either order.  So if `N` is a surgery of degree `k` and `L` one of degree `m`
of one cobordism, then a surgery of degree `k` of `L` is `Y_m`-equivalent to `N`.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_clasper_of_homeomorph`: a clasper pushed into an open
  part.
* `FiniteTypeFoundations.Cobordism.exists_transfer`: the transfer.
-/

open Set Metric Topology TopManifold TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g f : ℕ} {M : Cobordism g f}

/-- **A clasper pushed into an open part**: a compactly supported homeomorphism of the piece,
smooth near the clasper, carries it there without changing its surgery. -/
theorem exists_clasper_of_homeomorph {R : M.InteriorPiece}
    (F : R.space.carrier ≃ₜ R.space.carrier) {K : Set R.space.carrier} (hK : IsCompact K)
    (hFK : ∀ x ∉ K, F x = x) {D : Set R.space.carrier} (hD : IsOpen D)
    (hF : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) (T : Opens R.space.carrier)
    {G : GraphClasper R.space.orientation (∅ : Set R.space.carrier)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) {U : Set R.space.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → R.space.carrier} (hκ : G.IsSurgeryTube U κ)
    (hcar : G.carrier ⊆ D) (hT : F '' G.carrier ⊆ T) :
    ∃ G₁ : GraphClasper (R.openPart T).space.orientation (∅ : Set (R.openPart T).space.carrier),
      IsConnected G₁.carrier ∧ G₁.IsAllowable ∧ G₁.numNodes = G.numNodes ∧
      ∃ U₁ κ₁, G₁.IsSurgeryTube U₁ κ₁ ∧
        ∀ N, M.IsSurgeryAlong R κ N → M.IsSurgeryAlong (R.openPart T) κ₁ N := by
  obtain ⟨Φ, hΦ, -, hΦm⟩ := R.exists_homeomorph_extend F hK hFK
  let O : Opens R.space.carrier := ⟨D ∩ F ⁻¹' T, hD.inter (T.isOpen.preimage F.continuous)⟩
  let h : O → (R.openPart T).space.carrier := fun x => (⟨F x, x.2.2⟩ : T)
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h := fun x =>
    IsLocalDiffeomorphAt.of_comp (g := fun y : O => (⟨F y, y.2.2⟩ : T))
      (T.isLocalDiffeomorph_val _)
      ((F.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
      ((O.isLocalDiffeomorph_val x).comp (K := 𝓡 3) (P := R.space.carrier) (hF x x.2.1))
  obtain ⟨U₀, κ₀, hκ₀, hU₀⟩ := hκ.exists_isSurgeryTube_subset O.isOpen
    fun x hx => ⟨hcar hx, hT (mem_image_of_mem F hx)⟩
  obtain ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁, hs₁⟩ := exists_clasper_of_localDiffeomorph
    (P := R.moved Φ hΦm) (R := R.openPart T) O h hd (fun x => (hΦ x.1).symm) hc ha hκ₀
    (hU₀.trans inter_subset_left)
  exact ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁,
    fun N hN => hs₁ N ((hN.of_isSurgeryTube hκ hκ₀).moved Φ hΦm)⟩

/-- **Transfer.**  A surgery of degree `k` is carried over one of degree `m`, up to degree `m`. -/
theorem exists_transfer {k m : ℕ} {N M' L : Cobordism g f}
    (hMM' : Quot.mk Equivalent M = Quot.mk _ M') (hN : M.IsYkSurgery k N)
    (hL : M'.IsYkSurgery m L) :
    ∃ L₁ N₁ : Cobordism g f, Quot.mk Equivalent L₁ = Quot.mk _ L ∧ L₁.IsYkSurgery k N₁ ∧
      YkEquivalent m (Quot.mk _ N) (Quot.mk _ N₁) := by
  obtain ⟨R, G, G', ⟨hc, ha, hk, U, κ, hκ, hs⟩, hc', ha', hm, U', κ', hκ', hs'⟩ :=
    (hN.of_equivalent (equivalent_of_mk_eq hMM')).exists_common_piece hL
  have : IsManifold (𝓡 3) 1 R.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyCompactSpace R.space.carrier := ChartedSpace.locallyCompactSpace Space _
  obtain ⟨ends, twist, χ, hA, hU, -⟩ := id hκ
  obtain ⟨ends', twist', χ', hA', hU', -⟩ := id hκ'
  obtain ⟨F, F', O, O', hO, hO', hd, ⟨⟨K, hK, hFK⟩, hFO, D, hD, hcD, hFD⟩, ⟨K', hK', hFK'⟩,
    hFO', D', hD', hcD', hFD'⟩ := exists_disjoint_squeezes hA hA' G.isCompact_carrier
      (hU ▸ hκ.carrier_subset_tube) G'.isCompact_carrier (hU' ▸ hκ'.carrier_subset_tube)
  obtain ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁, hs₁⟩ :=
    exists_clasper_of_homeomorph F hK hFK hD hFD ⟨O, hO⟩ hc ha hκ hcD hFO
  obtain ⟨G₂, hc₂, ha₂, hn₂, U₂, κ₂, hκ₂, hs₂⟩ :=
    exists_clasper_of_homeomorph F' hK' hFK' hD' hFD' ⟨O', hO'⟩ hc' ha' hκ' hcD' hFO'
  have hdis : Disjoint (range (R.openPart ⟨O, hO⟩).map) (range (R.openPart ⟨O', hO'⟩).map) :=
    disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ => disjoint_left.1 hd a.2
      ((R.isOrientedPiece.1.injective (hb.trans ha.symm) : b.1 = a.1) ▸ b.2)
  obtain ⟨N₁, N₂, hY₁, hY₂, he⟩ :=
    exists_isYkSurgery_of_disjoint hdis hc₁ ha₁ hκ₁ (hs₁ N hs) hc₂ ha₂ hκ₂ (hs₂ L hs')
  rw [hn₁, hk] at hY₁
  rw [hn₂, hm] at hY₂
  exact ⟨L, N₁, rfl, hY₁, .rel _ _ ⟨N, N₂, rfl, (Quot.sound he).symm, hY₂⟩⟩

end FiniteTypeFoundations.Cobordism

end
