/-
The result of surgery on a link along a graph clasper does not depend on any choice, up to
equivalence of links.
-/
import Canon.Lemmas.Clasper.DiskLeafNormal.Leaves
import Canon.Lemmas.Clasper.AtlasUnique.Main
import Canon.Lemmas.Clasper.SurgeryPush
import Canon.Lemmas.Clasper.AtlasTransport
import Canon.Lemmas.Clasper.SurgeryLink

/-!
# Independence of surgery on claspers of all choices

Any two systems of solid tori of one graph clasper differ by a diffeomorphism which is supported
in their neighbourhoods and fixes the link: after the disk-leaves of both atlases are made into
leaves in the complement of the link, the push of one atlas onto the other moves no point of the
link.  So any two results of surgery on one clasper from one link are equivalent.

## Main results

* `Clasper.GraphClasper.IsSurgeryTube.exists_diffeomorph_fixing`: the diffeomorphism.
* `Clasper.Link.IsSurgery.equivalent`: independence of the result.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} [T2Space M]

/-- **Any two systems of solid tori differ by a diffeomorphism fixing the link.** -/
theorem GraphClasper.IsSurgeryTube.exists_diffeomorph_fixing [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] {γ : Set M}
    {G : GraphClasper o γ} {N N' : Set M} {κ κ' : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (h : G.IsSurgeryTube N κ) (h' : G.IsSurgeryTube N' κ') :
    ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (C : Set M), o.Preserves o Φ ∧ IsCompact C ∧ C ⊆ N ∪ N' ∧
      (∀ z, z ∉ C → Φ z = z) ∧ (∀ z ∈ γ, Φ z = z) ∧
      ∃ (e : Fin G.numEdges × Bool ≃ Fin G.numEdges × Bool) (S : Fin G.numEdges × Bool → Bool),
        ∀ z t (w : ℂ), ‖w‖ < 1 → Φ (κ z (t, w)) = κ' (e z) (turn (S z) (t, w)) := by
  obtain ⟨ends, twist, χ, hA, rfl, hκ⟩ := h
  obtain ⟨ends', twist', χ', hA', rfl, hκ'⟩ := h'
  obtain ⟨Φ, Φ', C, C', L, ξ, ξ', ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩,
    b1, b2, b3, b4, b5, b6, b7, b8⟩ := hA.exists_holed_pair hA'
  let G₀ : GraphClasper o γ :=
    { numLeaves := G.numLeaves + G.numDiskLeaves, numDiskLeaves := 0, numNodes := G.numNodes,
      numEdges := G.numEdges, leaf := L, diskLeaf := fun i => i.elim0, node := G.node,
      edge := G.edge, exists_atlas' := ⟨_, twist, ξ, a6⟩ }
  have hT : G₀.IsSurgeryTube (⋃ c, ξ c '' chartDomain c) fun z p => Φ (κ z p) :=
    ⟨_, twist, ξ, a6, rfl, fun x t w hw =>
      (congrArg Φ (hκ _ t w hw)).trans (a8 x t w hw).symm⟩
  have hT' : G₀.IsSurgeryTube (⋃ c, ξ' c '' chartDomain c) fun z p => Φ' (κ' z p) :=
    ⟨_, twist', ξ', b6, rfl, fun x t w hw =>
      (congrArg Φ' (hκ' _ t w hw)).trans (b8 x t w hw).symm⟩
  obtain ⟨Ψ, e, S, hpush, hΨ⟩ := hT.exists_push hT'
  have k1 := hpush.preserves
  obtain ⟨B, k2, k3, k4⟩ : ∃ B, IsCompact B ∧
      B ⊆ (⋃ c, ξ c '' chartDomain c) ∪ (⋃ c, ξ' c '' chartDomain c) ∧ ∀ z, z ∉ B → Ψ z = z := by
    obtain ⟨ψ, -, -, -, -, h5, B, hB, hBU, hid⟩ := hpush
    exact ⟨B, hB, hBU, fun z hz => (h5 z).symm.trans (hid 1 z hz)⟩
  have hΨγ : ∀ z ∈ γ, Ψ z = z := fun z hz => k4 z fun hB =>
    (k3 hB).elim (fun hm => a6.notMem_of_noDiskLeaf hm hz) fun hm => b6.notMem_of_noDiskLeaf hm hz
  refine ⟨(Φ.trans Ψ).trans Φ'.symm, C ∪ B ∪ C', fun x => ?_, (a2.union k2).union b2,
    union_subset (union_subset (a3.trans subset_union_left)
      (k3.trans (union_subset_union a7 b7))) (b3.trans subset_union_right),
    fun z hz => ?_, fun z hz => ?_, e, S, fun z t w hw => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := Φ.trans Ψ) (g := Φ'.symm)
      (preserves_diffeomorph_symm Φ' b1 _)
      (Manifold.Orientation.PreservesAt.comp (f := Φ) (g := Ψ) (k1 _) (a1 x)
        (Ψ.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp)))
      (Φ'.symm.contMDiff.mdifferentiableAt (by simp))
      ((Φ.trans Ψ).contMDiff.mdifferentiableAt (by simp))
  · simp only [mem_union, not_or] at hz
    show Φ'.symm (Ψ (Φ z)) = z
    rw [a4 z hz.1.1, k4 z hz.1.2]
    conv_lhs => rw [← b4 z hz.2]
    exact Φ'.symm_apply_apply z
  · show Φ'.symm (Ψ (Φ z)) = z
    rw [a5 z hz, hΨγ z hz]
    conv_lhs => rw [← b5 z hz]
    exact Φ'.symm_apply_apply z
  · show Φ'.symm (Ψ (Φ (κ z (t, w)))) = κ' (e z) (turn (S z) (t, w))
    rw [hΨ z t w hw.le]
    exact Φ'.symm_apply_apply _

/-- **Surgery on a graph clasper is independent of all choices.**  Two results of surgery from one
link on one graph clasper, whatever tubes and maps realise them, are equivalent links. -/
theorem Link.IsSurgery.equivalent {a c : ℕ} {P : Fin a × Bool → M} {γ γ₁ γ₂ : Link I M P c}
    {G : GraphClasper o γ.carrier} (h₁ : γ.IsSurgery G γ₁) (h₂ : γ.IsSurgery G γ₂) :
    γ₁.Equivalent γ₂ := by
  classical
  have := γ.isManifold
  obtain ⟨f₁, hf₁, h₁a, h₁c⟩ := h₁
  obtain ⟨f₂, hf₂, h₂a, h₂c⟩ := h₂
  obtain ⟨N₁, κ₁, ν₁, hκ₁, ⟨K₁, hK₁, hKN₁, hid₁⟩, hs₁⟩ := id hf₁
  obtain ⟨N₂, κ₂, ν₂, hκ₂, ⟨K₂, hK₂, hKN₂, hid₂⟩, hs₂⟩ := id hf₂
  rcases isEmpty_or_nonempty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) with hc | hc
  · have hid : ∀ {u : M → M} {N L : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M},
        G.IsSurgeryTube N κ → L ⊆ N → (∀ p, p ∉ L → u p = p) → ∀ p, u p = p := by
      rintro u N L κ ⟨_, _, χ, _, rfl, _⟩ hL hu p
      exact hu p fun hp => by simpa [iUnion_of_empty] using hL hp
    have e : γ₁ = γ₂ := Link.ext
      (fun i t => by rw [h₁a, h₂a, hid hκ₁ hKN₁ hid₁, hid hκ₂ hKN₂ hid₂])
      fun j s => by rw [h₁c, h₂c, hid hκ₁ hKN₁ hid₁, hid hκ₂ hKN₂ hid₂]
    exact e ▸ Equivalent.refl γ₁
  obtain ⟨ends, twist, χ, hA, rfl, hχ⟩ := id hκ₁
  obtain ⟨c₀⟩ := hc
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [hA.finrank_eq c₀]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : Nonempty M := ⟨χ c₀ (0, 1)⟩
  obtain ⟨ends₂, twist₂, χ₂, hA₂, rfl, -⟩ := id hκ₂
  have hsub : ∀ {e' : _ ≃ _} {tw : Fin G.numEdges → Bool} {η : _ → ℝ × ℂ → M},
      IsAtlas o γ.carrier G.leaf G.diskLeaf G.node G.edge e' tw η →
        (⋃ l, G.leaf l) ∪ (⋃ d, G.diskLeaf d) ∪ (⋃ v, G.node v) ∪ (⋃ e, G.edge e) ⊆
          ⋃ c, η c '' chartDomain c := fun {_} {_} {_} hη => by
    rw [← hη.iUnion_image_stdStar]
    exact iUnion_mono fun c => image_mono (stdStar_subset_chartDomain c)
  obtain ⟨χ', hA', hχ'⟩ := hA.exists_isAtlas_subset
    (hA.isOpen_iUnion_image.inter hA₂.isOpen_iUnion_image) (subset_inter (hsub hA) (hsub hA₂))
  let κ' : Fin G.numEdges × Bool → ℝ × ℂ → M := fun z p =>
    χ' (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p))
  have hκ'eq : ∀ x t w, ‖w‖ ≤ 1 →
      κ' (ends x) (t, w) = χ' (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) :=
    fun x t w _ => by simp [κ']
  obtain ⟨f', ν', ⟨K', hK', hKN', hid'⟩, hex⟩ :=
    hA.exists_isTubeRegluing_conj hA' hχ hs₁.2 hK₁ hKN₁ hid₁ hκ'eq
  have hT : G.IsSurgeryTube (⋃ c, χ' c '' chartDomain c) κ' :=
    ⟨ends, twist, χ', hA', rfl, hκ'eq⟩
  have hf' : G.IsSurgeryMap f' :=
    ⟨_, κ', ν', hT, ⟨K', hK', hKN', hid'⟩, hT.isFramedTubes, hex⟩
  obtain ⟨γ', -, h'a, h'c⟩ := Link.exists_isSurgery_of_isSurgeryMap (γ := γ) hf'
  have hN₁ : (⋃ c, χ' c '' chartDomain c) ⊆ ⋃ c, χ c '' chartDomain c :=
    iUnion_subset fun c => (hχ' c).trans (inter_subset_left.trans inter_subset_left)
  have hN₂ : (⋃ c, χ' c '' chartDomain c) ⊆ ⋃ c, χ₂ c '' chartDomain c :=
    iUnion_subset fun c => (hχ' c).trans (inter_subset_left.trans inter_subset_right)
  obtain ⟨Φ₁, C₁, a1, a2, a3, a4, a5, e₁, S₁, a6⟩ :=
    GraphClasper.IsSurgeryTube.exists_diffeomorph_fixing hκ₁ hT
  obtain ⟨Φ₂, C₂, b1, b2, b3, b4, b5, e₂, S₂, b6⟩ :=
    GraphClasper.IsSurgeryTube.exists_diffeomorph_fixing hκ₂ hT
  exact (equivalent_of_isTubeRegluing_of_diffeomorph hκ₁ hs₁.2 hex
    hT.isCompact_tubeCores.isClosed hK₁ hKN₁ hid₁ hK' (hKN'.trans hN₁) hid' Φ₁ a1 a2
    (a3.trans (union_subset Subset.rfl hN₁)) a4 a5 e₁ S₁ a6 h₁a h₁c h'a h'c).trans
    (equivalent_of_isTubeRegluing_of_diffeomorph hκ₂ hs₂.2 hex
    hT.isCompact_tubeCores.isClosed hK₂ hKN₂ hid₂ hK' (hKN'.trans hN₂) hid' Φ₂ b1 b2
    (b3.trans (union_subset Subset.rfl hN₂)) b4 b5 e₂ S₂ b6 h₂a h₂c h'a h'c).symm

end Clasper
