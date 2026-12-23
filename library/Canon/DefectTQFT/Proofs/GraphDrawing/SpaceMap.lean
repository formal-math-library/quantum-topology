/-
Neighbourhoods of arcs and squares in a closed three-manifold embed in space.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.GeneralPosition

/-!
# Arcs and squares in a closed three-manifold

The spines of the components of a closed three-manifold are finitely many curves off which
finitely many arcs and squares are moved by an isotopy; what is left of the manifold pushes into
a neighbourhood of the other spines, which embeds in space.  So the arcs and squares have a
neighbourhood that embeds in space, whether or not they form a ribbon graph.

## Main results

* `DefectTQFT.GraphDrawing.exists_spaceMap_of_avoids`
* `DefectTQFT.GraphDrawing.exists_spaceMap_pieces`
-/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
open Canon Canon.GraphSplitting RibbonSkein.OtherBridge

namespace DefectTQFT.GraphDrawing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A compact set of a closed three-manifold that an isotopy carries off any closed set covered
by countably many curves has a neighbourhood that embeds in space, keeping orientations. -/
theorem exists_spaceMap_of_avoids (o : ManifoldOrientation (𝓡 3) M) {A : Set M}
    (hA : IsCompact A)
    (hoff : ∀ {ι : Type} [Countable ι] {k : ι → ℝ → M}, (∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) →
      ∀ {K : Set M}, IsClosed K → K ⊆ ⋃ j, range (k j) →
        ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧ Disjoint (h '' A) K) :
    ∃ (N : Set M) (D : M → EuclideanSpace ℝ (Fin 3)), IsOpen N ∧ A ⊆ N ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ D N ∧ InjOn D N ∧
      ∀ x ∈ N, PreservesOrientationAt o (standardOrientation 3) D x := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨J, hJ, W, hcover, hdisj, hW⟩ := exists_connected_opens M
  have hex : ∀ i, ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℝ → W i) (K : Set (W i)),
      (∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a)) ∧ IsClosed K ∧ K ⊆ ⋃ a, range (k a) ∧
      ∀ C, IsCompact C → Disjoint C K → ∃ (N : Set (W i)) (j : W i → EuclideanSpace ℝ (Fin 3)),
        IsOpen N ∧ C ⊆ N ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ j N ∧ InjOn j N ∧
        ∀ x ∈ N, PreservesOrientationAt (o.restrict (W i)) (standardOrientation 3) j x := fun i =>
    have := (hW i).1
    have := (hW i).2
    exists_removable (o.restrict (W i))
  choose ι hι k K hk hK hKk hrem using hex
  set K' : Set M := ⋃ i, Subtype.val '' K i
  have hK' : IsClosed K' := isClosed_iUnion_of_finite fun i =>
    have := (hW i).1
    ((hK i).isCompact.image continuous_subtype_val).isClosed
  have := Fintype.ofFinite J
  obtain ⟨h, hh, hdisjK⟩ := hoff
    (k := fun a : Σ i, ι i => Subtype.val ∘ k a.1 a.2)
    (fun a => contMDiff_subtype_val.comp (hk a.1 a.2)) hK'
    (by
      rintro y hy
      obtain ⟨i, x, hxK, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨a, t, rfl⟩ := mem_iUnion.1 (hKk i hxK)
      exact mem_iUnion.2 ⟨⟨i, a⟩, t, rfl⟩)
  have hC : IsCompact (h '' A) := hA.image hh.contMDiff.continuous
  have hex' : ∀ i, ∃ (N : Set (W i)) (j : W i → EuclideanSpace ℝ (Fin 3)),
      IsOpen N ∧ Subtype.val ⁻¹' (h '' A) ⊆ N ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ j N ∧ InjOn j N ∧
      ∀ x ∈ N, PreservesOrientationAt (o.restrict (W i)) (standardOrientation 3) j x := fun i => by
    have := (hW i).1
    refine hrem i _ (hC.isClosed.preimage continuous_subtype_val).isCompact ?_
    exact disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 hdisjK hx (mem_iUnion.2 ⟨i, x, hx', rfl⟩)
  choose N j hN hCN hj hjinj hjpos using hex'
  choose idx hidx using hcover
  have huniq : ∀ i x, x ∈ W i → idx x = i := fun i x hx => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hidx x) hx
  set num := Fintype.equivFin J
  set D : M → EuclideanSpace ℝ (Fin 3) := fun x => layerMap (num (idx x)) (j (idx x) ⟨x, hidx x⟩)
  set O : Set M := ⋃ i, Subtype.val '' N i
  have hO : IsOpen O := isOpen_iUnion fun i => (W i).2.isOpenMap_subtype_val _ (hN i)
  have hDj : ∀ i (x : W i), D x = layerMap (num i) (j i x) := by
    rintro i ⟨y, hy⟩
    obtain rfl := huniq i y hy
    rfl
  have hat : ∀ y ∈ O, ContMDiffAt (𝓡 3) (𝓡 3) ∞ D y ∧
      PreservesOrientationAt o (standardOrientation 3) D y := by
    intro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    have hx' := (hj i).contMDiffAt ((hN i).mem_nhds hx)
    have hDc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (D ∘ Subtype.val) x :=
      ((contDiff_layerMap (num i)).contMDiff.contMDiffAt.comp x hx').congr_of_eventuallyEq
        (.of_forall fun z => hDj i z)
    have hD : ContMDiffAt (𝓡 3) (𝓡 3) ∞ D (x : M) := contMDiffAt_subtype_iff.1 hDc
    refine ⟨hD, PreservesOrientationAt.of_comp_right (o := o.restrict (W i))
      (ManifoldOrientation.isOrientationPreserving_restrict o (W i) x) ?_
      (hD.mdifferentiableAt
          (by simp)) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩
    exact ((preservesOrientationAt_layerMap (num i) _).comp (hjpos i x hx)
      ((contDiff_layerMap (num i)).differentiable (by simp) _).mdifferentiableAt
      (hx'.mdifferentiableAt (by simp))).congr (.of_forall fun z => hDj i z)
  have hinj : InjOn D O := by
    intro y hy y' hy' e
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨i', x', hx', rfl⟩ := mem_iUnion.1 hy'
    rw [hDj, hDj] at e
    obtain ⟨hi, hjx⟩ := eq_of_layerMap_eq e
    obtain rfl : i = i' := num.injective (Fin.ext hi)
    rw [hjinj i hx hx' hjx]
  refine ⟨h ⁻¹' O, D ∘ h, hO.preimage hh.contMDiff.continuous, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy e => hh.bijective.1 (hinj hx hy e), fun x hx => ?_⟩
  · exact mem_iUnion.2 ⟨idx (h x), ⟨h x, hidx _⟩, hCN _ (mem_image_of_mem h hx), rfl⟩
  · exact ((hat _ hx).1.comp x hh.contMDiff.contMDiffAt).contMDiffWithinAt
  · exact PreservesOrientationAt.comp (hat _ hx).2
      (hh.isCompactlyIsotopicToId.isOrientationPreserving (o := o) x)
      ((hat _ hx).1.mdifferentiableAt (by simp)) (hh.contMDiff.mdifferentiableAt (by simp))

/-- Finitely many smooth arcs and disjoint embedded squares in a closed three-manifold have
together a neighbourhood that embeds in space, keeping orientations. -/
theorem exists_spaceMap_pieces {σ : Type*} [Finite σ] (o : ManifoldOrientation (𝓡 3) M)
    {γ : σ → ℝ → M} (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (Icc 0 1)) {n : ℕ}
    {sq : Fin n → ℝ × ℝ → M} (hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (sq c))
    (himm : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      Injective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sq c) p))
    (hinj : InjOn (fun p : Fin n × (ℝ × ℝ) => sq p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1}) :
    ∃ (N : Set M) (D : M → EuclideanSpace ℝ (Fin 3)), IsOpen N ∧
      ((⋃ c, sq c '' Icc (0 : ℝ × ℝ) 1) ∪ ⋃ i, γ i '' Icc 0 1) ⊆ N ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ D N ∧ InjOn D N ∧
      ∀ x ∈ N, PreservesOrientationAt o (standardOrientation 3) D x := by
  have hB : IsCompact (⋃ c, sq c '' Icc (0 : ℝ × ℝ) 1) :=
    isCompact_iUnion fun c => isCompact_Icc.image (hsq c).continuous
  refine exists_spaceMap_of_avoids o (hB.union (isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (hγ i).continuousOn)) fun {ι} _ {k} hk {K} hK hKk => ?_
  obtain ⟨h₁, hh₁, hd₁⟩ := exists_isIsotopicToIdIn_disjoint_squares sq hsq himm hinj hk hK hKk
  obtain ⟨h₂, hh₂, hd₂⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hK hKk
    (γ := fun i => h₁ ∘ γ i) (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc)
    (fun _ => convex_Icc 0 1) (fun i => hh₁.contMDiff.comp_contMDiffOn (hγ i))
    (hB.image hh₁.contMDiff.continuous) hd₁ isOpen_univ fun _ => subset_univ _
  refine ⟨h₂ ∘ h₁, hh₂.comp hh₁, hd₂.mono_left (le_of_eq ?_)⟩
  simp only [image_comp, image_union, image_iUnion]

end DefectTQFT.GraphDrawing

end
