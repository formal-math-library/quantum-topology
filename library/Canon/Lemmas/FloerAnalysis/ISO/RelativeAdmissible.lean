/-
Admissible position of circles on an open surface by an isotopy with compact support.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy

/-!
# Admissible position relative to a closed set

Let finitely many fixed systems and one further system of circles lie on a σ-compact surface and
miss a closed set `Z` which separates none of the components of the complement of the further
system that contain a base point, and let base points on the frontier of `Z` meet every component
of the complement of each system.  An isotopy of the surface with compact support that fixes `Z`
carries the further system to one which crosses each fixed one transversally and forms with it,
in either order, a diagram admissible for the base points: fingers to the base points create a
witness for each, and a small translation keeps it.

## Main results

* `FloerAnalysis.Isotopy.eq_zero_of_isWitness`: a witness kills periodic domains on a surface
  with a base point in every component.
* `FloerAnalysis.Isotopy.exists_ambientIsotopy_admissible`: the statement above.
-/

open Set Filter Topology
open Manifold3 (IsAdmissibleDiagram IsPeriodicDomain IsCrossingChart circleSet)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A periodic domain that is non-negative on a witness vanishes off the cuts, when every
component of the complement of the second family contains a base point. -/
theorem eq_zero_of_isWitness [LocallyConnectedSpace S] {F : CutFamily S ι} {G : CutFamily S κ}
    {b Q : Set S} (hw : IsWitness F G b Q) (hb : b ⊆ (F.union ∪ G.union)ᶜ)
    (hQ : Q ⊆ (F.union ∪ G.union)ᶜ)
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c)
    (hcomp : ∀ x, x ∉ G.union → ∃ y ∈ b, y ∈ connectedComponentIn G.unionᶜ x)
    {φ : S → ℤ} (hφ : IsPeriodicDomain univ F.union G.union b φ) (hpos : ∀ q ∈ Q, 0 ≤ φ q)
    {x : S} (hx : x ∉ F.union ∪ G.union) : φ x = 0 := by
  obtain ⟨n, m, L, hL, hv⟩ := exists_periodicLift_of_isPeriodicDomain hb hφ hX
  obtain ⟨rfl, rfl⟩ := hw n m L hL fun q hq => by
    rw [hv q (hQ hq)]
    exact_mod_cast hpos q hq
  obtain ⟨x', hx'C, hx'⟩ := G.dense_compl_union.inter_open_nonempty _ isOpen_connectedComponent
    ⟨x, mem_connectedComponent (x := x)⟩
  obtain ⟨y, hy, hyC⟩ := hcomp x' hx'
  have hyx : y ∈ connectedComponent x :=
    connectedComponent_eq hx'C ▸ isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hx') hyC
  have hcont : Continuous (liftValue F G 0 0 L) := L.continuous.congr fun z => by simp [liftValue]
  have : PreconnectedSpace (connectedComponent x) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  have h := eq_of_forall_exists_int (hcont.comp continuous_subtype_val)
    (fun z : connectedComponent x => hL.exists_int z) ⟨x, mem_connectedComponent⟩ ⟨y, hyx⟩
  simp only [Function.comp_apply, hL.2 y hy, hv x hx] at h
  exact_mod_cast h

variable [ChartedSpace ℂ S] [RiemannSurface S] [SigmaCompactSpace S] {n : ℕ}

/-- **Admissible position with compact support.**  A system of circles is carried by an isotopy
of compact support, which fixes the closed set `Z`, to a system that crosses each of finitely
many given ones and is admissible with it, in either order, for the base points `b`. -/
theorem exists_ambientIsotopy_admissible {σ : Type*} [Finite σ] {a : σ → Fin n → Circle → S}
    {c : Fin n → Circle → S}
    (ha : ∀ k i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k i))
    (had : ∀ k, Pairwise fun i j => Disjoint (range (a k i)) (range (a k j)))
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {b Z : Set S} (hZ : IsClosed Z) (hbZ : b ⊆ Z) (hbc : b ⊆ closure Zᶜ)
    (hZa : ∀ k, Disjoint Z (circleSet (a k))) (hZc : Disjoint Z (circleSet c))
    (hT : ∀ y ∈ b, IsPreconnected (connectedComponentIn (circleSet c)ᶜ y \ Z))
    (hacomp : ∀ k, ∀ x ∉ circleSet (a k), ∃ y ∈ b, y ∈ connectedComponentIn (circleSet (a k))ᶜ x)
    (hccomp : ∀ x ∉ circleSet c, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet c)ᶜ x) :
    ∃ L : Set S, IsCompact L ∧ ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (Z ∪ Lᶜ),
      ∀ k, HeegaardFloer.CurveFamily.Crosses (a k) (fun i => Φ.map 1 ∘ c i) ∧
        IsAdmissibleDiagram univ (a k) (fun i => Φ.map 1 ∘ c i) b ∧
        IsAdmissibleDiagram univ (fun i => Φ.map 1 ∘ c i) (a k) b := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hjoin : ∀ {e : Fin n → Circle → S} (G : CutFamily S (Fin n)),
      G.union = circleSet e →
      (∀ x ∉ circleSet e, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet e)ᶜ x) →
      ∀ x, x ∉ G.union → ∃ y ∈ b, JoinedIn G.unionᶜ y x := by
    intro e G hG he x hx
    have ho : IsOpen G.unionᶜ := G.isClosed_union.isOpen_compl
    rw [hG] at hx ho ⊢
    obtain ⟨y, hy, hyx⟩ := he x hx
    exact ⟨y, hy, (((ho.connectedComponentIn (x := x)).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx)).joinedIn y hyx x
      (mem_connectedComponentIn hx)).mono (connectedComponentIn_subset _ _)⟩
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hc hcd
  choose G hG using fun k => exists_cutFamily_of_circles (ha k) (had k)
  have hFu : F.union = circleSet c := union_eq_circleSet (congrArg range (funext hF))
  have hGu : ∀ k, (G k).union = circleSet (a k) := fun k =>
    union_eq_circleSet (congrArg range (funext (hG k)))
  set U : Set S := (⋃ k, circleSet (a k))ᶜ with hU
  have hUo : IsOpen U :=
    (isClosed_iUnion_of_finite fun k => hGu k ▸ (G k).isClosed_union).isOpen_compl
  have hbU : b ⊆ U := fun y hy h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hZa k) (hbZ hy) hk
  have hUa : ∀ k, ∀ x ∈ U, x ∉ circleSet (a k) := fun k x hx h => hx (mem_iUnion.2 ⟨k, h⟩)
  -- fingers
  obtain ⟨L₁, hL₁, A, Q, hQ, hQZ, hQF, hw⟩ := exists_fingers_of_isClosed (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) F hZ hbZ hbc
    (by rwa [hFu]) (fun y hy => by rw [hFu]; exact hT y hy) (hjoin F hFu hccomp)
    (U := fun _ => U) fun y hy => ⟨hUo, hbU hy⟩
  set F₁ := F.comap (A.back 1) with hF₁
  set Q' := Q ∩ U
  have hwit : ∀ k, IsWitness F₁ (G k) b Q' := fun k =>
    isWitness_of_crossing (fun i e he => by
      obtain ⟨x, hx, y, hy, hyU, γ, hγU, h1, h2⟩ := hw i e he
      exact ⟨x, hx, y, ⟨hy, hyU⟩, γ, fun t h' => hUa k _ (hγU t) (hGu k ▸ h'), h1, h2⟩)
      (hjoin (G k) (hGu k) (hacomp k))
  set c₁ : Fin n → Circle → S := fun i => A.map 1 ∘ c i with hc₁def
  have hc₁ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₁ i) := fun i =>
    (hc i).diffeomorph_comp (A.map 1)
  have hc₁d : Pairwise fun i j => Disjoint (range (c₁ i)) (range (c₁ j)) := fun i j hij => by
    simp only [hc₁def, range_comp]
    exact disjoint_image_of_injective (A.map 1).injective (hcd hij)
  have hF₁c : ∀ i, F₁.curve i = range (c₁ i) := fun i => by
    ext x
    show A.back 1 x ∈ F.curve i ↔ _
    rw [hF]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show A.map 1 (c i u) = x; rw [hu, A.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (A.back_one_map _).symm⟩⟩
  obtain ⟨L₂, hL₂, hcL₂⟩ := exists_compact_superset
    (isCompact_iUnion fun i => isCompact_range (hc₁ i).isEmbedding.continuous)
  set K := Z ∪ Q' ∪ (interior L₂)ᶜ
  have hK : IsClosed K :=
    (hZ.union (hQ.inter_of_left _).isClosed).union isOpen_interior.isClosed_compl
  have hcK : ∀ i, Disjoint (range (c₁ i)) K := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ((hZ' | hQ') | hL')
    · have h := A.back_eq_self 1 (Or.inl hZ' : c₁ i u ∈ Z ∪ L₁ᶜ)
      exact disjoint_left.1 hZc hZ'
        (h ▸ mem_iUnion.2 ⟨i, u, (A.back_one_map (c i u)).symm⟩)
    · exact disjoint_left.1 hQF hQ'.1
        (F₁.mem_union.2 ⟨i, hF₁c i ▸ mem_range_self u⟩)
    · exact hL' (hcL₂ (mem_iUnion.2 ⟨i, mem_range_self u⟩))
  -- the translation, carried out by diffeomorphisms of compact support
  obtain ⟨c', -, hc', -, hc'K, hiso, htr, -, -, -, -⟩ :=
    MOV.exists_transverse_translate hc₁ hc₁d hK hcK (b := fun p : σ × Fin n => a p.1 p.2)
      fun p => (ha p.1 p.2).contMDiff
  obtain ⟨D, hD, hD', hD0, hDfix, hDrange⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    (avoid := K) hK hL₂ (by
      rintro x hx
      exact interior_subset (by_contra fun h => hx (Or.inr h))) hiso
  have hKsub : Z ∪ (L₁ ∪ L₂)ᶜ ⊆ Z ∪ L₁ᶜ ∧ Z ∪ (L₁ ∪ L₂)ᶜ ⊆ K :=
    ⟨union_subset_union_right _ (compl_subset_compl.2 subset_union_left),
      union_subset (subset_union_left.trans subset_union_left) fun x hx =>
        Or.inr fun h => hx (Or.inr (interior_subset h))⟩
  let B : AmbientIsotopy 𝓘(ℝ, ℂ) (Z ∪ (L₁ ∪ L₂)ᶜ) :=
    { map := D
      contMDiff_map := hD
      contMDiff_symm := hD'
      map_zero := hD0
      map_eq_self := fun t z hz => hDfix t z (hKsub.2 hz) }
  obtain ⟨Φ, hΦ⟩ := (A.restrict hKsub.1).exists_trans subset_rfl B
  refine ⟨L₁ ∪ L₂, hL₁.union hL₂, Φ, fun k => ?_⟩
  set c₂ : Fin n → Circle → S := fun i => D 1 ∘ c₁ i with hc₂def
  have hΦc : (fun i => Φ.map 1 ∘ c i) = c₂ := funext fun i => funext fun u => (hΦ (c i u)).1
  rw [hΦc]
  have hc₂ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₂ i) := fun i =>
    (hc₁ i).diffeomorph_comp (D 1)
  have hc₂d : Pairwise fun i j => Disjoint (range (c₂ i)) (range (c₂ j)) := fun i j hij => by
    simp only [hc₂def, range_comp]
    exact disjoint_image_of_injective (D 1).injective (hc₁d hij)
  have hc₂K : ∀ i, Disjoint (range (c₂ i)) K := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hm
    exact disjoint_left.1 (hcK i) (mem_range_self u)
      ((D 1).injective (hDfix 1 _ hm).symm ▸ hm)
  have hswap : ∀ x y : ℂ, (conj x * y).im = -(conj y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  have hcr : HeegaardFloer.CurveFamily.Crosses (a k) c₂ := fun i j s t hst => by
    obtain ⟨l, hl⟩ : ∃ l, range (c' l) = range (c₂ j) := by
      obtain ⟨l, hl⟩ := hDrange.subset (mem_range_self j)
      exact ⟨l, hl.trans (range_comp (D 1) (c₁ j)).symm⟩
    exact HS.transverse_of_range_eq (ha k i) (hc' l) (hc₂ j) hl.symm
      (fun s t h => by
        rw [hswap]
        exact neg_ne_zero.2 (htr l (k, i) t s h.symm)) hst
  refine ⟨hcr, ?_⟩
  -- the witness follows
  let e : unitInterval → S ≃ₜ S := fun t => (D (t : ℝ)).symm.toHomeomorph
  have he0 : ∀ x, e 0 x = x := fun x => (D (0 : ℝ)).toEquiv.symm_apply_eq.2 (hD0 x).symm
  have hefix : ∀ x ∈ K, ∀ t, e t x = x := fun x hx t =>
    (D (t : ℝ)).toEquiv.symm_apply_eq.2 (hDfix t x hx).symm
  have hw₂ : IsWitness (F₁.comap (e 1)) (G k) b Q' := by
    have h := IsWitness.move (F := F₁) (G := G k) (e := e) (e' := fun _ => Homeomorph.refl S)
      (hD'.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      continuous_snd (fun y hy t => ⟨hefix y (hy.elim (fun h => Or.inl (Or.inl (hbZ h)))
        (fun h => Or.inl (Or.inr h))) t, rfl⟩) 0 1 (by
        rw [F₁.comap_eq_self he0, (G k).comap_eq_self fun _ => rfl]
        exact hwit k)
    rwa [(G k).comap_eq_self fun _ => rfl] at h
  have hF₂c : range (F₁.comap (e 1)).curve = range (range ∘ c₂) :=
    congrArg range (funext fun i => by
      show e 1 ⁻¹' F₁.curve i = _
      rw [hF₁c]
      show _ = range ((D 1 : S → S) ∘ c₁ i)
      rw [range_comp (D 1) (c₁ i)]
      show (D ((1 : unitInterval) : ℝ)).symm.toHomeomorph ⁻¹' _ = _
      rw [Set.Icc.coe_one]
      exact ((D 1).toEquiv.image_eq_preimage_symm _).symm)
  have hu₂ : (F₁.comap (e 1)).union = circleSet c₂ := union_eq_circleSet hF₂c
  have hoff : ∀ y ∈ b ∪ Q', y ∉ circleSet (a k) ∧ y ∉ circleSet c₂ := fun y hy =>
    ⟨hy.elim (fun h => hUa k y (hbU h)) fun h => hUa k y h.2, fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hc₂K i) hi
        (hy.elim (fun h => Or.inl (Or.inl (hbZ h))) fun h => Or.inl (Or.inr h))⟩
  -- every component of the complement of the moved circles has a base point
  have hc₂comp : ∀ x ∉ circleSet c₂, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet c₂)ᶜ x := by
    intro x hx
    have hcs : circleSet c₂ = Φ.map 1 '' circleSet c := by
      rw [circleSet, circleSet, image_iUnion, ← hΦc]
      simp only [range_comp]
    rw [hcs] at hx ⊢
    obtain ⟨z, rfl⟩ := (Φ.map 1).surjective x
    obtain ⟨y, hy, hyC⟩ := hccomp z fun h => hx (mem_image_of_mem _ h)
    refine ⟨y, hy, ?_⟩
    rw [← Φ.map_eq_self 1 y (Or.inl (hbZ hy)),
      show (Φ.map 1 '' circleSet c)ᶜ = Φ.map 1 '' (circleSet c)ᶜ from
        (image_compl_eq (Φ.map 1).bijective).symm]
    have hz : z ∈ (circleSet c)ᶜ := fun h => hx (mem_image_of_mem _ h)
    exact ((Φ.map 1).toHomeomorph.image_connectedComponentIn hz).subset (mem_image_of_mem _ hyC)
  have hfa := Diag.isCurveFamily_of_isSmoothEmbedding (ha k) (had k)
  have hfc := Diag.isCurveFamily_of_isSmoothEmbedding hc₂ hc₂d
  refine ⟨fun φ hφ hpos x hx => ?_, fun φ hφ hpos x hx => ?_⟩
  · rw [← hGu, ← hu₂] at hφ hpos hx
    refine eq_zero_of_isWitness hw₂.symm (fun y hy => ?_) (fun y hy => ?_) (fun p hp => ?_)
      ?_ hφ (fun q hq => hpos q ⟨mem_univ q, ?_⟩) hx.2 <;> rw [hu₂, hGu] at *
    · exact fun h => h.elim (hoff y (Or.inl hy)).1 (hoff y (Or.inl hy)).2
    · exact fun h => h.elim (hoff y (Or.inr hy)).1 (hoff y (Or.inr hy)).2
    · exact MOV.exists_isCrossingChart_of_crosses hfa hfc hcr hp
    · exact hc₂comp
    · exact fun h => h.elim (hoff q (Or.inr hq)).1 (hoff q (Or.inr hq)).2
  · rw [← hGu, ← hu₂] at hφ hpos hx
    refine eq_zero_of_isWitness hw₂ (fun y hy => ?_) (fun y hy => ?_) (fun p hp => ?_)
      ?_ hφ (fun q hq => hpos q ⟨mem_univ q, ?_⟩) hx.2 <;> rw [hu₂, hGu] at *
    · exact fun h => h.elim (hoff y (Or.inl hy)).2 (hoff y (Or.inl hy)).1
    · exact fun h => h.elim (hoff y (Or.inr hy)).2 (hoff y (Or.inr hy)).1
    · exact MOV.exists_isCrossingChart_of_crosses hfc hfa
        (MOV.crosses_symm hcr) hp
    · exact hacomp k
    · exact fun h => h.elim (hoff q (Or.inr hq)).2 (hoff q (Or.inr hq)).1

end FloerAnalysis.Isotopy

end
