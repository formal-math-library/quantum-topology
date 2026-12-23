/-
Every diagram with analytic data has a compatible field.
-/
import Canon.Bridge.Proofs.Export.Invariant.SplittingFlow
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Heegaard.Waldhausen.SmoothPairs
import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Bridge.Proofs.Surface.OfType
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeField
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Compatible fields exist

Two cut systems of a smooth Heegaard surface which bound discs on the two sides are the systems of
a node.  The manifold of the node is diffeomorphic to the split manifold by a map that matches the
surfaces pointwise and the sides, and so it carries the field of the node to a field compatible
with the diagram.  So every complex diagram with one basepoint has one, and so every diagram with
analytic data.

Route: the diffeomorphism is a homeomorphism straightened relative to the surface.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.6.

## Main results

* `FloerAnalysis.SpinClass.exists_diffeomorph_node`: the diffeomorphism.
* `FloerAnalysis.SpinClass.exists_heegaardFlow`: the flow of a complex diagram.
* `FloerAnalysis.SpinClass.exists_isCompatibleField_of_isComplexHeegaardDiagram`: complex diagrams.
* `FloerAnalysis.SpinClass.exists_isCompatibleField`: diagrams with analytic data.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.SpinClass

open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass

/-- A homeomorphism of the manifold of a middle surface with a split manifold which matches the
surface pointwise and the sides gives a diffeomorphism which does so. -/
theorem exists_diffeomorph_node {M N : Canon.ClosedOrientedManifold 3}
    {T : Canon.ClosedOrientedManifold 2} {H : Canon.HeegaardFlow M} (m : H.MiddleSurface)
    (φ : T.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier) {u : T.carrier × ℝ → N.carrier}
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (hui : Injective u)
    {U V : Set N.carrier} (huU : ∀ p t, u (p, t) ∈ U ↔ t ≤ 0)
    (huV : ∀ p t, u (p, t) ∈ V ↔ 0 ≤ t) (Ψ : M.carrier ≃ₜ N.carrier)
    (hΨ : ∀ p, Ψ (m.collar (φ p, 0)) = u (p, 0)) (hΨU : Ψ '' m.sideBelow 0 = U)
    (hΨV : Ψ '' m.reverse.sideBelow 0 = V) :
    ∃ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, (∀ p, Φ (m.collar (φ p, 0)) = u (p, 0)) ∧
      Φ '' m.sideBelow 0 = U ∧ Φ '' m.reverse.sideBelow 0 = V := by
  obtain ⟨f, hf, -, hsurf, hlow, hhigh⟩ := exists_function_cut m
  set g : M.carrier → ℝ := fun x => f x - 3 / 2 with hg
  have hgc : Continuous g := hf.continuous.sub continuous_const
  have hrev : m.reverse.sideBelow 0 = H.highGraph ∪ m.collar '' (univ ×ˢ Ici 0) := by
    simpa using m.reverse_sideBelow 0
  -- the signs of the function
  have hsign : ∀ x, (0 < g x ↔ x ∉ m.sideBelow 0) ∧ (0 ≤ g x ↔ x ∈ m.reverse.sideBelow 0) := by
    intro x
    have key : (g x < 0 ∧ x ∈ m.sideBelow 0 ∧ x ∉ m.reverse.sideBelow 0) ∨
        (g x = 0 ∧ x ∈ m.sideBelow 0 ∧ x ∈ m.reverse.sideBelow 0) ∨
        (0 < g x ∧ x ∉ m.sideBelow 0 ∧ x ∈ m.reverse.sideBelow 0) := by
      have hoff : ∀ {x}, x ∈ H.lowGraph ∪ H.highGraph → ∀ {s : Set ℝ},
          x ∉ m.collar '' (univ ×ˢ s) := fun {_} hx {_} hc =>
        m.mem_lowGraph_union_highGraph_iff.1 hx (image_subset_range _ _ hc)
      by_cases hx : x ∈ range m.collar
      · obtain ⟨⟨p, t⟩, rfl⟩ := hx
        have hb : m.collar (p, t) ∈ m.sideBelow 0 ↔ t ≤ 0 := m.collar_mem_sideBelow_iff
        have hr : m.collar (p, t) ∈ m.reverse.sideBelow 0 ↔ 0 ≤ t := by
          rw [show m.collar (p, t) = m.reverse.collar (p, -t) by rw [m.reverse_collar, neg_neg]]
          exact m.reverse.collar_mem_sideBelow_iff.trans neg_nonpos
        simp only [hb, hr, not_le, hg, sub_neg, sub_pos, sub_eq_zero]
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact Or.inl ⟨hlow _ (Or.inr ⟨(p, t), ⟨trivial, ht⟩, rfl⟩), ht.le, ht⟩
        · exact Or.inr (Or.inl ⟨hsurf p, le_rfl, le_rfl⟩)
        · exact Or.inr (Or.inr ⟨hhigh _ (Or.inr ⟨(p, t), ⟨trivial, ht⟩, rfl⟩), ht, ht.le⟩)
      · rcases m.mem_lowGraph_union_highGraph_iff.2 hx with h | h
        · exact Or.inl ⟨sub_neg.2 (hlow x (Or.inl h)), Or.inl h, hrev ▸ fun h' => h'.elim
            (disjoint_left.1 m.isTame.disjoint h) (hoff (Or.inl h))⟩
        · exact Or.inr (Or.inr ⟨sub_pos.2 (hhigh x (Or.inl h)), fun h' => h'.elim
            (disjoint_right.1 m.isTame.disjoint h) (hoff (Or.inr h)), hrev ▸ Or.inl h⟩)
    rcases key with ⟨h, hb, hr⟩ | ⟨h, hb, hr⟩ | ⟨h, hb, hr⟩
    · exact ⟨iff_of_false h.not_gt (not_not_intro hb), iff_of_false h.not_ge hr⟩
    · exact ⟨iff_of_false h.not_gt (not_not_intro hb), iff_of_true h.ge hr⟩
    · exact ⟨iff_of_true h hb, iff_of_true h.le hr⟩
  have hΨ' : ∀ y, (0 < g (Ψ.symm y) ↔ y ∉ U) ∧ (0 ≤ g (Ψ.symm y) ↔ y ∈ V) := fun y => by
    obtain ⟨x, rfl⟩ := Ψ.surjective y
    rw [← hΨU, ← hΨV, Ψ.injective.mem_set_image, Ψ.injective.mem_set_image, Ψ.symm_apply_apply]
    exact hsign x
  set c : T.carrier × ℝ → M.carrier := fun z => m.collar (φ z.1, z.2) with hc
  have hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c :=
    (φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
      m.isLocalDiffeomorph
  have hci : Injective c := fun x y h => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (m.injective h)
    exact Prod.ext (φ.injective e₁) e₂
  -- the two collars and the signs
  have hpos : ∀ s t, 0 < g (c (s, t)) ↔ 0 < t := fun s t => by
    rw [(hsign _).1]
    exact (not_congr m.collar_mem_sideBelow_iff).trans not_le
  have hnonneg : ∀ s t, 0 ≤ g (c (s, t)) ↔ 0 ≤ t := fun s t => by
    rw [(hsign _).2, show c (s, t) = m.reverse.collar (φ s, -t) by
      rw [m.reverse_collar, neg_neg]]
    exact m.reverse.collar_mem_sideBelow_iff.trans neg_nonpos
  have hzero : ∀ s t, g (c (s, t)) = 0 ↔ t = 0 := fun s t => by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, hpos, hnonneg, not_lt]
  have hpos' : ∀ s t, 0 < g (Ψ.symm (u (s, t))) ↔ 0 < t := fun s t => by
    rw [(hΨ' _).1, huU, not_le]
  have hzero' : ∀ s t, g (Ψ.symm (u (s, t))) = 0 ↔ t = 0 := fun s t => by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, hpos', (hΨ' _).2, huV, not_lt]
  have hsub : ∀ x, g x = 0 → ∃ s, c (s, 0) = x := fun x hx => by
    have hb : x ∈ m.sideBelow 0 := by
      by_contra h
      exact (((hsign x).1.2 h).ne' hx)
    have hr : x ∈ m.reverse.sideBelow 0 := (hsign x).2.1 hx.ge
    have h := m.sideBelow_inter_reverse 0
    rw [neg_zero] at h
    obtain ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩ := h.le ⟨hb, hr⟩
    exact ⟨φ.symm p, by simp [hc]⟩
  obtain ⟨Φ, hΦp, hΦz, hΦc⟩ := Manifold3.exists_diffeomorph_collar_eq hcd hci hu hui hgc
    (hgc.comp Ψ.symm.continuous) hpos hzero (fun x hx => (hsub x hx).elim fun s hs => ⟨_, hs⟩)
    hpos' hzero' (fun y hy => (hsub _ hy).elim fun s hs =>
      ⟨(s, 0), by rw [← hΨ, show m.collar (φ s, 0) = _ from hs, Ψ.apply_symm_apply]⟩)
    Ψ (fun x => by simp) (fun x => by simp) (b := Homeomorph.refl _) hΨ
    (Diffeomorph.refl (𝓡 2) T.carrier ∞)
    ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨Φ, hΦc, ?_, ?_⟩ <;> ext y <;> obtain ⟨x, rfl⟩ := Φ.surjective y <;>
    refine Φ.injective.mem_set_image.trans ?_ <;> change _ ↔ Φ x ∈ _
  · rw [← not_iff_not, ← (hsign x).1, ← (hΨ' (Φ x)).1]
    exact hΦp x
  · rw [← (hsign x).2, ← (hΨ' (Φ x)).2, le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm,
      @eq_comm ℝ 0 (g (Ψ.symm (Φ x)))]
    exact or_congr (hΦp x) (hΦz x)

/-- Two cut systems which bound discs on the two sides of a smooth Heegaard surface are those of a
flow. -/
theorem exists_flow_of_cutVertices {g : ℕ} {N : Canon.ClosedOrientedManifold 3}
    {T : Canon.ClosedOrientedManifold 2} [ConnectedSpace T.carrier]
    (a b : Canon.CutVertex g T.carrier) {ι : T.carrier → N.carrier}
    (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv (𝓡 2) (𝓡 3) ι p)) {U V : Set N.carrier}
    (h : Manifold3.IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    {α β : Fin g → Circle → T.carrier} (hα : ∀ i, (a.curve i).range = range (α i))
    (hβ : ∀ i, (b.curve i).range = range (β i)) (hαe : ∀ i, IsEmbedding (α i))
    (hβe : ∀ i, IsEmbedding (β i))
    (hαd : ∀ i, ∃ D : C(closedBall (0 : ℂ) 1, U), ∀ (z : closedBall (0 : ℂ) 1) (u : Circle),
      (z : ℂ) = u → (D z : N.carrier) = ι (α i u))
    (hβd : ∀ i, ∃ D : C(closedBall (0 : ℂ) 1, V), ∀ (z : closedBall (0 : ℂ) 1) (u : Circle),
      (z : ℂ) = u → (D z : N.carrier) = ι (β i u)) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (H : Canon.HeegaardFlow M) (m : H.MiddleSurface)
      (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier) (φ : T.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
      (e : Fin g ≃ H.zeros 1) (e' : Fin g ≃ H.zeros 2),
      (∀ p, Φ (m.collar (φ p, 0)) = ι p) ∧ Φ '' m.sideBelow 0 = U ∧
      Φ '' m.reverse.sideBelow 0 = V ∧ (∀ i, φ '' range (α i) = m.comingFrom (e i).1) ∧
      ∀ i, φ '' range (β i) = m.reverse.comingFrom (e' i).1 := by
  obtain ⟨M, Nd, φ, e, e', Ψ, -, he, he', -, -, -, hΨ, hΨU, hΨV⟩ :=
    a.exists_node_zeros_of_boundingCircles b hemb (Bridge.isHeegaardSplitting_toOther h) hr
      (fun i => (hαd i).elim fun D hD =>
        ⟨ι ∘ α i, D, hemb.comp (hαe i), by rw [hα, range_comp], hD⟩)
      (fun i => (hβd i).elim fun D hD =>
        ⟨ι ∘ β i, D, hemb.comp (hβe i), by rw [hβ, range_comp], hD⟩)
  let m := Nd.middle
  obtain ⟨u, hu, hui, hu0, huU, huV⟩ := MOV.exists_surfaceCollar h hι hemb hd hr
  have hl : closure m.lowSide = m.sideBelow 0 := by
    rw [closure_eq_self_union_frontier, m.closure_lowSide.1]
    simp only [Canon.HeegaardFlow.MiddleSurface.lowSide, Canon.HeegaardFlow.MiddleSurface.sideBelow,
      union_assoc, ← image_union, ← prod_union, Iio_union_right]
  have hh : m.lowSideᶜ = m.reverse.sideBelow 0 := by
    have h1 := m.reverse_sideBelow 0
    rw [neg_zero] at h1
    rw [h1, m.compl_lowSide, Canon.HeegaardFlow.MiddleSurface.highSide, union_left_comm,
      ← image_union, ← prod_union, singleton_union, Ioi_insert]
  obtain ⟨Φ, hΦ, hΦU, hΦV⟩ := exists_diffeomorph_node m φ hu hui huU huV Ψ
    (fun p => (hΨ p).trans (hu0 p).symm) (hl ▸ hΨU) (hh ▸ hΨV)
  have hz : Nd.flow.reverse.zeros 1 = Nd.flow.zeros 2 :=
    Nd.flow.reverse_zeros (i := 1) (by norm_num)
  exact ⟨M, Nd.flow, m, Φ, φ, e, e'.trans (Equiv.subtypeEquivRight fun x => by rw [hz]),
    fun p => (hΦ p).trans (hu0 p), hΦU, hΦV, fun i => hα i ▸ (he i).symm,
    fun i => hβ i ▸ (he' i).symm⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {H₁ H₂ : Set M} {lo up : Fin (g + 1 - 1) → Circle → S} {z : Fin 1 → M} {emb : S → M}

open Canon.HeegaardFlow.MiddleSurface in
/-- **The flow of a Heegaard diagram**: its circles are the points of the surface whose orbits come
from the saddles of index one, and go to those of index two. -/
theorem exists_heegaardFlow
    (hdia : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => emb ∘ lo i) (fun i => emb ∘ up i) z
      emb) :
    ∃ (N : Canon.ClosedOrientedManifold 3) (H : Canon.HeegaardFlow N) (m : H.MiddleSurface)
      (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier)
      (e : Fin (g + 1 - 1) ≃ H.zeros 1) (e' : Fin (g + 1 - 1) ≃ H.zeros 2),
      (∀ p, Φ (m.collar (φ p, 0)) = emb p) ∧ Φ '' m.sideBelow 0 = H₁ ∧
      Φ '' m.reverse.sideBelow 0 = H₂ ∧
      (∀ i, φ '' range (lo i) = m.comingFrom (e i).1) ∧
      ∀ i, φ '' range (up i) = m.reverse.comingFrom (e' i).1 := by
  have hP := hdia.isPointed
  have hC := hdia.complexStructure
  have h := hC.isHeegaardSplitting
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have := SmoothEmbedding.isManifold_real S
  have : T2Space S := hC.isEmbedding.t2Space
  have : CompactSpace S := by
    rw [← isCompact_univ_iff, hC.isEmbedding.isCompact_iff, image_univ, hC.range_eq]
    exact (h.isClosed_fst.inter h.isClosed_snd).isCompact
  obtain ⟨eS⟩ := h.nonempty_homeomorph_inter
  have hty : Surface.IsOfType S g 0 0 :=
    (Manifold3.isOfType_frontier_handlebody g).of_homeomorph
      ((hC.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hC.range_eq)).trans eS).symm
  obtain ⟨T, d, hconn, -⟩ := MOV.exists_closedSurface_diffeomorph S hty
  have hT : Canon.IsSurfaceOfType g 0 T.carrier :=
    (hty.of_homeomorph d.toHomeomorph).isSurfaceOfType
  let ι : T.carrier → N.carrier := Φ.symm ∘ emb ∘ d.symm
  have hιs : ContMDiff (𝓡 2) (𝓡 3) ∞ ι :=
    Φ.symm.contMDiff.comp (hC.contMDiff.comp d.symm.contMDiff)
  have hιe : IsEmbedding ι := Φ.symm.toHomeomorph.isEmbedding.comp
    (hC.isEmbedding.comp d.symm.toHomeomorph.isEmbedding)
  have hιd : ∀ p, Injective (mfderiv (𝓡 2) (𝓡 3) ι p) := fun p => by
    have h₁ := d.symm.contMDiff.mdifferentiable (by simp) p
    have h₂ := hC.contMDiff.mdifferentiable (by simp) (d.symm p)
    rw [mfderiv_comp p (Φ.symm.contMDiff.mdifferentiable (by simp) _) (h₂.comp p h₁),
      mfderiv_comp p h₂ h₁, ← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp),
      ← d.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      ((hC.injective_mfderiv _).comp (d.symm.mfderivToContinuousLinearEquiv (by simp) p).injective)
  have hιr : range ι = Φ.symm '' H₁ ∩ Φ.symm '' H₂ := by
    have hr : range (emb ∘ d.symm) = range emb :=
      d.symm.surjective.range_comp emb
    have hi : Injective (Φ.symm : M → N.carrier) := Φ.symm.injective
    rw [← image_inter hi, ← hC.range_eq, ← hr, ← range_comp]
  -- the circles
  have hcirc : ∀ c : Fin (g + 1 - 1) → Circle → S,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (emb ∘ c i)) →
      (Pairwise fun i j => Disjoint (range (emb ∘ c i)) (range (emb ∘ c j))) →
      IsConnected ((H₁ ∩ H₂) \ Manifold3.circleSet fun i => emb ∘ c i) →
      ∃ a : Canon.CutVertex g T.carrier, (∀ i, (a.curve i).range = range (d ∘ c i)) ∧
        ∀ i, IsEmbedding (d ∘ c i) := by
    intro c hs hdis hcon
    have hsm : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d ∘ c i) := fun i => by
      obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
        (PointedDiagram.isSmoothEmbedding_lift hC (c := c i) (fun _ => rfl) (hs i))
      refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
        ⟨d.contMDiff.comp h₁, d.injective.comp h₂, fun x => ?_⟩
      rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
        (h₁.mdifferentiable (by simp) _), ← d.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (d.mfderivToContinuousLinearEquiv (by simp) (c i x)).injective.comp (h₃ x)
    have himg : range (fun x => emb (d.symm x)) = H₁ ∩ H₂ := by
      rw [← hC.range_eq]; exact d.symm.surjective.range_comp _
    have hc' : IsConnected (⋃ i, range (d ∘ c i))ᶜ := by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := hcon.nonempty
        obtain ⟨x, rfl⟩ := hC.range_eq.ge hy.1
        refine ⟨d x, fun hx => hy.2 ?_⟩
        obtain ⟨i, s, hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨i, s, congrArg emb (d.injective hi)⟩
      · refine (hC.isEmbedding.comp d.symm.toHomeomorph.isEmbedding).isInducing
          |>.isPreconnected_image.1 ?_
        convert hcon.isPreconnected using 1
        show (fun x => emb (d.symm x)) '' _ = _
        rw [image_compl_eq_range_sdiff_image (f := fun x => emb (d.symm x))
          fun x y hxy => d.symm.injective (hC.isEmbedding.injective hxy), image_iUnion]
        refine congrArg₂ (· \ ·) himg (iUnion_congr fun i => ?_)
        rw [← range_comp]
        exact congrArg range (funext fun s => congrArg emb (d.symm_apply_apply _))
    obtain ⟨a, ha⟩ := Surface.exists_cutVertex_of_circles hT (Diffeomorph.refl (𝓡 2) T.carrier ∞)
      hsm (fun i j hij => by
        simp only [range_comp d]
        exact disjoint_image_of_injective d.injective (disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ =>
          disjoint_left.1 (hdis hij) ⟨s, rfl⟩ ⟨t, congrArg emb (ht.trans hs.symm)⟩)) hc'
    exact ⟨a, fun i => (ha i).trans (image_id _), fun i => (hsm i).isEmbedding⟩
  obtain ⟨a, ha, hae⟩ := hcirc lo hdia.lower_isSmoothEmbedding hP.lower_disjoint
    hP.isHeegaardDiagram.lower_connected
  obtain ⟨b, hb, hbe⟩ := hcirc up hdia.upper_isSmoothEmbedding hP.upper_disjoint
    hP.isHeegaardDiagram.upper_connected
  obtain ⟨M', H, m, Ψ, φ, e, e', hΨ, hΨU, hΨV, he, he'⟩ := exists_flow_of_cutVertices a b
    hιs hιe hιd (h.image Φ.symm.toHomeomorph) hιr ha hb hae hbe
    (fun i => by
      obtain ⟨F, hF, hFU, -, hFb⟩ := hP.lower_bounds i
      exact ⟨⟨fun z => ⟨Φ.symm (F z), mem_image_of_mem _ (hFU (mem_range_self z))⟩,
        (Φ.symm.continuous.comp hF.continuous).subtype_mk _⟩, fun z s hz =>
          (congrArg Φ.symm (hFb z s hz)).trans (by simp [ι])⟩)
    (fun i => by
      obtain ⟨F, hF, hFU, -, hFb⟩ := hP.upper_bounds i
      exact ⟨⟨fun z => ⟨Φ.symm (F z), mem_image_of_mem _ (hFU (mem_range_self z))⟩,
        (Φ.symm.continuous.comp hF.continuous).subtype_mk _⟩, fun z s hz =>
          (congrArg Φ.symm (hFb z s hz)).trans (by simp [ι])⟩)
  have hs : ∀ H : Set M, Φ '' (Φ.symm.toHomeomorph '' H) = H := fun H =>
    (image_image _ _ _).trans ((image_congr fun x _ => Φ.apply_symm_apply x).trans (image_id _))
  refine ⟨M', H, m, Ψ.trans Φ, d.trans φ, e, e', fun p => ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · exact (congrArg Φ (hΨ (d p))).trans (by simp [ι])
  · rw [← hs H₁, ← hΨU, image_image]
    rfl
  · rw [← hs H₂, ← hΨV, image_image]
    rfl
  · rw [← he, range_comp, image_image]
    rfl
  · rw [← he', range_comp, image_image]
    rfl

/-- **Compatible fields exist**: every complex diagram with one basepoint has one. -/
theorem exists_isCompatibleField_of_isComplexHeegaardDiagram
    (hdia : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => emb ∘ lo i) (fun i => emb ∘ up i) z
      emb) :
    ∃ w, IsCompatibleField H₁ H₂ (fun i => emb ∘ lo i) (fun i => emb ∘ up i) w := by
  obtain ⟨N, H, m, Φ, φ, e, e', hΦ, hΦU, hΦV, he, he'⟩ := exists_heegaardFlow hdia
  have key := isCompatibleField_middleSurface m
    (α := fun i z => m.collar (φ (lo i z), 0)) (β := fun i z => m.collar (φ (up i z), 0)) e e'
    (fun i => by rw [← he, ← range_comp, ← range_comp]; rfl)
    (fun i => by rw [← he', ← range_comp, ← range_comp]; rfl)
  refine ⟨Manifold.pushField (𝓡 3) (𝓡 3) Φ H.field, ?_⟩
  have h' := isCompatibleField_pushField Φ key
  have hc : ∀ γ : Fin (g + 1 - 1) → Circle → S,
      (fun i => Φ ∘ fun z => m.collar (φ (γ i z), 0)) = fun i => emb ∘ γ i := fun γ =>
    funext fun i => funext fun z => hΦ _
  simpa only [hΦU, hΦV, hc] using h'

/-- **Compatible fields exist**: every diagram with analytic data has one. -/
theorem exists_isCompatibleField (D : AnalyticDiagram o) :
    ∃ w, IsCompatibleField D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) w :=
  exists_isCompatibleField_of_isComplexHeegaardDiagram D.isDiagram

end FloerAnalysis.SpinClass
