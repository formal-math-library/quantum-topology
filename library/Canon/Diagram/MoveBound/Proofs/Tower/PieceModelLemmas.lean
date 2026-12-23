/-
Lemmas on a piece and its image in the model.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PiecePush
import Canon.Diagram.MoveBound.Proofs.Tower.PieceSideMap
import Canon.Diagram.MoveBound.Proofs.Tower.PieceTori

/-!
# A hyperbolic piece and its image

Facts used for the maps of a hyperbolic piece and of its image into one model: the bound, the lifts
of the boundary tori, the coned piece on the image and the images of the frontiers.

## Main results

* `LowDimensionalTopology.Tower.hyperbolicModel_bound`: the bound.
* `LowDimensionalTopology.Tower.exists_boundary_lift`: the lift of a boundary torus.
* `LowDimensionalTopology.Tower.exists_conedImage`: the coned piece on the image.
-/

open Set Topology TopManifold Diagram Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
  AbstractSimplicialComplex Complex
open scoped MatrixGroups Pointwise

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

/-- A preconnected set in finitely many disjoint closed sets is in one of them. -/
theorem subset_of_isPreconnected_of_mem {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {U : ι → Set α} (hU : ∀ i, IsClosed (U i))
    (hdisj : Pairwise fun i i' => Disjoint (U i) (U i')) {s : Set α} (hs : IsPreconnected s)
    (hsub : s ⊆ ⋃ i, U i) {i : ι} {x : α} (hx : x ∈ s) (hxi : x ∈ U i) : s ⊆ U i := by
  intro y hy
  by_contra hyi
  obtain ⟨i', hi'⟩ := mem_iUnion.1 (hsub hy)
  obtain ⟨w, -, hwi, hwr⟩ := isPreconnected_closed_iff.1 hs (U i) (⋃ j : {j // j ≠ i}, U j.1)
    (hU i) (isClosed_iUnion_of_finite fun j => hU j.1)
    (fun w hw => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hw)
      rcases eq_or_ne j i with rfl | h
      exacts [Or.inl hj, Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)])
    ⟨x, hx, hxi⟩ ⟨y, hy, mem_iUnion.2 ⟨⟨i', fun h => hyi (h ▸ hi')⟩, hi'⟩⟩
  obtain ⟨⟨j, hj⟩, hwj⟩ := mem_iUnion.1 hwr
  exact disjoint_left.1 (hdisj hj) hwj hwi

/-- A set whose image is a union of some cells of the image of another lies in that one. -/
theorem subset_of_image_eq_biUnion {α β ι : Type*} {f : α → β} (hf : Function.Injective f)
    {L Y : Set α} {s s' : Finset ι} {Z : ι → Set β} (hs : s' ⊆ s) (hY : f '' Y = ⋃ i ∈ s, Z i)
    (hL : f '' L = ⋃ i ∈ s', Z i) : L ⊆ Y :=
  (image_subset_image_iff hf).1 (hY ▸ hL ▸ biUnion_subset_biUnion_left hs)

/-- The parts of a bound on the maps of a piece are below it. -/
theorem modelMaps_bound {a u v t t' N x Nb : ℕ} (hNb : Nb = a * (t + t' + 1) + u + v + t + N) :
    a * t ≤ Nb ∧ a * t' ≤ Nb ∧ u ≤ Nb ∧ v ≤ Nb ∧ t ≤ Nb ∧ N ≤ Nb ∧
      a ≤ iteratedExp 16 (Nb + x + 10) := by
  have h := Nat.le_mul_of_pos_right a (show 0 < t + t' + 1 by omega)
  have h₁ := Nat.mul_le_mul_left a (show t ≤ t + t' + 1 by omega)
  have h₂ := Nat.mul_le_mul_left a (show t' ≤ t + t' + 1 by omega)
  have := self_le_iteratedExp 16 (Nb + x + 10)
  omega

/-- The bound on the model and the maps of a piece. -/
theorem hyperbolicModel_bound {x N T T' k n n' M : ℕ} (hx : 10 ≤ x) (hN : N ≤ x)
    (hT : T ≤ (128 * x + 4) ^ 12) (hT' : T' ≤ (128 * x + 4) ^ 12) (hk : k ≤ 4 * T)
    (hn : n ≤ 4 * T + k) (hn' : n' ≤ 4 * T' + k) :
    let D := iteratedExp 40 (T + T' + N + 10)
    let Nc := iteratedExp 3 (D + 8 * (n + n' + 2) * D + 10)
    M ≤ 2 ^ ((n + 4) ^ 4 * 2 ^ Nc * (Nc + 4)) →
    let Nb := iteratedExp 10 (n + n' + Nc + M + 8) * (T + T' + 1) + iteratedExp 9 (8 * M + 10) +
      iteratedExp 8 (T + 10) + T + N
    M ≤ iteratedExp 200 x ∧ 100 * (M + 1) ^ 8 ≤ iteratedExp 200 x ∧
      iteratedExp 9 (n + n' + iteratedExp 16 (Nb + M + 10) + T + T' + 8) ≤ iteratedExp 200 x := by
  intro D Nc hM Nb
  have hx0 : 0 < x := by omega
  have up : ∀ {a i} (j), a ≤ iteratedExp i x → i ≤ j → a ≤ iteratedExp j x := fun _ ha hij =>
    ha.trans (iteratedExp_le_iteratedExp hij le_rfl)
  have small : ∀ {a} (j), a ≤ 1024 ∨ a ≤ x → 1 ≤ j → a ≤ iteratedExp j x := fun j ha hj => by
    refine up j (i := 1) ?_ hj
    rw [iteratedExp_succ, iteratedExp_zero]
    rcases ha with h | h
    · exact h.trans ((Nat.pow_le_pow_right two_pos hx).trans' (by norm_num))
    · exact h.trans Nat.lt_two_pow_self.le
  have add : ∀ {a b i} (j), a ≤ iteratedExp i x → b ≤ iteratedExp i x → i + 1 ≤ j →
      a + b ≤ iteratedExp j x := fun {a b i} j ha hb hj => by
    refine up j (i := i + 1) ?_ hj
    have := two_mul_iteratedExp_le i hx0
    omega
  have mul : ∀ {a b i} (j), a ≤ iteratedExp i x → b ≤ iteratedExp i x → i + 2 ≤ j →
      a * b ≤ iteratedExp j x := fun j ha hb hj => up j (iteratedExp_mul_le hx0 ha hb) hj
  have pow : ∀ {a b i} (j), a ≤ iteratedExp i x → b ≤ iteratedExp i x → i + 3 ≤ j →
      a ^ b ≤ iteratedExp j x := fun j ha hb hj => up j (iteratedExp_pow_le hx0 ha hb) hj
  have exp : ∀ {a i} (m j), a ≤ iteratedExp i x → m + i ≤ j →
      iteratedExp m a ≤ iteratedExp j x := fun m j ha hj =>
    up j ((iteratedExp_mono_right m ha).trans_eq (iteratedExp_add m _ x).symm) hj
  have hTe : ∀ {a}, a ≤ (128 * x + 4) ^ 12 → a ≤ iteratedExp 10 x := fun ha =>
    ha.trans (pow 10 (add 4 (mul 3 (small 1 (.inl (by norm_num)) le_rfl)
      (small 1 (.inr le_rfl) le_rfl) (by omega)) (small 3 (.inl (by norm_num)) (by omega))
      (by omega)) (small 4 (.inl (by norm_num)) (by omega)) (by omega))
  have hkT : k ≤ iteratedExp 12 x :=
    hk.trans (mul 12 (small 10 (.inl (by norm_num)) (by omega)) (hTe hT) (by omega))
  have hne : ∀ {m a}, a ≤ (128 * x + 4) ^ 12 → m ≤ 4 * a + k → m ≤ iteratedExp 13 x :=
    fun ha hm => hm.trans (add 13
      (mul 12 (small 10 (.inl (by norm_num)) (by omega)) (hTe ha) (by omega)) hkT (by omega))
  have hD : D ≤ iteratedExp 55 x :=
    exp 40 55 (add 13 (add 12 (add 11 (hTe hT) (hTe hT') (by omega))
      (small 11 (.inr hN) (by omega)) (by omega)) (small 12 (.inl (by norm_num)) (by omega))
      (by omega)) (by omega)
  have hNc : Nc ≤ iteratedExp 64 x :=
    exp 3 64 (add 60 (add 59 (up 58 hD (by omega))
      (mul 58 (mul 55 (small 16 (.inl (by norm_num)) (by omega))
        (add 16 (add 15 (up 14 (hne hT hn) (by omega)) (up 14 (hne hT' hn') (by omega))
          (by omega)) (small 15 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)) hD
        (by omega)) (by omega)) (small 59 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)
  have hMe : M ≤ iteratedExp 75 x := by
    refine hM.trans (pow 75 (small 72 (.inl (by norm_num)) (by omega))
      (mul 72 (mul 70 (i := 67) ?_ ?_ (by omega))
        (up 70 (add 65 hNc (small 64 (.inl (by norm_num)) (by omega)) (by omega)) (by omega))
        (by omega)) (by omega))
    · exact pow 67 (up 64 (add 14 (hne hT hn) (small 13 (.inl (by norm_num)) (by omega))
        (by omega)) (by omega)) (small 64 (.inl (by norm_num)) (by omega)) (by omega)
    · exact pow 67 (small 64 (.inl (by norm_num)) (by omega)) hNc (by omega)
  have hNb : Nb ≤ iteratedExp 100 x := by
    have h1 : iteratedExp 10 (n + n' + Nc + M + 8) * (T + T' + 1) ≤ iteratedExp 94 x :=
      mul 94 (exp 10 90 (add 80 (add 79 (add 76 (add 75 (up 74 (hne hT hn) (by omega))
          (up 74 (hne hT' hn') (by omega)) (by omega)) (up 75 hNc (by omega)) (by omega))
          (up 76 hMe (by omega)) (by omega)) (small 79 (.inl (by norm_num)) (by omega))
          (by omega)) (by omega))
        (up 90 (add 12 (add 11 (hTe hT) (hTe hT') (by omega))
          (small 11 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)) (by omega)
    have h2 : iteratedExp 9 (8 * M + 10) ≤ iteratedExp 94 x :=
      exp 9 94 (add 78 (mul 77 (small 75 (.inl (by norm_num)) (by omega)) hMe (by omega))
        (small 77 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)
    have h3 : iteratedExp 8 (T + 10) ≤ iteratedExp 95 x :=
      exp 8 95 (add 11 (hTe hT) (small 10 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)
    exact add 100 (add 97 (add 96 (add 95 h1 h2 (by omega)) h3 (by omega))
      (up 96 (hTe hT) (by omega)) (by omega)) (small 97 (.inr hN) (by omega)) (by omega)
  refine ⟨up 200 hMe (by omega), ?_, ?_⟩
  · exact mul 200 (small 90 (.inl (by norm_num)) (by omega))
      (pow 90 (add 80 hMe (small 75 (.inl (by norm_num)) (by omega)) (by omega))
        (small 80 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)
  · have h16 : iteratedExp 16 (Nb + M + 10) ≤ iteratedExp 120 x :=
      exp 16 120 (add 103 (add 101 hNb (up 100 hMe (by omega)) (by omega))
        (small 101 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)
    exact exp 9 200 (add 130 (add 129 (add 128 (add 127 (add 126 (up 120 (hne hT hn) (by omega))
      (up 120 (hne hT' hn') (by omega)) (by omega)) (up 126 h16 (by omega)) (by omega))
      (up 127 (hTe hT) (by omega)) (by omega)) (up 128 (hTe hT') (by omega)) (by omega))
      (small 129 (.inl (by norm_num)) (by omega)) (by omega)) (by omega)

/-- The lift of a boundary torus of a pushed piece. -/
theorem exists_boundary_lift {P : Set (EuclideanSpace ℝ (Fin 3))}
    {S : CompleteStructure ↥(univ \ boundary 3 P : Set P)} {k : ℕ} (C : CuspSystem S k)
    (j : C(P, ↥(univ \ boundary 3 P : Set P))) {xv : P → UpperHalfSpace}
    (hxv : ∀ v, S.proj (xv v) = j v) (hbd : ∀ y ∈ boundary 3 P, j y ∈ cuspRegion S C.g 1)
    {E : Fin k ≃ ConnectedComponents ↥(boundary 3 P)}
    (b : ∀ i, BoundaryPart (M := ↥P) (E i))
    (hloop : ∀ i, ∃ γ₀ γ₁ : Path (b i) (b i),
      LiftsTo S (γ₀.map (j.comp (boundaryPartIncl (E i))).continuous)
        (xv (boundaryPartIncl (E i) (b i))) (C.m i).1 ∧
      LiftsTo S (γ₁.map (j.comp (boundaryPartIncl (E i))).continuous)
        (xv (boundaryPartIncl (E i) (b i))) (C.l i).1) (i : Fin k)
    {U : Set (EuclideanSpace ℝ (Fin 3))} {N : ℕ} {cc : ℂ → EuclideanSpace ℝ (Fin 3)}
    {dd : EuclideanSpace ℝ (Fin 3) → ℂ} (hcc : IsTorusChart N U cc dd) (hUP : U ⊆ P)
    (hUb : ∀ y : P, y.1 ∈ U → y ∈ boundary 3 P) (ι : BoundaryPart (M := ↥P) (E i) ≃ₜ U)
    (hι : ∀ a, (ι a).1 = a.1.1.1) :
    ∃ (Lt : C(ℂ, UpperHalfSpace)) (π : ℤ × ℤ → S.Γ),
      (∀ w, S.proj (Lt w) = j ⟨cc w, hUP (hcc.apply_mem w)⟩) ∧
      (∀ w, Lt w ∈ highPart (C.g i) 1) ∧
      xv (boundaryPartIncl (E i) (b i)) ∈ highPart (C.g i) 1 ∧
      (∀ w (n : ℤ × ℤ), Lt (w + (n.1 + n.2 * I)) = (π n).1 (Lt w)) ∧
      ∀ (o : UpperHalfSpace) (γ : S.Γ),
        γ • labels (distanceForm S.Γ o) (cuspVector (C.g i)) =
          labels (distanceForm S.Γ o) (cuspVector (C.g i)) → ∃! n, π n = γ := by
  let f : C(↥U, ↥(univ \ boundary 3 P : Set P)) :=
    j.comp ⟨fun y => ⟨y.1, hUP y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hfι : ∀ a, f (ι a) = j (boundaryPartIncl (E i) a) := fun a =>
    congrArg j (Subtype.ext (hι a))
  obtain ⟨γ₀, γ₁, ⟨G₀, hG₀⟩, ⟨G₁, hG₁⟩⟩ := hloop i
  obtain ⟨Lt, hLt, hin, hp, π, hπ, huniq⟩ := exists_torus_lift C i hcc f
    (fun y => hbd _ (hUb ⟨y.1, hUP y.2⟩ y.2)) (v := ι (b i))
    (p := xv (boundaryPartIncl (E i) (b i)))
    ((hxv _).trans (hfι _).symm) (γ₀ := γ₀.map ι.continuous)
    (γ₁ := γ₁.map ι.continuous)
    ⟨G₀, fun s => (hG₀ s).trans (hfι _).symm⟩ ⟨G₁, fun s => (hG₁ s).trans (hfι _).symm⟩
  exact ⟨Lt, π, hLt, hin, hp, hπ, huniq⟩

/-- The coned piece on the image of a piece. -/
theorem exists_conedImage {P : Set (EuclideanSpace ℝ (Fin 3))}
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} (C : CuspSystem S k)
    (j : C(P, X)) {U : Fin k → Set (EuclideanSpace ℝ (Fin 3))} (hUP : ∀ i, U i ⊆ P)
    (hHUd : Pairwise fun i i' => Disjoint (H '' U i) (H '' U i'))
    (hUc : ∀ i, IsPreconnected (U i)) {T' : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT' : ∀ s ∈ T', s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T')
    (hint' : ∀ s ∈ T', ∀ u ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP' : H '' P = ⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hcomp' : ∀ i, ∀ y ∈ H '' U i, ∃ s ∈ T',
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ H '' U i ∧
        y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hregion : ∀ i (y : P), y.1 ∈ U i → j y ∈ S.proj '' highPart (C.g i) 1)
    {q₀ : UpperHalfSpace} {D : ℕ} (xv : P → UpperHalfSpace) (xv' : ↥(H '' P) → UpperHalfSpace)
    (hxv' : ∀ v, S.proj (xv' v) = j ((H.image P).symm v))
    (hedge' : ∀ s ∈ T', ∀ (u v : ↥(H '' P)) (γ : Path u v),
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ e : S.Γ, (∃ G : Path (xv' u) (e.1 (xv' v)),
          ∀ t, S.proj (G t) = j ((H.image P).symm (γ t))) ∧
        dist (e.1 q₀) q₀ ≤ D)
    (bP : Fin k → P) (hbPU : ∀ i, (bP i).1 ∈ U i)
    (hbhigh : ∀ i, xv (bP i) ∈ highPart (C.g i) 1) (dl : Fin k → S.Γ)
    (hd : ∀ i, xv' (H.image P (bP i)) = (dl i).1 (xv (bP i)))
    (hshift : ∀ i, ∃ p q : ℤ, dist ((dl i * (C.m i ^ p * C.l i ^ q)).1 q₀) q₀ ≤ D) :
    ∃ (n' : ℕ) (K : AbstractSimplicialComplex (Fin n')) (A : Finset (Fin n'))
      (vtx : Fin n' → EuclideanSpace ℝ (Fin 3)) (a : Fin k → Fin n')
      (bary : EuclideanSpace ℝ (Fin 3) → Fin n' → ℝ) (jc : (Fin n' → ℝ) → X)
      (σ : Finset (Fin n') → (Fin n' → ℝ) → UpperHalfSpace)
      (z : Finset (Fin n') → Fin n' → Fin 4 → ℝ),
      n' ≤ 4 * T'.card + k ∧
      IsConedPiece C q₀ ((n' + 2) * (2 * (D : ℝ))) (H '' P) T'
        (j.comp ⟨(H.image P).symm, (H.image P).symm.continuous⟩) (fun i => H '' U i) K A vtx a
        bary jc σ z := by
  let Himg : C(P, ↥(H '' P)) := ⟨H.image P, (H.image P).continuous⟩
  let Hs : C(↥(H '' P), P) := ⟨(H.image P).symm, (H.image P).symm.continuous⟩
  let jQ' := j.comp Hs
  have hregion' : ∀ i (y : ↥(H '' P)), y.1 ∈ H '' U i →
      jQ' y ∈ S.proj '' highPart (C.g i) 1 := fun i y hy => by
    refine hregion i (Hs y) ?_
    obtain ⟨w, hw, hwy⟩ := hy
    rwa [show (Hs y).1 = w from H.symm_apply_eq.2 hwy.symm]
  have hroot : ∀ i, ∃ v : ↥(H '' P), (∃ s ∈ T', v.1 ∈ s) ∧ v.1 ∈ H '' U i ∧
      ∃ δ : S.Γ, xv' v ∈ δ.1 '' highPart (C.g i) 1 ∧ dist (δ.1 q₀) q₀ ≤ 2 * (D : ℝ) := fun i => by
    obtain ⟨p, q, hpq⟩ := hshift i
    have hroot₀ : xv' (Himg (bP i)) ∈ (dl i * (C.m i ^ p * C.l i ^ q) : S.Γ).1 ''
        highPart (C.g i) 1 := by
      obtain ⟨w, hw, hwe⟩ := (image_highPart_of_lattice C i p q 1).symm ▸ hbhigh i
      exact ⟨w, hw, by
        rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hwe]
        exact (hd i).symm⟩
    obtain ⟨s, hs, hsub, hys⟩ := hcomp' i (Himg (bP i)).1 ⟨_, hbPU i, rfl⟩
    have hsQ : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ H '' P := fun w hw =>
      image_mono (hUP i) (hsub hw)
    obtain ⟨v, hv, δ, hδ, hδd⟩ := exists_vertex_root C hsQ jQ' xv'
      (fun u v γ hγ => hedge' s hs u v γ hγ) (fun y hy => hregion' i y (hsub hy)) _ hys hroot₀
    exact ⟨v, ⟨s, hs, hv⟩, hsub (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)), δ, hδ,
      hδd.trans (by linarith)⟩
  choose bP' hbv' hbPU' δ hδ hδd using hroot
  exact exists_conedPiece hT' hint' hP'
    (fun i => H '' U i) hHUd hcomp'
    (fun i => (hUc i).image H H.continuous.continuousOn) jQ' hregion' xv' hxv'
    (D := 2 * (D : ℝ)) (by positivity)
    (fun s hs u v γ hγ => by
      obtain ⟨e, hG, he⟩ := hedge' s hs u v γ hγ
      exact ⟨e, hG, he.trans (by linarith)⟩) bP' hbv' hbPU' δ hδ hδd

/-- The interior of a piece with a complete structure is connected. -/
theorem isConnected_interior_of_completeStructure {P : Set (EuclideanSpace ℝ (Fin 3))}
    (S : CompleteStructure ↥(univ \ boundary 3 P : Set P))
    (hXint : Subtype.val '' (univ \ boundary 3 P : Set P) = interior P) :
    IsConnected (interior P) := by
  have h := isConnected_range (f := fun p : UpperHalfSpace => ((S.proj p).1 : P).1)
    (continuous_subtype_val.comp (continuous_subtype_val.comp S.proj_continuous))
  convert h using 1
  rw [← hXint]
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr⟩ := S.proj_surj ⟨y, hy⟩
    exact ⟨r, by simp only [hr]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, (S.proj r).2, rfl⟩

/-- The image of a set in the model, read in coordinates. -/
theorem image_eq_image_model {P : Set (EuclideanSpace ℝ (Fin 3))} {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {Y : Set V} (Θ : P ≃ₜ Y) (L : V ≃L[ℝ] W) {F : EuclideanSpace ℝ (Fin 3) → W}
    {A : Set (EuclideanSpace ℝ (Fin 3))} {W₀ : Set Y} (hF : F '' A = L '' (Subtype.val '' W₀))
    (hΘ : Θ '' (Subtype.val ⁻¹' A) = W₀) :
    F '' A = Subtype.val '' ((Θ.trans (L.toHomeomorph.image Y)) '' (Subtype.val ⁻¹' A)) := by
  rw [hF, ← hΘ]
  simp only [image_image]
  rfl

/-- The homeomorphism carried to the image of a piece carries the frontier likewise. -/
theorem image_symm_trans_frontier {P : Set (EuclideanSpace ℝ (Fin 3))}
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) {V : Type*} [TopologicalSpace V]
    (Ψ : P ≃ₜ V) :
    ((H.image P).symm.trans Ψ) '' (Subtype.val ⁻¹' frontier (H '' P)) =
      Ψ '' (Subtype.val ⁻¹' frontier P) := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(H.image P).symm y, ?_, rfl⟩
    rw [mem_preimage, ← H.image_frontier] at hy
    obtain ⟨u, hu, hue⟩ := hy
    rwa [mem_preimage, show ((H.image P).symm y).1 = u from H.symm_apply_eq.2 hue.symm]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨H.image P y, by rw [mem_preimage, ← H.image_frontier]; exact ⟨_, hy, rfl⟩,
      congrArg Ψ ((H.image P).symm_apply_apply y)⟩

end LowDimensionalTopology.Tower
