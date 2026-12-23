/-
The tree of a surface tubed along a strand that compresses with some strands filled.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.CappedInfinite
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.CirclePiece
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandFrame
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Strands
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.SideManifold
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Standard
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.NoRoot

/-!
# The tree of a compressing tube

With the strands `L` of the first piece filled, let the surface be injective and the surface tubed
along a further strand `i` not.  Then the group of the first piece with `L` filled acts on a tree
with free edges in which the group of the tubed surface keeps a connected part and its circle
moves all of it, this circle is no proper power, and the surface stays injective with the strand
`i` filled as well; the circles left fix vertices of the part.  The base point is taken away from
the torus.

## Main results

* `CyclicSurgery.Split.exists_tubeTree_of_far`
-/

open Set Function Metric Topology Real MulAction FundamentalGroup Canon
open TreeSpelling TreeAction
open scoped Manifold ContDiff NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

open TubedPosition.SolidParam

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (h₁ : IsPathConnected S.pieceOne)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (hx₀ : ∀ q, S.collar q = (x₀ : M) → 2 ≤ q.2)

include hor hbd h₁ hflat hx₀ in
/-- **The tree of a compressing tube.** -/
theorem exists_tubeTree_of_far {L : Finset ℕ} (hL : L ⊆ Finset.range S.num) {i : ℕ}
    (hi : i < S.num) (hiL : i ∉ L)
    (hF : (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
      (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles L))
    (hn : ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
      (S.tubedHomOne x₀ i) ≤ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L)) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)) V)
      (T : SimpleGraph V) (W : Set V) (u v : V),
      let F := (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles L))).comp (S.tubedHomOne x₀ i)
      IsFreeOnEdges (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)) T ∧
      (T.induce W).Preconnected ∧ (∀ γ ∈ F.range, ∀ z ∈ W, γ • z ∈ W) ∧
      T.Adj u v ∧ u ∈ W ∧ v ∈ W ∧
      (∀ ⦃x y⦄, T.Adj x y → ∃ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L),
        s(γ • u, γ • v) = s(x, y)) ∧
      (∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W →
        ∀ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
          S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L),
          γ • x ∈ W → γ • y ∈ W → γ ∈ F.range) ∧
      (∀ z ∈ W, IsLocallyIndicable (stabilizer F.range z)) ∧
      (∀ y, RepresentsLoop y (S.surfaceCircle (2 * i + 1)) → ∀ z ∈ W,
        F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ y) • z ≠ z) ∧
      (¬ Surface.IsOfType S.surface 0 (2 * S.num) 0 →
        ∀ y, RepresentsLoop y (S.surfaceCircle (2 * i + 1)) → ∀ r ∈ F.range, ∀ k : ℕ,
        QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L))
          (S.surfaceHomOne x₀ y) = r ^ k → k ≤ 1) ∧
      (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles (insert i L))).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles (insert i L)) ∧
      ∀ k ∈ filledCircles (Finset.range S.num \ insert i L), ∀ y,
        RepresentsLoop y (S.surfaceCircle k) →
          ∃ z ∈ W, F (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ y) • z = z := by
  classical
  have := hor.1.t2Space
  have hsurf : IsPathConnected S.surface := isPathConnected_iff_pathConnectedSpace.2 ‹_›
  have := isPathConnected_iff_pathConnectedSpace.1 h₁
  have := isPathConnected_iff_pathConnectedSpace.1 (S.isPathConnected_tubedAt hsurf (2 * i + 1))
  obtain ⟨W, _, j, P, E, hW2, hWc, hWs, hW, hWor, hjc, hnum, hone, htwo, -, hpos, hflatW⟩ :=
    S.exists_standard_position hor hbd hflat
  have hj := hjc.isEmbedding
  have hP : P.surface = j '' S.surface := by
    rw [TubedPosition.surface, hone, htwo, ← image_inter hj.injective]; rfl
  have hpn := P.num_pos
  -- the strands
  let K := Finset.range P.num \ insert i L
  let J := insert i L
  have hiP : i ∈ Finset.range P.num := Finset.mem_range.2 (hnum ▸ hi)
  have hLP : L ⊆ Finset.range P.num := hnum ▸ hL
  have hJ : J ⊆ Finset.range P.num := Finset.insert_subset hiP hLP
  have hK : K ⊆ Finset.range P.num := Finset.sdiff_subset
  have hLK : Disjoint L K := (Finset.disjoint_sdiff).mono_left (Finset.subset_insert i L)
  have hJK : Disjoint J K := Finset.disjoint_sdiff
  have hiK : i ∉ K := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self i L)
  have hR' : insert i K ⊆ Finset.range P.num := Finset.insert_subset hiP hK
  have hLR : Disjoint L (insert i K) := Finset.disjoint_insert_right.2 ⟨hiL, hLK⟩
  have hall : J ∪ K = Finset.range P.num := Finset.union_sdiff_of_subset hJ
  let arcsOf := strandArcs P.num
  have hUC : arcsOf J ∪ arcsOf K = negAngles P.num := by
    rw [← strandArcs_union, hall, strandArcs_range hpn]
  have hUR : arcsOf L ∪ arcsOf (insert i K) = arcsOf J ∪ arcsOf K := by
    rw [← strandArcs_union, ← strandArcs_union, Finset.union_insert, ← Finset.insert_union]
  have hUi : (arcsOf L ∪ arcsOf K) ∪ arcsOf {i} = arcsOf J ∪ arcsOf K := by
    rw [← strandArcs_union, ← strandArcs_union, ← strandArcs_union]
    congr 1
    ext; simp [J]
  have hUT : negAngles P.num \ (arcsOf L ∪ arcsOf K) = arc P.num (2 * i + 1) := by
    rw [← strandArcs_union, negAngles_diff_strandArcs hpn (Finset.union_subset hLP hK),
      ← strandArcs_singleton]
    congr 1
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_range, K,
      Finset.mem_insert, not_or, not_and, not_not]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_contra hne
      exact h2 (h3 h1 hne)
    · rintro rfl
      exact ⟨hnum ▸ hi, hiL, fun _ h => absurd rfl h⟩
  have hUC' : IsArcs P.num (arcsOf J ∪ arcsOf K) :=
    (isArcs_strandArcs hpn J).union (isArcs_strandArcs hpn K)
  -- the two sides
  obtain ⟨N, _, _, _, _, _, T, ΦT, Q, Ls, z, -, ψ, hQ, hT, hz, -, -, hψ⟩ :=
    exists_strands_side E hW hWor hflatW hnum hj hone htwo hpos x₀ hx₀ hLP hK hLK
  obtain ⟨N', _, _, _, _, _, C, ΦC, Pc, Ls', z', ι', ψ', hPc, hC, hz', hι'b, hι's, hψ'⟩ :=
    exists_strands_side E hW hWor hflatW hnum hj hone htwo hpos x₀ hx₀ hJ hK hJK
  -- the discs at the centres
  let R : Set C.carrier := {p | (ΦC p : W) ∈ E.centres (arcsOf (insert i K))}
  obtain ⟨d, hd, hd0, hdR, hdis, hdhat⟩ := E.exists_capDiscs hW hflatW hUC'
    (B := arcsOf (insert i K)) (hUR ▸ subset_union_right) ΦC (R := R) fun _ => Iff.rfl
  have hangle : ∀ {A : Finset ℕ} {k : ℕ}, k ∈ filledCircles A →
      Circle.exp (π * k / P.num) ∈ caps P (arcsOf A) := fun {A k} h =>
    mem_caps_strandArcs.2 ⟨k, h, rfl⟩
  have hcmem : ∀ {A : Finset ℕ} {y : W}, y ∈ E.centres (arcsOf A) ↔
      ∃ k ∈ filledCircles A, y = E.hat (0, Circle.exp (π * k / P.num)) := fun {A y} => by
    constructor
    · rintro ⟨⟨w, θ⟩, ⟨rfl : w = 0, hθ⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := mem_caps_strandArcs.1 hθ
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(0, _), ⟨mem_singleton 0, hangle hk⟩, rfl⟩
  have hfi : ∀ {k : ℕ}, k ∈ filledCircles (insert i K) ↔
      (k = 2 * i + 1 ∨ k = 2 * i + 2) ∨ k ∈ filledCircles K := fun {k} => by
    simp [filledCircles, or_and_right, exists_or]
  have hJsub : ∀ {k : ℕ}, k ∈ filledCircles (insert i K) →
      Circle.exp (π * k / P.num) ∈ caps P (arcsOf J ∪ arcsOf K) := fun {k} hk =>
    ⟨hUR ▸ Or.inr (hangle hk).1, (hangle hk).2⟩
  let centre : ∀ k ∈ filledCircles (insert i K), C.carrier := fun k hk =>
    ΦC.symm ⟨_, E.hat_cap_mem_stageSurface (hJsub hk) 0⟩
  have hcΦ : ∀ k hk, (ΦC (centre k hk) : W) = E.hat (0, Circle.exp (π * k / P.num)) :=
    fun k hk => by simp [centre]
  have hka : 2 * i + 1 ∈ filledCircles (insert i K) := hfi.2 (.inl (.inl rfl))
  have hkb : 2 * i + 2 ∈ filledCircles (insert i K) := hfi.2 (.inl (.inr rfl))
  let a := centre _ hka
  let b := centre _ hkb
  -- the angles of the strand are apart from the others
  have hdiK : Disjoint (arcsOf {i}) (arcsOf K) :=
    disjoint_strandArcs hpn (Finset.singleton_subset_iff.2 hiP) hK
      (Finset.disjoint_singleton_left.2 hiK)
  have hkK : ∀ {k k' : ℕ}, k ∈ filledCircles {i} → k' ∈ filledCircles K →
      E.hat (0, Circle.exp (π * k / P.num)) ≠ E.hat (0, Circle.exp (π * k' / P.num)) :=
    fun {k k'} hk hk' e => disjoint_left.1 hdiK (hangle hk).1 (by
      rw [show Circle.exp (π * k / P.num) = Circle.exp (π * k' / P.num) from
        congrArg Prod.snd (E.isOpenEmbedding_hat.injective e)]
      exact (hangle hk').1)
  have hia : 2 * i + 1 ∈ filledCircles {i} := ⟨i, Finset.mem_singleton_self i, .inl rfl⟩
  have hib : 2 * i + 2 ∈ filledCircles {i} := ⟨i, Finset.mem_singleton_self i, .inr rfl⟩
  have haP : a ∉ Pc := fun h => by
    obtain ⟨k, hk, e⟩ := hcmem.1 ((hPc a).1 h)
    exact hkK hia hk ((hcΦ _ hka).symm.trans e)
  have hbP : b ∉ Pc := fun h => by
    obtain ⟨k, hk, e⟩ := hcmem.1 ((hPc b).1 h)
    exact hkK hib hk ((hcΦ _ hkb).symm.trans e)
  have hRdef : R = insert a (insert b Pc) := by
    ext p
    rw [show p ∈ R ↔ (ΦC p : W) ∈ E.centres (arcsOf (insert i K)) from Iff.rfl, hcmem]
    constructor
    · rintro ⟨k, hk, e⟩
      rcases hfi.1 hk with (rfl | rfl) | hk'
      · exact .inl (ΦC.injective (Subtype.ext (e.trans (hcΦ _ hk).symm)))
      · exact .inr (.inl (ΦC.injective (Subtype.ext (e.trans (hcΦ _ hk).symm))))
      · exact .inr (.inr ((hPc p).2 (hcmem.2 ⟨k, hk', e⟩)))
    · rintro (rfl | rfl | h)
      · exact ⟨_, hka, hcΦ _ hka⟩
      · exact ⟨_, hkb, hcΦ _ hkb⟩
      · obtain ⟨k, hk, e⟩ := hcmem.1 ((hPc p).1 h)
        exact ⟨k, hfi.2 (.inr hk), e⟩
  have hPR : Pc ⊆ R := hRdef ▸ (subset_insert _ _).trans (subset_insert _ _)
  -- the map to the tubed surface
  obtain ⟨e₀, he₀, he₀b⟩ := E.exists_retract_discs hW hflatW (A := arcsOf L ∪ arcsOf K)
    (B := arcsOf {i}) (hUi ▸ hUC')
  have hdom : ∀ p : ({a, b}ᶜ : Set C.carrier), (ΦC p : W) ∈
      E.stageSurface (arcsOf L ∪ arcsOf K ∪ arcsOf {i}) \ E.centres (arcsOf {i}) := by
    rintro ⟨p, hp⟩
    refine ⟨by rw [hUi]; exact (ΦC p).2, fun h => hp ?_⟩
    obtain ⟨k, ⟨i', hi', hk⟩, e⟩ := hcmem.1 h
    obtain rfl := Finset.mem_singleton.1 hi'
    rcases hk with rfl | rfl
    · exact .inl (ΦC.injective (Subtype.ext (e.trans (hcΦ _ hka).symm)))
    · exact .inr (ΦC.injective (Subtype.ext (e.trans (hcΦ _ hkb).symm)))
  let e : C(({a, b}ᶜ : Set C.carrier), T.carrier) :=
    ⟨fun p => ΦT.symm (e₀ ⟨ΦC p, hdom p⟩), ΦT.symm.continuous.comp (e₀.continuous.comp
      ((continuous_subtype_val.comp (ΦC.continuous.comp continuous_subtype_val)).subtype_mk _))⟩
  have heK : ∀ (p : ({a, b}ᶜ : Set C.carrier)) {k : ℕ}, k ∈ filledCircles K →
      (ΦC p : W) = E.hat (0, Circle.exp (π * k / P.num)) → (ΦT (e p) : W) = (ΦC p : W) :=
    fun p k hk hp => by
      show (ΦT (ΦT.symm _) : W) = _
      rw [Homeomorph.apply_symm_apply]
      refine he₀ _ ?_
      rintro ⟨⟨w, θ⟩, ⟨-, hθ⟩, he⟩
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (E.isOpenEmbedding_hat.injective (he.trans hp))
      exact disjoint_left.1 hdiK hθ.1 (hangle hk).1
  have heP : ∀ p : ({a, b}ᶜ : Set C.carrier), (p : C.carrier) ∈ Pc → e p ∈ Q := fun p hp => by
    obtain ⟨k, hk, hp'⟩ := hcmem.1 ((hPc p).1 hp)
    rw [hQ, heK p hk hp']
    exact hcmem.2 ⟨k, hk, hp'⟩
  have hQe : ∀ q ∈ Q, ∃ p : ({a, b}ᶜ : Set C.carrier), (p : C.carrier) ∈ Pc ∧ e p = q := by
    intro q hq
    obtain ⟨k, hk, hq'⟩ := hcmem.1 ((hQ q).1 hq)
    let p := centre k (hfi.2 (.inr hk))
    have hp : p ∈ Pc := (hPc p).2 (hcmem.2 ⟨k, hk, hcΦ k (hfi.2 (.inr hk))⟩)
    have hpab : p ∈ ({a, b}ᶜ : Set C.carrier) := by
      rintro (h | h)
      exacts [haP (h ▸ hp), hbP (h ▸ hp)]
    exact ⟨⟨p, hpab⟩, hp, ΦT.injective (Subtype.ext
      ((heK ⟨p, hpab⟩ hk (hcΦ k (hfi.2 (.inr hk)))).trans
        ((hcΦ k (hfi.2 (.inr hk))).trans hq'.symm)))⟩
  have hab : ∀ p : (Rᶜ : Set C.carrier), (p : C.carrier) ∈ ({a, b}ᶜ : Set C.carrier) := fun p h =>
    p.2 (hRdef.ge (h.elim .inl fun h => .inr (.inl h)))
  have heQ : ∀ p : (Rᶜ : Set C.carrier), e ⟨p, hab p⟩ ∉ Q := fun p hp => by
    obtain ⟨k, hk, h⟩ := hcmem.1 ((hQ _).1 hp)
    simp only [e, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at h
    by_cases hball : (ΦC p : W) ∈ E.hat '' (ball 0 1 ×ˢ caps P (arcsOf {i}))
    · obtain ⟨⟨w, θ⟩, ⟨hw, -⟩, he⟩ := he₀b ⟨ΦC p, hdom ⟨p, hab p⟩⟩ hball
      have h0 := congrArg Prod.fst (E.isOpenEmbedding_hat.injective (he.trans h))
      exact one_ne_zero ((mem_sphere_zero_iff_norm.1 hw).symm.trans
        ((congrArg norm h0).trans norm_zero))
    · exact p.2 (hcmem.2 ⟨k, hfi.2 (.inr hk), (he₀ _ hball).symm.trans h⟩)
  let eR : C((Rᶜ : Set C.carrier), (Qᶜ : Set T.carrier)) :=
    ⟨fun p => ⟨e ⟨p, hab p⟩, heQ p⟩,
      (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  -- the surfaces off the discs
  have hYs : j '' S.surface = E.stageSurface (arcsOf L ∪ arcsOf (insert i K)) \
      E.hat '' (ball 0 1 ×ˢ caps P (arcsOf L ∪ arcsOf (insert i K))) := by
    rw [E.stageSurface_diff_balls, hUR, hUC, Set.sdiff_self, hP]
    simp [TubedPosition.SolidParam.band]
  have hYJ : j '' S.surface = E.stageSurface (arcsOf J ∪ arcsOf K) \
      E.hat '' (ball 0 1 ×ˢ caps P (arcsOf J ∪ arcsOf K)) := hUR ▸ hYs
  have hYt : j '' S.tubedAt (2 * i + 1) = E.stageSurface (arcsOf L ∪ arcsOf K) \
      E.hat '' (ball 0 1 ×ˢ caps P (arcsOf L ∪ arcsOf K)) := by
    rw [E.stageSurface_diff_balls, hUT, E.band_arc S hnum hpos, hP, Split.tubedAt, image_union]
  have hnoc : ∀ {U B : Set Circle} {y : W}, B ⊆ U → y ∉ E.hat '' (ball 0 1 ×ˢ caps P U) →
      y ∉ E.centres B := by
    rintro U B _ hBU hy ⟨⟨w, θ⟩, ⟨rfl : w = 0, hθ⟩, rfl⟩
    exact hy ⟨_, ⟨mem_ball_self one_pos, hBU hθ.1, hθ.2⟩, rfl⟩
  have hmemS : ∀ y : S.surface, j y ∈ E.stageSurface (arcsOf J ∪ arcsOf K) \
      E.hat '' (ball 0 1 ×ˢ caps P (arcsOf J ∪ arcsOf K)) := fun y =>
    hYJ.subset (mem_image_of_mem _ y.2)
  let sR : C(S.surface, (Rᶜ : Set C.carrier)) :=
    ⟨fun y => ⟨ΦC.symm ⟨j y, (hmemS y).1⟩, fun h => hnoc (hUR ▸ subset_union_right) (hmemS y).2
      (by simpa [R] using h)⟩,
      (ΦC.symm.continuous.comp
        ((hj.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have hsR : ∀ y, (ΦC (sR y) : W) = j y := fun y => by simp [sR]
  have hsE : ∀ y, (ΦT (eR (sR y)) : W) = j y := fun y => by
    show (ΦT (ΦT.symm _) : W) = _
    rw [Homeomorph.apply_symm_apply]
    refine (he₀ _ fun (h : (ΦC (sR y) : W) ∈ E.hat '' (ball 0 1 ×ˢ caps P (arcsOf {i}))) =>
      (hmemS y).2 ?_).trans (hsR y)
    obtain ⟨q, hq, he⟩ := h
    have h : j y ∈ E.hat '' (ball 0 1 ×ˢ caps P (arcsOf {i})) := ⟨q, hq, he.trans (hsR y)⟩
    exact image_mono (prod_mono subset_rfl (show caps P (arcsOf {i}) ⊆ caps P (arcsOf J ∪ arcsOf K)
      from fun θ hθ => ⟨hUi ▸ Or.inr hθ.1, hθ.2⟩)) h
  let z₀ := sR x₀
  obtain rfl : z = eR z₀ :=
    Subtype.ext (ΦT.injective (Subtype.ext (hz.trans (hsE x₀).symm)))
  let jR : C((Rᶜ : Set C.carrier), (Pcᶜ : Set C.carrier)) :=
    ContinuousMap.inclusion (compl_subset_compl.2 hPR)
  obtain rfl : z' = jR z₀ :=
    Subtype.ext (ΦC.injective (Subtype.ext (hz'.trans (hsR x₀).symm)))
  have hmemT : ∀ y : S.tubedAt (2 * i + 1), j y ∈ E.stageSurface (arcsOf L ∪ arcsOf K) \
      E.hat '' (ball 0 1 ×ˢ caps P (arcsOf L ∪ arcsOf K)) := fun y =>
    hYt.subset (mem_image_of_mem _ y.2)
  let sT : C(S.tubedAt (2 * i + 1), (Qᶜ : Set T.carrier)) :=
    ⟨fun y => ⟨ΦT.symm ⟨j y, (hmemT y).1⟩, fun h => hnoc subset_union_right (hmemT y).2
      (by simpa using (hQ _).1 h)⟩,
      (ΦT.symm.continuous.comp
        ((hj.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have hsT : ∀ y, (ΦT (sT y) : W) = j y := fun y => by simp [sT]
  have hTS : ∀ y, sT (S.intoTubed (2 * i + 1) y) = eR (sR y) := fun y =>
    Subtype.ext (ΦT.injective (Subtype.ext ((hsT _).trans (hsE y).symm)))
  have hzT := hTS x₀
  -- the groups of the surfaces
  let ΦR : C.carrier ≃ₜ E.stageSurface (arcsOf L ∪ arcsOf (insert i K)) :=
    ΦC.trans (Homeomorph.setCongr (congrArg E.stageSurface hUR.symm))
  have hΦR : ∀ p, (ΦR p : W) = ΦC p := fun p => coe_trans_setCongr _ _ p
  obtain ⟨hsurjR, hkerR⟩ := exists_strands_group E hW hflatW hnum hj hpos hLP hR' hLR hYs ΦR
    (Q := R) (fun p => (hΦR p).symm ▸ Iff.rfl) sR (fun y => (hΦR _).trans (hsR y)) x₀
  obtain ⟨hsurjP, hkerP⟩ := exists_strands_group E hW hflatW hnum hj hpos hJ hK hJK hYJ ΦC hPc
    (jR.comp sR) hsR x₀
  obtain ⟨hsurjT, hkerT⟩ := exists_strands_group E hW hflatW hnum hj hpos hLP hK hLK hYt ΦT hQ sT
    hsT (S.intoTubed (2 * i + 1) x₀)
  -- in the group of the piece
  let β := (FundamentalGroup.map Ls.inclusion (eR z₀)).comp (FundamentalGroup.map eR z₀)
  have hray : ∀ q : (Circle × Circle) × ℝ≥0, S.collar q ∈ S.surface → ∀ r,
      S.collar (q.1, r) ∈ S.surface := fun q hq r =>
    ⟨(S.collar_mem_pieceOne _).2 ((S.collar_mem_pieceOne q).1 hq.1),
      (S.collar_mem_pieceTwo _).2 ((S.collar_mem_pieceTwo q).1 hq.2)⟩
  have key0 : ∀ c, ψ (β (FundamentalGroup.map sR x₀ c)) =
      QuotientGroup.mk (S.surfaceHomOne x₀ c) := fun c => by
    have h := hψ S.surface inter_subset_left ∅ isClosed_empty (disjoint_empty _)
      (fun q hq _ => hray q hq) (eR.comp sR) hsE x₀ rfl rfl c
    rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, map_comp_apply] at h
    exact h
  have key0' : ∀ c, ψ' (FundamentalGroup.map Ls'.inclusion (jR z₀)
      (FundamentalGroup.map jR z₀ (FundamentalGroup.map sR x₀ c))) =
      QuotientGroup.mk (S.surfaceHomOne x₀ c) := fun c => by
    have h := hψ' S.surface inter_subset_left ∅ isClosed_empty (disjoint_empty _)
      (fun q hq _ => hray q hq) (jR.comp sR) hsR x₀ rfl rfl c
    rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, map_comp_apply] at h
    exact h
  have key1 : ∀ c, ψ (FundamentalGroup.map Ls.inclusion (eR z₀) (mapOfEq sT hzT c)) =
      QuotientGroup.mk (S.tubedHomOne x₀ i c) := fun c => by
    refine (hψ _ (S.tubedAt_subset_pieceOne i) (arc P.num (2 * i + 1))
      (isCompact_arc _ _).isClosed ?_ ?_ sT hsT _ rfl hzT c).trans
      (congrArg QuotientGroup.mk (mapOfEq_rfl_apply _ c))
    · exact strandArcs_singleton P.num i ▸ hdiK.symm
    · intro q hq hqZ r
      rcases hq with hq | ⟨⟨v, t⟩, ⟨-, ht⟩, he⟩
      · exact .inl (hray q hq r)
      · have h2 := congrArg (fun x : (Circle × Circle) × ℝ≥0 => x.1.2)
          (S.isOpenEmbedding_collar.injective he)
        exact absurd (hnum ▸ ⟨t, ht, h2⟩) hqZ
  have key2 : ∀ c, FundamentalGroup.map eR z₀ (FundamentalGroup.map sR x₀ c) =
      mapOfEq sT hzT (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ c) := fun c => by
    induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
    rw [mapOfEq_apply]
    exact congrArg qmk (Path.ext (funext fun t => (hTS (p t)).symm))
  -- the strand
  obtain ⟨j₀, j₁, u₀, hj₀, hj₁, hu₀, hgen₀⟩ := S.exists_tube_turn hsurf (2 * i + 1) x₀
  let j' := FundamentalGroup.map sR x₀ j₁
  let jj := FundamentalGroup.map sR x₀ j₀
  let u := mapOfEq sT hzT u₀
  have hu : u * FundamentalGroup.map eR z₀ j' * u⁻¹ = FundamentalGroup.map eR z₀ jj := by
    rw [key2, key2, ← map_inv, ← map_mul, ← map_mul, hu₀]
  have hTsur := surjective_mapOfEq hzT hsurjT
  have hgen : (FundamentalGroup.map eR z₀).range ⊔ Subgroup.zpowers u = ⊤ := by
    refine top_unique ((Subgroup.map_top_of_surjective _ hTsur).ge.trans ?_)
    rw [← hgen₀, Subgroup.map_sup, MonoidHom.map_zpowers]
    refine sup_le_sup_right ?_ _
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨_, key2 c⟩
  have hrepC : ∀ (k : ℕ) (hk : k ∈ filledCircles (insert i K)) (y : FundamentalGroup S.surface x₀),
      RepresentsLoop y (S.surfaceCircle k) → ∃ v : Piece z₀
        (Subtype.val ⁻¹' range (d (centre k hk)) : Set (Rᶜ : Set C.carrier)),
        FundamentalGroup.map sR x₀ y • v = v ∧
          ∀ h, h • v = v → h ∈ Subgroup.zpowers (FundamentalGroup.map sR x₀ y) := by
    intro k hk y hy
    have hR : centre k hk ∈ R := hcmem.2 ⟨k, hk, hcΦ k hk⟩
    refine exists_piece_of_representsLoop (hd _ hR) ((hd0 _ hR).symm ▸ hR)
      (by rw [hd0 _ hR]; exact hdR _ hR) (f := sR.comp (S.surfaceCircle k)) (fun v => ?_)
      (hy.map sR)
    refine ΦC.injective (Subtype.ext ((hsR _).trans (Eq.trans ?_
      (hdhat _ _ (hangle hk) (hcΦ k hk) v).symm)))
    rw [hat_rim E hpos v _]
    show j (S.circle k v) = _
    rw [hnum]
    rfl
  obtain ⟨va, -, hja⟩ := hrepC _ hka j₀ hj₀
  obtain ⟨vb, -, hjb⟩ := hrepC _ hkb j₁ hj₁
  have halive : ∀ {m k : ℕ}, m < S.num → m ∉ L → k = 2 * m + 1 ∨ k = 2 * m + 2 →
      ∀ {y}, RepresentsLoop y (S.surfaceCircle k) → β (FundamentalGroup.map sR x₀ y) ≠ 1 :=
    fun hm hmL hk y hy h => S.circle_notMem_filled hor hbd hflat x₀ hL hF hm hmL hk hy
      ((QuotientGroup.eq_one_iff _).1 ((key0 y).symm.trans ((congrArg ψ h).trans (map_one ψ))))
  have hr : β jj ≠ 1 := halive hi hiL (.inl rfl) hj₀
  have hcirc : ∀ p ∈ Pc, ∃ c : FundamentalGroup (Rᶜ : Set C.carrier) z₀,
      (∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v) ∧
        β c ≠ 1 := by
    intro p hp
    obtain ⟨k, hk, hpk⟩ := hcmem.1 ((hPc p).1 hp)
    obtain rfl : p = centre k (hfi.2 (.inr hk)) :=
      ΦC.injective (Subtype.ext (hpk.trans (hcΦ k (hfi.2 (.inr hk))).symm))
    obtain ⟨y, hy⟩ := exists_representsLoop x₀ (S.surfaceCircle k)
    obtain ⟨v, hv, -⟩ := hrepC k (hfi.2 (.inr hk)) y hy
    obtain ⟨m, hm, hkm⟩ := hk
    exact ⟨_, ⟨v, hv⟩, halive (hnum ▸ Finset.mem_range.1 (hK hm))
      (fun h => Finset.disjoint_left.1 hLK h hm) hkm hy⟩
  have hnot : ¬ Injective (FundamentalGroup.map Ls.inclusion (eR z₀)) := fun hi' => hn fun c hc =>
    by
    have h1 : FundamentalGroup.map Ls.inclusion (eR z₀) (mapOfEq sT hzT c) = 1 :=
      ψ.injective (by rw [key1, map_one]; exact (QuotientGroup.eq_one_iff _).2 hc)
    rw [← hkerT, MonoidHom.mem_ker]
    exact (mapOfEq_eq_one_iff hzT).1 (hi' (h1.trans (map_one _).symm))
  have hβ : Injective β := (injective_iff_map_eq_one _).2 fun c hc => by
    obtain ⟨c, rfl⟩ := hsurjR c
    exact hkerR.ge (hF (show c ∈ (S.circleKernel (Set.inclusion inter_subset_left x₀)
      (filledCircles L)).comap (S.surfaceHomOne x₀) from
        (QuotientGroup.eq_one_iff (S.surfaceHomOne x₀ c)).1 
          ((key0 c).symm.trans ((congrArg ψ hc).trans (map_one ψ)))))
  -- the filling
  let KL := S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) (filledCircles L)
  let KJ := S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) (filledCircles J)
  have hLJ : KL ≤ KJ := S.circleKernel_mono _ fun k ⟨m, hm, hk⟩ =>
    ⟨m, Finset.mem_insert_of_mem hm, hk⟩
  let q : _ ⧸ KL →* _ ⧸ KJ := QuotientGroup.map KL KJ (MonoidHom.id _) hLJ
  let fill : FundamentalGroup Ls.side (Ls.inclusion (eR z₀)) →*
      FundamentalGroup Ls'.side (Ls'.inclusion (jR z₀)) :=
    ψ'.symm.toMonoidHom.comp (q.comp ψ.toMonoidHom)
  have hπ : ∀ c,
      fill (β c) = FundamentalGroup.map Ls'.inclusion _ (FundamentalGroup.map jR z₀ c) := by
    intro c
    obtain ⟨c, rfl⟩ := hsurjR c
    exact (congrArg (fun g => ψ'.symm (q g)) (key0 c)).trans
      (ψ'.symm_apply_eq.2 (key0' c).symm)
  have hj₀J : S.surfaceHomOne x₀ j₀ ∈ KJ :=
    S.map_circleKernel_le_of_subset inter_subset_left x₀ _ ⟨j₀,
      S.mem_circleKernel_of_representsLoop
        (show 2 * i + 1 ∈ filledCircles J from ⟨i, Finset.mem_insert_self i L, .inl rfl⟩) _
        (fun _ => rfl) hj₀, rfl⟩
  have hkill : fill (β jj) = 1 := by
    refine (congrArg (fun g => ψ'.symm (q g)) (key0 j₀)).trans ?_
    exact (congrArg ψ'.symm (show q _ = 1 from (QuotientGroup.eq_one_iff _).2 hj₀J)).trans
      (map_one _)
  have hker : fill.ker ≤ Subgroup.normalClosure {β jj} := by
    intro x hx
    have hx' : ψ x ∈ KJ.map (QuotientGroup.mk' KL) := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (ψ x)
      have h := (map_eq_one_iff _ ψ'.symm.injective).1 (MonoidHom.mem_ker.1 hx)
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hg] at h
      exact ⟨g, (QuotientGroup.eq_one_iff _).1 h, hg⟩
    have hle : KJ.map (QuotientGroup.mk' KL) ≤
        (Subgroup.normalClosure {β jj}).map ψ.toMonoidHom := by
      rw [Subgroup.map_normalClosure _ _ ψ.surjective, image_singleton,
        Subgroup.map_le_iff_le_comap]
      show S.circleKernel _ (filledCircles J) ≤ _
      rw [S.circleKernel_filledCircles x₀ J]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      rcases Finset.mem_insert.1 hm with rfl | hm
      · obtain ⟨c, hc⟩ := isConj_iff.1 (hj₀.isConj
          (S.representsLoop_loop x₀ (2 * m) : RepresentsLoop _ (S.surfaceCircle (2 * m + 1))))
        show QuotientGroup.mk' KL (S.surfaceHomOne x₀ (S.loop x₀ (2 * m))) ∈ _
        rw [← hc, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
        refine Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure ?_) _
        exact (key0 j₀).symm
      · refine (?_ : QuotientGroup.mk' KL (S.pieceLoop x₀ m) = 1).symm ▸ one_mem _
        exact (QuotientGroup.eq_one_iff _).2 ((S.circleKernel_filledCircles x₀ L).ge
          (Subgroup.subset_normalClosure (mem_image_of_mem _ hm)))
    obtain ⟨y, hy, hyx⟩ := hle hx'
    exact ψ.injective hyx ▸ hy
  -- the step
  have hstep : Injective (FundamentalGroup.map Ls'.inclusion (jR z₀)) :=
    Ls.injective_map_of_tube Ls' haP hbP hRdef hPR d hd hd0 hdR hdis e heP hQe eR
      (fun _ _ => rfl) z₀ hβ hnot hja hjb (Or.inl hu) hgen fill hπ hker hkill hr hcirc
  have hkerJ : ∀ c, S.surfaceHomOne x₀ c ∈ KJ → c ∈ S.circleKernel x₀ (filledCircles J) :=
    fun c hc => by
      rw [← hkerP, MonoidHom.mem_ker, map_comp_apply]
      refine hstep ((ψ'.injective ?_).trans (map_one _).symm)
      rw [key0', map_one]
      exact (QuotientGroup.eq_one_iff _).2 hc
  -- the tree
  obtain ⟨V, _, Γ, Wt, A, B, hΓ, hΓc, hGW, hAB, hA, hB, hone', hWin, -, hloc, hmove, hPer⟩ :=
    Ls.exists_tubeTree haP hbP hPR d hd hd0 hdR e heP hQe eR (fun _ _ => rfl) z₀ hnot hgen hcirc
  have hmov := TreeAction.smul_ne_of_tube hr hβ jj j' rfl (.inl (by
    show FundamentalGroup.map Ls.inclusion (eR z₀) u * β j' *
      (FundamentalGroup.map Ls.inclusion (eR z₀) u)⁻¹ = β jj
    simp only [β, MonoidHom.comp_apply, ← map_mul, ← map_inv, hu])) _
    (exists_forall_smul_eq_of_tube (hRdef ▸ ((Ls'.finite.insert b).insert a)) hRdef d hd hd0 hdR
      hdis z₀ hja hjb) hΓ hΓc hGW hmove hPer
  let F := (QuotientGroup.mk' KL).comp (S.tubedHomOne x₀ i)
  have hG : β.range ⊔ Subgroup.zpowers (FundamentalGroup.map Ls.inclusion (eR z₀) u) =
      (FundamentalGroup.map Ls.inclusion (eR z₀)).range := by
    rw [MonoidHom.range_comp, ← MonoidHom.map_zpowers, ← Subgroup.map_sup, hgen,
      ← MonoidHom.range_eq_map]
  have hFr : ∀ γ, γ ∈ F.range ↔ ψ.symm γ ∈ (FundamentalGroup.map Ls.inclusion (eR z₀)).range := by
    intro γ
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨mapOfEq sT hzT c, (ψ.eq_symm_apply).2 (key1 c)⟩
    · rintro ⟨d', hd'⟩
      obtain ⟨c, rfl⟩ := hTsur d'
      exact ⟨c, (key1 c).symm.trans ((ψ.eq_symm_apply).1 hd')⟩
  let act : MulAction (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸ KL) V :=
    MulAction.compHom V ψ.symm.toMonoidHom
  refine ⟨V, act, Γ, Wt, A, B, ?_, hΓc, fun γ hγ z hz => hGW _ (hG.ge ((hFr γ).1 hγ)) z hz, hAB,
    hA, hB, fun x y h => ?_, fun x y h hx hy γ hγx hγy =>
      (hFr γ).2 (hG.le (hWin h hx hy _ hγx hγy)), fun z hz => ?_, fun y hy z hz => ?_,
    fun hgenus y hy r hrF k hk => ?_, hkerJ, fun k hk y hy => ?_⟩
  · exact ⟨hΓ.isTree, fun γ x y h => hΓ.adj _ h, fun γ x y h hg =>
      (map_eq_one_iff _ ψ.symm.injective).1 (hΓ.eq_one h hg)⟩
  · obtain ⟨g, hg⟩ := hone' h
    exact ⟨ψ g, by
      show s(ψ.symm (ψ g) • A, ψ.symm (ψ g) • B) = s(x, y)
      rwa [ψ.symm_apply_apply]⟩
  · let f : F.range →* (FundamentalGroup.map Ls.inclusion (eR z₀)).range :=
      (ψ.symm.toMonoidHom.comp F.range.subtype).codRestrict _ fun g => (hFr g).1 g.2
    exact ((Ls.isLocallyIndicable_range (eR z₀)).of_injective f fun g g' h =>
      Subtype.ext (ψ.symm.injective (congrArg Subtype.val h))).of_injective
      (stabilizer F.range z).subtype Subtype.val_injective
  · obtain ⟨c, hc⟩ := isConj_iff.1 (hj₀.isConj hy)
    show ψ.symm _ • z ≠ z
    rw [MonoidHom.comp_apply, DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ i) y |>
      (fun h => show S.tubedHomOne x₀ i (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ y) =
        S.surfaceHomOne x₀ y from h), show QuotientGroup.mk' KL (S.surfaceHomOne x₀ y) =
        ψ (β (FundamentalGroup.map sR x₀ y)) from (key0 y).symm, ψ.symm_apply_apply, ← hc,
      map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mul_smul, mul_smul]
    intro h
    refine hmov _ (hGW (β (FundamentalGroup.map sR x₀ c))⁻¹
      (inv_mem (Subgroup.mem_sup_left ⟨_, rfl⟩)) z hz) ?_
    exact (smul_left_cancel _ (h.trans (smul_inv_smul (β (FundamentalGroup.map sR x₀ c)) z).symm))
  · obtain ⟨c, hc⟩ := isConj_iff.1 (hy.isConj hj₀)
    let g := β (FundamentalGroup.map sR x₀ c)
    have hx : g * ψ.symm r * g⁻¹ ∈ (FundamentalGroup.map Ls.inclusion (eR z₀)).range :=
      mul_mem (mul_mem ⟨_, rfl⟩ ((hFr r).1 hrF)) (inv_mem ⟨_, rfl⟩)
    have hk' : β jj = (g * ψ.symm r * g⁻¹) ^ k := by
      have h1 : β (FundamentalGroup.map sR x₀ y) = ψ.symm r ^ k := by
        rw [← map_pow, ← show QuotientGroup.mk' KL (S.surfaceHomOne x₀ y) = r ^ k from hk,
          ψ.eq_symm_apply]
        exact key0 y
      rw [conj_pow, ← h1, show jj = FundamentalGroup.map sR x₀ (c * y * c⁻¹) by rw [hc]]
      simp only [g, map_mul, map_inv]
    -- the stage after the filling
    have hX := E.hasHalfCharts_stage (isArcs_strandArcs hpn J) hflatW
    have hXcl := E.isClosed_stage (isArcs_strandArcs hpn J).isClosed
    have : CompactSpace (E.stage (arcsOf J)) := isCompact_iff_compactSpace.1 hXcl.isCompact
    have : ConnectedSpace (E.stage (arcsOf J)) := isConnected_iff_connectedSpace.1
      (E.isPathConnected_stage (isArcs_strandArcs hpn J)
        (hone ▸ h₁.image hj.continuous)).isConnected
    have hinf : Infinite (FundamentalGroup.map Ls'.inclusion (jR z₀)).range := by
      have := S.infinite_range_of_ker_le hor hbd hsurf hflat hgenus
        (x := x₀) ((FundamentalGroup.map Ls'.inclusion (jR z₀)).comp
          (FundamentalGroup.map (jR.comp sR) x₀)) fun c hc =>
        S.circleKernel_mono x₀ (subset_univ _) <| hkerJ c <| (QuotientGroup.eq_one_iff _).1 <|
          (key0' c).symm.trans <| (congrArg ψ' ((congrArg (FundamentalGroup.map Ls'.inclusion _)
            (map_comp_apply jR sR x₀ c).symm).trans hc)).trans (map_one _)
      exact Infinite.of_injective _ (Subgroup.inclusion_injective
        (show ((FundamentalGroup.map Ls'.inclusion (jR z₀)).comp
          (FundamentalGroup.map (jR.comp sR) x₀)).range ≤ _ by rintro _ ⟨c, rfl⟩; exact ⟨_, rfl⟩))
    exact Ls.exponent_le_one_of_tube Ls' haP hbP hRdef hPR d hd hd0 hdR hdis e heP hQe eR
      (fun _ _ => rfl) z₀ hβ hnot hja hjb (Or.inl hu) hgen fill hπ hker hkill hr hcirc
      (hX.isOrientableManifold hXcl hW hWor) ι' (hι'b _).1 (fun p => by
        rw [hX.boundary_eq hXcl hW, mem_preimage,
          E.frontier_stage (isArcs_strandArcs hpn J) hflatW]
        exact hι's p) hinf _ hx k hk'
  · -- the other circles fix vertices
    have hk' : k ∈ filledCircles K := by
      rw [← hnum] at hk
      exact hk
    obtain ⟨v, hv, -⟩ := hrepC k (hfi.2 (.inr hk')) y hy
    obtain ⟨z, hz, hzv⟩ := hPer _ ⟨centre k (hfi.2 (.inr hk')),
      (hPc _).2 (hcmem.2 ⟨k, hk', hcΦ k (hfi.2 (.inr hk'))⟩), v, hv⟩
    refine ⟨z, hz, ?_⟩
    show ψ.symm _ • z = z
    rw [MonoidHom.comp_apply, show S.tubedHomOne x₀ i
      (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ y) = S.surfaceHomOne x₀ y from
        DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ i) y,
      show QuotientGroup.mk' KL (S.surfaceHomOne x₀ y) = ψ (β (FundamentalGroup.map sR x₀ y)) from
        (key0 y).symm, ψ.symm_apply_apply]
    exact hzv

end CyclicSurgery.Split

end
