/-
A half of the surface as an end of the surface tubed along a strand.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.CirclePiece
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandFrame
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CircleHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfParts
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PartSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeEnd

/-!
# A half as an end of the tubed surface

In the stages, the part of a half with the discs at the strands `L`, `i` and the others punctured
at the centres of the others is an end of the surface tubed along the strand `i` with `L` filled:
the loops of the half give its group and go to those of the tubed surface, and after the filling
of `i` it is the surface of a side with the group of the stage.

## Main results

* `CyclicSurgery.Split.DoubledHalves.exists_annulusHalves`
* `CyclicSurgery.Split.DoubledHalves.exists_halfEnd`
-/

open Set Function Metric Topology Real MulAction FundamentalGroup Canon
open scoped Manifold ContDiff NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

open TubedPosition.SolidParam

variable {M W : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [TopologicalSpace W]
  [T2Space W] [CompactSpace W] [SecondCountableTopology W] {S : Split M} (H : S.DoubledHalves)
  {P : TubedPosition W} (E : P.SolidParam) (hW : Canon.manifoldInterior 3 W = univ)
  (hor : Canon.IsOrientableManifold 3 W)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  {j : M → W} (hnum : P.num = S.num) (hj : IsEmbedding j)
  (hone : P.pieceOne = j '' S.pieceOne)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
  [PathConnectedSpace S.pieceOne]

omit [CompactSpace M] [T2Space M] [PathConnectedSpace S.pieceOne] in
/-- The ends of a strand are in the two halves. -/
theorem exists_annulusHalves (c : Bool) (i : ℕ) :
    ∃ a b, S.AnnulusHalves (2 * i + 1) (H.half c) (H.half !c) a b := by
  cases c
  exacts [⟨_, _, (H.annulusHalves i).symm⟩, ⟨_, _, H.annulusHalves i⟩]

omit [CompactSpace M] [T2Space M] [PathConnectedSpace S.pieceOne] in
/-- A half is made up along the collar of whole rays. -/
theorem collar_mem_half {c : Bool} {q : (Circle × Circle) × ℝ≥0} (hq : S.collar q ∈ H.half c)
    (r : ℝ≥0) : S.collar (q.1, r) ∈ H.half c := by
  have hsurf : ∀ r, S.collar (q.1, r) ∈ S.surface := fun r =>
    ⟨(S.collar_mem_pieceOne _).2 ((S.collar_mem_pieceOne q).1 (H.half_subset_surface c hq).1),
      (S.collar_mem_pieceTwo _).2 ((S.collar_mem_pieceTwo q).1 (H.half_subset_surface c hq).2)⟩
  have hcover : ∀ y ∈ S.surface, y ∈ H.half c ∨ y ∈ H.half (!c) := fun y hy => by
    rw [← H.union] at hy
    cases c
    exacts [hy.symm, hy]
  by_contra hr
  obtain ⟨y, -, h1, h2⟩ := isPreconnected_closed_iff.1 (isPreconnected_range
    (S.isOpenEmbedding_collar.continuous.comp (show Continuous fun r : ℝ≥0 => (q.1, r) by
      fun_prop))) _ _ (H.isClosed c) (H.isClosed !c)
    (by rintro _ ⟨r, rfl⟩; exact hcover _ (hsurf r))
    ⟨_, ⟨q.2, rfl⟩, hq⟩ ⟨_, ⟨r, rfl⟩, (hcover _ (hsurf r)).resolve_left hr⟩
  exact disjoint_left.1 (H.disjoint_half (b := c) (b' := !c) (by cases c <;> simp)) h1 h2

omit [CompactSpace M] in
include hW hor hflat hnum hj hone hpos in
/-- **The end of a half.** -/
theorem exists_halfEnd {L K : Finset ℕ} (hL : L ⊆ Finset.range P.num) {i : ℕ}
    (hi : i ∈ Finset.range P.num) (hiL : i ∉ L) (hKdef : K = Finset.range P.num \ insert i L)
    {c : Bool} {Fb : Set M} {a b : ℕ} (h : S.AnnulusHalves (2 * i + 1) (H.half c) Fb a b)
    {C : Set W}
    (hC : C ⊆ E.stageSurface (negAngles P.num)) (hCc : IsClosed C)
    (hrest : IsClosed (E.stageSurface (negAngles P.num) \ C))
    (hY : j '' H.half c = C \ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num)))
    (hCk : ∀ k : ℕ, E.hat (0, Circle.exp (π * k / P.num)) ∈ C ↔ decide (Odd k) = c)
    {T : ClosedOrientedManifold 2} {Q : Set T.carrier}
    (ΦT : T.carrier ≃ₜ E.stageSurface (strandArcs P.num L ∪
      strandArcs P.num K))
    (hQ : ∀ p, p ∈ Q ↔
      (ΦT p : W) ∈ E.centres (strandArcs P.num K))
    (sT : C(S.tubedAt (2 * i + 1), (Qᶜ : Set T.carrier))) (hsT : ∀ y, (ΦT (sT y) : W) = j y)
    {y₀ : (Qᶜ : Set T.carrier)} (p₀ : Path y₀ (sT (h.incl h.base)))
    (k : C(S.pieceOne, E.stage (strandArcs P.num (insert i L)))) (hk : ∀ z, (k z : W) = j z) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N) (ν : N ≃ₜ W)
      (En : TubeEnd y₀) (Φ : En.surface.carrier ≃ₜ C)
      (L' : LevelSide En.surface En.punctures N)
      (s : C(H.half c, ((insert En.foot En.punctures)ᶜ : Set En.surface.carrier)))
      (hs₀ : s h.base = En.base) (ι : C(L'.side, E.stage (strandArcs P.num (insert i L))))
      (hb : ι (L'.inclusion (En.fillIncl En.base)) =
        k (Set.inclusion (H.half_subset c) h.base)),
      (∀ y, (Φ (s y) : W) = j y) ∧
      (∀ p, p ∈ En.punctures ↔ (Φ p : W) ∈ E.centres (strandArcs P.num K)) ∧
      Surjective (mapOfEq s hs₀) ∧
      S.circleKernel h.base (filledCircles L) ≤ (mapOfEq s hs₀).ker ∧
      (mapOfEq s hs₀).ker ≤ S.circleKernel h.base (filledCircles L) ∧
      (∀ g, En.hom (mapOfEq s hs₀ g) = fundamentalGroupMulEquivOfPath p₀.symm
        (FundamentalGroup.map sT _ (FundamentalGroup.map h.incl h.base g))) ∧
      En.loop = mapOfEq s hs₀ h.boundary ∧
      (∀ g, FundamentalGroup.map En.fillIncl En.base (mapOfEq s hs₀ g) = 1 →
        g ∈ S.circleKernel h.base (filledCircles (insert i L))) ∧
      Bijective (mapOfEq ι hb) ∧
      (∀ g, mapOfEq ι hb (FundamentalGroup.map L'.inclusion _
          (FundamentalGroup.map En.fillIncl En.base (mapOfEq s hs₀ g))) =
        FundamentalGroup.map k _
          (FundamentalGroup.map ⟨Set.inclusion (H.half_subset c), continuous_inclusion _⟩ _ g)) ∧
      (∀ p ∈ En.punctures, ∃ (k' : ℕ) (f : C(Circle, H.half c)),
        k' ∈ filledCircles K ∧
        (∀ u, (f u : M) = S.circle k' u) ∧ ∀ g, RepresentsLoop g f → ∃ v : Piece En.base
          (Subtype.val ⁻¹' range (En.disc p) :
            Set ((insert En.foot En.punctures)ᶜ : Set En.surface.carrier)),
          mapOfEq s hs₀ g • v = v) ∧
      (∀ k' ∈ filledCircles K, decide (Odd k') = c →
        ∃ x : ({En.foot}ᶜ : Set En.surface.carrier), (x : En.surface.carrier) ∈ En.punctures ∧
          (ΦT (En.map x) : W) = E.hat (0, Circle.exp (π * k' / P.num))) ∧
      (∀ y, (ι y : W) = ν y) ∧
      (∀ p ∉ En.punctures, (Φ p : W) ∉
          E.hat '' (closedBall 0 2 ×ˢ caps P (strandArcs P.num K)) →
        ν (L'.incl p) = Φ p) ∧
      (∀ p ∉ En.punctures, ν (L'.incl p) ∈ E.stageSurface (strandArcs P.num (insert i L)) \
        E.band (strandArcs P.num K)) ∧
      L'.domain = ({x | ν x ∈ E.stageSurface (strandArcs P.num (insert i L))} \
        L'.incl '' En.puncturesᶜ)ᶜ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L'.height ∧
      (∀ x, L'.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L'.height x ≠ 0) ∧
      (∀ x, L'.height x = 0 ↔ ν x ∈ E.stageSurface (strandArcs P.num (insert i L))) ∧
      ∀ x, 0 ≤ L'.height x ↔ ν x ∈ E.stage (strandArcs P.num (insert i L)) := by
  classical
  have hpn := P.num_pos
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected c)
  have hJ : (insert i L) ⊆ Finset.range P.num := Finset.insert_subset hi hL
  have hK : K ⊆ Finset.range P.num := hKdef ▸ Finset.sdiff_subset
  have hJK : Disjoint (insert i L) K := hKdef ▸ Finset.disjoint_sdiff
  have hiK : i ∉ K := fun h => Finset.disjoint_left.1 hJK (Finset.mem_insert_self i L) h
  have hR : insert i K ⊆ Finset.range P.num := Finset.insert_subset hi hK
  have hLR : Disjoint L (insert i K) :=
    Finset.disjoint_insert_right.2 ⟨hiL, hJK.mono_left (Finset.subset_insert i L)⟩
  have hall : negAngles P.num = strandArcs P.num (insert i L) ∪ strandArcs P.num K := by
    rw [← strandArcs_union, hKdef, Finset.union_sdiff_of_subset hJ, strandArcs_range hpn]
  have hUR : strandArcs P.num L ∪ strandArcs P.num (insert i K) =
      strandArcs P.num (insert i L) ∪ strandArcs P.num K := by
    rw [← strandArcs_union, ← strandArcs_union, Finset.union_insert, ← Finset.insert_union]
  have hUi : strandArcs P.num L ∪ strandArcs P.num K ∪ strandArcs P.num {i} =
      negAngles P.num := by
    rw [← strandArcs_union, ← strandArcs_union, ← strandArcs_range hpn]
    congr 1
    rw [← Finset.union_sdiff_of_subset hJ, ← hKdef]
    ext; simp
  have hdiK : Disjoint (strandArcs P.num {i}) (strandArcs P.num K) :=
    disjoint_strandArcs hpn (Finset.singleton_subset_iff.2 hi) hK
      (Finset.disjoint_singleton_left.2 hiK)
  -- the angle of the circle in the half
  set θ := Circle.exp (π * a / P.num) with hθdef
  have ha : a = 2 * i + 1 ∨ a = 2 * i + 2 :=
    h.ends.elim (fun e => .inl e.1) fun e => .inr e.1
  have hθi : θ ∈ caps P (strandArcs P.num {i}) :=
    mem_caps_strandArcs.2 ⟨a, ⟨i, Finset.mem_singleton_self i, ha⟩, rfl⟩
  have hθR : θ ∈ caps P (strandArcs P.num (insert i K)) :=
    mem_caps_strandArcs.2 ⟨a, ⟨i, Finset.mem_insert_self i K, ha⟩, rfl⟩
  have hrim : ∀ (l : ℕ) (u : Circle),
      E.hat ((u : ℂ), Circle.exp (π * l / P.num)) = j (S.circle l u) := fun l u => by
    rw [hat_rim E hpos, hnum]
    rfl
  have hac : decide (Odd a) = c := by
    by_contra hne
    exact disjoint_left.1 (H.disjoint_half hne) (H.circle_mem a 1) (h.circle_left 1)
  have hθC : E.hat (0, θ) ∈ C := (hCk a).2 hac
  -- only this centre of the strand is in the part
  have honly : ∀ {y}, y ∈ C → y ∈ E.centres (strandArcs P.num {i}) → y = E.hat (0, θ) := by
    rintro y hy ⟨⟨z, η⟩, ⟨rfl : z = 0, hη⟩, rfl⟩
    obtain ⟨l, ⟨i', hi', hl⟩, rfl⟩ := mem_caps_strandArcs.1 hη
    obtain rfl := Finset.mem_singleton.1 hi'
    have hp := (hCk l).1 hy
    suffices l = a by rw [this]
    rw [← hac] at hp
    rcases hl with hl | hl <;> rcases ha with ha | ha <;> subst hl ha <;>
      simp [Nat.odd_iff] at hp ⊢
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, ν, X, Φ, Pc, L', sP, ι, hb₀, hXc, hPc, hsP, -, hkerP, hι, hbij,
    hkey, hfix, hmem, hdom, hsm, hreg, hzero, hside⟩ :=
    exists_part_side E hW hor hflat hnum hj hone hpos hJ hK hJK (hall ▸ hC) hCc (hall ▸ hrest)
      (H.half_subset c) (hall ▸ hY) (isCompact_arc P.num (2 * i + 1)).isClosed
      (strandArcs_singleton P.num i ▸ hdiK.symm) (fun q hq _ => H.collar_mem_half hq) h.base
      (fun q hq => .inl (by
        rw [show q = ((1, Circle.exp (π * a / S.num)), 0) from
          S.isOpenEmbedding_collar.injective hq, ← hnum, ← strandArcs_singleton]
        exact hθi.1)) k hk
  let foot : X.carrier := Φ.symm ⟨_, hθC⟩
  have hfootΦ : (Φ foot : W) = E.hat (0, θ) := by simp [foot]
  have hfootP : foot ∉ Pc := fun hp => by
    obtain ⟨⟨z, η⟩, ⟨-, hη⟩, e⟩ := (hPc foot).1 hp
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (E.isOpenEmbedding_hat.injective (e.trans hfootΦ))
    exact disjoint_left.1 hdiK hθi.1 hη.1
  have hcR : ∀ p, p ∈ insert foot Pc ↔ (Φ p : W) ∈ E.centres (strandArcs P.num (insert i K)) :=
    fun p => by
    rw [mem_insert_iff, hPc, Finset.insert_eq i K,
      strandArcs_union]
    constructor
    · rintro (rfl | ⟨⟨z, η⟩, ⟨hz, hη⟩, e⟩)
      · exact ⟨(0, θ), ⟨mem_singleton 0, .inl hθi.1, hθi.2⟩, hfootΦ.symm⟩
      · exact ⟨(z, η), ⟨hz, .inr hη.1, hη.2⟩, e⟩
    · rintro ⟨⟨z, η⟩, ⟨hz, hη | hη, h0⟩, e⟩
      · exact .inl (Φ.injective (Subtype.ext
          ((honly (Φ p).2 ⟨(z, η), ⟨hz, hη, h0⟩, e⟩).trans hfootΦ.symm)))
      · exact .inr ⟨(z, η), ⟨hz, hη, h0⟩, e⟩
  obtain ⟨d, hd, hd0, hdR, hdis, hdhat⟩ := E.exists_capDiscs_of_clopen hW hflat
    ((isArcs_strandArcs hpn (insert i L)).union (isArcs_strandArcs hpn K))
    (show strandArcs P.num (insert i K) ⊆ strandArcs P.num (insert i L) ∪ strandArcs P.num K from
      hUR ▸ subset_union_right) (hall ▸ hC) hCc (hall ▸ hrest) Φ hcR
  -- the half in the part off all these centres
  have hmemS : ∀ y : H.half c, j y ∈ C \ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num)) :=
    fun y => hY.subset (mem_image_of_mem j y.2)
  have hnotR : ∀ y : H.half c, ((sP y : X.carrier)) ∉ insert foot Pc := fun y hy => by
    obtain ⟨⟨z, η⟩, ⟨rfl : z = 0, hη⟩, e⟩ := (hcR _).1 hy
    exact (hmemS y).2 ⟨(0, η), ⟨mem_ball_self one_pos,
      hall ▸ hUR ▸ Or.inr hη.1, hη.2⟩, e.trans (hsP y)⟩
  let s : C(H.half c, ((insert foot Pc)ᶜ : Set X.carrier)) :=
    ⟨fun y => ⟨sP y, hnotR y⟩, (continuous_subtype_val.comp sP.continuous).subtype_mk _⟩
  have hs : ∀ y, (Φ (s y) : W) = j y := hsP
  obtain ⟨hsurR, hkerR⟩ := exists_strands_group_of_clopen E hW hflat hnum hj hpos hL hR hLR
    (hUR.symm ▸ hall ▸ hC) hCc (hUR.symm ▸ hall ▸ hrest) (hUR.symm ▸ hall ▸ hY) Φ hcR s hs h.base
  -- the map to the tubed surface
  obtain ⟨e₀, he₀, he₀b⟩ := E.exists_retract_discs hW hflat
    (A := strandArcs P.num L ∪ strandArcs P.num K) (B := strandArcs P.num {i})
    (hUi.symm ▸ hall ▸ (isArcs_strandArcs hpn (insert i L)).union (isArcs_strandArcs hpn K))
  have hdom' : ∀ p : ({foot}ᶜ : Set X.carrier), (Φ p : W) ∈
      E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K ∪ strandArcs P.num {i}) \
        E.centres (strandArcs P.num {i}) := fun p =>
    ⟨hUi.symm ▸ hC (Φ p).2, fun hp => p.2 (Φ.injective (Subtype.ext
      ((honly (Φ p).2 hp).trans hfootΦ.symm)))⟩
  let e : C(({foot}ᶜ : Set X.carrier), T.carrier) :=
    ⟨fun p => ΦT.symm (e₀ ⟨Φ p, hdom' p⟩), ΦT.symm.continuous.comp (e₀.continuous.comp
      ((continuous_subtype_val.comp (Φ.continuous.comp continuous_subtype_val)).subtype_mk _))⟩
  have he : ∀ p, (ΦT (e p) : W) = e₀ ⟨Φ p, hdom' p⟩ := fun p => by simp [e]
  have heK : ∀ (p : ({foot}ᶜ : Set X.carrier)), (p : X.carrier) ∈ Pc →
      (ΦT (e p) : W) = Φ p := fun p hp => by
    rw [he]
    refine he₀ _ fun ⟨⟨w, η⟩, ⟨_, hη⟩, e'⟩ => ?_
    obtain ⟨⟨w', η'⟩, ⟨-, hη'⟩, e''⟩ := (hPc _).1 hp
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (E.isOpenEmbedding_hat.injective (e'.trans e''.symm))
    exact disjoint_left.1 hdiK hη.1 hη'.1
  have heP : ∀ p : ({foot}ᶜ : Set X.carrier), (p : X.carrier) ∈ Pc → e p ∈ Q := fun p hp => by
    rw [hQ, heK p hp]
    exact (hPc _).1 hp
  have hoff : ∀ p : ((insert foot Pc)ᶜ : Set X.carrier),
      (p : X.carrier) ∈ ({foot}ᶜ : Set X.carrier) := fun p h => p.2 (.inl h)
  have heQ : ∀ p : ((insert foot Pc)ᶜ : Set X.carrier), e ⟨p, hoff p⟩ ∉ Q := fun p hp => by
    obtain ⟨⟨z, η⟩, ⟨rfl : z = 0, hη⟩, e'⟩ := (hQ _).1 hp
    rw [he] at e'
    by_cases hball : (Φ p : W) ∈ E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num {i}))
    · obtain ⟨⟨w, η'⟩, ⟨hw, -⟩, h'⟩ := he₀b ⟨Φ p, hdom' ⟨p, hoff p⟩⟩ hball
      have h0 := congrArg Prod.fst (E.isOpenEmbedding_hat.injective (h'.trans e'.symm))
      exact one_ne_zero ((mem_sphere_zero_iff_norm.1 hw).symm.trans
        ((congrArg norm h0).trans norm_zero))
    · exact p.2 (.inr ((hPc _).2 ⟨(0, η), ⟨mem_singleton 0, hη⟩, e'.trans (he₀ _ hball)⟩))
  let emb : C(((insert foot Pc)ᶜ : Set X.carrier), (Qᶜ : Set T.carrier)) :=
    ⟨fun p => ⟨e ⟨p, hoff p⟩, heQ p⟩,
      (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hemb : ∀ y, emb (s y) = sT (h.incl y) := fun y => Subtype.ext <| ΦT.injective <|
    Subtype.ext <| by
      show (ΦT (e ⟨_, hoff (s y)⟩) : W) = (ΦT (sT (h.incl y)) : W)
      rw [he, hsT]
      refine (he₀ _ fun hb => (hmemS y).2 ?_).trans (hs y)
      obtain ⟨⟨w, η⟩, ⟨hw, hη⟩, e'⟩ := hb
      exact ⟨(w, η), ⟨hw, hUi ▸ Or.inr hη.1, hη.2⟩, e'.trans (hs y)⟩
  -- the piece at the foot
  have hpiece : ∀ (l : ℕ) (p : X.carrier) (_ : p ∈ insert foot Pc)
      (_ : Circle.exp (π * l / P.num) ∈ caps P (strandArcs P.num (insert i K)))
      (_ : (Φ p : W) = E.hat (0, Circle.exp (π * l / P.num)))
      (f : C(Circle, H.half c)) (_ : ∀ u, (f u : M) = S.circle l u)
      (g : FundamentalGroup (H.half c) h.base) (_ : RepresentsLoop g f),
      ∃ v : Piece (s h.base)
        (Subtype.val ⁻¹' range (d p) : Set ((insert foot Pc)ᶜ : Set X.carrier)),
        FundamentalGroup.map s h.base g • v = v ∧ ∀ g', g' • v = v →
          g' ∈ Subgroup.zpowers (FundamentalGroup.map s h.base g) := by
    intro l p hp hl hpl f hf g hg
    refine exists_piece_of_representsLoop (hd _ hp) ((hd0 _ hp).symm ▸ hp)
      (by rw [hd0 _ hp]; exact hdR _ hp) (f := s.comp f) (fun u => ?_) (hg.map s)
    refine Φ.injective (Subtype.ext ((hs _).trans (Eq.trans ?_ (hdhat _ _ hl hpl u).symm)))
    rw [hrim, hf]
  obtain ⟨vf, hvf, hvgen⟩ := hpiece a foot (mem_insert _ _) hθR hfootΦ h.leftCircle
    (fun _ => rfl) h.boundary (representsLoop_circleClass _)
  let En : TubeEnd y₀ :=
    { surface := X, connected := hXc, punctures := Pc, foot := foot, foot_notMem := hfootP
      finite := L'.finite, disc := d, isOpenEmbedding_disc := hd, disc_zero := hd0
      disc_inter := hdR, disjoint_disc := hdis, map := e, map_mem := heP, emb := emb
      emb_eq := fun p _ => rfl, base := s h.base, path := p₀.cast rfl (hemb h.base)
      vertex := vf, loop := FundamentalGroup.map s h.base h.boundary, mem_zpowers := hvgen }
  have hs₀ : s h.base = En.base := rfl
  have hms : ∀ g, mapOfEq s hs₀ g = FundamentalGroup.map s h.base g := fun g =>
    mapOfEq_rfl_apply s g
  have hfill : ∀ g, FundamentalGroup.map En.fillIncl En.base (FundamentalGroup.map s h.base g) =
      FundamentalGroup.map sP h.base g := fun g => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    rfl
  refine ⟨N, i₁, i₂, i₃, i₄, i₅, ν, En, Φ, L', s, hs₀, ι, hb₀, hs, hPc, fun x => ?_, ?_, ?_,
    fun g => ?_, (hms _).symm, fun g hg => ?_, hbij, fun g => ?_, fun p hp => ?_,
    fun k' hk' hc => ?_, hι, hfix, hmem, hdom, hsm, hreg, hzero, hside⟩
  · obtain ⟨g, rfl⟩ := hsurR x
    exact ⟨g, hms g⟩
  · intro g hg
    rw [MonoidHom.mem_ker, hms, ← MonoidHom.mem_ker, hkerR]
    exact hg
  · intro g hg
    rw [MonoidHom.mem_ker, hms, ← MonoidHom.mem_ker, hkerR] at hg
    exact hg
  · rw [hms]
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    show fundamentalGroupMulEquivOfPath (p₀.cast rfl (hemb h.base)).symm
      (fromPath (qmk ((l.map s.continuous).map emb.continuous))) =
        fundamentalGroupMulEquivOfPath p₀.symm
          (fromPath (qmk ((l.map h.incl.continuous).map sT.continuous)))
    simp only [fundamentalGroupMulEquivOfPath_apply]
    refine congrArg fromPath ?_
    rw [show (l.map s.continuous).map emb.continuous =
      ((l.map h.incl.continuous).map sT.continuous).cast (hemb h.base) (hemb h.base) from
        Path.ext (funext fun t => hemb (l t))]
    simp only [← Path.Homotopic.Quotient.mk_trans, Path.symm_symm]
    exact congrArg qmk (Path.ext (funext fun t => by simp [Path.trans_apply]))
  · rw [hms] at hg
    exact hkerP.le ((hfill g).symm.trans hg)
  · rw [hms, hfill]
    exact hkey g
  · obtain ⟨⟨z, η⟩, ⟨rfl : z = 0, hη⟩, e'⟩ := (hPc p).1 hp
    obtain ⟨l, hl, rfl⟩ := mem_caps_strandArcs.1 hη
    have hlc : decide (Odd l) = c := (hCk l).1 (e'.symm ▸ (Φ p).2)
    refine ⟨l, ⟨fun u => ⟨S.circle l u, hlc ▸ H.circle_mem l u⟩,
      (S.circle l).continuous.subtype_mk _⟩, hl, fun u => rfl, fun g hg => ?_⟩
    obtain ⟨v, hv, -⟩ := hpiece l p (mem_insert_of_mem _ hp)
      (mem_caps_strandArcs.2 ⟨l, by
        obtain ⟨m, hm, hlm⟩ := hl
        exact ⟨m, Finset.mem_insert_of_mem hm, hlm⟩, rfl⟩) e'.symm _ (fun u => rfl) g hg
    exact ⟨v, (hms g).symm ▸ hv⟩
  · have hη : Circle.exp (π * k' / P.num) ∈ caps P (strandArcs P.num K) :=
      mem_caps_strandArcs.2 ⟨k', hk', rfl⟩
    let p := Φ.symm ⟨_, (hCk k').2 hc⟩
    have hp : p ∈ Pc := (hPc p).2 ⟨(0, _), ⟨mem_singleton 0, hη⟩, by simp [p]⟩
    have hpf : p ≠ foot := fun e => hfootP (e ▸ hp)
    refine ⟨⟨p, hpf⟩, hp, ?_⟩
    rw [show (ΦT (En.map ⟨p, hpf⟩) : W) = Φ p from heK ⟨p, hpf⟩ hp]
    simp [p]

end CyclicSurgery.Split.DoubledHalves

end
