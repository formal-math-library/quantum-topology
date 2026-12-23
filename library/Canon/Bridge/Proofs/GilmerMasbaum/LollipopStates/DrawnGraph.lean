/-
A lollipop tree as a tree drawn below a row of holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.Transfer
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.CurveClass
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.RegionMap
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.VertexDisc
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Compare
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Main
import Canon.Bridge.Proofs.GilmerMasbaum.TreeColourings
import Canon.Lemmas.Skein.StripGraph.ReparamClass

/-!
# A lollipop tree drawn in the planar region

The surface of a lollipop tree is carried onto the planar region so that the tree, with some
edges reversed and its strips and discs thinned, becomes a tree drawn below the row of holes.

## Main results

* `Canon.BHMVPlanar.exists_drawnGraph`: the drawing.
-/

noncomputable section

open Set Filter Complex Function
open scoped Topology ContDiff Manifold

namespace Canon

variable {nV nE g : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot slot₀ : Fin nE → Bool → Fin 3}

/-- A tree whose root edge is among the lower edges of two trees, read in other slots, is upright
when these lower edges are in the slot `0`. -/
theorem LollipopIncidence.upright_of_labels (hI₀ : LollipopIncidence ends loop slot₀)
    {L₀ R₀ : EdgeTree nE g} (hL₀ : L₀.Hangs ends loop slot₀) (hR₀ : R₀.Hangs ends loop slot₀)
    (hI : LollipopIncidence ends loop slot)
    (hslot : ∀ S a b, EdgeTree.InPair L₀ R₀ S a b → slot S.label.1 S.label.2 = 0) :
    ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot →
      (∃ S a b, EdgeTree.InPair L₀ R₀ S a b ∧ S.label = T.label) → T.Upright slot
  | .leaf h i, _, ⟨S, a, b, hS, he⟩ => by
    have := hslot S a b hS
    rwa [he] at this
  | .node h l r, hT, ⟨S, a, b, hS, he⟩ => by
    have h0 := hslot S a b hS
    rw [he] at h0
    obtain ⟨n1, n2, -⟩ := hI.node_ne hT
    obtain ⟨-, hl, hr, hlv, hrv, -, -⟩ := id hT
    rcases S with ⟨h', i⟩ | ⟨h', l', r'⟩ <;> obtain rfl : h = h' := he.symm
    · exact absurd (hS.hangs hL₀ hR₀).2 (hI.node_ne_loop hT i)
    obtain ⟨c1, c2⟩ := hS.children
    have key : ∀ c : EdgeTree nE g, h.1 ≠ c.label.1 →
        ends c.label.1 (!c.label.2) = ends h.1 h.2 →
          ∃ S a b, EdgeTree.InPair L₀ R₀ S a b ∧ S.label = c.label := fun c hne hv => by
      rcases hI₀.eq_of_node (hS.hangs hL₀ hR₀) (h' := (c.label.1, !c.label.2)) hv with e | e | e
      · exact absurd (congrArg Prod.fst e).symm hne
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact ⟨l', a, b + 1, c1, (Prod.ext e1 (Bool.not_inj e2)).symm⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact ⟨r', _, b + 1, c2, (Prod.ext e1 (Bool.not_inj e2)).symm⟩
    exact ⟨h0, upright_of_labels hI₀ hL₀ hR₀ hI hslot hl (key l n1 hlv),
      upright_of_labels hI₀ hL₀ hR₀ hI hslot hr (key r n2 hrv)⟩

namespace BHMVPlanar

variable {X Y : Fin nV → ℝ} {η τ : ℝ} {strip strip' : Fin nE → ℝ × ℝ → ℝ × ℝ}

/-- A rising strip is seen on the square alone. -/
theorem IsRisingStrip.congr_strip {e : Fin nE} {x y : ℝ} {w : Fin nV} {k n : ℕ}
    (h : IsRisingStrip X Y η strip e x y w k n)
    (hs : EqOn (strip e) (strip' e) stripSquare) : IsRisingStrip X Y η strip' e x y w k n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun s hs' => ?_, fun p hp => ?_⟩
  · rw [← hs (x := (0, s)) ⟨left_mem_Icc.2 zero_le_one, hs'⟩,
      ← hs (x := (1, s)) ⟨right_mem_Icc.2 zero_le_one, hs'⟩]
    exact h2 s hs'
  · rw [← hs hp]
    exact h3 p hp

/-- The strip of a loop is seen on the square alone. -/
theorem IsArchStrip.congr_strip {e : Fin nE} {v : Fin nV} {k : ℕ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (h : IsArchStrip X Y η τ strip e v k)
    (hs : EqOn (strip e) (strip' e) stripSquare) : IsArchStrip X Y η τ strip' e v k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun s hs' => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hs (x := (0, s)) ⟨left_mem_Icc.2 zero_le_one, hs'⟩,
      ← hs (x := (1, s)) ⟨right_mem_Icc.2 zero_le_one, hs'⟩,
      ← hs (x := (τ, s)) ⟨⟨hτ.1.le, by linarith [hτ.2]⟩, hs'⟩,
      ← hs (x := (1 - τ, s)) ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, hs'⟩]
    exact h2 s hs'
  · rw [← hs hp]
    exact h3 p hp
  · rw [← hs hp]
    exact h4 p hp

/-- One drawn tree is seen on the squares of the strips alone. -/
theorem DrawnTree.congr_strip (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (hs : ∀ e, EqOn (strip e) (strip' e) stripSquare) :
    ∀ {T : EdgeTree nE g} {k : ℕ}, DrawnTree ends loop X Y η τ strip T k →
      DrawnTree ends loop X Y η τ strip' T k
  | .leaf _ _, _, h => ⟨h.1, h.2.congr_strip hτ (hs _)⟩
  | .node _ _ _, _, h => ⟨h.1, h.2.1.congr_strip (hs _), h.2.2.1.congr_strip (hs _),
      DrawnTree.congr_strip hτ hs h.2.2.2.1, DrawnTree.congr_strip hτ hs h.2.2.2.2⟩

/-- A drawn graph is seen on the squares of the strips alone. -/
theorem IsTreeDrawing.congr_strip {disc : Fin nV → Set (ℝ × ℝ)} {L R : EdgeTree nE g}
    (h : IsTreeDrawing ends loop X Y η τ strip disc L R)
    (hs : ∀ e, EqOn (strip e) (strip' e) stripSquare) :
    IsTreeDrawing ends loop X Y η τ strip' disc L R := by
  refine ⟨h.height_pos, h.part_mem, h.disc_mem, h.root_level, fun s hs' => ?_, fun p hp => ?_,
    h.left.congr_strip h.part_mem hs, h.right.congr_strip h.part_mem hs⟩
  · rw [← hs _ (x := (0, s)) ⟨left_mem_Icc.2 zero_le_one, hs'⟩,
      ← hs _ (x := (1, s)) ⟨right_mem_Icc.2 zero_le_one, hs'⟩]
    exact h.root_ends s hs'
  · rw [← hs _ hp]
    exact h.root_mem p hp

/-- A planar spine with the ends of a graph of trivalent vertices has its incidences. -/
theorem lollipopIncidence_spine {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {G : Skein.StripGraph F nV nE}
    (hloop : WRT.IsClosedLollipopShape G loop) (h3 : ∀ v, (G.halfEdges v).card = 3)
    {S : Standardisation.PlanarSpine nV nE g} (hSe : S.ends = G.ends) (hSl : S.loop = loop)
    (hST : S.IsTree) : LollipopIncidence G.ends loop S.slot where
  loop_injective := hloop.1
  ends_eq_iff := hloop.2.1
  card_ends := h3
  slot_injective h h' hv hs := by
    obtain ⟨e1, e2⟩ := S.slot_injective (hSe.symm ▸ hv) hs
    exact Prod.ext e1 e2
  connected v w := by
    refine Relation.ReflTransGen.mono (fun a b => ?_) _ _ (hST.1 v w)
    rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rw [hSl] at he <;> rw [hSe] at h1 h2
    · exact ⟨e, he, false, h1, h2⟩
    · exact ⟨e, he, true, h2, h1⟩
  card_edges := by
    classical
    rw [Nat.card_eq_fintype_card, ← hST.2]
    exact congrArg (· + 1) (Fintype.card_congr (Equiv.subtypeEquivRight fun e => by rw [hSl]))

/-- A graph with some edges reversed, the strips reparametrised across and the discs made
smaller, the ends of the strips in them. -/
theorem exists_reparamGraph {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (G : Skein.StripGraph F nV nE) (rev : Fin nE → Bool) {φ : Fin nE → ℝ → ℝ}
    (hφ : ∀ e, ContDiff ℝ ∞ (φ e)) (hφi : ∀ e, Injective (φ e))
    (hφd : ∀ e s, deriv (φ e) s ≠ 0) (hφm : ∀ e, MapsTo (φ e) (Icc (-1) 1) (Icc (-1) 1))
    {disc' : Fin nV → Set F} (hsub : ∀ v, disc' v ⊆ G.disc v)
    (hball : ∀ v, Nonempty (disc' v ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hend : ∀ e b, ∀ s ∈ Icc (-1 : ℝ) 1,
      G.strip e (if b then 1 else 0, φ e s) ∈ disc' (G.ends e b)) :
    ∃ G' : Skein.StripGraph F nV nE,
      (∀ e b, G'.ends e b = G.ends e (xor b (rev e))) ∧ G'.disc = disc' ∧
      ∀ e p, G'.strip e p = G.strip e (if rev e then 1 - p.1 else p.1, φ e p.2) := by
  set R := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let ℓ : Fin nE → ℝ × ℝ → ℝ × ℝ := fun e p => (if rev e then 1 - p.1 else p.1, φ e p.2)
  have hm : ∀ e, MapsTo (ℓ e) R R := fun e p hp => ⟨by
    obtain ⟨h1, h2⟩ := hp.1
    cases h : rev e <;> simp [ℓ, h, h1, h2], hφm e hp.2⟩
  have hℓi : ∀ e, Injective (ℓ e) := fun e p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Prod.ext ?_ (hφi e h2)
    cases hr : rev e <;> simpa [ℓ, hr] using h1
  have hbool : ∀ b c : Bool, (if c then (1 : ℝ) - (if b then 1 else 0) else if b then 1 else 0) =
      if xor b c then 1 else 0 := fun b c => by cases b <;> cases c <;> simp
  have hℓs : ∀ e, ContDiff ℝ ∞ (ℓ e) := fun e => by
    cases hr : rev e
    · simpa [ℓ, hr] using contDiff_fst.prodMk ((hφ e).comp contDiff_snd)
    · simpa [ℓ, hr] using (contDiff_const.sub contDiff_fst).prodMk ((hφ e).comp contDiff_snd)
  refine ⟨{
    ends := fun e b => G.ends e (xor b (rev e))
    disc := disc'
    strip := fun e p => G.strip e (ℓ e p)
    valence_le := fun v => by
      refine le_trans (Finset.card_le_card_of_injOn (fun h => (h.1, xor h.2 (rev h.1))) ?_ ?_)
        (G.valence_le v)
      · intro h hh
        simpa using hh
      · intro h _ h' _ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2⟩ := he
        rw [h1] at h2
        exact Prod.ext h1 (by simpa using h2)
    disc_homeomorph := hball
    disjoint_disc := fun v w h => (G.disjoint_disc v w h).mono (hsub v) (hsub w)
    contMDiffOn_strip := fun e =>
      (G.contMDiffOn_strip e).comp (hℓs e).contMDiff.contMDiffOn (hm e)
    mfderivWithin_strip_injective := fun e q hq => ?_
    strip_injective := fun e e' q hq q' hq' h => by
      obtain ⟨rfl, h'⟩ := G.strip_injective e e' _ (hm e hq) _ (hm e' hq') h
      exact ⟨rfl, hℓi e h'⟩
    strip_inter_disc := fun e v => ?_ }, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  · have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) R q :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq)
    have hg := ((G.contMDiffOn_strip e (ℓ e q) (hm e hq)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
    have hd := ((hℓs e).differentiable (by simp) q).hasFDerivAt
    rw [show (fun p => G.strip e (ℓ e p)) = G.strip e ∘ ℓ e from rfl,
      (hg.comp q hd.hasMFDerivAt.hasMFDerivWithinAt (hm e)).mfderivWithin huniq]
    intro v w h
    have h2 : fderiv ℝ (ℓ e) q v = fderiv ℝ (ℓ e) q w :=
      G.mfderivWithin_strip_injective e _ (hm e hq) h
    have hφ' : HasFDerivAt (fun p : ℝ × ℝ => φ e p.2)
        (deriv (φ e) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      ((hφ e).differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    obtain ⟨v₁, v₂⟩ := v
    obtain ⟨w₁, w₂⟩ := w
    cases hr : rev e
    · have hl : HasFDerivAt (ℓ e) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv (φ e) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
        simpa [ℓ, hr] using (hasFDerivAt_fst (p := q)).prodMk hφ'
      rw [hl.fderiv] at h2
      exact Prod.ext_iff.2 (by simpa [hφd] using h2)
    · have hl : HasFDerivAt (ℓ e) ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv (φ e) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
        simpa [ℓ, hr] using ((hasFDerivAt_fst (p := q)).const_sub 1).prodMk hφ'
      rw [hl.fderiv] at h2
      exact Prod.ext_iff.2 (by simpa [hφd] using h2)
  · ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      have hmem : G.strip e (ℓ e p) ∈ G.strip e '' R ∩ G.disc v :=
        ⟨mem_image_of_mem _ (hm e hp), hsub v hx⟩
      rw [G.strip_inter_disc] at hmem
      obtain ⟨b, hb, s, hs, he⟩ := hmem
      have hp' := Prod.ext_iff.1 (G.strip_injective e e _ ⟨by cases b <;> simp, hs⟩ _ (hm e hp)
        he).2
      refine ⟨xor b (rev e), by simpa [Bool.xor_assoc] using hb, p.2, hp.2, ?_⟩
      obtain ⟨hp1, -⟩ := hp'
      refine congrArg (G.strip e ∘ ℓ e) (Prod.ext ?_ rfl)
      revert hp1
      cases b <;> cases hr : rev e <;> simp [ℓ, hr] <;> intro h <;> linarith
    · rintro ⟨b, hb, s, hs, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, ?_⟩
      show G.strip e (ℓ e _) ∈ disc' v
      rw [show ℓ e (if b then (1 : ℝ) else 0, s) = (if xor b (rev e) then 1 else 0, φ e s) from
        Prod.ext (hbool b (rev e)) rfl, ← hb]
      exact hend e _ s hs

open Skein.Torus (planeManifoldOrientation)
open Standardisation (stateRect armRect bandCore bandRect)

/-- **A lollipop tree drawn below the holes.**  The surface of a lollipop tree of genus at least
two is carried onto the planar region; the tree, with some edges reversed, thinner strips and
smaller discs, has the same skein elements and becomes a tree drawn below the row of holes. -/
theorem exists_drawnGraph {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] (hg : 2 ≤ g)
    {G : Skein.StripGraph F nV nE} (hG : WRT.IsClosedLollipopTree G loop)
    (o : Manifold.Orientation (𝓡 2) F) :
    ∃ (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
      (_ : Canon.IsOrientationPreserving o.toOther
        (planeManifoldOrientation.restrict (planarRegion g)) ψ)
      (slot : Fin nE → Bool → Fin 3) (L R : EdgeTree nE g) (π : Fin g ≃ Fin g)
      (X Y : Fin nV → ℝ) (η τ : ℝ) (rev : Fin nE → Bool) (G' : Skein.StripGraph F nV nE),
      LollipopIncidence G.ends loop slot ∧ L.Hangs G.ends loop slot ∧
        R.Hangs G.ends loop slot ∧ R.label = (L.label.1, !L.label.2) ∧ L.Upright slot ∧
        R.Upright slot ∧ L.leaves ++ R.leaves = List.ofFn π ∧
      (∀ e b, G'.ends e b = G.ends e (xor b (rev e))) ∧ rev L.label.1 = L.label.2 ∧
      (∀ i, slot (loop i) (rev (loop i)) = 2) ∧
      (∀ e, e ∉ range loop → e ≠ L.label.1 → slot e (rev e) ≠ 0) ∧
      IsTreeDrawing G.ends loop X Y η τ (fun e p => (ψ (G'.strip e p) : ℝ × ℝ))
        (fun v => (fun x => (ψ x : ℝ × ℝ)) '' G'.disc v) L R ∧
      ∀ (A : ℂˣ) (colour : Fin nE → ℕ),
        (∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1) →
        (∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1)) →
        (∀ e, ∀ j : ℕ, j < colour e →
          IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) →
        ∀ x, G'.IsColouredSkein o A colour x ↔ G.IsColouredSkein o A colour x := by
  classical
  have h3 : ∀ v, (G.halfEdges v).card = 3 := by
    rcases hG.2.2.2.2 with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  -- the parents, from any first drawing
  have hne : ∀ v, (G.halfEdges v).Nonempty := fun v => Finset.card_pos.1 (by rw [h3 v]; norm_num)
  choose root₁ hroot₁ using hne
  obtain ⟨S₁, -, -, -, hS₁e, hS₁l, -, hS₁T, -⟩ :=
    Standardisation.Extraction.exists_planarSpine G hG o root₁ (fun v _ => hroot₁ v)
      (r := 0) one_pos
  have hI₁ := lollipopIncidence_spine hG.2.2 h3 hS₁e hS₁l hS₁T
  obtain ⟨L₁, R₁, hL₁, hR₁, hLR₁⟩ := hI₁.exists_rootEdge (by omega)
  choose sub ca cb hsub hv using hI₁.exists_inPair hL₁ hR₁ hLR₁
  obtain ⟨S, e, sgn, σ, hSe, hSl, hSun, hST, -, hei, he, herange, heo, hsq, hroot, hsgn, hσ, hσd,
    -, hσm, hband⟩ := Standardisation.Extraction.exists_planarSpine G hG o (fun v => (sub v).label)
      (fun v _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hv v⟩) (r := 0) one_pos
  have hI := lollipopIncidence_spine hG.2.2 h3 hSe hSl hST
  -- the lower edges are in the slot zero
  have hslot : ∀ T a b, EdgeTree.InPair L₁ R₁ T a b → S.slot T.label.1 T.label.2 = 0 := by
    intro T a b hT
    obtain ⟨hT', -, -⟩ := hI₁.inPair_unique hL₁ hR₁ hLR₁ (hsub _) hT (hv _)
    rcases T with ⟨h, i⟩ | ⟨h, l, r⟩
    · have hh := hT.hangs hL₁ hR₁
      refine S.slot_eq_zero_of_ends_leaf (i := i) ?_ fun he => hh.1 ⟨i, ?_⟩
      · simpa only [Standardisation.PlanarSpine.leaf, hSe, hSl, EdgeTree.label] using hh.2
      · rw [← hSl]
        exact he.symm
    · have hh := hT.hangs hL₁ hR₁
      have := hroot (G.ends h.1 h.2) fun i he => hI₁.node_ne_loop hh i he.symm
      rwa [show sub (G.ends h.1 h.2) = EdgeTree.node h l r from hT'] at this
  obtain ⟨L, hLl, hL⟩ := hI.exists_hangs L₁.label hL₁.label_notMem
  obtain ⟨R, hRl, hR⟩ := hI.exists_hangs R₁.label hR₁.label_notMem
  have hLR : R.label = (L.label.1, !L.label.2) := by rw [hRl, hLl, hLR₁]
  have hLu : L.Upright S.slot := hI₁.upright_of_labels hL₁ hR₁ hI hslot hL
    ⟨L₁, 0, 0, .inl (.here _ _ _), hLl.symm⟩
  have hRu : R.Upright S.slot := hI₁.upright_of_labels hL₁ hR₁ hI hslot hR
    ⟨R₁, _, 0, .inr (.here _ _ _), hRl.symm⟩
  obtain ⟨π, hπ, -⟩ := hI.exists_leafOrder hL hR hLR
  obtain ⟨S₀, X, Y, η, τ, rev, h₀e, h₀l, h₀s, h₀un, h₀T, h₀p, h₀r, hrev, hrev2, hrev0, hdraw⟩ :=
    hI.exists_treeModel hg hL hR hLR hLu hRu hπ
  obtain ⟨Ψ, hΨd, hΨp, hΨrect, hΨarm, hΨband⟩ :=
    Standardisation.PlanarSpine.exists_diffeomorph_of_isUnnested (hSe.trans h₀e.symm)
      (hSl.trans h₀l.symm) h₀s.symm h₀un hSun h₀T
  -- the surface in the plane less the centres
  set e' : F → ℂ := Ψ.symm ∘ e
  have he' : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e' := fun x =>
    IsLocalDiffeomorphAt.comp (hf := he x) (hg := Ψ.symm.isLocalDiffeomorph (e x))
  have he'i : Injective e' := Ψ.symm.injective.comp hei
  have he'r : range e' = (range fun j : Fin g => (petalCentre j : ℂ))ᶜ := by
    ext z
    have key : z ∈ range e' ↔ Ψ z ∈ range e := by
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, (Ψ.apply_symm_apply _).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, by simp only [e', comp_apply, hx, Ψ.symm_apply_apply]⟩
    rw [key, herange]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ⟨π.symm i, (h₀p i).symm.trans (Ψ.injective ((hΨp i).trans hi))⟩
    · rintro ⟨j, rfl⟩
      exact ⟨π j, by rw [← hΨp, h₀p, Equiv.symm_apply_apply]⟩
  have he'o : o.Preserves PlanarDomain.planeOrientation e' := fun x => by
    refine Manifold.Orientation.PreservesAt.ofModel_comp _ (heo x) ?_
      (Ψ.symm.contDiff.differentiable (by simp) _) ((he.contMDiff x).mdifferentiableAt (by simp))
    have h := Schoenflies.det_fderiv_symm_mul_det_fderiv Ψ.toHomeomorph
      (z := Ψ.symm (e x)) Ψ.contDiff.contDiffAt Ψ.symm.contDiff.contDiffAt
    have h' : (fderiv ℝ Ψ.symm (e x)).det * (fderiv ℝ Ψ (Ψ.symm (e x))).det = 1 := by
      simpa using h
    have h'' : 0 < (fderiv ℝ Ψ.symm (e x)).det * (fderiv ℝ Ψ (Ψ.symm (e x))).det := by
      rw [h']
      exact one_pos
    exact pos_of_mul_pos_left h'' (hΨd _).le
  obtain ⟨ψ, hψ, hψK⟩ := exists_diffeomorph_planarRegion he' he'i he'r he'o S₀.isCompact_core h₀r
  -- the reversals and the widths
  set c : Fin nE → ℝ := fun j =>
    if rev j then -(if j = L.label.1 then (1 : ℝ) else -1) else if j = L.label.1 then 1 else -1
  have hc : ∀ j, c j = 1 ∨ c j = -1 := fun j => by
    simp only [c]
    split_ifs <;> norm_num
  set φ : Fin nE → ℝ → ℝ := fun j s => sgn j * σ (c j * s)
  have hcs : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1, c j * s ∈ Icc (-1 : ℝ) 1 := fun j s hs => by
    rcases hc j with h | h <;> rw [h] <;> constructor <;> linarith [hs.1, hs.2]
  have hne0 : ∀ j, sgn j ≠ 0 ∧ c j ≠ 0 := fun j => by
    constructor
    · rcases hsgn j with h | h <;> rw [h] <;> norm_num
    · rcases hc j with h | h <;> rw [h] <;> norm_num
  have hφ : ∀ j, ContDiff ℝ ∞ (φ j) := fun j =>
    contDiff_const.mul (hσ.comp (contDiff_const.mul contDiff_id))
  have hφi : ∀ j, Injective (φ j) := fun j s s' h => mul_left_cancel₀ (hne0 j).2
    ((strictMono_of_deriv_pos hσd).injective (mul_left_cancel₀ (hne0 j).1 h))
  have hφd : ∀ j s, deriv (φ j) s ≠ 0 := fun j s => by
    have h : HasDerivAt (φ j) (sgn j * (deriv σ (c j * s) * (c j * 1))) s :=
      ((hσ.differentiable (by simp) (c j * s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_mul (c j))).const_mul (sgn j)
    rw [h.deriv]
    exact mul_ne_zero (hne0 j).1 (mul_ne_zero (hσd _).ne' (by simpa using (hne0 j).2))
  have hφm : ∀ j, MapsTo (φ j) (Icc (-1) 1) (Icc (-1) 1) := fun j s hs => by
    obtain ⟨h1, h2⟩ := hσm (Icc_subset_Icc (by norm_num) (by norm_num) (hcs j s hs))
    simp only [φ]
    rcases hsgn j with h | h <;> rw [h] <;> constructor <;> linarith
  -- the bands and the squares seen from the model
  have hbandM : ∀ j, ∀ z ∈ bandCore, e' (G.strip j (z.re, sgn j * σ z.im)) = S₀.band j z := by
    intro j z hz
    show Ψ.symm (e _) = _
    rw [← hband j z (Standardisation.bandCore_subset hz), ← hΨband j z hz, Ψ.symm_apply_apply]
  set A₀ : Set ℂ := stateRect ∪ ⋃ k, armRect k
  have hA₀ : A₀ ⊆ Standardisation.stdSquare :=
    union_subset Standardisation.stateRect_subset
      (iUnion_subset fun k => Standardisation.armRect_subset k)
  have hchart : ∀ v, ∀ z ∈ A₀, ∃ x ∈ G.disc v, e' x = S₀.chart v z := fun v z hz => by
    obtain ⟨x, hx, hxe⟩ := hsq v (mem_image_of_mem _ (hA₀ hz))
    refine ⟨x, hx, ?_⟩
    show Ψ.symm (e x) = _
    refine Ψ.injective (show Ψ (Ψ.symm (e x)) = Ψ (S₀.chart v z) from ?_)
    rw [Ψ.apply_symm_apply, hxe]
    rcases hz with hz | hz
    · exact (hΨrect v z hz).symm
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      exact (hΨarm v k z hk).symm
  have hused : ∀ v k, ∃ j b, S₀.ends j b = v ∧ S₀.slot j b = k := fun v k => by
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (by rw [h3 v]; norm_num : 0 < (G.halfEdges v).card)
    obtain ⟨h', h1, h2⟩ := hI.exists_slot_eq h k
    exact ⟨h'.1, h'.2, by rw [h₀e, h1, (Finset.mem_filter.1 hh).2], by rw [h₀s, h2]⟩
  have hcore : ∀ v, S₀.chart v '' A₀ ⊆ S₀.core := fun v => by
    rintro _ ⟨z, hz | hz, rfl⟩
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨v, z, hz, rfl⟩))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      obtain ⟨j, b, rfl, rfl⟩ := hused v k
      exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, b, z, hk, rfl⟩))
  set disc' : Fin nV → Set F := fun v => e' ⁻¹' (S₀.chart v '' A₀)
  have hsub' : ∀ v, disc' v ⊆ G.disc v := by
    rintro v x ⟨z, hz, hxe⟩
    obtain ⟨x', hx', hx'e⟩ := hchart v z hz
    rwa [he'i (hxe.symm.trans hx'e.symm)]
  have hball : ∀ v, Nonempty (disc' v ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun v => by
    obtain ⟨x₀, -, -⟩ := hchart v 0 (Or.inl (by
      simp [stateRect, Complex.mem_reProdIm]; norm_num))
    have : Nonempty F := ⟨x₀⟩
    set q := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he'.contMDiff.continuous
      he'i he'.isOpenMap).toOpenPartialHomeomorph e' with hq
    have hin : ∀ z ∈ A₀, S₀.chart v z ∈ q.target := fun z hz => by
      obtain ⟨x, -, hx⟩ := hchart v z hz
      exact hx ▸ q.map_source (by simp [hq])
    have hinv : ∀ z ∈ A₀, e' (q.symm (S₀.chart v z)) = S₀.chart v z := fun z hz =>
      q.right_inv (hin z hz)
    have him : disc' v = (q.symm ∘ S₀.chart v) '' A₀ := by
      ext x
      refine ⟨fun ⟨z, hz, hx⟩ => ⟨z, hz, he'i ((hinv z hz).trans hx)⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hinv z hz).symm⟩
    rw [him]
    exact Standardisation.nonempty_homeomorph_image_vertexShape
      (q.continuousOn_symm.comp (S₀.chart v).continuous.continuousOn hin) fun z hz z' hz' h =>
        (S₀.chart v).injective ((hinv z hz).symm.trans ((congrArg e' h).trans (hinv z' hz')))
  have hend : ∀ j b, ∀ s ∈ Icc (-1 : ℝ) 1,
      G.strip j (if b then 1 else 0, φ j s) ∈ disc' (G.ends j b) := fun j b s hs => by
    have hz : (⟨if b then 1 else 0, c j * s⟩ : ℂ) ∈ bandCore :=
      ⟨by cases b <;> simp, hcs j s hs⟩
    show e' _ ∈ S₀.chart _ '' A₀
    rw [show φ j s = sgn j * σ (⟨if b then 1 else 0, c j * s⟩ : ℂ).im from rfl,
      hbandM j _ hz, (S₀.band_eq j b _ (Standardisation.bandCore_subset hz) rfl).eq_of_nhds, h₀e]
    refine mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨S₀.slot j b, ?_, ?_⟩))
    · obtain ⟨h1, h2⟩ := hcs j s hs
      rw [abs_le]
      generalize S₀.slot j b = k
      cases b <;> fin_cases k <;> simp [Standardisation.arm, Standardisation.slotSign] <;>
        constructor <;> linarith
    · rw [Standardisation.arm_end, Standardisation.slotSign_mul_self]
      exact ⟨by norm_num, le_rfl⟩
  obtain ⟨G', hG'e, hG'd, hG's⟩ := exists_reparamGraph G rev hφ hφi hφd hφm hsub' hball hend
  refine ⟨ψ, hψ, S.slot, L, R, π, X, Y, η, τ, rev, G', hI, hL, hR, hLR, hLu, hRu, hπ, hG'e, hrev,
    hrev2, hrev0, ?_, fun A colour hadm heven hΔ x =>
      (WRT.homotopyInvariant o ℂ A).isColouredSkein_iff_of_reparam G G' hG'e (fun v => hG'd ▸ hsub' v)
        (fun j => (hφ j).continuous.continuousOn) (fun j => (hφi j).injOn) hφm
        (fun j t _ s _ => hG's j (t, s)) hadm heven hΔ x⟩
  have hdisc : (fun v => (fun x => (ψ x : ℝ × ℝ)) '' G'.disc v) =
      fun v => equivRealProdCLM '' (S₀.chart v '' A₀) := funext fun v => by
    ext p
    rw [hG'd]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e' x, hx, (hψK x (hcore v hx)).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨x, -, hx⟩ := hchart v z hz
      refine ⟨x, show e' x ∈ _ by rw [hx]; exact mem_image_of_mem _ hz, ?_⟩
      show (ψ x : ℝ × ℝ) = _
      rw [hψK x (hx ▸ hcore v (mem_image_of_mem _ hz)), hx]
  rw [hdisc]
  refine hdraw.congr_strip fun j p hp => ?_
  obtain ⟨z, hzd, hzre, hzim⟩ : ∃ z : ℂ,
      z = readStrip (rev j) (if j = L.label.1 then (1 : ℝ) else -1) p ∧
      z.re = (if rev j then 1 - p.1 else p.1) ∧ z.im = c j * p.2 := by
    refine ⟨_, rfl, ?_, ?_⟩ <;> cases hr : rev j <;> simp [c, hr, readStrip]
  have hz : z ∈ bandCore := by
    refine Complex.mem_reProdIm.2 ⟨?_, ?_⟩
    · rw [hzre]
      obtain ⟨h1, h2⟩ := hp.1
      cases rev j <;> simp [h1, h2]
    · rw [hzim]
      exact hcs j _ hp.2
  have hG'z : G'.strip j p = G.strip j (z.re, sgn j * σ z.im) := by rw [hG's, hzre, hzim]
  show equivRealProdCLM (S₀.band j _) = (ψ (G'.strip j p) : ℝ × ℝ)
  rw [← hzd, hG'z, hψK _ ?_, hbandM j z hz]
  rw [hbandM j z hz]
  exact Or.inr (mem_iUnion.2 ⟨j, z, hz, rfl⟩)

end BHMVPlanar

end Canon
