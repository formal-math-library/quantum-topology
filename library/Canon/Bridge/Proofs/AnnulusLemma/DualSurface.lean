/-
The surface dual to the tree of a band, traced along the core only.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Fibration.Proofs.TracedPart
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Pieces
import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# The dual surface of the tree of a band

A band in the boundary of a smooth three-manifold has a smooth level on a neighbourhood whose
loops are powers of the core. The fundamental group acts on a tree whose vertices stand for the
pieces over the boundary off a region and the core, the two pieces at the band being the ends of
an edge fixed by powers of the core only. A surface dual to the tree has one parallel of the core
for its whole trace outside any neighbourhood of the region, carries that edge there, and has next
to each boundary point one of the ends of the edge at that point.

## Main definitions

* `AnnulusLemma.bandArc`: the arc of the band from the base point to a height.
* `AnnulusLemma.coreClass`: the class of the core.
* `AnnulusLemma.IsBandLevel`: a smooth level of a band.
* `AnnulusLemma.IsBandTree`: a tree on the pieces with the edge of the band.

## Main results

* `AnnulusLemma.exists_dualSurface_band`: the surface with its labels.
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Labelling Piece IsSmoothTwoSidedSurface IsPi1Injective manifoldBoundary)
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X]

/-- The arc of a band from the base point to a height. -/
def bandArc (η : C(Circle × ℝ, X)) (t : ℝ) : Path (η (1, 0)) (η (1, t)) where
  toFun u := η (1, (u : ℝ) * t)
  source' := by simp
  target' := by simp

/-- The arc of a band stays in the band. -/
theorem bandArc_mem (η : C(Circle × ℝ, X)) (t : ℝ) (u : unitInterval) : bandArc η t u ∈ range η :=
  mem_range_self _

/-- The class of the core of a band. -/
def coreClass (η : C(Circle × ℝ, X)) : FundamentalGroup X (η (1, 0)) :=
  Canon.curveClass (η.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0)))

/-- A smooth level of the band `η` on an open set `U` that meets the boundary in the band, all
loops of which at the base point are powers of the core. -/
structure IsBandLevel [ChartedSpace (EuclideanHalfSpace 3) X] (η : C(Circle × ℝ, X)) (U : Set X)
    (σ : X → ℝ) (φ : ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  isPathConnected : IsPathConnected U
  inter_boundary : U ∩ manifoldBoundary 3 X = range η
  contMDiffOn : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ U
  mem_Ioo : ∀ x ∈ U, σ x ∈ Ioo (-1 : ℝ) 1
  apply_band : ∀ z, σ (η z) = φ z.2
  continuous : Continuous φ
  strictMono : StrictMono φ
  map_zero : φ 0 = 0
  loop_mem : ∀ γ : Path (η (1, 0)) (η (1, 0)), (∀ u, γ u ∈ U) →
    FundamentalGroup.fromPath (qmk γ) ∈ Subgroup.zpowers (coreClass η)

/-- A tree with a map from the pieces over `D`, in which the pieces on the two sides of the band
are the ends of an edge that only powers of the core fix. -/
structure IsBandTree (η : C(Circle × ℝ, X)) {D : Set X} {V : Type*}
    [MulAction (FundamentalGroup X (η (1, 0))) V] (T : SimpleGraph V)
    (ν : Piece (η (1, 0)) D → V) (vl vr : V) : Prop where
  isTree : T.IsTree
  preservesAdj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup X (η (1, 0))) T
  noInversion : Canon.TreeSplitting.NoInversion (FundamentalGroup X (η (1, 0))) T
  map_smul : ∀ (g : FundamentalGroup X (η (1, 0))) w, ν (g • w) = g • ν w
  adj : T.Adj vl vr
  left : ∀ h : η (1, -1) ∈ D, ν (Piece.of h (qmk (bandArc η (-1)))) = vl
  right : ∀ h : η (1, 1) ∈ D, ν (Piece.of h (qmk (bandArc η 1))) = vr
  smul_left : ∀ g ∈ Subgroup.zpowers (coreClass η), g • vl = vl
  smul_right : ∀ g ∈ Subgroup.zpowers (coreClass η), g • vr = vr
  mem_zpowers : ∀ g : FundamentalGroup X (η (1, 0)), g • vl = vl → g • vr = vr →
    g ∈ Subgroup.zpowers (coreClass η)

/-- A vertex fixed by the loops of a path connected set labels that set. -/
theorem exists_labelling_const {x₀ : X} {V : Type*} [MulAction (FundamentalGroup X x₀) V]
    {U : Set X} (hU : IsPathConnected U) (hx₀ : x₀ ∈ U) {v : V}
    (hv : ∀ γ : Path x₀ x₀, (∀ u, γ u ∈ U) → FundamentalGroup.fromPath (qmk γ) • v = v) :
    ∃ L : Labelling (fun (g : FundamentalGroup X x₀) (w : V) => g • w) U,
      L.toFun x₀ hx₀ (qmk (Path.refl x₀)) = v := by
  let s : ∀ x, x ∈ U → Path x₀ x := fun x hx => (hU.joinedIn x₀ hx₀ x hx).somePath
  have hs : ∀ x hx u, s x hx u ∈ U := fun x hx => (hU.joinedIn x₀ hx₀ x hx).somePath_mem
  have hv' : ∀ γ : Path x₀ x₀, (∀ u, γ u ∈ U) →
      (FundamentalGroup.fromPath (qmk γ))⁻¹ • v = v := fun γ hγ =>
    inv_smul_eq_iff.2 (hv γ hγ).symm
  refine ⟨{
    toFun := fun x hx p => (FundamentalGroup.fromPath (p.trans (qmk (s x hx)).symm))⁻¹ • v
    map_loop := fun x hx g p => ?_
    map_path := fun x y hx hy p η hη => ?_ }, ?_⟩
  · rw [← mul_smul, ← mul_inv_rev]
    congr 2
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
  · let k : Path x₀ x₀ := ((s x hx).trans η).trans (s y hy).symm
    have hk : ∀ u, k u ∈ U := fun u => by
      have hu : k u ∈ range k := mem_range_self u
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at hu
      rcases hu with (⟨w, hw⟩ | ⟨w, hw⟩) | ⟨w, hw⟩
      exacts [hw ▸ hs x hx w, hw ▸ hη w, hw ▸ hs y hy w]
    have e : FundamentalGroup.fromPath ((p.trans (qmk η)).trans (qmk (s y hy)).symm) =
        FundamentalGroup.fromPath (qmk k) *
          FundamentalGroup.fromPath (p.trans (qmk (s x hx)).symm) := by
      show (p.trans (qmk η)).trans (qmk (s y hy)).symm =
        (p.trans (qmk (s x hx)).symm).trans (qmk k)
      simp only [k, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      congr 1
      rw [← Path.Homotopic.Quotient.trans_assoc (qmk (s x hx)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rw [e, mul_inv_rev, mul_smul, hv' k hk]
  · show (FundamentalGroup.fromPath _)⁻¹ • v = v
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    refine hv' _ fun u => ?_
    have hu := mem_range_self (f := (Path.refl x₀).trans (s x₀ hx₀).symm) u
    rw [Path.trans_range, Path.symm_range] at hu
    rcases hu with ⟨w, hw⟩ | ⟨w, hw⟩
    exacts [hw ▸ hx₀, hw ▸ hs x₀ hx₀ w]

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **The dual surface of the tree of a band.**  Outside a neighbourhood `R'` of the region it
meets the boundary in one parallel of the core, which carries the edge of the band. -/
theorem exists_dualSurface_band (hirr : Manifold3.IsIrreducible X) (η : C(Circle × ℝ, X))
    (hη : IsEmbedding η) (hηB : range η ⊆ manifoldBoundary 3 X) {U : Set X} {σ : X → ℝ}
    {φ : ℝ → ℝ} (hlev : IsBandLevel η U σ φ) {R R' D : Set X}
    (hD : D = manifoldBoundary 3 X \ (R ∪ η '' {z | z.2 = 0})) (hRc : IsCompact R)
    (hRR' : R ⊆ R')
    (hR'o : IsOpen (Subtype.val ⁻¹' R' : Set (manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η) R') {V : Type*} [MulAction (FundamentalGroup X (η (1, 0))) V]
    {T : SimpleGraph V} {ν : Piece (η (1, 0)) D → V} {vl vr : V}
    (htree : IsBandTree η T ν vl vr) :
    ∃ (t : ℝ) (S : Set X), IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      S ∩ (manifoldBoundary 3 X \ R') = η '' {z | z.2 = t} ∧
      ∃ (Lc : Labelling (fun (g : FundamentalGroup X (η (1, 0))) (v : V) => g • v) Sᶜ)
        (Ls : Labelling (fun (g : FundamentalGroup X (η (1, 0))) (e : V × V) => g • e) S),
        (∀ x hx p, T.Adj (Ls.toFun x hx p).1 (Ls.toFun x hx p).2) ∧
        (∀ h : η (1, t) ∈ S, Ls.toFun _ h (qmk (bandArc η t)) = (vl, vr)) ∧
        (∀ x (hx : x ∈ Sᶜ), x ∈ manifoldBoundary 3 X → x ∉ R' → x ∉ range η →
          ∀ (hD : x ∈ D) p, Lc.toFun x hx p = ν (Piece.of hD p)) ∧
        ∀ y (hy : y ∈ S), y ∈ manifoldBoundary 3 X → ∃ N : Set X, IsOpen N ∧ y ∈ N ∧
          ∀ x (hx : x ∈ Sᶜ), x ∈ manifoldBoundary 3 X → ∀ p (γ : Path y x), (∀ u, γ u ∈ N) →
            Lc.toFun x hx (p.trans (qmk γ)) = (Ls.toFun y hy p).1 ∨
              Lc.toFun x hx (p.trans (qmk γ)) = (Ls.toFun y hy p).2 := by
  classical
  set B := manifoldBoundary 3 X with hB
  set core := η '' {z : Circle × ℝ | z.2 = 0}
  have hηU : range η ⊆ U := hlev.inter_boundary.ge.trans inter_subset_left
  have hBU : ∀ x ∈ B, x ∈ U → x ∈ range η := fun x hxB hxU =>
    hlev.inter_boundary.le ⟨hxU, hxB⟩
  -- the orientation with the edge of the band positive
  obtain ⟨pos, hpos, hposiff, hlr⟩ : ∃ pos : V → V → Prop,
      (∀ (g : FundamentalGroup X (η (1, 0))) u v, pos (g • u) (g • v) ↔ pos u v) ∧
      (∀ u v, T.Adj u v → (pos u v ↔ ¬ pos v u)) ∧ pos vl vr := by
    obtain ⟨pos, h1, h2⟩ := Canon.exists_orientation htree.noInversion
    by_cases h : pos vl vr
    · exact ⟨pos, h1, h2, h⟩
    · exact ⟨fun u v => pos v u, fun g u v => h1 g v u, fun u v e => h2 v u e.symm,
        (h2 vr vl htree.adj.symm).2 h⟩
  have hx₀U : η (1, 0) ∈ U := hηU (mem_range_self _)
  obtain ⟨La, hLa₀⟩ := exists_labelling_const hlev.isPathConnected hx₀U (v := vl)
    fun γ hγ => htree.smul_left _ (hlev.loop_mem γ hγ)
  obtain ⟨Lb, hLb₀⟩ := exists_labelling_const hlev.isPathConnected hx₀U (v := vr)
    fun γ hγ => htree.smul_right _ (hlev.loop_mem γ hγ)
  have hlabel : ∀ {w : V} (L : Labelling (fun (g : FundamentalGroup X (η (1, 0))) (v : V) => g • v) U),
      L.toFun (η (1, 0)) hx₀U (qmk (Path.refl (η (1, 0)))) = w → ∀ x (hx : x ∈ U) (s : Path (η (1, 0)) x),
        (∀ u, s u ∈ U) → L.toFun x hx (qmk s) = w := by
    intro w L h x hx s hs
    rw [← h, ← L.map_path (η (1, 0)) x hx₀U hx (qmk (Path.refl (η (1, 0)))) s hs,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  have hab : ∀ x hx p, T.Adj (La.toFun x hx p) (Lb.toFun x hx p) ∧
      pos (La.toFun x hx p) (Lb.toFun x hx p) := by
    intro x hx p
    set s := (hlev.isPathConnected.joinedIn (η (1, 0)) hx₀U x hx).somePath
    have hs : ∀ u, s u ∈ U := (hlev.isPathConnected.joinedIn (η (1, 0)) hx₀U x hx).somePath_mem
    obtain ⟨g, rfl⟩ := Canon.exists_loop_trans_eq (qmk s) p
    rw [La.map_loop, Lb.map_loop, hlabel La hLa₀ x hx s hs, hlabel Lb hLb₀ x hx s hs]
    exact ⟨htree.preservesAdj _ htree.adj, (hpos _ _ _).2 hlr⟩
  -- the labels off the region and the core
  set W₀ : Set X := B \ R with hW₀
  have hW₀D : W₀ \ {x ∈ U | σ x = 0} ⊆ D := by
    rintro x ⟨⟨hxB, hxR⟩, hx⟩
    rw [hD]
    refine ⟨hxB, fun h => h.elim hxR ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hx ⟨hηU (mem_range_self z), by rw [hlev.apply_band, show z.2 = 0 from hz, hlev.map_zero]⟩
  let L₀ : Labelling (fun (g : FundamentalGroup X (η (1, 0))) (v : V) => g • v)
      (W₀ \ {x ∈ U | σ x = 0}) :=
    ((Piece.labelling (η (1, 0)) (D)).mapLabel ν htree.map_smul).restrict hW₀D
  have hbandD : ∀ z : Circle × ℝ, z.2 ≠ 0 → η z ∈ D := fun z hz => hD ▸
    ⟨hηB (mem_range_self z), fun h => h.elim
      (fun h => Set.disjoint_left.1 hdisj (mem_range_self z) (hRR' h))
      fun ⟨w, hw, e⟩ => hz (hη.injective e ▸ hw)⟩
  have hside : ∀ {w : V} (c : ℝ) (_ : c ≠ 0)
      (L : Labelling (fun (g : FundamentalGroup X (η (1, 0))) (v : V) => g • v) U),
      L.toFun (η (1, 0)) hx₀U (qmk (Path.refl (η (1, 0)))) = w →
      (∀ h : η (1, c) ∈ D, ν (Piece.of h (qmk (bandArc η c))) = w) →
      ∀ x hx₀ (hx : x ∈ U), 0 < c * σ x → ∀ p, L₀.toFun x hx₀ p = L.toFun x hx p := by
    intro w c hc L hL hν x hx₀ hx hcx p
    obtain ⟨⟨z, t⟩, rfl⟩ := hBU x hx₀.1.1 hx
    have hct : 0 < c * t := by
      rw [hlev.apply_band] at hcx
      have h1 : φ 0 < φ t ↔ 0 < t := hlev.strictMono.lt_iff_lt
      have h2 : φ t < φ 0 ↔ t < 0 := hlev.strictMono.lt_iff_lt
      rw [hlev.map_zero] at h1 h2
      rcases lt_or_gt_of_ne hc with h | h
      · exact mul_pos_of_neg_of_neg h (h2.1 (neg_of_mul_pos_right hcx h.le))
      · exact mul_pos h (h1.1 (pos_of_mul_pos_right hcx h.le))
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    have hH : IsPathConnected ((univ : Set Circle) ×ˢ {r : ℝ | 0 < c * r}) := by
      refine (isPathConnected_univ (X := Circle)).prod
        (Convex.isPathConnected (convex_halfSpace_gt (IsLinearMap.mk (fun a b => by ring)
          fun a b => by simp only [smul_eq_mul]; ring) 0) ⟨c, mul_self_pos.2 hc⟩)
    obtain ⟨ζ, hζ⟩ := hH.joinedIn (1, c) ⟨trivial, mul_self_pos.2 hc⟩ (z, t) ⟨trivial, hct⟩
    have hcD : η (1, c) ∈ D := hbandD _ hc
    let ζ' : Path (η (1, c)) (η (z, t)) := ζ.map η.continuous
    have hζD : ∀ u, ζ' u ∈ D := fun u => hbandD _ fun e => by
      have := (hζ u).2
      rw [mem_ofPred_eq, e, mul_zero] at this
      exact lt_irrefl _ this
    obtain ⟨g, rfl⟩ := Canon.exists_loop_trans_eq (qmk ((bandArc η c).trans ζ')) p
    rw [L₀.map_loop, L.map_loop, hlabel L hL _ hx _ fun u => ?_]
    · congr 1
      show ν (Piece.of _ _) = w
      rw [Path.Homotopic.Quotient.mk_trans, Piece.of_trans hcD (hW₀D hx₀) _ ζ' hζD, hν hcD]
    · have hu := mem_range_self (f := (bandArc η c).trans ζ') u
      rw [Path.trans_range] at hu
      rcases hu with ⟨w, hw⟩ | ⟨w, hw⟩
      exacts [hw ▸ hηU (bandArc_mem η c w), hw ▸ hηU (mem_range_self _)]
  -- the parameters of the trace
  have hφ1 : 0 < φ 1 := hlev.map_zero ▸ hlev.strictMono zero_lt_one
  have hφ1' : φ (-1) < 0 := hlev.map_zero ▸ hlev.strictMono (neg_neg_of_pos zero_lt_one)
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ < φ 1 ∧ φ (-1) < -δ :=
    ⟨min (φ 1) (-φ (-1)) / 2, half_pos (lt_min hφ1 (by linarith)),
      by linarith [min_le_left (φ 1) (-φ (-1))], by linarith [min_le_right (φ 1) (-φ (-1))]⟩
  have hcl : IsClosed B := by
    rw [hB, Canon.manifoldBoundary_eq_boundary]
    exact ModelWithCorners.isClosed_boundary (M := X) (n := ∞) (by simp)
  have hBdc : IsClosed (B \ R') := by
    obtain ⟨O, hO, hOR⟩ := isOpen_induced_iff.1 hR'o
    rw [show B \ R' = B ∩ Oᶜ from Set.ext fun x => and_congr_right fun hx =>
      not_congr (Set.ext_iff.1 hOR ⟨x, hx⟩).symm]
    exact hcl.inter hO.isClosed_compl
  have hband : U ∩ (B \ R') = range η := by
    refine Subset.antisymm (fun x hx => hBU x hx.2.1 hx.1) fun x hx => ?_
    exact ⟨hηU hx, hηB hx, Set.disjoint_left.1 hdisj hx⟩
  have hK : IsCompact {x ∈ U ∩ (B \ R') | |σ x| ≤ δ} := by
    have : {x ∈ U ∩ (B \ R') | |σ x| ≤ δ} =
        η '' ((univ : Set Circle) ×ˢ {r ∈ Icc (-1 : ℝ) 1 | |φ r| ≤ δ}) := by
      rw [hband]
      ext x
      constructor
      · rintro ⟨⟨⟨z, r⟩, rfl⟩, hx⟩
        rw [hlev.apply_band] at hx
        obtain ⟨h1, h2⟩ := abs_le.1 hx
        exact ⟨(z, r), ⟨trivial, ⟨(hlev.strictMono.lt_iff_lt.1 (by linarith)).le,
          (hlev.strictMono.lt_iff_lt.1 (by linarith)).le⟩, hx⟩, rfl⟩
      · rintro ⟨z, ⟨-, -, hz⟩, rfl⟩
        exact ⟨mem_range_self z, by rwa [hlev.apply_band]⟩
    rw [this]
    refine (isCompact_univ.prod ?_).image η.continuous
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_le hlev.continuous.abs continuous_const)) inter_subset_left
  have hz : closure {x ∈ U ∩ W₀ | σ x = 0} ∩ (B \ R') ⊆ U := by
    have hsub : {x ∈ U ∩ W₀ | σ x = 0} ⊆ core := fun x ⟨⟨hxU, hxW⟩, hx⟩ => by
      obtain ⟨z, rfl⟩ := hBU x hxW.1 hxU
      rw [hlev.apply_band, ← hlev.map_zero] at hx
      exact mem_image_of_mem η (hlev.strictMono.injective hx)
    have hcore : IsClosed core := by
      refine (IsCompact.image ?_ η.continuous).isClosed
      have : {z : Circle × ℝ | z.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext; simp
      exact this ▸ isCompact_univ.prod isCompact_singleton
    intro x hx
    obtain ⟨z, -, rfl⟩ := closure_minimal hsub hcore hx.1
    exact hηU (mem_range_self z)
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hirr' := hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace
  obtain ⟨s, hs, S, hS, htr, hinj, -, Lc, Ls, hLsadj, hLse, -, hout, -, hnear⟩ :=
    Canon.exists_dualSurface_part (M := X) (x₀ := η (1, 0))
      (fun S' hS' x _ ⟨f⟩ => hirr'.2 _ ⟨f⟩ (hS'.component x).isTwoSided) htree.isTree
      htree.preservesAdj hpos hposiff (Bd := B \ R') (W₀ := W₀) sdiff_subset hBdc
      (sdiff_subset_sdiff_right hRR')
      (by rw [hW₀, Set.sdiff_sdiff_right_self]; exact hcl.inter hRc.isClosed)
      hlev.isOpen hlev.contMDiffOn hlev.mem_Ioo hδ hK hz La Lb hab L₀
      (fun x hx₀ hx h p => hside (-1) (by norm_num) La hLa₀ htree.left x hx₀ hx (by linarith) p)
      fun x hx₀ hx h p => hside 1 one_ne_zero Lb hLb₀ htree.right x hx₀ hx (by linarith) p
  obtain ⟨t, -, ht⟩ : s ∈ φ '' Icc (-1) 1 :=
    intermediate_value_Icc (by norm_num) hlev.continuous.continuousOn
      ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
  have htrace : S ∩ (B \ R') = η '' {z | z.2 = t} := by
    rw [htr, hband]
    ext x
    constructor
    · rintro ⟨⟨z, rfl⟩, hx⟩
      rw [hlev.apply_band, ← ht] at hx
      exact mem_image_of_mem η (hlev.strictMono.injective hx)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self z, by rw [hlev.apply_band, show z.2 = t from hz, ht]⟩
  refine ⟨t, S, hS, hinj, htrace, Lc, Ls, hLsadj, fun h => ?_, fun x hx hxB hxR hxη hD p => ?_,
    hnear⟩
  · rw [hLse _ h ⟨hηB (mem_range_self _), Set.disjoint_left.1 hdisj (mem_range_self _)⟩
      (hηU (mem_range_self _)),
      hlabel La hLa₀ _ _ _ fun u => hηU (bandArc_mem η t u),
      hlabel Lb hLb₀ _ _ _ fun u => hηU (bandArc_mem η t u)]
  · rw [hout x hx ⟨⟨hxB, hxR⟩, fun h => hxη (hBU x hxB h.1)⟩
      (fun hxU => (hxη (hBU x hxB hxU)).elim) p]
    rfl

end AnnulusLemma
