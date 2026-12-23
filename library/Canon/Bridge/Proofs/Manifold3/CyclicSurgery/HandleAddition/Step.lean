/-
The handle addition step for a surface tubed along one strand.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Indicable
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Punctures
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.PunctureLoops
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.GroupTheory.TreeAction.QuotientIndicable
import Canon.Lemmas.GroupTheory.TreeAction.StabiliserFG
import Canon.Lemmas.GroupTheory.TreeAction.TubedPair
import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture

/-!
# Handle addition for one strand

A closed surface without punctures `P` and two more points `a`, `b` is part of the surface tubed
at the two points, and the filling of the strand kills the loop at `a`.  If the surface with the
two points removed is injective in the side before the filling, the tubed surface is not, and the
loops at the punctures live in that side, then the surface with `a` and `b` put
back is injective in the side after the filling.

## Main results

* `CyclicSurgery.exists_smul_eq_of_loop`, `CyclicSurgery.surjective_map_of_subset`;
* `CyclicSurgery.LevelSide.exists_surfaceTree`, `CyclicSurgery.LevelSide.exists_tubeTree`: the
  trees of a disc of a side and of the tubed side;
* `CyclicSurgery.LevelSide.injective_map_of_tube`.
-/

noncomputable section

open Set Metric Function Topology Canon MulAction
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open TreeSpelling

namespace CyclicSurgery

/-- An element that is, up to a path, a loop in a set after a map fixes a piece of that set after
the map. -/
theorem exists_smul_eq_of_loop {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    (f : C(Y, F)) {A : Set F} {y₀ x : Y} {c : FundamentalGroup Y y₀} {q : Quotient y₀ x}
    {l : Path x x} (hl : ∀ t, f (l t) ∈ A) (h : c⁻¹.toPath.trans q = q.trans (qmk l)) :
    ∃ w : Piece (f y₀) A, FundamentalGroup.map f y₀ c • w = w := by
  refine ⟨Piece.of (by simpa using hl 0 : f x ∈ A) (q.map f), ?_⟩
  rw [Piece.smul_of, ← map_inv]
  refine (Piece.of_eq_of_iff.2 ⟨l.map f.continuous, hl, ?_⟩).symm
  rw [Path.Homotopic.Quotient.mk_map, ← quotient_map_trans, ← h, quotient_map_trans]
  rfl

/-- An element that is, up to a path, a loop has image one when the loop is null after the map. -/
theorem map_eq_one_of_loop {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    (f : C(Y, F)) {y₀ x : Y} {c : FundamentalGroup Y y₀} {q : Quotient y₀ x} {l : Path x x}
    (h : c⁻¹.toPath.trans q = q.trans (qmk l))
    (hl : (l.map f.continuous).Homotopic (Path.refl (f x))) :
    FundamentalGroup.map f y₀ c = 1 := by
  have h' := congrArg (fun p => p.map f) h
  simp only [quotient_map_trans] at h'
  rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq.2 hl,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at h'
  have h1 := congrArg (fun p => p.trans (q.map f).symm) h'
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h1
  exact inv_eq_one.1 ((map_inv (FundamentalGroup.map f y₀) c).symm.trans h1)

variable {C : ClosedOrientedManifold 2} [ConnectedSpace C.carrier]

/-- A surface without more points maps onto that without fewer on fundamental groups. -/
theorem surjective_map_of_subset {P R : Set C.carrier} (hR : R.Finite) (hPR : P ⊆ R)
    (x : (Rᶜ : Set C.carrier)) :
    Surjective (FundamentalGroup.map (ContinuousMap.inclusion (compl_subset_compl.2 hPR)) x) := by
  have hP := hR.subset hPR
  have hxP : (x : C.carrier) ∈ Pᶜ := fun h => x.2 (hPR h)
  have := pathConnectedSpace_compl hP ⟨_, hxP⟩
  let O : TopologicalSpace.Opens C.carrier := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Pᶜ : Set C.carrier) :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) O)
  have : SecondCountableTopology C.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  let R' : Set (Pᶜ : Set C.carrier) := Subtype.val ⁻¹' R
  obtain ⟨-, hsurj⟩ := isPathConnected_compl_finite_and_surjective
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (n := 2) (M := (Pᶜ : Set C.carrier)) manifoldInterior_eq_univ_of_chartedSpace)
    (hR.preimage Subtype.val_injective.injOn : R'.Finite)
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact subset_univ _)
  let k : C((R'ᶜ : Set (Pᶜ : Set C.carrier)), (Rᶜ : Set C.carrier)) :=
    ⟨fun y => ⟨y.1.1, y.2⟩, by fun_prop⟩
  intro g
  obtain ⟨a, ha⟩ := hsurj ⟨⟨x, hxP⟩, x.2⟩ g
  refine ⟨FundamentalGroup.map k ⟨⟨x, hxP⟩, x.2⟩ a, ?_⟩
  exact (FundamentalGroup.map_comp_apply (ContinuousMap.inclusion (compl_subset_compl.2 hPR)) k
    _ a).symm.trans ha

/-- The group of a punctured surface fixes a vertex of each tree with free edges in which the
loops at all punctures do, with the loops at two of them as named generators. -/
theorem exists_forall_smul_eq_of_tube {a b : C.carrier} {P R : Set C.carrier} (hRfin : R.Finite)
    (hRdef : R = insert a (insert b P))
    (d : C.carrier → ℂ → C.carrier) (hd : ∀ p ∈ R, IsOpenEmbedding (d p))
    (hd0 : ∀ p ∈ R, d p 0 = p) (hdR : ∀ p ∈ R, range (d p) ∩ R ⊆ {p})
    (hdis : ∀ p ∈ R, ∀ p' ∈ R, p ≠ p' → Disjoint (range (d p)) (range (d p')))
    (z₀ : (Rᶜ : Set C.carrier))
    {va : Piece z₀ (Subtype.val ⁻¹' range (d a) : Set (Rᶜ : Set C.carrier))}
    {vb : Piece z₀ (Subtype.val ⁻¹' range (d b) : Set (Rᶜ : Set C.carrier))}
    {j j' : FundamentalGroup (Rᶜ : Set C.carrier) z₀}
    (hja : ∀ g, g • va = va → g ∈ Subgroup.zpowers j)
    (hjb : ∀ g, g • vb = vb → g ∈ Subgroup.zpowers j') (Y : Type)
    [MulAction (FundamentalGroup (Rᶜ : Set C.carrier) z₀) Y] (S : SimpleGraph Y)
    (hS : TreeAction.IsFreeOnEdges (FundamentalGroup (Rᶜ : Set C.carrier) z₀) S)
    (hell : ∀ c ∈ insert j (insert j' {c | ∃ p ∈ P,
      ∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v}),
      ∃ y : Y, c • y = y) :
    ∃ y : Y, ∀ c : FundamentalGroup (Rᶜ : Set C.carrier) z₀, c • y = y := by
  have hdR' : ∀ p ∈ R, range (d p) ∩ R ⊆ {d p 0} := fun p hp => by
    rw [hd0 p hp]; exact hdR p hp
  have hd0R : ∀ p ∈ R, d p 0 ∈ R := fun p hp => (hd0 p hp).symm ▸ hp
  have := pathConnectedSpace_compl hRfin ⟨_, z₀.2⟩
  have : SecondCountableTopology C.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  refine exists_forall_smul_eq_of_punctures
    (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
    hRfin ⟨a, hRdef ▸ mem_insert _ _⟩ d hd hd0 hdR hdis z₀ hS fun p hp v => ?_
  have hconn : ∀ p ∈ R, IsPathConnected
      (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)) := fun p hp => by
    have h0 := (isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (0 : ℂ))
    have : PathConnectedSpace {z : ℂ // z ≠ 0} := isPathConnected_iff_pathConnectedSpace.1 h0
    convert isPathConnected_range (planeMap (hd p hp) (hdR' p hp)).continuous
    refine Subset.antisymm (fun y ⟨z, hz⟩ => ?_) ?_
    · exact ⟨⟨z, fun h => y.2 (by rw [← hz, h]; exact hd0R p hp)⟩, Subtype.ext hz⟩
    · rintro _ ⟨z, rfl⟩
      exact mem_range_self _
  have hfix : ∀ (q : C.carrier), q ∈ R →
      ∀ (v₀ : Piece z₀ (Subtype.val ⁻¹' range (d q) : Set (Rᶜ : Set C.carrier)))
        (i : FundamentalGroup (Rᶜ : Set C.carrier) z₀),
      (∀ g, g • v₀ = v₀ → g ∈ Subgroup.zpowers i) → (∃ y : Y, i • y = y) →
      ∀ v : Piece z₀ (Subtype.val ⁻¹' range (d q) : Set (Rᶜ : Set C.carrier)),
        ∃ y : Y, ∀ g ∈ stabilizer (FundamentalGroup (Rᶜ : Set C.carrier) z₀) v, g • y = y := by
    intro q hq v₀ i hv₀ ⟨y, hy⟩ v
    obtain ⟨h, rfl⟩ := exists_smul_piece_eq (hconn q hq) v₀ v
    refine ⟨h • y, fun g hg => ?_⟩
    obtain ⟨n, hn⟩ := hv₀ (h⁻¹ * g * h) (by
      rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hg, inv_smul_smul])
    rw [show g = h * i ^ n * h⁻¹ by rw [show i ^ n = h⁻¹ * g * h from hn]; group, mul_smul,
      mul_smul, inv_smul_smul]
    exact congrArg (h • ·) (mem_stabilizer_iff.1 (Subgroup.zpow_mem _
      (mem_stabilizer_iff.2 hy : i ∈ stabilizer _ y) n))
  rcases (hRdef ▸ hp : p ∈ insert a (insert b P)) with rfl | rfl | hpP
  · exact hfix _ hp va j hja (hell j (mem_insert _ _)) v
  · exact hfix _ hp vb j' hjb (hell j' (mem_insert_of_mem _ (mem_insert _ _))) v
  · obtain ⟨i, hi⟩ := exists_zpowers_eq_stabilizer (hd p hp) (hd0R p hp) (hdR' p hp) v
    exact hfix p hp v i (fun g hg => hi.symm ▸ hg) (hell i (mem_insert_of_mem _
      (mem_insert_of_mem _ ⟨p, hpP, v, mem_stabilizer_iff.1 (hi ▸ Subgroup.mem_zpowers i)⟩))) v

omit [ConnectedSpace C.carrier] in
/-- A loop near a puncture, up to a path, of an element that fixes a vertex there. -/
theorem exists_loop_near {P R : Set C.carrier} (hPR : P ⊆ R)
    (d : C.carrier → ℂ → C.carrier) (hd : ∀ p ∈ R, IsOpenEmbedding (d p))
    (hd0 : ∀ p ∈ R, d p 0 = p) (hdR : ∀ p ∈ R, range (d p) ∩ R ⊆ {p})
    {z₀ : (Rᶜ : Set C.carrier)} {p : C.carrier} (hp : p ∈ P)
    {c : FundamentalGroup (Rᶜ : Set C.carrier) z₀}
    (hc : ∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v)
    {W : Set C.carrier} (hW : W ∈ 𝓝 p) :
    ∃ (x : (Rᶜ : Set C.carrier)) (q : Quotient z₀ x) (l : Path x x),
      (∀ t, (l t : C.carrier) ∈ W) ∧ c⁻¹.toPath.trans q = q.trans (qmk l) := by
  obtain ⟨v, hv⟩ := hc
  exact exists_loop_near_puncture (hd p (hPR hp)) ((hd0 p (hPR hp)).symm ▸ hPR hp)
    (by rw [hd0 p (hPR hp)]; exact hdR p (hPR hp)) hv ((hd0 p (hPR hp)).symm ▸ hW)

namespace LevelSide

variable {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {Q : Set T.carrier}
  {P : Set C.carrier} {N N' : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] [T2Space N'] [SigmaCompactSpace N']

omit [ConnectedSpace C.carrier] in
/-- **The tree of a disc of a side.**  When the surface is not injective in its side and the
loops at its punctures live there, a disc of the side has a tree in which the group of the surface
keeps a connected part with free edges in one orbit and moves all of it, and a loop of the surface
that gets away from its compact sets fixes a vertex of the part. -/
theorem exists_surfaceTree (L : LevelSide T Q N) (y₀ : (Qᶜ : Set T.carrier))
    (hnot : ¬ Injective (FundamentalGroup.map L.inclusion y₀))
    (hpunct : ∀ q ∈ Q, ∀ W ∈ 𝓝 q, ∃ (x : (Qᶜ : Set T.carrier)) (l : Path x x),
      (∀ t, (l t : T.carrier) ∈ W) ∧
        ¬ (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x)))
    {G : Subgroup (FundamentalGroup L.side (L.inclusion y₀))}
    (hG : G = (FundamentalGroup.map L.inclusion y₀).range) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup L.side (L.inclusion y₀)) V)
      (Γ : SimpleGraph V) (W : Set V) (A B : V),
      TreeAction.IsFreeOnEdges (FundamentalGroup L.side (L.inclusion y₀)) Γ ∧
      (Γ.induce W).Preconnected ∧ (∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) ∧
      Γ.Adj A B ∧ A ∈ W ∧ B ∈ W ∧
      (∀ ⦃x y⦄, Γ.Adj x y →
        ∃ g : FundamentalGroup L.side (L.inclusion y₀), s(g • A, g • B) = s(x, y)) ∧
      (∀ ⦃x y⦄, Γ.Adj x y → x ∈ W → y ∈ W →
        ∀ g : FundamentalGroup L.side (L.inclusion y₀), g • x ∈ W → g • y ∈ W → g ∈ G) ∧
      (∀ v ∈ W, (stabilizer G v).FG) ∧ (∀ v ∈ W, IsLocallyIndicable (stabilizer G v)) ∧
      (∀ v ∈ W, ∃ g ∈ G, g • v ≠ v) ∧
      ∀ c : FundamentalGroup (Qᶜ : Set T.carrier) y₀,
        (∀ K : Set (Qᶜ : Set T.carrier), IsCompact K →
          ∃ (x : (Qᶜ : Set T.carrier)) (q : Quotient y₀ x) (l : Path x x),
            (∀ t, l t ∉ K) ∧ c⁻¹.toPath.trans q = q.trans (qmk l)) →
        ∃ v ∈ W, FundamentalGroup.map L.inclusion y₀ c • v = v := by
  obtain ⟨C₁, D₁, hD₁, hsc₁, hDs₁, hcol₁, hrim₁, hmov₁⟩ := L.exists_disc_moving y₀ hnot hpunct
  have := L.pathConnectedSpace
  have := L.locallyPathConnectedSpace
  have hlocT := L.exists_nhds_loops_nullhomotopic
  have hQo : IsOpen (Qᶜ : Set T.carrier) := L.finite.isClosed.isOpen_compl
  have := pathConnectedSpace_compl L.finite ⟨_, y₀.2⟩
  have hTc : HasPlaneCharts T.carrier :=
    hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
  have := (hTc.subtype hQo).locallyPathConnectedSpace
  have hlocQ := fun y => (hTc.subtype hQo).exists_nhds_loops_nullhomotopic y
  have hDc₁ : MapsTo L.inclusion D₁.surfaceᶜ C₁.surfaceᶜ := fun y hy h => hy (hDs₁ ▸ h)
  -- the tree and the part of the surface
  let W : Set (Piece (L.inclusion y₀) C₁.surfaceᶜ) :=
    range (Piece.map (x₀ := y₀) L.inclusion hDc₁)
  have hT₁ := isFreeOnEdges_graph C₁ hlocT (x₀ := L.inclusion y₀)
  obtain ⟨s, hs⟩ := hrim₁.nonempty
  let e₁ : Piece y₀ D₁.surface := Piece.of hs (qmk (PathConnectedSpace.somePath _ _))
  let A := C₁.minus (Piece.map L.inclusion hD₁ e₁)
  let B := C₁.plus (Piece.map L.inclusion hD₁ e₁)
  have hA : A ∈ W := ⟨_, D₁.map_side C₁ L.inclusion hD₁ hDc₁ hcol₁ _ e₁⟩
  have hB : B ∈ W := ⟨_, D₁.map_side C₁ L.inclusion hD₁ hDc₁ hcol₁ _ e₁⟩
  have hAB : (C₁.graph _).Adj A B := C₁.adj_ends hlocT _
  have hCrim : IsPathConnected C₁.surface :=
    isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hone : ∀ ⦃x y⦄, (C₁.graph (L.inclusion y₀)).Adj x y →
      ∃ g : FundamentalGroup L.side (L.inclusion y₀), s(g • A, g • B) = s(x, y) := by
    intro x y h
    rcases (C₁.graph_adj_iff hlocT).1 h with ⟨f, rfl, rfl⟩ | ⟨f, rfl, rfl⟩
    all_goals obtain ⟨g, rfl⟩ := exists_smul_piece_eq hCrim (Piece.map L.inclusion hD₁ e₁) f
    · exact ⟨g, by rw [C₁.minus_smul, C₁.plus_smul]⟩
    · exact ⟨g, by rw [C₁.minus_smul, C₁.plus_smul, Sym2.eq_swap]⟩
  have hGW : ∀ g ∈ G, ∀ v ∈ W, g • v ∈ W :=
    fun g hg v hv => SubTree.mem_range C₁ D₁ L.inclusion hDc₁ (hG.le hg) hv
  have hW : ∀ ⦃x y⦄, (C₁.graph (L.inclusion y₀)).Adj x y → x ∈ W → y ∈ W →
      ∀ g : FundamentalGroup L.side (L.inclusion y₀), g • x ∈ W → g • y ∈ W →
        g ∈ G :=
    fun x y h hx hy g hgx hgy => hG.ge <| SubTree.mem_range_of_adj C₁ hlocT D₁ L.inclusion hlocQ
      hD₁ hDc₁ hcol₁ hrim₁ h hx hy g hgx hgy
  have hWc : ((C₁.graph (L.inclusion y₀)).induce W).Preconnected :=
    SubTree.preconnected_induce C₁ hlocT D₁ L.inclusion hlocQ hD₁ hDc₁ hcol₁
  -- the stabilisers in the part of the tubed surface
  have hfg : ∀ v ∈ W, (stabilizer G v).FG := by
    intro v hv
    have hU : Group.FG (FundamentalGroup (Qᶜ : Set T.carrier) y₀) :=
      fundamentalGroup_fg_of_homeomorph_compl_finite (EuclideanSpace ℝ (Fin 2)) L.finite
        (Homeomorph.refl _) _
    have : Group.FG G := by
      rw [hG]
      exact Group.fg_range _
    let act : MulAction G W :=
      { smul := fun g w => ⟨g.1 • w.1, hGW _ g.2 _ w.2⟩
        one_smul := fun w => Subtype.ext
          (one_smul (FundamentalGroup L.side (L.inclusion y₀)) w.1)
        mul_smul := fun g h w => Subtype.ext (mul_smul g.1 h.1 w.1) }
    have hTW : TreeAction.IsFreeOnEdges G
        ((C₁.graph (L.inclusion y₀)).induce W) :=
      ⟨⟨{ preconnected := hWc, nonempty := ⟨⟨A, hA⟩⟩ }, hT₁.isTree.isAcyclic.induce W⟩,
        fun g x y h => hT₁.adj g.1 h,
        fun g x y h hg => Subtype.ext <| hT₁.eq_one (g := g.1)
          (show (C₁.graph _).Adj x.1 y.1 from h)
          (congrArg (Sym2.map Subtype.val) hg)⟩
    have := hTW.fg_stabilizer (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) hAB (fun x y h => by
      obtain ⟨g, hg⟩ := hone h
      have hgW : g • A ∈ W ∧ g • B ∈ W := by
        rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨h1 ▸ x.2, h2 ▸ y.2⟩, ⟨h1 ▸ y.2, h2 ▸ x.2⟩]
      exact ⟨⟨g, hW hAB hA hB g hgW.1 hgW.2⟩, Sym2.map.injective Subtype.val_injective hg⟩)
      (⟨v, hv⟩ : W)
    convert this using 1
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  have hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer G v) :=
    fun v _ => (L.isLocallyIndicable_range y₀).of_injective
      ((Subgroup.inclusion hG.le).comp (stabilizer G v).subtype)
      ((Subgroup.inclusion_injective hG.le).comp Subtype.val_injective)
  have hmove : ∀ v ∈ W, ∃ g ∈ G, g • v ≠ v := fun v _ => by
    obtain ⟨g, hg, hgv⟩ := hmov₁ v
    exact ⟨g, hG.ge hg, hgv⟩
  refine ⟨_, inferInstance, _, W, A, B, hT₁, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove,
    fun c hc => ?_⟩
  obtain ⟨x, q, l, hl, hq⟩ := hc _ D₁.isCompact
  obtain ⟨w, hw⟩ := exists_smul_eq_of_loop (ContinuousMap.id _) (A := D₁.surfaceᶜ) hl hq
  rw [FundamentalGroup.map_id_apply] at hw
  exact ⟨_, mem_range_self (w : Piece y₀ D₁.surfaceᶜ),
    (piece_map_smul L.inclusion hDc₁ c w).symm.trans (congrArg (Piece.map L.inclusion hDc₁) hw)⟩

omit [ConnectedSpace C.carrier] in
/-- **The tree of a disc of the tubed side.**  When the tubed surface is not injective in its
side and the loops at the other punctures live there, a disc of the side has a tree in which the
group of the tubed surface keeps a connected part with free edges in one orbit and moves all of it,
and the other punctures fix vertices of the part. -/
theorem exists_tubeTree (L : LevelSide T Q N) {a b : C.carrier} (ha : a ∉ P) (hb : b ∉ P)
    {R : Set C.carrier} (hPR : P ⊆ R) (d : C.carrier → ℂ → C.carrier)
    (hd : ∀ p ∈ R, IsOpenEmbedding (d p))
    (hd0 : ∀ p ∈ R, d p 0 = p) (hdR : ∀ p ∈ R, range (d p) ∩ R ⊆ {p})
    (e : C(({a, b}ᶜ : Set C.carrier), T.carrier))
    (heP : ∀ x : ({a, b}ᶜ : Set C.carrier), (x : C.carrier) ∈ P → e x ∈ Q)
    (hQ : ∀ q ∈ Q, ∃ x : ({a, b}ᶜ : Set C.carrier), (x : C.carrier) ∈ P ∧ e x = q)
    (eR : C((Rᶜ : Set C.carrier), (Qᶜ : Set T.carrier)))
    (heR : ∀ (x : (Rᶜ : Set C.carrier)) (hx : (x : C.carrier) ∈ ({a, b}ᶜ : Set C.carrier)),
      (eR x : T.carrier) = e ⟨x, hx⟩)
    (z₀ : (Rᶜ : Set C.carrier))
    (hnot : ¬ Injective (FundamentalGroup.map L.inclusion (eR z₀)))
    {u : FundamentalGroup (Qᶜ : Set T.carrier) (eR z₀)}
    (hgen : (FundamentalGroup.map eR z₀).range ⊔ Subgroup.zpowers u = ⊤)
    (hcirc : ∀ p ∈ P, ∃ c : FundamentalGroup (Rᶜ : Set C.carrier) z₀,
      (∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v) ∧
        FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ c) ≠ 1) :
    let β := (FundamentalGroup.map L.inclusion (eR z₀)).comp (FundamentalGroup.map eR z₀)
    let G := β.range ⊔ Subgroup.zpowers (FundamentalGroup.map L.inclusion (eR z₀) u)
    ∃ (V : Type) (_ : MulAction (FundamentalGroup L.side (L.inclusion (eR z₀))) V)
      (Γ : SimpleGraph V) (W : Set V) (A B : V),
      TreeAction.IsFreeOnEdges (FundamentalGroup L.side (L.inclusion (eR z₀))) Γ ∧
      (Γ.induce W).Preconnected ∧ (∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) ∧
      Γ.Adj A B ∧ A ∈ W ∧ B ∈ W ∧
      (∀ ⦃x y⦄, Γ.Adj x y →
        ∃ g : FundamentalGroup L.side (L.inclusion (eR z₀)), s(g • A, g • B) = s(x, y)) ∧
      (∀ ⦃x y⦄, Γ.Adj x y → x ∈ W → y ∈ W →
        ∀ g : FundamentalGroup L.side (L.inclusion (eR z₀)), g • x ∈ W → g • y ∈ W → g ∈ G) ∧
      (∀ v ∈ W, (stabilizer G v).FG) ∧ (∀ v ∈ W, IsLocallyIndicable (stabilizer G v)) ∧
      (∀ v ∈ W, ∃ g ∈ G, g • v ≠ v) ∧
      ∀ c ∈ {c | ∃ p ∈ P,
        ∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v},
        ∃ v ∈ W, β c • v = v := by
  have hab : IsOpen ({a, b}ᶜ : Set C.carrier) :=
    ((finite_singleton b).insert a).isClosed.isOpen_compl
  have hPab : ∀ p ∈ P, p ∈ ({a, b}ᶜ : Set C.carrier) := fun p hp h => by
    rcases h with rfl | rfl
    exacts [ha hp, hb hp]
  have hnearT : ∀ p (hp : p ∈ P), ∀ W ∈ 𝓝 (e ⟨p, hPab p hp⟩),
      ∀ (c : FundamentalGroup (Rᶜ : Set C.carrier) z₀),
      (∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v) →
        ∃ (x : (Rᶜ : Set C.carrier)) (q : Quotient z₀ x) (l : Path x x),
          (∀ t, (eR (l t) : T.carrier) ∈ W) ∧ c⁻¹.toPath.trans q = q.trans (qmk l) := by
    intro p hp W hW c hc
    obtain ⟨x, q, l, hl, hq⟩ := exists_loop_near hPR d hd hd0 hdR hp hc
      (W := Subtype.val '' (e ⁻¹' W))
      (hab.isOpenMap_subtype_val.image_mem_nhds (e.continuous.continuousAt.preimage_mem_nhds hW))
    refine ⟨x, q, l, fun t => ?_, hq⟩
    obtain ⟨y, hy, hyl⟩ := hl t
    rw [heR (l t) (hyl ▸ y.2), show (⟨(l t : C.carrier), hyl ▸ y.2⟩ : ({a, b}ᶜ : Set C.carrier)) = y
      from Subtype.ext hyl.symm]
    exact hy
  obtain ⟨V, _, Γ, W, A, B, hT₁, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove, hPer⟩ :=
    L.exists_surfaceTree (eR z₀) hnot (fun q hq W hW => by
      obtain ⟨⟨p, hpab⟩, hp, rfl⟩ := hQ q hq
      obtain ⟨c, hc, hc1⟩ := hcirc p hp
      obtain ⟨x, q, l, hl, hq⟩ := hnearT p hp W hW c hc
      refine ⟨eR x, l.map eR.continuous, hl, fun hn => hc1 ?_⟩
      have h1 := map_eq_one_of_loop (L.inclusion.comp eR) hq hn
      rwa [FundamentalGroup.map_comp_apply] at h1)
      (G := ((FundamentalGroup.map L.inclusion (eR z₀)).comp (FundamentalGroup.map eR z₀)).range ⊔
        Subgroup.zpowers (FundamentalGroup.map L.inclusion (eR z₀) u))
      (by rw [MonoidHom.range_comp, ← MonoidHom.map_zpowers, ← Subgroup.map_sup, hgen,
        ← MonoidHom.range_eq_map])
  intro β G
  refine ⟨V, inferInstance, Γ, W, A, B, hT₁, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove,
    fun c ⟨p, hp, hc⟩ => hPer (FundamentalGroup.map eR z₀ c) fun K hK => ?_⟩
  obtain ⟨x, q, l, hl, hq⟩ := hnearT p hp (Subtype.val '' K)ᶜ
    ((hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, _, hy⟩ => y.2 (hy.symm ▸ heP _ hp)) c hc
  refine ⟨eR x, q.map eR, l.map eR.continuous, fun t ht => hl t ⟨_, ht, rfl⟩, ?_⟩
  rw [← map_inv, Path.Homotopic.Quotient.mk_map, ← quotient_map_trans, ← hq, quotient_map_trans]
  rfl

/-- **Handle addition.**  A surface is injective in its side after a filling, when without the
two ends of the strand it is injective before, and tubed there it is not. -/
theorem injective_map_of_tube (L : LevelSide T Q N) (L' : LevelSide C P N') {a b : C.carrier}
    (ha : a ∉ P) (hb : b ∉ P) {R : Set C.carrier} (hRdef : R = insert a (insert b P))
    (hPR : P ⊆ R) (d : C.carrier → ℂ → C.carrier) (hd : ∀ p ∈ R, IsOpenEmbedding (d p))
    (hd0 : ∀ p ∈ R, d p 0 = p) (hdR : ∀ p ∈ R, range (d p) ∩ R ⊆ {p})
    (hdis : ∀ p ∈ R, ∀ p' ∈ R, p ≠ p' → Disjoint (range (d p)) (range (d p')))
    (e : C(({a, b}ᶜ : Set C.carrier), T.carrier))
    (heP : ∀ x : ({a, b}ᶜ : Set C.carrier), (x : C.carrier) ∈ P → e x ∈ Q)
    (hQ : ∀ q ∈ Q, ∃ x : ({a, b}ᶜ : Set C.carrier), (x : C.carrier) ∈ P ∧ e x = q)
    (eR : C((Rᶜ : Set C.carrier), (Qᶜ : Set T.carrier)))
    (heR : ∀ (x : (Rᶜ : Set C.carrier)) (hx : (x : C.carrier) ∈ ({a, b}ᶜ : Set C.carrier)),
      (eR x : T.carrier) = e ⟨x, hx⟩)
    (z₀ : (Rᶜ : Set C.carrier))
    (hβ : Injective ((FundamentalGroup.map L.inclusion (eR z₀)).comp
      (FundamentalGroup.map eR z₀)))
    (hnot : ¬ Injective (FundamentalGroup.map L.inclusion (eR z₀)))
    {va : Piece z₀ (Subtype.val ⁻¹' range (d a) : Set (Rᶜ : Set C.carrier))}
    {vb : Piece z₀ (Subtype.val ⁻¹' range (d b) : Set (Rᶜ : Set C.carrier))}
    {j j' : FundamentalGroup (Rᶜ : Set C.carrier) z₀}
    (hja : ∀ g, g • va = va → g ∈ Subgroup.zpowers j)
    (hjb : ∀ g, g • vb = vb → g ∈ Subgroup.zpowers j')
    {u : FundamentalGroup (Qᶜ : Set T.carrier) (eR z₀)}
    (hu : u * FundamentalGroup.map eR z₀ j' * u⁻¹ = FundamentalGroup.map eR z₀ j ∨
      u * FundamentalGroup.map eR z₀ j' * u⁻¹ = (FundamentalGroup.map eR z₀ j)⁻¹)
    (hgen : (FundamentalGroup.map eR z₀).range ⊔ Subgroup.zpowers u = ⊤)
    (π : FundamentalGroup L.side (L.inclusion (eR z₀)) →* FundamentalGroup L'.side
      (L'.inclusion (ContinuousMap.inclusion (compl_subset_compl.2 hPR) z₀)))
    (hπ : ∀ c, π (FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ c)) =
      FundamentalGroup.map L'.inclusion _
        (FundamentalGroup.map (ContinuousMap.inclusion (compl_subset_compl.2 hPR)) z₀ c))
    (hker : π.ker ≤ Subgroup.normalClosure
      {FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ j)})
    (hkill : π (FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ j)) = 1)
    (hr : FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ j) ≠ 1)
    (hcirc : ∀ p ∈ P, ∃ c : FundamentalGroup (Rᶜ : Set C.carrier) z₀,
      (∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v) ∧
        FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ c) ≠ 1) :
    Injective (FundamentalGroup.map L'.inclusion
      (ContinuousMap.inclusion (compl_subset_compl.2 hPR) z₀)) := by
  by_contra hker'
  let jR : C((Rᶜ : Set C.carrier), (Pᶜ : Set C.carrier)) :=
    ContinuousMap.inclusion (compl_subset_compl.2 hPR)
  have hRfin : R.Finite := hRdef ▸ (L'.finite.insert b).insert a
  have hdR' : ∀ p ∈ R, range (d p) ∩ R ⊆ {d p 0} := fun p hp => by
    rw [hd0 p hp]; exact hdR p hp
  have hd0R : ∀ p ∈ R, d p 0 ∈ R := fun p hp => (hd0 p hp).symm ▸ hp
  -- loops near the punctures
  have hnear : ∀ p ∈ P, ∀ (c : FundamentalGroup (Rᶜ : Set C.carrier) z₀),
      (∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v) →
        ∀ W ∈ 𝓝 p, ∃ (x : (Rᶜ : Set C.carrier)) (q : Quotient z₀ x) (l : Path x x),
          (∀ t, (l t : C.carrier) ∈ W) ∧ c⁻¹.toPath.trans q = q.trans (qmk l) :=
    fun p hp c hc W hW => exists_loop_near hPR d hd hd0 hdR hp hc hW
  -- the tree of the side before the filling and the part of the tubed surface
  let β := (FundamentalGroup.map L.inclusion (eR z₀)).comp (FundamentalGroup.map eR z₀)
  let t := FundamentalGroup.map L.inclusion (eR z₀) u
  obtain ⟨V, _, Γ, W, A, B, hT₁, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove, hPer⟩ :=
    L.exists_tubeTree ha hb hPR d hd hd0 hdR e heP hQ eR heR z₀ hnot hgen hcirc
  let Per : Set (FundamentalGroup (Rᶜ : Set C.carrier) z₀) := {c | ∃ p ∈ P,
    ∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v}
  have ht : t * β j' * t⁻¹ = β j ∨ t * β j' * t⁻¹ = (β j)⁻¹ := by
    rcases hu with h | h
    exacts [.inl (by simp only [t, β, MonoidHom.comp_apply, ← map_mul, ← map_inv, h]),
      .inr (by simp only [t, β, MonoidHom.comp_apply, ← map_mul, ← map_inv, h])]
  -- so the other punctures stay alive in the filled side
  have hpiece := exists_forall_smul_eq_of_tube hRfin hRdef d hd hd0 hdR hdis z₀ hja hjb
  have hcirc' : ∀ p ∈ P, ∃ c : FundamentalGroup (Rᶜ : Set C.carrier) z₀,
      (∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v) ∧
        FundamentalGroup.map L'.inclusion _ (FundamentalGroup.map jR z₀ c) ≠ 1 := by
    intro p hp
    obtain ⟨c, hc, hc1⟩ := hcirc p hp
    refine ⟨c, hc, fun h => hc1 ?_⟩
    obtain ⟨v, hv, hcv⟩ := hPer c ⟨p, hp, hc⟩
    let w : ↥(β.range ⊔ Subgroup.zpowers t) := ⟨β j, Subgroup.mem_sup_left ⟨j, rfl⟩⟩
    let g : ↥(β.range ⊔ Subgroup.zpowers t) := ⟨β c, Subgroup.mem_sup_left ⟨c, rfl⟩⟩
    let := TreeAction.invariantAction hGW
    obtain ⟨hTW, hlocW, hwW, hφ⟩ := TreeAction.isFreeOnEdges_and_ker_of_invariant (w := w) hT₁
      hGW ⟨v, hv⟩ hWc (fun y z h' => by
        obtain ⟨q, hq⟩ := hone h'
        refine ⟨q⁻¹, ?_⟩
        rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by rw [← h1, inv_smul_smul]; exact hA, by rw [← h2, inv_smul_smul]; exact hB⟩
        · exact ⟨by rw [← h2, inv_smul_smul]; exact hB, by rw [← h1, inv_smul_smul]; exact hA⟩)
      hW hloc (fun x hx => TreeAction.smul_ne_of_tube hr hβ j j' rfl ht _ hpiece hT₁ hWc hGW hmove
        hPer x hx) π hkill hker
    have hg : g ∈ Subgroup.normalClosure {w} :=
      hφ ▸ MonoidHom.mem_ker.2 (Subtype.ext ((hπ c).trans h))
    exact congrArg Subtype.val (Subgroup.mem_bot.1
      ((hTW.stabilizer_inf_normalClosure hlocW hwW ⟨v, hv⟩).le ⟨Subtype.ext hcv, hg⟩))
  -- the disc of the filled side
  obtain ⟨C₂, D₂, hD₂, hsc₂, hDs₂, hcol₂, hrim₂, hmov₂⟩ := L'.exists_disc_moving (jR z₀) hker'
    fun p hp W hW => by
      obtain ⟨c, hc, hc1⟩ := hcirc' p hp
      obtain ⟨x, q, l, hl, hq⟩ := hnear p hp c hc W hW
      refine ⟨jR x, l.map jR.continuous, fun t => hl t, fun hn => hc1 ?_⟩
      rw [← FundamentalGroup.map_comp_apply]
      exact map_eq_one_of_loop (L'.inclusion.comp jR) hq hn
  have := L'.pathConnectedSpace
  have := L'.locallyPathConnectedSpace
  have hlocC := L'.exists_nhds_loops_nullhomotopic
  have hDc₂ : MapsTo L'.inclusion D₂.surfaceᶜ C₂.surfaceᶜ := fun y hy h => hy (hDs₂ ▸ h)
  have hT₂ := isFreeOnEdges_graph C₂ hlocC (x₀ := L'.inclusion (jR z₀))
  -- the punctures fix vertices on the filled side
  have hPer' : ∀ c ∈ Per, ∃ w : Piece (L'.inclusion (jR z₀)) C₂.surfaceᶜ, π (β c) • w = w := by
    rintro c ⟨p, hp, hc⟩
    obtain ⟨x, q, l, hl, hq⟩ := hnear p hp c hc (Subtype.val '' D₂.surface)ᶜ
      ((D₂.isCompact.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
        fun ⟨y, _, hy⟩ => y.2 (hy.symm ▸ hp))
    obtain ⟨w, hw⟩ := exists_smul_eq_of_loop jR (A := D₂.surfaceᶜ)
      (fun t ht => hl t (mem_image_of_mem _ ht)) hq
    refine ⟨Piece.map L'.inclusion hDc₂ w, ?_⟩
    rw [show π (β c) = FundamentalGroup.map L'.inclusion (jR z₀) (FundamentalGroup.map jR z₀ c)
      from hπ c, ← piece_map_smul, hw]
  obtain ⟨w, hw⟩ := TreeAction.exists_smul_eq_of_tube π hker hkill hr hβ j j' rfl ht Per
    hpiece hT₁ hWc hGW hAB hA hB hone hW hfg hloc hmove hPer hT₂ hPer'
  obtain ⟨g, ⟨c₀, rfl⟩, hg⟩ := hmov₂ w
  obtain ⟨c, rfl⟩ := surjective_map_of_subset hRfin hPR z₀ c₀
  exact hg ((hπ c).symm ▸ hw c)

end LevelSide

end CyclicSurgery

end
