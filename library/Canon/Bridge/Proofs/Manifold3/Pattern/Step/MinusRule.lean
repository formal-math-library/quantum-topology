/-
The left rule of a cut, read from the minus side of the surface.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Pieces
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Triangulation.EdgeSubdivision
import Canon.Bridge.Proofs.Manifold3.Pattern.CutTower

/-!
# The left rule from the minus side

The left rule of a cut speaks of the two copies of the surface, the tree of pieces of the two
sides of its collar.  Over one lifted surface either the copy A is at the minus end or the copy B
is, and this depends on the component below only.  Where B is at the minus end the orientation of
the triangulation is reversed.  Then, seen from the minus end, an increasing trace has the
positive triangle on its left and an increasing edge of the rim has the boundary on its right.

## Main definitions and results

* `Manifold3.Pattern.Cut.IsMinusA`: the copy A is at the minus end of a lifted surface.
* `Manifold3.Pattern.Cut.exists_minus_rule`: the normalised orientation and its rule.
-/

noncomputable section

open Set Topology TopManifold
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern.Cut

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  [T2Space X] [CompactSpace X'] [LocallyPathConnectedSpace W] [ConnectedSpace X]
  {m : Marking X} {m' : Marking X'} {p : W → X} (c : Cut m m') (hp : Canon.IsUniversalCover p)
  (hX : IsTopologicalManifold 3 X) (w₀ : W)

/-- The points over a lifted surface in the copy A are those at its minus end. -/
def IsMinusA (d : Canon.Piece (p w₀) c.C.surface) : Prop :=
  ∀ z : LiftedCut c.q p, z.1.2 ∈ hp.pieceSet w₀ d →
    (z.1.1 ∈ c.A ↔ c.splitting.vertex hp w₀ c.isManifold z = c.C.minus d)

include hX in
/-- **Otherwise they are those at its plus end.** -/
theorem mem_left_iff_plus {d : Canon.Piece (p w₀) c.C.surface} (hd : ¬ c.IsMinusA hp w₀ d)
    {z : LiftedCut c.q p} (hz : z.1.2 ∈ hp.pieceSet w₀ d) :
    z.1.1 ∈ c.A ↔ c.splitting.vertex hp w₀ c.isManifold z = c.C.plus d := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hloc := IsSplitting.exists_nhds_loops_null hX
  set v := c.C.minus d
  let sec : ↥(hp.pieceSet w₀ d) → LiftedCut c.q p := fun w =>
    ((c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v).symm
      ⟨w.1, .inr ⟨w.2.1, .inl (congrArg c.C.minus w.2.2)⟩⟩).1
  have hsec : ∀ w, (sec w).1.2 = w.1 ∧ c.splitting.vertex hp w₀ c.isManifold (sec w) = v :=
    fun w => ⟨congrArg Subtype.val ((c.splitting.regionHomeomorph hp w₀ c.isManifold hloc
      v).apply_symm_apply _), ((c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v).symm _).2⟩
  have hcont : Continuous fun w => (sec w).1.1 :=
    (continuous_fst.comp continuous_subtype_val).comp (continuous_subtype_val.comp
      ((c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)))
  have hcopy : ∀ w, (sec w).1.1 ∈ c.A ∪ c.B := fun w => c.splitting.preimage_eq.le
    (show c.q (sec w).1.1 ∈ c.C.surface by rw [(sec w).2, (hsec w).1]; exact w.2.1)
  have := isPreconnected_iff_preconnectedSpace.1
    (hp.isPathConnected_pieceSet w₀ d).isConnected.isPreconnected
  have hcase := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hcont)
    c.A c.B c.splitting.isClosed_left c.splitting.isClosed_right
    (range_subset_iff.2 hcopy) (by rw [c.splitting.disjoint.inter_eq, inter_empty])
  have main : ∀ {u : LiftedCut c.q p}, u.1.2 ∈ hp.pieceSet w₀ d →
      ∃ w, (sec w).1.2 = u.1.2 ∧ (c.splitting.vertex hp w₀ c.isManifold u = v ↔ u = sec w) := by
    intro u hu
    refine ⟨⟨u.1.2, hu⟩, (hsec _).1, fun h => ?_, fun h => h ▸ (hsec _).2⟩
    exact c.splitting.injOn_lift hp w₀ c.isManifold hloc v h (hsec ⟨u.1.2, hu⟩).2
      (hsec ⟨u.1.2, hu⟩).1.symm
  have hopp : ∀ {u : LiftedCut c.q p}, u.1.2 ∈ hp.pieceSet w₀ d →
      c.splitting.vertex hp w₀ c.isManifold u ≠ v →
      ∃ w, (u.1.1 ∈ c.A ∧ (sec w).1.1 ∈ c.B) ∨ (u.1.1 ∈ c.B ∧ (sec w).1.1 ∈ c.A) := by
    intro u hu hne
    obtain ⟨w, hw, hiff⟩ := main hu
    exact ⟨w, (c.splitting.lift_cases hw.symm).resolve_left (hne ∘ hiff.2)⟩
  have hB : range (fun w => (sec w).1.1) ⊆ c.B := by
    refine hcase.resolve_left fun hA => hd fun u hu => ⟨fun hua => ?_, fun h => ?_⟩
    · by_contra hne
      obtain ⟨w, ⟨-, hw⟩ | ⟨hub, -⟩⟩ := hopp hu hne
      · exact c.splitting.disjoint.notMem_of_mem_left (hA ⟨w, rfl⟩) hw
      · exact c.splitting.disjoint.notMem_of_mem_left hua hub
    · obtain ⟨w, -, hiff⟩ := main hu
      rw [hiff.1 h]
      exact hA ⟨w, rfl⟩
  have hends : c.splitting.vertex hp w₀ c.isManifold z = v ∨
      c.splitting.vertex hp w₀ c.isManifold z = c.C.plus d := by
    have h := c.splitting.vertex_eq_minus_or_plus hp w₀ c.isManifold hz.1
    rwa [hz.2] at h
  have hne : c.C.plus d ≠ v := (c.C.minus_ne_plus_self hloc d).symm
  refine ⟨fun hza => hends.resolve_left fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, -, hiff⟩ := main hz
    rw [hiff.1 h] at hza
    exact c.splitting.disjoint.notMem_of_mem_left hza (hB ⟨w, rfl⟩)
  · obtain ⟨w, ⟨hza, -⟩ | ⟨-, hw⟩⟩ := hopp hz (h.trans_ne hne)
    · exact hza
    · exact absurd (hB ⟨w, rfl⟩) (c.splitting.disjoint.notMem_of_mem_left hw)

omit [CompactSpace X'] [ConnectedSpace X] in
/-- A deck transformation keeps the copy at the minus end. -/
theorem isMinusA_deckLoop (δ : Canon.deckTransformations p)
    {d : Canon.Piece (p w₀) c.C.surface} (hd : c.IsMinusA hp w₀ d) :
    c.IsMinusA hp w₀ (hp.deckLoop w₀ δ • d) := by
  rintro z ⟨hzS, hzd⟩
  let z₀ : LiftedCut c.q p := ⟨(z.1.1, δ⁻¹ • z.1.2), z.2.trans ((δ⁻¹).2 _).symm⟩
  have hz₀ : z.1.2 = δ • z₀.1.2 := (smul_inv_smul δ z.1.2).symm
  have hzS₀ : p z₀.1.2 ∈ c.C.surface :=
    (show p (δ⁻¹ • z.1.2) = p z.1.2 from (δ⁻¹).2 _).symm ▸ hzS
  have hpiece : hp.pieceAt w₀ c.C.surface z₀.1.2 hzS₀ = d := by
    refine smul_left_cancel (hp.deckLoop w₀ δ) ?_
    rw [← hp.pieceAt_deck w₀ δ z₀.1.2 hzS₀ (hz₀ ▸ hzS), ← hzd]
    simp only [← hz₀]
  refine (hd z₀ ⟨hzS₀, hpiece⟩).trans ?_
  rw [c.splitting.vertex_smul hp w₀ c.isManifold δ (z := z₀) (z' := z) rfl hz₀, c.C.minus_smul,
    smul_left_cancel_iff]

include hX in
omit [CompactSpace X'] [ConnectedSpace X] in
/-- Two points over one path-connected part of the surface have the same copy at the minus end. -/
theorem isMinusA_iff_of_path {x y : X} (η : Path x y) (hη : ∀ t, η t ∈ c.C.surface) {w w' : W}
    (hw : p w = x) (hw' : p w' = y) (hwS : p w ∈ c.C.surface) (hwS' : p w' ∈ c.C.surface) :
    c.IsMinusA hp w₀ (hp.pieceAt w₀ c.C.surface w hwS) ↔
      c.IsMinusA hp w₀ (hp.pieceAt w₀ c.C.surface w' hwS') := by
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have cov := hp.isCoveringMap
  have h0 : η.toContinuousMap 0 = p w := η.source.trans hw.symm
  set Γ := cov.liftPath η.toContinuousMap w h0
  have hΓ : ∀ t, p (Γ t) = η t := fun t => congrFun (cov.liftPath_lifts ..) t
  have hj : JoinedIn (p ⁻¹' c.C.surface) w (Γ 1) :=
    ⟨⟨Γ, cov.liftPath_zero .., rfl⟩, fun t => by
      show p (Γ t) ∈ c.C.surface
      rw [hΓ]
      exact hη t⟩
  have hS1 : p (Γ 1) ∈ c.C.surface := hj.target_mem
  rw [(hp.pieceAt_eq_iff w₀ hwS hS1).2 hj]
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap
    (show p w' = p (Γ 1) by rw [hΓ, η.target, hw'])
  have hδ' : w' = δ • Γ 1 := hδ.symm
  have e : hp.pieceAt w₀ c.C.surface w' hwS' =
      hp.deckLoop w₀ δ • hp.pieceAt w₀ c.C.surface (Γ 1) hS1 := by
    subst hδ'
    exact hp.pieceAt_deck w₀ δ _ hS1 hwS'
  have hS1' : p (δ⁻¹ • w') ∈ c.C.surface :=
    (show p (δ⁻¹ • w') = p w' from (δ⁻¹).2 _).symm ▸ hwS'
  have e' : hp.pieceAt w₀ c.C.surface (Γ 1) hS1 =
      hp.deckLoop w₀ δ⁻¹ • hp.pieceAt w₀ c.C.surface w' hwS' := by
    rw [← hp.pieceAt_deck w₀ δ⁻¹ w' hwS' hS1']
    simp only [hδ', inv_smul_smul]
  exact ⟨fun h => e ▸ c.isMinusA_deckLoop hp w₀ δ h, fun h => e' ▸ c.isMinusA_deckLoop hp w₀ δ⁻¹ h⟩

open Classical in
include hX in
/-- **The orientation normalised at the minus side and its rule**: over a lifted surface, from
the end `minus` a trace running along it has the positive triangle on the left and the rim the
boundary on the right; from the end `plus` the other way round. -/
theorem exists_minus_rule {ι : Type} [Fintype ι] {L : AbstractSimplicialComplex ι}
    (e : L.stdRealization ≃ₜ c.C.surface) {R T : Set (Finset ι)} {P : ι → ι → ι → Prop}
    (hP : FinePattern.IsOrientation L.faces P) (hco : ∀ a b d d', P a b d → P a b d' → d = d')
    (hrule : ∀ i j k, P i j k → ∀ (side : Bool) (α : unitInterval → L.stdRealization)
      (α' γ : unitInterval → X'), Continuous α' → Continuous γ →
      (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
      StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, c.q (α' t) = (e (α t) : X)) →
      range α' ⊆ (if side then c.A else c.B) → γ 0 = α' midTime →
      (({i, j} : Finset ι) ∈ T →
        (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
          γ t ∈ (if side then c.A else c.B) ∧ ∃ z : L.stdRealization, c.q (γ t) = (e z : X) ∧
            (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
        ((α', γ) ∈ m'.left ↔ side) ∧
          ((α' ∘ unitInterval.symm, γ) ∈ m'.left ↔ side = false)) ∧
      (({i, j} : Finset ι) ∈ R → range γ ⊆ boundary 3 X' →
        (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → γ t ∉ c.A ∪ c.B) →
        ((c.q ∘ α', c.q ∘ γ) ∈ m.left ↔ side = false) ∧
          ((c.q ∘ α' ∘ unitInterval.symm, c.q ∘ γ) ∈ m.left ↔ side))) :
    ∃ P' : ι → ι → ι → Prop, FinePattern.IsOrientation L.faces P' ∧
      (∀ a b d d', P' a b d → P' a b d' → d = d') ∧
      ∀ i j k, P' i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
        (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
        Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
        StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e (α t) : X)) →
        (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
        (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
          if side then c.C.minus d else c.C.plus d) →
        g 0 = a midTime →
        (({i, j} : Finset ι) ∈ T →
          (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
            (g t).1.2 ∈ hp.pieceSet w₀ d ∧ ∃ z : L.stdRealization, p (g t).1.2 = (e z : X) ∧
              (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
          ((fun t => (a t).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side) ∧
            ((fun t => (a (unitInterval.symm t)).1.1, fun t => (g t).1.1) ∈ m'.left ↔
              side = false)) ∧
        (({i, j} : Finset ι) ∈ R → (∀ t, (g t).1.1 ∈ boundary 3 X') →
          (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → p (g t).1.2 ∉ c.C.surface) →
          ((fun t => p (a t).1.2, fun t => p (g t).1.2) ∈ m.left ↔ side = false)) := by
  classical
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  let flag : ι → Prop := fun i => ∀ w (h : p w = (e (L.vertex i) : X)),
    c.IsMinusA hp w₀ (hp.pieceAt w₀ c.C.surface w (h.symm ▸ (e (L.vertex i)).2))
  have hflag : ∀ {s : Finset ι} {i : ι} {w : W} {x : L.stdRealization} (hw : p w ∈ c.C.surface),
      s ∈ L.faces → i ∈ s → (x : ι → ℝ) ∈ closedFace s → p w = e x →
      (c.IsMinusA hp w₀ (hp.pieceAt w₀ c.C.surface w hw) ↔ flag i) := by
    intro s i w x hw hs hi hx hwx
    have hconn := isPathConnected_iff_pathConnectedSpace.1
      ((AbstractSimplicialComplex.convex_closedFace (ι := ι) s).isPathConnected ⟨_, hx⟩)
    let inc : closedFace (ι := ι) s → X := fun y =>
      e ⟨y.1, AbstractSimplicialComplex.closedFace_subset_realization L hs y.2⟩
    have hinc : Continuous inc :=
      continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
    let η : Path (p w) (e (L.vertex i) : X) := ((PathConnectedSpace.somePath
      (⟨x, hx⟩ : closedFace (ι := ι) s) ⟨(L.vertex i : ι → ℝ), by
        rw [AbstractSimplicialComplex.coe_vertex]
        exact AbstractSimplicialComplex.single_mem_closedFace hi⟩).map hinc).cast hwx rfl
    have hη : ∀ t, η t ∈ c.C.surface := fun t => Subtype.prop _
    refine ⟨fun h w' hw' => (c.isMinusA_iff_of_path hp hX w₀ η hη rfl hw' hw _).1 h, fun h => ?_⟩
    obtain ⟨w', hw'⟩ := hp.surjective (e (L.vertex i) : X)
    exact (c.isMinusA_iff_of_path hp hX w₀ η hη rfl hw' hw _).2 (h w' hw')
  have hface : ∀ {s : Finset ι} {i j : ι}, s ∈ L.faces → i ∈ s → j ∈ s → (flag i ↔ flag j) := by
    intro s i j hs hi hj
    obtain ⟨w, hw⟩ := hp.surjective (e (L.vertex i) : X)
    have hwS : p w ∈ c.C.surface := hw.symm ▸ (e (L.vertex i)).2
    have hx : (L.vertex i : ι → ℝ) ∈ closedFace s := by
      rw [AbstractSimplicialComplex.coe_vertex]
      exact AbstractSimplicialComplex.single_mem_closedFace hi
    exact (hflag hwS hs hi hx hw).symm.trans (hflag hwS hs hj hx hw)
  refine ⟨fun i j k => if flag i then P i j k else P j i k, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b d h
    split_ifs at h
    · exact hP.mem h
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hP.mem h
      exact ⟨h₁.symm, h₃, h₂, by rwa [Finset.insert_comm]⟩
  · intro a b d h
    split_ifs at h with hf
    · rw [if_pos ((hface (hP.mem h).2.2.2 (by simp) (by simp)).1 hf)]
      exact hP.rotate h
    · rw [if_neg fun hb => hf ((hface (hP.mem h).2.2.2 (by simp) (by simp)).1 hb)]
      exact hP.rotate (hP.rotate h)
  · intro a b d h h'
    split_ifs at h with hf
    · rw [if_pos ((hface (hP.mem h).2.2.2 (by simp) (by simp)).1 hf)] at h'
      exact hP.not_swap h h'
    · rw [if_neg fun hb => hf ((hface (hP.mem h).2.2.2 (by simp) (by simp)).1 hb)] at h'
      exact hP.not_swap h h'
  · intro a b d hab had hbd h
    have hfb : flag b ↔ flag a := hface h (by simp) (by simp)
    rcases hP.total hab had hbd h with h' | h' <;> by_cases hf : flag a <;>
      simp [hf, hfb, h']
  · intro a b d d' h h'
    split_ifs at h h' <;> exact hco _ _ _ _ h h'
  intro i j k hk d side α a g ha hg hedge hmono hea had hva hg0
  have hface₂ : ({i, j, k} : Finset ι) ∈ L.faces := by
    split_ifs at hk
    · exact (hP.mem hk).2.2.2
    · rw [Finset.insert_comm]
      exact (hP.mem hk).2.2.2
  have hdflag : c.IsMinusA hp w₀ d ↔ flag i := by
    rw [← (had midTime).2]
    exact hflag _ hface₂ (by simp)
      (AbstractSimplicialComplex.closedFace_mono (by simp [Finset.subset_iff]) (hedge midTime))
      (hea midTime)
  have hq : ∀ u : LiftedCut c.q p, c.q u.1.1 = p u.1.2 := fun u => u.2
  have hcopy : ∀ u : LiftedCut c.q p, u.1.2 ∈ hp.pieceSet w₀ d →
      c.splitting.vertex hp w₀ c.isManifold u = (if side then c.C.minus d else c.C.plus d) →
      u.1.1 ∈ (if (side ↔ flag i) then c.A else c.B) := by
    intro u hu hv
    have hne := c.C.minus_ne_plus_self (IsSplitting.exists_nhds_loops_null hX) d
    have hAB : u.1.1 ∈ c.A ∪ c.B :=
      c.splitting.preimage_eq.le (show c.q u.1.1 ∈ c.C.surface from (hq u).symm ▸ hu.1)
    by_cases hf : flag i
    · have hiff := hdflag.2 hf u hu
      cases side <;> simp only [hf, Bool.false_eq_true, iff_true, if_true, if_false] at hv ⊢
      · exact hAB.resolve_left fun hA => hne ((hiff.1 hA).symm.trans hv)
      · exact hiff.2 hv
    · have hiff := c.mem_left_iff_plus hp hX w₀ (fun h => hf (hdflag.1 h)) hu
      cases side <;> simp only [hf, Bool.false_eq_true, iff_false, not_true_eq_false, if_true,
        if_false] at hv ⊢
      · exact hiff.2 hv
      · exact hAB.resolve_left fun hA => hne (hv.symm.trans (hiff.1 hA))
  have hvg : ∀ t, c.splitting.vertex hp w₀ c.isManifold (g t) =
      if side then c.C.minus d else c.C.plus d := fun t => by
    rw [← hva midTime, ← hg0]
    exact ((c.splitting.isLocallyConstant_vertex hp w₀ c.isManifold).comp_continuous
      hg).apply_eq_of_preconnectedSpace t 0
  have ha' : Continuous fun t => (a t).1.1 :=
    (continuous_fst.comp continuous_subtype_val).comp ha
  have hg' : Continuous fun t => (g t).1.1 :=
    (continuous_fst.comp continuous_subtype_val).comp hg
  have hga : (fun t => (g t).1.1) 0 = (fun t => (a t).1.1) midTime :=
    congrArg (fun u : LiftedCut c.q p => u.1.1) hg0
  have hrA : ∀ t, (a t).1.1 ∈ (if (side ↔ flag i) then c.A else c.B) := fun t =>
    hcopy _ (had t) (hva t)
  have heq : (fun t => p (a t).1.2) = c.q ∘ (fun t => (a t).1.1) ∧
      (fun t => p (g t).1.2) = c.q ∘ (fun t => (g t).1.1) :=
    ⟨funext fun t => (hq _).symm, funext fun t => (hq _).symm⟩
  have hoff : ∀ {t}, p (g t).1.2 ∉ c.C.surface → (g t).1.1 ∉ c.A ∪ c.B := fun h h' =>
    h ((hq _) ▸ c.splitting.preimage_eq.ge h')
  by_cases hf : flag i
  · rw [if_pos hf] at hk
    simp only [hf, iff_true] at hrA hcopy
    obtain ⟨hT, hR⟩ := hrule i j k hk side α _ _ ha' hg' hedge hmono
      (fun t => (hq _).trans (hea t)) (range_subset_iff.2 hrA) hga
    refine ⟨fun hij ⟨ε, hε, h⟩ => hT hij ⟨ε, hε, fun t h₀ h₁ => ?_⟩,
      fun hij hb ⟨ε, hε, h⟩ => ?_⟩
    · obtain ⟨hgd, z, hz, hzk⟩ := h t h₀ h₁
      exact ⟨hcopy _ hgd (hvg t), z, (hq _).trans hz, hzk⟩
    · rw [heq.1, heq.2]
      exact (hR hij (range_subset_iff.2 hb) ⟨ε, hε, fun t h₀ h₁ => hoff (h t h₀ h₁)⟩).1
  · rw [if_neg hf] at hk
    have hswap : ∀ u : LiftedCut c.q p, u.1.2 ∈ hp.pieceSet w₀ d →
        c.splitting.vertex hp w₀ c.isManifold u = (if side then c.C.minus d else c.C.plus d) →
        u.1.1 ∈ (if (!side) then c.A else c.B) := fun u hu hv => by
      have := hcopy u hu hv
      cases side <;> simpa [hf] using this
    have hsymm : unitInterval.symm midTime = midTime := Subtype.ext (by norm_num [midTime])
    have hmono' : StrictMono fun t => ((α (unitInterval.symm t)) : ι → ℝ) i := by
      have hsum : ∀ t, (α t : ι → ℝ) i = 1 - (α t : ι → ℝ) j := fun t => by
        have h := Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι))
          fun o _ ho => (hedge t).2 o ho
        rw [(hedge t).1.2, Finset.sum_pair (hP.mem hk).1.symm] at h
        linarith
      intro s t hst
      simp only [hsum]
      exact sub_lt_sub_left (hmono (unitInterval.strictAnti_symm hst)) 1
    obtain ⟨hT, hR⟩ := hrule j i k hk (!side) (α ∘ unitInterval.symm) _ _
      (ha'.comp unitInterval.continuous_symm) hg'
      (fun t => by rw [Finset.pair_comm]; exact hedge _) hmono'
      (fun t => (hq _).trans (hea _))
      (range_subset_iff.2 fun t => hswap _ (had _) (hva _))
      (by simpa [hsymm] using hga)
    refine ⟨fun hij ⟨ε, hε, h⟩ => ?_, fun hij hb ⟨ε, hε, h⟩ => ?_⟩
    · obtain ⟨h₁, h₂⟩ := hT (Finset.pair_comm i j ▸ hij) ⟨ε, hε, fun t h₀ h₁ => by
        obtain ⟨hgd, z, hz, hzk⟩ := h t h₀ h₁
        exact ⟨hswap _ hgd (hvg t), z, (hq _).trans hz, by rwa [Finset.insert_comm]⟩⟩
      exact ⟨by simpa [Function.comp_def] using h₂, by simpa [Function.comp_def] using h₁⟩
    · rw [heq.1, heq.2]
      have := (hR (Finset.pair_comm i j ▸ hij) (range_subset_iff.2 hb)
        ⟨ε, hε, fun t h₀ h₁ => hoff (h t h₀ h₁)⟩).2
      simpa [Function.comp_def] using this

end Manifold3.Pattern.Cut

end
