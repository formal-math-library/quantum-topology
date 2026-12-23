import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SpineLiftRegions
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PantsLevel
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpineLifts

/-!
# Admissible colourings of a nearly dual spine read in the pieces of the surface

A spine is nearly dual to smooth discs when each edge misses the discs of the other edges and
meets its own disc only within one time window whose image lies in a neighbourhood of the disc
over which every covering has sections. This is what remains of exact duality when wild discs are
replaced by nearby smooth ones, and it still makes the admissible colourings of the spine those
that are admissible round every piece.

## Main results

* `Canon.EmbeddedTrivalentGraph.isEvenAdmissibleColouring_iff_sides_of_isNearlyDual`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedTrivalentGraph

/-- Under `φ` the edge of each disc misses the other discs, and meets its own disc only at times
of a window whose image lies, with the disc, in a connected set with sections of every
covering. -/
def IsNearlyDual {X : Type} [TopologicalSpace X] (Γ : EmbeddedTrivalentGraph X) {n : ℕ}
    (d : Fin n → openUnitDisc → X) (φ : Fin n ≃ Fin Γ.numEdges) : Prop :=
  (∀ i j, i ≠ j → Disjoint (range (Γ.edge (φ i))) (range (d j))) ∧
    ∀ i, ∃ W : Set X, IsPreconnected W ∧ range (d i) ⊆ W ∧
      (∀ {E : Type} [TopologicalSpace E] {p : E → X}, IsCoveringMap p → ∀ (x : W) (z : E),
        p z = x.1 → ∃ s : C(W, E), s x = z ∧ ∀ y, p (s y) = y.1) ∧
      ∃ (t₀ : unitInterval) (J : Set unitInterval), t₀ ∈ J ∧ IsPreconnected J ∧
        (∀ t ∈ J, Γ.edge (φ i) t ∈ W) ∧ ∀ t, Γ.edge (φ i) t ∈ range (d i) → t ∈ J

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]

/-- A colouring of a spine nearly dual to the discs of a pants decomposition is admissible
exactly when the colours of the three curves round each piece of the surface are. -/
theorem isEvenAdmissibleColouring_iff_sides_of_isNearlyDual {g : ℕ} (hg : 2 ≤ g)
    (o : ManifoldOrientation (𝓡 2) F)
    {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar oP (standardHandlebodyOrientation [g]) c)
    {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion [g]}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    (Γ : EmbeddedTrivalentGraph (standardHandlebodyUnion [g]))
    (hΓ : IsDeformationRetract Γ.carrier) (φ : Fin P.numComponents ≃ Fin Γ.numEdges)
    (hdual : Γ.IsNearlyDual d φ) {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => Set.range (b i))) (p : ℕ)
    (σ : Fin Γ.numEdges → ℕ) :
    Γ.IsEvenAdmissibleColouring p σ ↔ (3 ≤ p ∧ Odd p) ∧ (∀ e, Even (σ e) ∧ σ e ≤ p - 2) ∧
      ∀ q : Fin 3 → Fin P.numComponents × Bool, Injective q →
        (∀ k, P.sideRegion b (q k) = P.sideRegion b (q 0)) →
          IsAdmissibleTriple p (σ (φ (q 0).1)) (σ (φ (q 1).1)) (σ (φ (q 2).1)) := by
  have hno := Γ.ends_ne_none_of_two_le hΓ hg
  have hV := Γ.numVertices_add_two hΓ hg
  have hn : 1 < P.numComponents := by
    have := Γ.numEdges_add_one hΓ hg
    have : P.numComponents = Γ.numEdges := by simpa using Fintype.card_congr φ
    omega
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : Nonempty F := ⟨P.component ⟨0, by omega⟩ 0⟩
  have := BHMVPlanar.pathConnectedSpace_of_collar hc
  obtain ⟨D, hdisc, -, hreg⟩ := PantsLevel.exists_levelPieces o hc hP hn hd hb hbd
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    ↥(standardHandlebodyUnion [g])
  obtain ⟨E, _, π, hπ, hsurj, _, _⟩ :=
    exists_simplyConnected_covering (X := ↥(standardHandlebodyUnion [g])) fun x =>
      (exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 3))
        (standardHandlebodyUnion [g]).isOpen x).imp fun V hV =>
          ⟨hV.1, fun a l hl => hV.2 a l fun t => hl ⟨t, rfl⟩⟩
  obtain ⟨hmiss, hnear⟩ := hdual
  choose W hWp hWd hsec t₀ J ht₀ hJ hJW hJd using hnear
  have hedge : ∀ i, Γ.edge (φ i) (t₀ i) ∈ W i := fun i => hJW i _ (ht₀ i)
  have hbase : ∀ e : D.Edge π, D.lvl (D.strip e.1 (0, 0)) ∈ W e.1 := fun e =>
    hWd e.1 ((hdisc e.1).le ((D.mem_disc_iff e.1 _).2 ⟨0, rfl⟩))
  choose sec hsec0 hsecp using fun e : D.Edge π => hsec e.1 hπ ⟨_, hbase e⟩ e.2.1 e.2.2
  -- sections that agree at one point are equal
  have huniq : ∀ {i} (s s' : C(W i, E)), (∀ y, π (s y) = y.1) → (∀ y, π (s' y) = y.1) →
      ∀ y, s y = s' y → s = s' := fun {i} s s' hs hs' y hy => by
    have := isPreconnected_iff_preconnectedSpace.1 (hWp i)
    exact DFunLike.coe_injective (hπ.eq_of_comp_eq s.continuous s'.continuous
      (funext fun z => (hs z).trans (hs' z).symm) y hy)
  have hname : ∀ {i} {z z' : {z : E // π z = D.lvl (D.strip i (0, 0))}},
      sec ⟨i, z⟩ = sec ⟨i, z'⟩ → z = z' := fun {i z z'} h => Subtype.ext (by
    have := congrArg (fun s : C(W i, E) => s ⟨_, hbase ⟨i, z⟩⟩) h
    simpa [hsec0 ⟨i, z⟩, hsec0 ⟨i, z'⟩] using this)
  have hI : SimplyConnectedSpace unitInterval :=
    have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    inferInstance
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  choose L hL using fun e : D.Edge π => (hπ.existsUnique_continuousMap_lifts (Γ.edge (φ e.1))
    (t₀ e.1) (sec e ⟨_, hedge e.1⟩) (hsecp e _)).exists
  have hLp : ∀ e t, π (L e t) = Γ.edge (φ e.1) t := fun e => congrFun (hL e).2
  let S : RegionLifts.SpineLiftData D hπ :=
    { graph := Γ
      dual := φ
      ends_ne_none := hno
      nonempty_vertex := ⟨⟨0, by omega⟩⟩
      edgeLift := L
      p_edgeLift := hLp
      exists_edgeLift_eq := fun i M hM => by
        obtain ⟨s, hs, hsp⟩ := hsec i hπ ⟨_, hedge i⟩ (M (t₀ i)) (congrFun hM _)
        obtain ⟨w, hw⟩ := D.exists_base i
        have hx : D.lvl (D.strip i (0, 0)) ∈ W i := hWd i ((hdisc i).le ⟨w, hw⟩)
        let e : D.Edge π := ⟨i, s ⟨_, hx⟩, hsp _⟩
        refine ⟨e, rfl, SpineLifts.lift_ext hπ (hL e).2 hM (t₀ i) ?_⟩
        rw [(hL e).1, huniq (sec e) s (hsecp e) hsp ⟨_, hx⟩ (hsec0 e)]
        exact hs
      edgeLift_injective := fun e e' h => by
        obtain ⟨i, z⟩ := e
        obtain ⟨j, z'⟩ := e'
        have hh : Γ.edge (φ i) ⟨1 / 2, by norm_num, by norm_num⟩ =
            Γ.edge (φ j) ⟨1 / 2, by norm_num, by norm_num⟩ := by
          rw [← hLp ⟨i, z⟩, ← hLp ⟨j, z'⟩, h]
        have h0 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 := by
          simp [← Subtype.coe_inj]
        have h1 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
          simp [← Subtype.coe_inj]
        obtain rfl := φ.injective
          (Γ.injective _ _ _ _ h1 (fun h => absurd h h0) h1 (fun h => absurd h h0) hh).1
        have he := DFunLike.congr_fun h (t₀ i)
        rw [(hL ⟨i, z⟩).1, (hL ⟨i, z'⟩).1] at he
        rw [hname (huniq (i := i) (sec ⟨i, z⟩) (sec ⟨i, z'⟩) (hsecp ⟨i, z⟩) (hsecp ⟨i, z'⟩) _ he)]
      eq_of_edgeLift_mem := fun {e e' t} ht => by
        obtain ⟨u, hu⟩ := ht
        have hX : Γ.edge (φ e.1) t ∈ range (d e'.1) := (hdisc e'.1).le ⟨u, by
          rw [← congrFun (D.comp_discLift hπ e') u, Function.comp_apply, hu, hLp]⟩
        obtain ⟨i, z⟩ := e
        obtain ⟨j, z'⟩ := e'
        obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (hmiss i j hne) (mem_range_self t) hX
        -- along the window the lifted edge follows the section
        have := isPreconnected_iff_preconnectedSpace.1 (hJ i)
        have hJt : L ⟨i, z⟩ t = sec ⟨i, z⟩ ⟨_, hJW i t (hJd i t hX)⟩ := congrFun
          (hπ.eq_of_comp_eq (g₁ := fun s : J i => L ⟨i, z⟩ s)
            (g₂ := fun s : J i => sec ⟨i, z⟩ ⟨_, hJW i s.1 s.2⟩) (by fun_prop) (by fun_prop)
            (funext fun s => (hLp ⟨i, z⟩ s).trans
                (hsecp ⟨i, z⟩ ⟨_, hJW i s.1 s.2⟩).symm) ⟨_, ht₀ i⟩ (hL ⟨i, z⟩).1)
          ⟨t, hJd i t hX⟩
        -- a lifted plane follows its section
        have hmem : ∀ v, D.disc i v ∈ W i := fun v => hWd i ((hdisc i).le ⟨v, rfl⟩)
        obtain ⟨v, hv⟩ := D.name_mem_discLift hπ ⟨i, z'⟩
        have hv' : D.disc i v = D.lvl (D.strip i (0, 0)) := by
          rw [← congrFun (D.comp_discLift hπ ⟨i, z'⟩) v, Function.comp_apply, hv]
          exact z'.2
        have hdl : D.discLift hπ ⟨i, z'⟩ u = sec ⟨i, z'⟩ ⟨_, hmem u⟩ := congrFun
          (hπ.eq_of_comp_eq (g₂ := fun w => sec ⟨i, z'⟩ ⟨_, hmem w⟩)
            (D.discLift hπ ⟨i, z'⟩).continuous (by fun_prop)
            (funext fun w => (congrFun (D.comp_discLift hπ ⟨i, z'⟩) w).trans
              (hsecp ⟨i, z'⟩ ⟨_, hmem w⟩).symm) v
            (hv.trans ((hsec0 ⟨i, z'⟩).symm.trans (congrArg _ (Subtype.ext hv'.symm))))) u
        have he : sec ⟨i, z⟩ ⟨_, hmem u⟩ = sec ⟨i, z'⟩ ⟨_, hmem u⟩ := by
          rw [← hdl, hu, hJt]
          congr 1
          exact Subtype.ext ((congrFun (D.comp_discLift hπ ⟨i, z'⟩) u).symm.trans
            ((congrArg π hu).trans (hLp ⟨i, z⟩ t)))
        rw [hname (huniq (i := i) (sec ⟨i, z⟩) (sec ⟨i, z'⟩) (hsecp ⟨i, z⟩) (hsecp ⟨i, z'⟩) _ he)]
      connected := Γ.reflTransGen_lift hπ hΓ hno }
  have hside : ∀ s t, D.sideRegion s = D.sideRegion t ↔ P.sideRegion b s = P.sideRegion b t :=
    fun s t => by
      refine ⟨fun h => by rw [← hreg, h, hreg], fun h => ?_⟩
      exact D.eq_of_mem_region (D.side_mem s.1 s.2)
        (((hreg t).trans h.symm).ge ((hreg s).le (D.side_mem s.1 s.2)))
  unfold IsEvenAdmissibleColouring
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h q hq hqs => ?_,
    fun h v k hk hkv => ?_⟩
  · obtain ⟨v, β, hβ⟩ := S.exists_vertex_of_region hsurj (D.sideRegion (q 0))
    let s : Fin 3 → {s // D.sideRegion s = D.sideRegion (q 0)} := fun j =>
      ⟨q j, (hside _ _).2 (hqs j)⟩
    have := h v (fun j => (β (s j)).1) (fun i j hij => hq (congrArg Subtype.val
      (β.injective (Subtype.ext hij)))) fun j => (β (s j)).2
    rw [hβ, hβ, hβ] at this
    exact this
  · obtain ⟨r, β, hβ⟩ := S.exists_region_of_vertex hsurj v
    let s : Fin 3 → {s // D.sideRegion s = r} := fun j => β.symm ⟨k j, hkv j⟩
    have hs : ∀ j, (k j).1 = φ (s j).1.1 := fun j => by
      rw [← hβ (s j), β.apply_symm_apply]
    rw [hs 0, hs 1, hs 2]
    exact h (fun j => (s j).1) (fun i j hij => hk (congrArg Subtype.val
      (β.symm.injective (Subtype.ext hij)))) fun j => (hside _ _).1 ((s j).2.trans (s 0).2.symm)

end Canon.EmbeddedTrivalentGraph

end
