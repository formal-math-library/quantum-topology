/-
Tests for the entries of the chain maps of movies of tangle diagrams.
-/
import Canon.BarNatan.TangleMovie.Sanity
import Canon.Lemmas.BarNatan.Ends.WithoutEnds
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.ReidemeisterOneReduction
import Canon.Lemmas.BarNatan.ReidemeisterTwoReduction

/-!
# Tests for the entries of the chain maps of movies of tangle diagrams

* For movies of link diagrams they are the entries `BarNatan.Movie.entry`.
* The entries of every step commute with the differentials, so they are those of a chain map, and
  the entries of a movie are homogeneous of its degree.
* The morphism `D(Ψ, I, …, I)` is a chain map or the identity if `Ψ` is, and it respects
  composition.  The differential of the diagram in the hole `0` induces the part of the differential
  of the composite diagram that changes the crossings in the hole `0`, with its signs.  A closed
  curve of the composite diagram is the same curve as exactly one closed curve that `D` composes
  from the smoothings of the pieces.
* A relabelling has product cobordisms as its entries, with the sign of the reordering of the
  crossings with their `1`-smoothing.
* A saddle between two arcs and two arcs, in the hole of a disk with four ends, has the saddle
  cobordism as its entry.
* Anywhere inside a tangle diagram, a circle that is born and dies has the entries `0`, because of
  the relation for spheres; a curl that is added and removed has those of the identity, and so has a
  strand that is passed over another one and back.
-/

namespace BarNatan.TangleMovieEntrySanity

open CategoryTheory
open OrientedTangleDiagram (strand kink circles parallel bigon flat turnback)

/-- **The entries of a movie of link diagrams** are those of `BarNatan.Movie.entry`. -/
theorem entry_toTangle {X Y : OrientedTangleDiagram []} (M : Movie X Y) :
    M.toTangle.entry = M.entry :=
  M.entry_toTangle

variable {s : List Bool}

/-! ### Chain maps and their degrees -/

/-- **The entries of a step commute with the differentials** of the brackets of the two frames. -/
theorem isChainMap_entry {X Y : OrientedTangleDiagram s} (σ : TangleStep X Y) :
    IsChainMap X Y σ.entry :=
  σ.isChainMap_entry

/-- **The entries of a movie have its degree**, for the smoothings with their degree shifts. -/
theorem entry_mem_homogeneous {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) (a : X.State)
    (a' : Y.State) : m.entry a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a' + m.degree) :=
  m.entry_mem_homogeneous a a'

/-! ### Relabellings -/

/-- **The entries of a relabelling** are product cobordisms, from a state `a` to the same state of
the relabelled record, with the sign `(-1)^k` for the `k` pairs of crossings with their
`1`-smoothing in `a` whose order the relabelling reverses. -/
theorem entry_relabel {X Y : OrientedTangleDiagram s} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) (a : X.State) :
    ∃ b : (X.smoothing a).Iso (Y.smoothing fun c => a (e.symm c)),
      TangleStep.entry (.relabel e r π h) a (fun c => a (e.symm c)) =
        cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a •
          Cob3l.homMk (Cobordism.ofIso b) :=
  ⟨_, tangleRelabelEntry_cubeReindex e r π h.1 h.2.1 a⟩

/-- Between states that do not correspond, the entry of a relabelling is zero. -/
theorem entry_relabel_of_ne {X Y : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) (a : X.State)
    (a' : Y.State) (ha : a' ≠ fun c => a (e.symm c)) :
    TangleStep.entry (.relabel e r π h) a a' = 0 :=
  tangleRelabelEntry_eq_zero e r π ha

/-! ### The operation of planar arc diagrams -/

section Wires

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (W : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
  (hW : W.IsDrawable) {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))

/-- Between two states of a composite diagram that agree outside the hole `0`, the edges of its cube
are those of the cube of the diagram in the hole `0`, and they have the same signs. -/
theorem isCubeEdge_head (a a' : (W.wireAct hW (pieces L T)).State)
    (ht : tailState T (W.partState (pieces L T) a) = tailState T (W.partState (pieces L T) a')) :
    (IsCubeEdge a a' ↔ IsCubeEdge (headState T (W.partState (pieces L T) a))
      (headState T (W.partState (pieces L T) a'))) ∧
    (IsCubeEdge a a' → cubeSign inferInstance a a' =
      cubeSign inferInstance (headState T (W.partState (pieces L T) a))
        (headState T (W.partState (pieces L T) a'))) := by
  rw [W.isCubeEdge_iff_partState hW, W.cubeSign_eq_partState hW]
  generalize W.partState (pieces L T) a = u at ht ⊢
  generalize W.partState (pieces L T) a' = u' at ht ⊢
  have key : IsCubeEdge (headState T u) (headState T u') → ∃ c, headState T u c = false ∧
      u' = updateHead T u (Function.update (headState T u) c true) := by
    intro hE
    obtain ⟨c, hc, hup⟩ := hE.exists_update
    refine ⟨c, hc, funext fun j => Fin.cases ?_ (fun l => ?_) j⟩
    · exact hup.trans (headState_updateHead T u _).symm
    · exact (congrFun ht l).symm.trans (congrFun (tailState_updateHead T u _) l).symm
  have h : IsCubeEdge (cubeJoin u) (cubeJoin u') → IsCubeEdge (headState T u) (headState T u') := by
    intro hE
    obtain ⟨i, c, hc, hup⟩ := (isCubeEdge_cubeJoin_iff u u').1 hE
    revert c
    refine Fin.cases (fun c hc hup => ?_) (fun l (c : (T l).Crossing) hc hup => ?_) i
    · have e : headState T u' = Function.update (headState T u) c true :=
        (congrArg (headState T) hup).trans (headState_updateHead T u _)
      rw [e]
      exact isCubeEdge_update hc
    · have e : tailState T u' =
          Function.update (tailState T u) l (Function.update (tailState T u l) c true) :=
        (congrArg (tailState T) hup).trans (tailState_updateTail T u l _)
      have e' := congrFun (congrFun (ht.trans e) l) c
      rw [Function.update_self, Function.update_self] at e'
      exact absurd (hc.symm.trans e') Bool.false_ne_true
  refine ⟨⟨h, fun hE => ?_⟩, fun hE => ?_⟩
  · obtain ⟨c, hc, hu'⟩ := key hE
    exact (isCubeEdge_cubeJoin_iff u u').2 ⟨0, c, hc, hu'⟩
  · obtain ⟨c, hc, rfl⟩ := key (h hE)
    rw [cubeSign_partOrder_updateHead W hW T u c hc, headState_updateHead]

/-- On the wiring of `D`: the entries that the differential of the diagram in the hole `0` induces. -/
theorem wireEntry_differential
    (ν : Fin (Fintype.card (W.SubstLoop fun j => (pieces L T j).arcs)) ≃
      W.SubstLoop fun j => (pieces L T j).arcs)
    (a a' : (W.wireAct hW (pieces L T)).State)
    (ht : tailState T (W.partState (pieces L T) a) = tailState T (W.partState (pieces L T) a')) :
    wireEntry W hW (cubeEdge L.cubeEdgeMap inferInstance) T ν ν a a' =
      cubeEdge (W.wireAct hW (pieces L T)).cubeEdgeMap inferInstance a a' := by
  obtain ⟨h1, h2⟩ := isCubeEdge_head W hW T a a' ht
  have hs : entrySign T (L.numNegative + L.numNegative) (W.partState (pieces L T) a) = 1 :=
    Even.neg_one_pow (Even.mul_right (Even.add_self L.numNegative) _)
  have hA : W.coblMap hW (actFamily (cubeEdge L.cubeEdgeMap inferInstance) T
        (W.partState (pieces L T) a) (W.partState (pieces L T) a')) =
      partCoreHom W hW T (W.partState (pieces L T) a) (W.partState (pieces L T) a')
        (cubeEdge L.cubeEdgeMap inferInstance (headState T (W.partState (pieces L T) a))
          (headState T (W.partState (pieces L T) a'))) := by
    refine congrArg (W.coblMap hW) (funext fun j => Fin.cases rfl (fun l => ?_) j)
    change cubeDelta (fun v => Cob3l.of ((T l).smoothing v))
      (tailState T (W.partState (pieces L T) a) l) (tailState T (W.partState (pieces L T) a') l) =
      (T l).cubeEdgeMap (tailState T (W.partState (pieces L T) a) l)
        (tailState T (W.partState (pieces L T) a') l)
    rw [← congrFun ht l, cubeDelta_self,
      (T l).cubeEdgeMap_self fun s q => (T l).planar.smoothing_pair _ q]
  rw [wireEntry_eq W hW, hs, one_smul, hA]
  by_cases hE : IsCubeEdge a a'
  · have h3 : W.coblMap hW (fun j => (pieces L T j).cubeEdgeMap (W.partState (pieces L T) a j)
          (W.partState (pieces L T) a' j)) =
        partCoreHom W hW T (W.partState (pieces L T) a) (W.partState (pieces L T) a')
          (L.cubeEdgeMap (headState T (W.partState (pieces L T) a))
            (headState T (W.partState (pieces L T) a'))) :=
      congrArg (W.coblMap hW) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
    rw [cubeEdge_eq _ _ hE, cubeEdge_eq _ _ (h1.1 hE), map_zsmul, h2 hE, ← h3,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← Category.assoc,
      ← W.cubeEdgeMap_comp_sameClosedCurveIso_hom hW (pieces L T) ν a a', Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · rw [cubeEdge_eq_zero _ _ hE, cubeEdge_eq_zero _ _ fun h => hE (h1.2 h), map_zero,
      Limits.zero_comp, Limits.comp_zero]

end Wires

section Operation

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' L'' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  {m'' : ℕ} (J'' : D.PieceRegion (withActive L'' T) → Fin m'')
  (ν'' : Fin (Fintype.card (D.SeamLoop (withActive L'' T))) ≃ D.SeamLoop (withActive L'' T))
  (hJ'' : D.IsRegionGluing (withActive L'' T) J'')

/-- **A chain map induces a chain map**: if the entries of `Ψ` commute with the differentials, then
those of `D(Ψ, I, …, I)` do. -/
theorem isChainMap_tangleActEntry
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (hf : IsChainMap L L' f) :
    IsChainMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
      (D.tangleActEntry f T J ν hJ J' ν' hJ') :=
  D.isChainMap_tangleActEntry f T J ν hJ J' ν' hJ' hf

/-- **The bracket of a composite diagram is the complex that `D` composes from the brackets of the
pieces**: between two states that agree outside the hole `0`, the differential of the diagram in the
hole `0` and identities in the other holes induce the differential of the composite diagram. -/
theorem tangleActEntry_differential (a a' : (D.composite (withActive L T) J ν hJ).State)
    (h : ∀ j : Fin d, pieceState (withActive L T) a j.succ = pieceState (withActive L T) a' j.succ) :
    D.tangleActEntry (cubeEdge L.cubeEdgeMap inferInstance) T J ν hJ J ν hJ a a' =
      cubeEdge (D.composite (withActive L T) J ν hJ).cubeEdgeMap inferInstance a a' :=
  (D.tangleActEntry_eq _ T J ν hJ J ν hJ a a').trans
    (wireEntry_differential D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 T ν a a'
      (funext h))

/-- Identities in all holes induce the identity: **`D(I, …, I) = I`**. -/
theorem tangleActEntry_id (a a' : (D.composite (withActive L T) J ν hJ).State) :
    D.tangleActEntry (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T J ν hJ J ν
        hJ a a' =
      cubeDelta (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) a a' :=
  D.tangleActEntry_cubeDelta T J ν hJ a a'

/-- The operation **respects composition**: `D(Φ, I, …, I)`, followed by `D(Ψ, I, …, I)`, is
`D(ΨΦ, I, …, I)`. -/
theorem tangleActEntry_comp
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (g : ∀ (b' : L'.State) (b'' : L''.State),
      Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L''.smoothing b''))
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a'' : (D.composite (withActive L'' T) J'' ν'' hJ'').State) :
    ∑ b', D.tangleActEntry f T J ν hJ J' ν' hJ' a b' ≫
        D.tangleActEntry g T J' ν' hJ' J'' ν'' hJ'' b' a'' =
      D.tangleActEntry (fun b b'' => ∑ y, f b y ≫ g y b'') T J ν hJ J'' ν'' hJ'' a a'' :=
  D.sum_tangleActEntry_comp_tangleActEntry f g T J ν hJ J' ν' hJ' J'' ν'' hJ'' a a''

/-- **The closed curves of a composite diagram**, smoothed in some state, correspond one to one to
those that `D` composes from the smoothings of the pieces. -/
theorem existsUnique_sameClosedCurve (a : (D.composite (withActive L T) J ν hJ).State) :
    (∀ l, ∃! l', D.SameClosedCurve (withActive L T) J ν hJ a l l') ∧
      ∀ l', ∃! l, D.SameClosedCurve (withActive L T) J ν hJ a l l' := by
  rw [D.sameClosedCurve_eq]
  exact D.toPlanarArcCode.toArcDiagram.existsUnique_sameClosedCurve _ ν a

/-! ### Two interactions in one place -/

variable (σ : LocalStep L L') (τ : LocalStep L' L)

/-- The movie of two interactions `σ` and `τ` in the hole `0` of `D`, of which `τ` leads back to the
first frame. -/
abbrev twice : TangleMovie (D.composite (withActive L T) J ν hJ)
    (D.composite (withActive L T) J ν hJ) :=
  ((TangleMovie.nil _).snoc (.act D σ T J ν hJ J' ν' hJ')).snoc (.act D τ T J' ν' hJ' J ν hJ)

/-- Its entries are those that `D` induces from the product of the entries of the interactions. -/
theorem entry_twice : (twice D T J ν hJ J' ν' hJ' σ τ).entry =
    D.tangleActEntry (fun b b'' => ∑ y, σ.entry b y ≫ τ.entry y b'') T J ν hJ J ν hJ := by
  funext a c
  rw [← D.sum_tangleActEntry_comp_tangleActEntry σ.entry τ.entry T J ν hJ J' ν' hJ' J ν hJ a c]
  refine Finset.sum_congr rfl fun b _ => congrArg (· ≫ _) ?_
  refine (Finset.sum_eq_single a (fun a' _ h => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · exact (congrArg (· ≫ _) (cubeDelta_of_ne _ h.symm)).trans Limits.zero_comp
  · exact (congrArg (· ≫ _) (cubeDelta_self _ a)).trans (Category.id_comp _)

/-- If the product of the entries is the identity, then the movie has the entries of the identity. -/
theorem entry_twice_eq_id (h : ∀ b b', ∑ y, σ.entry b y ≫ τ.entry y b' =
      cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') :
    (twice D T J ν hJ J' ν' hJ' σ τ).entry = fun a a' =>
      cubeDelta (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) a a' := by
  rw [entry_twice]
  funext a a'
  refine Eq.trans ?_ (D.tangleActEntry_cubeDelta T J ν hJ a a')
  exact congrArg (fun f => D.tangleActEntry f T J ν hJ J ν hJ a a') (funext₂ h)

/-- If the product of the entries is zero, then the movie has the entries `0`. -/
theorem entry_twice_eq_zero (h : ∀ b b', ∑ y, σ.entry b y ≫ τ.entry y b' = 0) :
    (twice D T J ν hJ J' ν' hJ' σ τ).entry = fun _ _ => 0 := by
  rw [entry_twice, show (fun b b' => ∑ y, σ.entry b y ≫ τ.entry y b') = fun _ _ => 0 from
    funext₂ h]
  exact funext₂ fun a a' => D.tangleActEntry_zero T J ν hJ J ν hJ a a'

end Operation

section Places

variable {d : ℕ} {ss : Fin d → List Bool} (T : ∀ j, OrientedTangleDiagram (ss j))

/-- **A circle that is born and dies** anywhere inside a tangle diagram has the entries `0`: its
surface has a sphere as a component. -/
theorem entry_birth_death (b : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) s)
    {m : ℕ} (J : D.PieceRegion (withActive (circles 0 Fin.elim0) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (circles 0 Fin.elim0) T))) ≃
      D.SeamLoop (withActive (circles 0 Fin.elim0) T))
    (hJ : D.IsRegionGluing (withActive (circles 0 Fin.elim0) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (circles 1 fun _ => b) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (circles 1 fun _ => b) T))) ≃
      D.SeamLoop (withActive (circles 1 fun _ => b) T))
    (hJ' : D.IsRegionGluing (withActive (circles 1 fun _ => b) T) J') :
    (twice D T J ν hJ J' ν' hJ' (.birth b) (.death b)).entry = fun _ _ => 0 := by
  refine entry_twice_eq_zero D T J ν hJ J' ν' hJ' _ _ fun a a'' => Finset.sum_eq_zero fun a' _ => ?_
  obtain rfl : a = fun c => c.elim0 := funext fun c => c.elim0
  obtain rfl : a' = fun c => c.elim0 := funext fun c => c.elim0
  obtain rfl : a'' = fun c => c.elim0 := funext fun c => c.elim0
  refine (Cob3l.homMk_comp _ _).trans ?_
  exact Cob3l.homMk_eq_zero_of_sphere _ (by cases b <;> decide +kernel)

/-- **A curl that is added and removed** anywhere inside a tangle diagram has the entries of
the identity. -/
theorem entry_r1Inv_r1 (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) s)
    {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
      D.SeamLoop (withActive (strand a) T))
    (hJ : D.IsRegionGluing (withActive (strand a) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
      D.SeamLoop (withActive (kink b a) T))
    (hJ' : D.IsRegionGluing (withActive (kink b a) T) J') :
    (twice D T J ν hJ J' ν' hJ' (.r1Inv b a) (.r1 b a)).entry = fun t t' =>
      cubeDelta (fun u => Cob3l.of ((D.composite (withActive (strand a) T) J ν hJ).smoothing u))
        t t' := by
  refine entry_twice_eq_id D T J ν hJ J' ν' hJ' _ _ fun t t' => ?_
  obtain rfl : t = t' := funext fun c => c.elim0
  rw [cubeDelta_self]
  refine (Finset.sum_eq_single (![b] : Fin 1 → Bool) (fun s _ hs => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · have h : kinkEntryInv b t s = 0 := by
      unfold kinkEntryInv
      exact if_neg hs
    exact (congrArg (· ≫ _) h).trans Limits.zero_comp
  · obtain rfl : t = ![] := funext fun c => c.elim0
    change kinkEntryInv b _ _ ≫ kinkEntry b _ _ = 𝟙 _
    unfold kinkEntry kinkEntryInv
    cases b
    · have h := kinkRetractBot.F_comp_G
      rw [kinkRetractBot_eq.1, kinkRetractBot_eq.2] at h
      rw [if_pos rfl, if_pos rfl]
      exact h
    · have h := kinkRetractTop.F_comp_G
      rw [kinkRetractTop_eq.1, kinkRetractTop_eq.2] at h
      rw [if_pos rfl, if_pos rfl]
      exact h

/-- **A strand that is passed over another one and back**, anywhere inside a tangle diagram, has the
entries of the identity. -/
theorem entry_r2Inv_r2 (a b : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, !b, !a] ss) s)
    {m : ℕ} (J : D.PieceRegion (withActive (parallel a b) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (parallel a b) T))) ≃
      D.SeamLoop (withActive (parallel a b) T))
    (hJ : D.IsRegionGluing (withActive (parallel a b) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (bigon a b) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (bigon a b) T))) ≃
      D.SeamLoop (withActive (bigon a b) T))
    (hJ' : D.IsRegionGluing (withActive (bigon a b) T) J') :
    (twice D T J ν hJ J' ν' hJ' (.r2Inv a b) (.r2 a b)).entry = fun t t' =>
      cubeDelta (fun u => Cob3l.of ((D.composite (withActive (parallel a b) T) J ν hJ).smoothing u))
        t t' := by
  refine entry_twice_eq_id D T J ν hJ J' ν' hJ' _ _ fun t t' => ?_
  obtain rfl : t = t' := funext fun c => c.elim0
  rw [cubeDelta_self]
  have h := congrFun (congrFun isMatReduction_bigon.inv_hom t) t
  simp only [Limits.zero_comp, Limits.comp_zero, sub_zero] at h
  exact (Mat_.comp_apply _ _ _ _).symm.trans (h.trans (Mat_.id_apply_self _ _))

end Places

/-! ### A saddle between diagrams with four ends -/

section Saddle

open MovieSanity (noPieces)
open TangleMovieSanity (wheel saddleMovie onWheel isRegionGluing_wheelRegion isRelabelling_onWheel)

/-- The connected surface of genus `0` between two smoothings. -/
abbrev connected {k : ℕ} (O O' : Smoothing k) : Cobordism O O' :=
  .ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl

/-- Between two product cobordisms, a connected surface of genus `0` is again one. -/
theorem ofIso_comp_connected {k : ℕ} {O O' P P' : Smoothing k} (a : O.Iso O') (b : P.Iso P') :
    Cob3l.homMk (.ofIso a) ≫ Cob3l.homMk (connected O' P) ≫ Cob3l.homMk (.ofIso b) =
      Cob3l.homMk (connected O P') := by
  rw [Cob3l.homMk_comp, Cob3l.homMk_comp, Cobordism.comp_ofIso, Cobordism.ofIso_comp]
  exact congrArg Cob3l.homMk (Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl)

/-- If a wiring diagram whose only hole is the hole `0` composes a connected surface of genus `0`
from the cobordism in the hole, then its entry is such a surface. -/
theorem wireEntry_eq_connected {d : ℕ} [IsEmpty (Fin d)] {s₀ : List Bool} {ss : Fin d → List Bool}
    (W : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
    (hW : W.IsDrawable) {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (ν : Fin (Fintype.card (W.SubstLoop fun j => (pieces L T j).arcs)) ≃
      W.SubstLoop fun j => (pieces L T j).arcs)
    (ν' : Fin (Fintype.card (W.SubstLoop fun j => (pieces L' T j).arcs)) ≃
      W.SubstLoop fun j => (pieces L' T j).arcs)
    (a : (W.wireAct hW (pieces L T)).State) (a' : (W.wireAct hW (pieces L' T)).State)
    (C : ∀ j, Cobordism ((pieces L T j).smoothing (W.partState (pieces L T) a j))
      ((pieces L' T j).smoothing (W.partState (pieces L' T) a' j)))
    (hf : f (W.partState (pieces L T) a 0) (W.partState (pieces L' T) a' 0) = Cob3l.homMk (C 0))
    (hC : W.map C = connected _ _) :
    wireEntry W hW f T ν ν' a a' = Cob3l.homMk (connected _ _) := by
  have hfam : actFamily f T (W.partState (pieces L T) a) (W.partState (pieces L' T) a') =
      fun j => Cob3l.homMk (C j) :=
    funext fun j => Fin.cases hf (fun j => isEmptyElim j) j
  rw [wireEntry_eq W hW, hfam]
  unfold entrySign
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, one_smul]
  change Cob3l.homMk (Cobordism.ofMatching (W.SameClosedCurve _ ν a)) ≫ _ ≫
    Cob3l.homMk (Cobordism.ofMatching (Function.swap (W.SameClosedCurve _ ν' a'))) = _
  rw [W.ofMatching_sameClosedCurve hW, Cobordism.ofMatching_swap_eq_ofIso_symm
    (W.closedCurveIso hW _ ν' a') fun l l' => (W.closedCurveIso_loop_eq_iff hW _ ν' a' l l').symm]
  refine Eq.trans ?_ (ofIso_comp_connected (W.closedCurveIso hW (pieces L T) ν a)
    (W.closedCurveIso hW (pieces L' T) ν' a').symm)
  rw [← hC]
  exact congrArg (fun g => _ ≫ g ≫ _) (W.coblOp_map hW C)

variable {X Y Z : OrientedTangleDiagram s}

/-- If the frame before the last step of a movie has no crossings, the entries of the movie are sums
with one summand. -/
theorem entry_snoc_of_crossingless (m : TangleMovie X Y) (σ : TangleStep Y Z)
    (h : Y.numCrossings = 0) (a : X.State) (b : Y.State) (c : Z.State) :
    (m.snoc σ).entry a c = m.entry a b ≫ σ.entry b c :=
  Finset.sum_eq_single b (fun _ _ hb => absurd (funext fun x : Fin _ => (h ▸ x : Fin 0).elim0) hb)
    fun h => absurd (Finset.mem_univ _) h

/-- The entry of a relabelling of a diagram without crossings is a product cobordism. -/
theorem entry_relabel_of_crossingless {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) (hX : X.numCrossings = 0) (a : X.State) (b : Y.State) :
    ∃ i : (X.smoothing a).Iso (Y.smoothing b),
      TangleStep.entry (.relabel e r π h) a b = Cob3l.homMk (Cobordism.ofIso i) := by
  obtain rfl : b = cubeReindex e a := funext fun c => (hX ▸ e.symm c : Fin 0).elim0
  exact ⟨TangleDiagram.relabelStateIso π e r h.1 h.2.1 a,
    (tangleRelabelEntry_cubeReindex e r π h.1 h.2.1 a).trans ((congrArg (· • _)
      (cubeInvSign_eq_one inferInstance (LinearOrder.lift' e e.injective)
        (fun c => (hX ▸ c : Fin 0).elim0) a)).trans (one_smul _ _))⟩

set_option maxRecDepth 100000 in
/-- The saddle cobordism in the hole of the wheel is a connected surface of genus `0`. -/
theorem map_wheel (a : Bool) : let W := (wheel a).toPlanarArcCode.toArcDiagram
    ∀ (hW : W.IsDrawable) (t : (W.wireAct hW (pieces (flat a) noPieces)).State)
      (t' : (W.wireAct hW (pieces (turnback a) noPieces)).State),
      (W.map fun j => connected
        ((pieces (flat a) noPieces j).smoothing (W.partState (pieces (flat a) noPieces) t j))
        ((pieces (turnback a) noPieces j).smoothing
          (W.partState (pieces (turnback a) noPieces) t' j))) = connected _ _ := by
  cases a <;> decide +kernel

/-- **The entry of a saddle between two arcs and two arcs** is the saddle cobordism: the connected
surface of genus `0` that is bounded by the four arcs and the vertical lines over the four ends. -/
theorem entry_saddleMovie (a : Bool) (t : (flat a).State) (t' : (turnback a).State) :
    (saddleMovie a).entry t t' = Cob3l.homMk (connected _ _) := by
  let u : (onWheel a (flat a) (isRegionGluing_wheelRegion a).1).State := fun _ => false
  let u' : (onWheel a (turnback a) (isRegionGluing_wheelRegion a).2).State := fun _ => false
  obtain ⟨i, hi⟩ := entry_relabel_of_crossingless (isRelabelling_onWheel a).1 rfl t u
  obtain ⟨i', hi'⟩ := entry_relabel_of_crossingless (isRelabelling_onWheel a).2 rfl u' t'
  have h : TangleStep.entry (.act (wheel a) (.saddle a) noPieces _ _
      (isRegionGluing_wheelRegion a).1 _ _ (isRegionGluing_wheelRegion a).2) u u' =
      Cob3l.homMk (connected _ _) :=
    ((wheel a).tangleActEntry_eq _ noPieces _ _ _ _ _ _ u u').trans
      (wireEntry_eq_connected _ _ noPieces _ _ _ u u' _ rfl (map_wheel a _ u u'))
  refine (entry_snoc_of_crossingless _ _ rfl t u' t').trans ?_
  rw [entry_snoc_of_crossingless ((TangleMovie.nil (flat a)).snoc
    (.relabel _ _ _ (isRelabelling_onWheel a).1)) _ rfl t u u', entry_snoc_of_crossingless
    (TangleMovie.nil (flat a)) _ rfl t t u, show (TangleMovie.nil (flat a)).entry t t = 𝟙 _ from
    cubeDelta_self _ t, h, hi, hi', Category.id_comp, Category.assoc]
  exact ofIso_comp_connected i i'

end Saddle

end BarNatan.TangleMovieEntrySanity
