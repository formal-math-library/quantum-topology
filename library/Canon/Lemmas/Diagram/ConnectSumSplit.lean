/-
A code with two arcs between the same two regions is a connected sum.
-/
import Canon.Diagram.Prime
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.PieceRestrict
import Canon.Lemmas.Diagram.Reduced

/-!
# Splitting a code that is not prime

If a connected code has two different arcs between the same two regions, cutting them gives the
codes of two diagrams, each connected and with at least one crossing, of which the code is the
connected sum, up to a relabelling.  This is the inverse of `Diagram.PD.connectSum`, and it is the
induction step for statements about diagrammatic connected sums of prime diagrams.

* `Diagram.PD.IsArcPair.exists_isIsoVia_connectSum`, `Diagram.PD.IsArcPair.exists_iso_connectSum`:
  the splitting along two such arcs, with and without the positions of the two cut arcs.
* `Diagram.PD.exists_iso_connectSum_of_not_isPrime`: a connected code that is not prime is a
  connected sum of two connected codes with crossings.
-/

namespace Diagram

namespace PD

variable {D : PD} {x y : D.Dart}

/-- A code without loops in which every crossing is joined to one of them by a chain of arcs is
connected. -/
theorem isConnected_of_forall_reflTransGen (hl : D.loops = 0) (c₀ : D.Crossing)
    (h : ∀ c, Relation.ReflTransGen D.Adj c₀ c) : D.IsConnected := by
  rw [D.isConnected_iff_numPieces_add_loops, hl, add_zero]
  exact D.numPieces_eq_one_of_reachable c₀.pos fun a b =>
    (D.reflTransGen_adj_symm (h a)).trans (h b)

/-- In a connected code with a crossing every two crossings are joined by a chain of arcs. -/
theorem IsConnected.loops_eq_zero_and_reflTransGen (hD : D.IsConnected) (c₀ : D.Crossing) :
    D.loops = 0 ∧ ∀ c, Relation.ReflTransGen D.Adj c₀ c := by
  have h1 := D.isConnected_iff_numPieces_add_loops.1 hD
  have h2 := D.numPieces_pos_iff.2 c₀.pos
  exact ⟨by omega, fun c => D.reachable_of_numPieces_eq_one (by omega) c₀ c⟩

/-- **A code is the connected sum along two arcs between the same two regions.**  For a connected
code `D` and two such darts `x`, `y` there are connected codes `D₁`, `D₂` with crossings, a dart
`a` of `D₁` and a dart `b` of `D₂`, such that `D` is their connected sum along `a` and `b` up to
a relabelling that takes `a` to `x` and `b` to `y`. -/
theorem IsArcPair.exists_isIsoVia_connectSum (h : D.IsArcPair x y) (hD : D.IsConnected) :
    ∃ (D₁ D₂ : PD) (a : D₁.Dart) (b : D₂.Dart), D₁.IsConnected ∧ D₂.IsConnected ∧
      0 < D₁.numCrossings ∧ 0 < D₂.numCrossings ∧
      ∃ (e : (D₁.connectSum a D₂ b).Crossing ≃ D.Crossing)
        (r : (D₁.connectSum a D₂ b).Crossing → ZMod 4)
        (hv : (D₁.connectSum a D₂ b).IsIsoVia D e r),
        hv.dartEquiv (sumInl a b a) = x ∧ hv.dartEquiv (sumInr a b b) = y := by
  classical
  obtain ⟨hl, hconn⟩ := hD.loops_eq_zero_and_reflTransGen x.1
  obtain ⟨hpl, hsep⟩ := h.cutRaw_isPlanar hconn
  -- the code after the cut, and the crossings on the side of `x`
  let C : PD :=
    { D with
      edge := D.pairCutPerm x y
      edge_edge := h.pairCutPerm_pairCutPerm
      edge_ne := h.pairCutPerm_ne
      planar := ⟨h.cutRaw.isPlanar_iff.1 hpl⟩ }
  have htot : ∀ c, Relation.ReflTransGen C.Adj x.1 c ∨ Relation.ReflTransGen C.Adj y.1 c :=
    fun c => h.reflTransGen_cut hconn c
  have hexcl : ∀ c, Relation.ReflTransGen C.Adj x.1 c → ¬ Relation.ReflTransGen C.Adj y.1 c :=
    fun c h1 h2 => hsep (h1.trans (C.reflTransGen_adj_symm h2))
  let side : D.Crossing → Prop := fun c => Relation.ReflTransGen C.Adj x.1 c
  let σ := (Fintype.equivFin {c // side c}).symm
  let τ := (Fintype.equivFin {c // ¬ side c}).symm
  let e₁ : Fin (Fintype.card {c // side c}) ↪ C.Crossing :=
    σ.toEmbedding.trans (Function.Embedding.subtype _)
  let e₂ : Fin (Fintype.card {c // ¬ side c}) ↪ C.Crossing :=
    τ.toEmbedding.trans (Function.Embedding.subtype _)
  have he₁ : ∀ j i, ∃ j', e₁ j' = (C.edge (e₁ j, i)).1 := by
    intro j i
    have hj : side (C.edge (e₁ j, i)).1 := (σ j).2.tail ⟨i, rfl⟩
    exact ⟨σ.symm ⟨_, hj⟩, by simp [e₁]⟩
  have he₂ : ∀ j i, ∃ j', e₂ j' = (C.edge (e₂ j, i)).1 := by
    intro j i
    have hj : ¬ side (C.edge (e₂ j, i)).1 := fun hs =>
      (τ j).2 (hs.tail (C.adj_symm ⟨i, rfl⟩))
    exact ⟨τ.symm ⟨_, hj⟩, by simp [e₂]⟩
  have hx : side x.1 := Relation.ReflTransGen.refl
  have hy : ¬ side y.1 := fun hs => hexcl _ hs Relation.ReflTransGen.refl
  let D₁ := C.restrictPieces e₁ he₁
  let D₂ := C.restrictPieces e₂ he₂
  let ι₁ : D₁.Dart → D.Dart := C.restrictDart e₁
  let ι₂ : D₂.Dart → D.Dart := C.restrictDart e₂
  let a : D₁.Dart := (σ.symm ⟨x.1, hx⟩, x.2)
  let b : D₂.Dart := (τ.symm ⟨y.1, hy⟩, y.2)
  have hval₁ : ∀ j, e₁ j = (σ j).1 := fun _ => rfl
  have hval₂ : ∀ j, e₂ j = (τ j).1 := fun _ => rfl
  have ha : ι₁ a = x :=
    Prod.ext ((hval₁ _).trans (congrArg Subtype.val (σ.apply_symm_apply ⟨x.1, hx⟩))) rfl
  have hb : ι₂ b = y :=
    Prod.ext ((hval₂ _).trans (congrArg Subtype.val (τ.apply_symm_apply ⟨y.1, hy⟩))) rfl
  have hE₁ : ∀ d, ι₁ (D₁.edge d) = D.pairCutPerm x y (ι₁ d) := C.restrictDart_edge e₁ he₁
  have hE₂ : ∀ d, ι₂ (D₂.edge d) = D.pairCutPerm x y (ι₂ d) := C.restrictDart_edge e₂ he₂
  have hι₁ : Function.Injective ι₁ := C.restrictDart_injective e₁
  have hι₂ : Function.Injective ι₂ := C.restrictDart_injective e₂
  have hEa : ι₁ (D₁.edge a) = D.edge y := by rw [hE₁, ha, h.pairCutPerm_fst]
  have hEb : ι₂ (D₂.edge b) = D.edge x := by rw [hE₂, hb, h.pairCutPerm_snd]
  have hne₁₂ : ∀ d₁ d₂, ι₁ d₁ ≠ ι₂ d₂ := fun d₁ d₂ e => by
    have e' : (σ d₁.1).1 = (τ d₂.1).1 :=
      (hval₁ _).symm.trans ((congrArg Prod.fst e).trans (hval₂ _))
    exact (τ d₂.1).2 (e' ▸ (σ d₁.1).2)
  -- the sum, with its crossings sent to those of `D`
  let ε : (D₁.connectSum a D₂ b).Crossing ≃ D.Crossing :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans (Equiv.sumCompl side))
  let ψ : (D₁.connectSum a D₂ b).Dart → D.Dart := fun d => (ε d.1, d.2)
  have hψ₁ : ∀ d, ψ (sumInl a b d) = ι₁ d := fun d =>
    Prod.ext ((show ε (Fin.castAdd _ d.1) = (σ d.1).1 by
      show Equiv.sumCompl side (Equiv.sumCongr σ τ (finSumFinEquiv.symm (Fin.castAdd _ d.1))) = _
      exact congrArg (fun u => Equiv.sumCompl side (Equiv.sumCongr σ τ u))
        (finSumFinEquiv_symm_apply_castAdd d.1)).trans (hval₁ _).symm) rfl
  have hψ₂ : ∀ d, ψ (sumInr a b d) = ι₂ d := fun d =>
    Prod.ext ((show ε (Fin.natAdd _ d.1) = (τ d.1).1 by
      show Equiv.sumCompl side (Equiv.sumCongr σ τ (finSumFinEquiv.symm (Fin.natAdd _ d.1))) = _
      exact congrArg (fun u => Equiv.sumCompl side (Equiv.sumCongr σ τ u))
        (finSumFinEquiv_symm_apply_natAdd d.1)).trans (hval₂ _).symm) rfl
  have hedge : ∀ d, D.edge (ψ d) = ψ ((D₁.connectSum a D₂ b).edge d) := by
    intro d
    rcases exists_sumInl_or_sumInr d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · by_cases h1 : d = a
      · rw [h1, connectSum_edge_sumInl_self, hψ₁, hψ₂, ha, hEb]
      by_cases h2 : d = D₁.edge a
      · rw [h2, connectSum_edge_sumInl_edge, hψ₁, hψ₂, hb, hEa, D.edge_edge]
      rw [connectSum_edge_sumInl_of_ne h1 h2, hψ₁, hψ₁, hE₁, pairCutPerm_of_ne]
      · exact fun e => h1 (hι₁ (e.trans ha.symm))
      · exact fun e => hne₁₂ d b (e.trans hb.symm)
      · exact fun e => hne₁₂ d _ (e.trans hEb.symm)
      · exact fun e => h2 (hι₁ (e.trans hEa.symm))
    · by_cases h1 : d = b
      · rw [h1, connectSum_edge_sumInr_self, hψ₂, hψ₁, hb, hEa]
      by_cases h2 : d = D₂.edge b
      · rw [h2, connectSum_edge_sumInr_edge, hψ₂, hψ₁, ha, hEb, D.edge_edge]
      rw [connectSum_edge_sumInr_of_ne h1 h2, hψ₂, hψ₂, hE₂, pairCutPerm_of_ne]
      · exact fun e => hne₁₂ a d (ha.trans e.symm)
      · exact fun e => h1 (hι₂ (e.trans hb.symm))
      · exact fun e => h2 (hι₂ (e.trans hEb.symm))
      · exact fun e => hne₁₂ _ d (hEa.trans e.symm)
  have hover : ∀ d, D.isOver (ψ d) = (D₁.connectSum a D₂ b).isOver d := by
    intro d
    rcases exists_sumInl_or_sumInr d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [connectSum_isOver_sumInl, hψ₁]; rfl
    · rw [connectSum_isOver_sumInr, hψ₂]; rfl
  refine ⟨D₁, D₂, a, b, ?_, ?_, a.1.pos, b.1.pos, ?_⟩
  · refine isConnected_of_forall_reflTransGen rfl a.1 fun j => ?_
    have key : ∀ c, Relation.ReflTransGen C.Adj x.1 c →
        ∀ j, e₁ j = c → Relation.ReflTransGen D₁.Adj a.1 j := by
      intro c hc
      induction hc with
      | refl =>
        intro j hj
        have : j = a.1 := e₁.injective (hj.trans (congrArg Prod.fst ha).symm)
        rw [this]
      | @tail c c' hcx hcc ih =>
        intro j hj
        obtain ⟨i, hi⟩ := hcc
        have hc0 : e₁ (σ.symm ⟨c, hcx⟩) = c := by simp [e₁]
        refine (ih _ hc0).tail ⟨i, e₁.injective ?_⟩
        have h' : e₁ (D₁.edge (σ.symm ⟨c, hcx⟩, i)).1 = (C.edge (e₁ (σ.symm ⟨c, hcx⟩), i)).1 :=
          congrArg Prod.fst (hE₁ _)
        rw [h', hc0, hi, hj]
    exact key _ (σ j).2 j rfl
  · refine isConnected_of_forall_reflTransGen rfl b.1 fun j => ?_
    have key : ∀ c, Relation.ReflTransGen C.Adj y.1 c →
        ∀ j, e₂ j = c → Relation.ReflTransGen D₂.Adj b.1 j := by
      intro c hc
      induction hc with
      | refl =>
        intro j hj
        have : j = b.1 := e₂.injective (hj.trans (congrArg Prod.fst hb).symm)
        rw [this]
      | @tail c c' hcy hcc ih =>
        intro j hj
        obtain ⟨i, hi⟩ := hcc
        have hcs : ¬ side c := fun hs => hexcl _ hs hcy
        have hc0 : e₂ (τ.symm ⟨c, hcs⟩) = c := by simp [e₂]
        refine (ih _ hc0).tail ⟨i, e₂.injective ?_⟩
        have h' : e₂ (D₂.edge (τ.symm ⟨c, hcs⟩, i)).1 = (C.edge (e₂ (τ.symm ⟨c, hcs⟩), i)).1 :=
          congrArg Prod.fst (hE₂ _)
        rw [h', hc0, hi, hj]
    exact key _ ((htot _).resolve_left (τ j).2) j rfl
  · have hv : (D₁.connectSum a D₂ b).IsIsoVia D ε fun _ => 0 :=
      ⟨(show 0 + 0 = D.loops by omega),
        fun c i => by rw [add_zero, add_zero]; exact hedge (c, i),
        fun c i => by rw [add_zero]; exact hover (c, i)⟩
    have hψ : ∀ d, hv.dartEquiv d = ψ d := fun d => Prod.ext rfl (add_zero d.2)
    exact ⟨ε, fun _ => 0, hv, (hψ _).trans ((hψ₁ a).trans ha),
      (hψ _).trans ((hψ₂ b).trans hb)⟩

/-- A code with an arc pair is, up to a relabelling, the connected sum of two connected codes with
crossings. -/
theorem IsArcPair.exists_iso_connectSum (h : D.IsArcPair x y) (hD : D.IsConnected) :
    ∃ (D₁ D₂ : PD) (a : D₁.Dart) (b : D₂.Dart), D₁.IsConnected ∧ D₂.IsConnected ∧
      0 < D₁.numCrossings ∧ 0 < D₂.numCrossings ∧ (D₁.connectSum a D₂ b).Iso D := by
  obtain ⟨D₁, D₂, a, b, h1, h2, h3, h4, e, r, hv, -⟩ := h.exists_isIsoVia_connectSum hD
  exact ⟨D₁, D₂, a, b, h1, h2, h3, h4, (iso_iff _ _).2 ⟨e, r, hv⟩⟩

/-- A connected code that is not prime is, up to a relabelling, the connected sum of two connected
codes with crossings. -/
theorem exists_iso_connectSum_of_not_isPrime (hD : D.IsConnected) (hp : ¬ D.IsPrime) :
    ∃ (D₁ D₂ : PD) (a : D₁.Dart) (b : D₂.Dart), D₁.IsConnected ∧ D₂.IsConnected ∧
      0 < D₁.numCrossings ∧ 0 < D₂.numCrossings ∧ (D₁.connectSum a D₂ b).Iso D := by
  have h1 := D.isConnected_iff_numPieces_add_loops.1 hD
  obtain ⟨d, d', hr, hle, hne⟩ : ∃ d d', D.nextCorner.SameCycle d d' ∧
      D.nextCorner.SameCycle (D.edge d) (D.edge d') ∧ d' ≠ d := by
    by_contra hn
    exact hp ⟨by omega, fun d d' hr hl => by_contra fun hd => hn ⟨d, d', hr, hl, hd⟩⟩
  exact IsArcPair.exists_iso_connectSum ⟨Ne.symm hne, hr, hle⟩ hD

end PD

end Diagram
