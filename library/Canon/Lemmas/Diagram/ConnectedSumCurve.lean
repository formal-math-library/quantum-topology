/-
Iterated connected sums of diagrams and closed curves that meet a diagram in two points.
-/
import Canon.Diagram.ConnectedSumClosure
import Canon.Lemmas.Links3.Diagram.ConnectSumRecognition
import Canon.Published3.Diagram.CutFactor

/-!
# Connected sums of diagrams by closed curves

A link diagram is a connected sum of two others exactly when some closed curve that meets it in two
points has the two on its sides, with the loose ends on each side joined along the curve.  So the
iterated connected sums `Diagram.PD.IsConnectedSumOf` are the diagrams that such curves cut into
diagrams with the given property.

## Main results

* `Published3.TwoEdgeCut.exists_iso_connectSum`, `Published3.TwoEdgeCut.exists_iso_factor`: a closed
  curve shows a diagram as the connected sum of its factors, and every connected sum has one.
* `Diagram.PD.isConnectedSumOf_iff_exists_twoEdgeCut`: iterated connected sums and closed curves.
-/

open Diagram Diagram.PD

namespace Published3.TwoEdgeCut

variable {D D₁ D₂ : PD} (C : TwoEdgeCut D)

/-- The arcs closed up are known at the four ends of the arcs that the curve crosses, and every arc
between crossings on one side is kept. -/
theorem closedArc_eq : C.closedArc C.fst = C.snd ∧ C.closedArc C.snd = C.fst ∧
    C.closedArc (D.edge C.fst) = D.edge C.snd ∧ C.closedArc (D.edge C.snd) = D.edge C.fst ∧
    ∀ d, C.side (D.edge d).1 = C.side d.1 → C.closedArc d = D.edge d := by
  have h := C.isTwoCut
  refine ⟨TwoEdgeCutLemmas.detach_fst D.edge_edge D.edge_ne h.ne,
    TwoEdgeCutLemmas.detach_snd D.edge_ne h.ne,
    TwoEdgeCutLemmas.detach_edge_fst D.edge_edge D.edge_ne h.ne,
    TwoEdgeCutLemmas.detach_edge_snd D.edge_edge D.edge_ne h.ne,
    fun d hd => TwoEdgeCutLemmas.detach_of_ne D.edge_edge ?_ ?_ ?_ ?_⟩ <;> rintro rfl
  · exact Bool.noConfusion (h.inside_left.symm.trans (hd.trans h.outside_left))
  · exact Bool.noConfusion (h.inside_right.symm.trans (hd.trans h.outside_right))
  · rw [D.edge_edge] at hd
    exact Bool.noConfusion (h.inside_left.symm.trans (hd.symm.trans h.outside_left))
  · rw [D.edge_edge] at hd
    exact Bool.noConfusion (h.inside_right.symm.trans (hd.symm.trans h.outside_right))

/-- The darts of a factor are those on its side of the curve. -/
theorem exists_dart_eq_iff {b : Bool} {d : D.Dart} :
    (∃ x : (C.factor b).Dart, C.dart b x = d) ↔ C.side d.1 = b := by
  constructor
  · rintro ⟨x, rfl⟩
    exact C.mem_crossings.1 (List.get_mem _ _)
  · intro h
    obtain ⟨i, hi⟩ := List.get_of_mem (C.mem_crossings.2 h)
    exact ⟨(i, d.2), Prod.ext hi rfl⟩

/-- A diagram is the connected sum of its two factors at a closed curve. -/
theorem exists_iso_connectSum : ∃ (a : (C.factor true).Dart) (b : (C.factor false).Dart),
    D.Iso ((C.factor true).connectSum a (C.factor false) b) := by
  obtain ⟨a, ha⟩ := C.exists_dart_eq_iff.2 C.isTwoCut.inside_left
  obtain ⟨b, hb⟩ := C.exists_dart_eq_iff.2 C.isTwoCut.outside_right
  obtain ⟨-, h₂, h₃, -, -⟩ := C.closedArc_eq
  have hE : ∀ b (x : (C.factor b).Dart),
      C.dart b ((C.factor b).edge x) = C.closedArc (C.dart b x) := C.dart_factorEdge
  have hEa : C.dart true ((C.factor true).edge a) = D.edge C.snd := by rw [hE, ha, h₃]
  have hEb : C.dart false ((C.factor false).edge b) = C.fst := by rw [hE, hb, h₂]
  have hne : ∀ {x : (C.factor true).Dart} {y : (C.factor false).Dart},
      C.dart true x ≠ C.dart false y := fun {x y} e => Bool.noConfusion
    ((C.exists_dart_eq_iff.1 ⟨x, rfl⟩).symm.trans (C.exists_dart_eq_iff.1 ⟨y, e.symm⟩))
  have hinj := C.dart_injective
  refine ⟨a, b, .symm (iso_of_connectSum (k₁ := (C.crossings true).get)
    (k₂ := (C.crossings false).get) (C.nodup_crossings _).injective_get
    (C.nodup_crossings _).injective_get (fun c c' e => hne (x := (c, 0)) (y := (c', 0))
      (Prod.ext e rfl)) (fun c => ?_) (fun d ha' hb' => ?_) (fun d ha' hb' => ?_) ?_ ?_
    (fun _ => rfl) (fun _ => rfl) ?_)⟩
  · cases hc : C.side c
    · exact .inr (List.get_of_mem (C.mem_crossings.2 hc))
    · exact .inl (List.get_of_mem (C.mem_crossings.2 hc))
  · refine (TwoEdgeCutLemmas.detach_of_ne D.edge_edge ?_ ?_ ?_ ?_).symm.trans (hE true d).symm
    · exact fun e => hne (e.trans hEb.symm)
    · exact fun e => hne (e.trans hb.symm)
    · exact fun e => ha' (hinj _ (e.trans ha.symm))
    · exact fun e => hb' (hinj _ (e.trans hEa.symm))
  · refine (TwoEdgeCutLemmas.detach_of_ne D.edge_edge ?_ ?_ ?_ ?_).symm.trans (hE false d).symm
    · exact fun e => hb' (hinj _ (e.trans hEb.symm))
    · exact fun e => ha' (hinj _ (e.trans hb.symm))
    · exact fun e => hne (ha.trans e.symm)
    · exact fun e => hne (hEa.trans e.symm)
  · exact ((congrArg D.edge ha).trans (D.edge_edge _)).trans hEb.symm
  · exact (congrArg D.edge hb).trans hEa.symm
  · have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (C.loopSide · = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
    exact this

/-- A diagram whose crossings and arcs are those on one side of the curve, closed up, is the factor
on this side, up to relabelling. -/
theorem iso_factor {D' : PD} {b : Bool} {k : D'.Crossing → D.Crossing} {r : D'.Crossing → ZMod 4}
    (hk : Function.Injective k) (hs : ∀ c, C.side c = b ↔ ∃ x, k x = c)
    (he : ∀ d, C.closedArc (k d.1, d.2 + r d.1) =
      (k (D'.edge d).1, (D'.edge d).2 + r (D'.edge d).1))
    (ho : ∀ d, D.isOver (k d.1, d.2 + r d.1) = D'.isOver d)
    (hl : D'.loops = (Finset.univ.filter (C.loopSide · = b)).card) : D'.Iso (C.factor b) := by
  choose i hi using fun x => List.get_of_mem (C.mem_crossings.2 ((hs _).2 ⟨x, rfl⟩))
  have hbij : Function.Bijective i := ⟨fun x y h => hk (by rw [← hi, ← hi, h]), fun j => by
    obtain ⟨x, hx⟩ := (hs _).1 (C.exists_dart_eq_iff.1 ⟨(j, 0), rfl⟩)
    exact ⟨x, (C.nodup_crossings b).injective_get ((hi x).trans hx)⟩⟩
  have hd : ∀ c j, C.dart b (i c, j) = (k c, j) := fun c j => Prod.ext (hi _) rfl
  refine (iso_iff _ _).2 ⟨.ofBijective i hbij, r, hl, fun c j => ?_, fun c j => ?_⟩
  · refine C.dart_injective b ((C.dart_factorEdge b (i c, j + r c)).trans ?_)
    rw [hd, he (c, j)]
    exact (hd _ _).symm
  · exact (congrArg D.isOver (hd _ _)).trans (ho (c, j))

/-- A connected sum of two diagrams has a closed curve with these diagrams as its factors. -/
theorem exists_iso_factor {a : D₁.Dart} {b : D₂.Dart} (h : D.Iso (D₁.connectSum a D₂ b)) :
    ∃ C : TwoEdgeCut D, D₁.Iso (C.factor true) ∧ D₂.Iso (C.factor false) := by
  obtain ⟨f, r, h⟩ := (iso_iff _ _).1 h.symm
  let s : ∀ {m n : ℕ}, Fin (m + n) → Bool :=
    Fin.addCases (motive := fun _ => Bool) (fun _ => true) fun _ => false
  have sl : ∀ {m n : ℕ} (i : Fin m), s (Fin.castAdd n i) = true := fun i => Fin.addCases_left i
  have sr : ∀ {m n : ℕ} (i : Fin n), s (Fin.natAdd m i) = false := fun i => Fin.addCases_right i
  have hl : ∀ d : D₁.Dart, s (f.symm (h.dartEquiv (sumInl a b d)).1) = true := fun d => by
    rw [h.dartEquiv_apply, f.symm_apply_apply]
    exact sl d.1
  have hr : ∀ d : D₂.Dart, s (f.symm (h.dartEquiv (sumInr a b d)).1) = false := fun d => by
    rw [h.dartEquiv_apply, f.symm_apply_apply]
    exact sr d.1
  let C : TwoEdgeCut D :=
    { side := fun c => s (f.symm c)
      loopSide := fun i => s (Fin.cast h.loops_eq.symm i)
      fst := h.dartEquiv (sumInr a b b)
      snd := h.dartEquiv (sumInr a b (D₂.edge b))
      crosses := ⟨fun e => D₂.edge_ne b (sumInr_injective (h.dartEquiv.injective e)).symm,
        fun d => by
          obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d
          rw [h.edge_dartEquiv, h.dartEquiv.injective.eq_iff, h.dartEquiv.injective.eq_iff]
          rcases exists_sumInl_or_sumInr d with ⟨d, rfl⟩ | ⟨d, rfl⟩
          · rw [hl]
            simp [sumInl_ne_sumInr]
          · rw [hr, sumInr_injective.eq_iff, sumInr_injective.eq_iff]
            by_cases h1 : d = b
            · rw [h1, connectSum_edge_sumInr_self, hl]
              simp
            by_cases h2 : d = D₂.edge b
            · rw [h2, connectSum_edge_sumInr_edge, hl]
              simp
            rw [connectSum_edge_sumInr_of_ne h1 h2, hr]
            simp [h1, h2]⟩ }
  have hloops : ∀ b', (Finset.univ.filter (C.loopSide · = b')).card =
      bif b' then D₁.loops else D₂.loops := fun b' => by
    rw [Finset.card_filter, ← Equiv.sum_comp (finCongr h.loops_eq)]
    refine (Fin.sum_univ_add (a := D₁.loops) (b := D₂.loops) _).trans ?_
    have e₁ : ∀ i, C.loopSide (finCongr h.loops_eq (Fin.castAdd D₂.loops i)) = true := fun i => sl i
    have e₂ : ∀ i, C.loopSide (finCongr h.loops_eq (Fin.natAdd D₁.loops i)) = false := fun i => sr i
    simp only [e₁, e₂]
    cases b' <;> simp
  have hf : D.edge C.fst = h.dartEquiv (sumInl a b (D₁.edge a)) := by
    rw [h.edge_dartEquiv, connectSum_edge_sumInr_self]
  have hs : D.edge C.snd = h.dartEquiv (sumInl a b a) := by
    rw [h.edge_dartEquiv, connectSum_edge_sumInr_edge]
  obtain ⟨h1, h2, h3, h4, h5⟩ := C.closedArc_eq
  refine ⟨C, C.iso_factor (k := fun c => f (Fin.castAdd _ c)) (r := fun c => r (Fin.castAdd _ c))
    (f.injective.comp (Fin.castAdd_injective _ _)) (fun c => ?_) (fun d => ?_)
    (fun d => (h.isOver_dartEquiv (sumInl a b d)).trans (connectSum_isOver_sumInl d))
    (hloops true).symm, C.iso_factor (k := fun c => f (Fin.natAdd _ c))
    (r := fun c => r (Fin.natAdd _ c)) (f.injective.comp (Fin.natAdd_injective _ _)) (fun c => ?_)
    (fun d => ?_) (fun d => (h.isOver_dartEquiv (sumInr a b d)).trans (connectSum_isOver_sumInr d))
    (hloops false).symm⟩
  · obtain ⟨c, rfl⟩ := f.surjective c
    rcases exists_castAdd_or_natAdd c with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact iff_of_true (hl (x, 0)) ⟨x, rfl⟩
    · refine iff_of_false (fun e => Bool.noConfusion ((hr (x, 0)).symm.trans e)) ?_
      rintro ⟨y, hy⟩
      exact sumInl_ne_sumInr (a := a) (b := b) (y, 0) (x, 0) (Prod.ext (f.injective hy) rfl)
  · show C.closedArc (h.dartEquiv (sumInl a b d)) = h.dartEquiv (sumInl a b (D₁.edge d))
    by_cases e1 : d = a
    · rw [e1, ← hs, h4, hf]
    by_cases e2 : d = D₁.edge a
    · rw [e2, ← hf, h3, hs, D₁.edge_edge]
    have e3 := h.edge_dartEquiv (sumInl a b d)
    rw [connectSum_edge_sumInl_of_ne e1 e2] at e3
    rw [h5 _ (by rw [e3]; exact (hl _).trans (hl _).symm), e3]
  · obtain ⟨c, rfl⟩ := f.surjective c
    rcases exists_castAdd_or_natAdd c with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine iff_of_false (fun e => Bool.noConfusion ((hl (x, 0)).symm.trans e)) ?_
      rintro ⟨y, hy⟩
      exact sumInl_ne_sumInr (a := a) (b := b) (x, 0) (y, 0) (Prod.ext (f.injective hy).symm rfl)
    · exact iff_of_true (hr (x, 0)) ⟨x, rfl⟩
  · show C.closedArc (h.dartEquiv (sumInr a b d)) = h.dartEquiv (sumInr a b (D₂.edge d))
    by_cases e1 : d = b
    · rw [e1]
      exact h1
    by_cases e2 : d = D₂.edge b
    · rw [e2, D₂.edge_edge]
      exact h2
    have e3 := h.edge_dartEquiv (sumInr a b d)
    rw [connectSum_edge_sumInr_of_ne e1 e2] at e3
    rw [h5 _ (by rw [e3]; exact (hr _).trans (hr _).symm), e3]

end Published3.TwoEdgeCut

namespace Diagram.PD

/-- **Connected sums by closed curves.** A link diagram is an iterated connected sum of diagrams
with the property `P` exactly when, up to relabelling, it has the property itself, or some closed
curve that meets it in two points has such a sum on each of its sides. -/
theorem isConnectedSumOf_iff_exists_twoEdgeCut {P : PD → Prop} {D : PD} :
    D.IsConnectedSumOf P ↔ (∃ D', P D' ∧ D.Iso D') ∨
      ∃ C : Published3.TwoEdgeCut D, ∀ b, (C.factor b).IsConnectedSumOf P := by
  have hP : ∀ {D E : PD}, D.Iso E → D.IsConnectedSumOf P → E.IsConnectedSumOf P := fun e h => by
    cases h with
    | of h e' => exact .of h (e.symm.trans e')
    | sum a b h₁ h₂ h => exact .sum a b h₁ h₂ (e.symm.trans h)
  constructor
  · intro h
    cases h with
    | of h e => exact .inl ⟨_, h, e⟩
    | sum a b h₁ h₂ h =>
      obtain ⟨C, e₁, e₂⟩ := Published3.TwoEdgeCut.exists_iso_factor h
      exact .inr ⟨C, Bool.rec (hP e₂ h₂) (hP e₁ h₁)⟩
  · rintro (⟨D', h, e⟩ | ⟨C, h⟩)
    · exact .of h e
    · obtain ⟨a, b, e⟩ := C.exists_iso_connectSum
      exact .sum a b (h true) (h false) e

end Diagram.PD
