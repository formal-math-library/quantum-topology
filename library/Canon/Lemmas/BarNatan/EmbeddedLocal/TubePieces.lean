/-
The relation `4Tu` for surfaces given piece by piece.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Attach
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PiecesComp

/-!
# Tubes between the pieces of a surface

An abstract surface between two smoothings is given by its connected pieces, some of which may be
closed.  A tube may be attached between any two pieces, and the relation `4Tu` holds for such tubes.

## Main definitions and results

* `ComparisonTheorems.WehrliEmbedded.Pieces.join P a b`: a tube is attached between two pieces.
* `ComparisonTheorems.WehrliEmbedded.Pieces.homMk_join`: the relation `4Tu`.
* `ComparisonTheorems.WehrliEmbedded.Pieces.join_piece`: a tube between the pieces through two ports.
-/

open BarNatan

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded.Pieces

variable {k n : ℕ} {O O' Q Q' : Smoothing k} {I : Type*} [Fintype I]

/-- The surface with the pieces `P` and a tube between the pieces `a` and `b`, without its dots. -/
def join (P : Pieces O O' I) (a b : I) : Cobordism O O' :=
  (P.puncture ![a, b]).record.toCobordism.neckOff

/-- Attaching a tube and forgetting the dots commute. -/
theorem toCobordism_neckOff_record (P : Pieces O O' I) (a b : I) :
    (P.puncture ![a, b]).record.neckOff.toCobordism = P.join a b := by
  rw [← DottedCobordism.weigh_zero, DottedCobordism.weigh_neckOff, DottedCobordism.weigh_zero, join]

/-- Renaming the loops of a surface given by its pieces. -/
theorem transport_record (P : Pieces O O' I) (P' : Pieces Q Q' I) (f : O.Iso Q) (g : O'.Iso Q')
    (h : ∀ x, P.piece ((portEquiv f g).symm x) = P'.piece x) (hg : P.genus = P'.genus) :
    P.record.toCobordism.transport f g = P'.record.toCobordism := by
  classical
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
  · change P.piece _ = P.piece _ ↔ P'.piece x = P'.piece y
    rw [h, h]
  · change P.genus (P.piece _) = P'.genus (P'.piece x)
    rw [h, hg]
  · change P.record.toCobordism.closed = _
    rw [closed_toCobordism_record, closed_toCobordism_record, hg]
    congr 3
    funext i
    rw [← (portEquiv f g).symm.surjective.range_comp P.piece, ← funext h]
    rfl

/-- More holes filled by disks are as if they had never been cut. -/
theorem capOff_puncture_zero (P : Pieces O O' I) (c : Fin n → I) :
    (P.puncture c).record.toCobordism.capOff (fun _ => 0) = P.record.toCobordism := by
  have h := congrArg (DottedCobordism.weigh 0) (P.capOff_record_puncture c fun _ => 0)
  rw [DottedCobordism.weigh_capOff, DottedCobordism.weigh_zero, DottedCobordism.weigh_zero] at h
  have h0 : P.addDots c (fun _ => 0) = P := by simp [addDots]
  rw [h, h0]

/-- **A tube of `4Tu` between two of four holes**, the other two being filled by disks. -/
theorem tube_comp_puncture (P : Pieces O O' I) (c : Fin 4 → I) {a b : Fin 4} (hab : a ≠ b) :
    (Cobordism.tube O a b).comp (P.puncture c).record.toCobordism = P.join (c a) (c b) := by
  obtain ⟨e, rfl, rfl⟩ := Cobordism.exists_equiv_of_ne hab
  rw [Cobordism.tube_comp, transport_record (P.puncture c) ((P.puncture ![c (e (Sum.inl 0)),
    c (e (Sum.inl 1))]).puncture fun j => c (e (Sum.inr j))) _ _ (fun x => ?_) rfl,
    capOff_puncture_zero, join]
  rcases Cobordism.exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · rcases Cobordism.exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · rcases x with i | l | l <;> rfl
    · fin_cases j <;> rfl
  · rfl

/-- A tube between two pieces has no first end. -/
theorem join_comm (P : Pieces O O' I) (a b : I) : P.join a b = P.join b a := by
  have h := P.tube_comp_puncture ![a, b, a, b] (show (0 : Fin 4) ≠ 1 by decide)
  rw [Cobordism.tube_comm, tube_comp_puncture _ _ (by decide)] at h
  exact h.symm

/-- **The relation `4Tu` for tubes between the pieces of a surface.** -/
theorem homMk_join (P : Pieces O O' I) (a b c d : I) :
    Cob3l.homMk (P.join a b) + Cob3l.homMk (P.join c d) =
      Cob3l.homMk (P.join a c) + Cob3l.homMk (P.join b d) := by
  have h := Cob3l.homMk_fourTu (P.puncture ![a, b, c, d]).record.toCobordism
  rwa [tube_comp_puncture _ _ (by decide), tube_comp_puncture _ _ (by decide),
    tube_comp_puncture _ _ (by decide), tube_comp_puncture _ _ (by decide)] at h

/-- A tube between the pieces through two ports. -/
theorem join_piece (P : Pieces O O' I) (x y : Port O O') :
    P.join (P.piece x) (P.piece y) = P.record.toCobordism.attach x y := by
  classical
  refine congrArg Cobordism.neckOff ?_
  have key : ∀ z : Port (O.addLoops 2) O', (P.puncture ![P.piece x, P.piece y]).piece z =
      P.piece (Cobordism.portExt id ![x, y] z) := by
    intro z
    rcases Cobordism.exists_oldPort_or_newPort z with ⟨z, rfl⟩ | ⟨j, rfl⟩
    · rcases z with i | l | l <;> rfl
    · fin_cases j <;> rfl
  refine Cobordism.ext' (fun z w => ?_) (fun z => congrArg P.genus (key z)) ?_
  · change (P.puncture _).piece z = (P.puncture _).piece w ↔ P.piece _ = P.piece _
    rw [key, key]
  · change _ = P.record.toCobordism.closed
    rw [closed_toCobordism_record, closed_toCobordism_record]
    congr 3
    funext i
    simp only [Set.mem_range, key, eq_iff_iff, not_iff_not]
    exact ⟨fun ⟨z, hz⟩ => ⟨_, hz⟩, fun ⟨z, hz⟩ => ⟨Cobordism.oldPort 2 z, by
      rw [Cobordism.portExt_oldPort, id, hz]⟩⟩

end ComparisonTheorems.WehrliEmbedded.Pieces

end
