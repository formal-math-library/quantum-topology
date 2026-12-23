/-
The signs of the faces of framed bordisms of dimension three.
-/
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.SliceSign

/-!
# The signs of the faces of framed bordisms of dimension three

A framed bordism with a single interval in the first direction is empty or meets all its faces.  So
a bordism has no points over the ends of the first direction as soon as a face that keeps these ends
has none, and both have the same sign, set to `1` for bordisms with points over the ends.

## Main definitions

* `HigherBord.StableStrTuple.arrowSign`: the sign of a 1-morphism in a bordism.

## Main results

* `HigherBord.StableStrTuple.graph_reindex_eq_empty_iff`,
  `HigherBord.StableStrTuple.emptyEnds_reindex_iff`
* `HigherBord.StableStrTuple.sign_reindex`, `HigherBord.StableStrTuple.sign_spatial`
-/

open Set Bundle

noncomputable section

namespace HigherBord.StableStrTuple

variable {m l l' : ℕ} {k k' : Fin 3 → ℕ} {β : Fin m}
  (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
    3 3 m k l)

/-- With a single interval in the first direction an entry with an empty face is empty. -/
theorem graph_reindex_eq_empty_iff (hk : k 0 = 0)
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    (p.reindex g).1.2 β = ∅ ↔ p.1.2 β = ∅ := by
  refine ⟨fun h => ?_, fun h => eq_empty_of_subset_empty (inter_subset_left.trans h.le)⟩
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hσ⟩ := hr β
  have hl : Fin.last (k 0) = 0 := Fin.ext hk
  rw [← hσ, ← image_eq_empty, σ.image_graphInf, image_eq_empty]
  refine (σ.toPBordSimplex.eq_empty_or_image_upperCoords_eq 0 (fun x hx => ⟨0, ?_⟩)
    fun x _ i hi => absurd hi (Fin.not_lt_zero i)).resolve_right fun hM => ?_
  · have hb := σ.subset_box x hx 0
    rw [hl] at hb
    exact ⟨hb.1.le, hb.2.le⟩
  · let q : ExtSimplex l := ExtSimplex.vertex 0
    choose t ht using fun i => exists_between (((p.1.1 i).reindex (g i)).lt 0 q)
    have hb : ((t, q) : (Fin 3 → ℝ) × ExtSimplex l) ∈
        boxFamily fun i => (p.1.1 i).reindex (g i) := fun i =>
      ⟨(ht i).1, (ht i).2.trans_le (((p.1.1 i).reindex (g i)).b_mono _ _ (Fin.zero_le _) q)⟩
    have hb' : ((t, q) : (Fin 3 → ℝ) × ExtSimplex l) ∈ boxFamily σ.I := fun i =>
      hI ▸ ⟨((p.1.1 i).a_mono _ _ (Fin.zero_le _) q).trans_lt (hb i).1,
        (hb i).2.trans_le ((p.1.1 i).b_mono _ _ (Fin.le_last _) q)⟩
    obtain ⟨x, hx, hxt⟩ := hM.superset ⟨_, hb', rfl⟩
    have hxt := Prod.ext_iff.1 hxt
    have hx2 : x.2 = (t, q) :=
      Prod.ext (funext fun i => congrFun hxt.1 ⟨i, Fin.zero_le i⟩) hxt.2
    obtain ⟨w, hw, hwx⟩ := σ.image_graphInf.superset (mem_image_of_mem _ hx)
    have hwt : w.1.1.2 = (t, q) := (congrArg Prod.snd hwx).trans hx2
    exact h.subset ⟨hσ ▸ hw, (congrArg (· ∈ boxFamily _) hwt).mpr hb⟩

/-- The ends of a face that keeps those of the first direction are empty exactly when those of the
bordism are. -/
theorem emptyEnds_reindex_iff {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (h0 : g 0 0 = 0 ∧ g 0 (Fin.last _) = Fin.last _) :
    (p.reindex g).EmptyEnds β ↔ p.EmptyEnds β := by
  let e (k : Fin 3 → ℕ) (j : Fin 2) (i : Fin 3) :
      Fin ((Fin.cons 0 fun i => k i.succ : Fin 3 → ℕ) i + 1) →o Fin (k i + 1) :=
    Fin.cases (OrderHom.const _ (![0, Fin.last _] j)) (fun i => OrderHom.id) i
  have he (k) : ∀ j i, i ≠ 0 → e k j i 0 = 0 ∧ e k j i (Fin.last _) = Fin.last _ :=
    fun j => Fin.cases (fun h => absurd rfl h) fun i _ => ⟨rfl, rfl⟩
  rw [emptyEnds_iff (g := e k') (fun _ _ => rfl) (he k'),
    emptyEnds_iff (g := e k) (fun _ _ => rfl) (he k)]
  let u : ∀ i : Fin 3, Fin ((Fin.cons 0 fun i => k' i.succ : Fin 3 → ℕ) i + 1) →o
      Fin ((Fin.cons 0 fun i => k i.succ : Fin 3 → ℕ) i + 1) :=
    Fin.cases OrderHom.id fun i => g i.succ
  refine forall_congr' fun j => ?_
  rw [← (p.reindex (e k j)).graph_reindex_eq_empty_iff rfl u, reindex_comp, reindex_comp]
  refine iff_of_eq (congrArg (fun f => (p.reindex f).1.2 β = ∅) (funext fun i => ?_))
  refine Fin.cases ?_ (fun i => rfl) i
  refine OrderHom.ext _ _ (funext fun y => ?_)
  fin_cases j
  exacts [h0.1, h0.2]

/-- A member of a family has no points over the ends exactly when the family has none. -/
theorem emptyEnds_spatial_iff' (v : Fin (l' + 1) → Fin (l + 1)) :
    (p.spatial v).EmptyEnds β ↔ p.EmptyEnds β := by
  let u : Fin (0 + 1) → Fin (l' + 1) := fun _ => 0
  rw [← emptyEnds_spatial_iff u, ← spatial_comp, emptyEnds_spatial_iff]

/-- An entry with points over the ends of the first direction has the sign `1`. -/
theorem sign_eq_one (h : ¬ p.EmptyEnds β) : p.sign β = 1 :=
  dif_neg fun ⟨_, hs⟩ => h hs.1

/-- The faces that keep the ends of the first direction have the same sign. -/
theorem sign_reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (h0 : g 0 0 = 0 ∧ g 0 (Fin.last _) = Fin.last _) : (p.reindex g).sign β = p.sign β := by
  by_cases h : p.EmptyEnds β
  · exact (h.hasSign_sign.reindex h0).sign_eq
  · rw [sign_eq_one _ h, sign_eq_one _ (mt (p.emptyEnds_reindex_iff h0).1 h)]

/-- The members of a family have the same sign. -/
theorem sign_spatial (v : Fin (l' + 1) → Fin (l + 1)) : (p.spatial v).sign β = p.sign β := by
  by_cases h : p.EmptyEnds β
  · exact (h.hasSign_sign.spatial v).sign_eq
  · rw [sign_eq_one _ h, sign_eq_one _ (mt (p.emptyEnds_spatial_iff' v).1 h)]

/-- An empty entry has the sign `1`. -/
theorem sign_of_eq_empty (h : p.1.2 β = ∅) : p.sign β = 1 := by
  refine HasSign.sign_eq ⟨fun w hw => absurd (h ▸ hw) (notMem_empty w), fun q j t ht => ?_⟩
  refine ⟨0, .const _ 0, 0, 0, .const _ (Skein.FrameSign.flagFrame 0 0), fun z => z.1.elim0,
    fun y => ?_, fun z => z.1.elim0, fun z => z.1.elim0, rfl⟩
  simp [h]

/-- The sign of the 1-morphism that `α` selects in the first direction. -/
def arrowSign (α : Fin (1 + 1) →o Fin (k 0 + 1)) (β : Fin m) : ℤˣ :=
  (p.reindex (k' := Fin.cons 1 fun i => k i.succ)
    (Fin.cases α fun _ => OrderHom.id)).sign β

/-- The 1-morphisms in a face are 1-morphisms in the bordism. -/
theorem arrowSign_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (α : Fin (1 + 1) →o Fin (k' 0 + 1)) :
    (p.reindex g).arrowSign α β = p.arrowSign ((g 0).comp α) β := by
  let u : ∀ i : Fin 3, Fin ((Fin.cons 1 fun i => k' i.succ : Fin 3 → ℕ) i + 1) →o
      Fin ((Fin.cons 1 fun i => k i.succ : Fin 3 → ℕ) i + 1) :=
    Fin.cases OrderHom.id fun i => g i.succ
  unfold arrowSign
  rw [← sign_reindex _ (g := u) ⟨rfl, rfl⟩, reindex_comp, reindex_comp]
  refine congrArg (fun f => (p.reindex f).sign β) (funext fun i => ?_)
  refine Fin.cases rfl (fun i => rfl) i

/-- The 1-morphisms in the members of a family have the same signs. -/
theorem arrowSign_spatial (v : Fin (l' + 1) → Fin (l + 1))
    (α : Fin (1 + 1) →o Fin (k 0 + 1)) : (p.spatial v).arrowSign α β = p.arrowSign α β := by
  unfold arrowSign
  rw [← spatial_reindex, sign_spatial]

end HigherBord.StableStrTuple

end
