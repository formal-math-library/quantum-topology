/-
The smoothing of a placed curve.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Cells
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarMapId
import Canon.Lemmas.BarNatan.Underlying.Isotopy

/-!
# The smoothing of a placed curve

If smoothings are placed into the holes of a picture, the smoothing of the resulting curve is the
one that the wiring diagram gives, up to the names of its loops.

## Main result

* `RefinedNotions.ArcPicture.exists_iso_smoothing`: the renaming of the loops.
-/

open Set Metric Function FurtherNotions BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k} {S S' : Fin d → Set ℂ} {C : Fin d → Set (ℂ × ℝ)}
  (hP : P.IsPictureOf D) (hS : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S i))
  {hS' : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S' i)}

variable (P) in
/-- The point at a marked point of the picture or of a curve in a hole. -/
def seamPoint : ArcDiagram.SubstEnd (Fin d) ks k (fun _ => Fin 0) (fun _ i => i.elim0) → ℂ
  | Sum.inl x => P.point x
  | Sum.inr ⟨i, Sum.inl j⟩ => P.point (Sum.inr ⟨i, j⟩)
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- A point on each loop of a placed curve. -/
def loopPoint : D.SmoothingLoop (holeSmoothing hS) → ℂ
  | Sum.inl l => (hP.isConnected_strand (Sum.inr l)).nonempty.some
  | Sum.inr (Sum.inl ⟨i, K⟩) => P.hole i (expand (nonempty_of_mem_pieces K.2.1).some)
  | Sum.inr (Sum.inr γ) => P.seamPoint (Quotient.out γ.1)

section Surface

variable {hS} (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i))
  (X : ∀ i, Cobordism (holeSmoothing hS i) (holeSmoothing hS' i))
include hC

/-- The vertical line over a marked point lies on a cell. -/
theorem exists_seamPoint_mem_cell
    (z : ArcDiagram.SubstEnd (Fin d) ks k (fun _ => Fin 0) (fun _ i => i.elim0)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ a, (P.seamPoint z, t) ∈ cell hP hS hS' C a ∧
      D.seamVertex (holeSmoothing hS) (holeSmoothing hS') z = cellVertex D _ _ a := by
  rcases z with x | ⟨i, (j | y)⟩
  · exact ⟨Sum.inl (Sum.inl x), ⟨hP.point_mem_strand x, ht⟩, rfl⟩
  · exact ⟨Sum.inr ⟨i, Sum.inl j⟩, ⟨(markedPoint (ks i) j, t),
      subset_component (edge_subset _ (hS i) (hC i) _) ⟨rfl, ht⟩, P.place_markedPoint i j t⟩, rfl⟩
  · exact y.1.elim0

/-- The loops of the upper curve lie on the cells at their places. -/
theorem exists_upper_mem_cell (l : D.SmoothingLoop (holeSmoothing hS)) :
    ∃ a, (loopPoint hP hS l, 1) ∈ cell hP hS hS' C a ∧
      (D.mapGlue X).r (D.botLoop _ _ l) (cellVertex D _ _ a) := by
  rcases l with l | ⟨i, K⟩ | γ
  · exact ⟨Sum.inl (Sum.inr l), ⟨(hP.isConnected_strand (Sum.inr l)).nonempty.some_mem, by simp⟩,
      (D.mapGlue X).refl _⟩
  · exact ⟨Sum.inr ⟨i, Sum.inr (Sum.inl K)⟩, ⟨(_, 1), subset_component
      (edge_subset _ (hS i) (hC i) _) ⟨(nonempty_of_mem_pieces K.2.1).some_mem, rfl⟩, rfl⟩,
      .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, K, rfl, rfl⟩)⟩
  · obtain ⟨a, ha, h⟩ := exists_seamPoint_mem_cell hP hC (hS' := hS') (Quotient.out γ.1)
      (right_mem_Icc.2 zero_le_one)
    exact ⟨a, ha, h ▸ .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨γ, _, Quotient.out_eq _, rfl, rfl⟩)⟩

/-- The loops of the lower curve lie on the cells at their places. -/
theorem exists_lower_mem_cell (l : D.SmoothingLoop (holeSmoothing hS')) :
    ∃ a, (loopPoint hP hS' l, 0) ∈ cell hP hS hS' C a ∧
      (D.mapGlue X).r (D.topLoop _ _ l) (cellVertex D _ _ a) := by
  rcases l with l | ⟨i, K⟩ | γ
  · exact ⟨Sum.inl (Sum.inr l), ⟨(hP.isConnected_strand (Sum.inr l)).nonempty.some_mem, by simp⟩,
      (D.mapGlue X).symm (.rel _ _ (Or.inr <| Or.inr <| Or.inl ⟨l, rfl, rfl⟩))⟩
  · exact ⟨Sum.inr ⟨i, Sum.inr (Sum.inr K)⟩, ⟨(_, 0), subset_component
      (edge_subset _ (hS i) (hC i) _) ⟨(nonempty_of_mem_pieces K.2.1).some_mem, rfl⟩, rfl⟩,
      .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, K, rfl, rfl⟩)⟩
  · obtain ⟨a, ha, h⟩ := exists_seamPoint_mem_cell hP hC (hS := hS) (Quotient.out γ.1)
      (left_mem_Icc.2 zero_le_one)
    exact ⟨a, ha, h ▸ .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨γ, _, Quotient.out_eq _, rfl, rfl⟩)⟩

end Surface

variable (P) in
/-- The smoothing that a placed curve is. -/
abbrev curveSmoothing : Smoothing k := smoothing P.strictMono_arg (P.isSmoothing_curve hS)

variable (hD : D.IsDrawable)
include hP hD

/-- **The smoothing of a placed curve** is the one that the wiring diagram makes of the smoothings
in the holes, up to the names of the loops. -/
theorem exists_iso_smoothing :
    ∃ e : (P.curveSmoothing hS).Iso (D.smoothing (holeSmoothing hS)),
      ∀ l, loopPoint hP hS l ∈ (e.loop.symm l).1 := by
  have hT := P.isSmoothing_curve hS
  have hC := fun i => isCobordism_curtain (hS i)
  set X := fun i => Cobordism.id (holeSmoothing hS i)
  have hO := hD.smoothing_pair (holeSmoothing hS)
  have hcells := isCellUnion_surface hP hC (hS := hS) (hS' := hS)
  have hU := P.surface_curtain S
  -- the component through a cell
  have hcomp : ∀ {a z t}, (z, t) ∈ cell hP hS hS (fun i => curtain (S i)) a → z ∈ P.curve S ∧
      component (P.surface fun i => curtain (S i)) (cell hP hS hS (fun i => curtain (S i)) a) =
        connectedComponentIn (P.curve S) z ×ˢ Icc 0 1 := fun {a z t} h => by
    have h1 := hU.subset (hcells.cell_subset a h)
    have h2 := prod_mem_pieces_curtain (mem_image_of_mem (connectedComponentIn (P.curve S)) h1.1)
    rw [← hU] at h2
    exact ⟨h1.1, (eq_component (hcells.isConnected a) (hcells.cell_subset a) h2 h
      ⟨mem_connectedComponentIn h1.1, h1.2⟩).symm⟩
  have hrel : ∀ {a b z w s t}, (z, s) ∈ cell hP hS hS (fun i => curtain (S i)) a →
      (w, t) ∈ cell hP hS hS (fun i => curtain (S i)) b →
      (connectedComponentIn (P.curve S) z = connectedComponentIn (P.curve S) w ↔
        (D.mapGlue X).r (cellVertex D _ _ a) (cellVertex D _ _ b)) := fun {a b z w s t} hz hw => by
    have hne : (connectedComponentIn (P.curve S) z ×ˢ Icc 0 1 : Set (ℂ × ℝ)).Nonempty :=
      ⟨(z, 0), mem_connectedComponentIn (hcomp hz).1, by simp⟩
    rw [← component_cell_eq_iff hP hC (fun i => isUnderlying_curtain) hD, (hcomp hz).2,
      (hcomp hw).2, prod_eq_prod_iff_of_nonempty hne, and_iff_left rfl]
  have hq : ∀ q, (p q, (1 : ℝ)) ∈ cell hP hS hS (fun i => curtain (S i))
      (Sum.inl (Sum.inl (Sum.inl q))) := fun q => ⟨hP.point_mem_strand (Sum.inl q), by simp⟩
  choose a ha hla using exists_upper_mem_cell hP hC X
  have hport : ∀ {x y}, (D.mapGlue X).r (D.outPort _ _ x) (D.outPort _ _ y) →
      Cobordism.idLabel (D.smoothing (holeSmoothing hS)) x = Cobordism.idLabel _ y :=
    fun h => ArcDiagram.idLabel_eq_of_mapGlue_id D hO h
  let f : (D.smoothing (holeSmoothing hS)).Loop → (P.curveSmoothing hS).Loop := fun l =>
    ⟨connectedComponentIn (P.curve S) (loopPoint hP hS l), ⟨_, (hcomp (ha l)).1, rfl⟩,
      disjoint_left.2 fun w hw hw1 => by
        obtain ⟨q, rfl⟩ := hT.2.2.2.2.subset ⟨connectedComponentIn_subset _ _ hw, hw1⟩
        have h := (hrel (ha l) (hq q)).1 (connectedComponentIn_eq hw)
        exact Sum.inr_ne_inl (hport ((D.mapGlue X).trans (hla l) h))⟩
  have hf : Bijective f := by
    constructor
    · intro l l' h
      have h1 := (hrel (ha l) (ha l')).1 (congrArg Subtype.val h)
      exact Sum.inl_injective (Sum.inr_injective (hport
        ((D.mapGlue X).trans (hla l) ((D.mapGlue X).trans h1 ((D.mapGlue X).symm (hla l'))))))
    · rintro ⟨_, ⟨z, hz, rfl⟩, hd⟩
      have hz1 : (z, (1 : ℝ)) ∈ P.surface fun i => curtain (S i) := hU.symm.subset ⟨hz, by simp⟩
      rcases hcells.eq_union.subset hz1 with h | h
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort X (cellVertex D _ _ b)
        have key : ∀ l, (D.mapGlue X).r (cellVertex D _ _ b) (D.botLoop _ _ l) →
            ∃ l, f l = ⟨_, ⟨z, hz, rfl⟩, hd⟩ := fun l h =>
          ⟨l, Subtype.ext ((hrel hb (ha l)).2 ((D.mapGlue X).trans h (hla l))).symm⟩
        rcases x with q | l | l
        · refine absurd ?_ (disjoint_left.1 hd · (hT.2.2.2.2.symm.subset (mem_range_self q)).2)
          rw [(hrel hb (hq q)).2 hx]
          exact mem_connectedComponentIn (mem_of_isSmoothing hT q).1
        · exact key l hx
        · exact key l ((D.mapGlue X).trans hx
            ((D.mapGlue X).symm (ArcDiagram.mapGlue_id_botLoop_topLoop D l)))
      · obtain ⟨i, q, ⟨Q, hQ, hq⟩, h⟩ := mem_iUnion.1 h
        exact absurd (congrArg Prod.snd h) (hQ.2 hq).2.2.ne
  refine ⟨⟨fun q => ?_, (Equiv.ofBijective f hf).symm⟩,
    fun l => mem_connectedComponentIn (hcomp (ha l)).1⟩
  have h := (hrel (hq q) (hq ((D.smoothing (holeSmoothing hS)).pair q))).2
    ((D.map X).rel_pair q)
  refine (((mem_component_iff (injective_of_strictMono_arg P.strictMono_arg) hT).1 ?_).resolve_left
    ((D.smoothing (holeSmoothing hS)).pair_ne q)).symm
  rw [h]
  exact mem_connectedComponentIn (mem_of_isSmoothing hT _).1

end RefinedNotions.ArcPicture

end
