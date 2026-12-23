/-
Minimal seams under relabellings of the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedSurfaces
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# Minimal seams under relabellings

Relabellings of two codes carry seams that are vertical away from some corners and stay on local
strands at them to seams of the same kind between the copies.

## Main definitions and results

* `Canon.ClarkMorrisonWalker.IsLocalSeams`: the conditions on seams of a minimal surface;
* `Canon.ClarkMorrisonWalker.isLocalSeams_copy_iff`: they are kept by relabellings.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Relation Sum

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}

/-- Seams as in a minimal surface: vertical along `e` away from the corners, in both diagrams,
and at the corners on local strands. -/
def IsLocalSeams (e : Fin D.numCrossings → Fin D'.numCrossings) (K : Set (Fin D.numCrossings))
    (join : EndPoint D D' → EndPoint D D' → Prop)
    (mate : StateMark D B ⊕ StateMark D' C → StateMark D B ⊕ StateMark D' C) : Prop :=
  IsVerticalOn e Kᶜ mate ∧
    (∀ n : StateMark D' C, n.1.1 ∉ e '' K → ∃ m, mate (inr n) = inl m) ∧
    ∀ m, Sum.elim (fun n => n.1.1 ∈ K) (fun n => n.1.1 ∈ e '' K) m →
      EqvGen (LocalStep K (e '' K) join B C)
        (Sum.map (fun n => markSlot D B n true) (fun n => markSlot D' C n true) m)
        (Sum.map (fun n => markSlot D B n true) (fun n => markSlot D' C n true) (mate m))

theorem isMinimalSeamSurface_iff {e : Fin D.numCrossings → Fin D'.numCrossings}
    {K : Set (Fin D.numCrossings)} {join : EndPoint D D' → EndPoint D D' → Prop}
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' C)} :
    IsMinimalSeamSurface e K join B C f ↔
      ∃ mate, ∃ hm : IsSeamPairing (S := disorientedSmoothing D B)
          (T := disorientedSmoothing D' C) mate,
        IsLocalSeams e K join mate ∧ f = stateSurface hm join ∧ f.eulerChar = 0 :=
  exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, h₂, h₃⟩, h₄⟩, fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

variable {D₁ D₁' : LinkDiagram} (M : D.Relabelling D₁) (N : D'.Relabelling D₁')
  {B₁ : Finset (Fin D₁.numCrossings)} {C₁ : Finset (Fin D₁'.numCrossings)}
  (hB : ∀ c, M.crossing c ∈ B₁ ↔ c ∈ B) (hC : ∀ c, N.crossing c ∈ C₁ ↔ c ∈ C)

include hB in
/-- The partners of the copies of slots are the copies of the partners. -/
theorem smoothPartner_slotEquiv (x : Fin D.numCrossings × Fin 4) :
    D₁.smoothPartner B₁ (slotEquiv M x) = slotEquiv M (D.smoothPartner B x) := by
  simp [UnorientedDiagram.smoothPartner, slotEquiv, hB]

variable {K : Set (Fin D.numCrossings)} {K' : Set (Fin D'.numCrossings)}
  {K₁ : Set (Fin D₁.numCrossings)} {K₁' : Set (Fin D₁'.numCrossings)}
  {join : EndPoint D D' → EndPoint D D' → Prop} {join₁ : EndPoint D₁ D₁' → EndPoint D₁ D₁' → Prop}
  (hj : ∀ p q, join₁ (Sum.map (pointEquiv M) (pointEquiv N) p)
    (Sum.map (pointEquiv M) (pointEquiv N) q) ↔ join p q)
  (hK : ∀ c, M.crossing c ∈ K₁ ↔ c ∈ K) (hK' : ∀ c, N.crossing c ∈ K₁' ↔ c ∈ K')

include hj in
theorem forall_not_join_iff (p : EndPoint D D') :
    ((∀ q, ¬join₁ (Sum.map (pointEquiv M) (pointEquiv N) p) q) ↔ ∀ q, ¬join p q) ∧
      ((∀ q, ¬join₁ q (Sum.map (pointEquiv M) (pointEquiv N) p)) ↔ ∀ q, ¬join q p) := by
  refine ⟨⟨fun h q hq => h _ ((hj p q).2 hq), fun h q hq => ?_⟩,
    ⟨fun h q hq => h _ ((hj q p).2 hq), fun h q hq => ?_⟩⟩ <;>
    obtain ⟨q, rfl⟩ := ((pointEquiv M).sumCongr (pointEquiv N)).surjective q
  exacts [h q ((hj p q).1 hq), h q ((hj q p).1 hq)]

include hB hC hj hK hK' in
/-- The steps along the local strands of the copies are those of the originals. -/
theorem localStep_slotEquiv_iff
    (x y : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    LocalStep K₁ K₁' join₁ B₁ C₁ (Sum.map (slotEquiv M) (slotEquiv N) x)
        (Sum.map (slotEquiv M) (slotEquiv N) y) ↔ LocalStep K K' join B C x y := by
  rcases x with x | x <;> rcases y with y | y
  · exact and_congr (hK x.1) (or_congr (by
      rw [smoothPartner_slotEquiv M hB]; exact (slotEquiv M).injective.eq_iff)
      (and_congr (forall_not_join_iff M N hj (inl (inl x))).1 (by
        rw [show D₁.edge (slotEquiv M x) = slotEquiv M (D.edge x) from (M.edge_eq x).symm]
        exact (slotEquiv M).injective.eq_iff)))
  · exact and_congr (hK x.1) (hj (inl (inl x)) (inr (inl y)))
  · exact Iff.rfl
  · exact and_congr (hK' x.1) (or_congr (by
      rw [smoothPartner_slotEquiv N hC]; exact (slotEquiv N).injective.eq_iff)
      (and_congr (forall_not_join_iff M N hj (inr (inl x))).2 (by
        rw [show D₁'.edge (slotEquiv N x) = slotEquiv N (D'.edge x) from (N.edge_eq x).symm]
        exact (slotEquiv N).injective.eq_iff)))

include hB hC hj hK hK' in
/-- The local strands of the copies are those of the originals. -/
theorem eqvGen_localStep_slotEquiv_iff
    (x y : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :
    EqvGen (LocalStep K₁ K₁' join₁ B₁ C₁) (Sum.map (slotEquiv M) (slotEquiv N) x)
        (Sum.map (slotEquiv M) (slotEquiv N) y) ↔ EqvGen (LocalStep K K' join B C) x y := by
  let e := (slotEquiv M).sumCongr (slotEquiv N)
  constructor
  · intro h
    suffices H : ∀ u v, EqvGen (LocalStep K₁ K₁' join₁ B₁ C₁) u v →
        EqvGen (LocalStep K K' join B C) (e.symm u) (e.symm v) by
      have h' := H (e x) (e y) h
      rwa [e.symm_apply_apply, e.symm_apply_apply] at h'
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact .rel _ _ ((localStep_slotEquiv_iff M N hB hC hj hK hK' u v).1 huv)
    | refl u => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    induction h with
    | rel u v h => exact .rel _ _ ((localStep_slotEquiv_iff M N hB hC hj hK hK' u v).2 h)
    | refl u => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

variable {e : Fin D.numCrossings → Fin D'.numCrossings}
  {e₁ : Fin D₁.numCrossings → Fin D₁'.numCrossings}
  (he : ∀ c, e₁ (M.crossing c) = N.crossing (e c))

include hK he in
theorem mem_image_crossing_iff (c : Fin D'.numCrossings) :
    N.crossing c ∈ e₁ '' K₁ ↔ c ∈ e '' K := by
  constructor
  · rintro ⟨x, hx, hxc⟩
    obtain ⟨x, rfl⟩ := M.crossing.surjective x
    exact ⟨x, (hK x).1 hx, N.crossing.injective ((he x).symm.trans hxc)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨M.crossing x, (hK x).2 hx, he x⟩

variable {mate : StateMark D B ⊕ StateMark D' C → StateMark D B ⊕ StateMark D' C}
  {mate₁ : StateMark D₁ B₁ ⊕ StateMark D₁' C₁ → StateMark D₁ B₁ ⊕ StateMark D₁' C₁}
  (hm : ∀ m, mate₁ (Sum.map (copyMark M hB) (copyMark N hC) m) =
    Sum.map (copyMark M hB) (copyMark N hC) (mate m))

include hj hK he hm in
/-- **Relabellings keep the seams of minimal surfaces.** -/
theorem isLocalSeams_copy_iff : IsLocalSeams e₁ K₁ join₁ mate₁ ↔ IsLocalSeams e K join mate := by
  let g := (copyMark M hB).sumCongr (copyMark N hC)
  have hm' : ∀ m, mate₁ (g m) = g (mate m) := hm
  have hcond : ∀ m, Sum.elim (fun n => n.1.1 ∈ K₁) (fun n => n.1.1 ∈ e₁ '' K₁) (g m) ↔
      Sum.elim (fun n => n.1.1 ∈ K) (fun n => n.1.1 ∈ e '' K) m := by
    rintro (m | m)
    exacts [hK m.1.1, mem_image_crossing_iff M N hK he m.1.1]
  have hends : ∀ m, Sum.map (fun n => markSlot D₁ B₁ n true) (fun n => markSlot D₁' C₁ n true)
      (g m) = Sum.map (slotEquiv M) (slotEquiv N)
        (Sum.map (fun n => markSlot D B n true) (fun n => markSlot D' C n true) m) := by
    rintro (m | m)
    exacts [congrArg inl (markSlot_copyMark M hB m true),
      congrArg inr (markSlot_copyMark N hC m true)]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h m hm₀
      obtain ⟨n, hn, h₁, h₂⟩ := h (copyMark M hB m) (fun hx => hm₀ ((hK m.1.1).1 hx))
      obtain ⟨n, rfl⟩ := (copyMark N hC).surjective n
      refine ⟨n, g.injective ((hm' (inl m)).symm.trans hn), ?_, h₂⟩
      exact N.crossing.injective (h₁.trans (he m.1.1))
    · intro h m hm₀
      obtain ⟨m, rfl⟩ := (copyMark M hB).surjective m
      obtain ⟨n, hn, h₁, h₂⟩ := h m (fun hx => hm₀ ((hK m.1.1).2 hx))
      refine ⟨copyMark N hC n, (hm' (inl m)).trans (congrArg g hn), ?_, h₂⟩
      exact (congrArg N.crossing h₁).trans (he m.1.1).symm
  · constructor
    · intro h n hn
      obtain ⟨m, hmn⟩ := h (copyMark N hC n) (mt (mem_image_crossing_iff M N hK he _).1 hn)
      obtain ⟨m, rfl⟩ := (copyMark M hB).surjective m
      exact ⟨m, g.injective ((hm' (inr n)).symm.trans hmn)⟩
    · intro h n hn
      obtain ⟨n, rfl⟩ := (copyMark N hC).surjective n
      obtain ⟨m, hmn⟩ := h n (mt (mem_image_crossing_iff M N hK he _).2 hn)
      exact ⟨copyMark M hB m, (hm' (inr n)).trans (congrArg g hmn)⟩
  · refine g.surjective.forall.trans (forall_congr' fun m => imp_congr (hcond m) ?_)
    rw [hends, hm', hends]
    exact eqvGen_localStep_slotEquiv_iff M N hB hC hj hK (mem_image_crossing_iff M N hK he) _ _

end Canon.ClarkMorrisonWalker
