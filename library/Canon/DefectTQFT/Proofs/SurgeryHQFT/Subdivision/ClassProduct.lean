/-
The product over the classes of edges along an exchange.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Replacement
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Side
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveBall

/-!
# Classes of edges along an exchange

Of the middles of the edges of a side of an exchange those in the inner part are the edges that
contain all the places that the side does not miss; the others are also middles of edges of the
other side, with the same degrees.

## Main results

* `DefectTQFT.TetraSystem.IsSide.classProduct_mul`: the products of the two sides.
-/

open Function Set CategoryTheory MonoidalCategory

universe w w' v u

noncomputable section

namespace DefectTQFT

open TetraSystem SurgeryHQFT
open ModelBall (point)

namespace TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} {Z : Type} {G : Type w'} [Group G]

namespace IsSide

variable {ρ : PathDegree W G} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z} {F : Z → W} {inner : Set Z}
  {g : Fin 5 → Fin 5 → G} {T T' : TetraSystem W B} {P : Finset (Fin 5)}
  {cells : Fin 5 → Fin T.card} {cells' : Fin 5 → Fin T'.card} {k : Type w} [CommMonoid k]
  (d : G → k) (h : IsSide ρ c F inner g T P cells)

include h in
/-- The middles of edges over the inner part. -/
theorem inner_centre {p : Fin 5} (hp : p ∈ P) {a b : Fin 5} (ha : a ≠ p) (hb : b ≠ p)
    (hab : a ≠ b) :
    T.edgeCentre (cells p) (place p a) (place p b) ∈ F '' inner ↔ Pᶜ ⊆ {a, b} := by
  rw [← h.middle_iff p hp a b ha hb hab, edgeCentre, h.cell_eq p hp]
  exact ⟨fun ⟨x, hx, e⟩ => h.injective_inner x _ hx e ▸ hx, fun hx => ⟨_, hx, rfl⟩⟩

include h in
open scoped Classical in
/-- **The part of the product over the interior.** -/
theorem prod_inner (hglue : T.IsGlued) :
    ∏ x ∈ T.edgeCentres.filter (fun x => x ∈ F '' inner), ρ.centreValue T d x =
      ∏ x ∈ edgesOn Pᶜ, d (g x.1 x.2) := by
  have hedge : ∀ x ∈ edgesOn Pᶜ, x.1 < x.2 ∧ Pᶜ ⊆ {x.1, x.2} := fun x hx => by
    simpa [edgesOn] using hx
  have hch : ∀ x ∈ edgesOn Pᶜ, ∃ p ∈ P, x.1 ≠ p ∧ x.2 ≠ p := fun x hx => by
    by_contra hn
    have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {x.1, x.2} := fun p _ => by
      by_cases hp : p ∈ P
      · by_contra hp'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp'
        exact hn ⟨p, hp, Ne.symm hp'.1, Ne.symm hp'.2⟩
      · exact (hedge x hx).2 (Finset.mem_compl.2 hp)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    simp at this
  choose ch hch using hch
  symm
  refine Finset.prod_bij
    (fun x hx => T.edgeCentre (cells (ch x hx)) (place (ch x hx) x.1) (place (ch x hx) x.2))
    (fun x hx => ?_) (fun x hx x' hx' e => ?_) (fun z hz => ?_) fun x hx => ?_
  · obtain ⟨hp, h1, h2⟩ := hch x hx
    obtain ⟨hlt, hsub⟩ := hedge x hx
    exact Finset.mem_filter.2 ⟨T.mem_edgeCentres.2 ⟨_, _, _, place_lt_place h1 h2 hlt, rfl⟩,
      (h.inner_centre hp h1 h2 hlt.ne).2 hsub⟩
  · obtain ⟨hp, h1, h2⟩ := hch x hx
    obtain ⟨hp', h1', h2'⟩ := hch x' hx'
    simp only [edgeCentre, h.cell_eq _ hp, h.cell_eq _ hp'] at e
    have hpt := h.point_eq _ hp _ hp' _ _ (h.injective_inner _ _
      ((h.middle_iff _ hp _ _ h1 h2 (hedge x hx).1.ne).2 (hedge x hx).2) e)
    rw [ModelBall.point_edgeMiddle h1 h2, ModelBall.point_edgeMiddle h1' h2'] at hpt
    obtain ⟨e₁, e₂⟩ := edgeMiddle_injective (hedge x hx).1 (hedge x' hx').1 hpt
    exact Prod.ext e₁ e₂
  · obtain ⟨hz, w, hw, rfl⟩ := Finset.mem_filter.1 hz
    obtain ⟨t, a, b, hab, e⟩ := T.mem_edgeCentres.1 hz
    have ht : t ∈ cells '' ↑P := by_contra fun ht => h.off_inner w hw t ht _ e
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨A, hA, rfl⟩ : ∃ A, A ≠ p ∧ place p A = a :=
      ⟨_, Fin.succAbove_ne p a, place_succAbove p a⟩
    obtain ⟨B', hB', rfl⟩ : ∃ B', B' ≠ p ∧ place p B' = b :=
      ⟨_, Fin.succAbove_ne p b, place_succAbove p b⟩
    have hAB : A < B' := by
      have := Fin.strictMono_succAbove p hab
      rwa [succAbove_place hA, succAbove_place hB'] at this
    have hx : (A, B') ∈ edgesOn Pᶜ := by
      simp only [edgesOn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hAB, (h.inner_centre hp hA hB' hAB.ne).1 ⟨w, hw, e.symm⟩⟩
    obtain ⟨hp', h1, h2⟩ := hch _ hx
    refine ⟨_, hx, ?_⟩
    rw [← e, edgeCentre, edgeCentre, h.cell_eq _ hp', h.cell_eq _ hp, h.coord_eq _ _ _ _ ?_]
    rw [ModelBall.point_edgeMiddle h1 h2, ModelBall.point_edgeMiddle hA hB']
  · obtain ⟨hp, h1, h2⟩ := hch x hx
    rw [ρ.centreValue_eq d hglue (place_lt_place h1 h2 (hedge x hx).1), h.deg_eq _ hp _ _ h1 h2]

variable (h' : IsSide ρ c F inner g T' Pᶜ cells')
  (hout : ∀ t, t ∉ cells '' ↑P → ∃ t', T'.cell t' = T.cell t)

include h h' hout in
open scoped Classical in
/-- The middles of edges off the inner part are those of the other side, with the same values. -/
theorem centre_off_inner (hglue : T.IsGlued) (hglue' : T'.IsGlued) {x : W}
    (hx : x ∈ T.edgeCentres.filter (fun x => x ∉ F '' inner)) :
    x ∈ T'.edgeCentres ∧ ρ.centreValue T' d x = ρ.centreValue T d x := by
  obtain ⟨hx, hni⟩ := Finset.mem_filter.1 hx
  obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hx
  suffices ∃ t' a' b', a' < b' ∧ T'.edgeCentre t' a' b' = T.edgeCentre t a b ∧
      ρ.deg (T'.edge t' a' b') = ρ.deg (T.edge t a b) by
    obtain ⟨t', a', b', hab', he, hd⟩ := this
    refine ⟨T'.mem_edgeCentres.2 ⟨t', a', b', hab', he⟩, ?_⟩
    rw [← he, ρ.centreValue_eq d hglue' hab', he, ρ.centreValue_eq d hglue hab, hd]
  by_cases ht : t ∈ cells '' ↑P
  · obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨A, hA, rfl⟩ : ∃ A, A ≠ p ∧ place p A = a :=
      ⟨_, Fin.succAbove_ne p a, place_succAbove p a⟩
    obtain ⟨B', hB', rfl⟩ : ∃ B', B' ≠ p ∧ place p B' = b :=
      ⟨_, Fin.succAbove_ne p b, place_succAbove p b⟩
    have hAB : A < B' := by
      have := Fin.strictMono_succAbove p hab
      rwa [succAbove_place hA, succAbove_place hB'] at this
    obtain ⟨l, hl, hln⟩ := Finset.not_subset.1 fun hs =>
      hni ((h.inner_centre hp hA hB' hAB.ne).2 hs)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hln
    refine ⟨cells' l, place l A, place l B', place_lt_place (Ne.symm hln.1) (Ne.symm hln.2) hAB,
      ?_, ?_⟩
    · rw [edgeCentre, edgeCentre, h'.cell_eq l hl, h.cell_eq p hp, h.coord_eq _ _ _ _ ?_]
      rw [ModelBall.point_edgeMiddle (Ne.symm hln.1) (Ne.symm hln.2),
        ModelBall.point_edgeMiddle hA hB']
    · rw [h.deg_eq p hp A B' hA hB', h'.deg_eq l hl A B' (Ne.symm hln.1) (Ne.symm hln.2)]
  · obtain ⟨t', ht'⟩ := hout t ht
    exact ⟨t', a, b, hab, by rw [edgeCentre, edgeCentre, ht'],
      ρ.deg_eq_of_apply_eq _ _ fun s => by rw [edge_apply, edge_apply, ht']⟩

include h h' hout in
/-- **The products of the two sides.** -/
theorem classProduct_mul (hout' : ∀ t', t' ∉ cells' '' ↑Pᶜ → ∃ t, T.cell t = T'.cell t')
    (hglue : T.IsGlued) (hglue' : T'.IsGlued) :
    ρ.classProduct T' d * ∏ x ∈ edgesOn Pᶜ, d (g x.1 x.2) =
      ρ.classProduct T d * ∏ x ∈ edgesOn P, d (g x.1 x.2) := by
  classical
  have h₂ : IsSide ρ c F inner g T Pᶜᶜ cells := by rwa [compl_compl]
  have hT := h.prod_inner d hglue
  have hT' := h'.prod_inner d hglue'
  rw [compl_compl] at hT'
  simp only [PathDegree.classProduct]
  rw [← Finset.prod_filter_mul_prod_filter_not T.edgeCentres (fun x => x ∈ F '' inner),
    ← Finset.prod_filter_mul_prod_filter_not T'.edgeCentres (fun x => x ∈ F '' inner), hT, hT']
  have hsame : T.edgeCentres.filter (fun x => x ∉ F '' inner) =
      T'.edgeCentres.filter (fun x => x ∉ F '' inner) := by
    ext x
    constructor <;> intro hx
    · exact Finset.mem_filter.2 ⟨(h.centre_off_inner d h' hout hglue hglue' hx).1,
        (Finset.mem_filter.1 hx).2⟩
    · exact Finset.mem_filter.2 ⟨(h'.centre_off_inner d h₂ hout' hglue' hglue hx).1,
        (Finset.mem_filter.1 hx).2⟩
  rw [← hsame, Finset.prod_congr rfl fun x hx => (h.centre_off_inner d h' hout hglue hglue' hx).2]
  ac_rfl

end IsSide

end TetraSystem

namespace ModelBall

/-- The middles of edges in the open ball are those on all places that the side does not miss. -/
theorem FiveCoordinates.middle_mem_interior_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {ι : Type} {n : ℕ} {M : ModelBall C ι n}
    {miss : ∀ i, Fin (M.system i).card ↪ Fin 5} (hF : M.FiveCoordinates miss) {i : ι}
    {P : Finset (Fin 5)} (hP : range (miss i) = (P : Set (Fin 5))) (t : Fin (M.system i).card)
    {a b : Fin 5} (ha : a ≠ miss i t) (hb : b ≠ miss i t) (hab : a ≠ b) :
    ((M.system i).cell t (edgeMiddle (place (miss i t) a) (place (miss i t) b)) : ℝ × ℝ × ℝ) ∈
        interior M.space ↔ Pᶜ ⊆ {a, b} := by
  constructor
  · intro hx l hl
    by_contra hn
    refine (show _ ∉ frontier M.space from fun hf => hf.2 hx)
      ((hF.mem_frontier_iff i t _).2 ⟨l, ?_, ?_⟩)
    · rw [hP]
      simpa using hl
    · rw [point_edgeMiddle ha hb, edgeMiddle_apply hab, if_neg (by simpa using hn)]
  · intro hsub
    rw [← self_sdiff_frontier]
    refine ⟨Subtype.prop _, fun hf => ?_⟩
    obtain ⟨l, hl, hl0⟩ := (hF.mem_frontier_iff i t _).1 hf
    rw [hP] at hl
    have := hsub (Finset.mem_compl.2 hl)
    rw [point_edgeMiddle ha hb, edgeMiddle_apply hab, if_pos (by simpa using this)] at hl0
    norm_num at hl0

end ModelBall

end DefectTQFT

end
