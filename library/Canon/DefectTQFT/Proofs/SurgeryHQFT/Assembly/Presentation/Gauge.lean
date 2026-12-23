/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Degree
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Labels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Binding

/-!
# The labels of a presentation as labels of an open book

The labels of a presentation and those read in its open book from the map have the same meridian
degrees and both return along the word, so they differ by one element for each component.  The
lower points of the holes of a component are one point of the manifold, different for different
components and from the base point, so a gauge at these points gives the labels of the
presentation.

## Main definitions

* `DefectTQFT.SurgeryHQFT.PathDegree.gauge`: a degree of paths changed at the points.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.crossRow_map`, `wordRow_map`: relabelled rows.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_gauge`: the gauge to the given labels.
-/

open scoped Manifold ContDiff
open Complex (I)
open Set Braid

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G]

/-- A degree of paths changed at the points by `l`. -/
def PathDegree.gauge {W : Type} [TopologicalSpace W] (ρ : PathDegree W G) (l : W → G) :
    PathDegree W G where
  deg {x y} p := (l x)⁻¹ * ρ.deg p * l y
  deg_congr h := by rw [ρ.deg_congr h]
  deg_trans p q := by rw [ρ.deg_trans]; group

theorem PathDegree.gauge_deg {W : Type} [TopologicalSpace W] (ρ : PathDegree W G) (l : W → G)
    {x y : W} (p : Path x y) : (ρ.gauge l).deg p = (l x)⁻¹ * ρ.deg p * l y :=
  rfl

namespace OpenBook

/-- **Relabelled rows cross alike**: if the labels are changed with the group elements so that
the degrees of the strands stay, so does the row above a crossing. -/
theorem crossRow_map {ι κ : Type} (d : ι → G) (d' : κ → G) (z : κ → G) (f : κ → ι)
    (h : ∀ c, z c * d (f c) * (z c)⁻¹ = d' c) :
    ∀ (i : ℕ) (e : Bool) (r : List (G × κ)),
      crossRow d i e (r.map fun p => (p.1 * z p.2, f p.2)) =
        (crossRow d' i e r).map fun p => (p.1 * z p.2, f p.2)
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, a :: b :: r => by
    have e : strandDegree d (a.1 * z a.2, f a.2) = strandDegree d' a := by
      simp only [strandDegree, ← h a.2]; group
    simp [crossRow, e, mul_assoc]
  | 0, false, a :: b :: r => by
    have e : strandDegree d (b.1 * z b.2, f b.2) = strandDegree d' b := by
      simp only [strandDegree, ← h b.2]; group
    simp [crossRow, e, mul_assoc]
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => by simp [crossRow, crossRow_map d d' z f h i e r]

/-- Relabelled rows rise alike along a word. -/
theorem wordRow_map {ι κ : Type} (d : ι → G) (d' : κ → G) (z : κ → G) (f : κ → ι)
    (h : ∀ c, z c * d (f c) * (z c)⁻¹ = d' c) {n : ℕ} :
    ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × κ)),
      wordRow d w (r.map fun p => (p.1 * z p.2, f p.2)) =
        (wordRow d' w r).map fun p => (p.1 * z p.2, f p.2)
  | [], _ => rfl
  | a :: w, r => by rw [wordRow, wordRow_map d d' z f h w r, crossRow_map d d' z f h, wordRow]

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M] {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t d o g)

/-- The lower point of the hole of a slot, in the page. -/
def holePoint (a : Fin n) : page n :=
  ⟨overSlot a (-1 / 20) (by norm_num), by
    simpa [overSlot] using slot_add_mem_page a (o := (-1 / 20 : ℝ) * I)
      (by rw [norm_mul, Complex.norm_real, Complex.norm_I]; norm_num)
      (by rw [norm_mul, Complex.norm_real, Complex.norm_I]; norm_num)⟩

theorem holePoint_notMem (a : Fin n) : holePoint a ∉ innerPage n := fun h => by
  have := h.2 a
  rw [show ((holePoint a : page n) : ℂ) = overSlot a (-1 / 20) (by norm_num) from rfl,
    norm_overSlot_sub a (by norm_num) (by norm_num)] at this
  exact lt_irrefl _ this

/-- Near a hole of the component `c`. -/
def IsAt (c : ReshetikhinTuraev.Component w) (p : page n) : Prop :=
  ∃ a : Fin n, ‖(p : ℂ) - a.val‖ ≤ 1 / 20 ∧ ReshetikhinTuraev.Component.mk w a = c

theorem isAt_pageMonodromy_iff (c : ReshetikhinTuraev.Component w) (p : page n) :
    IsAt c (pageMonodromy w p) ↔ IsAt c p := by
  have hnear : ∀ (k : Fin n) (o : ℂ), ‖o‖ ≤ 1 / 20 →
      turn w w.length ((k.val : ℂ) + o) = (strandPerm w k).val + o := fun k o ho =>
    turn_length_near w k (ho.trans (by norm_num))
  have hmk : ∀ k : Fin n, ReshetikhinTuraev.Component.mk w (strandPerm w k) =
      ReshetikhinTuraev.Component.mk w k := fun k =>
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  constructor
  · rintro ⟨a, ha, hc⟩
    obtain ⟨k, rfl⟩ := (strandPerm w).surjective a
    refine ⟨k, ?_, (hmk k).symm.trans hc⟩
    have e : (p : ℂ) = k.val + (((pageMonodromy w p : page n) : ℂ) - (strandPerm w k).val) := by
      refine turn_injective w w.length ?_
      rw [hnear k _ ha, add_sub_cancel]
      rfl
    rw [e, add_sub_cancel_left]
    exact ha
  · rintro ⟨k, hk, hc⟩
    refine ⟨strandPerm w k, ?_, (hmk k).trans hc⟩
    have e : ((pageMonodromy w p : page n) : ℂ) =
        (strandPerm w k).val + ((p : ℂ) - k.val) := by
      rw [← hnear k _ hk, add_sub_cancel]
      rfl
    rw [e, add_sub_cancel_left]
    exact hk

/-- The component is read off the point of the manifold. -/
theorem component_eq_of_quot_eq {a b : Fin n}
    (h : P.quot (holePoint a, ⟨0, le_rfl, zero_le_one⟩) =
      P.quot (holePoint b, ⟨0, le_rfl, zero_le_one⟩)) :
    ReshetikhinTuraev.Component.mk w a = ReshetikhinTuraev.Component.mk w b := by
  have hb := Model.eqvGen_boundary P.quot_eq_iff Model.isFixedIsotopy_snd (holePoint_notMem a)
    (holePoint b) _ _ h
  have step : ∀ {p q : page n}, Relation.EqvGen
      (fun p q => p ∉ innerPage n ∧ pageMonodromy w p = q) p q →
      ∀ c, IsAt c p ↔ IsAt c q := fun {p q} hpq => by
    induction hpq with
    | rel p q h => exact fun c => h.2 ▸ (isAt_pageMonodromy_iff c p).symm
    | refl p => exact fun c => Iff.rfl
    | symm p q _ ih => exact fun c => (ih c).symm
    | trans p q r _ _ ih ih' => exact fun c => (ih c).trans (ih' c)
  have hn : ∀ k : Fin n, ‖((holePoint k : page n) : ℂ) - k.val‖ ≤ 1 / 20 := fun k =>
    (norm_overSlot_sub k (by norm_num) (by norm_num)).le
  obtain ⟨b', hb', hc⟩ := (step hb _).1 ⟨a, hn a, rfl⟩
  rcases eq_or_ne b b' with rfl | hne
  · exact hc.symm
  · exfalso
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (b'.val : ℂ) (holePoint b : ℂ) (b.val : ℂ)
    have h₂ : (1 : ℝ) ≤ ‖(b'.val : ℂ) - b.val‖ :=
      one_le_norm_natCast_sub fun e => hne (Fin.ext e.symm)
    rw [norm_sub_rev (b'.val : ℂ) (holePoint b : ℂ)] at h₁
    linarith [hn b]

/-- The base point is at no hole. -/
theorem quot_holePoint_ne_base (a : Fin n) :
    P.quot (holePoint a, ⟨0, le_rfl, zero_le_one⟩) ≠ P.pageStart (basePt n) := fun h => by
  rw [P.pageStart_of_mem (p := basePt n) (neg_I_mem_page a)] at h
  have hin := ((eqvGen_glue_inner w ((P.quot_eq_iff _ _).1 h)).1).2 ?_
  · exact holePoint_notMem a hin
  refine ⟨?_, fun k => lt_of_lt_of_le (by simp [basePt]; norm_num) (Complex.abs_im_le_norm _)⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos a
  exact norm_add_nine_lt_of_safe (by simp [basePt]; linarith) (by simp [basePt]) (by simp [basePt])

/-- **A gauge gives the labels of the presentation.** -/
theorem exists_gauge (ht : wordRow d w (slotRow w t) = slotRow w t) (γ : ∀ z, Path x z)
    (hγ : γ x = Path.refl x) :
    ∃ l : M → G, P.legLabel ((mapDegree φ γ P.toMap).gauge l) = t ∧
      P.holeLabel ((mapDegree φ γ P.toMap).gauge l) = d := by
  classical
  set ρ := mapDegree φ γ P.toMap
  have hmeridian : ∀ a : Fin n,
      P.legLabel ρ a * P.circleDeg ρ a * (P.legLabel ρ a)⁻¹ =
        t a * d (ReshetikhinTuraev.Component.mk w a) * (t a)⁻¹ := fun a => by
    obtain ⟨p, hp, hdeg⟩ := P.exists_loop a
    have hx : P.toMap (P.pageStart (basePt n)) = x := by
      rw [P.pageStart_of_mem (p := basePt n) (neg_I_mem_page a)]
      refine Eq.trans ?_ p.source
      rw [hp]
      exact congrArg (fun z => P.toMap (P.quot (z, _))) (Subtype.ext (slotLoopAt_zero _ _).symm)
    refine Eq.trans ?_ hdeg
    refine Eq.trans ((deg_slotPath (ρ.comap P.pageStart) a).symm.trans
      (deg_slotPath_radius (ρ.comap P.pageStart) a)) ?_
    rw [PathDegree.comap_deg, ← mapDegree_of_loop φ γ hγ P.toMap hx]
    refine congrArg φ (congrArg FundamentalGroup.Concat.mk (Path.ext (funext fun s => ?_)))
    rw [hp]
    exact congrArg P.toMap (P.pageStart_of_mem
      (p := slotPath a (1 / 20) le_rfl (by norm_num) s)
      (slotLoopAt_mem_page a le_rfl (by norm_num) s.2))
  -- the quotient of the labels is constant on a component
  let z : Fin n → G := fun a => (P.legLabel ρ a)⁻¹ * t a
  have hz : ∀ a, z a * d (ReshetikhinTuraev.Component.mk w a) * (z a)⁻¹ = P.circleDeg ρ a :=
    fun a => by
      calc z a * d (ReshetikhinTuraev.Component.mk w a) * (z a)⁻¹ =
          (P.legLabel ρ a)⁻¹ * (t a * d (ReshetikhinTuraev.Component.mk w a) * (t a)⁻¹) *
            P.legLabel ρ a := by simp only [z]; group
        _ = _ := by rw [← hmeridian]; group
  have hperm : ∀ a, z (strandPerm w a) = z a := by
    have hrow := wordRow_legRow (ρ.comap P.pageStart) (P.circleDeg ρ) id w fun k => rfl
    have hrow' := wordRow_map d (P.circleDeg ρ) z (ReshetikhinTuraev.Component.mk w) hz w
      (legRow (ρ.comap P.pageStart) id)
    have e₀ : (legRow (ρ.comap P.pageStart) id).map
        (fun p => (p.1 * z p.2, ReshetikhinTuraev.Component.mk w p.2)) = slotRow w t := by
      rw [legRow, List.map_ofFn, slotRow]
      refine congrArg List.ofFn (funext fun a => Prod.ext ?_ rfl)
      show P.legLabel ρ a * z a = t a
      simp [z]
    rw [e₀, ht, hrow, legRow, List.map_ofFn] at hrow'
    intro a
    have e := congrArg Prod.fst (congrFun (List.ofFn_injective hrow') a)
    change t a = ((ρ.comap P.pageStart).comap (monodromyMap w)).deg (leg a) *
      z (strandPerm w a) at e
    rw [P.deg_leg_monodromy ρ a] at e
    show _ = (P.legLabel ρ a)⁻¹ * t a
    rw [e]
    exact (inv_mul_cancel_left _ _).symm
  have hcycle : ∀ a b, Equiv.Perm.SameCycle (strandPerm w) a b → z a = z b := fun a b h => by
    obtain ⟨i, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hperm, ← ih]
  let l : M → G := fun m =>
    if h : ∃ a : Fin n, P.quot (holePoint a, ⟨0, le_rfl, zero_le_one⟩) = m then z h.choose else 1
  have hend : ∀ a, l (P.pageStart (overSlot a (-1 / 20) (by norm_num))) = z a := fun a => by
    rw [P.pageStart_of_mem (p := overSlot a (-1 / 20) (by norm_num)) (holePoint a).2]
    have hex : ∃ b : Fin n, P.quot (holePoint b, ⟨0, le_rfl, zero_le_one⟩) =
        P.quot (holePoint a, ⟨0, le_rfl, zero_le_one⟩) := ⟨a, rfl⟩
    exact (dif_pos hex).trans
      (hcycle _ _ (Quotient.exact (P.component_eq_of_quot_eq hex.choose_spec)))
  have hbase : l (P.pageStart (basePt n)) = 1 :=
    dif_neg fun ⟨a, ha⟩ => P.quot_holePoint_ne_base a ha
  refine ⟨l, funext fun a => ?_, funext fun c => ?_⟩
  · show ((ρ.gauge l).comap P.pageStart).deg (leg a) = t a
    rw [PathDegree.comap_deg, PathDegree.gauge_deg, hbase, hend, inv_one, one_mul]
    exact mul_inv_cancel_left (P.legLabel ρ a) (t a)
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    show (ρ.gauge l).deg _ * (ρ.gauge l).deg _ = _
    rw [PathDegree.gauge_deg, PathDegree.gauge_deg, hend]
    show _ = d (ReshetikhinTuraev.Component.mk w a)
    have := hz a
    simp only [circleDeg, PathDegree.comap_deg] at this
    rw [show d (ReshetikhinTuraev.Component.mk w a) = (z a)⁻¹ *
      (z a * d (ReshetikhinTuraev.Component.mk w a) * (z a)⁻¹) * z a by group, this]
    group

end Presentation

end OpenBook

end DefectTQFT.SurgeryHQFT

end
