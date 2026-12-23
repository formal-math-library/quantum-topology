/-
Embeddings near a puncture, seen in the punctured surface.
-/
import Canon.Lemmas.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.SurfaceFactor

/-!
# Lifting to a punctured surface

Let `j` embed a surface `S'` onto the complement of the centre of a chart `e` of `S`.

* `Surface.isProperAtEnd_of_comp_eq`: an embedding `c` of the plane in `S'` over the collar
  `punctureMap` in the chart is proper at the end `x = +∞`.
* `Surface.exists_continuous_lift`: continuous families of embeddings that miss the centre lift
  to continuous families of embeddings in `S'`.
* `Mfld2Op.eq_of_comp_singleHom`: composing with `j` is injective on morphisms into `S'`.
-/

universe u

open CategoryTheory
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- The first coordinate of a value of the collar of the puncture is negative. -/
theorem toPlane_punctureMap_zero_neg (q : Surface.plane.{u} false) :
    ModelDisk.toPlane ((Surface.forget false).map punctureMap.{u} q) 0 < 0 :=
  (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (toPlane_punctureMap q)).trans_lt
    (neg_neg_of_pos (Real.exp_pos _))

/-- The values of the collar of the puncture as a continuous map. -/
theorem toPlane_toContinuousMap_punctureMap (q : Surface.plane.{u} false) :
    ModelDisk.toPlane (Hom.toContinuousMap punctureMap.{u} q) =
      !₂[-Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)),
        Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)) *
          Real.arctan (ModelDisk.toPlane q 1)] :=
  rfl

/-- The collar of the puncture misses the origin. -/
theorem punctureMap_ne_zero (q : Surface.plane.{u} false) :
    (Surface.forget false).map punctureMap.{u} q ≠ ModelDisk.ofPlane 0 := fun h => by
  have h' := toPlane_punctureMap_zero_neg q
  rw [h, ModelDisk.toPlane_ofPlane] at h'
  exact lt_irrefl _ h'

/-- The origin and the image of a half-plane under the collar of the puncture form a compact
set. -/
theorem isCompact_insert_image_punctureMap (t : ℝ) :
    IsCompact (insert (ModelDisk.ofPlane.{u} 0) (Hom.toContinuousMap punctureMap.{u} ''
      {q | t ≤ ModelDisk.toPlane q 0})) := by
  set f := ⇑(Hom.toContinuousMap punctureMap.{u}) with hf
  have hfc : Continuous f := (Hom.toContinuousMap punctureMap).continuous
  have hcoord : ∀ i : Fin 2,
      Continuous fun p : Surface.plane.{u} false => ModelDisk.toPlane p i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp ModelDisk.continuous_toPlane)
  have hball : ∀ R : ℝ, IsCompact (ModelDisk.ofPlane.{u} ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := fun R =>
    (isCompact_closedBall _ _).image ModelDisk.continuous_ofPlane
  have hmem : ∀ (p : Surface.plane.{u} false) (R : ℝ), 0 ≤ R →
      ModelDisk.toPlane p 0 ^ 2 + ModelDisk.toPlane p 1 ^ 2 ≤ R ^ 2 →
        p ∈ ModelDisk.ofPlane.{u} '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
    intro p R hR h
    refine ⟨ModelDisk.toPlane p, mem_closedBall_zero_iff.2 ?_, ModelDisk.ofPlane_toPlane p⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero hR ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    exact h
  have hbound : ∀ q : Surface.plane.{u} false, t ≤ ModelDisk.toPlane q 0 →
      -Real.exp (-t) ≤ ModelDisk.toPlane (f q) 0 ∧ ModelDisk.toPlane (f q) 0 ≤ 0 ∧
        |ModelDisk.toPlane (f q) 1| ≤ -(2 * ModelDisk.toPlane (f q) 0) := by
    intro q hq
    rw [hf, toPlane_toContinuousMap_punctureMap]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set E := Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)) with hE
    have h1 : 0 < E := Real.exp_pos _
    have h2 : E ≤ Real.exp (-t) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (ModelDisk.toPlane q 1)])
    have h3 : |Real.arctan (ModelDisk.toPlane q 1)| ≤ 2 := by
      have ha := Real.arctan_lt_pi_div_two (ModelDisk.toPlane q 1)
      have hb := Real.neg_pi_div_two_lt_arctan (ModelDisk.toPlane q 1)
      exact abs_le.2 ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_le_four]⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_mul, abs_of_pos h1]
    nlinarith
  set K := insert (ModelDisk.ofPlane.{u} 0) (f '' {q | t ≤ ModelDisk.toPlane q 0}) with hK
  have hsub : K ⊆ {p | -Real.exp (-t) ≤ ModelDisk.toPlane p 0 ∧ ModelDisk.toPlane p 0 ≤ 0 ∧
      |ModelDisk.toPlane p 1| ≤ -(2 * ModelDisk.toPlane p 0)} := by
    rintro p (rfl | ⟨q, hq, rfl⟩)
    · show _ ∧ _ ∧ _
      rw [ModelDisk.toPlane_ofPlane]
      simp [(Real.exp_pos (-t)).le]
    · exact hbound q hq
  have hclosed : IsClosed {p : Surface.plane.{u} false | -Real.exp (-t) ≤ ModelDisk.toPlane p 0 ∧
      ModelDisk.toPlane p 0 ≤ 0 ∧ |ModelDisk.toPlane p 1| ≤ -(2 * ModelDisk.toPlane p 0)} :=
    (isClosed_le continuous_const (hcoord 0)).inter ((isClosed_le (hcoord 0) continuous_const).inter
      (isClosed_le (hcoord 1).abs ((hcoord 0).const_mul 2).neg))
  have hKclosed : IsClosed K := by
    refine closure_subset_iff_isClosed.1 fun p hp => ?_
    obtain ⟨-, hp0, hp1⟩ := hclosed.closure_subset_iff.2 hsub hp
    rcases hp0.eq_or_lt with h0 | h0
    · refine Or.inl ?_
      rw [← ModelDisk.ofPlane_toPlane p]
      refine congrArg _ (PiLp.ext fun i => ?_)
      fin_cases i
      · simpa using h0
      · rw [h0] at hp1
        simpa using hp1
    · set δ := -ModelDisk.toPlane p 0 / 2 with hδ
      have hδp : 0 < δ := by linarith
      set L := -Real.log δ with hL
      set C := f '' ({q | t ≤ ModelDisk.toPlane q 0} ∩
        {q | ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2 ≤ L}) with hC
      have hCc : IsCompact C := by
        refine IsCompact.image ((hball (|t| + |L| + 1)).of_isClosed_subset
          ((isClosed_le continuous_const (hcoord 0)).inter
            (isClosed_le ((hcoord 0).add ((hcoord 1).pow 2)) continuous_const)) ?_) hfc
        rintro q ⟨hq₁, hq₂⟩
        have h₁ : t ≤ ModelDisk.toPlane q 0 := hq₁
        have h₂ : ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2 ≤ L := hq₂
        refine hmem q _ (by positivity) ?_
        have hx : |ModelDisk.toPlane q 0| ≤ |t| + |L| := abs_le.2
          ⟨by linarith [neg_abs_le t, abs_nonneg L],
            by linarith [le_abs_self L, abs_nonneg t, sq_nonneg (ModelDisk.toPlane q 1)]⟩
        have hy : ModelDisk.toPlane q 1 ^ 2 ≤ |t| + |L| := by
          linarith [neg_abs_le t, le_abs_self L]
        have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs] at hx2
        nlinarith [abs_nonneg t, abs_nonneg L]
      have hU : IsOpen {p : Surface.plane.{u} false | ModelDisk.toPlane p 0 < -δ} :=
        isOpen_lt (hcoord 0) continuous_const
      have hin : {p : Surface.plane.{u} false | ModelDisk.toPlane p 0 < -δ} ∩ K ⊆ C := by
        rintro _ ⟨hlt, rfl | ⟨q, hq, rfl⟩⟩
        · have h : ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0) 0 < -δ := hlt
          rw [ModelDisk.toPlane_ofPlane, PiLp.zero_apply] at h
          linarith
        · refine ⟨q, ⟨hq, ?_⟩, rfl⟩
          have h := (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
            (toPlane_toContinuousMap_punctureMap q)).symm.trans_lt hlt
          simp only [Matrix.cons_val_zero] at h
          have h' : δ < Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)) := by
            linarith
          have := (Real.log_lt_iff_lt_exp hδp).2 h'
          change ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2 ≤ L
          linarith
      have hpU : ModelDisk.toPlane p 0 < -δ := by linarith
      obtain ⟨q, hq, rfl⟩ := hCc.isClosed.closure_subset_iff.2 hin (hU.inter_closure ⟨hpU, hp⟩)
      exact Or.inr ⟨q, hq.1, rfl⟩
  refine (hball (3 * Real.exp (-t))).of_isClosed_subset hKclosed fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hsub hp
  refine hmem p _ (by positivity) ?_
  nlinarith [sq_abs (ModelDisk.toPlane p 1), abs_nonneg (ModelDisk.toPlane p 1)]

/-- An embedding of the plane in the punctured surface over the collar of the puncture is proper
at the end `x = +∞`. -/
theorem isProperAtEnd_of_comp_eq {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S}
    {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'}
    (hr : Set.range ((Surface.forget false).map j) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
    (hc : c ≫ j = punctureMap ≫ e) : IsProperAtEnd c := fun t => by
  have hcj : ∀ q, (Surface.forget false).map j ((Surface.forget false).map c q) =
      (Surface.forget false).map e ((Surface.forget false).map punctureMap q) := fun q =>
    (forget_map_comp_apply c j q).symm.trans
      ((congrArg (fun k : Surface.plane.{u} false ⟶ S => (Surface.forget false).map k q) hc).trans
        (forget_map_comp_apply punctureMap e q))
  have h : Hom.toContinuousMap c '' {p | t ≤ ModelDisk.toPlane p 0} =
      Hom.toContinuousMap j ⁻¹' (Hom.toContinuousMap e ''
        insert (ModelDisk.ofPlane.{u} 0) (Hom.toContinuousMap punctureMap.{u} ''
          {q | t ≤ ModelDisk.toPlane q 0})) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, Or.inr ⟨q, hq, rfl⟩, (hcj q).symm⟩
    · rintro y ⟨_, rfl | ⟨q, hq, rfl⟩, hy⟩
      · exact absurd hy.symm (hr.subset ⟨y, rfl⟩)
      · exact ⟨q, hq, injective_forget_false_map j ((hcj q).trans hy)⟩
  rw [h]
  exact ((isCompact_insert_image_punctureMap t).image
    (Hom.toContinuousMap e).continuous).isClosed.preimage (Hom.toContinuousMap j).continuous

/-- A chart followed by a map that misses the origin misses the centre of the chart. -/
theorem range_comp_subset {D S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S}
    {j : S' ⟶ S} (hr : Set.range ((Surface.forget false).map j) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
    (f : D ⟶ Surface.plane.{u} false)
    (hf : ∀ x, (Surface.forget false).map f x ≠ ModelDisk.ofPlane 0) :
    Set.range (Hom.toContinuousMap (f ≫ e)) ⊆ Set.range (Hom.toContinuousMap j) := by
  rintro _ ⟨x, rfl⟩
  exact hr.symm.subset fun h => hf x
    (injective_forget_false_map e ((forget_map_comp_apply f e x).symm.trans h))

/-- A continuous family of embeddings whose images lie in that of `j` lifts continuously. -/
theorem exists_continuous_lift {T : Type*} [TopologicalSpace T] {D S S' : Surface.{u} false}
    (j : S' ⟶ S) (f : T → (D ⟶ S)) (hf : Continuous f)
    (hr : ∀ t, Set.range (Hom.toContinuousMap (f t)) ⊆ Set.range (Hom.toContinuousMap j)) :
    ∃ g : T → (D ⟶ S'), Continuous g ∧ ∀ t, g t ≫ j = f t := by
  choose g hg using fun t => exists_comp_eq_of_range_subset j (f t) (hr t)
  refine ⟨g, ?_, hg⟩
  refine (Topology.IsInducing.subtypeVal).continuous_iff.2 ?_
  refine (ContinuousMap.isInducing_postcomp (Hom.toContinuousMap j)
    (Hom.isOpenEmbedding j).isInducing).continuous_iff.2 ?_
  refine (continuous_subtype_val.comp hf).congr fun t => ?_
  exact (congrArg Subtype.val (hg t)).symm

/-- An embedding is determined by its composite with another. -/
theorem hom_eq_of_comp_eq {D S S' : Surface.{u} false} (j : S' ⟶ S) {f g : D ⟶ S'}
    (h : f ≫ j = g ≫ j) : f = g :=
  Subtype.ext (ContinuousMap.ext fun x =>
    injective_forget_false_map j (DFunLike.congr_fun (congrArg Subtype.val h) x))

end Surface

namespace Mfld2Op

/-- A morphism of families into `S'` is determined by its composite with an embedding of
`S'`. -/
theorem eq_of_comp_singleHom {S S' : Surface.{u} false} (j : S' ⟶ S)
    {X : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)}
    {F G : X ⟶ single S'} (h : F ≫ singleHom j = G ≫ singleHom j) : F = G := by
  refine Subtype.ext (funext fun i => ?_)
  have hi := congrArg (fun K : X ⟶ single S => K.1 i) h
  change Fam.compComponent (F.1 i) (singleHom j).1 = Fam.compComponent (G.1 i) (singleHom j).1 at hi
  revert hi
  rcases F.1 i with a | ⟨a, f⟩ <;> rcases G.1 i with b | ⟨b, g⟩ <;> intro hi
  · rfl
  · exact absurd hi (by simp [Fam.compComponent, singleHom, Fam.Hom.ofCopies, Sigma.map])
  · exact absurd hi (by simp [Fam.compComponent, singleHom, Fam.Hom.ofCopies, Sigma.map])
  · obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
    have h' : f ≫ j = g ≫ j := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hi)).2
    rw [Surface.hom_eq_of_comp_eq j h']

end Mfld2Op

end FactorizationHomology

end
