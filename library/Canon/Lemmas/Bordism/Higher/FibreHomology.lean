import Canon.Lemmas.Bordism.Higher.StripCover
import Canon.Lemmas.Bordism.Higher.SubmanifoldChart
import Canon.Lemmas.IntegralTransform.Surface.Families
import Canon.Lemmas.SingularHomology.CompactDeformation
import Mathlib.Algebra.Order.Field.Pi

/-!
# The homology of a bordism is of finite type

Let a family of bordisms be cut along any number of directions.  Moving the ends of all its
intervals inwards is a simplex over the extended 1-simplex, and such simplices are trivial families.
So each bordism of the family deforms into a compact part of it, and has homology of finite type.

## Main results

* `HigherBord.PBordSimplex.exists_isHomologyFinite`: the total space of a simplex has homology of
  finite type.
-/

open Set Topology AlgebraicTopology
open IntegralTransform.Surface (fibreAt restrictInf restrictInf_toInf exists_homeomorph_prod)
open scoped ContDiff

noncomputable section

namespace HigherBord.PBordSimplex

variable {r n d l : ℕ} {k : Fin d → ℕ} (ρ : PBordSimplex r n d k l)

/-- The part of a simplex over intervals contained in its intervals is a simplex. -/
theorem exists_subintervals (J : ∀ i, IntSimplex (k i) l)
    (hJ : ∀ i j s, (ρ.I i).a j s ≤ (J i).a j s ∧ (J i).b j s ≤ (ρ.I i).b j s) :
    ∃ τ : PBordSimplex r n d k l, τ.M = ρ.M ∩ Prod.snd ⁻¹' boxFamily J := by
  have hbox : boxFamily J ⊆ boxFamily ρ.I := fun q hq i =>
    ⟨(hJ i 0 q.2).1.trans_lt (hq i).1, (hq i).2.trans_le (hJ i _ q.2).2⟩
  exact ⟨
    { I := J
      M := ρ.M ∩ Prod.snd ⁻¹' boxFamily J
      subset_box := fun x hx => hx.2
      isBounded := ρ.simplicial_isBounded _
      isClosed := fun x hx hx' =>
        ⟨ρ.isClosed x (closure_mono inter_subset_left hx) (hbox hx'), hx'⟩
      proper := fun K hK hKc => by
        rw [inter_assoc, ← preimage_inter, inter_eq_right.2 hK]
        exact ρ.proper K (hK.trans hbox) hKc
      submersion := fun x hx => ρ.simplicial_submersion J x hx.1 hx.2
      cut_submersive := fun i j x hx h₁ h₂ => by
        obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r J
        rw [Total.image_inter_box ρ.M J hW]
        exact (ρ.cut_submersive i j x hx.1 ((hJ i j _).1.trans h₁)
          (h₂.trans (hJ i j _).2)).inter_open hWo ((hW x).2 hx.2) }, rfl⟩

/-- **Moving the ends inwards.**  A simplex over the extended 1-simplex whose fibres are parts of
the fibre of `ρ` at the first vertex, all of it at the first vertex, and a part of a compact subset
at the second. -/
theorem exists_shrinking : ∃ (τ : PBordSimplex r n d k 1)
    (K : Set (fibreAt ρ.M (ExtSimplex.vertex 0))), IsCompact K ∧
      (∀ s, fibreAt τ.M s ⊆ fibreAt ρ.M (ExtSimplex.vertex 0)) ∧
      fibreAt ρ.M (ExtSimplex.vertex 0) ⊆ fibreAt τ.M (ExtSimplex.vertex 0) ∧
      ∀ y : fibreAt ρ.M (ExtSimplex.vertex 0), y.1 ∈ fibreAt τ.M (ExtSimplex.vertex 1) → y ∈ K := by
  set v : ExtSimplex l := ExtSimplex.vertex 0
  obtain ⟨ε, hε, hlt⟩ : ∃ ε > 0, ∀ q : Σ i, Fin (k i + 1),
      0 + ε < ((ρ.I q.1).b q.2 v - (ρ.I q.1).a q.2 v) / 2 :=
    Pi.exists_forall_pos_add_lt fun q => half_pos (sub_pos.2 ((ρ.I q.1).lt q.2 v))
  let g : ExtSimplex 1 → ℝ := fun s => ε * Real.smoothTransition (s.1 1)
  have hg : ExtSimplex.IsSmooth g := (ExtSimplex.isSmooth_coord (l := 1) 1).comp_contDiff
    (φ := fun u => ε * Real.smoothTransition u)
      (contDiff_const.mul Real.smoothTransition.contDiff)
  have hg0 : ∀ s, 0 ≤ g s ∧ g s ≤ ε := fun s =>
    ⟨mul_nonneg hε.le (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one _)⟩
  have hgv : g (ExtSimplex.vertex 0) = 0 ∧ g (ExtSimplex.vertex 1) = ε := by
    simp [g, ExtSimplex.vertex]
  let J : ∀ i, IntSimplex (k i) 1 := fun i =>
    { a := fun j s => (ρ.I i).a j v + g s
      b := fun j s => (ρ.I i).b j v - g s
      smooth_a := fun j => (ExtSimplex.isSmooth_const _).add hg
      smooth_b := fun j => (ExtSimplex.isSmooth_const _).sub hg
      lt := fun j s => by linarith [hlt ⟨i, j⟩, hg0 s]
      a_mono := fun j j' h s => by linarith [(ρ.I i).a_mono j j' h v]
      b_mono := fun j j' h s => by linarith [(ρ.I i).b_mono j j' h v] }
  let σ := ρ.spatial fun _ : Fin 2 => (0 : Fin (l + 1))
  have hσ : ∀ s : ExtSimplex 1, ExtSimplex.map (fun _ : Fin 2 => (0 : Fin (l + 1))) s = v :=
    ExtSimplex.map_fun_const _
  obtain ⟨τ, hτ⟩ := σ.exists_subintervals J fun i j s => by
    change (ρ.I i).a j (ExtSimplex.map _ s) ≤ _ ∧ _ ≤ (ρ.I i).b j (ExtSimplex.map _ s)
    rw [hσ]
    exact ⟨le_add_of_nonneg_right (hg0 s).1, sub_le_self _ (hg0 s).1⟩
  have key : ∀ y s, y ∈ fibreAt τ.M s ↔ y ∈ fibreAt ρ.M v ∧ ∀ i, (ρ.I i).a 0 v + g s < y.2 i ∧
      y.2 i < (ρ.I i).b (Fin.last _) v - g s := fun y s => by
    change _ ∈ τ.M ↔ _
    rw [hτ]
    refine and_congr_left fun _ => ?_
    change (y.1, y.2, ExtSimplex.map _ s) ∈ ρ.M ↔ _
    rw [hσ]
    rfl
  let C : Set ((Fin d → ℝ) × ExtSimplex l) :=
    (Icc (fun i => (ρ.I i).a 0 v + ε) fun i => (ρ.I i).b (Fin.last _) v - ε) ×ˢ {v}
  have hC : IsCompact (ρ.M ∩ Prod.snd ⁻¹' C) := by
    refine ρ.proper C ?_ (isCompact_Icc.prod isCompact_singleton)
    rintro ⟨t, _⟩ ⟨ht, rfl⟩ i
    exact ⟨(lt_add_of_pos_right _ hε).trans_le (ht.1 i), (ht.2 i).trans_lt (sub_lt_self _ hε)⟩
  refine ⟨τ, {y | (y.1.2, v) ∈ C}, ?_, fun s y hy => ((key y s).1 hy).1,
    fun y hy => (key y _).2 ⟨hy, fun i => ?_⟩, fun y hy => ⟨⟨fun i => ?_, fun i => ?_⟩, rfl⟩⟩
  · rw [Subtype.isCompact_iff]
    convert hC.image (f := fun x : Total r d l => (x.1, x.2.1)) (by fun_prop) using 1
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y.1.1, y.1.2, v), ⟨y.2, hy⟩, rfl⟩
    · rintro ⟨⟨a, t, s⟩, ⟨hx, ht, rfl⟩, rfl⟩
      exact ⟨⟨(a, t), hx⟩, ⟨ht, rfl⟩, rfl⟩
  · rw [hgv.1, add_zero, sub_zero]
    exact ρ.subset_box _ hy i
  · have := (((key y _).1 hy).2 i).1
    rw [hgv.2] at this
    exact this.le
  · have := (((key y _).1 hy).2 i).2
    rw [hgv.2] at this
    exact this.le

/-- The fibre of a simplex at the first vertex has an atlas of charts in `ℝ^n`. -/
theorem nonempty_chartedSpace_fibreAt :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (fibreAt ρ.M (ExtSimplex.vertex 0))) := by
  let σ := ρ.spatial fun _ : Fin 1 => (0 : Fin (l + 1))
  have hσ : ∀ x : Total r d 0, x ∈ σ.M ↔ (x.1, x.2.1) ∈ fibreAt ρ.M (ExtSimplex.vertex 0) :=
    fun x => by
      change (x.1, x.2.1, ExtSimplex.map _ x.2.2) ∈ ρ.M ↔ _
      rw [ExtSimplex.map_fun_const]
      rfl
  obtain ⟨c⟩ := (IsSubmanifold.of_isSubmersiveOnAt (M := Total.toAmbient '' σ.M) (d := n)
    (by rintro _ ⟨x, hx, rfl⟩; exact σ.submersion x hx)).nonempty_chartedSpace
  let θ : ↥(Total.toAmbient '' σ.M) ≃ₜ fibreAt ρ.M (ExtSimplex.vertex 0) :=
    { toFun := fun e => ⟨(e.1.1, e.1.2.1), by
        obtain ⟨x, hx, he⟩ := e.2
        exact he ▸ (hσ x).1 hx⟩
      invFun := fun y => ⟨(y.1.1, y.1.2, (ExtSimplex.vertex (0 : Fin 1)).1),
        (y.1.1, y.1.2, ExtSimplex.vertex 0), (hσ _).2 y.2, rfl⟩
      left_inv := fun e => Subtype.ext <| Prod.ext rfl <| Prod.ext rfl <| by
        obtain ⟨x, hx, he⟩ := e.2
        rw [← he]
        exact (ExtSimplex.coe_eq_one _).trans (ExtSimplex.coe_eq_one x.2.2).symm
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨θ.isLocalHomeomorph.chartedSpace θ.surjective⟩

/-- **The homology of a bordism is of finite type**: this holds for the total space of a simplex of
embedded bordisms. -/
theorem exists_isHomologyFinite : ∃ N, IsHomologyFinite ↥(Total.toInf '' ρ.M) N := by
  set v : ExtSimplex l := ExtSimplex.vertex 0
  obtain ⟨τ, K, hK, hsub, hsup, hmem⟩ := ρ.exists_shrinking
  obtain ⟨c⟩ := ρ.nonempty_chartedSpace_fibreAt
  obtain ⟨h, hh⟩ := exists_homeomorph_prod τ (ExtSimplex.vertex 0)
  have hsymm : ∀ q, (h.symm q).1.2.2 = q.2 := fun q => by rw [← hh, h.apply_symm_apply]
  -- the point of the fibre below a point of the total space
  have hpr : ∀ z : ↥(Total.toInf '' τ.M),
      ((restrictInf r z.1).1, z.1.2.1) ∈ fibreAt τ.M z.1.2.2 := by
    rintro ⟨_, y, hy, rfl⟩
    rw [restrictInf_toInf]
    exact hy
  let a : fibreAt ρ.M v → ↥(Total.toInf '' τ.M) := fun y =>
    ⟨Total.toInf ((y.1.1, y.1.2, ExtSimplex.vertex 0) : Total r d 1), _, hsup y.2, rfl⟩
  have ha : Continuous a := (IntegralTransform.Surface.continuous_toInf.comp
    (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.prodMk continuous_const))).subtype_mk _
  have h0 : ExtSimplex.segment 0 = ExtSimplex.vertex 0 := by
    simpa [ExtSimplex.vertex] using ExtSimplex.segment_coord (ExtSimplex.vertex 0)
  have h1 : ExtSimplex.segment 1 = ExtSimplex.vertex 1 := by
    simpa [ExtSimplex.vertex] using ExtSimplex.segment_coord (ExtSimplex.vertex 1)
  let z : unitInterval × fibreAt ρ.M v → ↥(Total.toInf '' τ.M) := fun q =>
    h.symm ((h (a q.2)).1, ExtSimplex.segment q.1)
  have hz : Continuous z := h.symm.continuous.comp <|
    (h.continuous.comp (ha.comp continuous_snd)).fst.prodMk <|
      (ExtSimplex.contDiff_segment.continuous.subtype_mk _).comp
        (continuous_subtype_val.comp continuous_fst)
  let H : C(unitInterval × fibreAt ρ.M v, fibreAt ρ.M v) :=
    ⟨fun q => ⟨((restrictInf r (z q).1).1, (z q).1.2.1), hsub _ (hpr (z q))⟩,
      ((IntegralTransform.Surface.continuous_restrictInf.comp
        (continuous_subtype_val.comp hz)).fst.prodMk
          (continuous_subtype_val.comp hz).snd.fst).subtype_mk _⟩
  have hH0 : ∀ y, H (0, y) = y := fun y => by
    have e : z (0, y) = a y := h.symm_apply_eq.2 (Prod.ext rfl (h0.trans (hh (a y)).symm))
    refine Subtype.ext ?_
    change ((restrictInf r (z (0, y)).1).1, (z (0, y)).1.2.1) = y.1
    rw [e, restrictInf_toInf]
    rfl
  have hH1 : ∀ y, (H (1, y)).1 ∈ fibreAt τ.M (ExtSimplex.vertex 1) := fun y => by
    rw [← h1]
    exact (hsymm ((h (a y)).1, ExtSimplex.segment 1)).subst (motive := (_ ∈ fibreAt τ.M ·))
      (hpr (z (1, y)))
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_homotopic (n := n) hK
    (f := ⟨fun y => H (1, y), by fun_prop⟩)
    ⟨{ toContinuousMap := H, map_zero_left := hH0, map_one_left := fun _ => rfl }⟩
    fun y => hmem _ (hH1 y)
  obtain ⟨e, -⟩ := exists_homeomorph_prod ρ v
  have := ExtSimplex.contractibleSpace (l := l)
  exact ⟨N, hN.prod_of_contractibleSpace.1.of_homeomorph e.symm⟩

end HigherBord.PBordSimplex
