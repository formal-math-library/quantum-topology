/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralTrace
import Canon.Lemmas.StateSum.Graded.Labels
import Canon.Lemmas.StateSum.RowNatural

/-!
# The rim of a row absorbed

The vectors of a row go from the side at the left upper corner into the other five sides of the
rim and the induced objects of the slits.  Summed over the labels of the rim with their
dimensions, the traces of postcomposition by a morphism of the induced objects give its trace
times the fifth power of the dimension of the neutral component: the side at the left upper
corner gives the trace of the morphism beside the five others, which are then absorbed.

## Main results

* `DefectTQFT.SurgeryHQFT.sum_scalarDim_mul_trace_rightComp`: one side.
* `DefectTQFT.SurgeryHQFT.sum_scalarDim_sq_labels`: the labels of one degree.
* `DefectTQFT.SurgeryHQFT.sum_trace_rightComp_rim`: the rim.
* `DefectTQFT.SurgeryHQFT.sum_trace_rightComp_wordMap`: the rim beside the morphism of a word.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CenterInduction
open TensorCat.Grading.GCentre (duals)
open CategoryTheory.PivotalCategoryB (scalarDim scalarTrace)
open StateSum (slotsObj slotsObjIso slotDegree wordLetters wordMap TraceDual)
open StateSum.Graded (IsLabelFamily Covers)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} {J : Type*}
  {deg : J → G} {S : J → C}

/-- **One side absorbed**: the traces of postcomposition on the morphisms from the labels of the
degree of an endomorphism, weighted by their dimensions, add up to its trace. -/
theorem sum_scalarDim_mul_trace_rightComp (hγ : γ.IsGFusion k)
    (hS : IsLabelFamily k γ deg S) {g : G} (hg : Covers γ deg S g) (s : Finset J)
    (hs : ∀ j, j ∈ s ↔ deg j = g) {Y : C} (hY : γ.component g Y) (f : Y ⟶ Y) :
    ∑ j ∈ s, scalarDim k (S j) * LinearMap.trace k _ (Linear.rightComp k (S j) f) =
      scalarTrace k f := by
  classical
  have hfin := hγ.finite_hom
  let τ : ∀ X : C, (X ⟶ X) →ₗ[k] k := fun X => ∑ j ∈ s, scalarDim k (S j) •
    (LinearMap.trace k (S j ⟶ X)).comp
      ({ toFun := fun p => Linear.rightComp k (S j) p
         map_add' := fun p q => LinearMap.ext fun a => by simp
         map_smul' := fun c p => LinearMap.ext fun a => by simp } :
        (X ⟶ X) →ₗ[k] ((S j ⟶ X) →ₗ[k] (S j ⟶ X)))
  have happ : ∀ (X : C) (p : X ⟶ X), τ X p =
      ∑ j ∈ s, scalarDim k (S j) * LinearMap.trace k _ (Linear.rightComp k (S j) p) :=
    fun X p => by simp [τ]
  have hcyc : ∀ {X Z : C} (p : X ⟶ Z) (q : Z ⟶ X), τ X (p ≫ q) = τ Z (q ≫ p) := fun p q => by
    have h : ∀ {W X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z), Linear.rightComp k W (p ≫ q) =
        Linear.rightComp k W q ∘ₗ Linear.rightComp k W p :=
      fun p q => LinearMap.ext fun a => (Category.assoc a p q).symm
    simp only [happ, h]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (LinearMap.trace_comp_comm' _ _)
  have hsimple : ∀ i ∈ s, τ (S i) (𝟙 (S i)) = scalarDim k (S i) := fun i hi => by
    rw [happ, Finset.sum_eq_single_of_mem i hi fun j _ hji => ?_]
    · let b : Module.Basis Unit k (S i ⟶ S i) := Module.Basis.mk
        (v := fun _ => 𝟙 (S i))
        (LinearIndependent.of_subsingleton () (hS.isSimpleObject i).id_ne_zero)
        fun p _ => by
          obtain ⟨c, rfl⟩ := hS.exists_smul_id_eq i p
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(), rfl⟩)
      rw [show Linear.rightComp k (S i) (𝟙 (S i)) = LinearMap.id from
        LinearMap.ext fun a => Category.comp_id a, LinearMap.trace_id,
        Module.finrank_eq_card_basis b]
      simp
    · have : Subsingleton (S j ⟶ S i) :=
        ⟨fun p q => (hS.eq_zero j i hji p).trans (hS.eq_zero j i hji q).symm⟩
      rw [Subsingleton.elim (Linear.rightComp k (S j) (𝟙 (S i))) 0, map_zero, mul_zero]
  rw [← happ]
  obtain ⟨m, a, ha⟩ := hg Y hY
  have hf : f = ∑ l, (a l).2.1 ≫ (a l).2.2 ≫ f := by
    simp_rw [← Category.assoc, ← Preadditive.sum_comp, ha, Category.id_comp]
  let σ : ∀ X : C, (X ⟶ X) →ₗ[k] k := fun X =>
    { toFun := scalarTrace k
      map_add' := PivotalCategoryB.scalarTrace_add k hγ.unit_end
      map_smul' := PivotalCategoryB.scalarTrace_smul k hγ.unit_end }
  change τ Y f = σ Y f
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨c, hc⟩ := hS.exists_smul_id_eq _ (((a l).2.2 ≫ f) ≫ (a l).2.1)
  refine (hcyc _ _).trans (Eq.trans ?_ (PivotalCategoryB.scalarTrace_comp_comm k _ _).symm)
  rw [← hc, map_smul, hsimple _ ((hs _).2 (a l).1.2)]
  exact ((σ _).map_smul c (𝟙 _)).symm

/-- The squares of the dimensions of the labels of one degree add up to the dimension of the
neutral component. -/
theorem sum_scalarDim_sq_labels [IsSpherical C] (hγ : γ.IsGFusion k)
    (hS : IsLabelFamily k γ deg S) {g : G} (hg : Covers γ deg S g) (s : Finset J)
    (hs : ∀ j, j ∈ s ↔ deg j = g) {N : ℕ} {I : Fin N → C}
    (hI : γ.IsRepresentativeSimples k 1 I) :
    ∑ j ∈ s, scalarDim k (S j) ^ 2 = ∑ i, scalarDim k (I i) ^ 2 := by
  classical
  obtain ⟨m, T, hT⟩ := hγ.exists_simples g
  rw [← KirbyColour.sum_scalarDim_sq_eq hγ hT hI]
  choose φ hφ ψ using fun i => hS.exists_iso_of_covers hg (hT.mem i) (hT.end_scalar i)
  refine (Finset.sum_bij (fun i _ => φ i) (fun i _ => (hs _).2 (hφ i))
    (fun i _ i' _ h => KirbyColour.eq_of_iso hT
      ((ψ i).some ≪≫ eqToIso (congrArg S h) ≪≫ (ψ i').some.symm)) (fun j hj => ?_)
    fun i _ => by rw [PivotalCategoryB.scalarDim_eq_of_iso k (ψ i).some]).symm
  obtain ⟨i, ⟨e⟩⟩ := KirbyColour.exists_iso_member hT ((hs j).1 hj ▸ hS.mem j)
    (hS.isSimpleObject j)
  exact ⟨i, Finset.mem_univ i, (hS.eq_of_iso ⟨e ≪≫ (ψ i).some⟩).symm⟩

variable [IsSpherical C] {S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (hγ : γ.IsGFusion k)
  (hS : IsLabelFamily k γ deg S)

include hR D hS in
omit [IsSpherical C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The induced objects of a row have the product of their degrees, the last first, as degree. -/
theorem component_slotsObj_unit : ∀ ts : List (G × J × J),
    γ.component (ts.map (slotDegree deg)).reverse.prod (slotsObj S S' R ts (𝟙_ C))
  | [] => γ.unit_mem
  | t :: ts => by
    simpa [List.prod_append, StateSum.slotsObj] using
      γ.tensor_mem (component_slotsObj_unit ts) (StateSum.component_cutObj deg hR D hS.mem t)

include D hR hγ hS in
/-- **The rim absorbed**: for a morphism of the induced objects of a row, natural in the end, the
traces of postcomposition on the vectors of the rows, summed over the labels of the rim with
their dimensions, are the fifth power of the dimension of the neutral component times its
trace. -/
theorem sum_trace_rightComp_rim {N : ℕ} {I : Fin N → C} (hI : γ.IsRepresentativeSimples k 1 I)
    (ts : List (G × J × J)) (f : ∀ X : C, slotsObj S S' R ts X ⟶ slotsObj S S' R ts X)
    (hf : ∀ X, f X ≫ (slotsObjIso R S S' ts X).hom =
      (slotsObjIso R S S' ts X).hom ≫ X ◁ f (𝟙_ C))
    (e : Fin 6 → G) (hcov : ∀ p, Covers γ deg S (e p))
    (he : e 5 * e 4 * e 3 * (ts.map (slotDegree deg)).reverse.prod * ((e 2)⁻¹ * (e 1)⁻¹) = e 0)
    (col : Fin 6 → Finset J) (hcol : ∀ p j, j ∈ col p ↔ deg j = e p) :
    ∑ r ∈ Fintype.piFinset col, (∏ p, scalarDim k (S (r p))) *
        LinearMap.trace k _ (Linear.rightComp k (S (r 0))
          (f ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ▷ (S' (r 2) ⊗ S' (r 1)))) =
      (∑ i, scalarDim k (I i) ^ 2) ^ 5 * scalarTrace k (f (𝟙_ C)) := by
  classical
  have hdim : ∀ j, scalarDim k (S' j) = scalarDim k (S j) := fun j =>
    let _ := (D j).exactPairing
    PivotalCategoryB.scalarDim_eq_of_exactPairing k hγ.unit_end _ _
  have hmem : ∀ j, γ.component (deg j)⁻¹ (S' j) := fun j =>
    let _ := (D j).exactPairing
    γ.of_exactPairing_right _ _ (hS.mem j)
  -- the side at the left upper corner gives the trace beside the five others
  have hone : ∀ t : Fin 5 → J, (∀ p, deg (t p) = e p.succ) →
      ∑ j ∈ col 0, scalarDim k (S j) * LinearMap.trace k _ (Linear.rightComp k (S j)
          (f ((S (t 4) ⊗ S (t 3)) ⊗ S (t 2)) ▷ (S' (t 1) ⊗ S' (t 0)))) =
        (∏ p, scalarDim k (S (t p))) * scalarTrace k (f (𝟙_ C)) := fun t ht => by
    set X := (S (t 4) ⊗ S (t 3)) ⊗ S (t 2)
    set W := S' (t 1) ⊗ S' (t 0)
    set Q := slotsObj S S' R ts (𝟙_ C)
    set i := whiskerRightIso (slotsObjIso R S S' ts X) W
    have hconj : f X ▷ W = i.hom ≫ ((X ◁ f (𝟙_ C)) ▷ W) ≫ i.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      simp only [i, whiskerRightIso_hom, ← comp_whiskerRight, hf]
    have htrace : ∀ j, LinearMap.trace k _ (Linear.rightComp k (S j) (f X ▷ W)) =
        LinearMap.trace k _ (Linear.rightComp k (S j) ((X ◁ f (𝟙_ C)) ▷ W)) := fun j => by
      have := hγ.finite_hom
      have h : ∀ {A B B' : C} (p : A ⟶ B) (q : B ⟶ B'), Linear.rightComp k (S j) (p ≫ q) =
          Linear.rightComp k (S j) q ∘ₗ Linear.rightComp k (S j) p :=
        fun p q => LinearMap.ext fun a => (Category.assoc a p q).symm
      rw [hconj, h, LinearMap.trace_comp_comm', ← h]
      simp
    have hY : γ.component (e 0) ((X ⊗ Q) ⊗ W) := by
      have h := γ.tensor_mem (γ.tensor_mem (γ.tensor_mem (γ.tensor_mem (hS.mem (t 4))
        (hS.mem (t 3))) (hS.mem (t 2))) (component_slotsObj_unit D hR hS ts))
        (γ.tensor_mem (hmem (t 1)) (hmem (t 0)))
      simp only [ht] at h
      rwa [← he]
    simp only [htrace]
    rw [sum_scalarDim_mul_trace_rightComp hγ hS (hcov 0) _ (hcol 0) hY, ← id_tensorHom,
      ← tensorHom_id, GModular.scalarTrace_tensorHom hγ.unit_end,
      GModular.scalarTrace_tensorHom hγ.unit_end, ← PivotalCategoryB.scalarDim_eq_scalarTrace_id,
      ← PivotalCategoryB.scalarDim_eq_scalarTrace_id]
    simp only [X, W, PivotalCategoryB.scalarDim_tensor k hγ.unit_end, hdim, Fin.prod_univ_five]
    ring
  have hpow : (∑ i, scalarDim k (I i) ^ 2) ^ 5 =
      ∑ t ∈ Fintype.piFinset fun p : Fin 5 => col p.succ, ∏ p, scalarDim k (S (t p)) ^ 2 := by
    refine Eq.trans ?_ (Finset.prod_univ_sum _ fun p j => scalarDim k (S j) ^ 2)
    simp only [fun p : Fin 5 =>
      sum_scalarDim_sq_labels hγ hS (hcov p.succ) _ (hcol p.succ) hI]
    simp
  rw [hpow, Finset.sum_mul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun t ht => show
    (∑ j ∈ col 0, (scalarDim k (S j) * ∏ p, scalarDim k (S (t p))) *
      LinearMap.trace k _ (Linear.rightComp k (S j)
        (f ((S (t 4) ⊗ S (t 3)) ⊗ S (t 2)) ▷ (S' (t 1) ⊗ S' (t 0))))) = _ by
    simp only [mul_comm _ (∏ p, scalarDim k (S (t p))), mul_assoc, ← Finset.mul_sum]
    rw [hone t fun p => (hcol p.succ _).1 (Fintype.mem_piFinset.1 ht p), ← mul_assoc,
      Finset.prod_pow, sq])
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun r => (r 0, Fin.tail r)) (fun q => Fin.cons q.1 q.2)
    (fun r hr => ?_) (fun q hq => ?_) (fun r _ => Fin.cons_self_tail r) (fun q _ => ?_)
    fun r _ => ?_
  · exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hr 0,
      Fintype.mem_piFinset.2 fun p => Fintype.mem_piFinset.1 hr p.succ⟩
  · obtain ⟨h₀, h₁⟩ := Finset.mem_product.1 hq
    exact Fintype.mem_piFinset.2 (Fin.cases h₀ fun p => Fintype.mem_piFinset.1 h₁ p)
  · simp
  · simp only [Fin.tail, Fin.prod_univ_succ (n := 5)]
    rfl

include D hR hγ hS in
/-- **The rim absorbed beside the morphism of a word** that returns to its row. -/
theorem sum_trace_rightComp_wordMap {N : ℕ} {I : Fin N → C}
    (hI : γ.IsRepresentativeSimples k 1 I) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (ts : List (G × J × J)) (hw : wordLetters deg w ts = ts)
    (e : Fin 6 → G) (hcov : ∀ p, Covers γ deg S (e p))
    (he : e 5 * e 4 * e 3 * (ts.map (slotDegree deg)).reverse.prod * ((e 2)⁻¹ * (e 1)⁻¹) = e 0)
    (col : Fin 6 → Finset J) (hcol : ∀ p j, j ∈ col p ↔ deg j = e p) :
    ∑ r ∈ Fintype.piFinset col, (∏ p, scalarDim k (S (r p))) *
        LinearMap.trace k _ (Linear.rightComp k (S (r 0))
          ((wordMap deg hR D hS.mem w ts ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
            eqToHom (congrArg (fun l => slotsObj S S' R l ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) hw)) ▷
            (S' (r 2) ⊗ S' (r 1)))) =
      (∑ i, scalarDim k (I i) ^ 2) ^ 5 * scalarTrace k (wordMap deg hR D hS.mem w ts (𝟙_ C) ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (𝟙_ C)) hw)) := by
  refine sum_trace_rightComp_rim D hR hγ hS hI ts
    (fun X => wordMap deg hR D hS.mem w ts X ≫
      eqToHom (congrArg (fun l => slotsObj S S' R l X) hw)) (fun X => ?_) e hcov he col hcol
  rw [Category.assoc, StateSum.eqToHom_slotsObj S S' hw X,
    reassoc_of% StateSum.wordMap_eq deg hR D hS.mem w ts X, MonoidalCategory.whiskerLeft_comp]

end DefectTQFT.SurgeryHQFT

end
