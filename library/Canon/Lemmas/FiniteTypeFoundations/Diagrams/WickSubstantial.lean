import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesTranslation

/-!
# Iterated gluing of substantial series

Gluing keeps substantiality in the colours that are left, so gluings can be iterated; a linear
change of the glued colours pulls the weight back.

## Main definitions and results

* `DiagramSpace.wick_mem_substantialPart`, `JacobiSeries.wick_mem_substantial`.
* `DiagramSpace.blockColours U`: a linear change of the glued colours alone.
* `DiagramSpace.wick_mix_blockColours`, `JacobiSeries.wick_mix_blockColours`: pulled-back weights.
* `JacobiSeries.wick_wick`, `JacobiSeries.wick_recolour_inl_mul`, `JacobiSeries.expStruts_add`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

universe u

variable {k : Type u} [CommRing k] {C D E S T : Type}

namespace DiagramSpace

/-- **Gluing keeps substantiality** in the colours that are left. -/
theorem wick_mem_substantialPart {T : Set C} (δ : k) (w : Sym2 S → k)
    {x : DiagramSpace k (C ⊕ S)}
    (hx : x ∈ substantialPart k (Sum.inl '' T ∪ Set.range Sum.inr)) :
    wick δ w x ∈ substantialPart k T := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, l, G, col, hG, rfl⟩ := hx
    rw [wick_apply, glueExp_of, glueExpAt_apply, map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [map_smul, Space.contract_cls, map_smul, map_smul, ofSpace_cls, smul_smul]
    by_cases hm : ∀ a, m.1 a ≠ a → ∃ s, col a = Sum.inr s
    swap
    · push Not at hm
      obtain ⟨a, ha, hne⟩ := hm
      obtain ⟨c, hc⟩ : ∃ c, col a = Sum.inl c := by
        rcases hcol : col a with c | s
        · exact ⟨c, rfl⟩
        · exact absurd hcol (hne s)
      rw [pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs ha) (by simp [hc]), zero_mul,
        zero_smul]
      exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    rcases colours_left_or_right (fun y : {a // m.1 a = a} => col y.1) with ⟨c, hc⟩ | ⟨y, s, hy⟩
    swap
    · rw [keepLeft_of_inr _ _ (l := y) hy]
      exact Submodule.zero_mem _
    rw [hc, keepLeft_of]
    refine of_mem_substantialPart fun a b hab ⟨ha, hb⟩ => ?_
    have hca : col a.1 ∈ Sum.inl '' T ∪ Set.range Sum.inr := Or.inl ⟨_, ha, (congrFun hc a).symm⟩
    have hcb : col b.1 ∈ Sum.inl '' T ∪ Set.range Sum.inr := Or.inl ⟨_, hb, (congrFun hc b).symm⟩
    have hend : G.glueEnd m.1 (Sum.inr a.1) = Sum.inr b.1 := by
      have h := congrArg (Diagram.glueIncl m.1) hab
      rwa [Diagram.glueIncl_glue_pair] at h
    have hfix : Diagram.legMap m.1 (Sum.inr a.1 : HalfEdge (Fin n) (Fin l)) = Sum.inr a.1 :=
      congrArg Sum.inr a.2
    have hj : G.Joined m.1 (Sum.inr a.1) (G.pair (Sum.inr a.1)) := Diagram.Joined.of_pair_eq rfl
    rcases hp : G.pair (Sum.inr a.1) with ⟨v, i⟩ | a'
    · rw [hp] at hj
      have h := G.glueEnd_eq_of_joined m.2 hfix rfl Sum.inl_ne_inr hj
      rw [hend] at h
      exact Sum.inl_ne_inr h.symm
    · rw [hp] at hj
      have hout : ¬ col a' ∈ Sum.inl '' T ∪ Set.range Sum.inr := fun h => hG _ _ hp ⟨hca, h⟩
      have hm' : m.1 a' = a' := by
        by_contra hne
        obtain ⟨s, hs⟩ := hm a' hne
        exact hout (Or.inr ⟨s, hs.symm⟩)
      have hne : (Sum.inr a' : HalfEdge (Fin n) (Fin l)) ≠ Sum.inr a.1 := fun e =>
        G.pair_ne (Sum.inr a.1) (hp.trans e)
      have h := G.glueEnd_eq_of_joined m.2 hfix
        (show Diagram.legMap m.1 (Sum.inr a' : HalfEdge (Fin n) (Fin l)) = Sum.inr a' from
          congrArg Sum.inr hm') hne hj
      rw [hend] at h
      exact hout (Sum.inr.inj h ▸ hcb)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- No colour at all: every diagram is substantial. -/
theorem mem_substantialPart_empty (x : DiagramSpace k C) : x ∈ substantialPart k (∅ : Set C) := by
  rw [← Submodule.Quotient.mk_eq_zero]
  exact LinearMap.congr_fun (f := (substantialPart k (∅ : Set C)).mkQ) (g := 0)
    (hom_ext fun n L _ _ G col => (Submodule.Quotient.mk_eq_zero _).mpr
      (of_mem_substantialPart fun _ _ _ h => h.1.elim)) x

/-- Combining the colours of renamed legs. -/
theorem mix_recolour [Fintype E] (M : D → E → k) (u : C → D) (x : DiagramSpace k C) :
    mix M (recolour k u x) = mix (M ∘ u) x := by
  refine LinearMap.congr_fun (f := (mix M).toLinearMap.comp (recolour k u).toLinearMap)
    (g := (mix (M ∘ u)).toLinearMap) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← ofSpace_cls, recolour_ofSpace,
    mix_ofSpace]
  rfl

open Classical in
/-- Renaming combined colours by a bijection. -/
theorem recolour_mix [Fintype D] [Fintype E] (e : D ≃ E) (M : C → D → k) (x : DiagramSpace k C) :
    recolour k e (mix M x) = mix (fun c => M c ∘ e.symm) x := by
  refine LinearMap.congr_fun (f := (recolour k e).toLinearMap.comp (mix M).toLinearMap)
    (g := (mix fun c => M c ∘ e.symm).toLinearMap) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← ofSpace_cls, mix_ofSpace,
    mixAt_apply, map_sum, map_smul, recolour_ofSpace]
  refine Fintype.sum_equiv ((Equiv.refl L).arrowCongr e) _ _ fun f => ?_
  simp [Equiv.arrowCongr, Function.comp_def]

open Classical in
/-- Combinations that are single colours rename. -/
theorem mix_single [Fintype D] (v : C → D) (x : DiagramSpace k C) :
    mix (fun c => Pi.single (v c) (1 : k)) x = recolour k v x := by
  refine LinearMap.congr_fun (f := (mix fun c => Pi.single (v c) (1 : k)).toLinearMap)
    (g := (recolour k v).toLinearMap) (hom_ext fun n L _ _ G col => ?_) x
  simp only [AlgHom.toLinearMap_apply, ← ofSpace_cls, recolour_ofSpace, mix_ofSpace]
  exact mixAt_single (k := k) (v ∘ col) _

open Classical in
/-- A linear change of the colours in `S` into colours in `T`; the others stay. -/
def blockColours (U : S → T → k) : C ⊕ S → C ⊕ T → k :=
  Sum.elim (fun c => Pi.single (Sum.inl c) 1) fun s => Sum.elim 0 (U s)

/-- The weight of glued colours pulled back along such a change. -/
theorem mixWeight_blockColours [Fintype C] [Fintype T] (U : S → T → k) (w : Sym2 T → k) :
    mixWeight (blockColours (C := C) U) (rightWeight w) = rightWeight (mixWeight U w) := by
  classical
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mixWeight_mk]
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [blockColours, Fintype.sum_prod_type, Pi.single_apply]

/-- Forgetting undoes a change of the colours that are forgotten. -/
theorem keepLeft_mix_blockColours [Fintype C] [Fintype T] (U : S → T → k)
    (x : DiagramSpace k (C ⊕ S)) :
    keepLeft k (mix (blockColours U) x) = keepLeft k x := by
  classical
  refine LinearMap.congr_fun
    (f := (keepLeft k).toLinearMap.comp (mix (blockColours U)).toLinearMap)
    (g := (keepLeft k).toLinearMap) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rcases colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
  · rw [show of k G (fun l => (Sum.inl (c l) : C ⊕ S)) = recolour k Sum.inl (of k G c) from
      (recolour_of _ G c).symm, mix_recolour]
    have h : blockColours (C := C) U ∘ Sum.inl =
        fun c' => Pi.single (Sum.inl c' : C ⊕ T) (1 : k) := by
      funext c' d
      simp [blockColours, Pi.single_apply]
    rw [h, show mix (fun c' => Pi.single (Sum.inl c' : C ⊕ T) (1 : k)) (of k G c) =
      recolour k Sum.inl (of k G c) by
        convert mix_single (Sum.inl : C → C ⊕ T) (of k G c),
      keepLeft_recolour_inl, keepLeft_recolour_inl]
  · rw [keepLeft_of_inr G col hl, show mix (blockColours U) (of k G col) =
      mixHom (blockColours U) (of k G col) from rfl, mixHom_of, map_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    rcases hf : f l with c | t
    · rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl, hf, blockColours]), zero_smul,
        map_zero]
    · rw [map_smul, keepLeft_of_inr G f hf, smul_zero]

/-- **Gluing after a linear change of the glued colours** is gluing with the pulled-back
weight. -/
theorem wick_mix_blockColours [Fintype C] [Fintype T] (δ : k) (U : S → T → k) (w : Sym2 T → k)
    (x : DiagramSpace k (C ⊕ S)) :
    wick δ w (mix (blockColours U) x) = wick δ (mixWeight U w) x := by
  rw [wick_apply, glueExp_mix, mixWeight_blockColours, keepLeft_mix_blockColours, wick_apply]

end DiagramSpace

namespace JacobiSeries

/-- Combining the colours of renamed series. -/
theorem mix_recolour [Fintype E] (M : D → E → k) (u : C → D) (x : JacobiSeries k C) :
    mix M (recolour k u x) = mix (M ∘ u) x :=
  GradedCompletion.ext fun n => by
    simp only [mix, recolour, GradedCompletion.component_map, DiagramSpace.mix_recolour]

/-- Renaming combined colours of series by a bijection. -/
theorem recolour_mix [Fintype D] [Fintype E] (e : D ≃ E) (M : C → D → k) (x : JacobiSeries k C) :
    recolour k e (mix M x) = mix (fun c => M c ∘ e.symm) x :=
  GradedCompletion.ext fun n => by
    simp only [mix, recolour, GradedCompletion.component_map, DiagramSpace.recolour_mix]

open Classical in
/-- Combinations that are single colours rename series. -/
theorem mix_single [Fintype D] (v : C → D) (x : JacobiSeries k C) :
    mix (fun c => Pi.single (v c) (1 : k)) x = recolour k v x :=
  GradedCompletion.ext fun n => by
    simp only [mix, recolour, GradedCompletion.component_map, DiagramSpace.mix_single]

/-- A linear change of colours keeps substantiality. -/
theorem mix_mem_substantial [Fintype D] {U : Set C} {U' : Set D} (M : C → D → k)
    (hM : ∀ c, c ∉ U → ∀ d ∈ U', M c d = 0) {x : JacobiSeries k C}
    (hx : x ∈ substantial k U) : mix M x ∈ substantial k U' := by
  rw [mem_substantial] at hx ⊢
  intro d
  rw [mix, GradedCompletion.component_map]
  exact DiagramSpace.mix_mem_substantialPart M hM (hx d)

/-- A substantial series is substantial for fewer colours. -/
theorem substantial_anti {U U' : Set C} (h : U' ⊆ U) {x : JacobiSeries k C}
    (hx : x ∈ substantial k U) : x ∈ substantial k U' := by
  have := recolour_mem_substantial id (T' := U') h hx
  rwa [recolour_id_apply] at this

variable [Algebra ℚ k]

/-- Exponentials of struts multiply by adding the matrices. -/
theorem expStruts_add [Fintype C] (A B : Matrix C C k) :
    expStruts k (A + B) = expStruts k A * expStruts k B := by
  rw [expStruts, expStruts, expStruts, ← GradedCompletion.exp_add
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one]) (Commute.all _ _),
    ← map_add]
  congr 2
  refine Subtype.ext ?_
  simp [DiagramSpace.strutsOfMatrix, Finset.sum_add_distrib, add_smul]

variable [Fintype S]

/-- The gluing of a substantial series is substantial in the colours that are left. -/
theorem wick_mem_substantial {U : Set C} (w : Sym2 S → k) {P : JacobiSeries k (C ⊕ S)}
    (hP : P ∈ substantial k (Sum.inl '' U ∪ Set.range Sum.inr)) :
    wick w P ∈ substantial k U := by
  rw [mem_substantial]
  intro n
  rw [component_wick w (substantial_anti Set.subset_union_right hP) (Nat.lt_succ_self (4 * n))]
  exact DiagramSpace.degreeProj_mem_substantialPart
    (DiagramSpace.wick_mem_substantialPart 0 w (truncation_mem_substantialPart hP _)) n

/-- A series without glued colours passes unchanged through the gluing. -/
theorem wick_recolour_inl_mul (w : Sym2 S → k) (z : JacobiSeries k C)
    {P : JacobiSeries k (C ⊕ S)} (hP : P ∈ substantial k (Set.range Sum.inr)) :
    wick w (recolour k Sum.inl z * P) = z * wick w P := by
  have hz : recolour k Sum.inl z ∈ substantial k (Set.range (Sum.inr : S → C ⊕ S)) :=
    recolour_mem_substantial (T := ∅) Sum.inl (by rintro c ⟨s, hs⟩; simp at hs)
      (mem_substantial.mpr fun d => DiagramSpace.mem_substantialPart_empty _)
  refine GradedCompletion.ext fun n => ?_
  rw [component_wick_mul w hz hP (Nat.lt_succ_self (4 * n)) le_rfl, truncation_recolour, mul_comm,
    DiagramSpace.wick_mul_inl, DiagramSpace.degreeProj_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [degreeProj_truncation _ (show p.1 < 4 * n + 1 by omega),
    component_wick w hP (show 4 * p.2 < 4 * n + 1 by omega), mul_comm]

/-- **Gluing two sets of colours in turn is gluing both.** -/
theorem wick_wick [Fintype T] (wT : Sym2 T → k) (wS : Sym2 S → k)
    {X : JacobiSeries k ((C ⊕ T) ⊕ S)}
    (hX : recolour k (Equiv.sumAssoc C T S) X ∈ substantial k (Set.range Sum.inr)) :
    wick wT (wick wS X) =
      wick (DiagramSpace.blockWeight wT wS) (recolour k (Equiv.sumAssoc C T S) X) := by
  have hX' : X ∈ substantial k (Sum.inl '' Set.range Sum.inr ∪ Set.range Sum.inr) := by
    have h := recolour_mem_substantial (Equiv.sumAssoc C T S).symm
      (T' := (Sum.inl '' Set.range Sum.inr ∪ Set.range Sum.inr : Set ((C ⊕ T) ⊕ S))) ?_ hX
    · rwa [recolour_recolour_apply, Equiv.symm_comp_self, recolour_id_apply] at h
    · rintro (c | t | s) <;> simp
  refine GradedCompletion.ext fun n => ?_
  set N := 4 * (4 * n + 1) + 1 with hN
  rw [component_wick wT (wick_mem_substantial wS hX') (Nat.lt_succ_self (4 * n)),
    component_wick _ hX (show 4 * n < N by omega), truncation_recolour,
    show truncation (wick wS X) (4 * n + 1) = DiagramSpace.degreeTrunc k _ (4 * n + 1)
      (DiagramSpace.wick 0 wS (truncation X N)) from ?_,
    DiagramSpace.degreeProj_wick_degreeTrunc wT (Nat.lt_succ_self _)
      (DiagramSpace.wick_mem_substantialPart 0 wS (truncation_mem_substantialPart hX' N)),
    DiagramSpace.wick_wick_block]
  simp only [truncation, DiagramSpace.degreeTrunc, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi => component_wick wS
    (substantial_anti Set.subset_union_right hX') (by simp at hi; omega)

/-- **Gluing after a linear change of the glued colours of a series.** -/
theorem wick_mix_blockColours [Fintype C] [Fintype T] (U : S → T → k) (w : Sym2 T → k)
    {P : JacobiSeries k (C ⊕ S)} (hP : P ∈ substantial k (Set.range Sum.inr)) :
    wick w (mix (DiagramSpace.blockColours U) P) = wick (DiagramSpace.mixWeight U w) P := by
  have hmix : mix (DiagramSpace.blockColours U) P ∈ substantial k (Set.range Sum.inr) := by
    refine mix_mem_substantial _ ?_ hP
    rintro (c | s) hc d ⟨t, rfl⟩
    · simp [DiagramSpace.blockColours]
    · exact absurd ⟨s, rfl⟩ hc
  refine GradedCompletion.ext fun n => ?_
  rw [component_wick w hmix (Nat.lt_succ_self (4 * n)), component_wick _ hP (Nat.lt_succ_self _),
    truncation_mix, DiagramSpace.wick_mix_blockColours]

end JacobiSeries

end FiniteTypeFoundations

end
