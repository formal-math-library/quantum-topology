/-
The leading value of the standard pair.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks

/-!
# The leading value of the standard pair

The value of a composite with the difference of a pair is, in internal degree one, the
coefficient of the pair times the tripod read through the linking of the upper class, and this
reading is an integral multiple of the tripod: the linking is an integer combination of wirings,
and a wired tripod is zero or a signed tripod.  Surgeries along Y-graphs factor through the
standard pair and delta steps through the Borromean pair, so each coefficient is an integral
multiple of the other: as that of the Borromean pair is a sign, so is that of the standard pair.

## Main results

* `FiniteTypeFoundations.exists_pairValue_standard`: the difference of the values of the standard
  pair starts with the tripod or its negative.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord Matrix TangleB
open Autonomous.WordCat (Slab)

/-- Exchanging the colours of two legs of a tripod changes the sign, by AS. -/
theorem of_tripod_comp_swap {C : Type} (col : Fin 3 → C) {i j : Fin 3} (h : i ≠ j) :
    DiagramSpace.of ℚ Diagram.tripod (col ∘ Equiv.swap i j) =
      -DiagramSpace.of ℚ Diagram.tripod col := by
  have e : ∀ i j : Fin 3, ∀ x, (Diagram.tripod.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.refl (Fin 3))) (Equiv.swap i j))).pair x =
      (Diagram.tripod.conj (Equiv.swap (Sum.inl (0, i)) (Sum.inl (0, j)))).pair x := by
    decide
  rw [← DiagramSpace.of_swap_slots Diagram.tripod col 0 h, ← Diagram.ext (e i j)]
  exact (DiagramSpace.of_map Diagram.tripod (Equiv.refl (Fin 1)) (Equiv.swap i j)
    (col ∘ Equiv.swap i j) col fun _ => rfl).symm

/-- A graph with one vertex and without struts on the three colours is an integral multiple of
the tripod. -/
theorem of_mem_zmultiples_tripod {m : ℕ} (G : Diagram (Fin 1) (Fin m))
    (col : Fin m → Fin 3 ⊕ Fin 0) (hG : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s) :
    DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ 2 ∧
      DiagramSpace.of ℚ G col ∈ AddSubgroup.zmultiples
        (DiagramSpace.of ℚ Diagram.tripod (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 0)) := by
  classical
  by_cases hloop : ∃ i j, G.pair (Sum.inl (0, i)) = Sum.inl (0, j)
  · obtain ⟨i, j, h⟩ := hloop
    rw [of_eq_zero_of_loop G col h]
    exact ⟨zero_mem _, zero_mem _⟩
  push Not at hloop
  have hslot : ∀ i, ∃ l, G.pair (Sum.inl (0, i)) = Sum.inr l := fun i => by
    rcases hl : G.pair (Sum.inl (0, i)) with ⟨w, j⟩ | l
    · obtain rfl := Subsingleton.elim w 0
      exact absurd hl (hloop i j)
    · exact ⟨l, rfl⟩
  choose σ hσ using hslot
  have hbij : Function.Bijective σ := by
    refine ⟨fun i j e => ?_, fun l => ?_⟩
    · simpa using G.pair.injective ((hσ i).trans ((congrArg Sum.inr e).trans (hσ j).symm))
    · obtain ⟨⟨w, i⟩, hs⟩ := hG l
      obtain rfl := Subsingleton.elim w 0
      exact ⟨i, Sum.inr_injective ((hσ i).symm.trans (by rw [← hs, G.pair_pair]))⟩
  let e := Equiv.ofBijective σ hbij
  have hmap : Diagram.tripod.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.refl (Fin 3))) e) = G := by
    refine Diagram.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.refl (Fin 3))) e).surjective x
    rw [Diagram.map_pair_apply]
    rcases x with ⟨w, i⟩ | i
    · obtain rfl := Subsingleton.elim w 0
      exact (hσ i).symm
    · exact ((congrArg G.pair (hσ i)).symm.trans (G.pair_pair _)).symm
  have hof : DiagramSpace.of ℚ G col = DiagramSpace.of ℚ Diagram.tripod (col ∘ e) := by
    rw [← hmap]
    exact DiagramSpace.of_map _ _ e (col ∘ e) col fun _ => rfl
  rw [hof]
  refine ⟨DiagramSpace.of_mem_degreePart _ _ rfl, ?_⟩
  by_cases hinj : Function.Injective (col ∘ e)
  · let p : Fin 3 → Fin 3 := fun i => ((col ∘ e) i).elim id Fin.elim0
    have hp : ∀ i, Sum.inl (p i) = (col ∘ e) i := fun i => by
      rcases hx : (col ∘ e) i with x | x
      · exact congrArg Sum.inl (by simp only [p, hx, Sum.elim_inl, id_eq])
      · exact x.elim0
    have hpinj : Function.Injective p := fun i j e' =>
      hinj ((hp i).symm.trans ((congrArg Sum.inl e').trans (hp j)))
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), col ∘ e = Sum.inl ∘ π :=
      ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj), funext fun i => (hp i).symm⟩
    rw [hπ]
    clear hπ hp
    induction π using Equiv.Perm.swap_induction_on' with
    | one => exact AddSubgroup.mem_zmultiples _
    | mul_swap π i j hij ih =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, of_tripod_comp_swap _ hij]
      exact neg_mem ih
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    have h := of_tripod_comp_swap (col ∘ e) hne
    rw [show (col ∘ e) ∘ Equiv.swap i j = col ∘ e from funext fun x => by
      by_cases hi : x = i
      · subst hi; simpa using hij.symm
      by_cases hj : x = j
      · subst hj; simpa using hij
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]] at h
    rw [show DiagramSpace.of ℚ Diagram.tripod (col ∘ e) = 0 by
      linear_combination (norm := module) (2⁻¹ : ℚ) • h]
    exact zero_mem _

/-- The tripod series is not zero. -/
theorem tripodTsA_val_ne_zero : tripodTsA.1 ≠ 0 := by
  intro h
  have h2 := congrArg (GradedCompletion.component _ 2) h
  simp only [tripodTsA, map_zero, GradedCompletion.component_ofHomogeneous, if_pos] at h2
  have h' := congrArg (DiagramSpace.crossEval ℚ
    fun (c : Fin 3 ⊕ Fin 0) a => if c = Sum.inl a then (1 : ℚ) else 0) h2
  rw [map_zero, DiagramSpace.crossEval_tripod, Finset.sum_eq_single id] at h'
  · simp [epsilon, epsilonInt_zero_one_two] at h'
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ l)
      (if_neg fun e => hl (Sum.inl_injective e).symm), zero_mul]
  · exact fun hm => absurd (Finset.mem_univ _) hm

section

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) (hΦ' : IsGroupLike Φ)
  {z : LagrangianClass 3 0 → TsA ℚ 3 0} (hz : ∀ c, IsLMOValue Φ tripleWord 1 c.1 (z c))

/-- The part of internal degree one of the values, on combinations of classes. -/
abbrev degreeOneMap (z : LagrangianClass 3 0 → TsA ℚ 3 0) :
    ClassSpan 3 0 →ₗ[ℚ] JacobiSeries ℚ (ArcIndex 3 0) :=
  Finsupp.linearCombination ℚ fun c => JacobiSeries.iDegreePart ℚ _ 1 (z c).1

include hΦ hΦ' hz

/-- The value of a composite with juxtaposed differences of a pair is the composite of the
values. -/
theorem degreeOneMap_compL_pairPower (P Q : LagrangianClass 3 0) {k : ℕ}
    (R : LagrangianClass 3 (0 + 3 * k)) {zR : TsA ℚ 3 (0 + 3 * k)}
    (hR : IsLMOValue Φ tripleWord (pairsWord 1 k) R.1 zR) :
    degreeOneMap z (compL (classVec R) (pairPower P Q 0 k)) =
      JacobiSeries.iDegreePart ℚ _ 1 (TsA.comp (∑ p : Finset (Fin k),
        ((-1 : ℚ) ^ p.card) • idTensorPairValue (z P) (z Q) 0 k p) zR).1 := by
  obtain ⟨-, huniq, hcomp, hid⟩ := lmoValueLaws hΦ hΦ'
  have hval : ∀ p : Finset (Fin k), z (LagrangianClass.comp R (idTensorPair P Q 0 k p)) =
      TsA.comp (idTensorPairValue (z P) (z Q) 0 k p) zR := fun p =>
    huniq (w := tripleWord) (v := 1) rfl rfl _ _ _ (hz _)
      (hcomp rfl (length_pairsWord rfl k) rfl _ _ _ _ hR
        (isLMOValue_idTensorPair (hid rfl) (hz P) (hz Q) k p))
  simp only [pairPower_eq_sum, map_sum, map_smul, compL_single, TsA.sum_smul_comp]
  rw [Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [hval]

/-- The composite with one difference of a pair has in internal degree one the coefficient of
the pair times the tripod read through the class. -/
theorem degreeOneMap_compL_pairPower_one (hL : LinkingCalculus) {P Q : LagrangianClass 3 0} {a : ℚ}
    (ha : degreeOneMap z (pairVec P Q) = a • tripodTsA.1) (R : LagrangianClass 3 (0 + 3 * 1))
    {zR : TsA ℚ 3 (0 + 3 * 1)} (hR : IsLMOValue Φ tripleWord (pairsWord 1 1) R.1 zR) :
    degreeOneMap z (compL (classVec R) (pairPower P Q 0 1)) =
      a • JacobiSeries.iDegreePart ℚ _ 1 (TsA.comp (tripodsValue 0 1) zR).1 := by
  rw [degreeOneMap_compL_pairPower hΦ hΦ' hz P Q R hR]
  have h1 : JacobiSeries.iDegreePart ℚ _ 1 ((z P).1 - (z Q).1) = a • tripodTsA.1 := by
    simpa using ha
  have h0 := hL.pairValues_sub_mem_iFilter (fun _ _ c L y hc hy =>
    sub_expStruts_mem_iFilter_of_isLMOValue hΦ hΦ' (readsLinking hΦ hΦ') c L y hc hy) (hz P) (hz Q)
  have hS := alternatingSum_sub_tripods_mem h0 (sub_smul_tripod_mem_iFilter (d := z P - z Q) h0 h1)
    0 1
  have h2 := TsA.iFilter_comp (b := 0) hS (y := zR) (by simp [JacobiSeries.iFilter])
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at h2
  have h3 := h2 1 (by norm_num)
  simp only [TsA.comp] at h3 ⊢
  simpa [sub_eq_zero] using h3

/-- The values in internal degree one vanish on the second step of the filtration by a pair. -/
theorem degreeOneMap_eq_zero_of_mem (hL : LinkingCalculus) (P Q : LagrangianClass 3 0)
    {x : ClassSpan 3 0} (hx : x ∈ pairFiltration P Q 3 0 2) : degreeOneMap z x = 0 := by
  obtain ⟨hex, -, -, -⟩ := lmoValueLaws hΦ hΦ'
  obtain ⟨u, rfl⟩ := hx
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single R r =>
    rw [← Finsupp.smul_single_one R r, map_smul, map_smul, LinearMap.flip_apply]
    obtain ⟨zR, hR⟩ := hex (g := 3) (f := 0 + 3 * 2) (w := tripleWord)
      rfl (length_pairsWord (v := 1) rfl 2) R
    rw [degreeOneMap_compL_pairPower hΦ hΦ' hz P Q R hR]
    have h0 := hL.pairValues_sub_mem_iFilter (fun _ _ c L y hc hy =>
      sub_expStruts_mem_iFilter_of_isLMOValue hΦ hΦ' (readsLinking hΦ hΦ') c L y hc hy)
      (hz P) (hz Q)
    have h := TsA.iFilter_comp (b := 0) (alternatingSum_mem_iFilter h0 0 2) (y := zR)
      (by simp [JacobiSeries.iFilter])
    simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at h
    rw [h 1 (by norm_num), smul_zero]

/-- **The tripod read through a class is an integral multiple of the tripod**, tested with a pair
whose calculus is known and whose coefficient is not zero. -/
theorem iDegreePart_tripodsValue_comp_mem {E B : LagrangianClass 3 0} (hP : PairCalculus E B)
    {a : ℚ} (ha0 : a ≠ 0) (ha : degreeOneMap z (pairVec E B) = a • tripodTsA.1)
    (R : LagrangianClass 3 (0 + 3 * 1))
    {zR : TsA ℚ 3 (0 + 3 * 1)} (hR : IsLMOValue Φ tripleWord (pairsWord 1 1) R.1 zR) :
    JacobiSeries.iDegreePart ℚ _ 1 (TsA.comp (tripodsValue 0 1) zR).1 ∈
      AddSubgroup.zmultiples tripodTsA.1 := by
  classical
  obtain ⟨hex, -, -, -⟩ := lmoValueLaws hΦ hΦ'
  -- the values read the quotient by the second step
  let ψ := Submodule.liftQ (pairFiltration E B 3 0 2) (degreeOneMap z) fun x hx =>
    LinearMap.mem_ker.mpr (degreeOneMap_eq_zero_of_mem hΦ hΦ' hz hP.linking E B hx)
  have hψ : ∀ {D : Matrix (LeafIndex 3 0 1) (LeafIndex 3 0 1) ℤ} {T : LagrangianClass 3 (0 + 3 * 1)}
      {zT : TsA ℚ 3 (0 + 3 * 1)}, T.HasLinking (D.submatrix leafArc.symm leafArc.symm) →
      IsLMOValue Φ tripleWord (pairsWord 1 1) T.1 zT →
      ψ (leafValue E B D) = a • JacobiSeries.iDegreePart ℚ _ 1
        (TsA.comp (tripodsValue 0 1) zT).1 := fun hT hzT => by
    rw [hP.leafValue_eq hT]
    exact degreeOneMap_compL_pairPower_one hΦ hΦ' hz hP.linking ha _ hzT
  let Γ : AddSubgroup (ClassSpan 3 0 ⧸ pairFiltration E B 3 0 2) :=
    (AddSubgroup.zmultiples (a • tripodTsA.1)).comap ψ.toAddMonoidHom
  obtain ⟨A, C, hC, hAC⟩ := hP.linking.shape R
  let D := (fromBlocks 0 A Aᵀ C).submatrix (leafArc (g := 3) (f := 0) (k := 1)) leafArc
  have hD : IsLeafData D :=
    ⟨(Matrix.isSymm_zero.fromBlocks rfl hC).submatrix _, fun _ _ => rfl⟩
  have hle : leafValue E B D ∈ Γ := by
    refine (AddSubgroup.closure_le Γ).mpr ?_ (hP.leafValue_mem_closure hD)
    rintro _ ⟨m, G, col, hG, rfl⟩
    have hG' : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s := fun l => by
      rcases hl : G.pair (Sum.inr l) with s | l'
      · exact ⟨s, rfl⟩
      · exact absurd ⟨trivial, trivial⟩ (hG l l' hl)
    have hL0 : D.submatrix Sum.inl Sum.inl =
        (0 : Matrix (ArcIndex 3 0) (ArcIndex 3 0) ℤ) := by
      ext (x | x) (y | y) <;> first | exact hD.top x y | exact x.elim0 | exact y.elim0
    rw [hL0]
    have hW : IsLeafData (wiringData (0 : Matrix (ArcIndex 3 0) (ArcIndex 3 0) ℤ) G col) :=
      isLeafData_partnerData Matrix.isSymm_zero (fun _ _ => rfl) (wiringPartner_mutual G col)
    obtain ⟨T, hT⟩ := hP.exists_hasLinking hW
    obtain ⟨zT, hzT⟩ := hex (g := 3) (f := 0 + 3 * 1) (w := tripleWord)
      rfl (length_pairsWord (v := 1) rfl 1) T
    obtain ⟨hdeg, n, hn⟩ := of_mem_zmultiples_tripod G col hG'
    refine ⟨n, ?_⟩
    show n • (a • tripodTsA.1) = ψ _
    rw [hψ hT hzT]
    have hy : JacobiSeries.expStruts ℚ (leafStruts (wiringData
        (0 : Matrix (ArcIndex 3 0) (ArcIndex 3 0) ℤ) G col)) ∈ topSubstantial ℚ 3 (0 + 3 * 1) :=
      expStruts_mem_topSubstantial _ fun x y => by
        have htop : ∀ x : Fin 3, (leafArc (f := 0) (k := 1)).symm (Sum.inl x) =
            Sum.inl (Sum.inl x) := fun x => leafArc.symm_apply_eq.mpr (leafArc_top x).symm
        simp [leafStruts, htop, hW.top]
    have h := TsA.iFilter_comp (tripodsValue_mem_iFilter 0 1) (y := zT - ⟨_, hy⟩) (b := 1)
      (sub_expStruts_mem_iFilter_of_isLMOValue hΦ hΦ' (readsLinking hΦ hΦ') T _ zT hT hzT)
    simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at h
    rw [← sub_add_cancel zT ⟨_, hy⟩, TsA.comp_add, Submodule.coe_add, map_add, h 1 (by norm_num),
      zero_add, tripodsValue_comp (L₀ := 0) G col hG' hdeg hy, Matrix.map_zero _ Int.cast_zero,
      smul_zero, LMOExamples.expStruts_zero, one_mul,
      JacobiSeries.iDegreePart_ofHomogeneous_of, if_pos (Nat.card_fin 1), smul_comm]
    refine congrArg (a • ·) ?_
    simp only [tripodTsA]
    rw [← map_zsmul]
    exact congrArg _ (Subtype.ext hn)
  obtain ⟨n, hn⟩ := hle
  refine ⟨n, smul_right_injective _ ha0 ?_⟩
  change n • (a • tripodTsA.1) = ψ _ at hn
  rw [hψ (D := D) (by simpa [D, Matrix.submatrix_submatrix] using hAC) hR, smul_comm] at hn
  exact hn

end

/-- **The standard pair starts with the tripod or its negative.**

Route: the published proof cites the calculus of claspers for the value of a surgery along a
Y-graph.  Here the coefficient of the standard pair and that of the Borromean pair are integral
multiples of each other, as surgeries along Y-graphs factor through the first
(`surgeriesFactor_pair`) and delta steps through the second
(`exists_pairCalculus_deltaStep`), and the second is a sign. -/
theorem exists_pairValue_standard (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (hΦ : IsAssociator ℚ Φ) (hΦ' : IsGroupLike Φ) :
    ∃ c : ℤˣ, ∀ zE zY : TsA ℚ 3 0, IsLMOValue Φ tripleWord 1 pairE.1 zE →
      IsLMOValue Φ tripleWord 1 pairY.1 zY →
      JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zY.1) = ((c : ℤ) : ℚ) • tripodTsA.1 := by
  classical
  obtain ⟨hex, huniq, hcomp, hid⟩ := lmoValueLaws hΦ hΦ'
  choose z hz using hex (g := 3) (f := 0) (w := tripleWord) (v := 1) rfl rfl
  have hL : LinkingCalculus := linkingCalculus
  have hfac : SurgeriesFactor pairE pairY := surgeriesFactor_pair
  obtain ⟨E, B, hP, hdelta, c₀, hval⟩ := exists_pairCalculus_deltaStep Φ hΦ hΦ'
  -- the coefficient of the Borromean pair is a sign
  have hc₀ : degreeOneMap z (pairVec E B) = ((c₀ : ℤ) : ℚ) • tripodTsA.1 := by
    simpa using hval (z E) (z B) (hz E) (hz B)
  have hc₀0 : ((c₀ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr c₀.ne_zero
  have step : ∀ {P Q : LagrangianClass 3 0} {a : ℚ},
      degreeOneMap z (pairVec P Q) = a • tripodTsA.1 → ∀ R : LagrangianClass 3 (0 + 3 * 1),
        degreeOneMap z (compL (classVec R) (pairPower P Q 0 1)) ∈
          AddSubgroup.zmultiples (a • tripodTsA.1) := fun {P Q a} ha R => by
    obtain ⟨zR, hR⟩ := hex (g := 3) (f := 0 + 3 * 1) (w := tripleWord)
      rfl (length_pairsWord (v := 1) rfl 1) R
    obtain ⟨n, hn⟩ := iDegreePart_tripodsValue_comp_mem hΦ hΦ' hz hP hc₀0 hc₀ R hR
    rw [degreeOneMap_compL_pairPower_one hΦ hΦ' hz hL ha R hR, ← hn]
    exact ⟨n, smul_comm n a tripodTsA.1⟩
  -- the standard pair is joined by delta steps
  obtain ⟨n, hn⟩ : pairVec pairE pairY ∈ (AddSubgroup.zmultiples
      (((c₀ : ℤ) : ℚ) • tripodTsA.1)).comap (degreeOneMap z).toAddMonoidHom :=
    sub_mem_of_hasLinking (fun h hx hy => by
      rcases hdelta h hx hy with rfl | ⟨X, e⟩
      · rw [sub_self]
        exact zero_mem _
      · rw [AddSubgroup.mem_comap, ← e]
        exact step hc₀ X) (hL.hasLinking_zero pairE) (hL.hasLinking_zero pairY)
  have ha : degreeOneMap z (pairVec pairE pairY) = ((n * c₀ : ℤ) : ℚ) • tripodTsA.1 := by
    rw [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul]
    exact hn.symm
  -- the Borromean pair is joined by surgeries along Y-graphs
  let Δ : AddSubgroup (ClassSpan 3 0) := (AddSubgroup.zmultiples
    (((n * c₀ : ℤ) : ℚ) • tripodTsA.1)).comap (degreeOneMap z).toAddMonoidHom
  have hreach : ∀ x, Relation.ReflTransGen (fun a b : CobordismClass 3 0 => ∃ M N : Cobordism 3 0,
      Quot.mk _ M = a ∧ Quot.mk _ N = b ∧ M.IsYGraphSurgery N) E.1 x →
      ∀ d : LagrangianClass 3 0, d.1 = x → classVec E - classVec d ∈ Δ := by
    intro x hx
    induction hx with
    | refl =>
      intro d hd
      obtain rfl : d = E := Subtype.ext hd
      rw [sub_self]
      exact zero_mem _
    | @tail y w hy hstep ih =>
      intro d hd
      obtain ⟨M, N, hM, hN, hMN⟩ := hstep
      let m : LagrangianClass 3 0 := ⟨y, exists_isLagrangian_of_reflTransGen hy E.2⟩
      let a : yGraphClass m := ⟨m, Relation.EqvGen.refl _⟩
      let b : yGraphClass m := ⟨d, Relation.EqvGen.rel _ _ ⟨M, N, hM, hN.trans hd.symm, hMN⟩⟩
      obtain ⟨R, W, hW, hsum⟩ := hfac m 1 _
        (single_sub_single_mem_surgeryBrackets (a := a) (b := b) hM (hN.trans hd.symm) hMN)
      have hmd : classVec m - classVec d =
          compL (classVec R) (pairPower pairE pairY 0 1) := by
        have h := congrArg (ofYClass m) hsum
        have e : ∀ p : Finset (Fin 1),
            ofYClass m (((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1) = ((-1 : ℚ) ^ p.card) •
              classVec (LagrangianClass.comp R (idTensorPair pairE pairY 0 1 p)) :=
          fun p => by rw [map_smul, ← hW]; simp [ofYClass]
        rw [map_sub, map_sum, Finset.sum_congr rfl fun p _ => e p] at h
        rw [pairPower_eq_sum, map_sum]
        simpa only [map_smul, compL_single, ofYClass, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, a, b] using h
      have h2 : classVec m - classVec d ∈ Δ := by
        rw [AddSubgroup.mem_comap, hmd]
        exact step ha R
      simpa using add_mem (ih m rfl) h2
  obtain ⟨n', hn'⟩ := hreach B.1 (hL.reach (hL.hasLinking_zero E) (hL.hasLinking_zero B)) B rfl
  have hunit : (n' * n) * (c₀ : ℤ) = c₀ := by
    have h : n' • (((n * c₀ : ℤ) : ℚ) • tripodTsA.1) = ((c₀ : ℤ) : ℚ) • tripodTsA.1 :=
      hn'.trans hc₀
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul] at h
    have := smul_left_injective ℚ tripodTsA_val_ne_zero h
    rw [mul_assoc]
    exact_mod_cast this
  have hn1 : IsUnit n :=
    IsUnit.of_mul_eq_one n' (by
      rw [mul_comm]
      exact mul_right_cancel₀ c₀.ne_zero (hunit.trans (one_mul _).symm))
  refine ⟨hn1.unit * c₀, fun zE zY hzE hzY => ?_⟩
  obtain rfl := huniq (w := tripleWord) (v := 1) rfl rfl pairE _ _ hzE (hz pairE)
  obtain rfl := huniq (w := tripleWord) (v := 1) rfl rfl pairY _ _ hzY (hz pairY)
  simpa using ha

end FiniteTypeFoundations

end
