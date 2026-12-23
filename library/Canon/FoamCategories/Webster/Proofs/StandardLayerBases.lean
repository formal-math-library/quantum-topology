/-
Bases of the layers of `T^λ` along its last red strand.
-/
import Canon.FoamCategories.Webster.Proofs.StandardTightness

/-!
# Bases of the layers at the last red strand

The diagrams of the choices of rank `q` under a triple form a basis of its layer of rank `q`, so
every `T^λ_ν` with a red strand is standardly stratified along the last one.  Between juxtaposed
triples of rank `q` the diagrams modulo lower rank keep the dimension of the two sides.

## Main statements

* `FloerLinks.Webster.choiceTerm_spans_and_free`: the bases, in the presentation by positions.
* `FloerLinks.Webster.hasLayerBases`: their existence.
* `FloerLinks.Webster.hasLastRedBases`: the bases of `T^λ`.
* `FloerLinks.Webster.finrank_between_mul_le`: the dimension of a corner of a stratum.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal corner gdim)
open scoped Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin (ℓ + 1) → I → ℕ) {ν : I →₀ ℕ}

/-- The vertical strands add up to one. -/
theorem sum_triple_e :
    ∑ w : Triple ν (ℓ + 1), TensorProductAlgebra.e P lam w = 1 :=
  (map_sum (ofStendhal P lam ν) _ _).symm.trans (by rw [StendhalAlgebra.sum_e P lam, map_one])

/-- The diagrams of the choices of rank `q` under `z` span the layer of rank `q` below `z`, freely
over their rows. -/
theorem choiceTerm_spans_and_free (q : ℕ) (z : Triple ν (ℓ + 1)) :
    (∀ (w : Triple ν (ℓ + 1)) (a b : TensorProductAlgebra P lam ν), tailLength w.1 = q →
      ∃ c : ChoiceIndex P lam q z → TensorProductAlgebra P lam ν,
        a * TensorProductAlgebra.e P lam w * b * TensorProductAlgebra.e P lam z -
          ∑ i, c i * choiceTerm P lam z i.1 ∈ layerIdeal P lam q) ∧
      ∀ c : ChoiceIndex P lam q z → TensorProductAlgebra P lam ν,
        ∑ i, c i * choiceTerm P lam z i.1 ∈ layerIdeal P lam q →
          ∀ i, c i * TensorProductAlgebra.e P lam (choiceRow P lam z i.1) ∈
            layerIdeal P lam q := by
  refine ⟨fun w a b hw => ?_, fun c hc => ?_⟩
  · obtain ⟨B, -, hB⟩ := exists_choiceSum_sub_mem P lam w z hw b
    refine ⟨fun s => a * ofStendhal P lam ν (StendhalAlgebra.e P lam w * B s *
      StendhalAlgebra.e P lam (choiceRow P lam z s.1)), ?_⟩
    simp only [mul_assoc a, ← Finset.mul_sum, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hB
  intro s
  have key : ∀ (w : Triple ν (ℓ + 1)) (i : ChoiceIndex P lam q z),
      TensorProductAlgebra.e P lam w * c i *
        TensorProductAlgebra.e P lam (choiceRow P lam z i.1) ∈ layerIdeal P lam q := by
    intro w
    have hrow : ∀ i : ChoiceIndex P lam q z, tailLength (choiceRow P lam z i.1).1 = q := fun i =>
      (choiceRow_spec P lam z i.1).1.1.trans i.2
    choose a ha using fun i : ChoiceIndex P lam q z =>
      exists_cochoiceSum_sub_mem P lam w (choiceRow P lam z i.1) (hrow i) (c i)
    choose μ hμ r hr hsum using fun p : CochoiceIndex P lam q w × ChoiceIndex P lam q z =>
      Submodule.mem_sup.1 (between_le_middle P lam _ _
        ((cochoiceRow_spec P lam w p.1.1).1.1.trans p.1.2) (hrow p.2)
        (mul_mem_between P lam (cochoiceRow P lam w p.1.1) (choiceRow P lam z p.2.1) (a p.2 p.1)))
    let m : LayerDomain P lam q w z := fun p => ⟨μ p, hμ p⟩
    have hdiff : ∀ i : ChoiceIndex P lam q z,
        TensorProductAlgebra.e P lam w * c i *
            TensorProductAlgebra.e P lam (choiceRow P lam z i.1) -
          ∑ j, cochoiceTerm P lam w j.1 * μ (j, i) ∈ layerIdeal P lam q := fun i => by
      rw [← sub_add_sub_cancel _ (∑ j : CochoiceIndex P lam q w, cochoiceTerm P lam w j.1 *
        (TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) * a i j *
          TensorProductAlgebra.e P lam (choiceRow P lam z i.1))), ← Finset.sum_sub_distrib]
      refine add_mem (ha i) (sum_mem fun j _ => ?_)
      rw [← mul_sub, ← hsum (j, i), add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (hr (j, i))
    have hm : layerMap P lam q w z m ∈ layerSpace P lam q := by
      have h1 : layerMap P lam q w z m =
          ∑ i, (∑ j, cochoiceTerm P lam w j.1 * μ (j, i)) * choiceTerm P lam z i.1 := by
        rw [layerMap_apply, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Finset.sum_mul, m]
      have h2 : TensorProductAlgebra.e P lam w *
          ∑ s, c s * choiceTerm P lam z s.1 =
            ∑ i, TensorProductAlgebra.e P lam w * c i *
              TensorProductAlgebra.e P lam (choiceRow P lam z i.1) * choiceTerm P lam z i.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_assoc _ (TensorProductAlgebra.e P lam _),
          (choiceTerm_fixed P lam z s.1).1, mul_assoc]
      rw [h1, ← sub_sub_cancel (TensorProductAlgebra.e P lam w *
        ∑ s, c s * choiceTerm P lam z s.1)
        (∑ i, (∑ j, cochoiceTerm P lam w j.1 * μ (j, i)) * choiceTerm P lam z i.1)]
      refine sub_mem (Ideal.mul_mem_left _ _ hc) ?_
      rw [h2, ← Finset.sum_sub_distrib]
      refine sum_mem fun i _ => ?_
      rw [← sub_mul]
      exact Ideal.mul_mem_right _ _ (hdiff i)
    have h0 := eq_zero_of_layerMap_mem P lam m hm
    intro i
    have hμ0 : ∀ j, μ (j, i) = 0 := fun j =>
      congrArg Subtype.val (congrFun h0 (j, i))
    simpa [hμ0] using hdiff i
  have hsplit : c s * TensorProductAlgebra.e P lam (choiceRow P lam z s.1) =
      ∑ w, TensorProductAlgebra.e P lam w * c (s) *
        TensorProductAlgebra.e P lam (choiceRow P lam z s.1) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_triple_e, one_mul]
  rw [hsplit]
  exact sum_mem fun w _ => key w s

/-- **The diagrams of the choices are bases of the layers.** -/
theorem hasLayerBases :
    Ranked.HasLayerBases (fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w)
      (fun w => tailLength w.1) (KLR.size ν + 1) := by
  intro q z
  set φ := (Fintype.equivFin (ChoiceIndex P lam q z)).symm
  obtain ⟨hspan, hfree⟩ := choiceTerm_spans_and_free P lam q z
  refine ⟨Fintype.card (ChoiceIndex P lam q z), fun s => choiceRow P lam z (φ s).1,
    fun s => choiceTerm P lam z (φ s).1, fun s => ⟨(choiceRow_spec P lam z _).1.1.trans (φ s).2,
      choiceTerm_fixed P lam z _⟩, fun w a b hw => ?_, fun c hc s => ?_⟩
  · obtain ⟨c, hc⟩ := hspan w a b hw
    exact ⟨fun s => c (φ s), by rwa [φ.sum_comp fun i => c i * choiceTerm P lam z i.1]⟩
  · have h := hfree (fun i => c (φ.symm i))
      (by rwa [← φ.sum_comp, Finset.sum_congr rfl fun s _ => by rw [φ.symm_apply_apply]]) (φ s)
    rwa [φ.symm_apply_apply] at h

/-- The dimension between two triples is at most the graded dimension at one. -/
theorem finrank_between_le {m : ℕ} (Λ : Fin m → I → ℕ) {ν : I →₀ ℕ} (t z : Triple ν m) :
    (Module.finrank k (between P Λ t z) : ℤ) ≤ totalHom (gdim P Λ t z) := by
  set S := (gdim P Λ t z).coeff.support
  have hle : between P Λ t z ≤ S.sup fun i => corner P Λ t z i := fun x hx => by
    obtain ⟨h1, h2⟩ := fixed_of_mem_between P Λ hx
    obtain ⟨S', f, rfl, hf⟩ := exists_sum_corner t z h1 h2
    refine sum_mem fun i _ => ?_
    by_cases hi : i ∈ S
    · exact Finset.le_sup (f := fun i => corner P Λ t z i) hi (hf i)
    · have h := TensorProductAlgebra.coeff_gdim P Λ t z i
      rw [Finsupp.notMem_support_iff.1 hi] at h
      have hbot := Submodule.finrank_eq_zero.1
        (show Module.finrank k (corner P Λ t z i) = 0 by exact_mod_cast h.symm)
      have hfi := hf i
      rw [hbot, Submodule.mem_bot] at hfi
      rw [hfi]
      exact zero_mem _
  rw [totalHom_eq_sum, Finsupp.sum,
    Finset.sum_congr rfl fun i _ => TensorProductAlgebra.coeff_gdim P Λ t z i, ← Nat.cast_sum,
    Nat.cast_le]
  exact (Submodule.finrank_mono hle).trans (finrank_finset_sup_le _ _)

/-- Every word has the choice that moves no strand. -/
theorem exists_choice_all {d : I → ℤ} {a : I → I → ℤ} {μ : I → ℤ} {A : Type*} [Monoid A]
    {word : ℕ → ℕ → A} {P₀ : ℕ} : ∀ bs : List I,
      ∃ c ∈ cutChoices d a μ word P₀ bs, c.sel = bs.reverse ∧ c.unsel = []
  | [] => ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  | b :: r => by
    obtain ⟨c, hc, h1, h2⟩ := exists_choice_all (word := word) (P₀ := P₀) r
    exact ⟨_, List.mem_flatMap.2 ⟨c, hc, List.mem_cons_self⟩, by simp [h1], h2⟩

/-- A middle keeps its full dimension modulo lower rank. -/
theorem middleBound_le_finrank {q : ℕ} (t' t : Triple ν (ℓ + 1)) (ht' : tailLength t'.1 = q)
    (ht : tailLength t.1 = q) :
    middleBound P lam t' t ≤
      Module.finrank k ((between P lam t' t).map (layerSpace P lam q).mkQ) := by
  obtain ⟨c, hc, hsel, hun⟩ := exists_choice_all (d := symmetriser D) (a := D.a)
    (μ := fun i => (redValue lam ℓ i : ℤ)) (word := (stendhalCutSetting P lam ν).upWord)
    (P₀ := (leftPart t.1).length) (tailBlock t.1)
  have hc' : c ∈ lastChoices P lam t := hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
  obtain ⟨c, hc₀, hsel', hun'⟩ := exists_choice_all (d := symmetriser D) (a := D.a)
    (μ := fun i => (redValue lam ℓ i : ℤ)) (word := (stendhalCutSetting P lam ν).op.upWord)
    (P₀ := (leftPart t'.1).length) (tailBlock t'.1)
  have hc₀' : c ∈ lastCochoices P lam t' := hc₀
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₀'
  obtain ⟨hz, hzl, -, -, hzn⟩ := exists_leftPart t
  obtain ⟨hw, hwl, -, -, -⟩ := exists_leftPart t'
  let i₀ : ChoiceIndex P lam q t := ⟨⟨i, hi⟩, by
    show (lastChoices P lam t)[i].sel.length = q
    rw [hsel, List.length_reverse, hzl, ht]⟩
  let j₀ : CochoiceIndex P lam q t' := ⟨⟨j, hj⟩, by
    show (lastCochoices P lam t')[j].sel.length = q
    rw [hsel', List.length_reverse, hwl, ht']⟩
  have hrow : choiceRow P lam t i₀.1 = t := Triple.ext (by
    obtain ⟨-, h1, h2⟩ := (choiceRow_spec P lam t i₀.1).1
    obtain ⟨h, -⟩ := exists_leftPart (choiceRow P lam t i₀.1)
    rw [h1, h2] at h
    rw [h]
    simpa [i₀, hsel, hun] using hz.symm)
  have hrow' : cochoiceRow P lam t' j₀.1 = t' := Triple.ext (by
    obtain ⟨-, h1, h2⟩ := (cochoiceRow_spec P lam t' j₀.1).1
    obtain ⟨h, -⟩ := exists_leftPart (cochoiceRow P lam t' j₀.1)
    rw [h1, h2] at h
    rw [h]
    simpa [j₀, hsel', hun'] using hw.symm)
  have hθ : choiceTerm P lam t i₀.1 = TensorProductAlgebra.e P lam t := by
    rw [choiceTerm, show (lastChoices P lam t)[i₀.1].word = 1 from
      word_eq_one_of_unsel_eq_nil _ hc hun, one_mul]
    rfl
  have hφ : cochoiceTerm P lam t' j₀.1 = TensorProductAlgebra.e P lam t' := by
    rw [cochoiceTerm, show (lastCochoices P lam t')[j₀.1].word = 1 from
      word_eq_one_of_unsel_eq_nil _ hc₀ hun', MulOpposite.unop_one, mul_one]
    rfl
  have hdim := (layerMap_tight P lam (q := q) (w := t') (z := t)
    (by omega)).2.2 (j₀, i₀)
  dsimp only at hdim
  rw [hrow, hrow'] at hdim
  rw [← hdim, Nat.cast_le]
  have hdis : ∀ x ∈ midSpace P lam t' t, x ∈ layerSpace P lam q → x = 0 := fun x hx hxJ => by
    have hx' : x ∈ midSpace P lam (cochoiceRow P lam t' j₀.1) (choiceRow P lam t i₀.1) := by
      rwa [hrow, hrow']
    have hval : layerMap P lam q t' t (Pi.single (j₀, i₀) ⟨x, hx'⟩) = x := by
      rw [layerMap_apply, Finset.sum_eq_single (j₀, i₀) (fun p _ hp => by simp [hp]) (by simp)]
      simp only [Pi.single_eq_same, hθ, hφ]
      obtain ⟨h1, h2⟩ := fixed_of_mem_between P lam (midSpace_le_between P lam t' t hx)
      rw [h1, h2]
    have h0 := eq_zero_of_layerMap_mem P lam _ (hval.symm ▸ hxJ)
    rw [← hval, h0, map_zero]
  refine le_trans ?_ (Submodule.finrank_mono (Submodule.map_mono (midSpace_le_between P lam t' t)))
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  rw [← LinearMap.ker_eq_bot]
  exact eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 (Subtype.ext (hdis x.1 x.2
    ((Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hx))))

/-- **The corners of a stratum have the dimension of the two sides.** -/
theorem finrank_between_mul_le {ν₁ ν₂ : I →₀ ℕ} (u' u : Triple ν₁ ℓ) (c' c : Triple ν₂ 1)
    (hc' : IsLastBlock ν₂ c') (hc : IsLastBlock ν₂ c) :
    Module.finrank k (between P (fun a => lam (Fin.castAdd 1 a)) u' u) *
        Module.finrank k (between P (fun b => lam (Fin.natAdd ℓ b)) c' c) ≤
      Module.finrank k ((between P lam (u'.append c') (u.append c)).map
        (layerSpace (ν := ν₁ + ν₂) P lam (KLR.size ν₂)).mkQ) := by
  have hblack : ∀ c : Triple ν₂ 1, IsLastBlock ν₂ c →
      ∃ S : List I, c.1 = none :: S.map some ∧ S.length = KLR.size ν₂ := fun c hc => by
    obtain ⟨h, -, -, hN, -⟩ := exists_leftPart c
    rcases hh : leftPart c.1 with _ | ⟨p, l⟩
    · rw [hh, List.nil_append] at h
      rw [hh] at hN
      refine ⟨_, h, ?_⟩
      rw [List.length_reverse, (exists_leftPart c).2.1]
      simp at hN
      omega
    · have h0 := (exists_leftPart c).2.2.1
      rw [IsLastBlock, h, hh] at hc
      simp at hc
      subst hc
      rw [hh] at h0
      simp [redCount] at h0
  obtain ⟨S', hS', hlen'⟩ := hblack c' hc'
  obtain ⟨S, hS, hlen⟩ := hblack c hc
  have hparts : ∀ (u : Triple ν₁ ℓ) (c : Triple ν₂ 1) (S : List I), c.1 = none :: S.map some →
      (tailBlock (u.append c).1).reverse = S ∧ tailLength (u.append c).1 = S.length ∧
        leftPart (u.append c).1 = u.1 := fun u c S h => by
    obtain ⟨h1, h2, h3⟩ := tailBlock_eq u.1 S.reverse
    rw [List.reverse_reverse, ← h, ← Triple.append_val] at h1 h2 h3
    exact ⟨by rw [h1, List.reverse_reverse], by rw [h2, List.length_reverse], h3⟩
  obtain ⟨a1, a2, a3⟩ := hparts u' c' S' hS'
  obtain ⟨b1, b2, b3⟩ := hparts u c S hS
  have h := middleBound_le_finrank P lam (u'.append c') (u.append c) (a2.trans hlen')
    (b2.trans hlen)
  rw [middleBound, a1, a3, b1, b3, map_mul,
    blockDim_eq_gdim (fun b => lam (Fin.natAdd ℓ b))
      (funext fun b => by rw [Subsingleton.elim b 0]; rfl) c' c hS' hS,
    ← gdim_eq_layerCount u'.1 ℓ (fun a => lam (Fin.castAdd 1 a)) ν₁ u' u rfl _ fun m =>
      funext fun i => redValue_fin (lam := lam) (m' := m.castSucc) rfl i] at h
  rw [← Nat.cast_le (α := ℤ), Nat.cast_mul, mul_comm]
  exact (mul_le_mul (finrank_between_le P _ c' c) (finrank_between_le P _ u' u)
    (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (finrank_between_le P _ c' c))).trans h

section transfer

variable {C : _root_.QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}

/-- **Bases of the layers of `T^λ` along the last red strand.** -/
theorem hasLastRedBases (hQ : _root_.KLR.IsParameterPolynomials C Q) (ν : Multiset I) :
    HasLastRedBases Q lam ν := by
  have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
  refine hasLastRedBases_of_other hQ hν ?_
  rw [show Multiset.card ν + 1 = Canon.KLR.size (Multiset.toFinsupp ν) + 1 by
    rw [Canon.KLR.size, hν]]
  exact hasLayerBases hQ.toOther lam

end transfer

end FloerLinks.Webster

end
