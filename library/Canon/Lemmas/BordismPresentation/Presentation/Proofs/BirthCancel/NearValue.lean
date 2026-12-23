/-
The value of surgery across a cancelling pair.
-/
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.BirthCancel.El
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Family
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.NearValue
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueBand

/-!
# The value across a cancelling pair

A Morse function and the one with a cancelling pair inserted have the same value: perturbed by
the same small bumps at the common critical points, which lie off the band of the pair, they
differ in the band alone, and there the value of the two pieces is that of the diffeomorphism.

## Main results

* `BordismPresentation.Surgery.Rules.eq_of_hasValue_band`: the values in the band.
* `BordismPresentation.Surgery.Rules.nearValue_iff_of_isCancellingPair`: the values.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

universe v u

variable {L M A B : ClosedOrientedManifold 2} {W : BordismB L M} {a b c η : ℝ} {k : ℕ}
  {G G' : W.carrier → ℝ} {p q : W.carrier}

/-- Bumps at the points of a finite set, with disjoint supports and vanishing near the ends,
form a bump system of a function with those critical points. -/
theorem isBumpSystem_of_bumps {f : W.carrier → ℝ} {n : ℕ} {x : Fin n → W.carrier}
    (hx : Injective x) (hC : range x = {y | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f y})
    {φ : W.carrier → W.carrier → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ : ∀ i, ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ (φ (x i)) ∧ φ (x i) =ᶠ[𝓝 (x i)] 1 ∧
      ∀ y ∈ W.collarNhd ε, φ (x i) y = 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (φ (x i))) (tsupport (φ (x j)))) :
    IsBumpSystem W f x fun i => φ (x i) := by
  refine ⟨hx, hC, fun i => (hφ i).1, fun i => (hφ i).2.1, fun i j hij => ?_, ε, hε, fun i =>
    ⟨fun r hr => (hφ i).2.2 _ (Or.inl ⟨r, hr, rfl⟩),
      fun r hr => (hφ i).2.2 _ (Or.inr ⟨r, hr, rfl⟩)⟩⟩
  refine notMem_tsupport_iff_eventuallyEq.1 fun hi => Set.disjoint_left.1 (hdis i j hij) hi
    (subset_tsupport _ ?_)
  rw [mem_support, (hφ j).2.1.self_of_nhds]
  exact one_ne_zero

namespace Rules

variable {D : Type u} [Category.{v} D] (R : Rules D)

variable {V : BordismB A B} {j : V.carrier → W.carrier}

/-- In the band of a cancelling pair the value of the function without critical points is that
of the function with the pair. -/
theorem eq_of_hasValue_band (hG : IsMorseFunctionOn W G a b)
    (hG' : IsMorseFunctionOn W G' a b) (hpair : IsCancellingPair (𝓡∂ (2 + 1)) G G' p q c η k)
    (hV : IsPart W G (c - η) (c + η) V j) (hV' : IsPart W G' (c - η) (c + η) V j)
    {w w' : R.obj A ⟶ R.obj B} (hw : R.HasValue V (G ∘ j) (c - η) (c + η) w)
    (hw' : R.HasValue V (G' ∘ j) (c - η) (c + η) w') : w = w' := by
  obtain ⟨hm, hcrit⟩ := hV.isMorseFunctionOn hG
  obtain ⟨hm', hcrit'⟩ := hV'.isMorseFunctionOn hG'
  have hdiff := hV'.diffeoClasses_of_isCancellingPair hG hpair
  have h0 : {v | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (G ∘ j) v} = ∅ :=
    eq_empty_of_forall_notMem fun v hv => hpair.regular _ (hV.apply_mem_Icc v) (hcrit.le hv)
  obtain ⟨hlo, hlo'⟩ := hpair.low
  obtain ⟨hhi, hhi'⟩ := hpair.high
  have hiff : ∀ v, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (G' ∘ j) v ↔ j v = p ∨ j v = q :=
    fun v => (Set.ext_iff.1 hcrit' v).trans (hpair.critical_iff _ (hV'.apply_mem_Icc v))
  obtain ⟨K, V₁, V₂, j₁, j₂, hcut⟩ := hm'.exists_isCut (c := c) (by linarith) (by linarith)
    fun v hv hvc => by
      rcases (hiff v).1 hvc with e | e
      · exact hlo'.ne ((congrArg G' e.symm).trans hv)
      · exact hhi.ne' ((congrArg G' e.symm).trans hv)
  have h₁ := hV'.comp hcut.isPart_left le_rfl (by linarith)
  have h₂ := hV'.comp hcut.isPart_right (by linarith) le_rfl
  obtain ⟨p₁, hp₁⟩ : p ∈ range (j ∘ j₁) := h₁.range_eq.ge ⟨hlo.le, hlo'.le⟩
  obtain ⟨q₂, hq₂⟩ : q ∈ range (j ∘ j₂) := h₂.range_eq.ge ⟨hhi.le, hhi'.le⟩
  obtain ⟨hm₁, hcrit₁⟩ := hcut.isPart_left.isMorseFunctionOn hm'
  obtain ⟨hm₂, hcrit₂⟩ := hcut.isPart_right.isMorseFunctionOn hm'
  have hC₁ : {v | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((G' ∘ j) ∘ j₁) v} = {p₁} := by
    refine hcrit₁.trans (Set.ext fun v => ⟨fun hv => h₁.injective ?_, fun hv => ?_⟩)
    · rcases (hiff _).1 hv with e | e
      · exact e.trans hp₁.symm
      · exact absurd ((congrArg G' e).ge.trans (h₁.apply_mem_Icc v).2) hhi.not_ge
    · rw [mem_singleton_iff.1 hv]
      exact (hiff _).2 (Or.inl hp₁)
  have hC₂ : {v | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((G' ∘ j) ∘ j₂) v} = {q₂} := by
    refine hcrit₂.trans (Set.ext fun v => ⟨fun hv => h₂.injective ?_, fun hv => ?_⟩)
    · rcases (hiff _).1 hv with e | e
      · exact absurd ((h₂.apply_mem_Icc v).1.trans (congrArg G' e).le) hlo'.not_ge
      · exact e.trans hq₂.symm
    · rw [mem_singleton_iff.1 hv]
      exact (hiff _).2 (Or.inr hq₂)
  obtain ⟨P, hP⟩ := exists_isSlabPiece hm₁ hC₁
  obtain ⟨Q, hQ⟩ := exists_isSlabPiece hm₂ hC₂
  have hinj : InjOn (G' ∘ j) {v | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (G' ∘ j) v} := by
    intro v hv v' hv' he
    refine hV'.injective ?_
    have he' : G' (j v) = G' (j v') := he
    rcases (hiff v).1 hv with e | e <;> rcases (hiff v').1 hv' with e' | e' <;>
      rw [e, e'] at he' ⊢
    · exact absurd he' (hlo'.trans hhi).ne
    · exact absurd he' (hlo'.trans hhi).ne'
  rw [HasValue.unique hw (.regular hm h0 hdiff), HasValue.unique hw'
    (HasValue.comp hm' hinj hcut (.single hm₁ hC₁ hP) (.single hm₂ hC₂ hQ))]
  obtain ⟨hxy, he⟩ := el_comp_el_eq_map_of_isCancellingPair R hG hG' hpair hV' hcut.isPart_left
    hcut.isPart_right hcut.seam hcut.mk_comp_mk hP hp₁ hQ hq₂
  rw [he]
  exact R.map_congr hcut.mk_comp_mk.symm _ _

/-- The values of two functions which differ by a cancelling pair agree. -/
theorem eq_of_nearValue_of_isCancellingPair (hG : IsMorseFunctionOn W G a b)
    (hG' : IsMorseFunctionOn W G' a b) (hpair : IsCancellingPair (𝓡∂ (2 + 1)) G G' p q c η k)
    (ha : a < c - η) (hb : c + η < b) {v v' : R.obj L ⟶ R.obj M}
    (hv : R.NearValue W G a b v) (hv' : R.NearValue W G' a b v') : v = v' := by
  classical
  obtain ⟨hlo, hlo'⟩ := hpair.low
  obtain ⟨hhi, hhi'⟩ := hpair.high
  -- the critical points of the two functions
  have hgerm : ∀ {x}, G' =ᶠ[𝓝 x] G → (Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G' x ↔
      Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G x) := fun {x} h =>
    Manifold.isCriticalPoint_congr_of_eventuallyEq h
  have hout : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G x →
      G x ∉ Icc (c - η) (c + η) ∧ G' x ∉ Icc (c - η) (c + η) ∧
        Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G' x := fun x hx => by
    have h1 : G x ∉ Icc (c - η) (c + η) := fun h => hpair.regular x h hx
    have h2 := hpair.eventuallyEq x (Or.inl fun h => h1 (Ioo_subset_Icc_self h))
    exact ⟨h1, h2.self_of_nhds ▸ h1, (hgerm h2).2 hx⟩
  have hin : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G' x ↔
      Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G x ∨ x = p ∨ x = q := fun x => by
    by_cases h : G' x ∈ Icc (c - η) (c + η)
    · rw [hpair.critical_iff x h, iff_comm, or_iff_right]
      exact fun hx => (hout x hx).2.1 h
    · have h2 := hpair.eventuallyEq x (Or.inr fun h' => h (Ioo_subset_Icc_self h'))
      rw [hgerm h2, iff_comm, or_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact absurd ⟨hlo.le, by linarith⟩ h
      · exact absurd ⟨by linarith, hhi'.le⟩ h
  have hfin := hG.finite_criticalPoints
  set S := hfin.toFinset with hS
  have hmem : ∀ x, x ∈ S ↔ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G x := fun x =>
    hfin.mem_toFinset
  have hpS : p ∉ S := fun h => (hout p ((hmem p).1 h)).2.1 ⟨hlo.le, by linarith⟩
  have hqS : q ∉ S := fun h => (hout q ((hmem q).1 h)).2.1 ⟨by linarith, hhi'.le⟩
  let x : Fin S.card → W.carrier := fun i => S.equivFin.symm i
  have hx : Injective x := Subtype.val_injective.comp S.equivFin.symm.injective
  have hxS : range x = S := Set.ext fun y => ⟨fun ⟨i, hi⟩ => hi ▸ (S.equivFin.symm i).2,
    fun hy => ⟨S.equivFin ⟨y, hy⟩, by simp [x]⟩⟩
  let x' : Fin (S.card + 2) → W.carrier := Fin.cons q (Fin.cons p x)
  have hx' : Injective x' := Fin.cons_injective_of_injective
    (by simp only [Fin.range_cons, hxS, mem_insert_iff, not_or]
        exact ⟨fun e => by rw [e] at hhi; linarith, hqS⟩)
    (Fin.cons_injective_of_injective (by rw [hxS]; exact hpS) hx)
  have hx'S : range x' = {y | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G' y} := by
    ext y
    simp only [x', Fin.range_cons, hxS, mem_insert_iff, Finset.mem_coe, hmem, mem_ofPred_eq, hin]
    tauto
  -- bumps off the band and in it
  set U := (G ⁻¹' Icc (c - η) (c + η))ᶜ ∩ (G' ⁻¹' Icc (c - η) (c + η))ᶜ with hU
  have hUo : IsOpen U :=
    (isClosed_Icc.preimage hG.contMDiff.continuous).isOpen_compl.inter
      (isClosed_Icc.preimage hG'.contMDiff.continuous).isOpen_compl
  obtain ⟨φ, ε, hε, hφ, hdis⟩ := exists_bumps (insert q (insert p S))
    (fun y hy => hG'.isInteriorPoint ((hin y).2 (by
      simp only [Finset.mem_insert, hmem] at hy
      tauto)))
    (V := fun y => if y ∈ S then U else univ) fun y _ => by
      split_ifs with h
      · exact hUo.mem_nhds ⟨(hout y ((hmem y).1 h)).1, (hout y ((hmem y).1 h)).2.1⟩
      · exact univ_mem
  have hmemT : ∀ i, x i ∈ (insert q (insert p S) : Finset W.carrier) := fun i => by
    simp [x]
  have hmemT' : ∀ i, x' i ∈ (insert q (insert p S) : Finset W.carrier) := fun i => by
    have : x' i ∈ range x' := mem_range_self i
    simpa [x', Fin.range_cons, hxS] using this
  have hB : IsBumpSystem W G x fun i => φ (x i) := isBumpSystem_of_bumps hx
    (hxS.trans hfin.coe_toFinset) hε (fun i => ⟨(hφ _ (hmemT i)).1, (hφ _ (hmemT i)).2.1,
      (hφ _ (hmemT i)).2.2.2.2⟩)
    fun i i' h => hdis (hmemT i) (hmemT i') (hx.ne h)
  have hB' : IsBumpSystem W G' x' fun i => φ (x' i) := isBumpSystem_of_bumps hx' hx'S hε
    (fun i => ⟨(hφ _ (hmemT' i)).1, (hφ _ (hmemT' i)).2.1, (hφ _ (hmemT' i)).2.2.2.2⟩)
    fun i i' h => hdis (hmemT' i) (hmemT' i') (hx'.ne h)
  set K := ⋃ i, tsupport (φ (x i)) with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i => isClosed_tsupport _
  have hKU : K ⊆ U := iUnion_subset fun i => by
    have h := (hφ _ (hmemT i)).2.2.1
    rwa [if_pos (S.equivFin.symm i).2] at h
  set s : (Fin S.card → ℝ) → W.carrier → ℝ := fun lam y => ∑ i, lam i * φ (x i) y
  have hs0 : ∀ lam y, y ∉ K → s lam =ᶠ[𝓝 y] fun _ => 0 := fun lam y hy => by
    filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz
    exact Finset.sum_eq_zero fun i _ => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (mem_iUnion.2 ⟨i, h⟩), mul_zero]
  -- the perturbed functions keep out of the band on the supports
  have havoid : ∀ᶠ lam in 𝓝 (0 : Fin S.card → ℝ), ∀ y ∈ K,
      G y + s lam y ∉ Icc (c - η) (c + η) ∧ G' y + s lam y ∉ Icc (c - η) (c + η) := by
    refine hKc.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    have hsc : Continuous fun q : (Fin S.card → ℝ) × W.carrier => s q.1 q.2 :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
        ((hφ _ (hmemT i)).1.continuous.comp continuous_snd)
    have h0 : s 0 y = 0 := by simp [s]
    have hIo : IsOpen (Icc (c - η) (c + η))ᶜ := isClosed_Icc.isOpen_compl
    refine Eventually.and ?_ ?_
    · refine ((hG.contMDiff.continuous.comp continuous_snd).add hsc).continuousAt (x := (0, y))
        (hIo.mem_nhds ?_)
      show G y + s 0 y ∉ Icc (c - η) (c + η)
      rw [h0, add_zero]
      exact (hKU hy).1
    · refine ((hG'.contMDiff.continuous.comp continuous_snd).add hsc).continuousAt (x := (0, y))
        (hIo.mem_nhds ?_)
      show G' y + s 0 y ∉ Icc (c - η) (c + η)
      rw [h0, add_zero]
      exact (hKU hy).2
  have hι : Tendsto (fun lam : Fin S.card → ℝ => (Fin.cons 0 (Fin.cons 0 lam) :
      Fin (S.card + 2) → ℝ)) (𝓝 0) (𝓝 0) := by
    refine Continuous.tendsto' (Continuous.finCons continuous_const
      (Continuous.finCons continuous_const continuous_id)) _ _ ?_
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  obtain ⟨lam, hinj, hval, hval', hav⟩ :=
    ((frequently_injective_add fun i => G (x i)).and_eventually
    ((hv hB).and ((hι.eventually (hv' hB')).and havoid))).exists
  -- the values at the critical points
  have hsx : ∀ i, s lam (x i) = lam i := fun i => by
    show ∑ l, lam l * φ (x l) (x i) = _
    rw [Finset.sum_eq_single i (fun l _ hl => by
      rw [(hB.eventuallyEq_zero l i hl).self_of_nhds, mul_zero])
      fun h => absurd (Finset.mem_univ i) h, (hB.eventuallyEq_one i).self_of_nhds, mul_one]
  have hxK : ∀ i, x i ∈ K := fun i => mem_iUnion.2 ⟨i, subset_tsupport _ (by
    rw [mem_support, (hB.eventuallyEq_one i).self_of_nhds]
    exact one_ne_zero)⟩
  have hGx : ∀ i, G' (x i) = G (x i) := fun i => (hpair.eventuallyEq _
    (Or.inl fun h => (hKU (hxK i)).1 (Ioo_subset_Icc_self h))).self_of_nhds
  have hne : ∀ {t} i, t ∈ Icc (c - η) (c + η) → t ≠ G (x i) + lam i := fun {t} i ht e =>
    (hav _ (hxK i)).1 (by rw [hsx, ← e]; exact ht)
  have hinj' : Injective fun i => G' (x' i) + (Fin.cons 0 (Fin.cons 0 lam) :
      Fin (S.card + 2) → ℝ) i := by
    have he : (fun i => G' (x' i) + (Fin.cons 0 (Fin.cons 0 lam) : Fin (S.card + 2) → ℝ) i) =
        Fin.cons (G' q) (Fin.cons (G' p) fun i => G (x i) + lam i) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [x']
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [x', hGx]
    rw [he]
    refine Fin.cons_injective_of_injective ?_ (Fin.cons_injective_of_injective ?_ hinj)
    · simp only [Fin.range_cons, mem_insert_iff, mem_range, not_or, not_exists]
      exact ⟨(hlo'.trans hhi).ne', fun i => (hne i ⟨by linarith, hhi'.le⟩).symm⟩
    · simp only [mem_range, not_exists]
      exact fun i => (hne i ⟨hlo.le, by linarith⟩).symm
  have hsum : (fun y => G' y + ∑ i, (Fin.cons 0 (Fin.cons 0 lam) : Fin (S.card + 2) → ℝ) i *
      φ (x' i) y) = fun y => G' y + s lam y := by
    ext y
    simp [s, x', Fin.sum_univ_succ]
  have hg := hval hinj
  have hg' := hval' hinj'
  rw [hsum] at hg'
  set g := fun y => G y + s lam y
  set g' := fun y => G' y + s lam y
  have hoff : ∀ {y}, g y ∈ Icc (c - η) (c + η) ∨ g' y ∈ Icc (c - η) (c + η) ∨
      G y ∈ Icc (c - η) (c + η) ∨ G' y ∈ Icc (c - η) (c + η) →
      g =ᶠ[𝓝 y] G ∧ g' =ᶠ[𝓝 y] G' := fun {y} hy => by
    have hyK : y ∉ K := fun h => by
      rcases hy with h' | h' | h' | h'
      exacts [(hav y h).1 h', (hav y h).2 h', (hKU h).1 h', (hKU h).2 h']
    exact ⟨(hs0 lam y hyK).mono fun z hz => by simp [g, hz],
      (hs0 lam y hyK).mono fun z hz => by simp [g', hz]⟩
  have hband : R.HasValue W g' a b v := by
    refine HasValue.band (hg := hg.isMorseFunctionOn) (hg' := hg'.isMorseFunctionOn) (α := c - η)
      (β := c + η) ha (by linarith) hb (fun y hy => ?_) ?_ ?_ ?_ hg hg'.injOn
    · by_cases hyK : y ∈ K
      · exact (hpair.eventuallyEq y (Or.inl fun h => (hKU hyK).1 (Ioo_subset_Icc_self h))).mono
          fun z hz => by simp [g, g', hz]
      · have h0 := hs0 lam y hyK
        have e1 : g =ᶠ[𝓝 y] G := h0.mono fun z hz => by simp [g, hz]
        have e2 : g' =ᶠ[𝓝 y] G' := h0.mono fun z hz => by simp [g', hz]
        rw [e1.self_of_nhds, e2.self_of_nhds] at hy
        exact e2.trans ((hpair.eventuallyEq y hy).trans e1.symm)
    · intro y hy hyc
      have hm : g y ∈ Icc (c - η) (c + η) := by rw [hy]; exact left_mem_Icc.2 (by linarith)
      have e := (hoff (Or.inl hm)).1
      exact hpair.regular y (by rw [← e.self_of_nhds]; exact hm)
        ((Manifold.isCriticalPoint_congr_of_eventuallyEq e).1 hyc)
    · intro y hy hyc
      have hm : g y ∈ Icc (c - η) (c + η) := by rw [hy]; exact right_mem_Icc.2 (by linarith)
      have e := (hoff (Or.inl hm)).1
      exact hpair.regular y (by rw [← e.self_of_nhds]; exact hm)
        ((Manifold.isCriticalPoint_congr_of_eventuallyEq e).1 hyc)
    · intro A B V j hV hV' w w' hw hw'
      have key : ∀ {F F' : W.carrier → ℝ}, IsPart W F (c - η) (c + η) V j →
          (∀ y, F y ∈ Icc (c - η) (c + η) ∨ F' y ∈ Icc (c - η) (c + η) → F =ᶠ[𝓝 y] F') →
          IsPart W F' (c - η) (c + η) V j ∧ F' ∘ j = F ∘ j := fun {F F'} hP hFF =>
        ⟨hP.congr (Set.ext fun y => ⟨fun h => by
            simpa [mem_preimage, (hFF y (Or.inr h)).self_of_nhds] using h,
          fun h => by simpa [mem_preimage, (hFF y (Or.inl h)).self_of_nhds] using h⟩)
          (fun y h => (hFF y (Or.inl (Ioo_subset_Icc_self h))).self_of_nhds ▸ h)
          fun y h => (hFF y (Or.inl (by
            rcases h with h | h <;> exact ⟨by linarith, by linarith⟩))).symm,
          funext fun z => ((hFF _ (Or.inl (hP.apply_mem_Icc z))).self_of_nhds).symm⟩
      obtain ⟨hV₀, he₀⟩ := key (F' := G) hV fun y hy => (hoff (by tauto)).1
      obtain ⟨hV₀', he₀'⟩ := key (F' := G') hV' fun y hy => (hoff (by tauto)).2
      exact R.eq_of_hasValue_band hG hG' hpair hV₀ hV₀' (he₀ ▸ hw) (he₀' ▸ hw')
  exact HasValue.unique hband hg'

/-- **The value across a cancelling pair**: a Morse function and the one with a cancelling pair
inserted have the same values. -/
theorem nearValue_iff_of_isCancellingPair (hG : IsMorseFunctionOn W G a b)
    (hG' : IsMorseFunctionOn W G' a b) (hpair : IsCancellingPair (𝓡∂ (2 + 1)) G G' p q c η k)
    (ha : a < c - η) (hb : c + η < b) (v : R.obj L ⟶ R.obj M) :
    R.NearValue W G a b v ↔ R.NearValue W G' a b v := by
  constructor
  · intro hv
    obtain ⟨v', hv'⟩ := R.exists_nearValue hG'
    exact R.eq_of_nearValue_of_isCancellingPair hG hG' hpair ha hb hv hv' ▸ hv'
  · intro hv'
    obtain ⟨v', hv⟩ := R.exists_nearValue hG
    exact R.eq_of_nearValue_of_isCancellingPair hG hG' hpair ha hb hv hv' ▸ hv

end Rules

end BordismPresentation.Surgery
