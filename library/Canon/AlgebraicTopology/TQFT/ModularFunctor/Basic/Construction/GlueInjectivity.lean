import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace GlueInjectivity
open scoped Classical

variable {n}

omit [NeZero n] in
lemma hol_add_cob (Y : ExtendedSurface) (i : Y.boundaryIndex) (ρ : Coc (ZMod n) Y.carrier)
    (g : Y.carrier → ZMod n) : hol Y i (ρ + cob g) = hol Y i ρ := by
  simp only [hol, map_add, ev_add, pull_cob, ev_cob, sub_self, add_zero]

lemma bp_inj (Y : ExtendedSurface) : Function.Injective (bp Y) := by
  intro i j h
  by_contra hij
  exact Set.disjoint_left.1 (Y.param_disjoint hij) ⟨vtx 0, rfl⟩ ⟨vtx 0, h.symm⟩

/-- a function with prescribed values at the base points, zero elsewhere -/
def bump (Y : ExtendedSurface) (t : Y.boundaryIndex → ZMod n) : Y.carrier → ZMod n :=
  fun y => if h : ∃ i, bp Y i = y then t h.choose else 0

omit [NeZero n] in
lemma bump_bp (Y : ExtendedSurface) (t : Y.boundaryIndex → ZMod n) (i : Y.boundaryIndex) :
    bump Y t (bp Y i) = t i := by
  have h : ∃ j, bp Y j = bp Y i := ⟨i, rfl⟩
  simp only [bump, dif_pos h, bp_inj Y h.choose_spec]

/-- the character of t against the second components of a labeling -/
def wv {ι : Type} [Fintype ι] (m : ι → Lab n) (t : ι → ZMod n) : ℂ :=
  ∏ i, chi n (m i).2 (t i)

lemma chi_neg_mul' (b b' a : ZMod n) : chi n b (-a) * chi n b' a = chi n a (b' - b) := by
  simp only [chi, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma sum_chi (x : ZMod n) : ∑ a : ZMod n, chi n a x = if x = 0 then (n : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp [chi_zero, ZMod.card]
  · have hne : chi n 1 x ≠ 1 := by
      intro h; apply hx; apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one, ← h, chi, mul_one]
    have hs : ∑ a : ZMod n, chi n a x * chi n 1 x = ∑ a : ZMod n, chi n a x :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun a => by
        simp only [Equiv.coe_addRight, chi, mul_add, mul_one, AddChar.map_add_eq_mul])
    rw [← Finset.sum_mul] at hs
    have h2 : (∑ a : ZMod n, chi n a x) * (chi n 1 x - 1) = 0 := by
      rw [mul_sub, mul_one, hs, sub_self]
    exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hne)

/-- orthogonality of the characters wv -/
lemma sum_wv {ι : Type} [Fintype ι] (m m₀ : ι → Lab n) :
    ∑ t : ι → ZMod n, wv m₀ (-t) * wv m t =
      if ∀ i, (m i).2 = (m₀ i).2 then (n : ℂ) ^ Fintype.card ι else 0 := by
  simp only [wv, Pi.neg_apply, ← Finset.prod_mul_distrib, chi_neg_mul']
  rw [← Fintype.prod_sum (fun i a => chi n a ((m i).2 - (m₀ i).2))]
  simp only [sum_chi, sub_eq_zero]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Fourier inversion on (ZMod n)^ι: the coefficient of m₀ is determined by the sums -/
lemma coeff_eq_zero {ι M : Type} [Fintype ι] [Fintype M] (lab : M → ι → Lab n) (c : M → ℂ)
    (m₀ : M) (hkey : ∀ t : ι → ZMod n, ∑ m, wv (lab m) t * c m = 0)
    (hsupp : ∀ m, c m ≠ 0 → ∀ i, (lab m i).1 = (lab m₀ i).1)
    (hinj : ∀ m, lab m = lab m₀ → m = m₀) : c m₀ = 0 := by
  have hsum : ∑ m, (∑ t : ι → ZMod n, wv (lab m₀) (-t) * wv (lab m) t) * c m = 0 := by
    have h0 : ∑ t : ι → ZMod n, wv (lab m₀) (-t) * ∑ m, wv (lab m) t * c m = 0 := by
      simp only [hkey, mul_zero, Finset.sum_const_zero]
    refine Eq.trans ?_ h0
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)
  simp only [sum_wv] at hsum
  rw [Finset.sum_eq_single m₀] at hsum
  · rw [if_pos (fun _ => rfl)] at hsum
    have hn : (n : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
    exact (mul_eq_zero.1 hsum).resolve_left hn
  · intro m _ hne
    by_cases hc : c m = 0
    · rw [hc, mul_zero]
    rw [if_neg, zero_mul]
    intro h2
    exact hne (hinj m (funext fun i => Prod.ext (hsupp m hc i) (h2 i)))
  · intro h; exact absurd (Finset.mem_univ _) h

lemma glueBack_val (hm : GlueMem n) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LES n} (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) [Fintype (Y.GluingLabelings τ Z e)]
    (x : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩) :
    (glueBack hm e he x).1 = ∑ m, res (qmap Y τ Z.toExtendedSurface e) (x m).1 := by
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← DirectSum.lof_eq_of ℂ]
  unfold glueBack
  erw [DirectSum.toModule_lof]
  rfl

end GlueInjectivity

namespace GlueInjectivity
theorem glueInjective (h1 : SurfTop) (_h2 : GlueIdx) (h3 : GlueExact (ZMod n)) (hm : GlueMem n) :
    ∀ Y τ Z e he, Function.Injective (glueBack hm (Y := Y) (τ := τ) (Z := Z) e he) := by
  intro Y τ Z e he
  classical
  let : Fintype Y.boundaryIndex := @Fintype.ofFinite _ (h1 Y).2.2.2.1
  let : Fintype (Y.GluingLabelings τ Z e) := @Fintype.ofFinite _ Subtype.finite
  rw [injective_iff_map_eq_zero]
  intro β hβ
  have hV : ∀ m : Y.GluingLabelings τ Z e, IsV n ⟨Y, m.1⟩ (β m).1 := fun m => (β m).2
  have H : ∀ ρ', ∑ m, (β m).1 (pull (qmap Y τ Z.toExtendedSurface e) ρ') = 0 := by
    intro ρ'
    have h := congrFun (glueBack_val hm e he β) ρ'
    rw [hβ] at h
    simpa [Finset.sum_apply, res_apply] using h.symm
  refine DFinsupp.ext fun m₀ => Subtype.ext (funext fun ρ => ?_)
  show (β m₀).1 ρ = 0
  by_cases hh : ∃ i, hol Y i ρ ≠ (m₀.1 i).1
  · obtain ⟨i, hi⟩ := hh
    exact (hV m₀).supp ρ i hi
  push Not at hh
  have hsupp : ∀ m : Y.GluingLabelings τ Z e, (β m).1 ρ ≠ 0 → ∀ i, (m.1 i).1 = (m₀.1 i).1 := by
    intro m hm' i
    by_contra hne
    exact hm' ((hV m).supp ρ i (by rw [hh i]; exact Ne.symm hne))
  have key : ∀ t : Y.boundaryIndex → ZMod n, ∑ m, wv m.1 t * (β m).1 ρ = 0 := by
    intro t
    have hmatch : ∀ i, τ i ≠ i →
        hol Y (τ i) (ρ + cob (bump Y t)) = - hol Y i (ρ + cob (bump Y t)) := by
      intro i hi
      rw [hol_add_cob, hol_add_cob, hh, hh, m₀.2.1 i hi]
      rfl
    obtain ⟨ρ', g, hg, hρ⟩ := (h3 Y τ Z.toExtendedSurface e he).2.1 _ hmatch
    have hq : pull (qmap Y τ Z.toExtendedSurface e) ρ' = ρ + cob (bump Y t - g) := by
      rw [map_sub, ← add_sub_assoc, hρ, add_sub_cancel_right]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (H ρ')
    have hE : (β m).1 (pull (qmap Y τ Z.toExtendedSurface e) ρ') =
        wt n ⟨Y, m.1⟩ (bump Y t - g) * (β m).1 ρ := by
      rw [hq]; exact (hV m).equiv ρ (bump Y t - g)
    rw [hE]
    congr 1
    unfold wt wv
    rw [finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun i _ => ?_
    show chi n (m.1 i).2 (t i) = chi n (m.1 i).2 ((bump Y t - g) (bp Y i))
    rw [Pi.sub_apply, bump_bp, hg, sub_zero]
  have hc := coeff_eq_zero (M := Y.GluingLabelings τ Z e) (fun m => m.1)
    (fun m => (β m).1 ρ) m₀ key hsupp (fun m h => Subtype.ext h)
  exact hc

end GlueInjectivity

end DijkgraafWitten
