import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace PairGlue

omit [NeZero n] in
lemma bp_reverse (Y : ExtendedSurface) (i : Y.boundaryIndex) : bp Y.reverse i = bp Y i := by
  show Y.param i (stdPLCircle.reflect (vtx 0)) = Y.param i (vtx 0)
  rw [reflect_vtx0]

omit [NeZero n] in
lemma paramC_reverse (h1 : SurfTop) (Y : ExtendedSurface) (i : Y.boundaryIndex) :
    paramC Y.reverse i = (paramC Y i).comp reflC :=
  ContinuousMap.ext fun t => (paramC_apply h1 Y.reverse i t).trans (by
    show Y.param i (stdPLCircle.reflect t) = paramC Y i (reflC t)
    rw [paramC_apply h1]; rfl)

omit [NeZero n] in
lemma hol_reverse (h1 : SurfTop) (h2 : LoopReflect (ZMod n)) (Y : ExtendedSurface)
    (i : Y.boundaryIndex) (ρ : Coc (ZMod n) Y.carrier) :
    hol Y.reverse i ρ = - hol Y i ρ := by
  show ev (pull (paramC Y.reverse i) ρ) stdLoop = -ev (pull (paramC Y i) ρ) stdLoop
  exact (congrArg (fun f => ev (pull f ρ) stdLoop) (paramC_reverse h1 Y i)).trans
    (h2 (pull (paramC Y i) ρ))

omit [NeZero n] in
lemma bp_injective (Y : ExtendedSurface) : Function.Injective (bp Y) := by
  intro i j h
  by_contra hij
  exact Set.disjoint_left.1 (Y.param_disjoint hij) ⟨vtx 0, rfl⟩ ⟨vtx 0, h.symm⟩

lemma chi_add_left (b b' a : ZMod n) : chi n (b + b') a = chi n b a * chi n b' a := by
  simp only [chi, mul_add, AddChar.map_add_eq_mul]

variable {n}

lemma fwd_equiv {Y : ExtendedSurface} [Fintype Y.boundaryIndex] {l : Y.boundaryIndex → Lab n}
    {α : Coc (ZMod n) Y.carrier → ℂ} (hα : α ∈ Vsp n ⟨Y, l⟩) (ρ : Coc (ZMod n) Y.carrier)
    (g : Y.carrier → ZMod n) :
    α (ρ + cob g) = (∏ i, chi n (l i).2 (g (bp Y i))) * α ρ := by
  rw [hα.equiv ρ g, wt, finprod_eq_prod_of_fintype]

lemma rev_equiv {Y : ExtendedSurface} [Fintype Y.boundaryIndex] {l' : Y.boundaryIndex → Lab n}
    {β : Coc (ZMod n) Y.carrier → ℂ} (hβ : β ∈ Vsp n (⟨Y, l'⟩ : LES n).reverse)
    (ρ : Coc (ZMod n) Y.carrier) (g : Y.carrier → ZMod n) :
    β (ρ + cob g) = (∏ i, chi n (-(l' i).2) (g (bp Y i))) * β ρ := by
  refine (hβ.equiv ρ g).trans ?_
  show (∏ᶠ i : Y.boundaryIndex, chi n (-(l' i)).2 (g (bp Y.reverse i))) * β ρ = _
  rw [finprod_eq_prod_of_fintype]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bp_reverse, Prod.snd_neg]

lemma fwd_supp {Y : ExtendedSurface} {l : Y.boundaryIndex → Lab n}
    {α : Coc (ZMod n) Y.carrier → ℂ} (hα : α ∈ Vsp n ⟨Y, l⟩) {ρ : Coc (ZMod n) Y.carrier}
    (h : α ρ ≠ 0) (i : Y.boundaryIndex) : hol Y i ρ = (l i).1 := by
  by_contra hc
  exact h (hα.supp ρ i hc)

lemma rev_supp (h1 : SurfTop) (h2 : LoopReflect (ZMod n)) {Y : ExtendedSurface}
    {l' : Y.boundaryIndex → Lab n} {β : Coc (ZMod n) Y.carrier → ℂ}
    (hβ : β ∈ Vsp n (⟨Y, l'⟩ : LES n).reverse) {ρ : Coc (ZMod n) Y.carrier}
    (h : β ρ ≠ 0) (i : Y.boundaryIndex) : hol Y i ρ = (l' i).1 := by
  by_contra hc
  refine h (hβ.supp ρ i ?_)
  show hol Y.reverse i ρ ≠ (-(l' i)).1
  rw [hol_reverse n h1 h2, Prod.fst_neg]
  exact fun h' => hc (neg_inj.1 h')

lemma prod_equiv {Y : ExtendedSurface} [Fintype Y.boundaryIndex]
    {l l' : Y.boundaryIndex → Lab n} {α β : Coc (ZMod n) Y.carrier → ℂ}
    (hα : α ∈ Vsp n ⟨Y, l⟩) (hβ : β ∈ Vsp n (⟨Y, l'⟩ : LES n).reverse)
    (ρ : Coc (ZMod n) Y.carrier) (g : Y.carrier → ZMod n) :
    α (ρ + cob g) * β (ρ + cob g) =
      (∏ i, chi n ((l i).2 - (l' i).2) (g (bp Y i))) * (α ρ * β ρ) := by
  rw [fwd_equiv hα, rev_equiv hβ]
  simp only [sub_eq_add_neg, chi_add_left, Finset.prod_mul_distrib]
  ring

lemma prod_ginv {Y : ExtendedSurface} [Fintype Y.boundaryIndex]
    {l l' : Y.boundaryIndex → Lab n} {α β : Coc (ZMod n) Y.carrier → ℂ}
    (hα : α ∈ Vsp n ⟨Y, l⟩) (hβ : β ∈ Vsp n (⟨Y, l'⟩ : LES n).reverse)
    (ρ : Coc (ZMod n) Y.carrier) (g : Y.carrier → ZMod n) (hg : ∀ i, g (bp Y i) = 0) :
    α (ρ + cob g) * β (ρ + cob g) = α ρ * β ρ := by
  rw [prod_equiv hα hβ]
  simp only [hg, chi_zero, Finset.prod_const_one, one_mul]

omit [NeZero n] in
lemma out_add {X : Type} [TopologicalSpace X] {P : Set X} (F : Coc (ZMod n) X → ℂ)
    (hF : ∀ ρ, ∀ g ∈ vanish (ZMod n) P, F (ρ + cob g) = F ρ) (x : Bun (ZMod n) X P)
    (ρ : Coc (ZMod n) X) :
    F (Quotient.out (x + (ρ : Bun (ZMod n) X P))) = F (Quotient.out x + ρ) := by
  have hx : x + (ρ : Bun (ZMod n) X P) =
      ((Quotient.out x + ρ : Coc (ZMod n) X) : Bun (ZMod n) X P) := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']
  rw [hx]
  obtain ⟨⟨t, g, hg, rfl⟩, ht⟩ :=
    QuotientAddGroup.mk_out_eq_add (gauge (ZMod n) P) (Quotient.out x + ρ)
  rw [ht, hF _ g hg]

lemma cross_aux (h1 : SurfTop) (h2 : LoopReflect (ZMod n)) (h3 : BunFinite (ZMod n))
    (Y : ExtendedSurface) (l l' : Y.boundaryIndex → Lab n) (hne : l ≠ l')
    (α β : Coc (ZMod n) Y.carrier → ℂ) (hα : α ∈ Vsp n ⟨Y, l⟩)
    (hβ : β ∈ Vsp n (⟨Y, l'⟩ : LES n).reverse) : avg n Y (fun ρ => α ρ * β ρ) = 0 := by
  have := (h1 Y).2.2.2.1
  let _ : Fintype Y.boundaryIndex := Fintype.ofFinite _
  have := (h3 Y).1
  let _ : Fintype (Bun (ZMod n) Y.carrier (marks Y)) := Fintype.ofFinite _
  show (Nat.card (Gam (ZMod n) (marks Y)) : ℂ)⁻¹ *
    ∑ᶠ x : Bun (ZMod n) Y.carrier (marks Y), α (Quotient.out x) * β (Quotient.out x) = 0
  rw [finsum_eq_sum_of_fintype]
  suffices hS : ∑ x : Bun (ZMod n) Y.carrier (marks Y),
      α (Quotient.out x) * β (Quotient.out x) = 0 by rw [hS, mul_zero]
  by_cases hfst : ∀ i, (l i).1 = (l' i).1
  · obtain ⟨i₀, hi₀⟩ : ∃ i, (l i).2 - (l' i).2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (funext fun i => Prod.ext (hfst i) (sub_eq_zero.1 (hc i)))
    obtain ⟨a, ha⟩ := chi_ne_one n hi₀
    classical
    let g : Y.carrier → ZMod n := fun y => if y = bp Y i₀ then a else 0
    have hP : (∏ i, chi n ((l i).2 - (l' i).2) (g (bp Y i))) =
        chi n ((l i₀).2 - (l' i₀).2) a := by
      rw [Fintype.prod_eq_single i₀]
      · simp [g]
      · intro i hi
        simp [g, (bp_injective Y).ne hi, chi_zero]
    have hinv : ∀ ρ, ∀ h ∈ vanish (ZMod n) (marks Y),
        α (ρ + cob h) * β (ρ + cob h) = α ρ * β ρ := fun ρ h hh =>
      prod_ginv hα hβ ρ h fun i => hh _ ⟨i, rfl⟩
    have hS : ∑ x : Bun (ZMod n) Y.carrier (marks Y), α (Quotient.out x) * β (Quotient.out x) =
        chi n ((l i₀).2 - (l' i₀).2) a *
          ∑ x : Bun (ZMod n) Y.carrier (marks Y), α (Quotient.out x) * β (Quotient.out x) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight ((cob g : Coc (ZMod n) Y.carrier) :
        Bun (ZMod n) Y.carrier (marks Y)))]
      simp only [Equiv.coe_addRight]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx := out_add (fun ρ => α ρ * β ρ) hinv x (cob g)
      beta_reduce at hx
      rw [hx, prod_equiv hα hβ, hP]
    have h1' : (1 - chi n ((l i₀).2 - (l' i₀).2) a) *
        ∑ x : Bun (ZMod n) Y.carrier (marks Y), α (Quotient.out x) * β (Quotient.out x) = 0 := by
      rw [sub_mul, one_mul, ← hS, sub_self]
    exact (mul_eq_zero.1 h1').resolve_left (sub_ne_zero.2 (Ne.symm ha))
  · push Not at hfst
    obtain ⟨i, hi⟩ := hfst
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra hx
    obtain ⟨hα', hβ'⟩ := mul_ne_zero_iff.1 hx
    exact hi ((fwd_supp hα hα' i).symm.trans (rev_supp h1 h2 hβ hβ' i))

end PairGlue

namespace PairGlue
theorem crossZero (h1 : SurfTop) (h2 : LoopReflect (ZMod n)) (h3 : BunFinite (ZMod n)) :
    CrossZero n := fun Y l l' hne α hα β hβ => cross_aux h1 h2 h3 Y l l' hne α β hα hβ
end PairGlue

namespace PairGlue

omit [NeZero n] in
lemma vtx0_swap : ((vtx 0 : stdPLCircle) : Fin (2 + 1) →₀ ℝ) =
    Finsupp.equivMapDomain (Equiv.swap 1 2) ((vtx 0 : stdPLCircle) : Fin (2 + 1) →₀ ℝ) :=
  (congrArg Subtype.val reflect_vtx0).symm.trans (stdPLCircle.reflectLinear_apply _)

omit [NeZero n] in
lemma q_pair (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : ExtendedSurface)
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) (i : Y.boundaryIndex) (hi : τ i ≠ i) (hτ : τ (τ i) = i) :
    qmap Y τ Z e (bp Y (τ i)) = qmap Y τ Z e (bp Y i) := by
  show e.symm (Quot.mk _ (Y.param (τ i) (vtx 0))) = e.symm (Quot.mk _ (Y.param i (vtx 0)))
  exact congrArg e.symm (Quot.sound ⟨i, ⟨hi, hτ⟩, vtx 0, vtx 0, vtx0_swap, rfl, rfl⟩).symm

omit [NeZero n] in
lemma q_fixed (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : ExtendedSurface)
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) (σ : {i // τ i = i} ≃ Z.boundaryIndex)
    (hσ : ∀ i t, e (Z.param (σ i) t) = Y.gluingMap τ (Y.param i.1 t))
    (i : Y.boundaryIndex) (hi : τ i = i) :
    qmap Y τ Z e (bp Y i) = bp Z (σ ⟨i, hi⟩) := by
  show e.symm (Y.gluingMap τ (Y.param i (vtx 0))) = Z.param (σ ⟨i, hi⟩) (vtx 0)
  rw [← hσ ⟨i, hi⟩ (vtx 0), e.symm_apply_apply]

variable {n}

lemma glue_aux (h1 : SurfTop) (h4 : GlueIdx) (h5 : AvgGlue n)
    (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : ExtendedSurface)
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) (he : Y.IsGluingVia τ Z e) (C : Set Y.boundaryIndex)
    (hC : ∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C)) (hC' : ∀ i ∈ C, τ i ≠ i)
    (m m' : Y.boundaryIndex → Lab n) (hm : ∀ i, τ i ≠ i → m (τ i) = -m i)
    (hm' : ∀ i, τ i ≠ i → m' (τ i) = -m' i)
    (α β : Coc (ZMod n) Y.carrier → ℂ) (hα : α ∈ Vsp n ⟨Y, m⟩)
    (hβ : β ∈ Vsp n (⟨Y, m'⟩ : LES n).reverse) :
    avg n Z (res (qmap Y τ Z e) (fun ρ => α ρ * β ρ)) =
      ((n : ℂ)⁻¹) ^ Nat.card C * avg n Y (fun ρ => α ρ * β ρ) := by
  have := (h1 Y).2.2.2.1
  let _ : Fintype Y.boundaryIndex := Fintype.ofFinite _
  refine h5 Y τ Z e he C hC hC' _ (fun ρ g hg => prod_ginv hα hβ ρ g hg) ?_ ?_
  · intro ρ g hg
    obtain ⟨σ, hσ⟩ := h4 Y τ Z e he
    have hfix : ∀ i, τ i = i →
        chi n ((m i).2 - (m' i).2) ((g ∘ qmap Y τ Z e) (bp Y i)) = 1 := fun i hi => by
      rw [Function.comp_apply, q_fixed Y τ Z e σ hσ i hi, hg, chi_zero]
    show α (ρ + cob (g ∘ qmap Y τ Z e)) * β (ρ + cob (g ∘ qmap Y τ Z e)) = α ρ * β ρ
    rw [prod_equiv hα hβ]
    suffices h : ∏ i, chi n ((m i).2 - (m' i).2) ((g ∘ qmap Y τ Z e) (bp Y i)) = 1 by
      rw [h, one_mul]
    refine Finset.prod_involution (fun i _ => τ i) (fun i _ => ?_) (fun i _ h hi => h (hfix i hi))
      (fun _ _ => Finset.mem_univ _) (fun i _ => he.1 i)
    by_cases hi : τ i = i
    · rw [hi, hfix i hi, one_mul]
    · rw [Function.comp_apply, Function.comp_apply, q_pair Y τ Z e i hi (he.1 i), hm i hi, hm' i hi,
        Prod.snd_neg, Prod.snd_neg, show -(m i).2 - -(m' i).2 = -((m i).2 - (m' i).2) by ring,
        mul_comm, chi_neg_mul]
  · intro ρ i hi hne
    show α ρ * β ρ = 0
    by_contra hx
    have hα' := fwd_supp hα (left_ne_zero_of_mul hx)
    refine hne ?_
    rw [hα' i, hα' (τ i), hm i hi, Prod.fst_neg]

end PairGlue

namespace PairGlue
open scoped Classical in
theorem pairGlue (h1 : SurfTop) (h2 : LoopReflect (ZMod n)) (h4 : GlueIdx) (h5 : AvgGlue n)
    (h6 : CrossZero n) : PairGlue n := by
  intro Y τ Z e he C hC hC' m m' α hα β hβ
  refine (glue_aux h1 h4 h5 Y τ Z.toExtendedSurface e he C hC hC' m.1 m'.1 m.2.1 m'.2.1
    α β hα hβ).trans ?_
  split_ifs with h
  · rfl
  · rw [h6 Y m.1 m'.1 (fun h' => h (Subtype.ext h')) α hα β hβ, mul_zero]

end PairGlue

end DijkgraafWitten
