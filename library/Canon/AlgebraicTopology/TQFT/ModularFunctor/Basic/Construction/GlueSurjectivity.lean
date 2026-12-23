import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace GlueSurjectivity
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

def bump (Y : ExtendedSurface) (t : Y.boundaryIndex → ZMod n) : Y.carrier → ZMod n :=
  fun y => if h : ∃ i, bp Y i = y then t h.choose else 0

omit [NeZero n] in
lemma bump_bp (Y : ExtendedSurface) (t : Y.boundaryIndex → ZMod n) (i : Y.boundaryIndex) :
    bump Y t (bp Y i) = t i := by
  have h : ∃ j, bp Y j = bp Y i := ⟨i, rfl⟩
  simp only [bump, dif_pos h, bp_inj Y h.choose_spec]

omit [NeZero n] in
lemma bump_add (Y : ExtendedSurface) (t s : Y.boundaryIndex → ZMod n) :
    bump Y (t + s) = bump Y t + bump Y s := by
  funext y; simp only [bump, Pi.add_apply]; split_ifs <;> simp

omit [NeZero n] in
lemma bump_zero (Y : ExtendedSurface) : bump Y (0 : Y.boundaryIndex → ZMod n) = 0 := by
  funext y; simp [bump]

section
variable {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
  (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)

def Pres (ρ : Coc (ZMod n) Y.carrier) (ρ' : Coc (ZMod n) Z.toExtendedSurface.carrier) : Prop :=
  ∃ g : Y.carrier → ZMod n, (∀ i, g (bp Y i) = 0) ∧
    ρ = pull (qmap Y τ Z.toExtendedSurface e) ρ' + cob g

def ext (α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ) (ρ : Coc (ZMod n) Y.carrier) : ℂ :=
  if h : ∃ ρ', Pres e ρ ρ' then α h.choose else 0

omit [NeZero n] in
lemma bpZ (he : Y.IsGluingVia τ Z.toExtendedSurface e) (j : Z.toExtendedSurface.boundaryIndex) :
    ∃ i, τ i = i ∧ bp Z.toExtendedSurface j = qmap Y τ Z.toExtendedSurface e (bp Y i) := by
  obtain ⟨i, hi, ht⟩ := he.2.2.2.2 j
  refine ⟨i, hi, ?_⟩
  show _ = e.symm (Y.gluingMap τ (Y.param i (vtx 0)))
  rw [← ht, Homeomorph.symm_apply_apply]; rfl

lemma wt_eq_one (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (k : Z.toExtendedSurface.carrier → ZMod n)
    (hk : ∀ i, k (qmap Y τ Z.toExtendedSurface e (bp Y i)) = 0) : wt n Z k = 1 := by
  unfold wt
  refine finprod_eq_one_of_forall_eq_one fun j => ?_
  obtain ⟨i, -, h⟩ := bpZ e he j
  rw [h, hk, chi_zero]

lemma ext_eq (h3 : GlueExact (ZMod n)) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    {ρ : Coc (ZMod n) Y.carrier} {ρ' : Coc (ZMod n) Z.toExtendedSurface.carrier}
    (hp : Pres e ρ ρ') : ext e α ρ = α ρ' := by
  have h : ∃ ρ', Pres e ρ ρ' := ⟨ρ', hp⟩
  simp only [ext, dif_pos h]
  obtain ⟨g, hg, hρ⟩ := hp
  obtain ⟨g'', hg'', hρ''⟩ := h.choose_spec
  generalize h.choose = ρ'' at hρ'' ⊢
  have hq : pull (qmap Y τ Z.toExtendedSurface e) (ρ' - ρ'') = cob (g'' - g) := by
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, ← hρ, hρ'', add_comm]
  obtain ⟨k, hk, hkq⟩ := (h3 Y τ Z.toExtendedSurface e he).2.2 _ _ hq
    (fun i _ => by simp [hg, hg''])
  have h1 : ρ' = ρ'' + cob k := by rw [← hk]; abel
  rw [h1, hα.equiv, wt_eq_one e he k (fun i => by rw [hkq]; simp [hg, hg'']), one_mul]

lemma ext_add_cob (h3 : GlueExact (ZMod n)) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    (ρ : Coc (ZMod n) Y.carrier) (g : Y.carrier → ZMod n) (hg : ∀ i, g (bp Y i) = 0) :
    ext e α (ρ + cob g) = ext e α ρ := by
  by_cases h : ∃ ρ', Pres e ρ ρ'
  · obtain ⟨ρ', g', hg', hρ⟩ := h
    rw [ext_eq e h3 he hα ⟨g', hg', hρ⟩,
      ext_eq e h3 he hα (ρ := ρ + cob g) (ρ' := ρ')
        ⟨g' + g, fun i => by simp [hg', hg], by rw [hρ, map_add]; abel⟩]
  · have h' : ¬ ∃ ρ', Pres e (ρ + cob g) ρ' := fun ⟨ρ', g', hg', hρ⟩ =>
      h ⟨ρ', g' - g, fun i => by simp [hg', hg], by
        calc ρ = (ρ + cob g) - cob g := by abel
          _ = _ := by rw [hρ, map_sub]; abel⟩
    simp only [ext, dif_neg h, dif_neg h']

lemma ext_cob_q (h3 : GlueExact (ZMod n)) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    (ρ : Coc (ZMod n) Y.carrier) (k : Z.toExtendedSurface.carrier → ZMod n) :
    ext e α (ρ + cob (k ∘ qmap Y τ Z.toExtendedSurface e)) = wt n Z k * ext e α ρ := by
  by_cases h : ∃ ρ', Pres e ρ ρ'
  · obtain ⟨ρ', g', hg', hρ⟩ := h
    rw [ext_eq e h3 he hα ⟨g', hg', hρ⟩, ← hα.equiv,
      ext_eq e h3 he hα
      (ρ := ρ + cob (k ∘ qmap Y τ Z.toExtendedSurface e)) (ρ' := ρ' + cob k)
      ⟨g', hg', by rw [hρ, map_add, pull_cob]; abel⟩]
  · have h' : ¬ ∃ ρ', Pres e (ρ + cob (k ∘ qmap Y τ Z.toExtendedSurface e)) ρ' :=
      fun ⟨ρ', g', hg', hρ⟩ => h ⟨ρ' - cob k, g', hg', by
        calc ρ = (ρ + cob (k ∘ qmap Y τ Z.toExtendedSurface e)) -
              cob (k ∘ qmap Y τ Z.toExtendedSurface e) := by abel
          _ = _ := by rw [hρ, map_sub, pull_cob]; abel⟩
    simp only [ext, dif_neg h, dif_neg h', mul_zero]

omit [NeZero n] in
lemma hol_pull (h1 : SurfTop) {i : Y.boundaryIndex} {j : Z.toExtendedSurface.boundaryIndex}
    (hij : ∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param i t))
    (ρ' : Coc (ZMod n) Z.toExtendedSurface.carrier) :
    hol Y i (pull (qmap Y τ Z.toExtendedSurface e) ρ') = hol Z.toExtendedSurface j ρ' := by
  have hc : (qmap Y τ Z.toExtendedSurface e).comp (paramC Y i) = paramC Z.toExtendedSurface j := by
    ext t
    rw [ContinuousMap.comp_apply, paramC_apply h1, paramC_apply h1]
    show e.symm (Y.gluingMap τ (Y.param i t)) = _
    rw [← hij, Homeomorph.symm_apply_apply]
  simp only [hol, ← pull_comp, hc]

lemma ext_supp (h1 : SurfTop) {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ}
    (hα : α ∈ Vsp n Z) {i : Y.boundaryIndex} {j : Z.toExtendedSurface.boundaryIndex}
    (hij : ∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param i t))
    (ρ : Coc (ZMod n) Y.carrier) (hρ : hol Y i ρ ≠ (Z.label j).1) : ext e α ρ = 0 := by
  by_cases h : ∃ ρ', Pres e ρ ρ'
  · simp only [ext, dif_pos h]
    obtain ⟨g, -, hg⟩ := h.choose_spec
    refine hα.supp _ j ?_
    rw [← hol_pull e h1 hij, ← hol_add_cob Y i _ g, ← hg]
    exact hρ
  · simp only [ext, dif_neg h]

variable [Fintype Y.boundaryIndex]

def wv (m : Y.boundaryIndex → Lab n) (t : Y.boundaryIndex → ZMod n) : ℂ :=
  ∏ i, chi n (m i).2 (t i)

lemma wv_add (m : Y.boundaryIndex → Lab n) (s t : Y.boundaryIndex → ZMod n) :
    wv m (s + t) = wv m s * wv m t := by
  simp only [wv, Pi.add_apply, chi_add, Finset.prod_mul_distrib]

def beta (α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ) (m : Y.boundaryIndex → Lab n)
    (ρ : Coc (ZMod n) Y.carrier) : ℂ :=
  if ∀ i, hol Y i ρ = (m i).1 then
    ((n : ℂ)⁻¹) ^ Fintype.card Y.boundaryIndex *
      ∑ t : Y.boundaryIndex → ZMod n, wv m (-t) * ext e α (ρ + cob (bump Y t))
  else 0

lemma beta_mem (h3 : GlueExact (ZMod n)) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    (m : Y.boundaryIndex → Lab n) : beta e α m ∈ Vsp n ⟨Y, m⟩ := by
  refine ⟨fun ρ g => ?_, fun ρ i h => ?_⟩
  · simp only [beta, hol_add_cob]
    split_ifs
    · set s : Y.boundaryIndex → ZMod n := fun i => g (bp Y i)
      have hg0 : ∀ i, (g - bump Y s) (bp Y i) = 0 := fun i => by
        simp [bump_bp, s]
      have hw : wt n ⟨Y, m⟩ g = wv m s := finprod_eq_prod_of_fintype _
      have key : ∀ t, ext e α (ρ + cob g + cob (bump Y t)) =
          ext e α (ρ + cob (bump Y (s + t))) := fun t => by
        rw [← ext_add_cob e h3 he hα (ρ + cob (bump Y (s + t))) _ hg0]
        congr 1
        rw [bump_add, map_add, map_sub]; abel
      simp only [key, hw]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft s)
        (fun t => wv m (-t) * ext e α (ρ + cob (bump Y (s + t))))
        (fun u => wv m s * (wv m (-u) * ext e α (ρ + cob (bump Y u)))) (fun t => ?_)
      simp only [Equiv.coe_addLeft]
      rw [show -t = s + -(s + t) by abel, wv_add]; ring
    · rw [mul_zero]
  · simp only [beta]
    rw [if_neg (fun hh => h (hh i))]

lemma beta_cob_q (h3 : GlueExact (ZMod n)) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    (m : Y.boundaryIndex → Lab n) (ρ : Coc (ZMod n) Y.carrier)
    (k : Z.toExtendedSurface.carrier → ZMod n) :
    beta e α m (ρ + cob (k ∘ qmap Y τ Z.toExtendedSurface e)) = wt n Z k * beta e α m ρ := by
  simp only [beta, hol_add_cob]
  split_ifs
  · have h : ∀ t, ext e α (ρ + cob (k ∘ qmap Y τ Z.toExtendedSurface e) + cob (bump Y t)) =
        wt n Z k * ext e α (ρ + cob (bump Y t)) := fun t => by
      rw [← ext_cob_q e h3 he hα]; congr 1; abel
    simp only [h]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  · rw [mul_zero]

lemma beta_zero_of_wt (h3 : GlueExact (ZMod n)) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    (m : Y.boundaryIndex → Lab n) (k : Z.toExtendedSurface.carrier → ZMod n)
    (hk : wt n ⟨Y, m⟩ (k ∘ qmap Y τ Z.toExtendedSurface e) ≠ wt n Z k)
    (ρ : Coc (ZMod n) Y.carrier) : beta e α m ρ = 0 := by
  have h1 := ((mem_Vsp n).1 (beta_mem e h3 he hα m)).equiv ρ (k ∘ qmap Y τ Z.toExtendedSurface e)
  rw [beta_cob_q e h3 he hα] at h1
  have h2 : (wt n ⟨Y, m⟩ (k ∘ qmap Y τ Z.toExtendedSurface e) - wt n Z k) * beta e α m ρ = 0 := by
    rw [sub_mul, ← h1]; exact sub_self _
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hk)

lemma chi_one_ne {b b' : ZMod n} (h : b ≠ b') : chi n b 1 ≠ chi n b' 1 := by
  intro h'
  apply h
  have := ZMod.injective_stdAddChar (N := n) (by simpa only [chi, one_mul] using h')
  exact this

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

lemma sum_wv (a : Y.boundaryIndex → ZMod n) (t : Y.boundaryIndex → ZMod n) :
    ∑ b : Y.boundaryIndex → ZMod n, wv (fun i => (a i, b i)) (-t) =
      if t = 0 then (n : ℂ) ^ Fintype.card Y.boundaryIndex else 0 := by
  simp only [wv, Pi.neg_apply]
  rw [← Fintype.prod_sum (fun i b => chi n b (-t i))]
  simp only [sum_chi, neg_eq_zero]
  split_ifs with ht
  · subst ht; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    simp only [Pi.zero_apply] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sum_beta_snd {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ}
    (ρ : Coc (ZMod n) Y.carrier) :
    ∑ b : Y.boundaryIndex → ZMod n, beta e α (fun i => (hol Y i ρ, b i)) ρ = ext e α ρ := by
  simp only [beta, implies_true, ↓reduceIte]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_wv, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, bump_zero, map_zero, add_zero]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

lemma sum_beta {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ}
    (ρ : Coc (ZMod n) Y.carrier) :
    ∑ m : Y.boundaryIndex → Lab n, beta e α m ρ = ext e α ρ := by
  rw [← sum_beta_snd e ρ]
  rw [← (Equiv.arrowProdEquivProdArrow Y.boundaryIndex (fun _ => ZMod n)
    (fun _ => ZMod n)).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun i => hol Y i ρ)]
  · rfl
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [beta]
    rw [if_neg]
    intro h
    exact ha (funext fun i => (h i).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype Y.boundaryIndex] in
lemma param_eq {a b : Y.boundaryIndex} {s t : stdPLCircle} (h : Y.param a s = Y.param b t) :
    a = b ∧ s = t := by
  have hab : a = b := by
    by_contra hab
    exact Set.disjoint_left.1 (Y.param_disjoint hab) ⟨s, rfl⟩ ⟨t, h.symm⟩
  subst hab
  exact ⟨rfl, Y.param_injective a h⟩

lemma vtx0_swap (k : Fin (2 + 1)) :
    (vtx 0 : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 k) = (vtx 0 : Fin (2 + 1) →₀ ℝ) k := by
  show (Finsupp.single (0 : Fin (2 + 1)) (1 : ℝ)) (Equiv.swap 1 2 k) = Finsupp.single 0 1 k
  rw [Finsupp.single_apply, Finsupp.single_apply]
  fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne]

lemma vtx_swap {s t : stdPLCircle}
    (h : (t : Fin (2 + 1) →₀ ℝ) = Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ)) :
    s = vtx 0 ↔ t = vtx 0 := by
  constructor
  · rintro rfl
    apply Subtype.ext
    rw [h]
    ext k
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap, vtx0_swap]
  · rintro rfl
    apply Subtype.ext
    ext k
    have := DFunLike.congr_fun h (Equiv.swap 1 2 k)
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap, Equiv.swap_apply_self] at this
    rw [← this, vtx0_swap]

omit [NeZero n] [Fintype Y.boundaryIndex] in
lemma fibre (he : Y.IsGluingVia τ Z.toExtendedSurface e) {i k : Y.boundaryIndex}
    (h : qmap Y τ Z.toExtendedSurface e (bp Y k) = qmap Y τ Z.toExtendedSurface e (bp Y i)) :
    k = i ∨ k = τ i := by
  have hq : Y.gluingMap τ (bp Y k) = Y.gluingMap τ (bp Y i) := e.symm.injective h
  have hr := Quot.eqvGen_exact hq
  let P : Y.carrier → Prop := fun x => ∃ c, (c = i ∨ c = τ i) ∧ bp Y c = x
  have step : ∀ x y, Y.GluingRel τ x y → (P x ↔ P y) := by
    rintro x y ⟨a, -, s, t, hst, rfl, rfl⟩
    constructor
    · rintro ⟨c, hc, hcx⟩
      obtain ⟨rfl, hs⟩ := param_eq hcx
      refine ⟨τ c, ?_, ?_⟩
      · rcases hc with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (he.1 _)
      · show Y.param _ (vtx 0) = _
        rw [(vtx_swap hst).1 hs.symm]
    · rintro ⟨c, hc, hcy⟩
      obtain ⟨hca, hct⟩ := param_eq hcy
      have hac : a = τ c := by rw [hca, he.1 a]
      refine ⟨a, ?_, ?_⟩
      · rcases hc with rfl | rfl
        · exact Or.inr hac
        · exact Or.inl (hac.trans (he.1 _))
      · show Y.param a (vtx 0) = _
        rw [(vtx_swap hst).2 hct.symm]
  have key : ∀ x y, Relation.EqvGen (Y.GluingRel τ) x y → (P x ↔ P y) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact step x y h
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨c, hc, hck⟩ := (key _ _ hr).2 ⟨i, Or.inl rfl, rfl⟩
  rw [← bp_inj Y hck]; exact hc

omit [NeZero n] [Fintype Y.boundaryIndex] in
lemma q_bp_tau (hτ : Function.Involutive τ) (i : Y.boundaryIndex) :
    qmap Y τ Z.toExtendedSurface e (bp Y (τ i)) = qmap Y τ Z.toExtendedSurface e (bp Y i) := by
  by_cases hi : τ i = i
  · rw [hi]
  · show e.symm (Quot.mk _ _) = e.symm (Quot.mk _ _)
    congr 1
    refine (Quot.sound ⟨i, ⟨hi, hτ i⟩, vtx 0, vtx 0, ?_, rfl, rfl⟩).symm
    ext k
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap, vtx0_swap]

omit [Fintype Y.boundaryIndex] in
def GLP (m : Y.boundaryIndex → Lab n) : Prop :=
  (∀ i, τ i ≠ i → m (τ i) = dual (m i)) ∧ ∀ j i, τ i = i →
    (∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param i t)) → m i = Z.label j

def ind {X : Type} (z : X) : X → ZMod n := fun x => if x = z then 1 else 0

lemma chi_one_zero : chi n 0 1 = 1 := by simp [chi]

lemma chi_one_mul (b b' : ZMod n) : chi n b 1 * chi n b' 1 = chi n (b + b') 1 := by
  simp only [chi, one_mul, AddChar.map_add_eq_mul]

omit [Fintype Y.boundaryIndex] in
lemma wt_ind_glued (he : Y.IsGluingVia τ Z.toExtendedSurface e) {i : Y.boundaryIndex}
    (hi : τ i ≠ i) : wt n Z (ind (qmap Y τ Z.toExtendedSurface e (bp Y i))) = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun j => ?_
  obtain ⟨i', hi', h⟩ := bpZ e he j
  rw [h, ind, if_neg, chi_zero]
  intro hq
  rcases fibre e he hq with rfl | rfl
  · exact hi hi'
  · exact hi (hi'.symm.trans (he.1 i))

omit [Fintype Y.boundaryIndex] in
lemma wt_ind_unglued {i : Y.boundaryIndex} {j : Z.toExtendedSurface.boundaryIndex}
    (hij : bp Z.toExtendedSurface j = qmap Y τ Z.toExtendedSurface e (bp Y i)) :
    wt n Z (ind (qmap Y τ Z.toExtendedSurface e (bp Y i))) = chi n (Z.label j).2 1 := by
  rw [wt, finprod_eq_single _ j, ind, if_pos hij]
  intro j' hj'
  rw [ind, if_neg, chi_zero]
  rw [← hij]; exact fun h => hj' (bp_inj _ h)

lemma wtY_ind_glued (he : Y.IsGluingVia τ Z.toExtendedSurface e) (m : Y.boundaryIndex → Lab n)
    {i : Y.boundaryIndex} (hi : τ i ≠ i) :
    wt n ⟨Y, m⟩ (ind (qmap Y τ Z.toExtendedSurface e (bp Y i)) ∘ qmap Y τ Z.toExtendedSurface e) =
      chi n ((m i).2 + (m (τ i)).2) 1 := by
  rw [wt, finprod_eq_prod_of_fintype, Fintype.prod_eq_mul i (τ i) (Ne.symm hi), ← chi_one_mul]
  · simp only [Function.comp_apply, ind, q_bp_tau e he.1, ↓reduceIte]
  · rintro x ⟨hx1, hx2⟩
    simp only [Function.comp_apply, ind]
    rw [if_neg, chi_zero]
    intro hq
    rcases fibre e he hq with h | h
    · exact hx1 h
    · exact hx2 h

omit [Fintype Y.boundaryIndex] in
lemma wtY_ind_unglued (he : Y.IsGluingVia τ Z.toExtendedSurface e) (m : Y.boundaryIndex → Lab n)
    {i : Y.boundaryIndex} (hi : τ i = i) :
    wt n ⟨Y, m⟩ (ind (qmap Y τ Z.toExtendedSurface e (bp Y i)) ∘ qmap Y τ Z.toExtendedSurface e) =
      chi n (m i).2 1 := by
  rw [wt, finprod_eq_single _ i]
  · simp only [Function.comp_apply, ind, ↓reduceIte]
  · intro x hx
    simp only [Function.comp_apply, ind]
    rw [if_neg, chi_zero]
    intro hq
    rcases fibre e he hq with h | h
    · exact hx h
    · exact hx (h.trans hi)

lemma beta_nonGL (h1 : SurfTop) (h3 : GlueExact (ZMod n))
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    (m : Y.boundaryIndex → Lab n) (hm : ¬ GLP e m) (ρ' : Coc (ZMod n) Z.toExtendedSurface.carrier) :
    beta e α m (pull (qmap Y τ Z.toExtendedSurface e) ρ') = 0 := by
  rcases not_and_or.1 hm with hA | hB
  · push Not at hA
    obtain ⟨i, hi, hmi⟩ := hA
    change m (τ i) ≠ -(m i) at hmi
    by_cases h1c : (m (τ i)).1 = -(m i).1
    · have h2c : (m i).2 + (m (τ i)).2 ≠ 0 := by
        intro h
        apply hmi
        refine Prod.ext h1c ?_
        rw [Prod.snd_neg, eq_neg_iff_add_eq_zero, add_comm, h]
      refine beta_zero_of_wt e h3 he hα m (ind (qmap Y τ Z.toExtendedSurface e (bp Y i))) ?_ _
      rw [wtY_ind_glued e he m hi, wt_ind_glued e he hi, ← chi_one_zero (n := n)]
      exact chi_one_ne h2c
    · simp only [beta]
      rw [if_neg]
      intro h
      apply h1c
      rw [← h, ← h, (h3 Y τ Z.toExtendedSurface e he).1 ρ' i hi]
  · push Not at hB
    obtain ⟨j, i, hi, hij, hmi⟩ := hB
    have hbp : bp Z.toExtendedSurface j = qmap Y τ Z.toExtendedSurface e (bp Y i) := by
      show _ = e.symm (Y.gluingMap τ (Y.param i (vtx 0)))
      rw [← hij, Homeomorph.symm_apply_apply]; rfl
    by_cases h1c : (m i).1 = (Z.label j).1
    · have h2c : (m i).2 ≠ (Z.label j).2 := fun h => hmi (Prod.ext h1c h)
      refine beta_zero_of_wt e h3 he hα m (ind (qmap Y τ Z.toExtendedSurface e (bp Y i))) ?_ _
      rw [wtY_ind_unglued e he m hi, wt_ind_unglued e hbp]
      exact chi_one_ne h2c
    · simp only [beta]
      split_ifs with h
      · rw [Finset.sum_eq_zero, mul_zero]
        intro t _
        rw [ext_supp e h1 hα hij, mul_zero]
        rw [hol_add_cob, h]; exact h1c
      · rfl

lemma sum_GL (h1 : SurfTop) (h3 : GlueExact (ZMod n))
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    {α : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ} (hα : α ∈ Vsp n Z)
    (ρ' : Coc (ZMod n) Z.toExtendedSurface.carrier) :
    ∑ m : {m // GLP e m}, beta e α m.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ') = α ρ' := by
  rw [← ext_eq e h3 he hα (ρ := pull (qmap Y τ Z.toExtendedSurface e) ρ') (ρ' := ρ')
    ⟨0, fun _ => rfl, by rw [map_zero, add_zero]⟩, ← sum_beta e,
    ← Fintype.sum_subtype_add_sum_subtype (GLP e)]
  have hz : ∑ m : {m // ¬ GLP e m}, beta e α m.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ') = 0 :=
    Finset.sum_eq_zero (fun m _ => beta_nonGL e h1 h3 he hα m.1 m.2 ρ')
  rw [hz, add_zero]

end
end GlueSurjectivity

namespace GlueSurjectivity
open scoped Classical in
theorem glueSurjective (h1 : SurfTop) (_h2 : GlueIdx) (h3 : GlueExact (ZMod n)) (hm : GlueMem n) :
    ∀ Y τ Z e he, Function.Surjective (glueBack hm (Y := Y) (τ := τ) (Z := Z) e he) := by
  intro Y τ Z e he α
  have : Fintype Y.boundaryIndex := @Fintype.ofFinite _ (h1 Y).2.2.2.1
  let : Fintype (Y.GluingLabelings τ Z e) := Subtype.fintype (GLP e)
  refine ⟨∑ m : Y.GluingLabelings τ Z e, DirectSum.of (fun m => Vsp n ⟨Y, m.1⟩) m
    ⟨beta e α.1 m.1, beta_mem e h3 he α.2 m.1⟩, ?_⟩
  apply Subtype.ext
  funext ρ'
  rw [map_sum]
  simp only [glueBack, ← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof, LinearMap.restrict_apply]
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact (Fintype.sum_equiv (Equiv.refl _ : Y.GluingLabelings τ Z e ≃ {m // GLP e m}) _
    (fun m => beta e α.1 m.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ'))
    (fun _ => rfl)).trans (sum_GL e h1 h3 he α.2 ρ')
end GlueSurjectivity

namespace GlueSurjectivity
theorem glueBij (h1 : SurfTop) (h2 : GlueIdx) (h3 : GlueExact (ZMod n)) (hm : GlueMem n)
    (hinj : ∀ Y τ Z e he, Function.Injective (glueBack hm (Y := Y) (τ := τ) (Z := Z) e he)) :
    GlueBij n hm :=
  fun Y τ Z e he => ⟨hinj Y τ Z e he, glueSurjective n h1 h2 h3 hm Y τ Z e he⟩

end GlueSurjectivity

end DijkgraafWitten
