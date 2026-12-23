import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Mathlib.Algebra.Homology.TotalComplex

/-!
# Quasi-isomorphisms of total complexes of bounded bicomplexes

For bicomplexes of modules that vanish in large first degrees, a map whose restriction to each
first degree is a quasi-isomorphism induces a quasi-isomorphism of total complexes. Although a
total degree may contain infinitely many summands, an element has finitely many non-zero
components, so one can argue by descending the smallest of them. This is what makes totalised bar
complexes preserve quasi-isomorphisms of unbounded complexes.

## Main results

* `HomologicalComplex₂.quasiIso_totalMap_of_bounded`
* `HomologicalComplex₂.acyclic_total_of_bounded`
-/

universe v u

open CategoryTheory Limits

namespace HomologicalComplex₂

variable {R : Type u} [Ring R]
  {K L : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]

variable (K) in
/-- The inclusion of the summand `K^{p,q}` in degree `n` of the total complex. -/
noncomputable abbrev summandι (p q n : ℤ) (h : p + q = n) :
    (K.X p).X q ⟶ (K.total (ComplexShape.up ℤ)).X n :=
  K.ιTotal (ComplexShape.up ℤ) p q n h

variable (K) in
/-- The component in first degree `p` of degree `n` of the total complex, zero unless
`p + q = n`. -/
noncomputable def component (n p q : ℤ) :
    (K.total (ComplexShape.up ℤ)).X n ⟶ (K.X p).X q :=
  K.totalDesc fun i j _ => if h : i = p ∧ j = q then (K.XXIsoOfEq _ _ _ h.1 h.2).hom else 0

theorem component_summandι_self (n p q : ℤ) (h : p + q = n) (y : (K.X p).X q) :
    component K n p q (summandι K p q n h y) = y := by
  have e : summandι K p q n h ≫ component K n p q = 𝟙 _ := by
    simp [component]
  exact congr($e y)

theorem component_summandι_ne (n i j p q : ℤ) (h : i + j = n) (hne : i ≠ p) (y : (K.X i).X j) :
    component K n p q (summandι K i j n h y) = 0 := by
  have e : summandι K i j n h ≫ component K n p q = 0 := by
    simp [component, dif_neg (fun h' : i = p ∧ j = q => hne h'.1)]
  exact congr($e y)

/-- Every element of the total complex is a sum of elements of summands. -/
theorem exists_summands_induction {n : ℤ} (motive : (K.total (ComplexShape.up ℤ)).X n → Prop)
    (h0 : motive 0) (hι : ∀ p q (h : p + q = n) y, motive (summandι K p q n h y))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) (x : (K.total (ComplexShape.up ℤ)).X n) :
    motive x := by
  let S : Submodule R ((K.total (ComplexShape.up ℤ)).X n) :=
    ⨆ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, LinearMap.range (summandι K _ _ n pq.2).hom
  have hS : S = ⊤ := by
    have : ModuleCat.ofHom S.mkQ = 0 := by
      refine total.hom_ext _ fun p q h => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      exact (Submodule.Quotient.mk_eq_zero S).2
        (Submodule.mem_iSup_of_mem (⟨(p, q), h⟩ : {pq : ℤ × ℤ // pq.1 + pq.2 = n}) ⟨y, rfl⟩)
    exact eq_top_iff.2 fun z _ => (Submodule.Quotient.mk_eq_zero S).1 congr($this z)
  refine Submodule.iSup_induction _ (motive := motive) (hS ▸ Submodule.mem_top : x ∈ S)
    (fun pq z hz => ?_) h0 hadd
  obtain ⟨y, rfl⟩ := hz
  exact hι _ _ pq.2 y

/-- An element has only finitely many non-zero components. -/
theorem exists_finset_components {n : ℤ} (x : (K.total (ComplexShape.up ℤ)).X n) :
    ∃ s : Finset ℤ, ∀ p ∉ s, component K n p (n - p) x = 0 := by
  classical
  induction x using exists_summands_induction with
  | h0 => exact ⟨∅, fun p _ => map_zero _⟩
  | hι p q h y =>
    exact ⟨{p}, fun i hi => component_summandι_ne _ _ _ _ _ h
      (fun e => hi (Finset.mem_singleton.2 e.symm)) y⟩
  | hadd x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun p hp => ?_⟩
    rw [Finset.mem_union, not_or] at hp
    rw [map_add, hs p hp.1, ht p hp.2, add_zero]

/-- An element all whose components vanish is zero. -/
theorem eq_zero_of_components {n : ℤ} (x : (K.total (ComplexShape.up ℤ)).X n)
    (hx : ∀ p, component K n p (n - p) x = 0) : x = 0 := by
  classical
  suffices h : ∃ s : Finset ℤ, (∀ p ∉ s, component K n p (n - p) x = 0) ∧
      x = ∑ p ∈ s, summandι K p (n - p) n (add_sub_cancel p n) (component K n p (n - p) x) by
    obtain ⟨s, -, hs⟩ := h
    rw [hs]
    exact Finset.sum_eq_zero fun p _ => by rw [hx p, map_zero]
  clear hx
  induction x using exists_summands_induction with
  | h0 => exact ⟨∅, fun p _ => map_zero _, by simp⟩
  | hι p q h y =>
    obtain rfl : q = n - p := by omega
    refine ⟨{p}, fun i hi => component_summandι_ne _ _ _ _ _ h
      (fun e => hi (Finset.mem_singleton.2 e.symm)) y, ?_⟩
    rw [Finset.sum_singleton, component_summandι_self]
  | hadd x y hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s ∪ t, fun p hp => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hp
      rw [map_add, hs p hp.1, ht p hp.2, add_zero]
    · conv_lhs => rw [hsx, hty]
      simp only [map_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hs p hp, map_zero]
      · exact Finset.sum_subset Finset.subset_union_right fun p _ hp => by rw [ht p hp, map_zero]

/-- Horizontal differentials commute with the identifications of equal degrees. -/
theorem d_f_XXIsoOfEq_hom (M : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)) {i i' p q q' : ℤ} (h : i' = p) (h' : q = q') :
    (M.d i i').f q ≫ (M.XXIsoOfEq _ _ _ h h').hom =
      (M.XXIsoOfEq _ _ _ rfl h').hom ≫ (M.d i p).f q' := by
  subst h h'
  simp

/-- The component of a differential: the vertical differential of the component, with its sign,
plus the horizontal differential of the previous one. -/
theorem component_d (n m : ℤ) (h : n + 1 = m) (p : ℤ) :
    (K.total (ComplexShape.up ℤ)).d n m ≫ component K m p (m - p) =
      component K n (p - 1) (m - p) ≫ (K.d (p - 1) p).f (m - p) +
        p.negOnePow • (component K n p (n - p) ≫ (K.X p).d (n - p) (m - p)) := by
  refine total.hom_ext _ fun i j hij => ?_
  obtain rfl : j = n - i := by
    simp only [ComplexShape.π_def] at hij
    omega
  simp only [total_d, Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc, ι_D₁, ι_D₂]
  rw [d₁_eq _ _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) _ _ (by simp; omega),
    d₂_eq _ _ _ (show (ComplexShape.up ℤ).Rel (n - i) (m - i) by simp; omega) _ (by simp)]
  simp only [component, Category.assoc, ι_totalDesc, Linear.units_smul_comp,
    Linear.comp_units_smul, ι_totalDesc_assoc]
  congr 1
  · by_cases h₁ : i + 1 = p
    · rw [dif_pos (by omega), dif_pos (by omega)]
      obtain rfl : i = p - 1 := by omega
      simp [d_f_XXIsoOfEq_hom K h₁ (show n - (p - 1) = m - p by omega)]
    · rw [dif_neg (by omega), dif_neg (by omega)]
      simp
  · by_cases h₁ : i = p
    · subst h₁
      simp
    · rw [dif_neg (by omega), dif_neg (by omega)]
      simp

/-- A map of bicomplexes acts componentwise. -/
theorem component_map (φ : K ⟶ L) (n p q : ℤ) :
    (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)).f n ≫ component L n p q =
      component K n p q ≫ (φ.f p).f q := by
  refine total.hom_ext _ fun i j hij => ?_
  simp only [component, ιTotal_map_assoc, ι_totalDesc, ι_totalDesc_assoc]
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [dif_neg h]

/-- A map of bicomplexes of modules, vanishing in large first degrees, that is a
quasi-isomorphism in each first degree induces a quasi-isomorphism of total complexes. -/
theorem quasiIso_totalMap_of_bounded (φ : K ⟶ L) (b : ℤ) (hK : ∀ p, b < p → IsZero (K.X p))
    (hL : ∀ p, b < p → IsZero (L.X p)) (hφ : ∀ p, QuasiIso (φ.f p)) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) := by
  classical
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  set f := HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)
  have cd {M : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
      [M.HasTotal (ComplexShape.up ℤ)] (i j : ℤ) (h : i + 1 = j) (p : ℤ)
      (z : (M.total (ComplexShape.up ℤ)).X i) :
      component M j p (j - p) ((M.total (ComplexShape.up ℤ)).d i j z) =
        (M.d (p - 1) p).f (j - p) (component M i (p - 1) (j - p) z) +
          p.negOnePow • (M.X p).d (i - p) (j - p) (component M i p (i - p) z) :=
    congr($(component_d i j h p) z)
  have cm (i p q : ℤ) (z : (K.total (ComplexShape.up ℤ)).X i) :
      component L i p q (f.f i z) = (φ.f p).f q (component K i p q z) :=
    congr($(component_map φ i p q) z)
  suffices h : ∀ a : ℤ, ∀ (x : (K.total (ComplexShape.up ℤ)).X m)
      (y : (L.total (ComplexShape.up ℤ)).X n), (∀ p < a, component K m p (m - p) x = 0) →
      (∀ p < a, component L n p (n - p) y = 0) → (K.total _).d m o x = 0 →
      f.f m x + (L.total _).d n m y = 0 →
        ∃ (x' : (K.total (ComplexShape.up ℤ)).X n) (y' : (L.total (ComplexShape.up ℤ)).X k),
          (K.total _).d n m x' = -x ∧ f.f n x' + (L.total _).d k n y' = y by
    obtain ⟨s, hs⟩ := exists_finset_components x
    obtain ⟨t, ht⟩ := exists_finset_components y
    obtain ⟨a, ha⟩ : ∃ a, ∀ p ∈ s ∪ t, a ≤ p :=
      ⟨-((s ∪ t).sum fun p => |p|), fun p hp => by
        have := Finset.single_le_sum (f := fun p : ℤ => |p|) (fun i _ => abs_nonneg i) hp
        have := neg_abs_le p
        omega⟩
    refine h a x y (fun p hp => hs p fun hmem => ?_) (fun p hp => ht p fun hmem => ?_) hx hxy
    · exact absurd (ha p (Finset.mem_union_left _ hmem)) (by omega)
    · exact absurd (ha p (Finset.mem_union_right _ hmem)) (by omega)
  clear hx hxy x y
  intro a
  induction hab : (b + 1 - a).toNat generalizing a with
  | zero =>
    intro x y hxa hya _ _
    have hzero {M : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
        (hM : ∀ p, b < p → IsZero (M.X p)) (p q : ℤ) (hp : b < p) (z : (M.X p).X q) : z = 0 :=
      congr($(((HomologicalComplex.eval _ _ q).map_isZero (hM p hp)).eq_of_src (𝟙 _) 0) z)
    obtain rfl : x = 0 := eq_zero_of_components x fun p =>
      (lt_or_ge p a).elim (hxa p) fun h => hzero hK p _ (by omega) _
    obtain rfl : y = 0 := eq_zero_of_components y fun p =>
      (lt_or_ge p a).elim (hya p) fun h => hzero hL p _ (by omega) _
    exact ⟨0, 0, by simp, by simp⟩
  | succ N ih =>
    intro x y hxa hya hx hxy
    have hx_a : (K.X a).d (m - a) (o - a) (component K m a (m - a) x) = 0 := by
      have h1 := cd m o hm a x
      rw [hx, map_zero, show component K m (a - 1) (o - a) x = 0 by
        rw [show o - a = m - (a - 1) by omega]; exact hxa _ (by omega), map_zero, zero_add,
        eq_comm, smul_eq_zero_iff_eq] at h1
      exact h1
    have hxy_a : (φ.f a).f (m - a) (component K m a (m - a) x) +
        a.negOnePow • (L.X a).d (n - a) (m - a) (component L n a (n - a) y) = 0 := by
      have h1 := congr(component L m a (m - a) $hxy)
      rw [map_zero, map_add, cm, cd n m hn a y, show component L n (a - 1) (m - a) y = 0 by
        rw [show m - a = n - (a - 1) by omega]; exact hya _ (by omega), map_zero, zero_add] at h1
      exact h1
    obtain ⟨u, w, hu, hw⟩ := (CochainComplex.quasiIso_iff_relativeBoundary (φ.f a)).1 (hφ a)
      (k - a) (n - a) (m - a) (o - a) (by omega) (by omega) (by omega)
      (component K m a (m - a) x) (a.negOnePow • component L n a (n - a) y) hx_a
      (by rw [Units.smul_def, map_zsmul, ← Units.smul_def]; exact hxy_a)
    let u' := summandι K a (n - a) n (by omega) (a.negOnePow • u)
    let w' := summandι L a (k - a) k (by omega) w
    have hu' : component K m a (m - a) ((K.total _).d n m u') = -component K m a (m - a) x := by
      rw [cd n m hn a, component_summandι_ne _ _ _ _ _ _ (by omega), map_zero, zero_add,
        component_summandι_self, Units.smul_def, Units.smul_def, map_zsmul, smul_smul,
        Int.units_coe_mul_self, one_smul, hu]
    have hxa' : ∀ p < a + 1, component K m p (m - p) (x + (K.total _).d n m u') = 0 := by
      intro p hp
      rw [map_add]
      rcases (Int.lt_add_one_iff.1 hp).lt_or_eq with h' | rfl
      · rw [hxa p h', zero_add, cd n m hn p, component_summandι_ne _ _ _ _ _ _ (by omega),
          component_summandι_ne _ _ _ _ _ _ (by omega)]
        simp
      · rw [hu', add_neg_cancel]
    have hya' : ∀ p < a + 1,
        component L n p (n - p) (y - f.f n u' - (L.total _).d k n w') = 0 := by
      intro p hp
      rw [map_sub, map_sub, cm, cd k n hk p]
      rcases (Int.lt_add_one_iff.1 hp).lt_or_eq with h' | rfl
      · rw [hya p h', component_summandι_ne _ _ _ _ _ _ (by omega),
          component_summandι_ne _ _ _ _ _ _ (by omega),
          component_summandι_ne _ _ _ _ _ _ (by omega)]
        simp
      · rw [component_summandι_self, component_summandι_self,
          component_summandι_ne _ _ _ _ _ _ (by omega), map_zero, zero_add,
          Units.smul_def, Units.smul_def, map_zsmul, sub_sub, ← smul_add, hw, Units.smul_def,
          smul_smul, Int.units_coe_mul_self, one_smul, sub_self]
    obtain ⟨x', y', hx', hy'⟩ := ih (a + 1) (by omega) (x + (K.total _).d n m u')
      (y - f.f n u' - (L.total _).d k n w') hxa' hya'
      (by rw [map_add, hx, zero_add]; exact congr($((K.total _).d_comp_d n m o) u'))
      (by
        rw [map_add, map_sub, map_sub, CochainComplex.f_d_apply,
          show (L.total _).d n m ((L.total _).d k n w') = 0 from
            congr($((L.total _).d_comp_d k n m) w'), sub_zero, ← hxy]
        abel)
    refine ⟨x' + u', y' + w', ?_, ?_⟩
    · rw [map_add, hx']
      abel
    · rw [map_add, map_add]
      have : f.f n x' + (L.total _).d k n y' = y - f.f n u' - (L.total _).d k n w' := hy'
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq] at this
      rw [← this]
      abel

/-- The total complex of a bicomplex of modules that vanishes in large first degrees and is
acyclic in each first degree is acyclic. -/
theorem acyclic_total_of_bounded (b : ℤ) (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p, (K.X p).Acyclic) : (K.total (ComplexShape.up ℤ)).Acyclic := by
  intro n
  rw [(K.total _).exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have h0 : HomologicalComplex₂.total.map (0 : K ⟶ K) (ComplexShape.up ℤ) = 0 :=
    HomologicalComplex.hom_ext _ _ fun i => total.hom_ext _ fun p q _ => by simp
  have := quasiIso_totalMap_of_bounded (0 : K ⟶ K) b hK hK fun p => ?_
  · obtain ⟨z, w, hz, hw⟩ := (CochainComplex.quasiIso_iff_relativeBoundary _).1 this
      (n - 1) n (n + 1) (n + 1 + 1) (sub_add_cancel n 1) rfl rfl 0 x (map_zero _)
      (by rw [map_zero, zero_add]; exact hx)
    rw [h0] at hw
    refine ⟨w, ?_⟩
    simp only [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, zero_add]
      at hw
    exact hw
  · rw [quasiIso_iff]
    intro i
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).2
      ⟨0, ((h p i).isZero_homology).eq_of_src _ _, ((h p i).isZero_homology).eq_of_src _ _⟩

end HomologicalComplex₂
