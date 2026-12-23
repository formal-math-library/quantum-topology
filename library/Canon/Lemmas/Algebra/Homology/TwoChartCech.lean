import Canon.Lemmas.Algebra.Homology.LocalizedHomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Canon.Lemmas.LaurentPolynomial.TwoChart

/-!
# Čech cohomology of a projective line in two charts

A system on the subsets of two indices `a < b` whose values are `R[X]`, `R[X]` and `R[T;T⁻¹]`,
with the restrictions `p ↦ p(T)` and `q ↦ T ^ m q(T⁻¹)`, is that of `O(m)` on the projective line.
Its ordered complex has cohomology `R` in degree zero for `m = 0`, none for `m = -1`, and `R` in
degree one, read off at `T⁻¹`, for `m = -2`.  This is the pushforward along a projective line
bundle on a chart where the bundle is trivial.

## Main results

* `CategoryTheory.ShortComplex.exists_homology_iso`: homology from a map on the middle term.
* `CategoryTheory.FinsetComplex.IsTwoChart.isZero_homology_of_two_le`, `isZero_homology_zero`,
  `isZero_homology_one`: the vanishing.
* `CategoryTheory.FinsetComplex.IsTwoChart.exists_homology_zero_iso`: the constants of `O`.
* `CategoryTheory.FinsetComplex.IsTwoChart.exists_homology_one_iso`: the residue of `O(-2)`.
-/

universe u v

open CategoryTheory Limits LaurentPolynomial

noncomputable section

namespace CategoryTheory.ShortComplex

variable {R : Type u} [CommRing R] {S : ShortComplex (ModuleCat.{v} R)}

/-- A map on the middle term that kills boundaries, is onto on cycles and detects boundaries
computes the homology. -/
theorem exists_homology_iso {M : ModuleCat.{v} R} (φ : S.X₂ ⟶ M) (h₁ : ∀ w, φ (S.f w) = 0)
    (hsurj : ∀ y, ∃ x, S.g x = 0 ∧ φ x = y)
    (hinj : ∀ x, S.g x = 0 → φ x = 0 → ∃ w, S.f w = x) :
    ∃ e : S.homology ≅ M, S.homologyπ ≫ e.hom = S.iCycles ≫ φ := by
  have hf : S.f ≫ φ = 0 := ModuleCat.hom_ext (LinearMap.ext h₁)
  let ψ : S.homology ⟶ M := S.descHomology (S.iCycles ≫ φ) (by rw [toCycles_i_assoc, hf])
  have hψ : S.homologyπ ≫ ψ = S.iCycles ≫ φ := S.π_descHomology _ _
  have hψ' (z : S.cycles) : ψ (S.homologyπ z) = φ (S.iCycles z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hψ) z
  have : IsIso ψ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(injective_iff_map_eq_zero ψ.hom).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := S.homologyπ_surjective x
      refine (S.homologyπ_eq_zero_iff z).2 (hinj _ ?_ ((hψ' z).symm.trans hx))
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.iCycles_g) z
    · obtain ⟨x, hx, rfl⟩ := hsurj y
      obtain ⟨z, rfl⟩ := exists_iCycles_eq x hx
      exact ⟨_, hψ' z⟩
  exact ⟨asIso ψ, hψ⟩

end CategoryTheory.ShortComplex

namespace CategoryTheory.FinsetComplex

variable {R : Type u} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι]
  {G : Finset ι ⥤ ModuleCat.{u} R}

/-- A map on the cochains of degree zero that is bijective on cocycles computes the cohomology in
degree zero. -/
theorem exists_homology_zero_iso_of {M : ModuleCat.{u} R} (φ : obj G 0 ⟶ M)
    (hsurj : ∀ y, ∃ x, d G 0 x = 0 ∧ φ x = y) (hinj : ∀ x, d G 0 x = 0 → φ x = 0 → x = 0) :
    ∃ e : (complex G).homology 0 ≅ M,
      (complex G).homologyπ 0 ≫ e.hom = (complex G).iCycles 0 ≫ φ := by
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  have hg : ((complex G).sc 0).g = d G 0 ≫
      ((complex G).XIsoOfEq hnext.symm).hom := by
    change (complex G).d 0 _ = _
    rw [← complex_d]
    exact ((complex G).d_comp_XIsoOfEq_hom _ 0).symm
  have hf : ((complex G).sc 0).f = 0 := by
    change (complex G).d _ 0 = 0
    exact (complex G).shape _ _ (by simp)
  have hiff (x : ↑(obj G 0)) : ((complex G).sc 0).g x = 0 ↔ d G 0 x = 0 := by
    rw [hg]
    exact map_eq_zero_iff _
      ((ModuleCat.mono_iff_injective ((complex G).XIsoOfEq hnext.symm).hom).1 inferInstance)
  refine ShortComplex.exists_homology_iso (S := (complex G).sc 0) φ (fun w => ?_) (fun y => ?_)
    fun x hx hφ => ?_
  · rw [hf]
    exact map_zero φ.hom
  · obtain ⟨x, hx, rfl⟩ := hsurj y
    exact ⟨x, (hiff x).2 hx, rfl⟩
  · exact ⟨0, (map_zero _).trans (hinj x ((hiff x).1 hx) hφ).symm⟩

/-- The system `G` is that of `O(m)` on the two charts of a projective line. -/
structure IsTwoChart (a b : ι) (m : ℤ) (ea : G.obj {a} ≃ₗ[R] Polynomial R)
    (eb : G.obj {b} ≃ₗ[R] Polynomial R) (eab : G.obj {a, b} ≃ₗ[R] R[T;T⁻¹]) : Prop where
  /-- The indices are ordered. -/
  lt : a < b
  /-- There are no other indices. -/
  univ_eq : (Finset.univ : Finset ι) = {a, b}
  /-- Restriction from the first chart. -/
  res_left (x : G.obj {a}) :
    eab (trans G (show ({a} : Finset ι) ⊆ {a, b} by simp) x) = Polynomial.toLaurent (ea x)
  /-- Restriction from the second chart. -/
  res_right (x : G.obj {b}) :
    eab (trans G (show ({b} : Finset ι) ⊆ {a, b} by simp) x) =
      T m * invert (Polynomial.toLaurent (eb x))

namespace IsTwoChart

variable {a b : ι} {m : ℤ} {ea : G.obj {a} ≃ₗ[R] Polynomial R}
  {eb : G.obj {b} ≃ₗ[R] Polynomial R} {eab : G.obj {a, b} ≃ₗ[R] R[T;T⁻¹]}

variable (h : IsTwoChart a b m ea eb eab)
include h

/-- The cochains in degree zero are pairs of polynomials. -/
theorem exists_obj_zero (p q : Polynomial R) :
    ∃ x : ↑(obj G 0), ea (proj G 0 {a} x) = p ∧ eb (proj G 0 {b} x) = q := by
  have hmem (s : Simplex ι 0) : s.1 = {a} ∨ s.1 = {b} := by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 s.2
    have : c ∈ ({a, b} : Finset ι) := h.univ_eq ▸ Finset.mem_univ c
    rcases Finset.mem_insert.1 this with rfl | hb
    · exact Or.inl hc
    · exact Or.inr (hc.trans (by rw [Finset.mem_singleton.1 hb]))
  let v : ∀ s : Simplex ι 0, G.obj s.1 := fun s =>
    if ha : s.1 = {a} then trans G ha.ge (ea.symm p)
    else trans G ((hmem s).resolve_left ha).ge (eb.symm q)
  refine ⟨(ModuleCat.piIsoPi fun s : Simplex ι 0 => G.obj s.1).inv v, ?_, ?_⟩
  · rw [proj, dif_pos (Finset.card_singleton a)]
    erw [ModuleCat.piIsoPi_inv_kernel_ι_apply]
    simp only [v, dif_pos]
    rw [show trans G (subset_refl ({a} : Finset ι)) = 𝟙 _ from G.map_id _]
    simp
  · rw [proj, dif_pos (Finset.card_singleton b)]
    erw [ModuleCat.piIsoPi_inv_kernel_ι_apply]
    have hne : ({b} : Finset ι) ≠ {a} := fun e => h.lt.ne' (Finset.singleton_inj.1 e)
    simp only [v, dif_neg hne]
    rw [show trans G (subset_refl ({b} : Finset ι)) = 𝟙 _ from G.map_id _]
    simp

/-- The cochains in degree one are Laurent polynomials. -/
theorem exists_obj_one (f : R[T;T⁻¹]) : ∃ y : ↑(obj G 1), eab (proj G 1 {a, b} y) = f := by
  let v : ∀ s : Simplex ι 1, G.obj s.1 := fun s => trans G (show ({a, b} : Finset ι) ⊆ s.1 from
    (Finset.eq_of_subset_of_card_le (fun i _ => h.univ_eq ▸ Finset.mem_univ i)
      (by rw [s.2, Finset.card_pair h.lt.ne])).ge) (eab.symm f)
  refine ⟨(ModuleCat.piIsoPi fun s : Simplex ι 1 => G.obj s.1).inv v, ?_⟩
  rw [proj, dif_pos (Finset.card_pair h.lt.ne)]
  erw [ModuleCat.piIsoPi_inv_kernel_ι_apply]
  simp only [v]
  rw [show trans G (subset_refl ({a, b} : Finset ι)) = 𝟙 _ from G.map_id _]
  simp

/-- A cochain in degree zero is determined by its pair. -/
theorem obj_zero_ext {x : ↑(obj G 0)} (ha : ea (proj G 0 {a} x) = 0)
    (hb : eb (proj G 0 {b} x) = 0) : x = 0 := by
  refine Concrete.limit_ext _ x 0 fun ⟨s⟩ => ?_
  change Pi.π (fun s : Simplex ι 0 => G.obj s.1) s x =
    Pi.π (fun s : Simplex ι 0 => G.obj s.1) s (0 : ↑(obj G 0))
  rw [map_zero]
  obtain ⟨s, hs⟩ := s
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hs
  have hc : c ∈ ({a, b} : Finset ι) := h.univ_eq ▸ Finset.mem_univ c
  rcases Finset.mem_insert.1 hc with rfl | hb'
  · have := ea.injective (ha.trans (map_zero ea).symm)
    rwa [proj, dif_pos (Finset.card_singleton c)] at this
  · obtain rfl := Finset.mem_singleton.1 hb'
    have := eb.injective (hb.trans (map_zero eb).symm)
    rwa [proj, dif_pos (Finset.card_singleton c)] at this

/-- A cochain in degree one is determined by its Laurent polynomial. -/
theorem obj_one_ext {y : ↑(obj G 1)} (hy : eab (proj G 1 {a, b} y) = 0) : y = 0 := by
  refine Concrete.limit_ext _ y 0 fun ⟨s⟩ => ?_
  change Pi.π (fun s : Simplex ι 1 => G.obj s.1) s y =
    Pi.π (fun s : Simplex ι 1 => G.obj s.1) s (0 : ↑(obj G 1))
  rw [map_zero]
  obtain ⟨s, hs⟩ := s
  obtain rfl : s = {a, b} := Finset.eq_of_subset_of_card_le
    (fun i _ => h.univ_eq ▸ Finset.mem_univ i) (by rw [hs, Finset.card_pair h.lt.ne])
  have := eab.injective (hy.trans (map_zero eab).symm)
  rwa [proj, dif_pos hs] at this

/-- The differential is that of the two charts, up to sign. -/
theorem d_zero (x : ↑(obj G 0)) :
    eab (proj G 1 {a, b} (d G 0 x)) =
      T m * invert (Polynomial.toLaurent (eb (proj G 0 {b} x))) -
        Polynomial.toLaurent (ea (proj G 0 {a} x)) := by
  have hcard : ({a, b} : Finset ι).card = 0 + 2 := Finset.card_pair h.lt.ne
  have hsigna : sign a ({a, b} : Finset ι) = 1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, lt_asymm h.lt]
  have hsignb : sign b ({a, b} : Finset ι) = -1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, h.lt]
  have key : d G 0 ≫ proj G 1 {a, b} =
      proj G 0 {b} ≫ trans G (show ({b} : Finset ι) ⊆ {a, b} by simp) -
        proj G 0 {a} ≫ trans G (show ({a} : Finset ι) ⊆ {a, b} by simp) := by
    rw [d_proj G 0 hcard, Finset.sum_pair h.lt.ne, hsigna, hsignb, one_smul, neg_one_smul,
      proj_trans_congr G 0 (Finset.erase_insert (by simp [h.lt.ne])),
      proj_trans_congr G 0 (show ({a, b} : Finset ι).erase b = {a} by
        ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hi => hi.2.resolve_right hi.1, fun hi => ⟨hi ▸ h.lt.ne, Or.inl hi⟩⟩),
      ← sub_eq_add_neg]
  have := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) x
  refine (congrArg eab this).trans ?_
  rw [← h.res_right, ← h.res_left, ← map_sub]
  rfl

/-- The ordered complex ends in degree one. -/
theorem isZero_obj_of_two_le {n : ℕ} (hn : 2 ≤ n) : IsZero (obj G n) := by
  refine (IsZero.iff_id_eq_zero _).2 (FinsetComplex.hom_ext G fun s hs => ?_)
  have hsub : s ⊆ ({a, b} : Finset ι) := fun i _ => h.univ_eq ▸ Finset.mem_univ i
  have := Finset.card_le_card hsub
  rw [Finset.card_pair h.lt.ne] at this
  omega

/-- No cohomology beyond degree one. -/
theorem isZero_homology_of_two_le {q : ℕ} (hq : 2 ≤ q) : IsZero ((complex G).homology q) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (h.isZero_obj_of_two_le hq)

/-- **Degree one.** A map on Laurent polynomials that detects the image of the differential
computes the cohomology in degree one. -/
theorem exists_homology_one_iso_of {M : ModuleCat.{u} R} (φ : obj G 1 ⟶ M)
    (h₁ : ∀ x, φ (d G 0 x) = 0) (hsurj : Function.Surjective φ)
    (hinj : ∀ y, φ y = 0 → ∃ x, d G 0 x = y) :
    ∃ e : (complex G).homology 1 ≅ M,
      (complex G).homologyπ 1 ≫ e.hom = (complex G).iCycles 1 ≫ φ := by
  have hprev : (ComplexShape.up ℕ).prev 1 = 0 := by simp
  have hnext : (ComplexShape.up ℕ).next 1 = 2 := by simp
  have hf : ((complex G).sc 1).f = ((complex G).XIsoOfEq hprev).hom ≫ d G 0 := by
    change (complex G).d _ 1 = _
    rw [← complex_d]
    exact ((complex G).XIsoOfEq_hom_comp_d _ 1).symm
  have hg : ((complex G).sc 1).g = 0 :=
    ((h.isZero_obj_of_two_le le_rfl).of_iso ((complex G).XIsoOfEq hnext)).eq_of_tgt _ _
  refine ShortComplex.exists_homology_iso (S := (complex G).sc 1) φ (fun w => ?_) (fun y => ?_)
    fun x _ hφ => ?_
  · rw [hf]
    exact h₁ _
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, by rw [hg]; rfl, rfl⟩
  · obtain ⟨w, hw⟩ := hinj x hφ
    refine ⟨((complex G).XIsoOfEq hprev).inv w, ?_⟩
    rw [hf]
    exact (congrArg (d G 0)
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        ((complex G).XIsoOfEq hprev).inv_hom_id) w)).trans hw

/-- For `m < 0` there are no sections. -/
theorem isZero_homology_zero (hm : m < 0) : IsZero ((complex G).homology 0) := by
  obtain ⟨e, -⟩ := exists_homology_zero_iso_of (M := ModuleCat.of R PUnit) 0
    (fun y => ⟨0, map_zero _, Subsingleton.elim _ _⟩) fun x hx _ => by
    have := h.d_zero x
    rw [hx, map_zero, map_zero, eq_comm, ← neg_sub, neg_eq_zero,
      twoChart_eq_zero_iff_of_neg hm] at this
    exact h.obj_zero_ext this.1 this.2
  exact (ModuleCat.isZero_of_subsingleton _).of_iso e

/-- For `m ≥ -1` there is no cohomology in degree one. -/
theorem isZero_homology_one (hm : -1 ≤ m) : IsZero ((complex G).homology 1) := by
  obtain ⟨e, -⟩ := h.exists_homology_one_iso_of (M := ModuleCat.of R PUnit) 0
    (fun x => rfl) (fun y => ⟨0, Subsingleton.elim _ _⟩) fun y _ => by
    obtain ⟨p, q, hpq⟩ := exists_twoChart_eq hm (-eab (proj G 1 {a, b} y))
    obtain ⟨x, hxa, hxb⟩ := h.exists_obj_zero p q
    refine ⟨x, sub_eq_zero.1 (h.obj_one_ext ?_)⟩
    rw [map_sub, map_sub, h.d_zero, hxa, hxb]
    linear_combination -hpq
  exact (ModuleCat.isZero_of_subsingleton _).of_iso e

/-- **`O` on the projective line.** The cohomology in degree zero is `R`, by the constant term on
the first chart. -/
theorem exists_homology_zero_iso (hm : m = 0) :
    ∃ (φ : obj G 0 ⟶ ModuleCat.of R R) (e : (complex G).homology 0 ≅ ModuleCat.of R R),
      (∀ x, φ x = (ea (proj G 0 {a} x)).coeff 0) ∧
        (complex G).homologyπ 0 ≫ e.hom = (complex G).iCycles 0 ≫ φ := by
  subst hm
  let φ : obj G 0 ⟶ ModuleCat.of R R :=
    ModuleCat.ofHom ((Polynomial.lcoeff R 0).comp (ea.toLinearMap.comp (proj G 0 {a}).hom))
  suffices H : (∀ y, ∃ x, d G 0 x = 0 ∧ φ x = y) ∧ ∀ x, d G 0 x = 0 → φ x = 0 → x = 0 by
    obtain ⟨e, he⟩ := exists_homology_zero_iso_of φ H.1 H.2
    exact ⟨φ, e, fun x => rfl, he⟩
  refine ⟨fun r => ?_, fun x hx hφ => ?_⟩
  · obtain ⟨x, hxa, hxb⟩ := h.exists_obj_zero (Polynomial.C r) (Polynomial.C r)
    refine ⟨x, h.obj_one_ext ?_, ?_⟩
    · rw [h.d_zero, hxa, hxb, ← neg_sub, neg_eq_zero]
      exact twoChart_eq_zero_iff.2 ⟨r, rfl, rfl⟩
    · show (ea (proj G 0 {a} x)).coeff 0 = r
      rw [hxa, Polynomial.coeff_C_zero]
  · have := h.d_zero x
    rw [hx, map_zero, map_zero, eq_comm, ← neg_sub, neg_eq_zero, twoChart_eq_zero_iff] at this
    obtain ⟨r, hp, hq⟩ := this
    have hr : (ea (proj G 0 {a} x)).coeff 0 = 0 := hφ
    rw [hp, Polynomial.coeff_C_zero] at hr
    refine h.obj_zero_ext ?_ ?_ <;> simp [hp, hq, hr]

/-- **`O(-2)` on the projective line.** The cohomology in degree one is `R`, by the coefficient
at `T⁻¹`. -/
theorem exists_homology_one_iso (hm : m = -2) :
    ∃ (φ : obj G 1 ⟶ ModuleCat.of R R) (e : (complex G).homology 1 ≅ ModuleCat.of R R),
      (∀ y, φ y = (eab (proj G 1 {a, b} y)).coeff (-1)) ∧
        (complex G).homologyπ 1 ≫ e.hom = (complex G).iCycles 1 ≫ φ := by
  subst hm
  let res : R[T;T⁻¹] →ₗ[R] R :=
    (Finsupp.lapply (-1 : ℤ)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let φ : obj G 1 ⟶ ModuleCat.of R R :=
    ModuleCat.ofHom (res.comp (eab.toLinearMap.comp (proj G 1 {a, b}).hom))
  suffices H : (∀ x, φ (d G 0 x) = 0) ∧ Function.Surjective φ ∧
      ∀ y, φ y = 0 → ∃ x, d G 0 x = y by
    obtain ⟨e, he⟩ := h.exists_homology_one_iso_of φ H.1 H.2.1 H.2.2
    exact ⟨φ, e, fun x => rfl, he⟩
  refine ⟨fun x => ?_, fun r => ?_, fun y hy => ?_⟩
  · show (eab (proj G 1 {a, b} (d G 0 x))).coeff (-1) = 0
    rw [h.d_zero, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul_invert,
      coeff_toLaurent_of_neg _ (by norm_num), coeff_toLaurent_of_neg _ (by norm_num), sub_zero]
  · obtain ⟨y, hy⟩ := h.exists_obj_one (C r * T (-1))
    refine ⟨y, ?_⟩
    show (eab (proj G 1 {a, b} y)).coeff (-1) = r
    rw [hy, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · have hy' : (eab (proj G 1 {a, b} y)).coeff (-1) = 0 := hy
    obtain ⟨p, q, hpq⟩ := exists_twoChart_eq_of_coeff (-eab (proj G 1 {a, b} y)) (by simp [hy'])
    obtain ⟨x, hxa, hxb⟩ := h.exists_obj_zero p q
    refine ⟨x, sub_eq_zero.1 (h.obj_one_ext ?_)⟩
    rw [map_sub, map_sub, h.d_zero, hxa, hxb]
    linear_combination -hpq

end IsTwoChart

end CategoryTheory.FinsetComplex
