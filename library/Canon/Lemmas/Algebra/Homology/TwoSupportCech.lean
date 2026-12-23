/-
The ordered complex of a system supported on two indices.
-/
import Canon.Lemmas.Algebra.Homology.TwoChartCech
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Systems supported on two indices

If a system of modules on the finite subsets of an index set vanishes outside the subsets of
`{a, b}`, its ordered complex has cohomology only in degrees zero and one, the kernel and the
cokernel of the difference of the two restrictions.  If the three values are spans of monomials in
one free module, these are free on the monomials common to the two indices and on those of
`{a, b}` that neither index has.  This is the form of the Čech cohomology of the sheaves on a
projective line inside a variety covered by more charts.

## Main results

* `CategoryTheory.FinsetComplex.IsSupportedOnPair.nonempty_homology_zero_iso`
* `CategoryTheory.FinsetComplex.IsSupportedOnPair.nonempty_homology_one_iso`
* `CategoryTheory.FinsetComplex.IsSupportedOnPair.isZero_homology_of_two_le`
* `CategoryTheory.FinsetComplex.IsSupportedOnPair.nonempty_homology_zero_iso_finsupp`,
  `CategoryTheory.FinsetComplex.IsSupportedOnPair.nonempty_homology_one_iso_finsupp`
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.FinsetComplex

variable {R : Type u} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι]
  {G : Finset ι ⥤ ModuleCat.{u} R}

variable (G) in
/-- The values vanish outside the subsets of `{a, b}`, and `a < b`. -/
structure IsSupportedOnPair (a b : ι) : Prop where
  /-- The indices are ordered. -/
  lt : a < b
  /-- The other values vanish. -/
  eq_zero : ∀ {S : Finset ι}, S.Nonempty → ¬S ⊆ {a, b} → ∀ x : G.obj S, x = 0

variable (G) in
/-- The difference of the two restrictions to `{a, b}`. -/
def pairDifference (a b : ι) : (G.obj {a} × G.obj {b}) →ₗ[R] G.obj {a, b} :=
  (trans G (show ({b} : Finset ι) ⊆ {a, b} by simp)).hom ∘ₗ LinearMap.snd R _ _ -
    (trans G (show ({a} : Finset ι) ⊆ {a, b} by simp)).hom ∘ₗ LinearMap.fst R _ _

omit [Fintype ι] in
theorem pairDifference_apply (a b : ι) (x : G.obj {a} × G.obj {b}) :
    pairDifference G a b x = trans G (show ({b} : Finset ι) ⊆ {a, b} by simp) x.2 -
      trans G (show ({a} : Finset ι) ⊆ {a, b} by simp) x.1 :=
  rfl

omit [LinearOrder ι] in
/-- A cochain is determined by its components. -/
theorem obj_ext {n : ℕ} {x y : ↑(obj G n)}
    (h : ∀ S : Finset ι, S.card = n + 1 → proj G n S x = proj G n S y) : x = y := by
  refine Concrete.limit_ext _ x y fun ⟨S⟩ => ?_
  have := h S.1 S.2
  rwa [proj, dif_pos S.2] at this

omit [LinearOrder ι] in
/-- Cochains with given components. -/
theorem exists_obj {n : ℕ} (v : ∀ S : Simplex ι n, G.obj S.1) :
    ∃ x : ↑(obj G n), ∀ S : Simplex ι n, proj G n S.1 x = v S := by
  refine ⟨(ModuleCat.piIsoPi fun S : Simplex ι n => G.obj S.1).inv v, fun S => ?_⟩
  rw [proj, dif_pos S.2]
  erw [ModuleCat.piIsoPi_inv_kernel_ι_apply]

namespace IsSupportedOnPair

variable {a b : ι} (h : IsSupportedOnPair G a b)
include h

/-- Cochains of degree at least two vanish. -/
theorem isZero_obj_of_two_le {n : ℕ} (hn : 2 ≤ n) : IsZero (obj G n) :=
  have : Subsingleton (↑(obj G n)) := subsingleton_of_forall_eq 0 fun x => obj_ext fun S hS => by
    rw [h.eq_zero (Finset.card_pos.1 (by omega)) (fun hsub => by
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega) (proj G n S x), map_zero]
  ModuleCat.isZero_of_subsingleton _

/-- No cohomology beyond degree one. -/
theorem isZero_homology_of_two_le {q : ℕ} (hq : 2 ≤ q) : IsZero ((complex G).homology q) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (h.isZero_obj_of_two_le hq)

/-- The two components of the differential. -/
theorem proj_d_zero (x : ↑(obj G 0)) :
    proj G 1 {a, b} (d G 0 x) = pairDifference G a b (proj G 0 {a} x, proj G 0 {b} x) := by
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
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) x

/-- The cochains of degree zero are the pairs of sections on the two indices. -/
theorem exists_obj_zero (p : G.obj {a}) (q : G.obj {b}) :
    ∃ x : ↑(obj G 0), proj G 0 {a} x = p ∧ proj G 0 {b} x = q := by
  obtain ⟨x, hx⟩ := exists_obj fun S : Simplex ι 0 =>
    if ha : S.1 = {a} then trans G ha.ge p
    else if hb : S.1 = {b} then trans G hb.ge q else 0
  have hne : ({b} : Finset ι) ≠ {a} := fun e => h.lt.ne' (Finset.singleton_inj.1 e)
  refine ⟨x, ?_, ?_⟩
  · rw [hx ⟨{a}, Finset.card_singleton a⟩, dif_pos rfl,
      show trans G (subset_refl ({a} : Finset ι)) = 𝟙 _ from G.map_id _]
    rfl
  · rw [hx ⟨{b}, Finset.card_singleton b⟩, dif_neg hne, dif_pos rfl,
      show trans G (subset_refl ({b} : Finset ι)) = 𝟙 _ from G.map_id _]
    rfl

/-- A cochain of degree zero is determined by the two sections. -/
theorem obj_zero_ext {x : ↑(obj G 0)} (ha : proj G 0 {a} x = 0) (hb : proj G 0 {b} x = 0) :
    x = 0 := by
  refine obj_ext fun S hS => ?_
  rw [map_zero]
  by_cases hsub : S ⊆ {a, b}
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hS
    rcases Finset.mem_insert.1 (hsub (Finset.mem_singleton_self c)) with rfl | hc
    · exact ha
    · rwa [Finset.mem_singleton.1 hc]
  · exact h.eq_zero (Finset.card_pos.1 (by omega)) hsub _

/-- A cochain of degree one is determined by the section on `{a, b}`. -/
theorem obj_one_ext {y z : ↑(obj G 1)} (hy : proj G 1 {a, b} y = proj G 1 {a, b} z) : y = z := by
  refine obj_ext fun S hS => ?_
  by_cases hsub : S ⊆ {a, b}
  · obtain rfl : S = {a, b} := Finset.eq_of_subset_of_card_le hsub
      (by rw [hS, Finset.card_pair h.lt.ne])
    exact hy
  · rw [h.eq_zero (Finset.card_pos.1 (by omega)) hsub (proj G 1 S y),
      h.eq_zero (Finset.card_pos.1 (by omega)) hsub (proj G 1 S z)]

/-- **Degree zero** is the kernel of the difference. -/
theorem nonempty_homology_zero_iso :
    Nonempty ((complex G).homology 0 ≅
      ModuleCat.of R (LinearMap.ker (pairDifference G a b))) := by
  let S := (complex G).sc' 0 0 1
  have hf : S.f = 0 := (complex G).shape _ _ (by simp)
  have := S.isIso_homologyπ hf
  have hg : S.g.hom = (d G 0).hom := congrArg ModuleCat.Hom.hom (complex_d G 0)
  have hmem (x : LinearMap.ker (d G 0).hom) :
      ((proj G 0 {a} x.1, proj G 0 {b} x.1) : G.obj {a} × G.obj {b}) ∈
        LinearMap.ker (pairDifference G a b) :=
    (h.proj_d_zero x.1).symm.trans
      ((congrArg (proj G 1 {a, b}) (LinearMap.mem_ker.1 x.2)).trans (map_zero _))
  let Φ : LinearMap.ker (d G 0).hom →ₗ[R] LinearMap.ker (pairDifference G a b) :=
    LinearMap.codRestrict _ ((LinearMap.prod (proj G 0 {a}).hom (proj G 0 {b}).hom).comp
      (LinearMap.ker (d G 0).hom).subtype) hmem
  have hΦ : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun x hx => Subtype.ext ?_, fun y => ?_⟩
    · exact h.obj_zero_ext (congrArg (fun z => z.1.1) hx) (congrArg (fun z => z.1.2) hx)
    · obtain ⟨x, hxa, hxb⟩ := h.exists_obj_zero y.1.1 y.1.2
      refine ⟨⟨x, LinearMap.mem_ker.2 (h.obj_one_ext ?_)⟩, Subtype.ext (Prod.ext hxa hxb)⟩
      refine (h.proj_d_zero x).trans ?_
      rw [hxa, hxb]
      exact (LinearMap.mem_ker.1 y.2).trans (map_zero _).symm
  exact ⟨ShortComplex.homologyMapIso ((complex G).isoSc' 0 0 1 (by simp) (by simp)) ≪≫
    (asIso S.homologyπ).symm ≪≫ S.moduleCatCyclesIso ≪≫
    ((LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hg)).trans
      (LinearEquiv.ofBijective Φ hΦ)).toModuleIso⟩

/-- **Degree one** is the cokernel of the difference. -/
theorem nonempty_homology_one_iso :
    Nonempty ((complex G).homology 1 ≅
      ModuleCat.of R (G.obj {a, b} ⧸ LinearMap.range (pairDifference G a b))) := by
  have hprev : (ComplexShape.up ℕ).prev 1 = 0 := by simp
  have hnext : (ComplexShape.up ℕ).next 1 = 2 := by simp
  have hf : ((complex G).sc 1).f = ((complex G).XIsoOfEq hprev).hom ≫ d G 0 := by
    change (complex G).d _ 1 = _
    rw [← complex_d]
    exact ((complex G).XIsoOfEq_hom_comp_d _ 1).symm
  have hg : ((complex G).sc 1).g = 0 :=
    ((h.isZero_obj_of_two_le le_rfl).of_iso ((complex G).XIsoOfEq hnext)).eq_of_tgt _ _
  let φ : obj G 1 ⟶ ModuleCat.of R (G.obj {a, b} ⧸ LinearMap.range (pairDifference G a b)) :=
    ModuleCat.ofHom ((Submodule.mkQ _).comp (proj G 1 {a, b}).hom)
  suffices H : (∀ w, φ (((complex G).sc 1).f w) = 0) ∧
      (∀ y, ∃ x, ((complex G).sc 1).g x = 0 ∧ φ x = y) ∧
        ∀ x, ((complex G).sc 1).g x = 0 → φ x = 0 → ∃ w, ((complex G).sc 1).f w = x by
    obtain ⟨e, -⟩ := ShortComplex.exists_homology_iso (S := (complex G).sc 1) φ H.1 H.2.1 H.2.2
    exact ⟨e⟩
  refine ⟨fun w => ?_, fun y => ?_, fun x _ hφ => ?_⟩
  · rw [hf]
    show Submodule.Quotient.mk (proj G 1 {a, b} (d G 0 _)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((h.proj_d_zero _).symm ▸ LinearMap.mem_range_self _ _)
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := exists_obj fun S : Simplex ι 1 =>
      if hS : S.1 = {a, b} then trans G hS.ge v else 0
    refine ⟨x, by rw [hg]; rfl, congrArg Submodule.Quotient.mk ?_⟩
    show proj G 1 {a, b} x = v
    rw [hx ⟨{a, b}, Finset.card_pair h.lt.ne⟩, dif_pos rfl,
      show trans G (subset_refl ({a, b} : Finset ι)) = 𝟙 _ from G.map_id _]
    rfl
  · obtain ⟨⟨p, q⟩, hpq⟩ := (Submodule.Quotient.mk_eq_zero _).1 hφ
    obtain ⟨z, hza, hzb⟩ := h.exists_obj_zero p q
    refine ⟨((complex G).XIsoOfEq hprev).inv z, ?_⟩
    rw [hf]
    refine Eq.trans (congrArg (d G 0) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((complex G).XIsoOfEq hprev).inv_hom_id) z)) (h.obj_one_ext ?_)
    show proj G 1 {a, b} (d G 0 z) = _
    rw [h.proj_d_zero, hza, hzb]
    exact hpq

section Monomials

variable {κ : Type} {ψ : ∀ T : Finset ι, G.obj T →ₗ[R] κ →₀ R} {E : Finset ι → Set κ}
  (hψ : ∀ T, T.Nonempty →
    Function.Injective (ψ T) ∧ LinearMap.range (ψ T) = Finsupp.supported R R (E T))
  (hres : ∀ {T T' : Finset ι} (_ : T.Nonempty) (hT : T ⊆ T') x, ψ T' (trans G hT x) = ψ T x)
include hψ hres

/-- **Degree zero** is free on the monomials common to the two indices. -/
theorem nonempty_homology_zero_iso_finsupp :
    Nonempty ((complex G).homology 0 ≅ ModuleCat.of R (↥(E {a} ∩ E {b}) →₀ R)) := by
  obtain ⟨e⟩ := h.nonempty_homology_zero_iso
  obtain ⟨hψa, hs⟩ := hψ {a} (Finset.singleton_nonempty a)
  obtain ⟨hψb, ht⟩ := hψ {b} (Finset.singleton_nonempty b)
  obtain ⟨hinj, -⟩ := hψ {a, b} (Finset.insert_nonempty _ _)
  have hresa := hres (Finset.singleton_nonempty a) (show {a} ⊆ ({a, b} : Finset ι) by simp)
  have hresb := hres (Finset.singleton_nonempty b) (show {b} ⊆ ({a, b} : Finset ι) by simp)
  have hker (x : LinearMap.ker (pairDifference G a b)) : (ψ {a}) x.1.1 = (ψ {b}) x.1.2 := by
    have h0 := congrArg (ψ {a, b}) (LinearMap.mem_ker.1 x.2)
    rw [map_zero, pairDifference_apply, map_sub, hresa, hresb, sub_eq_zero] at h0
    exact h0.symm
  have hmem (x : LinearMap.ker (pairDifference G a b)) :
      (ψ {a}) x.1.1 ∈ Finsupp.supported R R (E {a} ∩ E {b}) := by
    rw [Finsupp.supported_inter]
    exact ⟨hs ▸ LinearMap.mem_range_self (ψ {a}) _,
      hker x ▸ ht ▸ LinearMap.mem_range_self (ψ {b}) _⟩
  let Φ : LinearMap.ker (pairDifference G a b) →ₗ[R] Finsupp.supported R R (E {a} ∩ E {b}) :=
    LinearMap.codRestrict _ (((ψ {a}).comp (LinearMap.fst R _ _)).comp (Submodule.subtype _)) hmem
  have hΦ : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun x hx => Subtype.ext ?_, fun y => ?_⟩
    · have ha : (ψ {a}) x.1.1 = 0 := congrArg Subtype.val hx
      exact Prod.ext (hψa (ha.trans (map_zero (ψ {a})).symm))
        (hψb (((hker x).symm.trans ha).trans (map_zero (ψ {b})).symm))
    · obtain ⟨y, hy⟩ := y
      have hy : y ∈ LinearMap.range (ψ {a}) ⊓ LinearMap.range (ψ {b}) := by
        rw [hs, ht, ← Finsupp.supported_inter]
        exact hy
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hy
      refine ⟨⟨(p, q), ?_⟩, Subtype.ext hp⟩
      rw [LinearMap.mem_ker]
      refine hinj ?_
      rw [pairDifference_apply, map_sub, hresa, hresb, map_zero]
      exact sub_eq_zero.2 (hq.trans hp.symm)
  exact ⟨e ≪≫ ((LinearEquiv.ofBijective Φ hΦ).trans
    (Finsupp.supportedEquivFinsupp (E {a} ∩ E {b}))).toModuleIso⟩

/-- **Degree one** is free on the monomials of `{a, b}` that neither index has. -/
theorem nonempty_homology_one_iso_finsupp :
    Nonempty ((complex G).homology 1 ≅ ModuleCat.of R (↥(E {a, b} \ (E {a} ∪ E {b})) →₀ R)) := by
  obtain ⟨e⟩ := h.nonempty_homology_one_iso
  obtain ⟨-, hs⟩ := hψ {a} (Finset.singleton_nonempty a)
  obtain ⟨-, ht⟩ := hψ {b} (Finset.singleton_nonempty b)
  obtain ⟨hinj, hu⟩ := hψ {a, b} (Finset.insert_nonempty _ _)
  have hresa := hres (Finset.singleton_nonempty a) (show {a} ⊆ ({a, b} : Finset ι) by simp)
  have hresb := hres (Finset.singleton_nonempty b) (show {b} ⊆ ({a, b} : Finset ι) by simp)
  let Φ : G.obj {a, b} →ₗ[R] ↥(E {a, b} \ (E {a} ∪ E {b})) →₀ R :=
    Finsupp.lsubtypeDomain (E {a, b} \ (E {a} ∪ E {b})) ∘ₗ (ψ {a, b})
  have hrange : LinearMap.range (pairDifference G a b) = LinearMap.ker Φ := by
    ext x
    constructor
    · rintro ⟨⟨p, q⟩, rfl⟩
      refine Finsupp.ext fun j => ?_
      show (ψ {a, b}) (pairDifference G a b (p, q)) j.1 = 0
      rw [pairDifference_apply, map_sub, hresa, hresb, Finsupp.sub_apply,
        (Finsupp.mem_supported' R _).1 (ht ▸ LinearMap.mem_range_self (ψ {b}) q) j.1
          (fun hj => j.2.2 (Or.inr hj)),
        (Finsupp.mem_supported' R _).1 (hs ▸ LinearMap.mem_range_self (ψ {a}) p) j.1
          (fun hj => j.2.2 (Or.inl hj)), sub_zero]
    · intro hx
      have hxst : (ψ {a, b}) x ∈ Finsupp.supported R R (E {a} ∪ E {b}) := by
        refine (Finsupp.mem_supported' R _).2 fun j hj => ?_
        by_cases hju : j ∈ E {a, b}
        · exact DFunLike.congr_fun (LinearMap.mem_ker.1 hx)
            (⟨j, hju, hj⟩ : ↥(E {a, b} \ (E {a} ∪ E {b})))
        · exact (Finsupp.mem_supported' R _).1 (hu ▸ LinearMap.mem_range_self (ψ {a, b}) x) j hju
      rw [Finsupp.supported_union, ← hs, ← ht] at hxst
      obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq⟩ := Submodule.mem_sup.1 hxst
      refine ⟨(-p, q), hinj ?_⟩
      rw [pairDifference_apply, map_sub, hresa, hresb, map_neg, sub_neg_eq_add, add_comm, hpq]
  have hsurj : Function.Surjective Φ := fun y => by
    have hy : y.embDomain ⟨Subtype.val, Subtype.val_injective⟩ ∈ LinearMap.range (ψ {a, b}) := by
      rw [hu, Finsupp.mem_supported, Finsupp.support_embDomain, Finset.coe_map]
      rintro _ ⟨j, -, rfl⟩
      exact j.2.1
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, Finsupp.ext fun j => ?_⟩
    show (ψ {a, b}) x j.1 = y j
    rw [hx]
    exact Finsupp.embDomain_apply_self _ _ j
  exact ⟨e ≪≫ ((Submodule.quotEquivOfEq _ _ hrange).trans
    (Φ.quotKerEquivOfSurjective hsurj)).toModuleIso⟩

end Monomials

end IsSupportedOnPair

end CategoryTheory.FinsetComplex
