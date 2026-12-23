/-
Filtered complexes tensored with powers of the two-dimensional complex `V`.
-/
import Canon.Lemmas.FloerAnalysis.ALG.GradedClass
import Canon.Lemmas.GridConcordance.Algebra.GradedPieceHomology
import Canon.Lemmas.GridConcordance.Algebra.TensorCancel

/-!
# Complexes tensored with a complex without differential

Let `V` have no differential.  The complex `C ⊗ V` is the sum, over the generators of `V`, of
copies of `C` shifted by their gradings, so its classes, its homology in every degree and the
homology of its associated graded complex are sums of those of `C`.  For `V^{⊗ k}` and
one-dimensional homology of `C` this gives, for a complex equivalent to a shift of `C ⊗ V^{⊗ k}`,
the least level with a class of the highest degree: the least level of `C`, shifted.  So `τ` can
be read on a diagram with several pairs of basepoints, as Manolescu, Ozsváth and Sarkar do.

## Main results

* `FloerAnalysis.hasClass_tensor_iff`, `FloerAnalysis.hasClass_tensor_wPower_iff`.
* `FloerAnalysis.isLeast_hasClass_of_equivalent_tensor`: the least level in the top degree.
* `FloerAnalysis.degree_le_of_hasClass_of_equivalent_tensor`: the degrees with a class, which
  pin the shift of the Maslov grading.
* `FloerAnalysis.nonempty_degreeHomology_tensor_equiv`,
  `FloerAnalysis.nonempty_gradedPieceHomology_tensor_equiv`: homology of `C ⊗ V`.
-/

open GridConcordance GridConcordance.FilteredComplex

namespace FloerAnalysis

variable {C V D : FilteredComplex}

/-- A chain of `C ⊗ V` as one chain of `C` for every generator of `V`. -/
noncomputable def tensorComponents (C V : FilteredComplex) :
    (C.Generator × V.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] (V.Generator → C.Generator →₀ ZMod 2) where
  toFun w v := w.comapDomain (fun x => (x, v)) fun _ _ _ _ h => congrArg Prod.fst h
  map_add' _ _ := funext fun _ => Finsupp.ext fun _ => rfl
  map_smul' _ _ := funext fun _ => Finsupp.ext fun _ => rfl
  invFun g := Finsupp.equivFunOnFinite.symm fun p => g p.2 p.1
  left_inv _ := Finsupp.ext fun _ => rfl
  right_inv _ := funext fun _ => Finsupp.ext fun _ => rfl

/-- The coefficient of a component. -/
theorem tensorComponents_apply (w : C.Generator × V.Generator →₀ ZMod 2) (v : V.Generator)
    (x : C.Generator) : tensorComponents C V w v x = w (x, v) :=
  rfl

/-- Without differential on `V`, the differential of `C ⊗ V` acts on every component. -/
theorem tensorComponents_d (hV : V.d = 0) (w : C.Generator × V.Generator →₀ ZMod 2)
    (v : V.Generator) :
    tensorComponents C V ((C.tensor V).d w) v = C.d (tensorComponents C V w v) :=
  LinearMap.congr_fun (lcomapDomain_comp_tensorD C V hV v fun _ _ h => congrArg Prod.fst h) w

/-- Without differential on `V`, a cycle of `C ⊗ V` is one in every component. -/
theorem tensor_d_eq_zero_iff (hV : V.d = 0) (w : C.Generator × V.Generator →₀ ZMod 2) :
    (C.tensor V).d w = 0 ↔ ∀ v, C.d (tensorComponents C V w v) = 0 := by
  refine ⟨fun h v => ?_, fun h => (tensorComponents C V).injective (funext fun v => ?_)⟩
  · refine (tensorComponents_d hV w v).symm.trans ?_
    exact (congrArg (fun u => tensorComponents C V u v) h).trans
      (congrFun (map_zero (tensorComponents C V)) v)
  · exact ((tensorComponents_d hV w v).trans (h v)).trans
      (congrFun (map_zero (tensorComponents C V)) v).symm

/-- A chain of `C ⊗ V` has degree `e` exactly when every component has the complementary one. -/
theorem mem_grading_tensor_iff (e : ℤ) (w : C.Generator × V.Generator →₀ ZMod 2) :
    w ∈ (C.tensor V).grading e ↔
      ∀ v, tensorComponents C V w v ∈ C.grading (e - V.maslov v) := by
  constructor
  · intro h v
    refine (Finsupp.mem_supported _ _).2 fun x hx => ?_
    have hp : C.maslov x + V.maslov v = e := (Finsupp.mem_supported _ _).1 h
      (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hx h0)
    change C.maslov x = e - V.maslov v
    omega
  · intro h
    refine (Finsupp.mem_supported _ _).2 fun p hp => ?_
    have hp' : C.maslov p.1 = e - V.maslov p.2 := (Finsupp.mem_supported _ _).1 (h p.2)
      (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hp h0)
    change C.maslov p.1 + V.maslov p.2 = e
    omega

/-- A chain of `C ⊗ V` has level `m` exactly when every component has the complementary one. -/
theorem mem_filtration_tensor_iff (m : ℤ) (w : C.Generator × V.Generator →₀ ZMod 2) :
    w ∈ (C.tensor V).filtration m ↔
      ∀ v, tensorComponents C V w v ∈ C.filtration (m - V.level v) := by
  constructor
  · intro h v
    refine (Finsupp.mem_supported _ _).2 fun x hx => ?_
    have hp : C.level x + V.level v ≤ m := (Finsupp.mem_supported _ _).1 h
      (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hx h0)
    change C.level x ≤ m - V.level v
    omega
  · intro h
    refine (Finsupp.mem_supported _ _).2 fun p hp => ?_
    have hp' : C.level p.1 ≤ m - V.level p.2 := (Finsupp.mem_supported _ _).1 (h p.2)
      (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hp h0)
    change C.level p.1 + V.level p.2 ≤ m
    omega

/-- The boundaries of a set of chains described componentwise are described componentwise. -/
theorem mem_map_d_tensor_iff (hV : V.d = 0)
    {S : Submodule (ZMod 2) (C.Generator × V.Generator →₀ ZMod 2)}
    {T : V.Generator → Submodule (ZMod 2) (C.Generator →₀ ZMod 2)}
    (hS : ∀ w, w ∈ S ↔ ∀ v, tensorComponents C V w v ∈ T v)
    (w : C.Generator × V.Generator →₀ ZMod 2) :
    w ∈ S.map (C.tensor V).d ↔ ∀ v, tensorComponents C V w v ∈ (T v).map C.d := by
  constructor
  · rintro ⟨u, hu, rfl⟩ v
    exact ⟨_, (hS u).1 hu v, (tensorComponents_d hV u v).symm⟩
  · intro h
    choose u hu hdu using h
    refine ⟨(tensorComponents C V).symm u, (hS _).2 fun v => ?_,
      (tensorComponents C V).injective (funext fun v => ?_)⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact hu v
    · rw [tensorComponents_d hV, LinearEquiv.apply_symm_apply, hdu v]

/-- A boundary of `C ⊗ V` is one in every component. -/
theorem mem_range_d_tensor_iff (hV : V.d = 0) (w : C.Generator × V.Generator →₀ ZMod 2) :
    w ∈ LinearMap.range (C.tensor V).d ↔
      ∀ v, tensorComponents C V w v ∈ LinearMap.range C.d := by
  simp only [← Submodule.map_top]
  exact mem_map_d_tensor_iff hV (T := fun _ => ⊤)
    (fun _ => iff_of_true Submodule.mem_top fun _ => Submodule.mem_top) w

/-- `C ⊗ V` has a class of degree `e` at level `m` exactly when `C` has one in the complementary
degree and level for some generator of `V`. -/
theorem hasClass_tensor_iff (hV : V.d = 0) (e m : ℤ) :
    HasClass (C.tensor V) e m ↔ ∃ v, HasClass C (e - V.maslov v) (m - V.level v) := by
  classical
  constructor
  · rintro ⟨w, hw, hl, hd, hr⟩
    obtain ⟨v, hv⟩ := not_forall.1 (mt (mem_range_d_tensor_iff hV w).2 hr)
    refine ⟨v, _, (mem_grading_tensor_iff e w).1 hw v, (mem_filtration_tensor_iff m w).1 hl v,
      ?_, hv⟩
    exact (tensor_d_eq_zero_iff hV w).1 hd v
  · rintro ⟨v, u, hu, hl, hd, hr⟩
    refine ⟨(tensorComponents C V).symm (Pi.single v u),
      (mem_grading_tensor_iff e _).2 fun v' => ?_,
      (mem_filtration_tensor_iff m _).2 fun v' => ?_,
      (tensor_d_eq_zero_iff hV _).2 fun v' => ?_,
      fun h => hr ?_⟩
    all_goals try rw [LinearEquiv.apply_symm_apply]
    · rcases eq_or_ne v' v with rfl | hne
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hne]; exact zero_mem _
    · rcases eq_or_ne v' v with rfl | hne
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hne]; exact zero_mem _
    · rcases eq_or_ne v' v with rfl | hne
      · rw [Pi.single_eq_same, hd]
      · rw [Pi.single_eq_of_ne hne, map_zero]
    · have := (mem_range_d_tensor_iff hV _).1 h v
      rwa [LinearEquiv.apply_symm_apply, Pi.single_eq_same] at this

/-- A product in the `k`-th power of `V` has at most `k` lower generators. -/
theorem lowCount_le {k : ℕ} (b : Fin k → Bool) : lowCount b ≤ k :=
  (Finset.card_le_univ _).trans (by simp)

/-- With one-dimensional homology in degree `e₀`, the tensor product with the `k`-th power of `V`
has a class of degree `e` at level `m` exactly when `e₀ - k ≤ e ≤ e₀` and `C` has one of degree
`e₀` at level `m + (e₀ - e)`. -/
theorem hasClass_tensor_wPower_iff
    (h : Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1)
    {e₀ m₀ : ℤ} (hC : HasClass C e₀ m₀) (k : ℕ) (e m : ℤ) :
    HasClass (C.tensor (wPower k)) e m ↔
      e ≤ e₀ ∧ e₀ - k ≤ e ∧ HasClass C e₀ (m + (e₀ - e)) := by
  classical
  rw [hasClass_tensor_iff (rfl : (wPower k).d = 0)]
  constructor
  · rintro ⟨b, hb⟩
    have hdeg : e + (lowCount b : ℤ) = e₀ := by
      have := degree_eq_of_hasClass h hb hC
      change e - -(lowCount b : ℤ) = e₀ at this
      omega
    have hle := lowCount_le b
    change HasClass C (e - -(lowCount b : ℤ)) (m - -(lowCount b : ℤ)) at hb
    refine ⟨by omega, by omega, ?_⟩
    rwa [show e - -(lowCount b : ℤ) = e₀ by omega, show m - -(lowCount b : ℤ) = m + (e₀ - e) by
      omega] at hb
  · rintro ⟨h1, h2, hc⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin k → Bool, (lowCount b : ℤ) = e₀ - e := by
      refine ⟨fun j => decide ((j : ℤ) < e₀ - e), ?_⟩
      have hj : (lowCount fun j : Fin k => decide ((j : ℤ) < e₀ - e)) = (e₀ - e).toNat := by
        unfold lowCount
        rw [← Finset.card_range (e₀ - e).toNat]
        refine Finset.card_bij (fun j _ => (j : ℕ)) (fun j hj => ?_)
          (fun _ _ _ _ hij => Fin.ext hij)
          fun n hn => ?_
        · simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_range] at hj ⊢
          omega
        · rw [Finset.mem_range] at hn
          exact ⟨⟨n, by omega⟩, by simp; omega, rfl⟩
      rw [hj]
      omega
    refine ⟨b, ?_⟩
    change HasClass C (e - -(lowCount b : ℤ)) (m - -(lowCount b : ℤ))
    rwa [hb, show e - -(e₀ - e) = e₀ by omega, show m - -(e₀ - e) = m + (e₀ - e) by omega]

variable {k : ℕ} {s t e₀ : ℤ}

/-- The degrees with a class of a complex equivalent to a shift of `C ⊗ V^{⊗ k}` go from the
shifted degree of `C` down to `k` below it; so the top one fixes the shift. -/
theorem degree_le_of_hasClass_of_equivalent_tensor
    (hD : D.Equivalent (shiftComplex (C.tensor (wPower k)) s t))
    (h : Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1)
    {m₀ : ℤ} (hC : HasClass C e₀ m₀) :
    (∀ e m, HasClass D e m → e₀ + s - k ≤ e ∧ e ≤ e₀ + s) ∧
      HasClass D (e₀ + s) (m₀ + t) := by
  constructor
  · intro e m he
    rw [hasClass_iff_of_equivalent hD, hasClass_shift_iff, hasClass_tensor_wPower_iff h hC] at he
    omega
  · rw [hasClass_iff_of_equivalent hD, hasClass_shift_iff, hasClass_tensor_wPower_iff h hC]
    refine ⟨by omega, by omega, ?_⟩
    rwa [show m₀ + t - t + (e₀ - (e₀ + s - s)) = m₀ by omega]

/-- **The least level in the top degree.**  If `D` is equivalent to a shift of `C ⊗ V^{⊗ k}` and
the homology of `C` is one-dimensional, in degree `e₀`, then the least level of `D` with a class
of degree `e₀` shifted is the least level of `C` with a non-zero class, shifted. -/
theorem isLeast_hasClass_of_equivalent_tensor
    (hD : D.Equivalent (shiftComplex (C.tensor (wPower k)) s t))
    (h : Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1)
    {m₀ : ℤ} (hC : HasClass C e₀ m₀) (n : ℤ) :
    IsLeast {m | HasClass D (e₀ + s) m} (n + t) ↔
      IsLeast {m | _root_.FilteredComplex.inducedFiltration C.d C.filtration m ≠ ⊥} n := by
  have h1 : ∀ m, HasClass D (e₀ + s) m ↔
      _root_.FilteredComplex.inducedFiltration C.d C.filtration (m - t) ≠ ⊥ := fun m => by
    rw [hasClass_iff_of_equivalent hD, hasClass_shift_iff, hasClass_tensor_wPower_iff h hC,
      inducedFiltration_ne_bot_iff_exists_hasClass,
      show m - t + (e₀ - (e₀ + s - s)) = m - t by omega]
    exact ⟨fun hm => ⟨e₀, hm.2.2⟩, fun ⟨e, he⟩ => ⟨by omega, by omega,
      degree_eq_of_hasClass h he hC ▸ he⟩⟩
  constructor
  · rintro ⟨hn, hl⟩
    refine ⟨?_, fun m hm => ?_⟩
    · have := (h1 _).1 hn
      rwa [add_sub_cancel_right] at this
    · have := hl ((h1 (m + t)).2 (by rwa [add_sub_cancel_right]))
      omega
  · rintro ⟨hn, hl⟩
    refine ⟨(h1 _).2 (by rwa [add_sub_cancel_right]), fun m hm => ?_⟩
    have := hl ((h1 m).1 hm)
    omega

/-- Subquotients described componentwise are products of subquotients. -/
theorem nonempty_subquotient_equiv_pi {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (φ : M ≃ₗ[R] ((i : ι) → N i)) {P Q : Submodule R M} {P' Q' : ∀ i, Submodule R (N i)}
    (hP : ∀ w, w ∈ P ↔ ∀ i, φ w i ∈ P' i) (hQ : ∀ w, w ∈ Q ↔ ∀ i, φ w i ∈ Q' i) :
    Nonempty (Submodule.subquotient P Q ≃ₗ[R]
      ((i : ι) → Submodule.subquotient (P' i) (Q' i))) := by
  let f : P →ₗ[R] ((i : ι) → Submodule.subquotient (P' i) (Q' i)) :=
    LinearMap.pi fun i => Submodule.mkQ _ ∘ₗ
      ((LinearMap.proj i ∘ₗ φ.toLinearMap).restrict fun w hw => (hP w).1 hw i)
  have hsurj : Function.Surjective f := by
    intro g
    choose u hu using fun i => Submodule.Quotient.mk_surjective _ (g i)
    refine ⟨⟨φ.symm fun i => (u i : N i), (hP _).2 fun i => ?_⟩, funext fun i => ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact (u i).2
    · rw [← hu i]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      exact congrFun (φ.apply_symm_apply _) i
  have hker : LinearMap.ker f = Q.comap P.subtype := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, hQ, funext_iff]
    exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)⟩

/-- The homology of `C ⊗ V` in a degree is the product, over the generators of `V`, of the
homology of `C` in the complementary degrees. -/
theorem nonempty_degreeHomology_tensor_equiv (hV : V.d = 0) (e : ℤ) :
    Nonempty (Submodule.subquotient ((C.tensor V).grading e ⊓ LinearMap.ker (C.tensor V).d)
        (((C.tensor V).grading (e + 1)).map (C.tensor V).d) ≃ₗ[ZMod 2]
      ((v : V.Generator) → Submodule.subquotient
        (C.grading (e - V.maslov v) ⊓ LinearMap.ker C.d)
        ((C.grading (e - V.maslov v + 1)).map C.d))) := by
  refine nonempty_subquotient_equiv_pi (tensorComponents C V) (fun w => ?_) fun w => ?_
  · exact ⟨fun h v => ⟨(mem_grading_tensor_iff e w).1 h.1 v,
        (tensor_d_eq_zero_iff hV w).1 h.2 v⟩,
      fun h => ⟨(mem_grading_tensor_iff e w).2 fun v => (h v).1,
        (tensor_d_eq_zero_iff hV w).2 fun v => (h v).2⟩⟩
  · refine (mem_map_d_tensor_iff hV (mem_grading_tensor_iff (e + 1)) w).trans ?_
    simp only [sub_add_eq_add_sub]

/-- The homology of the associated graded complex of `C ⊗ V` in a bidegree is the product, over
the generators of `V`, of that of `C` in the complementary bidegrees. -/
theorem nonempty_gradedPieceHomology_tensor_equiv (hV : V.d = 0) (e a : ℤ) :
    Nonempty (GradedPieceHomology (C.tensor V).grading (C.tensor V).filtration (C.tensor V).d e a
        ≃ₗ[ZMod 2] ((v : V.Generator) →
          GradedPieceHomology C.grading C.filtration C.d (e - V.maslov v) (a - V.level v))) := by
  classical
  have hG : ∀ (u : C.Generator × V.Generator →₀ ZMod 2) (j : ℤ), u ∈ (C.tensor V).grading j ↔
      ∀ v, tensorComponents C V u v ∈ C.grading (j - V.maslov v) :=
    fun u j => mem_grading_tensor_iff j u
  have hF : ∀ (u : C.Generator × V.Generator →₀ ZMod 2) (j : ℤ), u ∈ (C.tensor V).filtration j ↔
      ∀ v, tensorComponents C V u v ∈ C.filtration (j - V.level v) :=
    fun u j => mem_filtration_tensor_iff j u
  refine nonempty_subquotient_equiv_pi (tensorComponents C V) (fun w => ?_) fun w => ?_
  · exact ⟨fun h v => ⟨⟨(hG w e).1 h.1.1 v, (hF w a).1 h.1.2 v⟩, by
        have h2 := (hF ((C.tensor V).d w) (a - 1)).1 h.2 v
        rw [sub_right_comm] at h2
        exact (congrArg (· ∈ C.filtration (a - V.level v - 1))
          (tensorComponents_d hV w v)).mp h2⟩,
      fun h => ⟨⟨(hG w e).2 fun v => (h v).1.1, (hF w a).2 fun v => (h v).1.2⟩,
        (hF ((C.tensor V).d w) (a - 1)).2 fun v => by
          rw [sub_right_comm]
          exact (congrArg (· ∈ C.filtration (a - V.level v - 1))
            (tensorComponents_d hV w v)).mpr (h v).2⟩⟩
  · have h1 : ∀ u : C.Generator × V.Generator →₀ ZMod 2,
        u ∈ (C.tensor V).grading (e + 1) ⊓ (C.tensor V).filtration a ↔
        ∀ v, tensorComponents C V u v ∈
          C.grading (e - V.maslov v + 1) ⊓ C.filtration (a - V.level v) := fun u => by
      refine (and_congr (hG u _) (hF u _)).trans ?_
      simp only [Submodule.mem_inf, forall_and, sub_add_eq_add_sub]
    have h2 : ∀ u : C.Generator × V.Generator →₀ ZMod 2,
        u ∈ (C.tensor V).grading e ⊓ (C.tensor V).filtration (a - 1) ↔
        ∀ v, tensorComponents C V u v ∈
          C.grading (e - V.maslov v) ⊓ C.filtration (a - V.level v - 1) := fun u => by
      refine (and_congr (hG u _) (hF u _)).trans ?_
      simp only [Submodule.mem_inf, forall_and, sub_right_comm a]
    constructor
    · intro hw v
      obtain ⟨x, hx, y, hy, hxy⟩ := (Submodule.mem_sup (R := ZMod 2)
        (p := ((C.tensor V).grading (e + 1) ⊓ (C.tensor V).filtration a).map (C.tensor V).d)
        (p' := (C.tensor V).grading e ⊓ (C.tensor V).filtration (a - 1))).1 hw
      refine Submodule.mem_sup.2 ⟨_, (mem_map_d_tensor_iff hV h1 x).1 hx v, _, (h2 y).1 hy v, ?_⟩
      exact (congrFun (map_add (tensorComponents C V) x y) v).symm.trans
        (congrArg (fun u => tensorComponents C V u v) hxy)
    · intro h
      choose x hx y hy hxy using fun v => Submodule.mem_sup.1 (h v)
      refine (Submodule.mem_sup (R := ZMod 2)
        (p := ((C.tensor V).grading (e + 1) ⊓ (C.tensor V).filtration a).map (C.tensor V).d)
        (p' := (C.tensor V).grading e ⊓ (C.tensor V).filtration (a - 1))).2
        ⟨(tensorComponents C V).symm x,
        (mem_map_d_tensor_iff hV h1 _).2 fun v => ?_, (tensorComponents C V).symm y,
        (h2 _).2 fun v => ?_, ?_⟩
      · rw [LinearEquiv.apply_symm_apply]; exact hx v
      · rw [LinearEquiv.apply_symm_apply]; exact hy v
      · refine ((map_add (tensorComponents C V).symm x y).symm.trans ?_)
        exact (tensorComponents C V).injective
          (((tensorComponents C V).apply_symm_apply _).trans (funext hxy))

end FloerAnalysis
