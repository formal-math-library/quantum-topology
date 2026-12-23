/-
The conormal differential when capping operators and framed paths change.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.CapSigns
import Canon.Lemmas.KnotContact.CappingFilling
import Canon.Lemmas.KnotContact.OrientedSigns

/-!
# Rescaling the generators

Give each chord `a` a unit monomial `u a`, with a sign and three exponents, and send the generator
`a` to `u a • a`.  If a change of the choices multiplies the value of every disc by the monomials of
its negative chords over that of its positive one, then it conjugates the sum over classes by this
map.  Signs on the equations of capping operators and other frames along the paths of the chords are
such changes.

## Main results

* `ContactCurves.ConormalDGA.isSumOverClasses_rescale`: the sum of the changed values.
* `ContactCurves.ConormalDGA.exists_hasFramedWeight`: the weights for other frames.
-/

open ComplementaryLemmas (lineWord)

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The unit of the coefficients with the sign `u.1` and the exponents `u.2`. -/
def unitMonomial (u : ℤˣ × (Fin 3 → ℤ)) : Coefficient :=
  AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm u.2) (u.1 : ℤ)

theorem unitMonomial_mul (u v : ℤˣ × (Fin 3 → ℤ)) :
    unitMonomial u * unitMonomial v = unitMonomial (u.1 * v.1, u.2 + v.2) := by
  rw [unitMonomial, unitMonomial, unitMonomial, AddMonoidAlgebra.single_mul_single, Units.val_mul]
  congr 1
  ext i
  simp

theorem unitMonomial_one : unitMonomial (1, 0) = 1 := by
  rw [unitMonomial, AddMonoidAlgebra.one_def]
  congr 1
  ext i
  simp

theorem unitMonomial_neg_one : unitMonomial (-1, 0) = -1 := by
  rw [← unitMonomial_one, unitMonomial, unitMonomial, Units.val_neg, AddMonoidAlgebra.single_neg]

/-- A product of rescaled generators is the rescaled product. -/
theorem prod_ofFn_smul {A : Type*} [Ring A] [Algebra Coefficient A] :
    ∀ {n : ℕ} (u : Fin n → ℤˣ × (Fin 3 → ℤ)) (x : Fin n → A),
      (List.ofFn fun i => unitMonomial (u i) • x i).prod =
        unitMonomial (∏ i, (u i).1, ∑ i, (u i).2) • (List.ofFn x).prod
  | 0, u, x => by simp [unitMonomial_one]
  | n + 1, u, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul (fun i => u i.succ) fun i => x i.succ,
      List.ofFn_succ, List.prod_cons, smul_mul_smul_comm, unitMonomial_mul, Fin.prod_univ_succ,
      Fin.sum_univ_succ]

/-- The map that sends each generator `a` to `u a • a`. -/
def rescale (u : ReebChord K → ℤˣ × (Fin 3 → ℤ)) :
    FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] FreeAlgebra Coefficient (ReebChord K) :=
  FreeAlgebra.lift Coefficient fun a => unitMonomial (u a) • FreeAlgebra.ι Coefficient a

theorem rescale_word (u : ReebChord K → ℤˣ × (Fin 3 → ℤ)) (D : ConeDisc K J) :
    rescale u (lineWord D) =
      unitMonomial (∏ j, (u (D.negative j)).1, ∑ j, (u (D.negative j)).2) • lineWord D := by
  rw [lineWord, map_list_prod, List.map_ofFn,
    ← prod_ofFn_smul (fun j => u (D.negative j))
      fun j => FreeAlgebra.ι Coefficient (D.negative j)]
  exact congrArg List.prod (congrArg List.ofFn (funext fun j => by simp [rescale]))

/-- If the changed values of a disc differ by the monomials of its negative chords over that of
its positive one, the changed sum is the conjugated one. -/
theorem isSumOverClasses_rescale (u : ReebChord K → ℤˣ × (Fin 3 → ℤ))
    {value value' : ConeDisc K J → ℤˣ → (Fin 3 → ℤ) → Prop} {c : ReebChord K}
    {x : FreeAlgebra Coefficient (ReebChord K)}
    (hval : ∀ D σ m, value D σ m →
      value' D (σ * (u D.positive).1 * ∏ j, (u (D.negative j)).1)
        (m - (u D.positive).2 + ∑ j, (u (D.negative j)).2))
    (h : IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame value lineWord x) :
    IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame value' lineWord
      (unitMonomial ((u c).1, -(u c).2) • rescale u x) := by
  obtain ⟨n, D, σ, m, hD, hinj, hall, rfl⟩ := h
  refine ⟨n, D, fun i => σ i * (u c).1 * ∏ j, (u ((D i).negative j)).1,
    fun i => m i - (u c).2 + ∑ j, (u ((D i).negative j)).2,
    fun i => ⟨(hD i).1, ?_⟩, hinj, fun E hE => ?_, ?_⟩
  · have := hval _ _ _ (hD i).2
    rwa [(hD i).1.1] at this
  · obtain ⟨i, hs, hv⟩ := hall E hE
    refine ⟨i, hs, ?_⟩
    have e := hval _ _ _ hv
    obtain ⟨_, _, _, _, _, hn, _, hi, _⟩ := hs
    rw [hE.1, ← Equiv.prod_comp (finCongr hn) fun j => (u (E.negative j)).1,
      ← Equiv.sum_comp (finCongr hn) fun j => (u (E.negative j)).2] at e
    simpa only [finCongr_apply, (hi _).1] using e
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, rescale_word, smul_smul, smul_smul]
    refine congrArg (fun z : Coefficient => z • lineWord (D i)) ?_
    rw [show (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (m i)) ((σ i : ℤˣ) : ℤ) :
      Coefficient) = unitMonomial (σ i, m i) from rfl, unitMonomial_mul, unitMonomial_mul]
    change unitMonomial ((u c).1 * σ i * ∏ j, (u ((D i).negative j)).1,
        -(u c).2 + m i + ∑ j, (u ((D i).negative j)).2) =
      unitMonomial (σ i * (u c).1 * ∏ j, (u ((D i).negative j)).1,
        m i - (u c).2 + ∑ j, (u ((D i).negative j)).2)
    rw [mul_comm (u c).1, neg_add_eq_sub]

/-- **Weights for other frames** along the same paths: each chord adds a number of spheres. -/
theorem exists_hasFramedWeight {N : ℝ → Space} {hN : IsSeifertNormal K N}
    {path path' : ∀ c, FramedPath K N c}
    (h : ∀ c, (path' c).toCappingCoord = (path c).toCappingCoord) :
    ∃ k : ReebChord K → ℤ, ∀ {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J) {m},
      D.HasFramedWeight hN path m →
        D.HasFramedWeight hN path' (m + ![0, 0, k D.positive - ∑ j, k (D.negative j)]) := by
  choose k hk using fun a => exists_int_angle_sub (path a) (path' a) (by rw [h]) (by rw [h])
  refine ⟨k, fun D m hm => ?_⟩
  obtain ⟨⟨A, hA, hm⟩, f, lift, top, bot, left, right, hF, hl, ht, hb, hlr, h0, h1, h2⟩ := hm
  have hj : ∀ a, (path' a).jump 0 = (path a).jump 0 ∧ (path' a).jump 1 = (path a).jump 1 :=
    fun a => by simp [FramedPath.jump, h]
  refine ⟨⟨A, by simpa only [h] using hA, fun l => ?_⟩, f, lift, top, bot, left, right, hF, hl, ht,
    hb, hlr, ?_, ?_, ?_⟩
  · rw [← hm l]
    fin_cases l <;> simp
  · simpa [(hj _).1] using h0
  · simpa [(hj _).2] using h1
  · have hk' : ∀ a, (path' a).jump 2 = (path a).jump 2 + k a * (4 * Real.pi) := fun a => by
      linarith [hk a]
    simp only [hk', (hj _).1, (hj _).2, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2 ⊢
    simp only [Pi.add_apply, Matrix.cons_val, Int.cast_add, Int.cast_sub, Int.cast_sum,
      ← Finset.sum_mul]
    linarith

end ContactCurves.ConormalDGA
