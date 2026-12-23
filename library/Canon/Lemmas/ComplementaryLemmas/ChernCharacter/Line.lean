import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Orbibundle
import Canon.Lemmas.FurtherNotions.ChernClass.Coordinates
import Canon.Lemmas.FurtherNotions.ChernClass.LineBundle

/-!
# The Chern character of a line bundle

The complex vector bundle of an invertible sheaf with enough maps to the structure sheaf has a first
Chern class `c`, and the Chern character of the sheaf is the exponential of `c`.

## Main results

* `ComplementaryLemmas.ChernCharacter.exists_isChernClasses_of_line`: the first Chern class exists.
* `ComplementaryLemmas.ChernCharacter.exists_rationalChernCharacter_of_line`: the Chern character.
-/

open AlgebraicTopology CategoryTheory AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge
  GromovWitten FurtherNotions.ChernClass StableMappingClass.Recon Topology

noncomputable section

namespace ComplementaryLemmas.ChernCharacter

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of k)}
  {E : X.Modules}

/-- A vector of a frame of an invertible sheaf is not zero. -/
theorem zero_smul_combination_ne [E.IsQuasicoherent] {U : X.Opens} {e : Fin 1 → Γ(E, U)}
    (he : IsFrame E e) (x : {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U}) {a : Fin 1 → ℂ}
    (ha : a ≠ 0) :
    (0 : ℂ) • ComplexBundle.combination e (x, a) ≠ ComplexBundle.combination e (x, a) :=
  fun h => ha <| (congrArg Prod.snd ((ComplexBundle.isOpenEmbedding_combination he).injective
    ((ComplexBundle.smul_combination e 0 (x, a)).symm.trans h))).symm.trans (zero_smul ℂ a)

/-- The lines in the fibres of the bundle of an invertible sheaf are the points of the base. -/
theorem exists_orbitProj_comp_eq_id (hE : E.IsLocallyFreeOfRank 1) :
    ∃ t : C(X.ValuedPoints s ℂ, OrbitSpace (⊤ : Subgroup (Unit → ℂˣ))
        (NonzeroVector (ComplexBundle s E))),
      (orbitProj (p := ComplexBundle.proj s E) fun _ _ => rfl).comp t = ContinuousMap.id _ ∧
        t.comp (orbitProj (p := ComplexBundle.proj s E) fun _ _ => rfl) = ContinuousMap.id _ := by
  have := hE.isVectorBundle.isQuasicoherent
  have := ComplexBundle.continuousSMul (s := s) hE
  let P := orbitProj (p := ComplexBundle.proj s E) fun _ _ => rfl
  have hfr (x : X.ValuedPoints s ℂ) : ∃ (U : X.Opens) (_ : ⊤ ≤ x.1 ⁻¹ᵁ U) (e : Fin 1 → Γ(E, U)),
      IsFrame E e := by
    obtain ⟨U, hU, e, he⟩ := exists_frame_fin hE (x.1 (IsLocalRing.closedPoint ℂ))
    exact ⟨U, fun y _ => by rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)], e, he⟩
  have hinj : Function.Injective P := by
    intro v w h
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective v
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective w
    replace h : v.1.point = w.1.point := h
    obtain ⟨U, hU, e, he⟩ := hfr v.1.point
    obtain ⟨⟨x, a⟩, ha⟩ := ComplexBundle.exists_combination_eq he hU
    obtain ⟨⟨y, b⟩, hb⟩ := ComplexBundle.exists_combination_eq he (h ▸ hU : ⊤ ≤ w.1.point.1 ⁻¹ᵁ U)
    have hxy : x = y := Subtype.ext ((congrArg ComplexBundle.point ha).trans
      (h.trans (congrArg ComplexBundle.point hb).symm))
    subst hxy
    have h0 {v : NonzeroVector (ComplexBundle s E)} {a : Fin 1 → ℂ}
        (ha : ComplexBundle.combination e (x, a) = v.1) : a 0 ≠ 0 := fun h => v.2 <| by
      rw [← ha, ComplexBundle.smul_combination]
      refine congrArg (fun c => ComplexBundle.combination e (x, c)) (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      exact (zero_smul ℂ (a 0)).trans h.symm
    refine toOrbitSpace_eq_iff.2 ⟨⟨fun _ => Units.mk0 (a 0 / b 0) (div_ne_zero (h0 ha) (h0 hb)),
      Subgroup.mem_top _⟩, Subtype.ext ?_⟩
    change (a 0 / b 0) • w.1 = v.1
    rw [← ha, ← hb, ComplexBundle.smul_combination]
    refine congrArg (fun c => ComplexBundle.combination e (x, c)) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact div_mul_cancel₀ _ (h0 hb)
  let σ {U : X.Opens} {e : Fin 1 → Γ(E, U)} (he : IsFrame E e) :
      C({x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U}, NonzeroVector (ComplexBundle s E)) :=
    ⟨fun x => ⟨ComplexBundle.combination e (x, 1), zero_smul_combination_ne he x one_ne_zero⟩,
      ((ComplexBundle.continuous_combination e).comp (by fun_prop)).subtype_mk _⟩
  have hσ {U : X.Opens} {e : Fin 1 → Γ(E, U)} (he : IsFrame E e) (x) :
      P (toOrbitSpace ⊤ (σ he x)) = x := rfl
  have hsurj : Function.Surjective P := fun x =>
    have ⟨_, hU, _, he⟩ := hfr x
    ⟨_, hσ he ⟨x, hU⟩⟩
  let t := (Equiv.ofBijective P ⟨hinj, hsurj⟩).symm
  refine ⟨⟨t, continuous_iff_continuousAt.2 fun x => ?_⟩,
    ContinuousMap.ext (Equiv.ofBijective P ⟨hinj, hsurj⟩).apply_symm_apply,
    ContinuousMap.ext (Equiv.ofBijective P ⟨hinj, hsurj⟩).symm_apply_apply⟩
  obtain ⟨U, hU, e, he⟩ := hfr x
  have h1 : t ∘ Subtype.val = toOrbitSpace ⊤ ∘ σ he :=
    funext fun x => (Equiv.symm_apply_eq _).2 (hσ he x).symm
  have h2 : Continuous (t ∘ Subtype.val) :=
    h1 ▸ (toOrbitSpace ⊤).continuous.comp (σ he).continuous
  exact ((ComplexBundle.isOpen_points U).isOpenEmbedding_subtypeVal.continuousAt_iff
    (x := ⟨x, hU⟩)).1 h2.continuousAt

/-- **A line bundle has Chern classes** if finitely many maps to the structure sheaf have no common
zero on it other than the zero vectors. -/
theorem exists_isChernClasses_of_line (hE : E.IsLocallyFreeOfRank 1) {m : ℕ}
    {φ : Fin m → (E ⟶ SheafOfModules.unit X.ringCatSheaf)}
    (hφ : ∀ v : ComplexBundle s E, (∀ i, ComplexBundle.linearForm s (φ i) v = 0) →
      (0 : ℂ) • v = v) : ∃ c, IsChernClasses (ComplexBundle.proj s E) 1 c := by
  have := ComplexBundle.continuousSMul (s := s) hE
  obtain ⟨t, ht, ht'⟩ := exists_orbitProj_comp_eq_id (s := s) hE
  have hf (i) (a : ℂ) (v : ComplexBundle s E) : ComplexBundle.linearForm s (φ i) (a • v) =
      a * ComplexBundle.linearForm s (φ i) v :=
    map_smul (ComplexFibre.functional v.point (φ i)) a v.vector
  let F := vectorFrame hf hφ
  let z : C(X.ValuedPoints s ℂ, ComplexBundle s E) := ⟨fun x => ⟨x, 0⟩, by
    have h := (ComplexBundle.continuous_combination (s := s) (E := E) (U := ⊤) (n := 0) ![]).comp
      (f := fun x => (⟨x, fun _ _ => trivial⟩, ![])) (by fun_prop)
    exact h⟩
  have hV : IsOpen {v : ComplexBundle s E | (0 : ℂ) • v ≠ v} := by
    have h : {v : ComplexBundle s E | (0 : ℂ) • v ≠ v} =
        ⋃ i, {v | ComplexBundle.linearForm s (φ i) v ≠ 0} := by
      ext v
      rw [Set.mem_iUnion]
      exact ⟨fun h => not_forall.1 fun h' => h (hφ v h'), fun ⟨i, hi⟩ h => hi <| by
        rw [← h, hf, zero_mul]⟩
    rw [h]
    exact isOpen_iUnion fun i => isOpen_ne_fun (ContinuousMap.continuous _) continuous_const
  exact ⟨fun j => if j = 0 then 1 else if j = 1 then
    -ComplexCohomology.of 2 (singularCohomologyB.map ℂ ℂ 2 t (F.euler ℂ)) else 0,
    (isChernClasses_line_iff (coneFrame hf hφ) F hV (fun _ _ => rfl) (z := z)
      (ComplexBundle.isComplexOrbibundle hE)
      (fun v => congrArg (ComplexBundle.mk v.point) (zero_smul ℂ v.vector).symm) (s := t) ht
      (by rw [singularCohomologyB.map_map, ht', singularCohomologyB.map_id]; rfl)).2
        ⟨if_pos rfl, rfl, fun j hj => by rw [if_neg (by omega), if_neg (by omega)]⟩⟩

/-- **The Chern character of a line bundle** is the exponential of its first Chern class. -/
theorem exists_rationalChernCharacter_of_line (hE : E.IsLocallyFreeOfRank 1)
    {c : ℕ → ComplexCohomology (X.ValuedPoints s ℂ)}
    (hc : IsChernClasses (ComplexBundle.proj s E) 1 c) :
    ∃ d : RationalChernCharacter s E, ∀ i, i.factorial * d.ch i = c 1 ^ i := by
  have h (i : ℕ) : (i.factorial : ComplexCohomology (X.ValuedPoints s ℂ)) *
      ((i.factorial : ℂ)⁻¹ • c 1 ^ i) = c 1 ^ i := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero), one_smul]
  refine ⟨⟨1, hE, c, hc, fun i => (i.factorial : ℂ)⁻¹ • c 1 ^ i, by simp, fun i => ?_⟩, h⟩
  simp only [h]
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases i with _ | _ | i
  · simp
  · simp [hc.2.1]
  · rw [hc.2.2.1 _ (by omega), mul_zero, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun j _ => ?_]
    · simp [hc.2.1, pow_succ' (c 1) (i + 1)]
    · simp [hc.2.2.1 (j + 1 + 1) (by omega)]

end ComplementaryLemmas.ChernCharacter
