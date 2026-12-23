import Canon.KhovanovRozansky.CobordismMap.Witnesses.Circles

/-!
# Matchings with nothing inside their disc

A map linear over the outside is then diagonal in the basis of the complex, for the tests of the maps
assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

/-- An exchange on a basis element, when the parity is that of the two chosen elements. -/
theorem replaceGen_self_single {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (γ : m.Index n) (r : m.Position) (a : FactorGen n (m.kind r)) [Decidable (γ r = a)] :
    m.replaceGen n r a a (Finsupp.single γ 1) = if γ r = a then Finsupp.single γ 1 else 0 := by
  classical
  rw [replaceGen_single]
  by_cases h : γ r = a
  · subst h
    rw [if_pos rfl, if_pos rfl, Function.update_eq_self, CharTwo.add_self_eq_zero, sub_self,
      LinkMarking.passSign, zero_mul, zero_mul, Int.negOnePow_zero]
    simp [MatrixFactorization.paritySign]
  · rw [if_neg h, if_neg h]

/-- With nothing inside the disc, a map of the form `1 ⊗ F` keeps every basis element up to a
polynomial. -/
theorem single_of_nothingInside {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    {p : ZMod 2} {h : ℤ} {g : m.Chain n →ₗ[ℚ] m.Chain n}
    (hlin : (identityMatching m).IsOutsideLinear n p h g) (γ : m.Index n)
    (q : MvPolynomial m.MarkVar ℚ) :
    g (Finsupp.single γ q) = q • Finsupp.single γ (g (Finsupp.single γ 1) γ) := by
  classical
  obtain ⟨hX, hR⟩ := hlin
  have hmul : ∀ v : m.Chain n, g (q • v) = q • g v := by
    intro v
    induction q using MvPolynomial.induction_on generalizing v with
    | C r => rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
    | add q q' hq hq' => rw [add_smul, add_smul, map_add, hq, hq']
    | mul_X q x hq => rw [mul_smul, mul_smul, hq]; exact congrArg (q • ·) (hX x x rfl v)
  have h1 := hmul (Finsupp.single γ 1)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h1
  rw [h1]
  refine congrArg (q • ·) (Finsupp.ext fun δ => ?_)
  by_cases hne : δ = γ
  · subst hne; rw [Finsupp.single_eq_same]
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  have key : ∀ v : m.Chain n, m.replaceGen n r (γ r) (γ r) v δ = 0 := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, add_zero]
    | single η q =>
      rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, replaceGen_self_single,
        Finsupp.smul_apply]
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne, smul_zero]
        exact fun e => hr (by rw [e, h])
      · simp
  have h := hR r r rfl rfl (γ r) (γ r) (Finsupp.single γ 1)
  rw [replaceGen_self_single, if_pos rfl, CharTwo.add_self_eq_zero, mul_zero] at h
  rw [Finsupp.single_eq_of_ne hne, h]
  exact (congrArg (_ • ·) (key _)).trans (smul_zero _)

/-- A basis element has the degrees of its choice. -/
theorem hasTridegree_single_one {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (γ : m.Index n) : m.HasTridegree n
      (((m.tensorProduct n).2.X (m.indexEquiv n γ).1).parity (m.indexEquiv n γ).2)
      (m.indexEquiv n γ).1
      (((m.tensorProduct n).2.X (m.indexEquiv n γ).1).deg (m.indexEquiv n γ).2)
      (Finsupp.single γ 1) := by
  classical
  intro δ a ha
  rw [Finsupp.single_apply] at ha
  split_ifs at ha with e
  · obtain rfl := e
    obtain rfl : a = 0 := by simpa using ha
    exact ⟨rfl, rfl, by rw [map_zero, Nat.cast_zero, mul_zero, add_zero]⟩
  · simp at ha

/-- With nothing inside the disc, a map of the form `1 ⊗ F` that shifts the parity or the
cohomological degree is zero. -/
theorem eq_zero_of_nothingInside {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    {p : ZMod 2} {h h' q : ℤ} {g : m.Chain n →ₗ[ℚ] m.Chain n}
    (hlin : (identityMatching m).IsOutsideLinear n p h g)
    (hhom : (identityMatching m).IsHomogeneous n p h' q g) (hp : p ≠ 0 ∨ h' ≠ 0) : g = 0 := by
  refine Finsupp.lhom_ext fun γ r => ?_
  have h0 : g (Finsupp.single γ 1) γ = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.2 hne
    obtain ⟨e₁, e₂, -⟩ := hhom _ _ _ _ (hasTridegree_single_one n m γ) γ a ha
    exact hp.elim (fun hp => hp (by simpa using e₁)) fun hp => hp (by simpa using e₂)
  rw [single_of_nothingInside n m hlin, h0, Finsupp.single_zero, smul_zero, LinearMap.zero_apply]

/-- With nothing inside the disc every map of degree zero that is linear over the outside is a
rational multiple of the identity, even unless it is zero. -/
theorem eq_smul_id_of_nothingInside {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    {p : ZMod 2} {g : m.Chain n →ₗ[ℚ] m.Chain n}
    (hlin : (identityMatching m).IsOutsideLinear n p 0 g)
    (hhom : (identityMatching m).IsHomogeneous n p 0 0 g) :
    ∃ c : ℚ, g = c • LinearMap.id ∧ (g ≠ 0 → p = 0) := by
  classical
  obtain ⟨hX, hR⟩ := hlin
  have hexch : ∀ (r : m.Position) (a b : FactorGen n (m.kind r)) (v : m.Chain n),
      g (m.replaceGen n r a b v) =
        paritySign
          (p * (LinkMarking.genParity n (m.kind r) a + LinkMarking.genParity n (m.kind r) b)) •
          m.replaceGen n r a b (g v) := fun r a b v => by
    have := hR r r rfl rfl a b v
    simpa using this
  have hmul := single_of_nothingInside n m ⟨hX, hR⟩
  have hg : ∀ γ, g (Finsupp.single γ 1) = Finsupp.single γ (g (Finsupp.single γ 1) γ) :=
    fun γ => (hmul γ 1).trans (one_smul _ _)
  have hstep : ∀ (γ : m.Index n) r (b : FactorGen n (m.kind r)),
      g (Finsupp.single (Function.update γ r b) 1) (Function.update γ r b) =
        paritySign (p * (LinkMarking.genParity n (m.kind r) (γ r) +
          LinkMarking.genParity n (m.kind r) b)) • g (Finsupp.single γ 1) γ := by
    intro γ r b
    have h := hexch r (γ r) b (Finsupp.single γ 1)
    rw [hg γ, replaceGen_single, if_pos rfl, replaceGen_single, if_pos rfl, map_zsmul,
      smul_comm (paritySign _)] at h
    have h' := DFunLike.congr_fun h (Function.update γ r b)
    rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same] at h'
    have hu : IsUnit (m.passSign n r γ
        (LinkMarking.genParity n (m.kind r) (γ r) + LinkMarking.genParity n (m.kind r) b)
        (LinkMarking.genHeight n (m.kind r) b - LinkMarking.genHeight n (m.kind r) (γ r))) := by
      rw [LinkMarking.passSign]
      refine IsUnit.mul ?_ (Units.isUnit _)
      simp only [paritySign]
      split_ifs <;> simp
    exact hu.smul_left_cancel.1 h'
  rcases isEmpty_or_nonempty (m.Index n) with hE | ⟨⟨γ₀⟩⟩
  · have h0 : g = 0 := LinearMap.ext fun v => Finsupp.ext fun γ => hE.elim γ
    exact ⟨0, by rw [h0, zero_smul], fun h => absurd h0 h⟩
  set q := g (Finsupp.single γ₀ 1) γ₀ with hq
  have hall : ∀ γ, ∃ s : ℤ, g (Finsupp.single γ 1) γ = s • q ∧ (p = 0 → s = 1) := by
    intro γ
    suffices H : ∀ (S : Finset m.Position) (γ : m.Index n), (∀ r ∉ S, γ r = γ₀ r) →
        ∃ s : ℤ, g (Finsupp.single γ 1) γ = s • q ∧ (p = 0 → s = 1) from
      H Finset.univ γ fun r hr => absurd (Finset.mem_univ r) hr
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro γ h
      obtain rfl : γ = γ₀ := funext fun r => h r (Finset.notMem_empty r)
      exact ⟨1, (one_smul _ _).symm, fun _ => rfl⟩
    | insert r S hrS ih =>
      intro γ h
      obtain ⟨s, hs, hs1⟩ := ih (Function.update γ r (γ₀ r)) fun r' hr' => by
        by_cases e : r' = r
        · subst e; rw [Function.update_self]
        · rw [Function.update_of_ne e, h r' (by simp [hr', e])]
      have h2 := hstep (Function.update γ r (γ₀ r)) r (γ r)
      rw [Function.update_idem, Function.update_eq_self, hs, Function.update_self] at h2
      refine ⟨_, h2.trans (smul_smul _ _ _), fun hp => ?_⟩
      rw [hs1 hp, hp, zero_mul, mul_one]
      rfl
  by_cases hq0 : q = 0
  · have h0 : g = 0 := Finsupp.lhom_ext fun γ r => by
      obtain ⟨s, hs, -⟩ := hall γ
      rw [hmul, hs, hq0, smul_zero, Finsupp.single_zero, smul_zero, LinearMap.zero_apply]
    exact ⟨0, by rw [h0, zero_smul], fun h => absurd h0 h⟩
  have hout := hhom _ _ _ _ (hasTridegree_single_one n m γ₀)
  obtain ⟨a, ha⟩ := (MvPolynomial.support_nonempty.2 hq0)
  obtain ⟨e1, -, e3⟩ := hout γ₀ a ha
  have hp : p = 0 := by simpa using e1
  have hc : q = C (coeff 0 q) := by
    refine MvPolynomial.ext _ _ fun b => ?_
    rw [coeff_C]
    split_ifs with hb
    · subst hb; rfl
    · by_contra hne
      obtain ⟨-, -, e⟩ := hout γ₀ b (MvPolynomial.mem_support_iff.2 hne)
      exact hb (Finsupp.ext fun x => by
        have h2 : 2 * ((b.degree : ℕ) : ℤ) = 0 := add_left_cancel e
        have : b.degree = 0 := by omega
        rw [(Finsupp.degree_eq_zero_iff b).1 this])
  refine ⟨coeff 0 q, Finsupp.lhom_ext fun γ r => ?_, fun _ => hp⟩
  obtain ⟨s, hs, hs1⟩ := hall γ
  rw [hmul, hs, hs1 hp, one_smul, hc, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_C_mul, coeff_C, if_pos rfl,
    mul_comm]

/-- The circle with two marks, which the matching exchanges, with nothing inside the disc. -/
abbrev exchangedMarks : DiscMatching (circles 1) (circles 1) :=
  ⟨circleMarking 1 2, circleMarking 1 2, PEquiv.refl _, Equiv.toPEquiv
    ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr
      (Equiv.sigmaCongrRight fun _ => Fin.revPerm)))⟩

/-- Its first arc does not go to itself together with its ends. -/
theorem not_ends_exchangedMarks (a : Fin exchangedMarks.marking.linkArcs.length)
    (h : List.Forall₂ (fun x x' => x' ∈ exchangedMarks.marks x)
      (exchangedMarks.marking.ends (.inr (.inl a)))
      (exchangedMarks.marking.ends (.inr (.inl a)))) : False := by
  have hx := Option.some.inj (List.forall₂_cons.1 h).1
  generalize (exchangedMarks.marking.linkArcs.get _).1 = x at hx
  rcases x with p | e | ⟨l, r⟩
  · exact isEmptyElim p
  · exact isEmptyElim e.1.1
  · exact (show ∀ r : Fin 2, r.rev ≠ r by decide) r
      (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj hx))).2)

end KhovanovRozansky.Test

end
