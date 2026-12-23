import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoNonsplit
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoSeries
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.LinearConstituents
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.TorusDuality

/-!
# The Jordan decomposition for `GL₂` over the field with two elements

The group `GL₂` over an algebraically closed field of characteristic two, with the Frobenius
endomorphism that squares the matrix entries, is dual to itself.

* `nonempty_jordanDecomposition_one`, `toEquiv_eq_one`: the series of `1` consists of the unipotent
  characters, and every Jordan decomposition maps the trivial character to the trivial character.
* `nonempty_jordanDecomposition_of_orderOf_eq_three`: the series of an element of order three
  consists of the sign character, the image of the trivial character of the nonsplit torus, with the
  sign `-1`.
-/

noncomputable section

open HopfAlgebra MonoidAlgebra

namespace ComplementaryLemmas

section General

/-- The inner product of class functions along an isomorphism of groups. -/
theorem classFunctionInner_comp {K Γ Γ' : Type*} [Field K] [Group Γ] [Group Γ'] [Fintype Γ]
    [Fintype Γ'] (e : Γ ≃* Γ') (χ ψ : Γ' → K) :
    classFunctionInner (χ ∘ e) (ψ ∘ e) = classFunctionInner χ ψ := by
  rw [classFunctionInner, classFunctionInner, Fintype.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun g ↦ by simp

open scoped Classical in
theorem valuesByOrder_inv {Γ M : Type*} [Group Γ] (a b c : M) (γ : Γ) :
    valuesByOrder a b c γ⁻¹ = valuesByOrder a b c γ :=
  if_congr inv_eq_one rfl (if_congr (by rw [← mul_inv_rev, inv_eq_one]) rfl rfl)

end General

namespace GLTwoFrobenius

variable {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] {K : Type} [Field K] [IsAlgClosed K]
  [CharZero K]
  {D : DeligneLusztigDatum (withFrobenius k 2 1 le_rfl) (dualWithFrobenius k 2 1 le_rfl) K}
  (hD : D.dualTori = dualTori k 2 1)

theorem centralizer_one {G : Type*} [Group G] : Subgroup.centralizer {(1 : G)} = ⊤ :=
  top_unique fun g _ => Subgroup.mem_centralizer_singleton_iff.2 (by simp)

/-- Dual tori induce the same function from the trivial characters. -/
theorem induction_one_eq {T T' : FrobeniusTorus (frobenius k 2 1)}
    {θ : T.fixed →* Kˣ} {s : Points k (HopfPoint.GLTwo k) k} (h : D.IsDual T θ T' s) :
    (T.induction K fun _ => 1) = T'.induction K fun _ => 1 := by
  obtain ⟨P, -, hT, hT', -⟩ := h
  have hF := isFrobeniusEndomorphism_frobenius k 2 1 le_rfl
  have hcard : Nat.card T.fixed = Nat.card T'.fixed := TorusDuality.card_fixed_eq hF hF hT hT'
  rcases induction_one K T with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases induction_one K T' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · rw [h2, h2']
  · omega
  · omega
  · rw [h2, h2']

/-- A character that corresponds to `1` is trivial. -/
theorem apply_eq_one {T T' : FrobeniusTorus (frobenius k 2 1)} {θ : T.fixed →* Kˣ}
    (h : D.IsDual T θ T' 1) : θ = 1 := by
  obtain ⟨P, -, hT, -, hP⟩ := h
  refine MonoidHom.ext fun g => ?_
  obtain ⟨t, ht⟩ : ((g : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) : Points k _ k) ∈
    Set.range P.point := hT ▸ g.2
  exact hP.apply_eq_one ht

variable (k) in
/-- The diagonal torus has one fixed point. -/
theorem card_splitTorus : Nat.card (splitTorus k 2 1).fixed = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩
  have h (g : (splitTorus k 2 1).fixed) : g = 1 := by
    refine Subtype.ext (Subtype.ext (GLTwoProjection.toMatrix_injective ?_))
    have h1 := (GLTwoBlock.pointsEnd_eq_iff k _).1 g.1.2
    obtain ⟨a, b, hab⟩ := mem_torus_iff.1 ((dynamicLevi_diagonalCocharacter k).le g.2)
    have hab : GLTwoProjection.toMatrix (g : (pointsEnd (frobenius k 2 1) k).eqLocus
      (MonoidHom.id _)).1 = !![(a : k), 0; 0, (b : k)] := hab
    have ha := h1 0 0
    have hb := h1 1 1
    rw [hab] at ha hb
    have key (u : kˣ) (hu : (u : k) ^ 2 = u) : (u : k) = 1 :=
      mul_left_cancel₀ u.ne_zero (by rw [← sq, hu, mul_one])
    refine hab.trans (Eq.trans ?_ (map_one GLTwoProjection.toMatrix).symm)
    rw [key a ha, key b hb, Matrix.one_fin_two]
  rw [h a, h b]

variable (k) in
/-- The nonsplit torus has three fixed points. -/
theorem card_nonsplitTorus : Nat.card (nonsplitTorus k).fixed = 3 := by
  have h := induction_one ℂ (nonsplitTorus k)
  refine (h.resolve_left fun h => ?_).1
  have := (Nat.card_eq_one_iff_unique.1 h.1).1
  have hc : GLTwoBlock.companion ≠ 1 := by decide
  let c : (nonsplitTorus k).fixed := ⟨GLTwoBlock.fixedEquiv k GLTwoBlock.companion,
    (mem_nonsplitTorus_iff k _).2 rfl⟩
  have h1 : c = 1 := Subsingleton.elim _ _
  exact hc ((GLTwoBlock.fixedEquiv k).injective ((congrArg Subtype.val h1).trans (map_one _).symm))

include hD

/-- Every stable maximal torus is in duality with itself, with the trivial character for `1`. -/
theorem isDual_one (T : FrobeniusTorus (frobenius k 2 1)) : D.IsDual T 1 T 1 := by
  obtain ⟨P, hP, hT, hT'⟩ := exists_isConj le_rfl T
  exact ⟨P, hD ▸ hP, hT, hT', isDualAt_one D P _⟩

/-- **The Jordan decomposition for `1`** is the identity of the unipotent characters. -/
theorem nonempty_jordanDecomposition_one
    [Finite (((pointsEnd (frobenius k 2 1) k).centralizerRestrict 1).eqLocus (MonoidHom.id _))] :
    Nonempty (D.JordanDecomposition 1) := by
  let e := (isLangInclusion_centralizer (frobenius k 2 1) 1 centralizer_one).fixedEquiv
  have he : centralizerUnipotentCharacters (frobenius k 2 1) 1 K =
      (· ∘ e) '' D.lusztigSeries (ConjClasses.mk 1) := by
    rw [lusztigSeries_one D hD]
    exact centralizerUnipotentCharacters_of_eq_top (frobenius k 2 1) 1 centralizer_one K
  have hinj : Function.Injective fun χ : _ → K => χ ∘ e := e.surjective.injective_comp_right
  let E := (Equiv.setCongr he).trans (Equiv.Set.image (· ∘ e) _ hinj).symm
  refine ⟨E, 1, fun T θ T' h χ => ?_⟩
  let _ := Fintype.ofFinite ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))
  let _ := Fintype.ofFinite
    (((pointsEnd (frobenius k 2 1) k).centralizerRestrict 1).eqLocus (MonoidHom.id _))
  have hχ : (E χ).1 ∘ e = χ.1 := congrArg Subtype.val (E.symm_apply_apply χ)
  have hθ : (fun g => (θ g : K)) = fun _ => 1 := funext fun g => by
    rw [apply_eq_one h]
    rfl
  rw [hθ, Units.val_one, Int.cast_one, one_mul, ← hχ]
  refine Eq.trans ?_ (congrArg (classFunctionInner _)
    (centralizerInduction_of_eq_top (frobenius k 2 1) 1 centralizer_one K T').symm)
  refine Eq.trans ?_ (classFunctionInner_comp e _ _).symm
  rw [induction_one_eq h]

/-- Every Jordan decomposition for `1` maps the trivial character to the trivial character. -/
theorem toEquiv_eq_one
    [Finite (((pointsEnd (frobenius k 2 1) k).centralizerRestrict 1).eqLocus (MonoidHom.id _))]
    (J : D.JordanDecomposition 1) {χ : centralizerUnipotentCharacters (frobenius k 2 1) 1 K}
    (hχ : χ.1 = fun _ => 1) : (J.toEquiv χ).1 = fun _ => 1 := by
  let _ := Fintype.ofFinite ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))
  let _ := Fintype.ofFinite
    (((pointsEnd (frobenius k 2 1) k).centralizerRestrict 1).eqLocus (MonoidHom.id _))
  have key (T : FrobeniusTorus (frobenius k 2 1)) :
      classFunctionInner (J.toEquiv χ).1 (T.induction K fun _ => 1) =
        ((J.sign : ℤ) : K) * classFunctionInner (fun _ => 1) (T.induction K fun _ => 1) := by
    refine (J.multiplicity _ _ _ (isDual_one hD T) χ).trans (congrArg (_ * ·) ?_)
    rw [hχ]
    exact (congrArg (classFunctionInner _)
      (centralizerInduction_of_eq_top (frobenius k 2 1) 1 centralizer_one K T)).trans
        (classFunctionInner_comp _ (fun _ => 1) _)
  have h1 := ((induction_one K (splitTorus k 2 1)).resolve_right fun h => by
    simp [card_splitTorus] at h).2
  have h2 := ((induction_one K (nonsplitTorus k)).resolve_left fun h => by
    simp [card_nonsplitTorus] at h).2
  have h3 := congrArg₂ (· + ·) (key (splitTorus k 2 1)) (key (nonsplitTorus k))
  have h4 (g : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) :
      (valuesByOrder 3 1 0 g + valuesByOrder (-1) 1 2 g : K) = 2 := by
    simp only [valuesByOrder]
    split_ifs <;> norm_num
  simp only [h1, h2, classFunctionInner, ← mul_add, ← Finset.sum_add_distrib, h4,
    ← Finset.sum_mul, ← mul_assoc] at h3
  have h5 := irreducibleConstituents_linear (K := K)
    (1 : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _) →* Kˣ)
  simp only [MonoidHom.one_apply, Units.val_one] at h5
  refine h5.subset ⟨?_, fun h => ?_⟩
  · obtain ⟨T, θ, T', t, -, -, h, -⟩ := (J.toEquiv χ).2
    exact h
  · simp only [classFunctionInner, mul_one] at h
    rw [h, zero_mul] at h3
    rcases Int.units_eq_one_or J.sign with h6 | h6 <;> simp [h6] at h3

omit hD

section OrderThree

variable {s : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)} (hs : orderOf s = 3)

include hs

/-- The centraliser of an element of order three is the nonsplit torus. -/
theorem centralizer_eq_torus :
    Subgroup.centralizer {(s : Points k (HopfPoint.GLTwo k) k)} = (nonsplitTorus k).torus := by
  obtain ⟨g, rfl⟩ := (GLTwoBlock.fixedEquiv k).surjective s
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), g ^ 3 = 1 → g ≠ 1 →
      g = GLTwoBlock.companion ∨ g = GLTwoBlock.companion ^ 2 := by
    decide
  rw [MulEquiv.orderOf_eq] at hs
  ext a
  rw [Subgroup.mem_centralizer_singleton_iff, mem_nonsplitTorus_iff]
  rcases hg g (hs ▸ pow_orderOf_eq_one g) (fun h => by simp [h] at hs) with rfl | rfl
  · rfl
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : GLTwoBlock.companion = (GLTwoBlock.companion ^ 2) ^ 2 := by decide
      rw [h1, map_pow]
      exact (show Commute a (GLTwoBlock.point k (GLTwoBlock.companion ^ 2)) from h).pow_right 2
    · have h1 := (show Commute a (GLTwoBlock.point k GLTwoBlock.companion) from h).pow_right 2
      rw [← map_pow] at h1
      exact h1

variable (K) in
theorem centralizerUnipotentCharacters_eq
    [Finite (((pointsEnd (frobenius k 2 1) k).centralizerRestrict s).eqLocus (MonoidHom.id _))] :
    centralizerUnipotentCharacters (frobenius k 2 1) s K = {fun _ => 1} := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine centralizerUnipotentCharacters_of_comm (frobenius k 2 1) s ?_ K (nonsplitTorus k) ?_
  · rw [centralizer_eq_torus hs]
    exact (nonsplitTorus k).comm
  · rw [← centralizer_eq_torus hs]
    exact Subgroup.mem_centralizer_singleton_iff.2 rfl

end OrderThree

omit [IsAlgClosed k] in
/-- The sign character is the only constituent of its negative. -/
theorem irreducibleConstituents_neg_sign : irreducibleConstituents
    (valuesByOrder (-1) 1 (-1) : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _) → K) =
      {valuesByOrder 1 (-1) 1} := by
  have h := irreducibleConstituents_character (signRepresentation (GLTwoBlock.fixedEquiv k) K)
  rw [character_signRepresentation] at h
  rw [← h]
  have h1 : (valuesByOrder (-1) 1 (-1) : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _) →
      K) = -valuesByOrder 1 (-1) 1 := by
    funext g
    simp only [valuesByOrder, Pi.neg_apply]
    split_ifs <;> simp
  ext χ
  simp [irreducibleConstituents, h1, classFunctionInner]

/-- A character that corresponds to an element other than `1` induces the negative of the sign
character. -/
theorem induction_of_ne_one {T T' : FrobeniusTorus (frobenius k 2 1)} {θ : T.fixed →* Kˣ}
    {s : Points k (HopfPoint.GLTwo k) k} (h : D.IsDual T θ T' s) (hs : s ≠ 1) :
    (T.induction K fun g => θ g) = valuesByOrder (-1) 1 (-1) := by
  refine (induction_character T fun hθ => hs ?_).2
  subst hθ
  obtain ⟨P, -, hT, -, hP⟩ := h
  exact TorusDuality.eq_one_of_isDualAt_one hT hP

section OrderThree

variable {s : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)} (hs : orderOf s = 3)

include hD hs

/-- An element of order three is in duality with a character of the nonsplit torus. -/
theorem exists_isDual : ∃ θ, D.IsDual (nonsplitTorus k) θ (nonsplitTorus k) s := by
  obtain ⟨P, hP, hT, hT'⟩ := exists_isConj le_rfl (nonsplitTorus k)
  have h : (s : Points k (HopfPoint.GLTwo k) k) ∈ Set.range P.point' := by
    rw [hT', ← centralizer_eq_torus hs]
    exact Subgroup.mem_centralizer_singleton_iff.2 rfl
  obtain ⟨θ, hθ⟩ := TorusDuality.exists_isDualAt_of_pointsEnd_eq D hT h s.2
  exact ⟨θ, P, hD ▸ hP, hT, hT', hθ⟩

/-- The series of an element of order three consists of the sign character. -/
theorem lusztigSeries_of_orderOf_eq_three :
    D.lusztigSeries (ConjClasses.mk s) = {valuesByOrder 1 (-1) 1} := by
  have hs1 (t : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) (ht : IsConj t s) :
      (t : Points k (HopfPoint.GLTwo k) k) ≠ 1 := fun h => by
    obtain rfl : t = 1 := Subtype.ext h
    rw [isConj_one_right.1 ht] at hs
    simp at hs
  ext χ
  constructor
  · rintro ⟨T, θ, T', t, h, ht, hχ⟩
    rwa [induction_of_ne_one h (hs1 t (ConjClasses.mk_eq_mk_iff_isConj.1 ht)),
      irreducibleConstituents_neg_sign] at hχ
  · intro hχ
    obtain ⟨θ, hθ⟩ := exists_isDual hD hs
    refine ⟨_, θ, _, s, hθ, rfl, ?_⟩
    rwa [induction_of_ne_one hθ (hs1 s (.refl s)), irreducibleConstituents_neg_sign]

/-- **The Jordan decomposition for an element of order three** maps the trivial character of the
nonsplit torus to the sign character, with the sign `-1`. -/
theorem nonempty_jordanDecomposition_of_orderOf_eq_three
    [Finite (((pointsEnd (frobenius k 2 1) k).centralizerRestrict s).eqLocus (MonoidHom.id _))] :
    Nonempty (D.JordanDecomposition s) := by
  have : Infinite k := IsAlgClosed.instInfinite
  have h1 := centralizerUnipotentCharacters_eq K hs
  have h2 := lusztigSeries_of_orderOf_eq_three hD hs
  let E := (Equiv.setCongr h1).trans ((Equiv.ofUnique ({fun _ => 1} : Set _)
    ({valuesByOrder 1 (-1) 1} : Set _)).trans (Equiv.setCongr h2.symm))
  refine ⟨E, -1, fun T θ T' h χ => ?_⟩
  let _ := Fintype.ofFinite ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))
  let _ := Fintype.ofFinite
    (((pointsEnd (frobenius k 2 1) k).centralizerRestrict s).eqLocus (MonoidHom.id _))
  have hχ : χ.1 = fun _ => 1 := h1.subset χ.2
  have hE : (E χ).1 = valuesByOrder 1 (-1) 1 := h2.subset (E χ).2
  have hs1 : (s : Points k (HopfPoint.GLTwo k) k) ≠ 1 := fun h => by
    obtain rfl : s = 1 := Subtype.ext h
    simp at hs
  have hT' : (s : Points k (HopfPoint.GLTwo k) k) ∈ T'.torus := by
    obtain ⟨P, -, -, hT', x, v, -, -, hv⟩ := h
    exact hT'.subset ⟨_, hv.symm⟩
  have hc := centralizerInduction_of_comm (frobenius k 2 1) s (by
    rw [centralizer_eq_torus hs]
    exact (nonsplitTorus k).comm) K T' hT'
  rw [hχ, hE, induction_of_ne_one h hs1]
  refine Eq.trans ?_ (congrArg (fun ψ => _ * classFunctionInner _ ψ) hc).symm
  have e1 (g : (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) :
      (valuesByOrder 1 (-1) 1 g * valuesByOrder (-1) 1 (-1) g⁻¹ : K) = -1 := by
    rw [valuesByOrder_inv, valuesByOrder, valuesByOrder]
    split_ifs <;> simp
  simp only [classFunctionInner, e1]
  simp

end OrderThree

end GLTwoFrobenius

end ComplementaryLemmas
