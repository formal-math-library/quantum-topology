import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoCocharacter
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SplitInduction
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Steinberg

/-!
# Deligne–Lusztig induction from all stable tori over the field with two elements

Let `k` be an algebraically closed field of characteristic two, and let `ι` be an inclusion of
`SL₂(k)` in a group `G` with an endomorphism `F` that squares the matrix entries, such that `G^F` is
the group `SL₂(𝔽₂)`. This applies to `SL₂` and `GL₂`. A stable torus is conjugate to the diagonal
torus by a matrix that `F` fixes or multiplies by the Weyl element.
-/

noncomputable section

open Matrix ComplementaryLemmas.SLTwoFrobenius

namespace ComplementaryLemmas.DeligneLusztig

section Subgroups

variable {k : Type} [Field k]

/-- A conjugate of a subgroup as a conjugate of another conjugate. -/
theorem map_conj_eq {S S' : Subgroup (SpecialLinearGroup (Fin 2) k)}
    {b : SpecialLinearGroup (Fin 2) k} (hS : S' = S.map (MulAut.conj b).toMonoidHom)
    (h : SpecialLinearGroup (Fin 2) k) :
    S.map (MulAut.conj h).toMonoidHom = S'.map (MulAut.conj (h * b⁻¹)).toMonoidHom := by
  rw [hS, Subgroup.map_map]
  congr 1
  ext x : 1
  change h * x * h⁻¹ = h * b⁻¹ * (b * x * b⁻¹) * (h * b⁻¹)⁻¹
  group

theorem range_diagHom : diagHom.range = diagonalTorus k :=
  Subgroup.ext exists_diagHom_eq_iff

theorem range_upperHom : upperHom.range = upperUnipotent k :=
  Subgroup.ext fun g ↦ (exists_upperHom_eq_iff g).trans
    ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩

end Subgroups

variable {k : Type} [Field k] [CharP k 2] {G : Type*} [Group G] {F : G →* G}
  {ι : SpecialLinearGroup (Fin 2) k →* G} (hι : IsLangInclusion (squareEntries k) F ι)
  {x : SpecialLinearGroup (Fin 2) k}

include hι in
theorem isLangInclusion_conj (hx : squareEntries k x = x) :
    IsLangInclusion (squareEntries k) F (ι.comp (MulAut.conj x).toMonoidHom) :=
  (IsLangInclusion.of_equiv (MulAut.conj x) fun y ↦ by
    change x * squareEntries k y * x⁻¹ = squareEntries k (x * y * x⁻¹)
    rw [map_mul, map_mul, map_inv, hx]).comp hι

variable {L : Subgroup G}

omit [CharP k 2] in
theorem comap_comp_conj {D : Subgroup (SpecialLinearGroup (Fin 2) k)}
    (hL : L.comap ι = D.map (MulAut.conj x).toMonoidHom) :
    L.comap (ι.comp (MulAut.conj x).toMonoidHom) = D := by
  rw [← Subgroup.comap_comap, hL, Subgroup.comap_map_eq_self_of_injective]
  exact (MulAut.conj x).injective

include hι in
/-- A split torus has one fixed point. -/
theorem subsingleton_of_fixed (hx : squareEntries k x = x)
    (hL : L.comap ι = diagHom.range.map (MulAut.conj x).toMonoidHom) :
    Subsingleton (L.subgroupOf (F.eqLocus (MonoidHom.id G))) := by
  have h := subsingleton_split k
  rw [← comap_comp_conj hL] at h
  exact ((isLangInclusion_conj hι hx).fixedComapEquiv L).symm.subsingleton

variable [IsAlgClosed k] (K : Type*) [Field K] [CharZero K] [Finite (F.eqLocus (MonoidHom.id G))]

include hι in
/-- The function that is induced from the trivial character of a split torus. -/
theorem deligneLusztigInduction_of_fixed (hx : squareEntries k x = x)
    (hL : L.comap ι = diagHom.range.map (MulAut.conj x).toMonoidHom) :
    deligneLusztigInduction F ((upperHom.range.map (MulAut.conj x).toMonoidHom).map ι) L K
      (fun _ ↦ 1) = valuesByOrder 3 1 0 := by
  have h := isLangInclusion_conj hι hx
  have hL' := comap_comp_conj hL
  funext γ
  obtain ⟨g, rfl⟩ := ((fixedEquiv k).trans h.fixedEquiv).surjective γ
  rw [Subgroup.map_map, valuesByOrder_apply]
  refine (h.deligneLusztigInduction_eq _ L K _ _).trans ?_
  rw [← deligneLusztigInduction_split k K g]
  have key {N : Subgroup (SpecialLinearGroup (Fin 2) k)} (hN : N = diagHom.range) :
      deligneLusztigInduction (squareEntries k) upperHom.range N K (fun _ ↦ 1) =
        deligneLusztigInduction (squareEntries k) upperHom.range diagHom.range K fun _ ↦ 1 := by
    rw [hN]
  exact congrFun (key hL') _

variable {K} in
theorem deligneLusztigInduction_nonsplit_sum {ω : k} (hω : ω ^ 2 + ω + 1 = 0)
    {N : Subgroup (SpecialLinearGroup (Fin 2) k)} (hN : N = nonsplitTorus hω)
    [Fintype (N.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)))]
    (θ : N.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)) → K)
    (g : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    deligneLusztigInduction (squareEntries k) (nonsplitUnipotent hω) N K θ (fixedEquiv k g) =
      if g = 1 then -θ 1 else if g * g = 1 then θ 1 else (∑ l, θ l) - θ 1 := by
  subst hN
  rw [deligneLusztigInduction_nonsplit, sum_nonsplitTorus, add_sub_cancel_left]

omit hι in
/-- A conjugate of the diagonal torus by a matrix that the Frobenius endomorphism multiplies by the
Weyl element is conjugate to the nonsplit torus by a fixed matrix. -/
theorem exists_conj_nonsplit (hx : squareEntries k x = x * weyl) :
    ∃ (ω : k) (hω : ω ^ 2 + ω + 1 = 0) (y : SpecialLinearGroup (Fin 2) k),
      squareEntries k y = y ∧
        diagHom.range.map (MulAut.conj x).toMonoidHom =
          (nonsplitTorus hω).map (MulAut.conj y).toMonoidHom ∧
        upperHom.range.map (MulAut.conj x).toMonoidHom =
          (nonsplitUnipotent hω).map (MulAut.conj y).toMonoidHom := by
  obtain ⟨ω, hω⟩ : ∃ ω : k, ω ^ 2 + ω + 1 = 0 := by
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial k)
      (by rw [show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial k).degree = 2 by
        compute_degree!]; decide)
    exact ⟨ω, by simpa using hω⟩
  refine ⟨ω, hω, x * (base hω)⁻¹, ?_, ?_, ?_⟩
  · have hw : (weyl : SpecialLinearGroup (Fin 2) k) = exchange := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [weyl, exchange, CharTwo.neg_eq]
    rw [map_mul, map_inv, hx, squareEntries_base, hw]
    group
  · rw [range_diagHom]
    exact map_conj_eq rfl x
  · rw [range_upperHom]
    exact map_conj_eq rfl x

include hι in
/-- The functions that are induced from a nonsplit torus, which has three fixed points. -/
theorem deligneLusztigInduction_of_eq_mul_weyl (hx : squareEntries k x = x * weyl)
    (hL : L.comap ι = diagHom.range.map (MulAut.conj x).toMonoidHom)
    [Fintype (L.subgroupOf (F.eqLocus (MonoidHom.id G)))] :
    Fintype.card (L.subgroupOf (F.eqLocus (MonoidHom.id G))) = 3 ∧
      ∀ θ, deligneLusztigInduction F ((upperHom.range.map (MulAut.conj x).toMonoidHom).map ι) L K
        θ = valuesByOrder (-θ 1) (θ 1) ((∑ l, θ l) - θ 1) := by
  obtain ⟨ω, hω, y, hy, hD, hU⟩ := exists_conj_nonsplit hx
  have h := isLangInclusion_conj hι hy
  have hL' := comap_comp_conj (hL.trans hD)
  let _ := Fintype.ofEquiv _ (h.fixedComapEquiv L).symm
  refine ⟨?_, fun θ ↦ funext fun γ ↦ ?_⟩
  · have key {N : Subgroup (SpecialLinearGroup (Fin 2) k)} (hN : N = nonsplitTorus hω)
        [Fintype (N.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _)))] :
        Fintype.card (N.subgroupOf ((squareEntries k).eqLocus (MonoidHom.id _))) = 3 := by
      subst hN
      exact card_nonsplitTorus hω
    rw [← Fintype.card_congr (h.fixedComapEquiv L)]
    exact key hL'
  · obtain ⟨g, rfl⟩ := ((fixedEquiv k).trans h.fixedEquiv).surjective γ
    rw [hU, Subgroup.map_map, valuesByOrder_apply]
    refine (h.deligneLusztigInduction_eq _ L K _ _).trans ?_
    refine (deligneLusztigInduction_nonsplit_sum hω hL' _ g).trans ?_
    have h1 : h.fixedComapEquiv L 1 = 1 := Subtype.ext (map_one h.fixedEquiv)
    rw [Function.comp_apply, h1, ← Fintype.sum_equiv (h.fixedComapEquiv L) _ θ fun _ ↦ rfl]
    rfl

include hι in
/-- A stable torus has one or three fixed points, and its trivial character induces the sum or the
difference of the trivial and the Steinberg character. -/
theorem deligneLusztigInduction_one (hx : squareEntries k x = x ∨ squareEntries k x = x * weyl)
    (hL : L.comap ι = diagHom.range.map (MulAut.conj x).toMonoidHom) :
    Nat.card (L.subgroupOf (F.eqLocus (MonoidHom.id G))) = 1 ∧
        deligneLusztigInduction F ((upperHom.range.map (MulAut.conj x).toMonoidHom).map ι) L K
          (fun _ ↦ 1) = valuesByOrder 3 1 0 ∨
      Nat.card (L.subgroupOf (F.eqLocus (MonoidHom.id G))) = 3 ∧
        deligneLusztigInduction F ((upperHom.range.map (MulAut.conj x).toMonoidHom).map ι) L K
          (fun _ ↦ 1) = valuesByOrder (-1) 1 2 := by
  let _ := Fintype.ofFinite (L.subgroupOf (F.eqLocus (MonoidHom.id G)))
  obtain hx | hx := hx
  · have := subsingleton_of_fixed hι hx hL
    exact .inl ⟨Nat.card_unique, deligneLusztigInduction_of_fixed hι K hx hL⟩
  · obtain ⟨h3, h⟩ := deligneLusztigInduction_of_eq_mul_weyl hι K hx hL
    refine .inr ⟨Nat.card_eq_fintype_card.trans h3, (h fun _ ↦ 1).trans ?_⟩
    rw [Finset.sum_const, Finset.card_univ, h3]
    norm_num

variable {K} in
include hι in
/-- A stable torus with a nontrivial character has three fixed points, and the character induces
minus the sign character. -/
theorem deligneLusztigInduction_of_ne_one
    (hx : squareEntries k x = x ∨ squareEntries k x = x * weyl)
    (hL : L.comap ι = diagHom.range.map (MulAut.conj x).toMonoidHom)
    {θ : L.subgroupOf (F.eqLocus (MonoidHom.id G)) →* Kˣ} (hθ : θ ≠ 1) :
    Nat.card (L.subgroupOf (F.eqLocus (MonoidHom.id G))) = 3 ∧
      deligneLusztigInduction F ((upperHom.range.map (MulAut.conj x).toMonoidHom).map ι) L K
        (fun l ↦ θ l) = valuesByOrder (-1) 1 (-1) := by
  let _ := Fintype.ofFinite (L.subgroupOf (F.eqLocus (MonoidHom.id G)))
  obtain hx | hx := hx
  · have := subsingleton_of_fixed hι hx hL
    exact (hθ (MonoidHom.ext fun l ↦ by rw [Subsingleton.elim l 1, map_one, map_one])).elim
  · obtain ⟨h3, h⟩ := deligneLusztigInduction_of_eq_mul_weyl hι K hx hL
    refine ⟨(Nat.card_eq_fintype_card).trans h3, (h _).trans ?_⟩
    have h0 : ∑ l, (θ l : K) = 0 := sum_hom_units_eq_zero ((Units.coeHom K).comp θ) fun h ↦
      hθ (MonoidHom.ext fun l ↦ Units.ext (DFunLike.congr_fun h l))
    rw [h0, map_one, Units.val_one, zero_sub]

end ComplementaryLemmas.DeligneLusztig
