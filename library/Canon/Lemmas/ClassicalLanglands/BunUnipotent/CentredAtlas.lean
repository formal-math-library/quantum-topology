import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TriangularAtlas

/-!
# Centred atlases of the double cosets of the unipotent radical

The atlases given by triangular maps to the unipotent radical have the unit at the origin, and no
other point in the double coset of the unit: the parameters of smallest degree are independent
modulo the points on the charts.

## Main definition

* `BunUnipotent.Cospan.IsCentredAtlas`

## Main results

* `HopfAlgebra.BorelTorus.eq_zero_of_carries_one`: points in the double coset of the unit.
* `HopfAlgebra.BorelTorus.exists_isCentredAtlas_of_triangular`
-/

noncomputable section

universe u v

open CategoryTheory TensorProduct PositiveGradedBialgebra BunUnipotent

namespace BunUnipotent.Cospan

/-- An atlas whose value at the origin is the unit, with no other value in the double coset of the
unit. -/
structure IsCentredAtlas {k : Type u} [Field k] (d : Cospan k) {ι : Type*}
    (s : ∀ A : CommAlgCat.{u} k, (ι → A) → d.M.obj A) (N : ℕ) : Prop extends d.IsAtlas s N where
  map_zero : ∀ A, s A 0 = 1
  eq_zero : ∀ {A : CommAlgCat.{u} k} {x : ι → A} {q : d.L.obj A × d.R.obj A},
    d.Carries (s A x) 1 q → x = 0

end BunUnipotent.Cospan

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X]
  (P : BorelTorus k H X) [P.radical.IsHopfIdeal k] {deg : X →+ ℤ} {I : Type v} [DecidableEq I]
  (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : Multiplicative X →* R)
  {A : CommAlgCat.{u} k}

include hA in
/-- **A triangular point in the double coset of the unit** has parameters zero. -/
theorem eq_zero_of_carries_one {r : ℕ} (g : Fin r → I) (e : Fin r → R)
    (hind : ∀ i, LinearIndependent k fun j : {j // g j = i} ↦
      (LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j))
    {s : Points k (H ⧸ P.radical) (R ⊗[k] A)} {x : Fin r → A}
    (hs : ∀ i, (∀ j, deg (G.degree (g j)) < deg (G.degree i) → x j = 0) →
      G.coord s i = ∑ j with g j = i, e j ⊗ₜ x j)
    {n₀ : Points k (H ⧸ P.radical) ((chartFunctor R₀).obj A)}
    {n₁ : Points k (H ⧸ P.radical) ((chartFunctor R₁).obj A)}
    (hn : (P.radicalCospan a₀ a₁ t).Carries s 1 (n₀, n₁)) : x = 0 := by
  suffices h : ∀ m : ℕ, ∀ j, deg (G.degree (g j)) < m → x j = 0 from
    funext fun j ↦ h ((deg (G.degree (g j))).toNat + 1) j (by omega)
  intro m
  induction m with
  | zero => exact fun j hj ↦ absurd (G.deg_degree_pos hA (g j)) (by simpa using hj.le)
  | succ m ih =>
    intro j hj
    by_cases hm : deg (G.degree (g j)) < m
    · exact ih j hm
    have hm' : deg (G.degree (g j)) = m := by push_cast at hj; omega
    have hmem : s ∈ G.level hA (m : ℤ) :=
      (G.mem_level_iff hA).2 fun i hi ↦ (hs i fun j hj ↦ ih j (hj.trans hi)).trans
        (Finset.sum_eq_zero fun j hj ↦ by
          rw [ih j (by rwa [(Finset.mem_filter.1 hj).2]), tmul_zero])
    have h₁ := G.coord_mul_right hA (pointsMap k _ ((chartMap a₀).app A).hom n₀) hmem hm'.le
    rw [hs _ fun j' hj' ↦ ih j' (hm' ▸ hj')] at h₁
    have h₂ : pointsMap k (H ⧸ P.radical) ((chartMap a₀).app A).hom n₀ * s =
        (CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter t A)
          (pointsMap k (H ⧸ P.radical) ((chartMap a₁).app A).hom n₁) := hn.trans (one_mul _)
    rw [h₂, CharacterAction.act_eq_scale _ G hA, G.coord_scale, G.coord_pointsMap,
      G.coord_pointsMap] at h₁
    let W := LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree (g j)))))
    let j₀ : {j' // g j' = g j} := ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (Finsupp.lapply j₀ ∘ₗ (hind (g j)).repr).exists_extend
    have hc' (j' : {j' // g j' = g j}) : c (W.mkQ (e j')) = if j' = j₀ then 1 else 0 := by
      refine (DFunLike.congr_fun hc ⟨_, Submodule.subset_span ⟨j', rfl⟩⟩).trans ?_
      rw [LinearMap.comp_apply, (hind (g j)).repr_eq_single j' _ rfl, Finsupp.lapply_apply,
        Finsupp.single_apply]
    let φ : R ⊗[k] A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ (c ∘ₗ W.mkQ).rTensor A
    have hφ (y : R) (hy : y ∈ W) (a : A) : φ (y ⊗ₜ a) = 0 := by
      simp [φ, (Submodule.Quotient.mk_eq_zero W).2 hy]
    have h₃ (u : R₀ ⊗[k] A) : φ ((chartMap a₀).app A u) = 0 := by
      induction u with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
      | tmul y a => exact hφ _ ⟨(y, 0), by simp [lineDifference]⟩ a
    have h₄ (u : R₁ ⊗[k] A) : φ (chartCharacter t A (Multiplicative.ofAdd (G.degree (g j))) *
        (chartMap a₁).app A u) = 0 := by
      induction u with
      | zero => simp
      | add u v hu hv => rw [map_add, mul_add, map_add, hu, hv, add_zero]
      | tmul y a =>
        refine Eq.trans ?_ (hφ (t (Multiplicative.ofAdd (G.degree (g j))) * a₁ y)
          ⟨(0, -y), by simp [lineDifference]⟩ a)
        congr 1
        simp [chartCharacter, chartMap]
    have h₅ (j' : Fin r) (hj' : j' ∈ Finset.univ.filter fun j' ↦ g j' = g j) :
        φ (e j' ⊗ₜ x j') = if j' = j then x j' else 0 := by
      refine (congrArg (· • x j') (hc' ⟨j', (Finset.mem_filter.1 hj').2⟩)).trans ?_
      simp [j₀]
    have h₆ := congrArg φ h₁
    rw [map_add, map_sum, Finset.sum_congr rfl h₅, Finset.sum_ite_eq', if_pos (by simp)] at h₆
    exact (zero_add (x j)).symm.trans ((congrArg (· + x j) (h₃ (G.coord n₀ (g j)))).symm.trans
      (h₆.symm.trans (h₄ (G.coord n₁ (g j)))))

/-- **Triangular maps to the unipotent radical are centred atlases.** -/
theorem exists_isCentredAtlas_of_triangular {I : Type u} [Fintype I] [DecidableEq I]
    (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i)))))]
    {r : ℕ} (g : Fin r → I) (e : Fin r → R)
    (hind : ∀ i, LinearIndependent k fun j : {j // g j = i} ↦
      (LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j))
    (hspan : ∀ i, Submodule.span k (Set.range fun j : {j // g j = i} ↦ (LinearMap.range
      (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j)) = ⊤)
    (s : ∀ A : CommAlgCat.{u} k, (Fin r → A) → (P.radicalCospan a₀ a₁ t).M.obj A)
    (hs : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin r → A),
      (P.radicalCospan a₀ a₁ t).M.map f (s A v) = s B fun t ↦ f (v t))
    (hs₀ : ∀ A, s A 0 = 1)
    (htri : ∀ (A : CommAlgCat.{u} k) (v v' : Fin r → A) (i : I),
      (∀ j, deg (G.degree (g j)) < deg (G.degree i) → v j = v' j) →
        G.coord (R := R ⊗[k] A) (s A v) i - G.coord (R := R ⊗[k] A) (s A v') i =
          ∑ j with g j = i, e j ⊗ₜ (v j - v' j)) :
    ∃ N, N + ∑ i, Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁
        (t (Multiplicative.ofAdd (G.degree i))))) = r + ∑ i, Module.finrank k (LinearMap.ker
          (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))) ∧
      (P.radicalCospan a₀ a₁ t).IsCentredAtlas s N := by
  obtain ⟨N, hcard, hN⟩ := P.exists_isAtlas_of_triangular G hA a₀ a₁ t g e hspan s hs htri
  refine ⟨N, hcard, hN, hs₀, fun {A x q} hq ↦ P.eq_zero_of_carries_one G hA a₀ a₁ t g e hind
    (fun i hi ↦ ?_) (n₀ := q.1) (n₁ := q.2) hq⟩
  have h := htri A x 0 i hi
  rw [hs₀] at h
  exact (sub_zero _).symm.trans ((congrArg (_ - ·) (G.coord_one hA i)).symm.trans
    (h.trans (Finset.sum_congr rfl fun j _ ↦ by rw [Pi.zero_apply, sub_zero])))

end HopfAlgebra.BorelTorus
