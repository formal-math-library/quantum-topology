/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Comparisons
import Canon.Lemmas.CircleCore.ProductComparison
import Canon.Lemmas.CircleCore.Uniqueness.PlanarStates

/-!
# Products of states in two braided categories

Two braided categories of states of the same theory have products of the same pairs of states. On a
pair of large discs these products are natural in both categories at once, and products of states on
smaller discs are among them.

## Main definitions and results

* `AdditionalLemmas.CircleCore.DiscFamily.IsProduct`: the products on a pair of discs.
* `AdditionalLemmas.CircleCore.DiscFamily.isNaturalRelation_isProduct`
* `AdditionalLemmas.CircleCore.DiscFamily.exists_isProduct`
-/

open CategoryTheory MonoidalCategory HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore.DiscFamily

open Discs

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R} {k : ℕ}
  {F : DiscFamily 2} {a : ℝ} {Z : (Fin 2 → Fin 2) → SurfaceFamily 0}

theorem IsOrdered.of_isInside {D D' E E' : Finset ((ℝ × ℝ) × ℝ × ℝ)} (h : IsInside D E)
    (h' : IsInside D' E') (ho : IsOrdered (E : Set ((ℝ × ℝ) × ℝ × ℝ)) E') :
    IsOrdered (D : Set ((ℝ × ℝ) × ℝ × ℝ)) D' :=
  ho.imp (isAbove_of_isInside h h') (isLeftOf_of_isInside h h')

/-- A state in two colours is a pair of states. -/
theorem isPair {hZ : ∀ γ, IsOver (Z γ) (F.fold γ) a}
    (ho : IsOrdered (F.discs 0 : Set ((ℝ × ℝ) × ℝ × ℝ)) (F.discs 1)) (s : (surfaces hZ).State f k) :
    IsPair ⟨F.circles a, s.low⟩ (continuation s (Pi.single 0 1)) (continuation s (Pi.single 1 1))
      (continuation s 1) := by
  have h {γ γ' : Fin 2 → Fin 2} (h : γ = γ') : (continuation s γ).chain.face 1 =
      Filled.fold γ' ⟨F.circles a, s.low⟩ := by
    rw [← h]
    exact continuation_face s γ
  refine ⟨h (by decide), h (by decide), h (by decide), ?_⟩
  change IsOrdered (Z _).discs (Z _).discs
  rwa [(hZ _).discs_single, (hZ _).discs_single]

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type*} [Category* B'] [MonoidalCategory B'] [BraidedCategory B'] (C : Comparisons f B)
  (C' : Comparisons f B') (hZ : ∀ γ, IsOver (Z γ) (F.fold γ) a)
  (ho : IsOrdered (F.discs 0 : Set ((ℝ × ℝ) × ℝ × ℝ)) (F.discs 1))

/-- Products of the same two states on the discs of `F`, in two categories. -/
inductive IsProduct : ∀ {s₁ s₂ s : hoCat (Fill f circle)},
    (C.value.obj s₁ ⊗ C.value.obj s₂ ≅ C.value.obj s) →
      (C'.value.obj s₁ ⊗ C'.value.obj s₂ ≅ C'.value.obj s) → Prop
  | mk (s : (surfaces hZ).State f 0) :
    IsProduct (C.products.product (isPair ho s)) (C'.products.product (isPair ho s))

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)

include h₀ hR hR' in
/-- **Products are natural**, in two categories at once. -/
theorem isNaturalRelation_isProduct (hA : (surfaces hZ).IsAnnular) :
    IsNaturalRelation C.value C'.value (IsProduct C C' hZ ho) := by
  intro _ _ _ _ _ _ _ _ _ _ h h' φ ψ
  cases h with | mk s
  cases h' with | mk s'
  obtain ⟨e, rfl, rfl, he⟩ := ColouredSurfaces.exists_edge h₀ hR hR' hA (s := s) (s' := s') fun
    | 0 => φ
    | 1 => ψ
  obtain rfl : (e.value (Pi.single 0 1)).hom = φ := eq_of_heq (he 0)
  obtain rfl : (e.value (Pi.single 1 1)).hom = ψ := eq_of_heq (he 1)
  exact ⟨(e.value 1).hom, C.products.natural (isPair ho e), C'.products.natural (isPair ho e)⟩

/-- Products do not change when the surfaces move and a lower part of them is counted with the
states. -/
theorem product_eq {v v' w : Filled f 2 0 0} {U : Filled f 2 1 0}
    {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ c₁' c₁'' : Continuation f r₁}
    {c₂ c₂' c₂'' : Continuation f r₂} {c c' c'' : Continuation f r} (h : IsPair w c₁ c₂ c)
    (h' : IsPair v c₁' c₂' c') (h'' : IsPair v' c₁'' c₂'' c'') (hw : w = v) (hv : U.face 1 = v)
    (hv' : U.face 0 = v') (i₁ : IsIsotopic c₁ c₁') (i₂ : IsIsotopic c₂ c₂') (i : IsIsotopic c c')
    (j₁ : IsRaised (U.fold (Pi.single 0 1)) c₁' c₁'')
    (j₂ : IsRaised (U.fold (Pi.single 1 1)) c₂' c₂'') (j : IsRaised (U.fold 1) c' c'') :
    C.products.product h = C.products.product h'' := by
  subst hw hv hv'
  have e₁ : (Pi.single 0 1 : Fin 2 → Fin 2) = ![1, 0] := by decide
  have e₂ : (Pi.single 1 1 : Fin 2 → Fin 2) = ![0, 1] := by decide
  have e : (1 : Fin 2 → Fin 2) = ![1, 1] := by decide
  exact (C.products.isotopy h h' i₁ i₂ i).trans
    (C.products.raise h' h'' (e₁ ▸ j₁) (e₂ ▸ j₂) (e ▸ j))

include h₀ hR hR' in
/-- **Products of states on small discs** are products of states on larger ones. -/
theorem exists_isProduct {m : ℕ} {F' : DiscFamily m} {a' : ℝ}
    {Z' : (Fin m → Fin 2) → SurfaceFamily 0} {hZ' : ∀ γ, IsOver (Z' γ) (F'.fold γ) a'}
    (s : (surfaces hZ').State f 0) {v : Filled f 2 0 0} {σ : Fin m → Fin 3}
    (hv : v = Filled.fold σ ⟨F'.circles a', s.low⟩)
    (hF : ∀ β, IsInside ((F'.fold σ).discs β) (F.discs β)) (ha : a' + 7 / 4 ≤ a)
    {γ₁ γ₂ γ : Fin m → Fin 2} (h₁ : after σ (Pi.single 0 1) = γ₁)
    (h₂ : after σ (Pi.single 1 1) = γ₂) (h : after σ 1 = γ) :
    ∃ hp : IsPair v (continuation s γ₁) (continuation s γ₂) (continuation s γ),
      IsProduct C C' hZ ho (C.products.product hp) (C'.products.product hp) := by
  have ho' := ho.of_isInside (hF 0) (hF 1)
  have hp : IsPair v (continuation s γ₁) (continuation s γ₂) (continuation s γ) :=
    isPair_fold s hv h₁ h₂ h (by rwa [(hZ' γ₁).discs_after h₁, (hZ' γ₂).discs_after h₂])
  subst h₁ h₂ h
  refine ⟨hp, ?_⟩
  obtain ⟨Z'', hZ'', H⟩ := exists_isRaised (f := f) h₀ hR hR' hF ha hZ
  obtain ⟨part, p₁, p₀, i⟩ := exists_isIsotopic h₀ hR hZ'' (foldState s σ)
  obtain ⟨U, low, part', q₁, q₀, hU, hU', j⟩ := H ⟨_, part, _, p₁, p₀⟩
  have hw : v = ⟨(F'.fold σ).circles a', (foldState s σ).low⟩ :=
    hv.trans (filled_ext (F'.fold_circles σ) rfl)
  have e := product_eq C hp (isPair ho' ⟨_, part, _, p₁, p₀⟩)
    (isPair ho ⟨low, part', _, q₁, q₀⟩) hw hU hU' (i _) (i _) (i _) (j _) (j _) (j _)
  have e' := product_eq C' hp (isPair ho' ⟨_, part, _, p₁, p₀⟩)
    (isPair ho ⟨low, part', _, q₁, q₀⟩) hw hU hU' (i _) (i _) (i _) (j _) (j _) (j _)
  rw [e, e']
  exact .mk _

end AdditionalLemmas.CircleCore.DiscFamily

end
