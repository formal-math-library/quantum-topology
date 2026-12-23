/-
The transfer of singular chains along a universal covering.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains
import Mathlib.Topology.Homotopy.Lifting

/-!
# The transfer along a universal covering

For a covering map `p : E → M` with `E` simply connected the deck maps are the continuous lifts of
`p` through `p`; they act simply transitively on each fibre.  When there are finitely many, a
singular simplex of `M` goes to the sum of its lifts.  This commutes with the boundary, and the
transfer of the image of a chain is the sum of its translates by the deck maps.

## Main results

* `Elliptisation.bijective_deckEval`: evaluation at a point is a bijection of the deck maps onto
  the fibre.
* `Elliptisation.transfer_pushChain`, `Elliptisation.IsNullAway.transfer`.
-/

noncomputable section

open Set Topology Canon

namespace Elliptisation

variable {E M : Type} [TopologicalSpace E] [TopologicalSpace M]

/-- The deck maps of `p`: the continuous maps over `p`. -/
abbrev Deck (p : C(E, M)) : Type :=
  {γ : C(E, E) // p.comp γ = p}

variable {p : C(E, M)}

/-- Evaluation of a deck map at a point of a fibre. -/
def deckEval (e : E) (γ : Deck p) : (p ⁻¹' {p e} : Set E) :=
  ⟨γ.1 e, DFunLike.congr_fun γ.2 e⟩

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- Deck maps act simply transitively on each fibre. -/
theorem bijective_deckEval (hp : IsCoveringMap p) (e : E) :
    Function.Bijective (deckEval (p := p) e) := by
  refine ⟨fun γ δ h => ?_, fun ⟨e', he'⟩ => ?_⟩
  · obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts p e (γ.1 e)
      (DFunLike.congr_fun γ.2 e)
    refine Subtype.ext ((hF γ.1 ⟨rfl, congrArg DFunLike.coe γ.2⟩).trans
      (hF δ.1 ⟨(congrArg Subtype.val h).symm, congrArg DFunLike.coe δ.2⟩).symm)
  · obtain ⟨F, ⟨hF, hpF⟩, -⟩ := hp.existsUnique_continuousMap_lifts p e e' he'
    exact ⟨⟨F, ContinuousMap.ext (congrFun hpF)⟩, Subtype.ext hF⟩

/-- A deck map is a bijection. -/
theorem bijective_deck (hp : IsCoveringMap p) (γ : Deck p) : Function.Bijective γ.1 := by
  suffices h : ∀ γ : Deck p, ∀ e, ∃ δ : Deck p, δ.1 (γ.1 e) = e ∧ ∀ x, δ.1 (γ.1 x) = x by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · obtain ⟨δ, -, hδ⟩ := h γ x
      rw [← hδ x, ← hδ y, hxy]
    · obtain ⟨δ, -, hδ⟩ := h γ x
      obtain ⟨ε, -, hε⟩ := h δ x
      exact ⟨δ.1 x, by rw [← hε (γ.1 (δ.1 x)), hδ, hε]⟩
  intro γ e
  obtain ⟨δ, hδ⟩ := (bijective_deckEval hp (γ.1 e)).2 ⟨e, (DFunLike.congr_fun γ.2 e).symm⟩
  have hδe : δ.1 (γ.1 e) = e := congrArg Subtype.val hδ
  refine ⟨δ, hδe, fun x => ?_⟩
  let δγ : Deck p := ⟨δ.1.comp γ.1, by rw [← ContinuousMap.comp_assoc, δ.2, γ.2]⟩
  have := (bijective_deckEval hp e).1 (a₁ := δγ) (a₂ := ⟨ContinuousMap.id E, p.comp_id⟩)
    (Subtype.ext hδe)
  exact DFunLike.congr_fun (congrArg Subtype.val this) x

variable (hp : IsCoveringMap p) (hsurj : Function.Surjective p) [Fintype (Deck p)] {n : ℕ}

include hp hsurj in
/-- Every simplex lifts. -/
theorem exists_lift_simplex (ρ : SingularSimplex M n) :
    ∃ l : SingularSimplex E n, p.comp l = ρ := by
  obtain ⟨e, he⟩ := hsurj (ρ (simplexVertex 0))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := hp.existsUnique_continuousMap_lifts ρ (simplexVertex 0) e he
  exact ⟨l, ContinuousMap.ext (congrFun hl)⟩

/-- The transfer: the sum of the lifts of each simplex. -/
def transfer (n : ℕ) : singularChains M n →+ singularChains E n :=
  evalChain fun ρ => ∑ γ : Deck p, SingularSimplex.toChain (γ.1.comp (exists_lift_simplex hp hsurj ρ).choose)

/-- The transfer of a simplex does not depend on the chosen lift. -/
theorem transfer_toChain_comp (l : SingularSimplex E n) :
    transfer hp hsurj n (SingularSimplex.toChain (p.comp l)) = ∑ γ : Deck p, SingularSimplex.toChain (γ.1.comp l) := by
  rw [transfer, evalChain_toChain]
  obtain ⟨l', hl', hl⟩ : ∃ l', l' = (exists_lift_simplex hp hsurj (p.comp l)).choose ∧
      p.comp l' = p.comp l :=
    ⟨_, rfl, (exists_lift_simplex hp hsurj (p.comp l)).choose_spec⟩
  rw [← hl']
  -- the two lifts differ by a deck map
  obtain ⟨δ, hδ⟩ := (bijective_deckEval hp (l (simplexVertex 0))).2
    ⟨l' (simplexVertex 0), DFunLike.congr_fun hl (simplexVertex 0)⟩
  have hlδ : l' = δ.1.comp l := by
    obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts (p.comp l) (simplexVertex 0)
      (l' (simplexVertex 0)) (DFunLike.congr_fun hl (simplexVertex 0))
    refine (hF l' ⟨rfl, congrArg DFunLike.coe hl⟩).trans (hF _ ⟨?_, ?_⟩).symm
    · exact congrArg Subtype.val hδ
    · exact congrArg DFunLike.coe (show p.comp (δ.1.comp l) = p.comp l by
        rw [← ContinuousMap.comp_assoc, δ.2])
  let R : Deck p → Deck p := fun γ => ⟨γ.1.comp δ.1, by
    rw [← ContinuousMap.comp_assoc, γ.2, δ.2]⟩
  have hR : Function.Bijective R := Finite.injective_iff_bijective.1 fun γ γ' h =>
    Subtype.ext (ContinuousMap.ext fun x => by
      obtain ⟨y, rfl⟩ := (bijective_deck hp δ).2 x
      exact DFunLike.congr_fun (congrArg Subtype.val h) y)
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_)
    (hR.sum_comp fun γ => SingularSimplex.toChain (γ.1.comp l))
  rw [hlδ, ← ContinuousMap.comp_assoc]

/-- The transfer of the image of a chain is the sum of its translates. -/
theorem transfer_pushChain (c : singularChains E n) :
    transfer hp hsurj n (pushChain p n c) = ∑ γ : Deck p, pushChain γ.1 n c := by
  rw [← AddMonoidHom.finsetSum_apply]
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (transfer hp hsurj n).comp (pushChain p n))
    (g := ∑ γ : Deck p, pushChain γ.1 n) fun σ => ?_) c
  rw [AddMonoidHom.comp_apply, pushChain_toChain, transfer_toChain_comp,
    AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun γ _ => (pushChain_toChain _ _).symm

/-- The transfer commutes with the boundary. -/
theorem singularBoundary_transfer (c : singularChains M (n + 1)) :
    singularBoundary E n (transfer hp hsurj (n + 1) c) =
      transfer hp hsurj n (singularBoundary M n c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary E n).comp (transfer hp hsurj (n + 1)))
    (g := (transfer hp hsurj n).comp (singularBoundary M n)) fun ρ => ?_) c
  obtain ⟨l, rfl⟩ := exists_lift_simplex hp hsurj ρ
  simp only [AddMonoidHom.comp_apply, transfer_toChain_comp, map_sum, singularBoundary_toChain,
    map_zsmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show SingularSimplex.face (p.comp l) i = p.comp (SingularSimplex.face l i) from rfl, transfer_toChain_comp]
  have key : ∀ {A : Type} [AddCommGroup A] (k : ℤ) (f : Deck p → A),
      k • ∑ γ, f γ = ∑ γ, k • f γ := fun k f => Finset.smul_sum
  exact (key _ _).symm

/-- The transfer carries chains null away from a point to chains null away from its fibre. -/
theorem isNullAway_transfer {y : M} {c : singularChains M n} (h : IsNullAway {y} c) :
    IsNullAway (p ⁻¹' {y}) (transfer hp hsurj n c) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨transfer hp hsurj (n + 1) a, ?_⟩
  rw [singularBoundary_transfer, ← map_sub]
  refine map_mem_of_mem_chainsOf _ (fun ρ hρ => ?_) ha
  obtain ⟨l, rfl⟩ := exists_lift_simplex hp hsurj ρ
  rw [transfer_toChain_comp]
  refine sum_mem fun γ _ => toChain_mem_chainsOf ?_
  rintro _ ⟨t, rfl⟩ ht
  exact hρ ⟨t, rfl⟩ ((DFunLike.congr_fun γ.2 (l t)).symm.trans ht)

end Elliptisation

end
