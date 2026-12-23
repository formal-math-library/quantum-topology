/-
The totals of tilde grid homology of a link are symmetric.
-/
import Canon.Grid.Homology
import Canon.Grid.Link
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.HalfTurnGrading
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MinusHatInvariant
import Canon.Lemmas.Grid.SymmetryHomology
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.ZMod

/-!
# The symmetry of tilde grid homology of a link

For a grid diagram `G` of a link, with `n_i` columns on the component `i`, the total over the
Maslov gradings of the tilde grid homology at the Alexander multi-grading `s` equals the one at
`-s - (n_1 - 1, …, n_l - 1)`.  Exchanging the decorations carries the one grading to the other and
keeps the differential; followed by the transposition it is the half turn, whose hat homology is
that of `G` by invariance, and so its tilde homology is too.

## Main results

* `FloerAnalysis.Link.tildeTotal`: the totals.
* `FloerAnalysis.Link.nonempty_gridHomology_univ_halfTurn`: the tilde homology of the half turn.
* `FloerAnalysis.Link.tildeTotal_neg`: the symmetry.
-/

noncomputable section

open scoped Manifold

namespace FloerAnalysis.Link

open _root_.Grid _root_.Grid.Diagram

variable {n l : ℕ}

/-- The total over the Maslov gradings of the tilde grid homology at an Alexander multi-grading
indexed by the numbers of the components. -/
def tildeTotal (G : Diagram n) (e : G.Component ≃ Fin l) (s : Fin l → ℚ) : ℕ :=
  ∑ᶠ d : ℤ, Module.finrank (ZMod 2)
    (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d fun c => s (e c))

/-- Isomorphisms between the factors of two products along a bijection of the indices give one of
the products. -/
private theorem nonempty_pi_linearEquiv_of_equiv {R : Type} [CommRing R] {ι ι' : Type}
    (φ : ι → ModuleCat.{0} R) (ψ : ι' → ModuleCat.{0} R) (τ : ι ≃ ι')
    (h : ∀ i, Nonempty (φ i ≃ₗ[R] ψ (τ i))) : Nonempty ((∀ i, φ i) ≃ₗ[R] ∀ j, ψ j) :=
  ⟨(LinearEquiv.piCongrRight fun i => (h i).some).trans
    (LinearEquiv.piCongrLeft R (fun j => ψ j) τ)⟩

/-- Diagrams with the same hat homology at every bidegree have the same tilde homology, when a
bijection of the columns carries the chosen column of every component to the chosen ones and
respects the numbering of the components. -/
theorem nonempty_gridHomology_univ_of_hat (G G' : Diagram n) (e : G.Component ≃ Fin l)
    (e' : G'.Component ≃ Fin l) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, e' (G'.comp (σ i)) = e (G.comp i))
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) (u' : G'.Component → Fin n)
    (hu' : ∀ c, G'.comp (u' c) = c)
    (himage : Finset.univ.image u' = (Finset.univ.image u).map σ.toEmbedding)
    (hhat : ∀ (d : ℤ) (s : Fin l → ℚ), Nonempty
      (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d (fun c => s (e c)) ≃ₗ[ZMod 2]
        G'.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u') d fun c => s (e' c)))
    (d : ℤ) (s : Fin l → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d (fun c => s (e c)) ≃ₗ[ZMod 2]
      G'.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d fun c => s (e' c)) := by
  classical
  obtain ⟨F⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets (k := ZMod 2) u hu d fun c => s (e c)
  obtain ⟨F'⟩ := G'.nonempty_gridHomology_univ_equiv_pi_subsets (k := ZMod 2) u' hu' d
    fun c => s (e' c)
  let τ : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ} ≃
      {T : Finset (Fin n) // T ⊆ (Finset.univ.image u')ᶜ} :=
    σ.finsetCongr.subtypeEquiv fun T => by
      rw [himage, Equiv.finsetCongr_apply, Finset.subset_compl_iff_disjoint_right,
        Finset.subset_compl_iff_disjoint_right, Finset.disjoint_map]
  have hlevel : ∀ T : Finset (Fin n), ((fun c => s (e c)) + ∑ i ∈ T, Pi.single (G.comp i) (1 : ℚ) :
      G.Component → ℚ) = fun c => (s + ∑ i ∈ T, Pi.single (e (G.comp i)) (1 : ℚ) : Fin l → ℚ) (e c) :=
    fun T => funext fun c => by simp [Finset.sum_apply, Pi.single_apply, e.injective.eq_iff]
  have hlevel' : ∀ T : Finset (Fin n), ((fun c => s (e' c)) +
      ∑ i ∈ T.map σ.toEmbedding, Pi.single (G'.comp i) (1 : ℚ) : G'.Component → ℚ) =
        fun c => (s + ∑ i ∈ T, Pi.single (e (G.comp i)) (1 : ℚ) : Fin l → ℚ) (e' c) :=
    fun T => funext fun c => by simp [Finset.sum_apply, Pi.single_apply, ← hσ, e'.injective.eq_iff]
  have step : ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ},
      Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + T.1.card)
          ((fun c => s (e c)) + ∑ i ∈ T.1, Pi.single (G.comp i) 1) ≃ₗ[ZMod 2]
        G'.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u') (d + (τ T).1.card)
          ((fun c => s (e' c)) + ∑ i ∈ (τ T).1, Pi.single (G'.comp i) 1)) := fun T => by
    rw [show (τ T).1 = T.1.map σ.toEmbedding from rfl, hlevel, hlevel', Finset.card_map]
    exact hhat _ _
  obtain ⟨P⟩ := nonempty_pi_linearEquiv_of_equiv (R := ZMod 2)
    (φ := fun T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ} =>
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + T.1.card)
        ((fun c => s (e c)) + ∑ i ∈ T.1, Pi.single (G.comp i) 1))
    (ψ := fun T' : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u')ᶜ} =>
      G'.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u') (d + T'.1.card)
        ((fun c => s (e' c)) + ∑ i ∈ T'.1, Pi.single (G'.comp i) 1)) τ fun T => by convert step T using 3
  exact ⟨F.trans (P.trans F'.symm)⟩

/-- **The half turn keeps tilde grid homology.** -/
theorem nonempty_gridHomology_univ_halfTurn (G : Diagram n) {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hG : G.PresentsAt start K) (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (d : ℤ) (s : Fin l → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d (fun c => s (e c)) ≃ₗ[ZMod 2]
      G.halfTurn.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d
        (fun c => s ((G.halfTurnComponent.symm.trans e) c))) := by
  classical
  set e' := G.halfTurnComponent.symm.trans e with he'def
  have hcomp : ∀ c, e' (G.halfTurn.comp (G.O c)) = e (G.comp c) := fun c => by
    simp [he'def, ← G.halfTurnComponent_comp c]
  have he' : ∀ i, e' (G.halfTurn.comp (G.O (start i))) = i := fun i => by rw [hcomp, he]
  have h2 : (2 : ZMod 2) = 0 := by decide
  obtain ⟨-, hhat⟩ := (isMoveInvariant_minusHatEquiv (ZMod 2)).of_lMoveEquiv
    (lMoveEquiv_of_presentsAt K G G.halfTurn start (fun i => G.O (start i)) hG hG.halfTurn
      (fun c => e (G.comp c)) (fun c => e' (G.halfTurn.comp c))
      (fun c => by rw [G.comp_next]) he (fun c => by rw [G.halfTurn.comp_next]) he')
    e (fun _ => rfl) e' (fun _ => rfl) start he (fun i => G.O (start i)) he'
    (isSignFunction_of_two_eq_zero h2 fun _ => 1) (isSignFunction_of_two_eq_zero h2 fun _ => 1)
  have himage : Finset.univ.image (start ∘ e) = Finset.univ.image start := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have himage' : Finset.univ.image ((G.O ∘ start) ∘ e') = Finset.univ.image (G.O ∘ start) := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  refine nonempty_gridHomology_univ_of_hat G G.halfTurn e e' G.O hcomp (start ∘ e)
    (fun c => e.injective (he (e c))) ((G.O ∘ start) ∘ e') (fun c => e'.injective (he' (e' c)))
    ?_ (fun d s => ?_) d s
  · rw [himage, himage', Finset.map_eq_image, Finset.image_image, Equiv.coe_toEmbedding]
  · rw [himage, himage']
    obtain ⟨g⟩ := hhat d s
    exact ⟨g.toLinearEquiv fun c x => (g.toAddMonoidHom.toZModLinearMap 2).map_smul c x⟩

/-- **Exchanging the decorations** keeps tilde grid homology, the degrees changed: the Alexander
multi-grading `s` becomes `-s - (n_c - 1)_c`, and the Maslov grading moves by a constant. -/
theorem exists_gridHomology_univ_exchange (G E : Diagram n) (hO : E.O = G.X) (hX : E.X = G.O)
    {s : G.Component → ℚ} {s' : E.Component → ℚ}
    (hs : ∀ i, s' (E.comp i) = -s (G.comp i) - ((G.numO (G.comp i) : ℚ) - 1)) :
    ∃ a : ℤ, ∀ d : ℤ, Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
      E.gridHomology (ZMod 2) (fun _ => 1) Finset.univ (d + a) s') := by
  classical
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hA : ∀ x, E.alexander x = s' ↔ G.alexander x = s := fun x => by
    constructor <;> intro h <;> funext c
    · obtain ⟨i, rfl⟩ := G.comp_surjective c
      have h1 := congrFun h (E.comp i)
      rw [alexander_of_exchange G E hO hX x i, hs] at h1
      linarith
    · obtain ⟨i, rfl⟩ := E.comp_surjective c
      rw [alexander_of_exchange G E hO hX x i, hs, h]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ∀ x, G.alexander x = s → E.maslov x = G.maslov x + a := by
    by_cases h : ∃ x, G.alexander x = s
    · obtain ⟨x₀, h₀⟩ := h
      refine ⟨E.maslov x₀ - G.maslov x₀, fun x hx => ?_⟩
      have h1 := maslov_sub_maslov_of_exchange G E hO x
      have h3 := maslov_sub_maslov_of_exchange G E hO x₀
      rw [hx] at h1
      rw [h₀] at h3
      have h4 := Int.cast_injective (α := ℚ) (h1.trans h3.symm)
      omega
    · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
  refine ⟨a, fun d => ?_⟩
  have hpiece : ∀ d : ℤ, G.gradedPiece (ZMod 2) Finset.univ d s =
      E.gradedPiece (ZMod 2) Finset.univ (d + a) s' := by
    intro d
    refine congrArg (Finsupp.supported (ZMod 2) (ZMod 2)) (Set.ext fun g => ?_)
    obtain ⟨x, m⟩ := g
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left]
    refine and_congr_right fun hm => ?_
    obtain rfl : m = 0 := funext hm
    simp only [generatorDegree, Prod.mk.injEq, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
      mul_zero, sub_zero]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨ha x h, (hA x).2 h⟩
    · rintro ⟨h1, h⟩
      have h3 := ha x ((hA x).1 h)
      exact ⟨by omega, (hA x).1 h⟩
  have hd : G.gridBoundary (ZMod 2) (fun _ => 1) Finset.univ =
      E.gridBoundary (ZMod 2) (fun _ => 1) Finset.univ := by
    rw [G.gridBoundary_eq (ZMod 2) _ _ (isSignFunction_of_two_eq_zero h2 _),
      E.gridBoundary_eq (ZMod 2) _ _ (isSignFunction_of_two_eq_zero h2 _)]
    refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun g => ?_)
    refine Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun r hr => ?_
    · simp only [hO, hX, Finset.mem_univ, forall_true_left]
      tauto
    · simp [hO, hX] at hr
      rw [show G.rectExponent r.rect = 0 from funext fun i => by simp [rectExponent, hr],
        show E.rectExponent r.rect = 0 from funext fun i => by simp [rectExponent, hO, hr]]
  rw [gridHomology, gridHomology, hd, hpiece d, hpiece (d + 1),
    show d + 1 + a = d + a + 1 by ring]
  exact ⟨LinearEquiv.refl _ _⟩

/-- **The symmetry of tilde grid homology of a link.** -/
theorem tildeTotal_neg (G : Diagram n) {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hG : G.PresentsAt start K) (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (s : Fin l → ℚ) :
    tildeTotal G e s = tildeTotal G e fun i => -s i - ((G.numO (e.symm i) : ℚ) - 1) := by
  classical
  have h2 : (2 : ZMod 2) = 0 := by decide
  set t : Fin l → ℚ := fun i => -s i - ((G.numO (e.symm i) : ℚ) - 1) with ht
  set E : Diagram n := ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩ with hE
  obtain ⟨ε, hε⟩ := exists_equiv_component_of_comp_iff (G := E) (G' := G) (σ := id)
    Function.surjective_id fun i j => (comp_eq_comp_iff_of_exchange (G := G) (G' := E) rfl rfl
      i j).symm
  obtain ⟨a, ha⟩ := exists_gridHomology_univ_exchange G E rfl rfl (s := fun c => s (e c))
    (s' := fun c => t (e (ε c))) fun i => by simp [hε, ht]
  unfold tildeTotal
  rw [← finsum_comp_equiv (Equiv.addRight a) (f := fun d => Module.finrank (ZMod 2)
    (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d fun c => t (e c)))]
  refine finsum_congr fun d => ?_
  obtain ⟨f₁⟩ := ha d
  obtain ⟨f₂⟩ := nonempty_gridHomology_univ_halfTurn G hG e he (d + a) t
  obtain ⟨T⟩ := nonempty_signAssignment n
  obtain ⟨f₃⟩ := nonempty_gridHomology_linearEquiv_of_inv (k := ZMod 2) (G := E) (G' := G.halfTurn)
    rfl rfl T T Finset.univ (d + a) (s := fun c => t (e (ε c)))
    (s' := fun c => t ((G.halfTurnComponent.symm.trans e) c)) fun i => by
      have h1 : E.O i = G.O (G.next.symm i) :=
        ((congrArg G.X (G.next.apply_symm_apply i)).symm.trans (G.X_next _))
      simp only [hε, id_eq]
      rw [h1, Equiv.trans_apply, ← G.halfTurnComponent_comp, Equiv.symm_apply_apply,
        ← G.comp_next (G.next.symm i), Equiv.apply_symm_apply]
  rw [f₁.finrank_eq, Equiv.coe_addRight, f₂.finrank_eq]
  have h3 := f₃.finrank_eq
  rw [Finset.map_univ_equiv] at h3
  rw [E.gridHomology_eq_of_two_eq_zero h2 T.sign (fun _ => 1),
    G.halfTurn.gridHomology_eq_of_two_eq_zero h2 T.sign (fun _ => 1)] at h3
  exact h3

end FloerAnalysis.Link
