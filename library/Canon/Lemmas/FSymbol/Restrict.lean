/-
Restriction of a realisation of fusion rules to a set of labels closed under fusion, and the
R-symbols of a unital realisation at the unit label.
-/
import Canon.Lemmas.FSymbol.Braided

/-!
# Restriction of a realisation to labels closed under fusion

Let `R` be a realisation of fusion rules `N` on labels `S` in a linear monoidal category, and
let `φ : S' → S` be an injection whose image is closed under fusion: every `x` admissible for
`φ s`, `φ t` is of the form `φ u`.

* `FSymbol.Realization.restrict`: the objects `X (φ s)` with the basis vectors of `R` realise
  the fusion rules `N'` on `S'` induced by `N`; its F-symbols and R-symbols are those of `R`
  at the labels `φ s` (`restrict_fSymbol`, `restrict_rSymbol`), and it is unital when `R` is
  (`IsUnital.restrict`).
* `FSymbol.Realization.IsUnital.rSymbol_left`, `FSymbol.Realization.IsUnital.rSymbol_right`:
  in a braided category the R-symbols of a unital realisation are `1` on the channels
  `e ⊗ s` and `s ⊗ e`.
-/

namespace FSymbol.Realization

open CategoryTheory MonoidalCategory

universe w v u uS uS'

section Restrict

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S] {S' : Type uS'} [Fintype S']
  {N : S → S → S → Prop} {N' : S' → S' → S' → Prop}

/-- The realisation of the fusion rules `N'` on the labels `S'` obtained from a realisation of
`N` on the labels `S` by restriction along an injection `φ : S' → S` which carries `N'` to `N`
and whose image is closed under fusion. -/
def restrict (R : Realization k C N) (φ : S' → S) (hφ : Function.Injective φ)
    (hN : ∀ s t u, N' s t u ↔ N (φ s) (φ t) (φ u))
    (hc : ∀ s t x, N (φ s) (φ t) x → x ∈ Set.range φ) : Realization k C N' where
  X s := R.X (φ s)
  v s t u := R.v (φ s) (φ t) (φ u)
  w s t u := R.w (φ s) (φ t) (φ u)
  coeff s := R.coeff (φ s)
  v_eq_zero s t u h := R.v_eq_zero _ _ _ fun h' => h ((hN s t u).mpr h')
  w_eq_zero s t u h := R.w_eq_zero _ _ _ fun h' => h ((hN s t u).mpr h')
  v_w s t u h := R.v_w _ _ _ ((hN s t u).mp h)
  sum_w_v s t := by
    rw [← R.sum_w_v (φ s) (φ t)]
    exact Fintype.sum_of_injective φ hφ _ _
      (fun x hx => by
        rw [R.w_eq_zero _ _ _ (fun h => hx (hc s t x h)), Limits.zero_comp])
      (fun _ => rfl)
  hom_eq_zero s t h := R.hom_eq_zero _ _ fun h' => h (hφ h')
  eq_coeff_smul s := R.eq_coeff_smul (φ s)
  coeff_smul_id s := R.coeff_smul_id (φ s)

variable (R : Realization k C N) (φ : S' → S) (hφ : Function.Injective φ)
  (hN : ∀ s t u, N' s t u ↔ N (φ s) (φ t) (φ u))
  (hc : ∀ s t x, N (φ s) (φ t) x → x ∈ Set.range φ)

/-- The objects of a restricted realisation. -/
theorem restrict_X (s : S') : (R.restrict φ hφ hN hc).X s = R.X (φ s) :=
  rfl

/-- The F-symbols of a restricted realisation are the F-symbols at the image labels. -/
theorem restrict_fSymbol [MonoidalPreadditive C] [MonoidalLinear k C] (s t u v x y : S') :
    (R.restrict φ hφ hN hc).fSymbol s t u v x y =
      R.fSymbol (φ s) (φ t) (φ u) (φ v) (φ x) (φ y) :=
  rfl

/-- The R-symbols of a restricted realisation are the R-symbols at the image labels. -/
theorem restrict_rSymbol [BraidedCategory C] (s t u : S') :
    (R.restrict φ hφ hN hc).rSymbol s t u = R.rSymbol (φ s) (φ t) (φ u) :=
  rfl

/-- The restriction of a unital realisation to labels containing the unit label is unital. -/
theorem IsUnital.restrict {e : S'} {ε : 𝟙_ C ≅ R.X (φ e)} (h : R.IsUnital (φ e) ε) :
    (R.restrict φ hφ hN hc).IsUnital e ε where
  fusion_left s t := by
    rw [hN, h.fusion_left]
    exact hφ.eq_iff
  fusion_right s t := by
    rw [hN, h.fusion_right]
    exact hφ.eq_iff
  v_left s := h.v_left (φ s)
  v_right s := h.v_right (φ s)

end Restrict

section UnitBraiding

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] {S : Type uS} [Fintype S]
  {N : S → S → S → Prop} {R : Realization k C N} {e : S} {ε : 𝟙_ C ≅ R.X e}

/-- The braiding of the unit label with any label carries the basis vector of the only channel
of `e ⊗ s` to that of `s ⊗ e`. -/
theorem IsUnital.v_left_braiding (h : R.IsUnital e ε) (s : S) :
    R.v e s s ≫ (β_ (R.X e) (R.X s)).hom = R.v s e s := by
  rw [h.v_left, h.v_right, Category.assoc, BraidedCategory.braiding_naturality_left,
    braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]

/-- The braiding of any label with the unit label carries the basis vector of the only channel
of `s ⊗ e` to that of `e ⊗ s`. -/
theorem IsUnital.v_right_braiding (h : R.IsUnital e ε) (s : S) :
    R.v s e s ≫ (β_ (R.X s) (R.X e)).hom = R.v e s s := by
  rw [h.v_left, h.v_right, Category.assoc, BraidedCategory.braiding_naturality_right,
    braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc]

/-- The R-symbol of a unital realisation on the channel `e ⊗ s` is `1`. -/
theorem IsUnital.rSymbol_left (h : R.IsUnital e ε) (s : S) : R.rSymbol e s s = 1 := by
  rw [rSymbol, ← Category.assoc, h.v_left_braiding, R.v_w _ _ _ ((h.fusion_right s s).2 rfl),
    R.coeff_id]

/-- The R-symbol of a unital realisation on the channel `s ⊗ e` is `1`. -/
theorem IsUnital.rSymbol_right (h : R.IsUnital e ε) (s : S) : R.rSymbol s e s = 1 := by
  rw [rSymbol, ← Category.assoc, h.v_right_braiding, R.v_w _ _ _ ((h.fusion_left s s).2 rfl),
    R.coeff_id]

end UnitBraiding

end FSymbol.Realization
