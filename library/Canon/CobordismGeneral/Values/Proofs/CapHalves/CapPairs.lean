import Canon.CobordismGeneral.Values.Proofs.CapHalves.Components

/-!
# Pairs of a theory without critical points and a cap are the objects

Lurie's deduction of 2.4.6 from 3.1.8, steps (2) to (9), as a statement about Kan complexes.
Theories `N` on the bordisms without critical points are those `M` of a sphere of directions,
which are pairs of theories on two halves agreeing on the overlap `MW`; the theories `MU` on
the lower half are the objects. A cap is seen on its two sides, the right one a cap of one
dimension less read in the reversed direction. If caps with chosen components are their left
sides and, with a theory of the overlap, their right sides lie in the chosen components of the
pairs which are the upper half, pairs of a theory and a chosen cap are the objects.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_capPairs_of_halves`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)
open CobordismLow.Local (capPairs)

noncomputable section

namespace CobordismGeneral.Values

variable {N M S' S B MU MV MW ML ME M₀ A B' S₁ K : SSet.{0}} [SSet.KanComplex N]
  [SSet.KanComplex M] [SSet.KanComplex S'] [SSet.KanComplex S] [SSet.KanComplex MV]
  [SSet.KanComplex MW] [SSet.KanComplex ML] [SSet.KanComplex M₀] [SSet.KanComplex A]
  [SSet.KanComplex S₁]

/-- **Pairs with a chosen cap are objects.** `g` and `p` restrict a theory and a cap to the
boundary `S'`, equivalent along `r₀` to the sides `S`, which are the left sides `ML` and the
right sides `ME` over `M₀`. Through the equivalences `a` and `ψ` theories are pairs of halves,
read on the sides by `l` and `r`; `ρ` identifies the upper half with components `U'` of the pairs
of a theory `A` of the overlap and a cap of one dimension less. If the caps in `U` are their left
sides, lower halves have such left sides, and the theory on the overlap of a lower half with the
right side of such a cap over it lies in `U'`,
then `ev` is a weak equivalence on the pairs with a cap in `U` as soon as evaluation is one on
the lower half. -/
theorem isWeakEquivalence_capPairs_of_halves
    {g : N ⟶ S'} {p : B ⟶ S'} [Fibration p] {r₀ : S' ⟶ S} [Fibration (p ≫ r₀)]
    (hr₀ : Canon.IsWeakEquivalence r₀) {a : N ⟶ M} (ha : Canon.IsWeakEquivalence a) {c : M ⟶ S}
    (hhom : Canon.IsHomotopic (g ≫ r₀) (a ≫ c))
    {u : MU ⟶ MW} [Fibration u] {s : MV ⟶ MW} {ψ : M ⟶ pullback u s}
    (hψ : Canon.IsWeakEquivalence ψ)
    {pL : S ⟶ ML} {pR : S ⟶ ME} {x : ML ⟶ M₀} {e : ME ⟶ M₀} [Fibration e]
    (sides : IsPullback pL pR x e) {l : MU ⟶ ML} {r : MV ⟶ ME} {w : MW ⟶ M₀}
    (hl : l ≫ x = u ≫ w) (hr : r ≫ e = s ≫ w)
    (hcL : c ≫ pL = ψ ≫ pullback.fst u s ≫ l) (hcR : c ≫ pR = ψ ≫ pullback.snd u s ≫ r)
    (U : Set (SSet.π₀ B)) {A₀ : Set (SSet.π₀ ML)}
    (hUA : ∃ h, Canon.IsWeakEquivalence
      (componentsLift A₀ ((componentsSubcomplex B U).ι ≫ p ≫ r₀ ≫ pL) h))
    (hlA : ∀ z, SSet.π₀.mk (l.app (op ⦋0⦌) z) ∈ A₀)
    {v : A ⟶ S₁} {p' : B' ⟶ S₁} [Fibration p'] {cE : MW ⟶ A} {bR : ME ⟶ B'} {q : M₀ ⟶ S₁}
    (hwq : w ≫ q = cE ≫ v) (heq : e ≫ q = bR ≫ p') (hcE : Canon.IsWeakEquivalence cE)
    (hbR : Canon.IsWeakEquivalence bR) (hq : Canon.IsWeakEquivalence q)
    (U' : Set (SSet.π₀ (pullback v p' : SSet.{0}))) {ρ : MV ⟶ pullback v p'}
    (hρ : ∃ h, Canon.IsWeakEquivalence (componentsLift U' ρ h))
    (hVρ : Canon.IsHomotopic
      (pullback.lift s r hr.symm ≫ pullback.map w e v p' cE bR q hwq heq) ρ)
    (hgood : ∀ (z : MU _⦋0⦌) (b : B _⦋0⦌) (y : (pullback v p' : SSet.{0}) _⦋0⦌),
      SSet.π₀.mk b ∈ U → (p ≫ r₀ ≫ pL).app (op ⦋0⦌) b = l.app (op ⦋0⦌) z →
      (pullback.fst v p').app (op ⦋0⦌) y = (u ≫ cE).app (op ⦋0⦌) z →
      (pullback.snd v p').app (op ⦋0⦌) y = (p ≫ r₀ ≫ pR ≫ bR).app (op ⦋0⦌) b →
      SSet.π₀.mk y ∈ U')
    {evL : MU ⟶ K} (hevL : Canon.IsWeakEquivalence evL) {ev : N ⟶ K}
    (hev : Canon.IsHomotopic ev (a ≫ ψ ≫ pullback.fst u s ≫ evL)) :
    Canon.IsWeakEquivalence ((capPairs g p U).ι ≫ pullback.fst g p ≫ ev) := by
  suffices h : Canon.IsWeakEquivalence
      ((capPairs g p U).ι ≫ pullback.fst g p ≫ a ≫ ψ ≫ pullback.fst u s ≫ evL) from
    h.congr_isHomotopic ((hev.symm.precomp (pullback.fst g p)).precomp (capPairs g p U).ι)
  refine CobordismLow.Local.isWeakEquivalence_components_pullback_of_base hr₀ g p U ?_
  refine CobordismLow.Local.isWeakEquivalence_components_pullback_of_isHomotopic hhom _ U ?_
  refine CobordismLow.Local.isWeakEquivalence_components_pullback_of_map ha c _ U ?_
  -- the sides of a pair of halves
  let Φ := sides.lift (pullback.fst u s ≫ l) (pullback.snd u s ≫ r)
    (by rw [Category.assoc, hl, pullback.condition_assoc, Category.assoc, hr])
  have hΦ : c = ψ ≫ Φ :=
    sides.hom_ext (by rw [Category.assoc, sides.lift_fst, hcL])
      (by rw [Category.assoc, sides.lift_snd, hcR])
  subst hΦ
  have := Canon.fibration_pullback_snd u s
  have : SSet.KanComplex (pullback u s) := isFibrant_of_fibration (pullback.snd u s)
  refine CobordismLow.Local.isWeakEquivalence_components_pullback_of_map hψ Φ _ U ?_
  obtain ⟨hVR, hR⟩ := exists_isWeakEquivalence_sideComponents hwq heq hcE hbR hq U' hρ hVρ
  obtain ⟨hA₀, hA⟩ := hUA
  have hsplit := CobordismLow.Local.isWeakEquivalence_components_pullback_of_split hl hr sides Φ
    (sides.lift_fst _ _ _) (sides.lift_snd _ _ _) (p ≫ r₀) U (A₀ := A₀)
    (fun b hb ↦ by
      rw [Category.assoc]
      exact hA₀ ⟨b, by
        intro i
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ i) (𝟙 _), op_id,
          Functor.map_id_apply]
        exact hb⟩)
    (by simpa only [Category.assoc] using hA) hlA hVR hR fun z b y hb hz h₁ h₂ ↦ by
      rw [Set.mem_preimage, SSet.mapπ₀_mk]
      refine hgood z b _ hb (by simpa only [Category.assoc] using hz) ?_ ?_
      · rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.comp_app_apply, h₁,
          ← NatTrans.comp_app_apply]
      · rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.comp_app_apply, h₂,
          ← NatTrans.comp_app_apply]
        simp only [Category.assoc]
  simpa only [Category.assoc] using hsplit.comp hevL

end CobordismGeneral.Values
