/-
Cancellation along the long side from the factorisation through simple objects in bent form.
-/
import Canon.Lemmas.DouglasReutter.Dimension.Factorisation
import Canon.Lemmas.DouglasReutter.Pentagon.LongSide

/-!
# Cancellation from the factorisation through simple objects

The factorisation of the identity of `f : A □ D ⟶ E` through the simple objects (Corollary B.7
of Douglas and Reutter, bent) gives, along associativity and with the bases read in the opposite
direction, the hypothesis of the cancellation along the long side.

## Main results

* `DouglasReutter.Moves.sum_homDual_comp_homBasis`: the composites over the bases of the two
  directions agree.
* `DouglasReutter.Moves.isCancelling_of_expansion`: the cancellation.
* `DouglasReutter.Moves.isCancelling`: the cancellation in characteristic zero.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- The composites of the dual family with the basis of `g ⟶ f` add up to those of the basis
with the dual family of `f ⟶ g`. -/
theorem sum_homDual_comp_homBasis {A X : B} (f g : A ⟶ X) :
    ∑ i, homDual h S g f i ≫ homBasis h g f i = ∑ i, homBasis h f g i ≫ homDual h S f g i := by
  refine sub_eq_zero.1 (h.eq_zero_of_tracePairing_left S f f _ fun ψ => ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  let Φ : (f ⟶ g) →ₗ[k] (g ⟶ f) →ₗ[k] k :=
    LinearMap.mk₂ k (fun a c => h.tracePairing S f f (a ≫ c) ψ) (by simp) (by simp) (by simp)
      (by simp)
  simp only [map_sum, LinearMap.sum_apply]
  exact contraction_flip h S f g Φ

/-- An expansion of the identity in composites through `g i` over the bases of `f ⟶ g i` gives
one over the bases of the opposite direction after an equality of the sources. -/
theorem sum_homDual_comp_homBasis_eq_id {A A' X : B} (e : A' = A) {ι : Type*} [Fintype ι]
    (c : ι → k) {f : A ⟶ X} {f' : A' ⟶ X} (hf : f' = eqToHom e ≫ f) {g : ι → (A' ⟶ X)}
    {g' : ι → (A ⟶ X)} (hg : ∀ i, g' i = eqToHom e.symm ≫ g i)
    (hc : ∑ i, c i • ∑ a, homBasis h f' (g i) a ≫ homDual h S f' (g i) a = 𝟙 f') :
    ∑ i, c i • ∑ a, homDual h S (g' i) f a ≫ homBasis h (g' i) f a = 𝟙 f := by
  subst e
  obtain rfl : f' = f := hf.trans (Category.id_comp f)
  obtain rfl : g' = g := funext fun i => (hg i).trans (Category.id_comp (g i))
  rw [← hc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (sum_homDual_comp_homBasis h S f' (g' i))

/-- **Cancellation** (Corollary 4.3.10), from the expansion of the identity of a 1-morphism out of
a product through the simple objects (Corollary B.7). -/
theorem isCancelling_of_expansion
    (hB : ∀ {A D E : B}, IsSimple D → IsSimple E → ∀ (O : ObjectFamily B)
        (R : ∀ i, HomFamily A (O.obj i)) (G : ∀ i, HomFamily (M.tensorObj (O.obj i) D) E)
        (f : M.tensorObj A D ⟶ E),
      ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ •
        ∑ j, h.dim S ((R i).hom j) • ∑ l, h.dim S ((G i).hom l) •
          ∑ a, homBasis h f ((M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l) a ≫
            homDual h S f ((M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l) a = 𝟙 f) :
    IsCancelling h S := by
  refine isCancelling_of_factorisation h S ?_
  intro o12 o23 o34 o24 o14 _ _ h34 _ h14 t234 _ t124 _ E R₁ R₂
  have hc := hB h34 h14 E R₁ R₂
    (eqToHom (M.tensorObj_assoc o12 o23 o34) ≫ assocRight M t234 t124)
  simp only [Finset.smul_sum (s := Finset.univ (α := Fin _)), smul_smul] at hc ⊢
  simp only [← Finset.smul_sum] at hc ⊢
  let I := Σ i : Fin E.card, Fin (R₁ i).card × Fin (R₂ i).card
  let c : I → k := fun x => (h.simpleDim S ⟨E.obj x.1, E.isSimple x.1⟩)⁻¹ *
    (h.dim S ((R₁ x.1).hom x.2.1) * h.dim S ((R₂ x.1).hom x.2.2))
  let g : I → (M.tensorObj (M.tensorObj o12 o23) o34 ⟶ o14) := fun x =>
    (M.tensorRight o34).obj ((R₁ x.1).hom x.2.1) ≫ (R₂ x.1).hom x.2.2
  have key := sum_homDual_comp_homBasis_eq_id h S (M.tensorObj_assoc o12 o23 o34) c
    (f := assocRight M t234 t124) rfl (g := g)
    (g' := fun x => assocLeft M ((R₁ x.1).hom x.2.1) ((R₂ x.1).hom x.2.2)) (fun _ => rfl)
  simpa [I, c, g, Fintype.sum_sigma, Fintype.sum_prod_type] using
    key (by simpa [I, c, g, Fintype.sum_sigma, Fintype.sum_prod_type] using hc)

/-- **Cancellation** (Corollary 4.3.10) in characteristic zero. -/
theorem isCancelling [CharZero k] : IsCancelling h S :=
  isCancelling_of_expansion h S fun _ _ O R G f =>
    sum_smul_homBasis_comp_homDual h S O R G f

end DouglasReutter.Moves
