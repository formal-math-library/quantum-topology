/-
A-infinity modules over differential graded categories, at one object.
-/
import Canon.Lemmas.ChainFactorization.DGCategoryPullBack

/-!
# A∞ modules over a differential graded category at one object

An A∞ module over a differential graded category is at each object an A∞ module over every algebra
that maps to the endomorphisms of the object.

## Main definitions

* `ChainFactorization.DGCategory.AInfinityModule.restrict`: the module over the algebra.

## Main results

* `ChainFactorization.DGCategory.IsCoherentAction.restrict`: a coherent action of the category gives
  a coherent action of the algebra.
-/

open CategoryTheory MonoidalCategory DirectSum FieldTheoryResults.BlobAction
open scoped MonObj

universe v u

noncomputable section

namespace ChainFactorization.DGCategory

variable {R : Type u} [CommRing R] {C : Type v}
  [EnrichedCategory (ChainComplex (ModuleCat.{u} R) ℕ) C]
  {A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)} {X : C}
  {Φ : A.X ⟶ (X ⟶[ChainComplex (ModuleCat.{u} R) ℕ] X)}
  (hΦ : μ[A.X] ≫ Φ = (Φ ⊗ₘ Φ) ≫ eComp (ChainComplex (ModuleCat.{u} R) ℕ) X X X)
include hΦ

/-- Products go to composites. -/
theorem totalMap_totalMul (a b : totalModule A.X) :
    totalMap Φ (totalMul A a b) = totalComp R X X X (totalMap Φ a) (totalMap Φ b) := by
  suffices h : (totalMul A).compr₂ (totalMap Φ) =
      (totalComp R X X X).compl₁₂ (totalMap Φ) (totalMap Φ) from congr($h a b)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
    DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    totalMul_eq_totalPairing, totalPairing_lof _ rfl, totalMap_lof]
  rw [← pairing_comp, hΦ, pairing_tensorHom]

variable {B : C → ChainComplex (ModuleCat.{u} R) ℕ}

/-- The A∞ module over an algebra that maps to the endomorphisms of an object. -/
def AInfinityModule.restrict (m : AInfinityModule R B) :
    ChainFactorization.AInfinityModule A (B X) where
  op j := (m.op (fun _ : Fin (j + 1) => X) rfl rfl).compLinearMap fun _ => totalMap Φ
  degree j p x b y := by
    have h := m.degree (fun _ : Fin (j + 1) => X) p (fun i => Φ.f (p i) (x i)) b y
    simp only [← totalMap_lof] at h
    exact h
  op_zero := (congrArg (m.op (fun _ : Fin 1 => X) rfl rfl) (Subsingleton.elim _ _)).trans
    (m.op_zero X)
  relation j p a ha y := by
    refine Eq.trans ?_ (m.relation (fun _ : Fin (j + 2) => X) p (fun i => totalMap Φ (a i))
      (fun i => by
        obtain ⟨x, hx⟩ := ha i
        exact ⟨Φ.f (p i) x, by rw [← hx, totalMap_lof]⟩) y)
    congr 1
    · congr 1
      refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
      refine congrArg (m.op (fun _ => X) rfl rfl · y) (funext fun k => ?_)
      rw [totalD_totalMap]
      exact Function.apply_update (fun _ => totalMap Φ) a i _ k
    · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      refine congrArg (m.op (fun _ => X) rfl rfl · y) (funext fun k => ?_)
      exact (congrFun (Fin.comp_contractNth (totalMul A · ·) (totalComp R X X X · ·)
        (totalMap_totalMul hΦ) i.castSucc a) k).trans
          (apply_map_succAbove (C := TotalCategory R C) (totalComp R X X X · ·)
            (fun _ : Fin (j + 2) => X) (fun _ _ => id) (fun _ _ => rfl)
              (fun i => totalMap Φ (a i)) i k _).symm

/-- An action of a differential graded category that is associative up to coherent homotopy
restricts to such an action of every algebra that maps to the endomorphisms of an object. -/
theorem IsCoherentAction.restrict
    {e : ∀ X Y : C, (X ⟶[ChainComplex (ModuleCat.{u} R) ℕ] Y) ⊗ B Y ⟶ B X}
    (he : IsCoherentAction e) : PLBlob.IsCoherentAction (Φ ▷ B X ≫ e X X) := by
  obtain ⟨m, hm⟩ := he
  refine ⟨m.restrict hΦ, fun p q a b => ?_⟩
  have key (Y : Fin 2 → C) (hY : Y = fun _ => X) (h : Y 0 = X) (h' : Y (Fin.last 1) = X)
      (v : ∀ i : Fin 1, TotalHom R (Y i.castSucc) (Y i.succ)) (w : Fin 1 → TotalHom R X X)
      (hv : v 0 ≍ w 0) : m.op (fun _ => X) rfl rfl w = m.op Y h h' v := by
    subst hY
    obtain rfl : v = w := funext fun i => Subsingleton.elim 0 i ▸ eq_of_heq hv
    rfl
  rw [← tensorHom_id, pairing_tensorHom]
  refine Eq.trans ?_ (hm X X p q (Φ.f p a) b)
  refine congr($(key ![X, X] (funext fun i => ?_) rfl rfl _ _ (heq_of_eq ?_)) (lof R ℕ _ q b))
  · fin_cases i <;> rfl
  · exact (totalMap_lof Φ a).symm

end ChainFactorization.DGCategory

end
