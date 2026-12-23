/-
Tests for the rule that sends the cells of a pushout filtration to products.
-/
import Canon.HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure

/-!
# Tests for multiplicative pushout filtrations

* Example: the filtration of the commutative monoid `ℕ × Multiset Y`, a free extension of `ℕ`, by
  the number of letters from `Y` is multiplicative.
* Non-example: if the letters are permuted in the pushout, all other laws of a filtration still
  hold, but the filtration is no longer multiplicative.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure

open MonoidalOperad.MonadStructure

/-- The class in `U_nℕ` of a multiset of numbers has the sum of the numbers as its value. -/
theorem uval_toEnvelope (n k : ℕ) (p : comOps.ops (k + n) ⊗ rightTensorPow ℕ k) :
    uval n ((comModule n).toEnvelope natComAlgebra k p) =
      natSum (lst k (p : PUnit × rightTensorPow ℕ k).2 : Multiset ℕ) := by
  have h : coequalizer.π ((comModule n).toRightModule.F.map natComAlgebra.a)
      ((comModule n).toRightModule.act.app natComAlgebra.A) ≫ (envIso n).hom = envπ n :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) _ WalkingParallelPair.one
  exact ConcreteCategory.congr_hom (C := Type) (congrArg Action.Hom.hom h)
    (lst k (p : PUnit × rightTensorPow ℕ k).2 : Multiset ℕ)

variable (Y : Type)

/-- The inclusion of `ℕ` in the pushout, in the model `ℕ × Multiset Y`. -/
theorem pushout_inl_apply (a : ℕ) :
    (pushout.inl gE (comMonadStructure.free.map (fE Y))).f a =
      (pushIso (Y := Y)).inv.f ((a, 0) : ℕ × Multiset Y) := by
  have h : pushInl Y ≫ (pushIso (Y := Y)).inv =
      pushout.inl gE (comMonadStructure.free.map (fE Y)) :=
    IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) pushIsColimit
      WalkingSpan.left
  exact (ConcreteCategory.congr_hom (C := Type) (congrArg Monad.Algebra.Hom.f h) a).symm

/-- The generator of the pushout given by `y`, in the model `ℕ × Multiset Y`. -/
theorem pushout_inr_apply (y : Y) :
    (comMonadStructure.toMonad.η.app Y ≫
      (pushout.inr gE (comMonadStructure.free.map (fE Y))).f) y =
      (pushIso (Y := Y)).inv.f ((0, {y}) : ℕ × Multiset Y) := by
  have h : pushInr Y ≫ (pushIso (Y := Y)).inv =
      pushout.inr gE (comMonadStructure.free.map (fE Y)) :=
    IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) pushIsColimit
      WalkingSpan.right
  exact (ConcreteCategory.congr_hom (C := Type) (congrArg Monad.Algebra.Hom.f h)
    ({y} : Multiset Y)).symm

/-- The product in the pushout of `k` numbers and `n` letters, in the model `ℕ × Multiset Y`: the
sum of the numbers and the multiset of the letters. -/
theorem blockProduct_apply (k n : ℕ) (c : comOps.ops (k + n)) (a : rightTensorPow ℕ k)
    (y : rightTensorPow Y n) :
    blockProduct (pushout gE (comMonadStructure.free.map (fE Y))) k n
      ((c, (rightTensorPowMap (pushout.inl gE (comMonadStructure.free.map (fE Y))).f k a,
        rightTensorPowMap (comMonadStructure.toMonad.η.app Y ≫
          (pushout.inr gE (comMonadStructure.free.map (fE Y))).f) n y)) : PUnit × _ × _) =
      (pushIso (Y := Y)).inv.f ((natSum (lst k a : Multiset ℕ), (lst n y : Multiset Y)) :
        ℕ × Multiset Y) := by
  let P := pushout gE (comMonadStructure.free.map (fE Y))
  let i : ℕ → P.A := (pushout.inl gE (comMonadStructure.free.map (fE Y))).f
  let j : Y → P.A := comMonadStructure.toMonad.η.app Y ≫
    (pushout.inr gE (comMonadStructure.free.map (fE Y))).f
  let e : ℕ × Multiset Y → P.A := (pushIso (Y := Y)).inv.f
  have h1 : ((lst k a).map i ++ (lst n y).map j : List P.A) =
      ((lst k a).map (fun m => ((m, 0) : ℕ × Multiset Y)) ++
        (lst n y).map fun z => ((0, {z}) : ℕ × Multiset Y)).map e := by
    rw [List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun m _ => pushout_inl_apply Y m)
      (List.map_congr_left fun z _ => pushout_inr_apply Y z)
  have h2 : pushA Y (((lst k a).map (fun m => ((m, 0) : ℕ × Multiset Y)) ++
      (lst n y).map fun z => ((0, {z}) : ℕ × Multiset Y) : List (ℕ × Multiset Y)) :
        Multiset (ℕ × Multiset Y)) = (natSum (lst k a : Multiset ℕ), (lst n y : Multiset Y)) := by
    have h0 (m : ℕ) : (Multiset.replicate m (0 : Multiset Y)).join = 0 := by
      induction m <;> simp_all [Multiset.replicate_succ]
    have h3 : ((lst n y : Multiset Y).map fun z => ({z} : Multiset Y)).join = lst n y :=
      (Multiset.bind_singleton _ id).trans (Multiset.map_id _)
    rw [pushA, ← Multiset.coe_add, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
      Multiset.join_add]
    simp [natSum, ← Multiset.map_coe, h0, h3]
  refine Eq.trans (congrArg (fun l : List P.A => P.a (l : Multiset P.A)) ?_)
    ((alg_hom (pushIso (Y := Y)).inv _).trans (congrArg (pushIso (Y := Y)).inv.f h2))
  exact (lst_add k n _ _).trans ((congrArg₂ (· ++ ·) (lst_map _ k a) (lst_map _ n y)).trans h1)

/-- **Example.** The filtration of `ℕ × Multiset Y` by the number of letters is multiplicative. -/
theorem comFiltration_isMultiplicative : (comFiltration Y).IsMultiplicative := by
  intro n k
  ext ⟨⟨c, a⟩, y⟩
  refine Eq.trans ?_ (blockProduct_apply Y k (n + 1) c a y).symm
  exact congrArg (pushIso (Y := Y)).inv.f ((cellMap_ι (n + 1) _ y).trans
    (congrArg (fun m : ℕ => (m, (lst (n + 1) y : Multiset Y))) (uval_toEnvelope (n + 1) k (c, a))))

variable {Y} in
/-- The map of the pushout that `σ` induces on the letters. -/
def permuteLetters (σ : Equiv.Perm Y) : (pushout gE (comMonadStructure.free.map (fE Y))).A ⟶
    (pushout gE (comMonadStructure.free.map (fE Y))).A :=
  (pushIso (Y := Y)).hom.f ≫ (↾fun p : ℕ × Multiset Y => (p.1, p.2.map σ)) ≫
    (pushIso (Y := Y)).inv.f

variable {Y} in
theorem permuteLetters_apply (σ : Equiv.Perm Y) (p : ℕ × Multiset Y) :
    permuteLetters σ ((pushIso (Y := Y)).inv.f p) =
      (pushIso (Y := Y)).inv.f ((p.1, p.2.map σ) : ℕ × Multiset Y) :=
  congrArg (fun q : ℕ × Multiset Y => (pushIso (Y := Y)).inv.f ((q.1, q.2.map σ) : ℕ × Multiset Y))
    (pushIso_inv_hom p)

variable {Y} in
theorem permuteLetters_comp (σ τ : Equiv.Perm Y) (h : τ * σ = 1) :
    permuteLetters σ ≫ permuteLetters τ = 𝟙 _ := by
  ext x
  obtain ⟨p, rfl⟩ : ∃ p, (pushIso (Y := Y)).inv.f p = x := ⟨_, pushIso_hom_inv x⟩
  refine (congrArg (permuteLetters τ) (permuteLetters_apply σ p)).trans
    ((permuteLetters_apply τ _).trans (congrArg (pushIso (Y := Y)).inv.f ?_))
  refine Prod.ext rfl ((Multiset.map_map _ _ _).trans ?_)
  exact (Multiset.map_congr rfl fun y _ => Equiv.congr_fun h y).trans (Multiset.map_id' _)

/-- The filtration of `ℕ × Multiset Y` with the letters of the pushout changed by a permutation `σ`
of `Y`. It obeys all laws of `PushoutFiltration`. -/
def permutedFiltration (σ : Equiv.Perm Y) :
    PushoutFiltration comModule natComAlgebra (fE Y) gE :=
  { comFiltration Y with
    toPushout := fun n => (comFiltration Y).toPushout n ≫ permuteLetters σ
    toPushout_zero := by
      rw [← Category.assoc, (comFiltration Y).toPushout_zero]
      ext a
      refine (congrArg (permuteLetters σ) (pushout_inl_apply Y a)).trans
        ((permuteLetters_apply σ _).trans (pushout_inl_apply Y a).symm)
    map_toPushout := fun n => by
      rw [← Category.assoc, (comFiltration Y).map_toPushout]
    isColimit := (comFiltration Y).isColimit.ofIsoColimit (Cocone.ext
      ⟨permuteLetters σ, permuteLetters σ⁻¹, permuteLetters_comp σ _ (inv_mul_cancel σ),
        permuteLetters_comp _ σ (mul_inv_cancel σ)⟩
      fun n => by simp [NatTrans.ofSequence]; rfl) }

/-- **Non-example.** With permuted letters the filtration is not multiplicative. -/
theorem permutedFiltration_not_isMultiplicative (σ : Equiv.Perm Y) (h : σ ≠ 1) :
    ¬ (permutedFiltration Y σ).IsMultiplicative := by
  intro hm
  refine h (Equiv.ext fun y => ?_)
  let p : (comOps.ops (0 + (0 + 1)) ⊗ rightTensorPow ℕ 0) ⊗ rightTensorPow Y (0 + 1) :=
    ((PUnit.unit, PUnit.unit), y)
  have h1 := ConcreteCategory.congr_hom (C := Type) (comFiltration_isMultiplicative Y 0 0) p
  have h2 := ConcreteCategory.congr_hom (C := Type) (hm 0 0) p
  have h3 := blockProduct_apply Y 0 (0 + 1) PUnit.unit PUnit.unit y
  have h4 := (congrArg (permuteLetters σ) (h1.trans h3)).symm.trans (h2.trans h3)
  have h5 := congrArg (pushIso (Y := Y)).hom.f ((permuteLetters_apply σ _).symm.trans h4)
  have h6 := (pushIso_inv_hom _).symm.trans (h5.trans (pushIso_inv_hom _))
  have h7 : ({σ y} : Multiset Y) = {y} := congrArg Prod.snd h6
  exact Multiset.singleton_inj.1 h7

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure
