/-
Functoriality of the bar resolution.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarResolution

/-!
# Functoriality of the bar resolution

A morphism of modules gives one of the iterated induced modules at each level.  It commutes with
faces and units, so by the recursion that defines the product it commutes with the product.

* `barMap`, `barFunctor`: the resolution as a functor.
* `barAugmentNatTrans`: the augmentation, a natural transformation.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  {M N : LeftModule.{u, u, u, u} R A} (φ : M ⟶ N)

/-- The map of the iterated induced modules. -/
def levelMap : ∀ n, barLevel M n ⟶ barLevel N n
  | 0 => φ
  | n + 1 => symmMap (levelMap n)

theorem levelMap_levelUnit (n : ℕ) {b : A} (x : (barLevel M n).obj b) :
    (levelMap φ (n + 1)).app b (levelUnit M n b x) = levelUnit N n b ((levelMap φ n).app b x) :=
  symmMap_symmUnit (levelMap φ n) x

theorem levelMap_barFace : ∀ (n : ℕ) (i : Fin (n + 1)) {b : A}
    (x : (barLevel M (n + 1)).obj b),
    (levelMap φ n).app b ((barFace M n i).app b x) =
      (barFace N n i).app b ((levelMap φ (n + 1)).app b x) := by
  intro n
  induction n with
  | zero =>
    intro i b x
    rw [Fin.fin_one_eq_zero i]
    exact (symmCounit_symmMap φ x).symm
  | succ n ih =>
    intro i b x
    induction i using Fin.cases with
    | zero =>
      rw [barFace_zero, barFace_zero]
      exact (symmCounit_symmMap (levelMap φ (n + 1)) x).symm
    | succ i =>
      rw [barFace_succ, barFace_succ]
      exact symmMap_symmMap (fun a y => ih i y) x

/-- The map of the sums of the levels. -/
def sumMap (b : A) : (levelSum M b).carrier →ₗ[R] (levelSum N b).carrier :=
  levelDesc M fun n => levelIn N b n ∘ₗ (levelMap φ (n + 1)).app b

theorem sumMap_levelIn {b : A} (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    sumMap φ b (levelIn M b n x) = levelIn N b n ((levelMap φ (n + 1)).app b x) :=
  levelDesc_levelIn M _ n x

theorem sumMap_levelGen {b : A} (p : ℕ) (x : (barLevel M p).obj b) :
    sumMap φ b (levelGen M p b x) = levelGen N p b ((levelMap φ p).app b x) := by
  rw [levelGen_apply, levelGen_apply, sumMap_levelIn, levelMap_levelUnit]

theorem sumMap_levelBoundary {b : A} (t : (levelSum M b).carrier) :
    sumMap φ b (levelBoundary M b t) = levelBoundary N b (sumMap φ b t) := by
  refine LinearMap.congr_fun (levelSum_ext M (F := sumMap φ b ∘ₗ levelBoundary M b)
    (G := levelBoundary N b ∘ₗ sumMap φ b) fun n x => ?_) t
  rcases n with _ | n
  · simp [levelBoundary_zero, sumMap_levelIn]
  · simp only [LinearMap.comp_apply, levelBoundary_succ, sumMap_levelIn, map_sum, map_smul,
      levelMap_barFace]

theorem sumMap_levelRaise {b : A} (t : (levelSum M b).carrier) :
    sumMap φ b (levelRaise M b t) = levelRaise N b (sumMap φ b t) :=
  LinearMap.congr_fun (levelSum_ext M (F := sumMap φ b ∘ₗ levelRaise M b)
    (G := levelRaise N b ∘ₗ sumMap φ b) fun n x => by
      simp only [LinearMap.comp_apply, levelRaise_levelIn, sumMap_levelIn, levelMap_levelUnit]) t

theorem sumMap_levelAct {b b' : A} (ψ : b ⟶ b') (t : (levelSum M b).carrier) :
    sumMap φ b' (levelAct M b b' ψ t) = levelAct N b b' ψ (sumMap φ b t) :=
  LinearMap.congr_fun (levelSum_ext M (F := sumMap φ b' ∘ₗ levelAct M b b' ψ)
    (G := levelAct N b b' ψ ∘ₗ sumMap φ b) fun n x => by
      simp only [LinearMap.comp_apply, levelAct_levelIn, sumMap_levelIn,
        (levelMap φ (n + 1)).app_act]) t

/-- **The product is natural in the module.** -/
theorem sumMap_levelProd {p q : ℕ} {b b' : A} (X : (barLevel M (p + 1)).obj b)
    (Y : (barLevel M (q + 1)).obj b') :
    sumMap φ _ (levelProd M b b' (levelIn M b p X) (levelIn M b' q Y)) =
      levelProd N b b' (sumMap φ b (levelIn M b p X)) (sumMap φ b' (levelIn M b' q Y)) := by
  obtain ⟨n, hn⟩ : ∃ n, p + q = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p q b b' with | _ n ih => ?_
  refine barLevel_induction M (P := fun X =>
    sumMap φ _ (levelProd M b b' X (levelIn M b' q Y)) =
      levelProd N b b' (sumMap φ b X) (sumMap φ b' (levelIn M b' q Y))) (by simp)
    (fun {a r j g x} hg hx => ?_)
    (fun s t h h' => by simp only [map_add, LinearMap.add_apply, h, h']) X
  refine barLevel_induction M (P := fun Y =>
    sumMap φ _ (levelProd M b b' (levelAct M a b g (levelGen M p a x)) Y) =
      levelProd N b b' (sumMap φ b (levelAct M a b g (levelGen M p a x))) (sumMap φ b' Y))
    (by simp) (fun {a' r' i g' y} hg' hy => ?_)
    (fun s t h h' => by simp only [map_add, h, h']) Y
  rw [levelProd_act M g _ (levelGen_mem M hx) hg', map_smul, sumMap_levelAct, sumMap_levelAct,
    sumMap_levelAct, sumMap_levelGen, sumMap_levelGen,
    levelProd_act N g _ (levelGen_mem N ((levelMap φ p).app_mem hx)) hg']
  congr 2
  rcases Nat.eq_zero_or_pos (p + q) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [levelProd_levelGen_zero, levelProd_levelGen_zero, sumMap_levelGen]
    exact congrArg _ ((levelMap φ 0).app_μ x y)
  rw [levelProd_levelGen_eq M (by omega), levelProd_levelGen_eq N (by omega), sumMap_levelRaise,
    ← sumMap_levelGen, ← sumMap_levelGen, ← sumMap_levelBoundary, ← sumMap_levelBoundary, map_add,
    map_smul]
  congr 2
  · rcases p with _ | p
    · simp [levelBoundary_levelGen_zero]
    · rw [levelBoundary_levelGen_succ, levelGen_apply]
      exact ih (p + q) (by omega) _ _ rfl
  · congr 1
    rcases q with _ | q
    · simp [levelBoundary_levelGen_zero]
    · rw [levelBoundary_levelGen_succ, levelGen_apply]
      exact ih (p + q) (by omega) _ _ rfl

theorem sumMap_totalDiff {b : A} (t : (levelSum M b).carrier) :
    sumMap φ b (totalDiff M b t) = totalDiff N b (sumMap φ b t) :=
  LinearMap.congr_fun (levelSum_ext M (F := sumMap φ b ∘ₗ totalDiff M b)
    (G := totalDiff N b ∘ₗ sumMap φ b) fun n x => by
      simp only [LinearMap.comp_apply, totalDiff_levelIn, map_add, map_smul, sumMap_levelBoundary,
        sumMap_levelIn, (levelMap φ (n + 1)).d_app]) t

/-- The map of the bar resolutions. -/
def barMap : barResolution M ⟶ barResolution N where
  app := sumMap φ
  app_mem {b q t} ht :=
    totalDeg_le M (S := (totalDeg N b q).comap (sumMap φ b)) (fun n m x hx h => by
      rw [Submodule.mem_comap, sumMap_levelIn]
      exact levelIn_mem_total N ((levelMap φ (n + 1)).app_mem hx) h) ht
  d_app t := sumMap_totalDiff φ t
  app_act {b b'} ψ t := by
    refine LinearMap.congr_fun (levelSum_ext M (F := sumMap φ b' ∘ₗ totalAct M b b' ψ)
      (G := totalAct N b b' ψ ∘ₗ sumMap φ b) fun n x => ?_) t
    simp only [LinearMap.comp_apply]
    refine (GComplex.hom b b').induction (P := fun ψ =>
      sumMap φ b' (totalAct M b b' ψ (levelIn M b n x)) =
        totalAct N b b' ψ (sumMap φ b (levelIn M b n x))) (by simp) (fun {r ψ} hψ => ?_)
      (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) ψ
    rw [totalAct_levelIn M hψ, map_smul, sumMap_levelAct, sumMap_levelIn, totalAct_levelIn N hψ]
  app_μ {b b'} X Y := by
    suffices ∀ (X : (levelSum M b).carrier) (Y : (levelSum M b').carrier),
        sumMap φ _ (totalMul M b b' X Y) =
          totalMul N b b' (sumMap φ b X) (sumMap φ b' Y) from
      (this X Y).trans
        (TensorProduct.lift.tmul (f' := totalMul N b b') (sumMap φ b X) (sumMap φ b' Y)).symm
    intro X Y
    refine LinearMap.congr_fun (levelSum_ext M
      (F := sumMap φ _ ∘ₗ (totalMul M b b').flip Y)
      (G := (totalMul N b b').flip (sumMap φ b' Y) ∘ₗ sumMap φ b) fun p x => ?_) X
    refine LinearMap.congr_fun (levelSum_ext M
      (F := sumMap φ _ ∘ₗ totalMul M b b' (levelIn M b p x))
      (G := totalMul N b b' (sumMap φ b (levelIn M b p x)) ∘ₗ sumMap φ b') fun q y => ?_) Y
    simp only [LinearMap.comp_apply]
    refine (GComplex.ofFamily (barLevel M (p + 1)).toComplexFamily b).induction (P := fun x =>
      sumMap φ _ (totalMul M b b' (levelIn M b p x) (levelIn M b' q y)) =
        totalMul N b b' (sumMap φ b (levelIn M b p x)) (sumMap φ b' (levelIn M b' q y)))
      (by simp) (fun {m x} hx => ?_)
      (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
    rw [totalMul_levelIn M hx, map_smul, sumMap_levelProd, sumMap_levelIn, sumMap_levelIn,
      totalMul_levelIn N ((levelMap φ (p + 1)).app_mem hx)]

variable (M) in
theorem levelMap_id : ∀ (n : ℕ) (b : A) (x : (barLevel M n).obj b),
    (levelMap (𝟙 M) n).app b x = x
  | 0, _ => fun _ => rfl
  | n + 1, b => fun x => LinearMap.congr_fun (symmInduced_ext (barLevel M n)
      (F := (symmMap (levelMap (𝟙 M) n)).app b) (G := LinearMap.id) fun a g y => by
        rw [symmMap_class, levelMap_id n a y, LinearMap.id_apply]) x

theorem levelMap_comp {L : LeftModule.{u, u, u, u} R A} (ψ : N ⟶ L) :
    ∀ (n : ℕ) (b : A) (x : (barLevel M n).obj b),
      (levelMap (φ ≫ ψ) n).app b x = (levelMap ψ n).app b ((levelMap φ n).app b x)
  | 0, _ => fun _ => rfl
  | n + 1, b => fun x => LinearMap.congr_fun (symmInduced_ext (barLevel M n)
      (F := (symmMap (levelMap (φ ≫ ψ) n)).app b)
      (G := (symmMap (levelMap ψ n)).app b ∘ₗ (symmMap (levelMap φ n)).app b) fun a g y => by
        rw [LinearMap.comp_apply, symmMap_class, symmMap_class, symmMap_class,
          levelMap_comp ψ n a y]) x

variable (R A) in
/-- The bar resolution, a functor. -/
def barFunctor : LeftModule.{u, u, u, u} R A ⥤ LeftModule.{u, u, u, u} R A where
  obj := barResolution
  map := barMap
  map_id M := LeftModule.Hom.ext (funext fun b => levelSum_ext M fun n x =>
    (sumMap_levelIn (𝟙 M) n x).trans (congrArg (levelIn M b n) (levelMap_id M (n + 1) b x)))
  map_comp {M _ L} φ ψ := LeftModule.Hom.ext (funext fun b => levelSum_ext M fun n x =>
    (sumMap_levelIn (φ ≫ ψ) n x).trans (((congrArg (levelIn L b n)
      (levelMap_comp φ ψ (n + 1) b x)).trans (sumMap_levelIn ψ n _).symm).trans
        (congrArg (sumMap ψ b) (sumMap_levelIn φ n x).symm)))

variable (R A) in
/-- The augmentation, natural in the module. -/
def barAugmentNatTrans : barFunctor R A ⟶ 𝟭 _ where
  app := barAugment
  naturality M N φ := LeftModule.Hom.ext (funext fun b => levelSum_ext M fun n x => by
    show levelAugment N b (sumMap φ b (levelIn M b n x)) =
      φ.app b (levelAugment M b (levelIn M b n x))
    rw [sumMap_levelIn]
    rcases n with _ | n
    · rw [levelAugment_zero, levelAugment_zero]
      exact (levelMap_barFace φ 0 0 x).symm
    · rw [levelAugment_succ, levelAugment_succ, map_zero])

end ChainFactorization.DerivedExtension
