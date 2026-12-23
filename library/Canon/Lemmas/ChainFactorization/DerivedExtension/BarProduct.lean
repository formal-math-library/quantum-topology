/-
The product on the levels of the bar resolution.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarPairing

/-!
# The product on the levels of the bar resolution

The product of two units `h x`, `h y` of levels `p`, `q` is `h c` with
`c = (δ h x) (h y) + (-1) ^ p (h x) (δ h y)`, and `η μ (x, y)` in level `0`; it is extended by
naturality.  Since a product of units is a unit, and such a unit is `h` of its boundary, the
product is associative and commutative by induction on the level; no shuffles occur.

* `levelProd`: the product.
* `levelBoundary_levelProd`, `levelAugment_levelProd`: it commutes with `δ` and `ε`.
* `levelProd_assoc`, `levelProd_braiding`: its laws.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  (M : LeftModule.{u, u, u, u} R A)

/-- The unit from one level to the next, as a map natural for symmetries. -/
def unitHom (n : ℕ) : SymmHom (barLevel M n) (barLevel M (n + 1)) where
  app := levelUnit M n
  app_mem h := levelUnit_mem M h
  d_app x := d_levelUnit M x
  app_act hφ x := levelUnit_act M hφ x

/-- The boundary of the unit, as a map natural for symmetries. -/
def raiseBoundary (n : ℕ) : SymmHom (barLevel M (n + 1)) (barLevel M (n + 1)) where
  app b := (∑ i : Fin (n + 2), FaceComplex.sign R (i : ℕ) • (barFace M (n + 1) i).app b) ∘ₗ
    levelUnit M (n + 1) b
  app_mem h := by
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun i _ => Submodule.smul_mem _ _
      ((barFace M (n + 1) i).app_mem (levelUnit_mem M h))
  d_app x := by
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      d_levelUnit, (barFace M (n + 1) _).d_app, map_sum, map_smul]
  app_act hφ x := by
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      levelUnit_act M hφ, (barFace M (n + 1) _).app_act, map_sum, map_smul]

variable {M} in
/-- The extension of a pairing to the next levels. -/
def extendLevel {p q : ℕ} (e : SymmPairing M (barLevel M p) (barLevel M q)) :
    SymmPairing M (barLevel M (p + 1)) (barLevel M (q + 1)) :=
  extendPairing e

/-- The products of units. -/
def levelSeed : ∀ p q, SymmPairing M (barLevel M p) (barLevel M q)
  | 0, 0 => basePairing M
  | 0, q + 1 => ((extendLevel (levelSeed 0 q)).precomp (unitHom M 0) (raiseBoundary M q)).raise
  | p + 1, 0 => ((extendLevel (levelSeed p 0)).precomp (raiseBoundary M p) (unitHom M 0)).raise
  | p + 1, q + 1 =>
    (((extendLevel (levelSeed p (q + 1))).precomp (raiseBoundary M p) (unitHom M (q + 1))).add
      (((extendLevel (levelSeed (p + 1) q)).precomp (unitHom M (p + 1)) (raiseBoundary M q)).smul
        (FaceComplex.sign R (p + 1)))).raise
termination_by p q => p + q

/-- The product of two levels. -/
def levelMul (p q : ℕ) : SymmPairing M (barLevel M (p + 1)) (barLevel M (q + 1)) :=
  extendLevel (levelSeed M p q)

/-- **The product** on the sum of the levels. -/
def levelProd (b b' : A) : (levelSum M b).carrier →ₗ[R] (levelSum M b').carrier →ₗ[R]
    (levelSum M (tensorObj b b')).carrier :=
  levelDesc M (T := (levelSum M b').carrier →ₗ[R] (levelSum M (tensorObj b b')).carrier) fun p =>
    (levelDesc M (T := (barLevel M (p + 1)).obj b →ₗ[R] (levelSum M (tensorObj b b')).carrier)
      fun q => ((levelMul M p q).app b b').flip).flip

theorem levelProd_levelIn {b b' : A} (p q : ℕ) (X : (barLevel M (p + 1)).obj b)
    (Y : (barLevel M (q + 1)).obj b') :
    levelProd M b b' (levelIn M b p X) (levelIn M b' q Y) = (levelMul M p q).app b b' X Y := by
  rw [levelProd, levelDesc_levelIn, LinearMap.flip_apply, levelDesc_levelIn, LinearMap.flip_apply]

theorem levelProd_mem {b b' : A} {m n : ℤ} {X : (levelSum M b).carrier}
    {Y : (levelSum M b').carrier} (hX : X ∈ (levelSum M b).deg m) (hY : Y ∈ (levelSum M b').deg n) :
    levelProd M b b' X Y ∈ (levelSum M (tensorObj b b')).deg (m + n) := by
  refine levelSum_deg_le M (S := Submodule.comap ((levelProd M b b').flip Y)
    ((levelSum M (tensorObj b b')).deg (m + n))) (fun p x hx => ?_) hX
  refine levelSum_deg_le M (S := Submodule.comap (levelProd M b b' (levelIn M b p x))
    ((levelSum M (tensorObj b b')).deg (m + n))) (fun q y hy => ?_) hY
  rw [Submodule.mem_comap, levelProd_levelIn]
  exact (levelMul M p q).app_mem hx hy

theorem d_levelProd {b b' : A} {m : ℤ} {X : (levelSum M b).carrier} (Y : (levelSum M b').carrier)
    (hX : X ∈ (levelSum M b).deg m) :
    (levelSum M _).d (levelProd M b b' X Y) = levelProd M b b' ((levelSum M b).d X) Y +
      koszul R m • levelProd M b b' X ((levelSum M b').d Y) := by
  refine levelSum_deg_le M (S := LinearMap.eqLocus
    ((levelSum M _).d ∘ₗ (levelProd M b b').flip Y)
    ((levelProd M b b').flip Y ∘ₗ (levelSum M b).d +
      koszul R m • (levelProd M b b').flip ((levelSum M b').d Y))) (fun p x hx => ?_) hX
  refine LinearMap.congr_fun (levelSum_ext M
    (F := (levelSum M _).d ∘ₗ levelProd M b b' (levelIn M b p x))
    (G := levelProd M b b' ((levelSum M b).d (levelIn M b p x)) +
      koszul R m • (levelProd M b b' (levelIn M b p x) ∘ₗ (levelSum M b').d))
    fun q y => ?_) Y
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, d_levelIn,
    levelProd_levelIn]
  exact (levelMul M p q).d_app y hx

/-- **The product is natural.** -/
theorem levelProd_act {b b' c c' : A} {m r : ℤ} (φ : b ⟶ c) {ψ : b' ⟶ c'}
    {X : (levelSum M b).carrier} (Y : (levelSum M b').carrier)
    (hX : X ∈ (levelSum M b).deg m) (hψ : ψ ∈ homDeg b' c' r) :
    levelProd M c c' (levelAct M b c φ X) (levelAct M b' c' ψ Y) =
      koszul R (m * r) • levelAct M _ _ (tensorHom φ ψ) (levelProd M b b' X Y) := by
  refine levelSum_deg_le M (S := LinearMap.eqLocus
    ((levelProd M c c').flip (levelAct M b' c' ψ Y) ∘ₗ levelAct M b c φ)
    (koszul R (m * r) • (levelAct M _ _ (tensorHom φ ψ) ∘ₗ (levelProd M b b').flip Y)))
    (fun p x hx => ?_) hX
  refine LinearMap.congr_fun (levelSum_ext M
    (F := levelProd M c c' (levelAct M b c φ (levelIn M b p x)) ∘ₗ levelAct M b' c' ψ)
    (G := koszul R (m * r) •
      (levelAct M _ _ (tensorHom φ ψ) ∘ₗ levelProd M b b' (levelIn M b p x)))
    fun q y => ?_) Y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, levelAct_levelIn, levelProd_levelIn]
  exact extendApp_act (levelSeed M p q) φ y hx hψ

/-- The unit of a level, in the sum. -/
def levelGen (p : ℕ) (b : A) : (barLevel M p).obj b →ₗ[R] (levelSum M b).carrier :=
  levelIn M b p ∘ₗ levelUnit M p b

theorem levelGen_apply {p : ℕ} {b : A} (x : (barLevel M p).obj b) :
    levelGen M p b x = levelIn M b p (levelUnit M p b x) :=
  rfl

theorem levelGen_mem {p : ℕ} {b : A} {j : ℤ} {x : (barLevel M p).obj b}
    (hx : x ∈ (barLevel M p).deg b j) : levelGen M p b x ∈ (levelSum M b).deg j :=
  levelIn_mem M (levelUnit_mem M hx)

/-- A class in a level is the image of a unit. -/
theorem levelIn_symmClass {p : ℕ} {b a : A} (g : a ⟶ b) (x : (barLevel M p).obj a) :
    levelIn M b p (symmClass (barLevel M p) b a g x) = levelAct M a b g (levelGen M p a x) := by
  rw [levelGen_apply, levelAct_levelIn]
  exact congrArg _ (symmClass_eq_act (barLevel M p) g x)

/-- To prove a property of all elements of a level, prove it for images of units. -/
theorem barLevel_induction {p : ℕ} {b : A} {P : (levelSum M b).carrier → Prop} (h₀ : P 0)
    (h : ∀ {a : A} {r j : ℤ} {g : a ⟶ b} {x : (barLevel M p).obj a}, g ∈ homDeg a b r →
      x ∈ (barLevel M p).deg a j → P (levelAct M a b g (levelGen M p a x)))
    (hadd : ∀ s t, P s → P t → P (s + t)) (X : (barLevel M (p + 1)).obj b) :
    P (levelIn M b p X) :=
  symmInduced_induction (M := barLevel M p) (P := fun X => P (levelIn M b p X))
    (show P (levelIn M b p 0) by rw [map_zero]; exact h₀)
    (fun hg hx => by rw [levelIn_symmClass]; exact h hg hx)
    (fun s t hs ht =>
      (congrArg P ((levelIn M b p).map_add s t)).mpr (hadd _ _ hs ht)) X

/-- A submodule with the images of units of degree `n` in a level contains that level's elements
of degree `n`. -/
theorem barLevel_deg_le {p : ℕ} {b : A} {n : ℤ} {S : Submodule R (levelSum M b).carrier}
    (h : ∀ {a : A} {r j : ℤ} {g : a ⟶ b} {x : (barLevel M p).obj a}, g ∈ homDeg a b r →
      x ∈ (barLevel M p).deg a j → r + j = n → levelAct M a b g (levelGen M p a x) ∈ S)
    {X : (barLevel M (p + 1)).obj b} (hX : X ∈ (barLevel M (p + 1)).deg b n) :
    levelIn M b p X ∈ S :=
  symmInduced_deg_le (N := barLevel M p) (S := S.comap (levelIn M b p))
    (fun hg hx hn => (congrArg (· ∈ S) (levelIn_symmClass M _ _)).mpr (h hg hx hn)) hX

theorem levelAct_levelGen {p : ℕ} {a a' : A} {φ : a ⟶ a'} (hφ : Symm φ)
    (x : (barLevel M p).obj a) :
    levelAct M a a' φ (levelGen M p a x) = levelGen M p a' ((barLevel M p).act φ x) := by
  rw [levelGen_apply, levelGen_apply, levelAct_levelIn, levelUnit_act M hφ]

theorem levelBoundary_levelGen_zero {b : A} (x : (barLevel M 0).obj b) :
    levelBoundary M b (levelGen M 0 b x) = 0 :=
  levelBoundary_zero M _

theorem levelBoundary_levelGen_succ {n : ℕ} {b : A} (x : (barLevel M (n + 1)).obj b) :
    levelBoundary M b (levelGen M (n + 1) b x) = levelIn M b n ((raiseBoundary M n).app b x) := by
  rw [levelGen_apply, levelBoundary_succ]
  simp [raiseBoundary]

theorem levelProd_levelGen {p q : ℕ} {a a' : A} (x : (barLevel M p).obj a)
    (y : (barLevel M q).obj a') :
    levelProd M a a' (levelGen M p a x) (levelGen M q a' y) =
      (levelSeed M p q).app a a' x y := by
  rw [levelGen_apply, levelGen_apply, levelProd_levelIn]
  exact extendPairing_symmUnit (levelSeed M p q) x y

theorem levelProd_levelGen_zero {a a' : A} (x : (barLevel M 0).obj a) (y : (barLevel M 0).obj a') :
    levelProd M a a' (levelGen M 0 a x) (levelGen M 0 a' y) =
      levelGen M 0 _ ((barLevel M 0).μ a a' (x ⊗ₜ y)) := by
  refine (levelProd_levelGen M (p := 0) (q := 0) x y).trans ?_
  rw [levelSeed]
  rfl

/-- **The product of two units** above level zero. -/
theorem levelProd_levelGen_eq {p q : ℕ} (h : p + q ≠ 0) {a a' : A} (x : (barLevel M p).obj a)
    (y : (barLevel M q).obj a') :
    levelProd M a a' (levelGen M p a x) (levelGen M q a' y) =
      levelRaise M _ (levelProd M a a' (levelBoundary M a (levelGen M p a x)) (levelGen M q a' y) +
        FaceComplex.sign R p • levelProd M a a' (levelGen M p a x)
          (levelBoundary M a' (levelGen M q a' y))) := by
  rw [levelProd_levelGen]
  match p, q, h with
  | 0, 0, h => exact absurd rfl h
  | 0, q + 1, _ =>
    rw [levelBoundary_levelGen_zero, map_zero, LinearMap.zero_apply, zero_add,
      levelBoundary_levelGen_succ, levelGen_apply, levelProd_levelIn, levelSeed]
    simp only [FaceComplex.sign, pow_zero, one_smul]
    rfl
  | p + 1, 0, _ =>
    rw [levelBoundary_levelGen_zero, map_zero, smul_zero, add_zero,
      levelBoundary_levelGen_succ, levelGen_apply, levelProd_levelIn, levelSeed]
    rfl
  | p + 1, q + 1, _ =>
    rw [levelBoundary_levelGen_succ, levelBoundary_levelGen_succ, levelGen_apply, levelGen_apply,
      levelProd_levelIn, levelProd_levelIn, levelSeed]
    rfl

theorem levelAugment_mem {b : A} {m : ℤ} {X : (levelSum M b).carrier}
    (hX : X ∈ (levelSum M b).deg m) : levelAugment M b X ∈ M.deg b m :=
  levelSum_deg_le M (S := (M.deg b m).comap (levelAugment M b)) (fun n x hx => by
    rw [Submodule.mem_comap]
    rcases n with _ | n
    · rw [levelAugment_zero]; exact (barFace M 0 0).app_mem hx
    · rw [levelAugment_succ]; exact zero_mem _) hX

theorem levelAugment_levelGen_succ {n : ℕ} {b : A} (x : (barLevel M (n + 1)).obj b) :
    levelAugment M b (levelGen M (n + 1) b x) = 0 :=
  levelAugment_succ M n _

/-- **The product lifts the pairing of `M`.** -/
theorem levelAugment_levelProd {b b' : A} (X : (levelSum M b).carrier)
    (Y : (levelSum M b').carrier) :
    levelAugment M _ (levelProd M b b' X Y) =
      M.μ b b' (levelAugment M b X ⊗ₜ levelAugment M b' Y) := by
  refine LinearMap.congr_fun (levelSum_ext M
    (F := levelAugment M _ ∘ₗ (levelProd M b b').flip Y)
    (G := M.μ b b' ∘ₗ (TensorProduct.mk R _ _).flip (levelAugment M b' Y) ∘ₗ levelAugment M b)
    fun p x => ?_) X
  refine LinearMap.congr_fun (levelSum_ext M
    (F := levelAugment M _ ∘ₗ levelProd M b b' (levelIn M b p x))
    (G := M.μ b b' ∘ₗ TensorProduct.mk R _ _ (levelAugment M b (levelIn M b p x)) ∘ₗ
      levelAugment M b') fun q y => ?_) Y
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  refine barLevel_induction M (P := fun X =>
    levelAugment M _ (levelProd M b b' X (levelIn M b' q y)) =
      M.μ b b' (levelAugment M b X ⊗ₜ levelAugment M b' (levelIn M b' q y))) (by simp)
    (fun {a r j g x} hg hx => ?_)
    (fun s t h h' => by simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, h, h']) x
  refine barLevel_induction M (P := fun Y =>
    levelAugment M _ (levelProd M b b' (levelAct M a b g (levelGen M p a x)) Y) =
      M.μ b b' (levelAugment M b (levelAct M a b g (levelGen M p a x)) ⊗ₜ levelAugment M b' Y))
    (by simp) (fun {a' r' i g' y} hg' hy => ?_)
    (fun s t h h' => by simp only [map_add, TensorProduct.tmul_add, h, h']) y
  rw [levelProd_act M g _ (levelGen_mem M hx) hg', map_smul, levelAugment_act, levelAugment_act,
    levelAugment_act, M.μ_act g _ (levelAugment_mem M (levelGen_mem M hx)) hg',
    negOnePow_smul (R := R)]
  congr 2
  match p, q with
  | 0, 0 =>
    refine (congrArg _ (levelProd_levelGen_zero M x y)).trans
      ((levelAugment_levelBase M _).trans ?_)
    exact congrArg (M.μ a a') (congrArg₂ (· ⊗ₜ ·) (levelAugment_levelBase M x).symm
      (levelAugment_levelBase M y).symm)
  | 0, q + 1 =>
    rw [levelProd_levelGen_eq M (by omega), levelAugment_levelRaise, levelAugment_levelGen_succ,
      TensorProduct.tmul_zero, map_zero]
  | p + 1, _ =>
    rw [levelProd_levelGen_eq M (by omega), levelAugment_levelRaise, levelAugment_levelGen_succ,
      TensorProduct.zero_tmul, map_zero]

/-- If products of units of levels `p`, `q` lie in one level, so do all products of those
levels. -/
theorem levelProd_mem_range {n p q : ℕ}
    (h : ∀ {a a' : A} (x : (barLevel M p).obj a) (y : (barLevel M q).obj a'),
      ∃ w, levelProd M a a' (levelGen M p a x) (levelGen M q a' y) = levelGen M n _ w)
    {b b' : A} (X : (barLevel M (p + 1)).obj b) (Y : (barLevel M (q + 1)).obj b') :
    levelProd M b b' (levelIn M b p X) (levelIn M b' q Y) ∈
      LinearMap.range (levelIn M (tensorObj b b') n) := by
  refine barLevel_induction M (P := fun X => levelProd M b b' X (levelIn M b' q Y) ∈
    LinearMap.range (levelIn M (tensorObj b b') n)) (by simp) (fun {a r j g x} hg hx => ?_)
    (fun s t hs ht => by rw [map_add, LinearMap.add_apply]; exact add_mem hs ht) X
  refine barLevel_induction M (P := fun Y => levelProd M b b'
    (levelAct M a b g (levelGen M p a x)) Y ∈ LinearMap.range (levelIn M (tensorObj b b') n))
    (by simp) (fun {a' r' i g' y} hg' hy => ?_)
    (fun s t hs ht => by rw [map_add]; exact add_mem hs ht) Y
  obtain ⟨w, hw⟩ := h x y
  rw [levelProd_act M g _ (levelGen_mem M hx) hg', hw, levelGen_apply, levelAct_levelIn]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- A product of units is a unit. -/
theorem exists_levelProd_levelGen : ∀ (n p q : ℕ), p + q = n → ∀ {a a' : A}
    (x : (barLevel M p).obj a) (y : (barLevel M q).obj a'),
    ∃ w, levelProd M a a' (levelGen M p a x) (levelGen M q a' y) = levelGen M n _ w := by
  intro n
  induction n with
  | zero =>
    intro p q h a a' x y
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    exact ⟨_, levelProd_levelGen_zero M x y⟩
  | succ n ih =>
    intro p q h a a' x y
    rw [levelProd_levelGen_eq M (by omega)]
    suffices hc : levelProd M a a' (levelBoundary M a (levelGen M p a x)) (levelGen M q a' y) +
        FaceComplex.sign R p • levelProd M a a' (levelGen M p a x)
          (levelBoundary M a' (levelGen M q a' y)) ∈
        LinearMap.range (levelIn M (tensorObj a a') n) by
      obtain ⟨w, hw⟩ := hc
      exact ⟨w, by rw [← hw, levelRaise_levelIn, levelGen_apply]⟩
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rcases p with _ | p
      · rw [levelBoundary_levelGen_zero, map_zero, LinearMap.zero_apply]; exact zero_mem _
      · rw [levelBoundary_levelGen_succ, levelGen_apply]
        exact levelProd_mem_range M (fun x y => ih p q (by omega) x y) _ _
    · rcases q with _ | q
      · rw [levelBoundary_levelGen_zero, map_zero]; exact zero_mem _
      · rw [levelBoundary_levelGen_succ, levelGen_apply]
        exact levelProd_mem_range M (fun x y => ih p q (by omega) x y) _ _

/-- The product of levels `p` and `q` lies in level `p + q`. -/
theorem levelProd_levelIn_mem_range {p q : ℕ} {b b' : A} (X : (barLevel M (p + 1)).obj b)
    (Y : (barLevel M (q + 1)).obj b') :
    levelProd M b b' (levelIn M b p X) (levelIn M b' q Y) ∈
      LinearMap.range (levelIn M (tensorObj b b') (p + q)) :=
  levelProd_mem_range M (fun x y => exists_levelProd_levelGen M (p + q) p q rfl x y) X Y

/-- **The product commutes with `δ`.** -/
theorem levelBoundary_levelProd {p q : ℕ} {b b' : A} (X : (barLevel M (p + 1)).obj b)
    (Y : (barLevel M (q + 1)).obj b') :
    levelBoundary M _ (levelProd M b b' (levelIn M b p X) (levelIn M b' q Y)) =
      levelProd M b b' (levelBoundary M b (levelIn M b p X)) (levelIn M b' q Y) +
        FaceComplex.sign R p • levelProd M b b' (levelIn M b p X)
          (levelBoundary M b' (levelIn M b' q Y)) := by
  obtain ⟨n, hn⟩ : ∃ n, p + q = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p q b b' with | _ n ih => ?_
  refine barLevel_induction M (P := fun X =>
    levelBoundary M _ (levelProd M b b' X (levelIn M b' q Y)) =
      levelProd M b b' (levelBoundary M b X) (levelIn M b' q Y) +
        FaceComplex.sign R p • levelProd M b b' X (levelBoundary M b' (levelIn M b' q Y)))
    (by simp) (fun {a r j g x} hg hx => ?_) (fun s t h h' => by
      simp only [map_add, LinearMap.add_apply, smul_add, h, h']; abel) X
  refine barLevel_induction M (P := fun Y =>
    levelBoundary M _ (levelProd M b b' (levelAct M a b g (levelGen M p a x)) Y) =
      levelProd M b b' (levelBoundary M b (levelAct M a b g (levelGen M p a x))) Y +
        FaceComplex.sign R p • levelProd M b b' (levelAct M a b g (levelGen M p a x))
          (levelBoundary M b' Y))
    (by simp) (fun {a' r' i g' y} hg' hy => ?_) (fun s t h h' => by
      simp only [map_add, smul_add, h, h']; abel) Y
  rw [levelBoundary_act, levelBoundary_act, levelProd_act M g _ (levelGen_mem M hx) hg',
    levelProd_act M g _ (levelBoundary_mem M (levelGen_mem M hx)) hg',
    levelProd_act M g _ (levelGen_mem M hx) hg']
  simp only [map_smul, levelBoundary_act]
  rw [smul_comm (FaceComplex.sign R p), ← smul_add]
  congr 1
  rw [← map_smul (levelAct M _ _ _), ← map_add]
  congr 1
  rcases Nat.eq_zero_or_pos (p + q) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [levelProd_levelGen_zero, levelBoundary_levelGen_zero, levelBoundary_levelGen_zero,
      levelBoundary_levelGen_zero]
    simp
  rw [levelProd_levelGen_eq M (by omega), levelBoundary_levelRaise]
  have hε : levelAugment M _ (levelProd M a a' (levelBoundary M a (levelGen M p a x))
        (levelGen M q a' y) + FaceComplex.sign R p • levelProd M a a' (levelGen M p a x)
        (levelBoundary M a' (levelGen M q a' y))) = 0 := by
    simp [levelAugment_levelProd, levelAugment_levelBoundary]
  have hl : levelBoundary M _ (levelProd M a a' (levelBoundary M a (levelGen M p a x))
      (levelGen M q a' y)) = -(FaceComplex.sign R p • levelProd M a a'
        (levelBoundary M a (levelGen M p a x)) (levelBoundary M a' (levelGen M q a' y))) := by
    rcases p with _ | p
    · simp [levelBoundary_levelGen_zero]
    · have hdd := levelBoundary_levelBoundary M (levelGen M (p + 1) a x)
      rw [levelBoundary_levelGen_succ] at hdd ⊢
      rw [levelGen_apply, ih (p + q) (by omega) _ _ rfl, hdd]
      simp [FaceComplex.sign, pow_succ]
  have hr : levelBoundary M _ (levelProd M a a' (levelGen M p a x)
      (levelBoundary M a' (levelGen M q a' y))) = levelProd M a a'
        (levelBoundary M a (levelGen M p a x)) (levelBoundary M a' (levelGen M q a' y)) := by
    rcases q with _ | q
    · simp [levelBoundary_levelGen_zero]
    · have hdd := levelBoundary_levelBoundary M (levelGen M (q + 1) a' y)
      rw [levelBoundary_levelGen_succ] at hdd ⊢
      rw [levelGen_apply, ih (p + q) (by omega) _ _ rfl, hdd]
      simp
  rw [hε, map_zero, sub_zero, map_add (levelBoundary M _), map_smul (levelBoundary M _), hl, hr]
  simp

/-- **The product is associative.** -/
theorem levelProd_assoc {b b' b'' : A} (X : (levelSum M b).carrier)
    (Y : (levelSum M b').carrier) (Z : (levelSum M b'').carrier) :
    levelAct M _ _ (associator b b' b'').hom
        (levelProd M _ b'' (levelProd M b b' X Y) Z) =
      levelProd M b _ X (levelProd M b' b'' Y Z) := by
  suffices main : ∀ (n p q r : ℕ), p + q + r = n → ∀ (b b' b'' : A)
      (X : (barLevel M (p + 1)).obj b) (Y : (barLevel M (q + 1)).obj b')
      (Z : (barLevel M (r + 1)).obj b''),
      levelAct M _ _ (associator b b' b'').hom (levelProd M _ b''
        (levelProd M b b' (levelIn M b p X) (levelIn M b' q Y)) (levelIn M b'' r Z)) =
      levelProd M b _ (levelIn M b p X)
        (levelProd M b' b'' (levelIn M b' q Y) (levelIn M b'' r Z)) by
    refine LinearMap.congr_fun (levelSum_ext M
      (F := levelAct M _ _ (associator b b' b'').hom ∘ₗ (levelProd M _ b'').flip Z ∘ₗ
        (levelProd M b b').flip Y)
      (G := (levelProd M b _).flip (levelProd M b' b'' Y Z)) fun p x => ?_) X
    refine LinearMap.congr_fun (levelSum_ext M
      (F := levelAct M _ _ (associator b b' b'').hom ∘ₗ (levelProd M _ b'').flip Z ∘ₗ
        levelProd M b b' (levelIn M b p x))
      (G := levelProd M b _ (levelIn M b p x) ∘ₗ (levelProd M b' b'').flip Z) fun q y => ?_) Y
    exact LinearMap.congr_fun (levelSum_ext M
      (F := levelAct M _ _ (associator b b' b'').hom ∘ₗ
        levelProd M _ b'' (levelProd M b b' (levelIn M b p x) (levelIn M b' q y)))
      (G := levelProd M b _ (levelIn M b p x) ∘ₗ levelProd M b' b'' (levelIn M b' q y))
      fun r z => main _ p q r rfl b b' b'' x y z) Z
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro p q r hn b b' b'' X Y Z
  refine barLevel_induction M (P := fun X =>
    levelAct M _ _ (associator b b' b'').hom (levelProd M _ b''
        (levelProd M b b' X (levelIn M b' q Y)) (levelIn M b'' r Z)) =
      levelProd M b _ X (levelProd M b' b'' (levelIn M b' q Y) (levelIn M b'' r Z)))
    (by simp) (fun {a k j g x} hg hx => ?_)
    (fun s t h h' => by simp only [map_add, LinearMap.add_apply, h, h']) X
  refine barLevel_induction M (P := fun Y =>
    levelAct M _ _ (associator b b' b'').hom (levelProd M _ b''
        (levelProd M b b' (levelAct M a b g (levelGen M p a x)) Y) (levelIn M b'' r Z)) =
      levelProd M b _ (levelAct M a b g (levelGen M p a x))
        (levelProd M b' b'' Y (levelIn M b'' r Z)))
    (by simp) (fun {a' k' i g' y} hg' hy => ?_)
    (fun s t h h' => by simp only [map_add, LinearMap.add_apply, h, h']) Y
  refine barLevel_induction M (P := fun Z =>
    levelAct M _ _ (associator b b' b'').hom (levelProd M _ b''
        (levelProd M b b' (levelAct M a b g (levelGen M p a x))
          (levelAct M a' b' g' (levelGen M q a' y))) Z) =
      levelProd M b _ (levelAct M a b g (levelGen M p a x))
        (levelProd M b' b'' (levelAct M a' b' g' (levelGen M q a' y)) Z))
    (by simp) (fun {a'' k'' l g'' z} hg'' hz => ?_)
    (fun s t h h' => by simp only [map_add, h, h']) Z
  rw [levelProd_act M g _ (levelGen_mem M hx) hg', map_smul, LinearMap.smul_apply,
    levelProd_act M _ _ (levelProd_mem M (levelGen_mem M hx) (levelGen_mem M hy)) hg'',
    levelProd_act M g' _ (levelGen_mem M hy) hg'']
  simp only [map_smul]
  rw [levelProd_act M g _ (levelGen_mem M hx) (tensorHom_mem hg' hg''),
    ← levelAct_comp, associator_naturality, levelAct_comp, smul_smul, smul_smul, ← koszul_add,
    ← koszul_add]
  suffices units : levelAct M _ _ (associator a a' a'').hom (levelProd M _ a''
      (levelProd M a a' (levelGen M p a x) (levelGen M q a' y)) (levelGen M r a'' z)) =
      levelProd M a _ (levelGen M p a x)
        (levelProd M a' a'' (levelGen M q a' y) (levelGen M r a'' z)) by
    rw [units]
    congr 1
    exact koszul_congr ⟨0, by ring⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 0 ∧ r = 0 := by omega
    rw [levelProd_levelGen_zero, levelProd_levelGen_zero, levelProd_levelGen_zero,
      levelProd_levelGen_zero, levelAct_levelGen M (Symm.assoc a a' a'')]
    exact congrArg _ ((barLevel M 0).μ_assoc _ _ _)
  obtain ⟨w, hw⟩ := exists_levelProd_levelGen M _ p q rfl x y
  obtain ⟨v, hv⟩ := exists_levelProd_levelGen M _ q r rfl y z
  have δu : levelBoundary M _ (levelGen M (p + q) _ w) =
      levelProd M a a' (levelBoundary M a (levelGen M p a x)) (levelGen M q a' y) +
        FaceComplex.sign R p • levelProd M a a' (levelGen M p a x)
          (levelBoundary M a' (levelGen M q a' y)) :=
    (congrArg _ hw.symm).trans (levelBoundary_levelProd M _ _)
  have δv : levelBoundary M _ (levelGen M (q + r) _ v) =
      levelProd M a' a'' (levelBoundary M a' (levelGen M q a' y)) (levelGen M r a'' z) +
        FaceComplex.sign R q • levelProd M a' a'' (levelGen M q a' y)
          (levelBoundary M a'' (levelGen M r a'' z)) :=
    (congrArg _ hv.symm).trans (levelBoundary_levelProd M _ _)
  have h₁ : levelAct M _ _ (associator a a' a'').hom (levelProd M _ a''
      (levelProd M a a' (levelBoundary M a (levelGen M p a x)) (levelGen M q a' y))
      (levelGen M r a'' z)) = levelProd M a _ (levelBoundary M a (levelGen M p a x))
        (levelProd M a' a'' (levelGen M q a' y) (levelGen M r a'' z)) := by
    rcases p with _ | p
    · simp [levelBoundary_levelGen_zero]
    · rw [levelBoundary_levelGen_succ]
      exact ih (p + q + r) (by omega) p q r rfl _ _ _ _ _ _
  have h₂ : levelAct M _ _ (associator a a' a'').hom (levelProd M _ a''
      (levelProd M a a' (levelGen M p a x) (levelBoundary M a' (levelGen M q a' y)))
      (levelGen M r a'' z)) = levelProd M a _ (levelGen M p a x)
        (levelProd M a' a'' (levelBoundary M a' (levelGen M q a' y)) (levelGen M r a'' z)) := by
    rcases q with _ | q
    · simp [levelBoundary_levelGen_zero]
    · rw [levelBoundary_levelGen_succ]
      exact ih (p + q + r) (by omega) p q r rfl _ _ _ _ _ _
  have h₃ : levelAct M _ _ (associator a a' a'').hom (levelProd M _ a''
      (levelProd M a a' (levelGen M p a x) (levelGen M q a' y))
      (levelBoundary M a'' (levelGen M r a'' z))) = levelProd M a _ (levelGen M p a x)
        (levelProd M a' a'' (levelGen M q a' y) (levelBoundary M a'' (levelGen M r a'' z))) := by
    rcases r with _ | r
    · simp [levelBoundary_levelGen_zero]
    · rw [levelBoundary_levelGen_succ]
      exact ih (p + q + r) (by omega) p q r rfl _ _ _ _ _ _
  rw [hw, hv, levelProd_levelGen_eq M (by omega), levelProd_levelGen_eq M (by omega),
    ← levelRaise_act M (Symm.assoc a a' a''), δu, δv]
  congr 1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ← hw, ← hv, h₁, h₂, h₃,
    smul_add, smul_smul]
  simp only [FaceComplex.sign, pow_add]
  abel

/-- **The product is commutative.** -/
theorem levelProd_braiding : ∀ (p q : ℕ) {b b' : A} {m k : ℤ}
    {X : (barLevel M (p + 1)).obj b} {Y : (barLevel M (q + 1)).obj b'},
    X ∈ (barLevel M (p + 1)).deg b m → Y ∈ (barLevel M (q + 1)).deg b' k →
    levelAct M _ _ (braiding b b').hom (levelProd M b b' (levelIn M b p X) (levelIn M b' q Y)) =
      (FaceComplex.sign R (p * q) * koszul R (m * k)) •
        levelProd M b' b (levelIn M b' q Y) (levelIn M b p X) := by
  intro p q
  obtain ⟨n, hn⟩ : ∃ n, p + q = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p q with | _ n ih => ?_
  intro b b' m k X Y hX hY
  refine barLevel_deg_le M (S := LinearMap.eqLocus
    (levelAct M _ _ (braiding b b').hom ∘ₗ (levelProd M b b').flip (levelIn M b' q Y))
    ((FaceComplex.sign R (p * q) * koszul R (m * k)) •
      levelProd M b' b (levelIn M b' q Y))) (fun {a r j g x} hg hx hrj => ?_) hX
  refine barLevel_deg_le M (S := LinearMap.eqLocus
    (levelAct M _ _ (braiding b b').hom ∘ₗ levelProd M b b' (levelAct M a b g (levelGen M p a x)))
    ((FaceComplex.sign R (p * q) * koszul R (m * k)) •
      (levelProd M b' b).flip (levelAct M a b g (levelGen M p a x))))
    (fun {a' r' i g' y} hg' hy hri => ?_) hY
  show levelAct M _ _ (braiding b b').hom (levelProd M b b'
      (levelAct M a b g (levelGen M p a x)) (levelAct M a' b' g' (levelGen M q a' y))) =
    (FaceComplex.sign R (p * q) * koszul R (m * k)) • levelProd M b' b
      (levelAct M a' b' g' (levelGen M q a' y)) (levelAct M a b g (levelGen M p a x))
  rw [levelProd_act M g _ (levelGen_mem M hx) hg', levelProd_act M g' _ (levelGen_mem M hy) hg,
    map_smul, ← levelAct_comp, braiding_naturality hg hg', negOnePow_smul (R := R), map_smul,
    LinearMap.smul_apply, levelAct_comp, smul_smul, smul_smul, ← koszul_add]
  suffices units : levelAct M _ _ (braiding a a').hom
      (levelProd M a a' (levelGen M p a x) (levelGen M q a' y)) =
      (FaceComplex.sign R (p * q) * koszul R (j * i)) •
        levelProd M a' a (levelGen M q a' y) (levelGen M p a x) by
    rw [units, map_smul, smul_smul]
    subst hrj hri
    congr 1
    rw [mul_left_comm, mul_assoc, ← koszul_add, ← koszul_add]
    congr 1
    exact koszul_congr ⟨-(i * r), by ring⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [levelProd_levelGen_zero, levelProd_levelGen_zero, levelAct_levelGen M (Symm.braid a a'),
      (barLevel M 0).μ_braiding hx hy, negOnePow_smul (R := R), map_smul]
    simp [FaceComplex.sign]
  have h₁ : levelAct M _ _ (braiding a a').hom
      (levelProd M a a' (levelBoundary M a (levelGen M p a x)) (levelGen M q a' y)) =
      (FaceComplex.sign R (p * q) * koszul R (j * i) * FaceComplex.sign R q) •
        levelProd M a' a (levelGen M q a' y) (levelBoundary M a (levelGen M p a x)) := by
    rcases p with _ | p
    · simp [levelBoundary_levelGen_zero]
    · rw [levelBoundary_levelGen_succ, levelGen_apply,
        ih (p + q) (by omega) p q rfl ((raiseBoundary M p).app_mem hx) (levelUnit_mem M hy)]
      congr 1
      simp only [FaceComplex.sign]
      rw [Nat.succ_mul, pow_add, mul_right_comm _ _ ((-1 : R) ^ q),
        mul_assoc ((-1 : R) ^ (p * q)) ((-1 : R) ^ q), ← mul_pow, neg_one_mul, neg_neg, one_pow,
        mul_one]
  have h₂ : levelAct M _ _ (braiding a a').hom
      (levelProd M a a' (levelGen M p a x) (levelBoundary M a' (levelGen M q a' y))) =
      (FaceComplex.sign R (p * q) * koszul R (j * i) * FaceComplex.sign R p) •
        levelProd M a' a (levelBoundary M a' (levelGen M q a' y)) (levelGen M p a x) := by
    rcases q with _ | q
    · simp [levelBoundary_levelGen_zero]
    · rw [levelBoundary_levelGen_succ, levelGen_apply,
        ih (p + q) (by omega) p q rfl (levelUnit_mem M hx) ((raiseBoundary M q).app_mem hy)]
      congr 1
      simp only [FaceComplex.sign]
      rw [Nat.mul_succ, pow_add, mul_right_comm _ _ ((-1 : R) ^ p),
        mul_assoc ((-1 : R) ^ (p * q)) ((-1 : R) ^ p), ← mul_pow, neg_one_mul, neg_neg, one_pow,
        mul_one]
  rw [levelProd_levelGen_eq M (by omega), levelProd_levelGen_eq M (by omega),
    ← levelRaise_act M (Symm.braid a a'), ← map_smul (levelRaise M _)]
  congr 1
  rw [map_add, map_smul, h₁, h₂, smul_add, smul_smul, smul_smul,
    mul_comm (FaceComplex.sign R p) (_ * FaceComplex.sign R p), mul_assoc _ (FaceComplex.sign R p),
    show FaceComplex.sign R p * FaceComplex.sign R p = 1 by
      rw [FaceComplex.sign, ← mul_pow, neg_one_mul, neg_neg, one_pow], mul_one, add_comm]

end ChainFactorization.DerivedExtension
