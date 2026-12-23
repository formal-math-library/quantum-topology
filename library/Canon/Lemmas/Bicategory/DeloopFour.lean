/-
The double delooping of `ℤ/4` as a family of symmetric monoidal bicategories, with the
homomorphism and transformation data between its members and the value of every axiom.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalTransformation
import Canon.Lemmas.Bicategory.DeloopFourData

/-!
# The double delooping of `ℤ/4`

`Deloop` is the bicategory with one object, one 1-cell and the elements of `ℤ/4` as 2-cells,
composed by addition. Every coherence cell of a symmetric monoidal structure on it, and of a
homomorphism or a transformation between two such structures, is an element of `ℤ/4`, and every
axiom is a linear equation between these elements. The equations are found by evaluation:

* structures: the unit axioms hold exactly when `λ⁻¹ = π` and `ρ⁻¹ = π` (`unitPrism₂_iff`,
  `unitPrism₃_iff`); the shuffle axioms exactly when `2π = R - S` (`shuffleTwoTwo_iff`); the
  syllepsis axioms exactly when `σ = -(R + S)` (`compatR_iff`, `compatS_iff`). The structures
  `symmetric p l m r y` have `π = p`, 2-unitors `l`, `m`, `r`, and `R = 2p + y`, `S = y`;
  `symmetricOver p m y` is the one over `monoidal p m`, with `λ⁻¹ = ρ⁻¹ = p`.
* homomorphism data `(k; ω, γ, δ, u) = (k; w, g, d, v)` on `scale k`, multiplication by `k`,
  from `symmetricOver p m y` to `symmetricOver p' m' y'`: (HTA1) is `w = kp - p'`
  (`hta1_iff`), (HTA2) is `g + d = w - km + m'` (`hta2_iff`), (BHA1) is
  `v = k(2p + y) - (2p' + y') - w` (`bha1_iff`), (BHA2) is `v = ky - y' + w` (`bha2_iff`), and
  (SHA1) is `2v = 2(k(p + y) + p' + y')` (`sha1Left_val`, `sha1Right_val`). The two sides of
  each axiom are evaluated separately (`hta1Left_val`, `bha1a_val`, …).
* transformation data `(Π, M) = (q, e)` on the identity transformation of `scale k`: (MBTA1)
  is `w = w'`, (MBTA2) is `e - q = g' - g`, (MBTA3) is `e - q = d - d'` (`mbta1_iff`,
  `mbta2_iff`, `mbta3_iff`).
* `scale k` is a biequivalence exactly when `k` is `1` or `3` (`scale_isBiequivalence_iff`),
  and there is a transformation from `scale k` to `scale k'` only if `k = k'`
  (`eq_of_strongTrans`).

Signs are visible, since `1 ≠ -1` in `ℤ/4`, and the axioms are independent of each other where
`2` is not invertible.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The left side of (HTA1), the pasting of the target's pentagonator and three `ω`'s, has
value `π′ - ω`. -/
theorem hta1Left_val (p' k w g d : ZMod 4) :
    val ((homData k w g d).hta1Left (pentagonator p') pt pt pt pt) = p' - w :=
  have core : ∀ p' k w : ZMod 4,
      val ((homData k w 0 0).hta1Left (pentagonator p') pt pt pt pt) = p' - w := by
    decide +kernel
  core p' k w

/-- The right side of (HTA1), the pasting of the image of the source's pentagonator and two
`ω`'s, has value `kπ + 2ω`. -/
theorem hta1Right_val (p k w g d : ZMod 4) :
    val ((homData k w g d).hta1Right (pentagonator p) pt pt pt pt) = k * p + 2 * w :=
  have core : ∀ p k w : ZMod 4,
      val ((homData k w 0 0).hta1Right (pentagonator p) pt pt pt pt) = k * p + 2 * w := by
    decide +kernel
  core p k w

/-- (HTA1) from `monoidal p m` to `monoidal p' m'` holds exactly when `ω = kπ - π′`. -/
theorem hta1_iff (p m p' m' k w g d : ZMod 4) :
    (homData k w g d).HTA1 (monoidal p m) (monoidal p' m') ↔ w = k * p - p' := by
  have key : (p' - w = k * p + 2 * w) ↔ w = k * p - p' := by
    revert p p' k w
    decide
  refine ⟨fun h => key.1 ?_, fun h A B C D => ?_⟩
  · rw [← hta1Left_val p' k w g d, ← hta1Right_val p k w g d]
    exact congrArg val (h pt pt pt pt)
  · cases A; cases B; cases C; cases D
    exact (hta1Left_val p' k w g d).trans ((key.2 h).trans (hta1Right_val p k w g d).symm)

/-- The left side of (HTA2), the pasting of `δ`, `ω`, `γ` and the target's middle 2-unitor,
has value `μ′ + ω - γ - δ`. -/
theorem hta2Left_val (l' m' r' k w g d : ZMod 4) :
    val ((homData k w g d).hta2Left (twoUnitors l' m' r') pt pt) = m' + w - g - d :=
  have core : ∀ m' w g d : ZMod 4,
      val ((homData 0 w g d).hta2Left (twoUnitors 0 m' 0) pt pt) = m' + w - g - d := by
    decide +kernel
  core m' w g d

/-- The right side of (HTA2), the image of the source's middle 2-unitor, has value `kμ`. -/
theorem hta2Right_val (l m r k w g d : ZMod 4) :
    val ((homData k w g d).hta2Right (twoUnitors l m r) pt pt) = k * m :=
  have core : ∀ m k : ZMod 4,
      val ((homData k 0 0 0).hta2Right (twoUnitors 0 m 0) pt pt) = k * m := by
    decide +kernel
  core m k

/-- (HTA2) from `monoidal p m` to `monoidal p' m'` holds exactly when
`γ + δ = ω - kμ + μ′`. -/
theorem hta2_iff (p m p' m' k w g d : ZMod 4) :
    (homData k w g d).HTA2 (monoidal p m) (monoidal p' m') ↔ g + d = w - k * m + m' := by
  have key : (m' + w - g - d = k * m) ↔ g + d = w - k * m + m' := by
    revert m m' k w g d
    decide
  refine ⟨fun h => key.1 ?_, fun h A B => ?_⟩
  · rw [← hta2Left_val p' m' p' k w g d, ← hta2Right_val p m p k w g d]
    exact congrArg val (h pt pt)
  · cases A; cases B
    exact (hta2Left_val p' m' p' k w g d).trans
      ((key.2 h).trans (hta2Right_val p m p k w g d).symm)

/-- `scale k` is a biequivalence exactly when `k` is invertible in `ℤ/4`: multiplication by `0`
or `2` is not faithful on 2-cells. -/
theorem scale_isBiequivalence_iff (k : ZMod 4) : (scale k).IsBiequivalence ↔ k = 1 ∨ k = 3 := by
  have h₂ : ∀ k : ZMod 4, ¬(k = 1 ∨ k = 3) → k * 2 = k * 0 := by decide
  have hinj : ∀ k : ZMod 4, k = 1 ∨ k = 3 → ∀ x y : ZMod 4, k * x = k * y → x = y := by
    decide
  have hsq : ∀ k : ZMod 4, k = 1 ∨ k = 3 → ∀ x : ZMod 4, k * (k * x) = x := by decide
  constructor
  · rintro ⟨-, h⟩
    have := h pt pt
    have inj : Function.Injective fun x : ZMod 4 => k * x :=
      ((scale k).mapFunctor pt pt).map_injective (X := 𝟙 pt) (Y := 𝟙 pt)
    by_contra hk
    exact absurd (inj (h₂ k hk)) (by decide)
  · intro hk
    refine ⟨fun c => ⟨pt, ⟨Bicategory.Equivalence.id c⟩⟩, fun a b => ?_⟩
    exact
      { faithful := ⟨fun {_ _ x y} h => hinj k hk x y h⟩
        full := ⟨fun {_ _} x => ⟨(show ZMod 4 from k * x), hsq k hk x⟩⟩
        essSurj := ⟨fun _ => ⟨(), ⟨Iso.refl _⟩⟩⟩ }

/-- A strong transformation from `scale k` to `scale k'` exists only if `k = k'`: its
naturality cell at the 1-cell commutes with the 2-cell `1`. -/
theorem eq_of_strongTrans {k k' : ZMod 4} (θ : Pseudofunctor.StrongTrans (scale k) (scale k')) :
    k = k' := by
  have h : k * 1 + val (θ.naturality (𝟙 pt)).hom = val (θ.naturality (𝟙 pt)).hom + k' * 1 :=
    θ.naturality_naturality (show (𝟙 pt : pt ⟶ pt) ⟶ 𝟙 pt from (1 : ZMod 4))
  rw [mul_one, mul_one, add_comm] at h
  exact add_left_cancel h

/-- Every strong transformation between homomorphisms into `Deloop` is a pseudonatural
equivalence: the only 1-cell of `Deloop` is an equivalence. -/
theorem isPseudonaturalEquivalence {C : Type} [Bicategory.{0, 0} C] {F G : C ⥤ᵖ Deloop}
    (θ : Pseudofunctor.StrongTrans F G) : θ.IsPseudonaturalEquivalence :=
  fun a => ⟨Bicategory.Equivalence.id (F.obj a), rfl⟩

end CategoryTheory.Bicategory.DeloopFour
