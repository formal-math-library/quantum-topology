/-
Homomorphism data on the double delooping of `ℤ/4` whose composition and unit constraints and
whose naturality cells of `χ` are not zero.
-/
import Canon.Lemmas.Bicategory.DeloopFour

/-!
# The double delooping of `ℤ/4`: homomorphisms with non-zero constraints

The homomorphism `scale k` of `Canon.Lemmas.Bicategory.DeloopFourBase` has zero constraint
cells, and so the naturality cells of the tensor comparison `χ` of `homData` are zero.  Here:

* `scaleTw k i` multiplies 2-cells by `k` and has the unit constraint `H 1 ≅ 1` of value `i`
  and the composition constraint of value `-i`;
* `homDataTw k i w g d` are monoidal homomorphism data on it: the naturality cells of `χ` have
  value `i` (`homDataTw_χNat_val`), as the constraints force, and `ω = w`, `γ = g`, `δ = d`;
* (HTA1) from `monoidal p m` to `monoidal p' m'` is `w = kp - p' + i` (`hta1_tw_iff`) and
  (HTA2) is `g + d = w - km + m' - i` (`hta2_tw_iff`).

For `i = 0` these are the values of `homData k w g d`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The homomorphism of `Deloop` that multiplies 2-cells by `k`, with the unit constraint
`H 1 ≅ 1` of value `i` and the composition constraint of value `-i`. -/
def scaleTw (k i : ZMod 4) : Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := ()
  map₂ η := k * val η
  map₂_id _ := mul_zero k
  map₂_comp η θ := mul_add k (val η) (val θ)
  mapId _ := isoOf i
  mapComp _ _ := isoOf (-i)
  map₂_whisker_left _ _ _ η :=
    (by decide : ∀ i x : ZMod 4, x = -i + (x + - -i)) i (k * val η)
  map₂_whisker_right η _ :=
    (by decide : ∀ i x : ZMod 4, x = -i + (x + - -i)) i (k * val η)
  map₂_associator {a b c d} f g h := by
    cases a; cases b; cases c; cases d; cases f; cases g; cases h
    change @Eq (ZMod 4) _ _
    revert k i
    decide +kernel
  map₂_left_unitor {a b} f := by
    cases a; cases b; cases f
    change @Eq (ZMod 4) _ _
    revert k i
    decide +kernel
  map₂_right_unitor {a b} f := by
    cases a; cases b; cases f
    change @Eq (ZMod 4) _ _
    revert k i
    decide +kernel

/-- The strong transformation whose naturality cells all have value `n`, between two
homomorphisms into `Deloop` that have the same values on 2-cells and whose constraint cells
differ by `n`. -/
def twTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop) (n : ZMod 4)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = n + val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom + n = val (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := ()
  naturality _ := isoOf n
  naturality_naturality η := by
    change val (F.map₂ η) + n = n + val (G.map₂ η)
    rw [h₂ η, add_comm]
  naturality_id a := by
    change n + val (G.mapId a).hom = val (F.mapId a).hom + (0 + 0)
    rw [add_zero, add_zero]
    exact (hI a).symm
  naturality_comp f g := by
    change n + val (G.mapComp f g).hom =
      val (F.mapComp f g).hom + (0 + (n + (0 + (n + 0))))
    rw [← hC f g, add_zero, zero_add, zero_add]
    exact (by decide : ∀ n x : ZMod 4, n + (x + n) = x + (n + n)) n _

/-- The adjoint equivalence whose naturality cells have value `n`, with inverse the
transformation with the cells of value `-n` and with zero unit and counit. -/
def twEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop) (n : ZMod 4)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = n + val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom + n = val (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := twTrans F G n h₂ hI hC)
    (g := twTrans G F (-n) (fun η => (h₂ η).symm)
      (fun a => by rw [hI a, neg_add_cancel_left])
      fun f g => by rw [← hC f g, add_neg_cancel_right])
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ =>
      (by decide : ∀ n : ZMod 4, (0 : ZMod 4) + (0 + (n + (0 + (-n + 0)))) = 0 + 0 + 0) n)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ =>
      (by decide : ∀ n : ZMod 4, (0 : ZMod 4) + (0 + 0) = 0 + (-n + (0 + (n + 0))) + 0) n)

/-- Monoidal homomorphism data on `scaleTw k i`: the naturality cells of `χ` have value `i`,
`ι` is the identity, and `ω = w`, `γ = g`, `δ = d`. -/
def homDataTw (k i w g d : ZMod 4) : MonoidalHomomorphismData tensorUnit tensorUnit where
  toPseudofunctor := scaleTw k i
  χ := twEquiv _ _ i (fun η => (mul_add k (val η.1) (val η.2)).symm)
    (fun a => by
      obtain ⟨⟨⟩, ⟨⟩⟩ := a
      revert k i
      decide +kernel)
    fun {a b c} f g => by
      obtain ⟨⟨⟩, ⟨⟩⟩ := a
      obtain ⟨⟨⟩, ⟨⟩⟩ := b
      obtain ⟨⟨⟩, ⟨⟩⟩ := c
      obtain ⟨⟨⟩, ⟨⟩⟩ := f
      obtain ⟨⟨⟩, ⟨⟩⟩ := g
      revert k i
      decide +kernel
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf w
  ω_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    revert k i w
    decide +kernel
  γ _ := isoOf g
  γ_naturality {A A'} f := by
    cases A; cases A'; cases f
    revert k i g
    decide +kernel
  δ _ := isoOf d
  δ_naturality {A A'} f := by
    cases A; cases A'; cases f
    revert k i d
    decide +kernel

/-- The naturality cell of `χ` of `homDataTw` has value `i`. -/
theorem homDataTw_χNat_val (k i w g d : ZMod 4) :
    val ((homDataTw k i w g d).χNat (𝟙 pt) (𝟙 pt)).hom = i :=
  have core : ∀ i : ZMod 4, val ((homDataTw 0 i 0 0 0).χNat (𝟙 pt) (𝟙 pt)).hom = i := by
    decide +kernel
  core i

/-- The left side of (HTA1) for `homDataTw` has value `π′ - ω`. -/
theorem hta1Left_tw_val (p' k i w g d : ZMod 4) :
    val ((homDataTw k i w g d).hta1Left (pentagonator p') pt pt pt pt) = p' - w :=
  have core : ∀ p' k i w : ZMod 4,
      val ((homDataTw k i w 0 0).hta1Left (pentagonator p') pt pt pt pt) = p' - w := by
    decide +kernel
  core p' k i w

/-- The right side of (HTA1) for `homDataTw` has value `kπ + 2ω + i`. -/
theorem hta1Right_tw_val (p k i w g d : ZMod 4) :
    val ((homDataTw k i w g d).hta1Right (pentagonator p) pt pt pt pt) = k * p + 2 * w + i :=
  have core : ∀ p k i w : ZMod 4,
      val ((homDataTw k i w 0 0).hta1Right (pentagonator p) pt pt pt pt) =
        k * p + 2 * w + i := by
    decide +kernel
  core p k i w

/-- (HTA1) for `homDataTw` from `monoidal p m` to `monoidal p' m'` holds exactly when
`ω = kπ - π′ + i`. -/
theorem hta1_tw_iff (p m p' m' k i w g d : ZMod 4) :
    (homDataTw k i w g d).HTA1 (monoidal p m) (monoidal p' m') ↔ w = k * p - p' + i := by
  have key : (p' - w = k * p + 2 * w + i) ↔ w = k * p - p' + i := by
    revert p p' k i w
    decide
  refine ⟨fun h => key.1 ?_, fun h A B C D => ?_⟩
  · rw [← hta1Left_tw_val p' k i w g d, ← hta1Right_tw_val p k i w g d]
    exact congrArg val (h pt pt pt pt)
  · cases A; cases B; cases C; cases D
    exact (hta1Left_tw_val p' k i w g d).trans
      ((key.2 h).trans (hta1Right_tw_val p k i w g d).symm)

/-- The left side of (HTA2) for `homDataTw` has value `μ′ + ω - γ - δ + 2i`. -/
theorem hta2Left_tw_val (l' m' r' k i w g d : ZMod 4) :
    val ((homDataTw k i w g d).hta2Left (twoUnitors l' m' r') pt pt) =
      m' + w - g - d + 2 * i :=
  have core : ∀ m' i w g d : ZMod 4,
      val ((homDataTw 0 i w g d).hta2Left (twoUnitors 0 m' 0) pt pt) =
        m' + w - g - d + 2 * i := by
    decide +kernel
  core m' i w g d

/-- The right side of (HTA2) for `homDataTw` has value `kμ - i`. -/
theorem hta2Right_tw_val (l m r k i w g d : ZMod 4) :
    val ((homDataTw k i w g d).hta2Right (twoUnitors l m r) pt pt) = k * m - i :=
  have core : ∀ m k i : ZMod 4,
      val ((homDataTw k i 0 0 0).hta2Right (twoUnitors 0 m 0) pt pt) = k * m - i := by
    decide +kernel
  core m k i

/-- (HTA2) for `homDataTw` from `monoidal p m` to `monoidal p' m'` holds exactly when
`γ + δ = ω - kμ + μ′ - i`. -/
theorem hta2_tw_iff (p m p' m' k i w g d : ZMod 4) :
    (homDataTw k i w g d).HTA2 (monoidal p m) (monoidal p' m') ↔
      g + d = w - k * m + m' - i := by
  have key : (m' + w - g - d + 2 * i = k * m - i) ↔ g + d = w - k * m + m' - i := by
    revert m m' k i w g d
    decide
  refine ⟨fun h => key.1 ?_, fun h A B => ?_⟩
  · rw [← hta2Left_tw_val p' m' p' k i w g d, ← hta2Right_tw_val p m p k i w g d]
    exact congrArg val (h pt pt)
  · cases A; cases B
    exact (hta2Left_tw_val p' m' p' k i w g d).trans
      ((key.2 h).trans (hta2Right_tw_val p m p k i w g d).symm)

end CategoryTheory.Bicategory.DeloopFour
