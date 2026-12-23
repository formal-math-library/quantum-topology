/-
The Pontryagin-Whitehead function is the fourth obstruction of a twisted lift.
-/
import Canon.Lemmas.ComplementaryLemmas.PontryaginWhitehead.Classes
import Canon.Lemmas.FurtherTheory.FourthInvariant.LineEntry
import Canon.Lemmas.FurtherTheory.FourthInvariant.TwistedLift
import Canon.Lemmas.ModularExtension.SpinModular
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided

/-!
# The Pontryagin-Whitehead function and the fourth obstruction

Let `(ω, c)` be an abelian 3-cocycle on a finite abelian group `A` with values in `k^×`, such that
only the identity pairs trivially with all of `A`.  The graded vector spaces with this associator
and this braiding are a non-degenerate braided fusion category `C`, whose invertible objects are
the lines of the elements of `A`.  A 2-cocycle `L` of a group `G` with values in `A` twists the
trivial lift `G → Aut^br(C)`.

## Main results

* `ComplementaryLemmas.PontryaginWhitehead.exists_unitsOfCocycle₄_eq`: the inverse of the
  Pontryagin-Whitehead function at `L`, as a cocycle with values in the units of the field.
* `ComplementaryLemmas.PontryaginWhitehead.isFourthObstruction_lift`: its class is the fourth obstruction
  of the twisted lift.
-/

noncomputable section

namespace ComplementaryLemmas.PontryaginWhitehead

open CategoryTheory MonoidalCategory groupCohomology TensorCat VecG FurtherTheory.FourthInvariant

attribute [local instance] subsingleton_single nonempty_single subsingleton_tensor nonempty_tensor

universe w t v

variable {k : Type w} [Field k] {A : Type v} [CommGroup A] {ζ : mulAbelianCocycles₃ A kˣ}

section Entries

/-- The entry of the associator of three lines. -/
theorem hasEntry_associator (a b d : A) :
    HasEntry (α_ (single k (mulAbelianCocycles₃.toCocycle ζ) a) (single k _ b) (single k _ d)).hom
      (ζ.1.1 a b d : k) := fun p q => by
  rw [associator_hom_eq]
  exact hasEntry_mono (fun _ => rfl) p q

/-- The entry of the inverse associator of three lines. -/
theorem hasEntry_associator_inv (a b d : A) :
    HasEntry (α_ (single k (mulAbelianCocycles₃.toCocycle ζ) a) (single k _ b) (single k _ d)).inv
      ((ζ.1.1 a b d)⁻¹ : kˣ) := fun p q => by
  rw [associator_inv_eq]
  exact hasEntry_mono (fun _ => rfl) p q

/-- The entry of the inverse braiding of two lines. -/
theorem hasEntry_braiding_inv (a b : A) :
    HasEntry (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) a) (single k _ b)).inv
      ((ζ.1.2 a b)⁻¹ : kˣ) := fun p q => by
  rw [braiding_inv_eq]
  exact hasEntry_mono (fun _ => rfl) p q

/-- The identification of two products of lines has the entry 1. -/
theorem hasEntry_lineIso {a b d e : A} (h : a * b = d * e) :
    HasEntry (lineIso k (mulAbelianCocycles₃.toCocycle ζ) h).hom (1 : kˣ) := fun p q => by
  simp only [lineIso, monoIso]
  exact hasEntry_mono (fun _ => rfl) p q

/-- Five identifications of products of lines commute up to the associators and the braiding. -/
theorem lineIso_pentagon_braiding {a b c d e f g i j l : A} (h₁ : a * b = d * e)
    (h₂ : d * c = f * g) (h₃ : b * c = i * j) (h₄ : a * i = f * l) (h₅ : l * j = g * e) :
    (α_ _ _ _).inv ≫ (lineIso k (mulAbelianCocycles₃.toCocycle ζ) h₁).hom ▷ single k _ c ≫
        (α_ _ _ _).hom ≫ single k _ d ◁ (β_ (single k _ c) (single k _ e)).inv ≫
          (α_ _ _ _).inv ≫ (lineIso k _ h₂).hom ▷ single k _ e ≫ (α_ _ _ _).hom =
      (((ζ.1.2 c e * (ζ.1.1 f l j / ζ.1.1 a i j) * (ζ.1.1 d c e / ζ.1.1 f g e) *
          (ζ.1.1 a b c / ζ.1.1 d e c))⁻¹ : kˣ) : k) •
        (single k _ a ◁ (lineIso k _ h₃).hom ≫ (α_ _ _ _).inv ≫
          (lineIso k _ h₄).hom ▷ single k _ j ≫ (α_ _ _ _).hom ≫
            single k _ f ◁ (lineIso k _ h₅).hom) := by
  refine HasEntry.ext ((hasEntry_associator_inv _ _ _).comp ((hasEntry_lineIso h₁).whiskerRight.comp
      ((hasEntry_associator _ _ _).comp ((hasEntry_braiding_inv _ _).whiskerLeft.comp
        ((hasEntry_associator_inv _ _ _).comp ((hasEntry_lineIso h₂).whiskerRight.comp
          (hasEntry_associator _ _ _)))))))
    (((hasEntry_lineIso h₃).whiskerLeft.comp ((hasEntry_associator_inv _ _ _).comp
      ((hasEntry_lineIso h₄).whiskerRight.comp ((hasEntry_associator _ _ _).comp
        (hasEntry_lineIso h₅).whiskerLeft)))).smul _) ?_
  simp only [← Units.val_mul]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one]
  abel

end Entries

/-- The law of a 2-cocycle, with names for the products. -/
theorem cocycle_law {G : Type t} [Group G] {L : (Fin 2 → G) → A}
    (hL : mulAutCoboundary (1 : G →* MulAut A) 2 L = 1) {g h l gh hl : G} (p : g * h = gh)
    (q : h * l = hl) : L ![gh, l] * L ![g, h] = L ![g, hl] * L ![h, l] := by
  subst p q
  rw [mul_comm, coboundary_two_eq_one_iff.1 hL, mul_comm]

variable [Finite A] {G : Type (max w t)} [Group G] {L : (Fin 2 → G) → A}
  (hL : mulAutCoboundary (1 : G →* MulAut A) 2 L = 1)

variable (ζ) in
/-- The lines of the values of a 2-cocycle. -/
def lineCocycle :
    @LineCocycle k _ (FinTensorCat.vecG k (mulAbelianCocycles₃.toCocycle ζ)) G _ where
  line g h := single k (mulAbelianCocycles₃.toCocycle ζ) (L ![g, h])
  isInvertible _ _ := isInvertible_single _ _
  iso p q := lineIso k (mulAbelianCocycles₃.toCocycle ζ) (cocycle_law hL p q)

variable {ν : (A → A → A → kˣ) → (A → A → kˣ) → ((Fin 2 → G) → A) → (Fin 4 → G) → kˣ}
  (hν : ∀ ω c L f g h k, ν ω c L ![f, g, h, k] = c (L ![f, g]) (L ![h, k]) *
    (ω (L ![f, g * h * k]) (L ![g * h, k]) (L ![g, h]) /
      ω (L ![f * g * h, k]) (L ![f, g * h]) (L ![g, h])) *
    (ω (L ![f * g, h * k]) (L ![f, g]) (L ![h, k]) /
      ω (L ![f, g * h * k]) (L ![g, h * k]) (L ![h, k])) *
    (ω (L ![f * g * h, k]) (L ![f * g, h]) (L ![f, g]) /
      ω (L ![f * g, h * k]) (L ![h, k]) (L ![f, g])))

include hν hL in
omit [Finite A] in
/-- The inverse of the value at a 2-cocycle, as a cocycle with values in the units of the field. -/
theorem exists_unitsOfCocycle₄_eq : ∃ x : cocycles (trivialUnitsModule.{w, t} k G) 4,
    unitsOfCocycle₄ x = fun f g h l => (ν ζ.1.1 ζ.1.2 L ![f, g, h, l])⁻¹ := by
  have hd : inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 4 (trivialUnitsCochain₄
      fun f g h l => (ν ζ.1.1 ζ.1.2 L ![f, g, h, l])⁻¹) = 0 := funext fun v => by
    have h := congrFun (coboundary_eq_one hν ζ.2 hL) ![v 0, v 1, v 2, v 3, v 4]
    rw [coboundary_four_apply, Pi.one_apply] at h
    rw [d_trivialUnitsCochain₄]
    refine congrArg (fun a : kˣ => ULift.up (Additive.ofMul a)) (Eq.trans ?_ (inv_eq_one.2 h))
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  refine ⟨cocyclesMk (trivialUnitsCochain₄ _) hd, funext fun f => funext fun g =>
    funext fun h => funext fun l => ?_⟩
  rw [unitsOfCocycle₄, iCocycles_mk]
  rfl

include hν in
/-- **The Pontryagin-Whitehead function is the fourth obstruction of a twisted lift.**  The trivial
lift of `G` to the braided autoequivalences of the pointed category of `(ω, c)`, twisted by the
2-cocycle `L` of invertible objects, has as its fourth obstruction the class of the inverse of the
4-cocycle `ν ω c L`. -/
theorem isFourthObstruction_lift
    (hζ : ∀ a : A, (∀ b : A, ζ.1.2 a b * ζ.1.2 b a = 1) → a = 1)
    (x : cocycles (trivialUnitsModule.{w, t} k G) 4)
    (hx : unitsOfCocycle₄ x = fun f g h l => (ν ζ.1.1 ζ.1.2 L ![f, g, h, l])⁻¹) :
    letI : BraidedCategory (FinTensorCat.vecG k (mulAbelianCocycles₃.toCocycle ζ)).carrier :=
      inferInstanceAs (BraidedCategory (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
    letI : IsSemisimple (FinTensorCat.vecG k (mulAbelianCocycles₃.toCocycle ζ)).carrier :=
      (VecG.isFusion (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)).toIsMultifusion.toIsSemisimple
    IsFourthObstruction.{w, w, max 1 v, t} (lineCocycle ζ hL).lift (π _ 4 x) := by
  let : BraidedCategory (FinTensorCat.vecG k (mulAbelianCocycles₃.toCocycle ζ)).carrier :=
    inferInstanceAs (BraidedCategory (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
  let : IsSemisimple (FinTensorCat.vecG k (mulAbelianCocycles₃.toCocycle ζ)).carrier :=
    (VecG.isFusion (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)).toIsMultifusion.toIsSemisimple
  refine (lineCocycle ζ hL).isFourthObstruction_lift
    ⟨VecG.isFusion, VecG.hasTrivialMugerCenter hζ⟩ x ?_
  intro g h l n gh hl ln ghl hln p₁ p₂ p₃ p₄ p₅ p₆ p₇
  have hx' := congrFun (congrFun (congrFun (congrFun hx g) h) l) n
  rw [hν, p₁, p₂, p₃, p₄, p₆] at hx'
  refine (lineIso_pentagon_braiding (ζ := ζ) (cocycle_law hL p₄ p₃) (cocycle_law hL p₁ p₇)
    (cocycle_law hL p₁ p₂) (cocycle_law hL p₅ p₆) (cocycle_law hL p₂ p₃)).trans ?_
  exact congrArg (fun r : kˣ => (r : k) • _) hx'.symm

end ComplementaryLemmas.PontryaginWhitehead

end
