/-
The end of crossed relations with its Hopf algebra structure.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedRelation.Category

/-!
# The end of crossed relations

The end of `X ⊗ X*` among crossed relations over a commutative group consists of the pairs of a
degree and an element; the ribbon morphism multiplies the element by the degree.

* `CategoryTheory.AbelianCrossedRel.fullEnd`: the end with its Hopf algebra structure.
-/

open CategoryTheory MonoidalCategory RibbonCategory

namespace CategoryTheory.AbelianCrossedRel

variable {A : Type} [CommGroup A]

/-- The end: the pairs of a degree and an element, with the pointwise product, all pairs
`(d, 1)` as unit, the pairs of degree one as counit and the splittings of the degree as
coproduct. -/
def fullEnd (A : Type) [CommGroup A] : LyubashenkoEnd (AbelianCrossedRel A) where
  obj := fullObj A
  π := degreeGraph
  dinatural {X Y} f := by
    ext ⟨d, a⟩ ⟨y, x⟩
    simp
    constructor
    · rintro ⟨hd, h⟩
      refine ⟨a⁻¹ • y, ?_, (smul_inv_smul a y).symm, ?_⟩
      · rw [Y.deg_smul, f.deg_eq _ _ h, X.deg_smul]
        exact hd
      · rw [← f.val.invariant_iff (g := a) trivial, smul_inv_smul]
        exact h
    · rintro ⟨y', hd, rfl, h⟩
      exact ⟨(f.deg_eq _ _ h).symm.trans hd, f.val.invariant a trivial _ _ h⟩
  universal M g hg := by
    refine ⟨⟨⟨fun m (p : A × A) => (g (orbit p.1)).val.rel m (p.2, (1 : A)),
      fun a ha m p h => ?_⟩, fun m p h => ?_⟩, fun X => ?_, fun r hr => ?_⟩
    · obtain ⟨k, hk, e⟩ :=
        (wedge_determined g hg _ _ _ _).1 ((g (orbit p.1)).val.invariant a ha m _ h)
      change a * p.2 = k * (a * 1) at e
      rw [mul_one, mul_comm a] at e
      rwa [← mul_right_cancel e] at hk
    · have := (g (orbit p.1)).deg_eq _ _ h
      simpa using this
    · ext m ⟨x, y⟩
      rw [wedge_determined g hg]
      simp
    · ext m ⟨d, a⟩
      have e := congrArg (fun s : M ⟶ orbit d ⊗ (orbit d)ᘁ => s.val.rel m (a, (1 : A)))
        (hr (orbit d))
      simp at e
      exact e
  mul := ⟨⟨fun (p : (A × A) × A × A) (q : A × A) => p.1.1 = p.2.1 ∧ q = (p.2.1, p.1.2 * p.2.2),
      fun _ _ _ _ h => h⟩, fun _ _ _ => (mul_one _).symm⟩
  mul_π X := by
    ext ⟨⟨d, a⟩, e, b⟩ ⟨x, z⟩
    simp [smul_smul]
    aesop
  one := ⟨⟨fun _ (p : A × A) => p.2 = 1, fun _ _ _ _ h => h⟩, fun _ _ _ => rfl⟩
  one_π X := by
    ext ⟨⟩ ⟨x, y⟩
    simp [eq_comm]
  counit := fullHom (fun p _ => p.1 = 1) (fun _ _ _ h => h) fun _ _ _ => rfl
  counit_π := by
    ext ⟨d, a⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [eq_comm]
    exact fun _ => Subsingleton.elim (α := PUnit) _ _
  comul := fullHom (fun p q => q.1.1 * q.2.1 = p.1 ∧ q.1.2 = p.2 ∧ q.2.2 = p.2)
    (fun _ _ _ h => h) fun _ _ _ => mul_one 1
  comul_π X Y := by
    ext ⟨d, a⟩ ⟨⟨x, x'⟩, y, y'⟩
    simp
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨(x', y'), by simp⟩
    · aesop
  antipode := fullHom (fun p q => q = (p.1⁻¹, p.2⁻¹)) (fun _ _ _ h => h) fun _ _ _ => rfl
  antipode_π X := by
    ext ⟨d, a⟩ ⟨y, x⟩
    simp [eq_inv_smul_iff]
    aesop
  ribbon := isoOfEquiv
    { toFun := fun p => (p.1, p.1 * p.2)
      invFun := fun p => (p.1, p.1⁻¹ * p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
    (fun _ _ => rfl) fun _ => rfl
  ribbon_π X := by
    ext ⟨d, a⟩ ⟨x, y⟩
    simp [mul_smul]
    aesop

end CategoryTheory.AbelianCrossedRel
