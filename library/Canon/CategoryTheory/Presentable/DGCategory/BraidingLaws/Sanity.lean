import Canon.CategoryTheory.Presentable.DGCategory.BraidingLaws
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Transformations
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Braiding
import Canon.Published3.PointedCategory.GradedLine
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for the laws of a symmetric braiding

On the nerve of a monoidal category a natural transformation `b ⊗ a ⟶ a ⊗ b` satisfies the laws if
and only if it satisfies the hexagon and is its own inverse. So the braiding of a braided category
satisfies them exactly if the category is symmetric.

Examples. The exchange of the factors of a tensor product of vector spaces satisfies the laws;
multiplied by a scalar other than `1`, such as `2` or `-1`, it does not. The braiding of graded lines
by a bicharacter `b` satisfies them if and only if `b(g, h) b(h, g) = 1`. The tensor product of every
symmetric monoidal infinity-category satisfies them.
-/

namespace ComplementaryLemmas.BraidingLawsSanity

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  NerveMonoidal

/-! ### Nerves of monoidal categories -/

section Nerve

variable {C : Type u} [Category.{v} C]

/-- Edges of a nerve with the same ends are equal only if their morphisms are. -/
theorem mk₁_injective {x y : C} {f g : x ⟶ y} (h : ComposableArrows.mk₁ f = .mk₁ g) : f = g :=
  eq_of_heq (congr_arg_heq (fun F : ComposableArrows C 1 => F.hom) h)

/-- **On the nerve of a monoidal category** the laws say that the transformation satisfies the
hexagon and is its own inverse. -/
theorem braidingLaws_iff [MonoidalCategory C]
    {β : CategoryTheory.Prod.swap C C ⋙ tensor C ⟶ tensor C} :
    BraidingLaws (nerveAssociator C) (nerveBraiding β) ↔
      (∀ a b c : C, (α_ a b c).hom ≫ braidAt β (b ⊗ c) a ≫ (α_ b c a).hom =
        braidAt β b a ▷ c ≫ (α_ b a c).hom ≫ b ◁ braidAt β c a) ∧
      ∀ a b : C, braidAt β b a ≫ braidAt β a b = 𝟙 (a ⊗ b) := by
  constructor
  · intro h
    let o (x : C) : (Δ[0] : SSet.{max u v}) ⟶ nerve C := const (ComposableArrows.mk₀ x)
    let k : (Δ[0] : SSet.{max u v}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
    have ho (x : C) : (o x).app _ k = ComposableArrows.mk₀ x := ComposableArrows.ext₀ rfl
    refine ⟨fun a b c => ?_, fun a b => ?_⟩
    · obtain ⟨p, q, r, s, p₂, p₀, q₂, q₀, r₂, r₀, s₂, s₀, e⟩ := h.hexagon (o a) (o b) (o c)
      have hp := componentAt_of_isComposite (k := k) ⟨p, p₂, p₀, rfl⟩
        (componentAt_associatorAt (ho a) (ho b) (ho c))
        (componentAt_nerveBraiding (tensor_app_zero (ho b) (ho c)) (ho a))
      have hq := componentAt_of_isComposite (k := k) ⟨q, q₂, q₀, rfl⟩ hp
        (componentAt_associatorAt (ho b) (ho c) (ho a))
      have hr := componentAt_of_isComposite (k := k) ⟨r, r₂, r₀, rfl⟩
        (componentAt_tensorRight (componentAt_nerveBraiding (ho b) (ho a)) (ho c))
        (componentAt_associatorAt (ho b) (ho a) (ho c))
      have hs := componentAt_of_isComposite (k := k) ⟨s, s₂, s₀, rfl⟩ hr
        (componentAt_tensorLeft (componentAt_nerveBraiding (ho c) (ho a)) (ho b))
      have := mk₁_injective (hq.symm.trans ((congrArg (componentAt · k) e.symm).trans hs))
      simpa only [Category.assoc] using this
    · obtain ⟨p, p₂, p₀, p₁⟩ := h.symmetry (o a) (o b)
      have hp := componentAt_of_isComposite (k := k) ⟨p, p₂, p₀, rfl⟩
        (componentAt_nerveBraiding (ho b) (ho a)) (componentAt_nerveBraiding (ho a) (ho b))
      rw [p₁] at hp
      exact mk₁_injective (hp.symm.trans (app_σ_zero (tensor_app_zero (ho a) (ho b))))
  · rintro ⟨hh, hs⟩
    refine ⟨fun a b c => ?_, fun a b => symmetry hs a b⟩
    obtain ⟨u, v, w, ⟨p, p₂, p₀, p₁⟩, ⟨q, q₂, q₀, q₁⟩, ⟨r, r₂, r₀, r₁⟩, ⟨s, s₂, s₀, s₁⟩⟩ :=
      hexagon hh a b c
    exact ⟨p, q, r, s, p₂, p₀, q₂.trans p₁.symm, q₀, r₂, r₀, s₂.trans r₁.symm, s₀,
      s₁.trans q₁.symm⟩

/-- **The braiding of a braided category** satisfies the laws if and only if the category is
symmetric. -/
theorem braidTrans_iff [MonoidalCategory C] [BraidedCategory C] :
    BraidingLaws (nerveAssociator C) (nerveBraiding (braidTrans C)) ↔
      ∀ a b : C, (β_ a b).hom ≫ (β_ b a).hom = 𝟙 (a ⊗ b) :=
  braidingLaws_iff.trans (and_iff_right fun a b c => BraidedCategory.hexagon_forward a b c)

/-- The nerve of a symmetric monoidal category satisfies the laws. -/
theorem of_symmetricCategory [MonoidalCategory C] [SymmetricCategory C] :
    BraidingLaws (nerveAssociator C) (nerveBraiding (braidTrans C)) :=
  braidTrans_iff.2 SymmetricCategory.symmetry

end Nerve

/-! ### Graded lines -/

section Lines

open Published3

/-- The braiding of graded lines by a bicharacter `b` satisfies the laws if and only if
`b(g, h) b(h, g) = 1`. -/
theorem gradedLine_iff {k : Type u} [Field k] {G : Type u} [CommGroup G] (b : G →* G →* kˣ) :
    BraidingLaws (nerveAssociator (GradedLine b)) (nerveBraiding (braidTrans (GradedLine b))) ↔
      ∀ g h : G, b g h * b h g = 1 := by
  refine braidTrans_iff.trans ⟨fun H g h => Units.ext ?_, fun H x y => Subtype.ext ?_⟩
  · exact congrArg Subtype.val (H ⟨g⟩ ⟨h⟩)
  · exact congrArg Units.val (H x.degree y.degree)

/-- The character `(m, n) ↦ 2 ^ (m n)` of pairs of integers. -/
def twoPower : Multiplicative ℤ →* Multiplicative ℤ →* ℚˣ :=
  zpowersHom (Multiplicative ℤ →* ℚˣ) (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))

/-- Graded lines with the braiding `2 ^ (m n)` are braided but do not satisfy the laws. -/
theorem not_braidingLaws_twoPower : ¬ BraidingLaws (nerveAssociator (GradedLine twoPower))
    (nerveBraiding (braidTrans (GradedLine twoPower))) := by
  rw [gradedLine_iff]
  intro h
  have := congrArg Units.val (h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
  norm_num [twoPower] at this

end Lines

/-! ### The exchange of factors multiplied by a scalar -/

section Scaled

/-- An isomorphism from a line is not zero. -/
theorem hom_ne_zero {X Y : ModuleCat.{0} ℚ} (e : 𝟙_ (ModuleCat.{0} ℚ) ≅ X) (f : X ≅ Y) :
    f.hom ≠ 0 := fun h => by
  have h₀ : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    rw [← (e ≪≫ f).hom_inv_id, Iso.trans_hom, h, Limits.comp_zero, Limits.zero_comp]
  exact one_ne_zero (α := ℚ) (congrArg (fun g => g.hom (1 : ℚ)) h₀)

/-- On vector spaces the exchange of factors, multiplied by a scalar `c`, satisfies the laws if and
only if `c = 1`. -/
theorem smul_braidTrans_iff (c : ℚ) : BraidingLaws (nerveAssociator (ModuleCat.{0} ℚ))
    (nerveBraiding (c • braidTrans (ModuleCat.{0} ℚ))) ↔ c = 1 := by
  constructor
  · intro h
    obtain ⟨hh, hs⟩ := braidingLaws_iff.1 h
    have h₁ := hh (𝟙_ _) (𝟙_ _) (𝟙_ _)
    have h₂ := hs (𝟙_ _) (𝟙_ _)
    simp only [braidAt, NatTrans.app_smul, braidTrans_app, Linear.smul_comp, Linear.comp_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      ← BraidedCategory.hexagon_forward, smul_smul, SymmetricCategory.symmetry] at h₁ h₂
    have h₃ : c = c * c := smul_left_injective ℚ (hom_ne_zero ((ρ_ _).symm ≪≫
      whiskerRightIso (ρ_ _).symm _) (α_ _ _ _ ≪≫ β_ _ _ ≪≫ α_ _ _ _)) h₁
    exact h₃.trans (smul_left_injective ℚ (hom_ne_zero (ρ_ _).symm (Iso.refl _))
      (h₂.trans (one_smul _ _).symm))
  · rintro rfl
    rw [one_smul]
    exact of_symmetricCategory

/-- Twice the exchange of the factors of a tensor product of vector spaces does not satisfy the
laws. -/
theorem not_braidingLaws_two : ¬ BraidingLaws (nerveAssociator (ModuleCat.{0} ℚ))
    (nerveBraiding ((2 : ℚ) • braidTrans (ModuleCat.{0} ℚ))) :=
  (smul_braidTrans_iff 2).not.2 (by norm_num)

/-- The exchange of factors with the sign `-1` is its own inverse but does not satisfy the hexagon,
so it does not satisfy the laws. -/
theorem not_braidingLaws_neg_one : ¬ BraidingLaws (nerveAssociator (ModuleCat.{0} ℚ))
    (nerveBraiding ((-1 : ℚ) • braidTrans (ModuleCat.{0} ℚ))) :=
  (smul_braidTrans_iff (-1)).not.2 (by norm_num)

end Scaled

/-! ### Symmetric monoidal infinity-categories -/

section Coherent

open InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)

/-- The commutativity of the tensor product, from `b ⊗ a` to `a ⊗ b`. -/
noncomputable def coherentBraiding :
    Homotopy (lift (snd (underlyingSSet C) (underlyingSSet C)) (fst _ _) ≫ T) T where
  h := lift (snd _ _) (fst _ _) ▷ Δ[1] ≫ (CoherentMonoidal.braiding hT).h
  h₀ := by
    rw [ι₀_comp_assoc, Homotopy.h₀]
    rfl
  h₁ := by
    rw [ι₁_comp_assoc, Homotopy.h₁, ← Category.assoc]
    exact congrArg (· ≫ T) (by ext <;> rfl)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact False.elim hx

/-- The commutativity is invertible. -/
theorem coherentBraiding_componentwiseInvertible :
    (coherentBraiding hT).ComponentwiseInvertible := fun x => by
  refine (CoherentMonoidal.braiding_componentwiseInvertible hT (x.2, x.1)).map fun I => I.ofEq ?_
  exact (Homotopy.h_zero_apply (CoherentMonoidal.braiding hT) _).symm.trans
    (Homotopy.h_zero_apply (coherentBraiding hT) x)

/-- **The tensor product of a symmetric monoidal infinity-category** satisfies the laws. -/
theorem coherent : BraidingLaws (CoherentMonoidal.associator hT) (coherentBraiding hT) := by
  refine ⟨fun a b c => ?_, fun a b => CoherentMonoidal.symmetry_transformation hT a b⟩
  obtain ⟨u, v, w, ⟨p, p₂, p₀, p₁⟩, ⟨q, q₂, q₀, q₁⟩, ⟨r, r₂, r₀, r₁⟩, ⟨s, s₂, s₀, s₁⟩⟩ :=
    CoherentMonoidal.exists_hexagon hT a b c
  exact ⟨p, q, r, s, p₂, p₀, q₂.trans p₁.symm, q₀, r₂, r₀, s₂.trans r₁.symm, s₀,
    s₁.trans q₁.symm⟩

end Coherent

end ComplementaryLemmas.BraidingLawsSanity
