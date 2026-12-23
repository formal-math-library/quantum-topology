import Canon.AlgebraicGeometry.Perverse.SixFunctor

/-!
# The four functors of a single map

Let `p : X ⟶ Y` be a map of spaces for which functors `p_! ⊣ p^!` and `p^* ⊣ p_*` between
triangulated categories `D(X)` and `D(Y)` are given, with a transformation `p_! ⟶ p_*`. They are
the four functors of a formalism on the category with the one map `p` besides the identities:
the ordered set `Bool`, in which `false` stands for `X` and `true` for `Y`.
-/

universe v u

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace ComplementaryLemmas.OneMap

variable (A B : Type u) [Category.{v} A] [Category.{v} B]

/-- The categories of the two spaces: `D(X) = A` and `D(Y) = B`. -/
def Sheaves : Bool → Type u
  | false => A
  | true => B

instance instCategory : ∀ b, Category.{v} (Sheaves A B b)
  | false => inferInstanceAs (Category A)
  | true => inferInstanceAs (Category B)

section Structure

variable [Preadditive A] [Preadditive B]

instance instPreadditive : ∀ b, Preadditive (Sheaves A B b)
  | false => inferInstanceAs (Preadditive A)
  | true => inferInstanceAs (Preadditive B)

instance instHasZeroObject [HasZeroObject A] [HasZeroObject B] : ∀ b, HasZeroObject (Sheaves A B b)
  | false => inferInstanceAs (HasZeroObject A)
  | true => inferInstanceAs (HasZeroObject B)

instance instHasShift [HasShift A ℤ] [HasShift B ℤ] : ∀ b, HasShift (Sheaves A B b) ℤ
  | false => inferInstanceAs (HasShift A ℤ)
  | true => inferInstanceAs (HasShift B ℤ)

variable [HasShift A ℤ] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]

instance instShiftAdditive : ∀ b (n : ℤ), (shiftFunctor (Sheaves A B b) n).Additive
  | false, n => inferInstanceAs (shiftFunctor A n).Additive
  | true, n => inferInstanceAs (shiftFunctor B n).Additive

variable [HasZeroObject A] [HasZeroObject B] [Pretriangulated A] [Pretriangulated B]

instance instPretriangulated : ∀ b, Pretriangulated (Sheaves A B b)
  | false => inferInstanceAs (Pretriangulated A)
  | true => inferInstanceAs (Pretriangulated B)

end Structure

variable {A B}

/-- The inverse images along `X ≤ Y` that a functor `G : D(Y) ⥤ D(X)` gives. -/
def inverse (G : Sheaves A B true ⥤ Sheaves A B false) : ∀ X Y : Bool, X ≤ Y → (Sheaves A B Y ⥤ Sheaves A B X)
  | false, false, _ => 𝟭 (Sheaves A B false)
  | true, true, _ => 𝟭 (Sheaves A B true)
  | false, true, _ => G
  | true, false, h => absurd h (by decide)

/-- The direct images along `X ≤ Y` that a functor `F : D(X) ⥤ D(Y)` gives. -/
def direct (F : Sheaves A B false ⥤ Sheaves A B true) : ∀ X Y : Bool, X ≤ Y → (Sheaves A B X ⥤ Sheaves A B Y)
  | false, false, _ => 𝟭 (Sheaves A B false)
  | true, true, _ => 𝟭 (Sheaves A B true)
  | false, true, _ => F
  | true, false, h => absurd h (by decide)

/-- A left adjoint inverse image: `p^* ⊣ p_*`. -/
def inverseDirectAdj {G : Sheaves A B true ⥤ Sheaves A B false} {F : Sheaves A B false ⥤ Sheaves A B true} (adj : G ⊣ F) :
    ∀ X Y h, inverse G X Y h ⊣ direct F X Y h
  | false, false, _ => Adjunction.id
  | true, true, _ => Adjunction.id
  | false, true, _ => adj
  | true, false, h => absurd h (by decide)

/-- A right adjoint inverse image: `p_! ⊣ p^!`. -/
def directInverseAdj {F : Sheaves A B false ⥤ Sheaves A B true} {G : Sheaves A B true ⥤ Sheaves A B false} (adj : F ⊣ G) :
    ∀ X Y h, direct F X Y h ⊣ inverse G X Y h
  | false, false, _ => Adjunction.id
  | true, true, _ => Adjunction.id
  | false, true, _ => adj
  | true, false, h => absurd h (by decide)

/-- The transformation of direct images that a transformation `F ⟶ F'` gives. -/
def directMap {F F' : Sheaves A B false ⥤ Sheaves A B true} (α : F ⟶ F') : ∀ X Y h, direct F X Y h ⟶ direct F' X Y h
  | false, false, _ => 𝟙 _
  | true, true, _ => 𝟙 _
  | false, true, _ => α
  | true, false, h => absurd h (by decide)

variable (G : Sheaves A B true ⥤ Sheaves A B false)

/-- The inverse image along an identity is the identity. -/
def inverseId : ∀ X, inverse G X X le_rfl ≅ 𝟭 (Sheaves A B X)
  | false => Iso.refl _
  | true => Iso.refl _

/-- The inverse image along a composite. -/
def inverseComp : ∀ X Y Z : Bool, ∀ (h₁ : X ≤ Y) (h₂ : Y ≤ Z),
    inverse G X Z (h₁.trans h₂) ≅ inverse G Y Z h₂ ⋙ inverse G X Y h₁
  | false, false, false, _, _ => (Functor.leftUnitor _).symm
  | false, false, true, _, _ => (Functor.rightUnitor _).symm
  | false, true, true, _, _ => (Functor.leftUnitor _).symm
  | true, true, true, _, _ => (Functor.leftUnitor _).symm
  | false, true, false, _, h => absurd h (by decide)
  | true, false, _, h, _ => absurd h (by decide)
  | true, true, false, _, h => absurd h (by decide)

theorem inverseComp_assoc {X Y Z W : Bool} (hf : X ≤ Y) (hg : Y ≤ Z) (hh : Z ≤ W) :
    (inverseComp G X Z W (hf.trans hg) hh).hom ≫
      Functor.whiskerLeft (inverse G Z W hh) (inverseComp G X Y Z hf hg).hom ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (inverseComp G Y Z W hg hh).inv (inverse G X Y hf) ≫
            (inverseComp G X Y W hf (hg.trans hh)).inv = 𝟙 _ := by
  cases X <;> cases Y <;> cases Z <;> cases W <;>
    first
    | exact absurd hf (by decide) | exact absurd hg (by decide) | exact absurd hh (by decide)
    | (ext K; simp [inverseComp, inverse])

theorem inverseComp_id_left {X Y : Bool} (hf : X ≤ Y) :
    (inverseComp G X X Y le_rfl hf).hom ≫ Functor.whiskerLeft (inverse G X Y hf)
      (inverseId G X).hom ≫ (Functor.rightUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [inverseComp, inverseId, inverse])

theorem inverseComp_id_right {X Y : Bool} (hf : X ≤ Y) :
    (inverseComp G X Y Y hf le_rfl).hom ≫ Functor.whiskerRight (inverseId G Y).hom
      (inverse G X Y hf) ≫ (Functor.leftUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [inverseComp, inverseId, inverse])

section Triangulated

variable [Preadditive A] [Preadditive B] [HasShift A ℤ] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [HasZeroObject A] [HasZeroObject B] [Pretriangulated A] [Pretriangulated B]

/-- Inverse images commute with the shift. -/
@[instance_reducible]
def inverseCommShift [G.CommShift ℤ] : ∀ X Y h, (inverse G X Y h).CommShift ℤ
  | false, false, _ => inferInstanceAs ((𝟭 (Sheaves A B false)).CommShift ℤ)
  | true, true, _ => inferInstanceAs ((𝟭 (Sheaves A B true)).CommShift ℤ)
  | false, true, _ => inferInstanceAs (G.CommShift ℤ)
  | true, false, h => absurd h (by decide)

/-- Direct images commute with the shift. -/
@[instance_reducible]
def directCommShift (F : Sheaves A B false ⥤ Sheaves A B true) [F.CommShift ℤ] : ∀ X Y h, (direct F X Y h).CommShift ℤ
  | false, false, _ => inferInstanceAs ((𝟭 (Sheaves A B false)).CommShift ℤ)
  | true, true, _ => inferInstanceAs ((𝟭 (Sheaves A B true)).CommShift ℤ)
  | false, true, _ => inferInstanceAs (F.CommShift ℤ)
  | true, false, h => absurd h (by decide)

theorem inverse_isTriangulated [G.CommShift ℤ] [G.IsTriangulated] :
    ∀ X Y h, letI := inverseCommShift G X Y h; (inverse G X Y h).IsTriangulated
  | false, false, _ => inferInstanceAs (𝟭 (Sheaves A B false)).IsTriangulated
  | true, true, _ => inferInstanceAs (𝟭 (Sheaves A B true)).IsTriangulated
  | false, true, _ => inferInstanceAs G.IsTriangulated
  | true, false, h => absurd h (by decide)

theorem direct_isTriangulated (F : Sheaves A B false ⥤ Sheaves A B true) [F.CommShift ℤ] [F.IsTriangulated] :
    ∀ X Y h, letI := directCommShift F X Y h; (direct F X Y h).IsTriangulated
  | false, false, _ => inferInstanceAs (𝟭 (Sheaves A B false)).IsTriangulated
  | true, true, _ => inferInstanceAs (𝟭 (Sheaves A B true)).IsTriangulated
  | false, true, _ => inferInstanceAs F.IsTriangulated
  | true, false, h => absurd h (by decide)

/-- The four functors of one map, for functors between the categories of the two spaces. -/
def fourFunctorsAux {pStar pShriek : Sheaves A B true ⥤ Sheaves A B false}
    {lowerStar lowerShriek : Sheaves A B false ⥤ Sheaves A B true}
    [pStar.CommShift ℤ] [pStar.IsTriangulated] [pShriek.CommShift ℤ] [pShriek.IsTriangulated]
    [lowerStar.CommShift ℤ] [lowerStar.IsTriangulated] [lowerShriek.CommShift ℤ]
    [lowerShriek.IsTriangulated] (adjStar : pStar ⊣ lowerStar) (adjShriek : lowerShriek ⊣ pShriek)
    (forget : lowerShriek ⟶ lowerStar) : FourFunctorFormalism Bool (Sheaves A B) where
  pushforward {X Y} f := direct lowerStar X Y (leOfHom f)
  pushforwardProper {X Y} f := direct lowerShriek X Y (leOfHom f)
  pullback {X Y} f := inverse pStar X Y (leOfHom f)
  pullbackShriek {X Y} f := inverse pShriek X Y (leOfHom f)
  commShift_pushforward {X Y} f := directCommShift lowerStar X Y (leOfHom f)
  commShift_pushforwardProper {X Y} f := directCommShift lowerShriek X Y (leOfHom f)
  commShift_pullback {X Y} f := inverseCommShift pStar X Y (leOfHom f)
  commShift_pullbackShriek {X Y} f := inverseCommShift pShriek X Y (leOfHom f)
  isTriangulated_pushforward {X Y} f := direct_isTriangulated lowerStar X Y (leOfHom f)
  isTriangulated_pushforwardProper {X Y} f := direct_isTriangulated lowerShriek X Y (leOfHom f)
  isTriangulated_pullback {X Y} f := inverse_isTriangulated pStar X Y (leOfHom f)
  isTriangulated_pullbackShriek {X Y} f := inverse_isTriangulated pShriek X Y (leOfHom f)
  adjPullback {X Y} f := inverseDirectAdj adjStar X Y (leOfHom f)
  adjShriek {X Y} f := directInverseAdj adjShriek X Y (leOfHom f)
  pullbackId := inverseId pStar
  pullbackComp {X Y Z} f g := inverseComp pStar X Y Z (leOfHom f) (leOfHom g)
  pullback_assoc f g h := (inverseComp_assoc pStar (leOfHom f) (leOfHom g) (leOfHom h)).trans
    (eqToHom_refl _ _).symm
  pullback_id_comp f := (inverseComp_id_left pStar (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullback_comp_id f := (inverseComp_id_right pStar (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullbackShriekId := inverseId pShriek
  pullbackShriekComp {X Y Z} f g := inverseComp pShriek X Y Z (leOfHom f) (leOfHom g)
  pullbackShriek_assoc f g h :=
    (inverseComp_assoc pShriek (leOfHom f) (leOfHom g) (leOfHom h)).trans (eqToHom_refl _ _).symm
  pullbackShriek_id_comp f :=
    (inverseComp_id_left pShriek (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullbackShriek_comp_id f :=
    (inverseComp_id_right pShriek (leOfHom f)).trans (eqToHom_refl _ _).symm
  forgetSupports {X Y} f := directMap forget X Y (leOfHom f)
  forgetSupports_id X := by
    cases X <;>
    · ext K
      rw [NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom, conjugateIsoEquiv_apply_inv,
        conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
      simp [direct, directMap, inverse, inverseId, inverseDirectAdj, directInverseAdj]
  forgetSupports_comp {X Y Z} f g := by
    have hf := leOfHom f; have hg := leOfHom g
    cases X <;> cases Y <;> cases Z <;>
      first
      | exact absurd hf (by decide) | exact absurd hg (by decide)
      | (ext K
         rw [NatTrans.comp_app, NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom,
           conjugateIsoEquiv_apply_inv, conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
         simp [direct, directMap, inverse, inverseComp, inverseDirectAdj, directInverseAdj])

/-- The four functors of one map `p : X ⟶ Y`, as a formalism on the category with the two objects
`X = false`, `Y = true` and the one map `p` besides the identities. -/
def fourFunctors {pStar pShriek : B ⥤ A} {lowerStar lowerShriek : A ⥤ B}
    [cStar : pStar.CommShift ℤ] [tStar : pStar.IsTriangulated] [cShriek : pShriek.CommShift ℤ]
    [tShriek : pShriek.IsTriangulated] [cLowerStar : lowerStar.CommShift ℤ]
    [tLowerStar : lowerStar.IsTriangulated] [cLowerShriek : lowerShriek.CommShift ℤ]
    [tLowerShriek : lowerShriek.IsTriangulated] (adjStar : pStar ⊣ lowerStar)
    (adjShriek : lowerShriek ⊣ pShriek) (forget : lowerShriek ⟶ lowerStar) :
    FourFunctorFormalism Bool (Sheaves A B) :=
  @fourFunctorsAux A B _ _ _ _ _ _ _ _ _ _ _ _ pStar pShriek lowerStar lowerShriek cStar tStar
    cShriek tShriek cLowerStar tLowerStar cLowerShriek tLowerShriek adjStar adjShriek forget

end Triangulated

end ComplementaryLemmas.OneMap
