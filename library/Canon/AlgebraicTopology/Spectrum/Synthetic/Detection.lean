import Canon.AlgebraicTopology.Spectrum.Synthetic.AdamsSpectralSequence

/-!
# Detection in the synthetic Adams spectral sequence

For a functor `ν` that carries the cofibre sequences `Y_s → K_s → ΣY_{s+1}` of a tower to cofibre
sequences, the objects `Σ⁻ˢνΣˢY_s` form a tower again. A map into its bottom is detected in
filtration `s` when it lifts to the stage `s`. For an Adams resolution of `X` and `ν : Sp → Syn`
this is the Adams spectral sequence of the synthetic spectrum `νX`.
-/

universe v v' u u' w

open CategoryTheory MonoidalCategory Limits Pretriangulated

noncomputable section

namespace ComplementaryLemmas

section Tower

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
  {D : Type u'} [Category.{v'} D] [HasShift D ℤ]

/-- The map `ΣʲνA → νΣʲA` made of `j` copies of a comparison `σ : Σν → νΣ`; for synthetic spectra it
is multiplication by `λʲ`. -/
def comparisonPow {ν : C ⥤ D}
    (σ : ν ⋙ shiftFunctor D (1 : ℤ) ⟶ shiftFunctor C (1 : ℤ) ⋙ ν) (A : C) :
    ∀ j : ℕ, (ν.obj A)⟦(j : ℤ)⟧ ⟶ ν.obj (A⟦(j : ℤ)⟧)
  | 0 => (shiftFunctorZero' D _ Nat.cast_zero).hom.app _ ≫
      ν.map ((shiftFunctorZero' C _ Nat.cast_zero).inv.app A)
  | j + 1 => (shiftFunctorAdd' D (j : ℤ) 1 _ (Nat.cast_succ j).symm).hom.app _ ≫
      (comparisonPow σ A j)⟦(1 : ℤ)⟧' ≫ σ.app _ ≫
        ν.map ((shiftFunctorAdd' C (j : ℤ) 1 _ (Nat.cast_succ j).symm).inv.app A)

/-- The class `λʲx : ΣˢΣᵏ⁻ʷνΣʷP → νΣˢK` for `x : P → ΣᵐK`, where `k = -m` and `w = s - m - j`. For
the sphere `P = 𝟙` it is a map from the bigraded sphere `Sᵏʷ` to `Σ⁻ˢνΣˢK`. -/
def lambdaPowClass {ν : C ⥤ D}
    (σ : ν ⋙ shiftFunctor D (1 : ℤ) ⟶ shiftFunctor C (1 : ℤ) ⋙ ν) {P K : C} {k w s m : ℤ} (j : ℕ)
    (hk : k + m = 0) (hw : w + j + m = s) (x : P ⟶ K⟦m⟧) :
    ((ν.obj (P⟦w⟧))⟦k - w⟧)⟦s⟧ ⟶ ν.obj (K⟦s⟧) :=
  (shiftFunctorAdd' _ (k - w) s j (by omega)).inv.app _ ≫ comparisonPow σ (P⟦w⟧) j ≫
    ν.map ((shiftFunctorAdd' _ w j (w + j) rfl).inv.app _ ≫ x⟦w + j⟧' ≫
      (shiftFunctorAdd' _ m (w + j) s (by omega)).inv.app _)

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- The map `δ : νΣˢ⁺¹Y_{s+1} → ΣνΣˢY_s` closes `νΣˢY_s → νΣˢK_s → νΣˢ⁺¹Y_{s+1}` to a distinguished
triangle. It is the map `Y_{s+1} → Y_s` of the tower of the objects `Σ⁻ˢνΣˢY_s`. -/
def IsImageBoundary (T : TriangleTower C) (ν : C ⥤ D) {s₀ s₁ : ℤ} (h : s₀ + 1 = s₁)
    (δ : ν.obj ((T.Y s₁)⟦s₁⟧) ⟶ (ν.obj ((T.Y s₀)⟦s₀⟧))⟦(1 : ℤ)⟧) : Prop :=
  Triangle.mk (ν.map ((shiftFunctor _ s₀).map (T.b s₀))) (ν.map ((T.c s₀ s₁ h)⟦s₀⟧' ≫
    (shiftFunctorAdd' C 1 s₀ s₁ (by omega)).inv.app _)) δ ∈ distTriang D

/-- The map `β : ΣˢP → VνΣˢY_s` is a lift of `α : P → VνY_0` to the stage `s ≥ 0` of the tower of
the objects `VΣ⁻ˢνΣˢY_s`, where `V` is an exact functor such as `A ↦ A/λᵏ`. -/
inductive IsImageLift (T : TriangleTower C) (ν : C ⥤ D) (V : D ⥤ D) [V.CommShift ℤ] {P : D}
    (α : P ⟶ V.obj (ν.obj (T.Y 0))) :
    ∀ s : ℤ, (P⟦s⟧ ⟶ V.obj (ν.obj ((T.Y s)⟦s⟧))) → Prop
  | zero : IsImageLift T ν V α 0 ((shiftFunctorZero D ℤ).hom.app P ≫ α ≫
      V.map (ν.map ((shiftFunctorZero C ℤ).inv.app _)))
  | succ {s₀ s₁ : ℤ} (h : s₀ + 1 = s₁) (β : P⟦s₀⟧ ⟶ V.obj (ν.obj ((T.Y s₀)⟦s₀⟧)))
      (β' : P⟦s₁⟧ ⟶ V.obj (ν.obj ((T.Y s₁)⟦s₁⟧)))
      (δ : ν.obj ((T.Y s₁)⟦s₁⟧) ⟶ (ν.obj ((T.Y s₀)⟦s₀⟧))⟦(1 : ℤ)⟧) :
      IsImageLift T ν V α s₀ β → IsImageBoundary T ν h δ →
        β' ≫ V.map δ ≫ (V.commShiftIso (1 : ℤ)).hom.app _ =
          (shiftFunctorAdd' D s₀ 1 s₁ h).hom.app P ≫ β⟦(1 : ℤ)⟧' → IsImageLift T ν V α s₁ β'

/-- The map `α : P → VνY_0` is detected in filtration `s` by `z : ΣˢP → VνΣˢK_s`, an element of the
`E₁`-page: `α` has a lift to the stage `s` with image `z`. -/
def IsDetectedBy (T : TriangleTower C) (ν : C ⥤ D) (V : D ⥤ D) [V.CommShift ℤ] {P : D}
    (α : P ⟶ V.obj (ν.obj (T.Y 0))) (s : ℤ) (z : P⟦s⟧ ⟶ V.obj (ν.obj ((T.K s)⟦s⟧))) : Prop :=
  ∃ β, IsImageLift T ν V α s β ∧ β ≫ V.map (ν.map ((shiftFunctor _ s).map (T.b s))) = z

end Tower

section Synthetic

open SSet SSet.SyntheticSpectra

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp} (S : SyntheticSpectra.{w} Sp H)

/-- The object `𝟙/λʳ⁻¹`, and `𝟙` for `r = ∞`. The object `A/λʳ⁻¹` is `𝟙/λʳ⁻¹ ⊗ A`. -/
def pageUnit (r : WithTop ℤ) : hoFunctor.obj S.carrier :=
  WithTop.recTopCoe (𝟙_ _) (fun r => S.modLambdaPow (r - 1).toNat (𝟙_ _)) r

/-- The reduction `𝟙 → 𝟙/λʳ⁻¹`. -/
def toPageUnit (r : WithTop ℤ) : 𝟙_ _ ⟶ pageUnit S r :=
  WithTop.recTopCoe (C := fun r => 𝟙_ _ ⟶ pageUnit S r) (𝟙 _)
    (fun r => (S.modLambdaPowTriangle (r - 1).toNat (𝟙_ _)).mor₂) r

/-- The reduction `g_{r-1} : A/λʳ⁻¹ → Σ^{0,-e}B/λʳ⁻¹` of a map `g : A → Σ^{0,-e}B`, and `g` itself
for `r = ∞`, where `Σ^{0,-e}B` is `Σᵉν(S⁻ᵉ) ⊗ B`. -/
def pageMap {A B : hoFunctor.obj S.carrier} {e : ℕ} (g : A ⟶ S.lambdaPowSource e B)
    (r : WithTop ℤ) :
    pageUnit S r ⊗ A ⟶ pageUnit S r ⊗ (S.nu.obj ((𝟙_ _)⟦-(e : ℤ)⟧))⟦(e : ℤ)⟧ ⊗ B :=
  pageUnit S r ◁ (g ≫ (S.lambdaPowSourceIso e B).hom)

/-- The class `α ∈ π_{k,w}(WνX/λʳ⁻¹)` is detected by `λʲx/ε`, where `x ∈ E₂(X)` lies in filtration
`s` and stem `k = -m`. Here `ε : WA → A` is the identity or a power `λᵉ : Σ^{0,-e}A → A`, and
`λʲx/ε` is a class of `WΣ⁻ˢνΣˢK_s` that `ε` takes to `λʲx`, such as `λʲ⁻ᵉx`. -/
def IsDetectedByLambdaPow {X : hoFunctor.obj Sp} (R : AdamsResolution 2 H X) (r : WithTop ℤ)
    {W : hoFunctor.obj S.carrier ⥤ hoFunctor.obj S.carrier} [W.CommShift ℤ]
    (ε : ∀ A, W.obj A ⟶ A) {k w s m : ℤ} (j : ℕ) (hk : k + m = 0) (hw : w + j + m = s)
    (x : (R.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).page 2 s m)
    (α : S.nu.bigradedSphere k w ⟶ pageUnit S r ⊗ W.obj (S.nu.obj X)) : Prop :=
  ∃ (x₁ : 𝟙_ _ ⟶ (R.K s)⟦m⟧) (hx₁ : x₁ ∈
      (R.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).cyclesE1 (2 : ℕ+).natPred s m)
    (z : (S.nu.bigradedSphere k w)⟦s⟧ ⟶ W.obj (S.nu.obj ((R.K s)⟦s⟧))),
    (QuotientAddGroup.mk' _ ⟨x₁, hx₁⟩ :
      (R.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).page 2 s m) = x ∧
    z ≫ ε _ = lambdaPowClass S.σ j hk hw x₁ ∧
    IsDetectedBy R.toTriangleTower S.nu (W ⋙ tensorLeft (pageUnit S r))
      (α ≫ pageUnit S r ◁ W.map (S.nu.map R.base.inv)) s
      (z ≫ (λ_ _).inv ≫ toPageUnit S r ▷ _)

end Synthetic

end ComplementaryLemmas
