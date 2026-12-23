import Canon.Lemmas.CategoryTheory.FourierMukai.Basic

/-!
# Convolution of kernels

In a `FourierMukai.KernelTheory` with base change along the projections of products, the
transform of a convolution is the composite of the transforms, and convolution is associative.
All isomorphisms are stated for families indexed by an auxiliary category, hence are natural in
kernels and objects; taking the index category to be `D X` gives the isomorphism of functors.

## Main results

* `FourierMukai.KernelTheory.transformConv`: `Φ_{Q * P} ≅ Φ_Q ∘ Φ_P`.
* `FourierMukai.KernelTheory.convAssoc`: `R * (Q * P) ≅ (R * Q) * P`.
* `FourierMukai.KernelTheory.kernelTransformConv`, `kernelConvAssoc`: the same for single
  kernels.
-/

universe w v₁ v₂ u₁ u₂ u₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace FourierMukai

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]

/-- The squares of projections of products are cartesian: pulling `f` back along a projection
gives `X ◁ f`. -/
theorem isPullback_snd_whiskerLeft (X : S) {Y Y' : S} (f : Y' ⟶ Y) :
    IsPullback (snd X Y') (X ◁ f) f (snd X Y) :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.snd ≫ fst X Y) s.fst)
    (fun s => by simp)
    (fun s => by
      ext
      · simp
      · simp [s.condition])
    (fun s m h₁ h₂ => by
      ext
      · simp [← h₂]
      · simp [h₁])⟩⟩

/-- A product with a cartesian square is cartesian. -/
theorem isPullback_whiskerLeft (X : S) {P A B C : S} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C}
    {g : B ⟶ C} (h : IsPullback a b f g) : IsPullback (X ◁ a) (X ◁ b) (X ◁ f) (X ◁ g) :=
  ⟨⟨by rw [← whiskerLeft_comp, ← whiskerLeft_comp, h.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift (s.fst ≫ fst X A) (h.lift (s.fst ≫ snd X A) (s.snd ≫ snd X B)
      (by simpa using s.condition =≫ snd X C)))
    (fun s => by ext <;> simp)
    (fun s => by
      ext
      · simpa using s.condition =≫ fst X C
      · simp)
    (fun s m h₁ h₂ => by
      ext
      · simp [← h₁]
      · apply h.hom_ext <;> simp [← h₁, ← h₂])⟩⟩

/-- The morphism property `W` contains the projections along which convolution uses base
change. -/
structure ProjectionsIn (W : MorphismProperty S) : Prop where
  fst_mem (X Y : S) : W (fst X Y)
  snd_mem (X Y : S) : W (snd X Y)
  whiskerLeft_fst_mem (X Y Z : S) : W (X ◁ fst Y Z)

namespace KernelTheory

variable {W : MorphismProperty S} {D : S → Type u₂} [∀ X, Category.{v₂} (D X)]
  (T : KernelTheory W D) {A : Type u₃} [Category.{w} A]

/-- The transform of a family of objects on `X` by a family of kernels on `X ⊗ Y`. -/
abbrev transform {X Y : S} (P : A ⥤ D (X ⊗ Y)) (F : A ⥤ D X) : A ⥤ D Y :=
  T.ten (F ⋙ T.pull (fst X Y)) P ⋙ T.push (snd X Y)

/-- The convolution `Q * P` of families of kernels, written in the order of composition. -/
abbrev conv {X Y Z : S} (P : A ⥤ D (X ⊗ Y)) (Q : A ⥤ D (Y ⊗ Z)) : A ⥤ D (X ⊗ Z) :=
  T.ten (P ⋙ T.pull (X ◁ fst Y Z)) (Q ⋙ T.pull (snd X (Y ⊗ Z))) ⋙ T.push (X ◁ snd Y Z)

/-- Convolution respects isomorphisms. -/
def convCongr {X Y Z : S} {P P' : A ⥤ D (X ⊗ Y)} {Q Q' : A ⥤ D (Y ⊗ Z)} (e : P ≅ P')
    (e' : Q ≅ Q') : T.conv P Q ≅ T.conv P' Q' :=
  Functor.isoWhiskerRight
    (T.tenCongr (Functor.isoWhiskerRight e _) (Functor.isoWhiskerRight e' _)) _

/-- The transform respects isomorphisms. -/
def transformCongr {X Y : S} {P P' : A ⥤ D (X ⊗ Y)} {F F' : A ⥤ D X} (e : P ≅ P')
    (e' : F ≅ F') : T.transform P F ≅ T.transform P' F' :=
  Functor.isoWhiskerRight (T.tenCongr (Functor.isoWhiskerRight e' _) e) _

variable (hW : ProjectionsIn W)
include hW

/-- **Composition of transforms is the transform of the convolution.** -/
def transformConv {X Y Z : S} (P : A ⥤ D (X ⊗ Y)) (Q : A ⥤ D (Y ⊗ Z)) (F : A ⥤ D X) :
    T.transform (T.conv P Q) F ≅ T.transform Q (T.transform P F) :=
  Functor.isoWhiskerRight
      ((T.pushTen (X ◁ snd Y Z) _ _).symm ≪≫
        Functor.isoWhiskerRight (T.tenCongr (T.pullPull (h := fst X (Y ⊗ Z)) (by simp) F) (Iso.refl _) ≪≫
          (T.tenAssoc _ _ _).symm) _) _ ≪≫
    T.pushPush (h := snd X (Y ⊗ Z) ≫ snd Y Z) (by simp) _ ≪≫
    (T.pushPush rfl _).symm ≪≫
    Functor.isoWhiskerRight
      (T.tenPush (snd X (Y ⊗ Z)) _ Q ≪≫
        T.tenCongr
          (Functor.isoWhiskerRight
              (T.tenCongr (T.pullPull (f := X ◁ fst Y Z) (g := fst X Y) (by simp) F).symm
                  (Iso.refl _) ≪≫ (T.tenPull (X ◁ fst Y Z) _ P).symm) _ ≪≫
            (T.pushPull (isPullback_snd_whiskerLeft X (fst Y Z)).flip (hW.fst_mem Y Z) _).symm)
          (Iso.refl Q)) _

/-- **Convolution is associative.** -/
def convAssoc {X Y Z U : S} (P : A ⥤ D (X ⊗ Y)) (Q : A ⥤ D (Y ⊗ Z)) (R : A ⥤ D (Z ⊗ U)) :
    T.conv (T.conv P Q) R ≅ T.conv P (T.conv Q R) :=
  Functor.isoWhiskerRight
      (T.tenCongr
          (T.pushPull (isPullback_whiskerLeft X (isPullback_snd_whiskerLeft Y (fst Z U)).flip)
              (hW.whiskerLeft_fst_mem X Z U) _ ≪≫
            Functor.isoWhiskerRight (T.tenPull _ _ _) _)
          (Iso.refl _) ≪≫
        (T.tenPush (X ◁ snd Y (Z ⊗ U)) _ _).symm ≪≫
        Functor.isoWhiskerRight (T.tenAssoc _ _ _) _) _ ≪≫
    T.pushPush (h := X ◁ (snd Y (Z ⊗ U) ≫ snd Z U)) (by ext <;> simp) _ ≪≫
    Functor.isoWhiskerRight
      (T.tenCongr
        (T.pullPull (h := X ◁ fst Y (Z ⊗ U)) (by ext <;> simp) P ≪≫
          (T.pullPull (f := X ◁ (Y ◁ snd Z U)) (g := X ◁ fst Y U) (by ext <;> simp) P).symm)
        (T.tenCongr
            (T.pullPull (h := snd X (Y ⊗ (Z ⊗ U)) ≫ (Y ◁ fst Z U)) (by ext <;> simp) Q ≪≫
              (T.pullPull rfl Q).symm)
            (T.pullPull (h := snd X (Y ⊗ (Z ⊗ U)) ≫ snd Y (Z ⊗ U)) (by ext <;> simp) R ≪≫
              (T.pullPull rfl R).symm) ≪≫
          (T.tenPull (snd X (Y ⊗ (Z ⊗ U))) _ _).symm)) _ ≪≫
    (T.pushPush (f := X ◁ (Y ◁ snd Z U)) (g := X ◁ snd Y U) (by ext <;> simp) _).symm ≪≫
    Functor.isoWhiskerRight
      (T.pushTen (X ◁ (Y ◁ snd Z U)) _ _ ≪≫
        T.tenCongr (Iso.refl _)
          (T.pushPull (isPullback_snd_whiskerLeft X (Y ◁ snd Z U))
            (hW.snd_mem X (Y ⊗ U)) _).symm) _

omit hW

/-- The transform by a single kernel, as a functor. -/
abbrev kernelTransform {X Y : S} (P : D (X ⊗ Y)) : D X ⥤ D Y :=
  T.transform ((Functor.const (D X)).obj P) (𝟭 (D X))

/-- The convolution `Q * P` of two kernels. -/
abbrev kernelConv {X Y Z : S} (P : D (X ⊗ Y)) (Q : D (Y ⊗ Z)) : D (X ⊗ Z) :=
  (T.push (X ◁ snd Y Z)).obj ((T.tensor _).obj
    ((T.pull (X ◁ fst Y Z)).obj P, (T.pull (snd X (Y ⊗ Z))).obj Q))

/-- The convolution of constant families is the constant family at the convolution. -/
def constConv {X Y Z : S} (P : D (X ⊗ Y)) (Q : D (Y ⊗ Z)) :
    (Functor.const A).obj (T.kernelConv P Q) ≅
      T.conv ((Functor.const A).obj P) ((Functor.const A).obj Q) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp [← prod_id])

include hW

/-- `Φ_{Q * P} ≅ Φ_Q ∘ Φ_P` as functors. -/
def kernelTransformConv {X Y Z : S} (P : D (X ⊗ Y)) (Q : D (Y ⊗ Z)) :
    T.kernelTransform (T.kernelConv P Q) ≅ T.kernelTransform P ⋙ T.kernelTransform Q :=
  T.transformCongr (T.constConv P Q) (Iso.refl _) ≪≫ T.transformConv hW _ _ _

/-- Convolution of single kernels is associative. -/
def kernelConvAssoc {X Y Z U : S} (P : D (X ⊗ Y)) (Q : D (Y ⊗ Z)) (R : D (Z ⊗ U)) :
    T.kernelConv (T.kernelConv P Q) R ≅ T.kernelConv P (T.kernelConv Q R) :=
  (T.convAssoc hW ((Functor.const (Discrete PUnit.{1})).obj P) ((Functor.const _).obj Q)
    ((Functor.const _).obj R)).app ⟨PUnit.unit⟩

end KernelTheory

end FourierMukai
