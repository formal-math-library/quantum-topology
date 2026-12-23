import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution

/-!
# Kernels supported on correspondences

For a correspondence `a : M ⟶ X`, `b : M ⟶ Y` and an object `L` on `M` the pushforward of `L`
along `(a, b) : M ⟶ X ⊗ Y` is a kernel.  We compute its transform, its convolutions with other
kernels, and the convolution of two of them along a fibre product with base change, which is the
form in which transverse intersections enter; the diagonal gives the identity kernel.

## Main results

* `FourierMukai.KernelTheory.transformGraph`: the transform is pullback, tensor, pushforward.
* `FourierMukai.KernelTheory.convGraphGraph`: two correspondences convolve to the fibre product.
* `FourierMukai.KernelTheory.convDiagonalLeft`, `convDiagonalRight`: the diagonal is neutral.
-/

universe w v₁ v₂ u₁ u₂ u₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace FourierMukai

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]

/-- Pulling a graph back along `X ⊗ (Y ⊗ Z) ⟶ X ⊗ Y` gives the graph times `Z`. -/
theorem isPullback_lift_whiskerLeft_fst {M X Y : S} (a : M ⟶ X) (b : M ⟶ Y) (Z : S) :
    IsPullback (fst M Z) (lift (fst M Z ≫ a) (b ▷ Z)) (lift a b) (X ◁ fst Y Z) :=
  ⟨⟨by ext <;> simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.fst (s.snd ≫ snd X (Y ⊗ Z) ≫ snd Y Z))
    (fun s => by simp)
    (fun s => by
      ext
      · simpa using s.condition =≫ fst X Y
      · simpa using s.condition =≫ snd X Y
      · simp)
    (fun s m h₁ h₂ => by
      ext
      · simp [h₁]
      · simp [← h₂])⟩⟩

/-- The fibre product of two correspondences as the pullback of a graph. -/
theorem isPullback_graph {P M M' Y Z : S} {p : P ⟶ M} {q : P ⟶ M'} {b : M ⟶ Y} {c : M' ⟶ Y}
    (h : IsPullback p q b c) (d : M' ⟶ Z) :
    IsPullback q (lift p (q ≫ d)) (lift c d) (b ▷ Z) :=
  ⟨⟨by ext <;> simp [h.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => h.lift (s.snd ≫ fst M Z) s.fst
      (by simpa using (s.condition =≫ fst Y Z).symm))
    (fun s => by simp)
    (fun s => by
      ext
      · simp
      · simpa using s.condition =≫ snd Y Z)
    (fun s m h₁ h₂ => by
      apply h.hom_ext
      · simp [← h₂]
      · simp [h₁])⟩⟩

namespace KernelTheory

variable {W : MorphismProperty S} {D : S → Type u₂} [∀ X, Category.{v₂} (D X)]
  (T : KernelTheory W D) {A : Type u₃} [Category.{w} A]

/-- The family of kernels supported on a correspondence. -/
abbrev graphKernel {M X Y : S} (a : M ⟶ X) (b : M ⟶ Y) (L : A ⥤ D M) : A ⥤ D (X ⊗ Y) :=
  L ⋙ T.push (lift a b)

/-- The transform by a kernel on a correspondence is pullback, tensor and pushforward. -/
def transformGraph {M X Y : S} (a : M ⟶ X) (b : M ⟶ Y) (L : A ⥤ D M) (F : A ⥤ D X) :
    T.transform (T.graphKernel a b L) F ≅ T.ten (F ⋙ T.pull a) L ⋙ T.push b :=
  Functor.isoWhiskerRight ((T.pushTen (lift a b) _ L).symm) _ ≪≫
    T.pushPush (h := b) (by simp) _ ≪≫
    Functor.isoWhiskerRight (T.tenCongr (T.pullPull (by simp) F) (Iso.refl L)) _

/-- The transform by the diagonal is the identity. -/
def transformDiagonal {X : S} (F : A ⥤ D X) :
    T.transform (T.graphKernel (𝟙 X) (𝟙 X) (T.unitFamily X)) F ≅ F :=
  T.transformGraph _ _ _ F ≪≫ T.pushSelf rfl _ ≪≫ T.tenUnit _ ≪≫ T.pullSelf rfl F

variable (hW : ProjectionsIn W)
include hW

/-- Convolution with a correspondence on the side applied first. -/
def convGraphLeft {M X Y Z : S} (a : M ⟶ X) (b : M ⟶ Y) (L : A ⥤ D M) (Q : A ⥤ D (Y ⊗ Z)) :
    T.conv (T.graphKernel a b L) Q ≅
      T.ten (L ⋙ T.pull (fst M Z)) (Q ⋙ T.pull (b ▷ Z)) ⋙ T.push (a ▷ Z) :=
  Functor.isoWhiskerRight
      (T.tenCongr (T.pushPull (isPullback_lift_whiskerLeft_fst a b Z)
            (hW.whiskerLeft_fst_mem X Y Z) L) (Iso.refl _) ≪≫
        (T.tenPush (lift (fst M Z ≫ a) (b ▷ Z)) _ _).symm) _ ≪≫
    T.pushPush (h := a ▷ Z) (by ext <;> simp) _ ≪≫
    Functor.isoWhiskerRight (T.tenCongr (Iso.refl _) (T.pullPull (by simp) Q)) _

/-- Convolution with a correspondence on the side applied last. -/
def convGraphRight {M X Y Z : S} (c : M ⟶ Y) (d : M ⟶ Z) (P : A ⥤ D (X ⊗ Y)) (N : A ⥤ D M) :
    T.conv P (T.graphKernel c d N) ≅
      T.ten (P ⋙ T.pull (X ◁ c)) (N ⋙ T.pull (snd X M)) ⋙ T.push (X ◁ d) :=
  Functor.isoWhiskerRight
      (T.tenCongr (Iso.refl _) (T.pushPull (isPullback_snd_whiskerLeft X (lift c d))
            (hW.snd_mem X (Y ⊗ Z)) N) ≪≫
        (T.pushTen (X ◁ lift c d) _ _).symm) _ ≪≫
    T.pushPush (h := X ◁ d) (by ext <;> simp) _ ≪≫
    Functor.isoWhiskerRight (T.tenCongr (T.pullPull (by ext <;> simp) P) (Iso.refl _)) _

/-- The diagonal is neutral for convolution on the side applied first. -/
def convDiagonalLeft {X Z : S} (Q : A ⥤ D (X ⊗ Z)) :
    T.conv (T.graphKernel (𝟙 X) (𝟙 X) (T.unitFamily X)) Q ≅ Q :=
  T.convGraphLeft hW _ _ _ Q ≪≫ T.pushSelf (by simp) _ ≪≫
    T.tenCongr (T.unitPull _) (T.pullSelf (by simp) Q) ≪≫ T.unitTen Q

/-- The diagonal is neutral for convolution on the side applied last. -/
def convDiagonalRight {X Y : S} (P : A ⥤ D (X ⊗ Y)) :
    T.conv P (T.graphKernel (𝟙 Y) (𝟙 Y) (T.unitFamily Y)) ≅ P :=
  T.convGraphRight hW _ _ P _ ≪≫ T.pushSelf (by simp) _ ≪≫
    T.tenCongr (T.pullSelf (by simp) P) (T.unitPull _) ≪≫ T.tenUnit P

/-- Two correspondences convolve to their fibre product, given base change for the pullback of
the second graph along the first; `p` and `q` are the projections of the fibre product. -/
def convGraphGraph {P M M' X Y Z : S} (a : M ⟶ X) (b : M ⟶ Y) (c : M' ⟶ Y) (d : M' ⟶ Z)
    (p : P ⟶ M) (q : P ⟶ M') (L : A ⥤ D M) (N : A ⥤ D M')
    (e : (N ⋙ T.push (lift c d)) ⋙ T.pull (b ▷ Z) ≅
      (N ⋙ T.pull q) ⋙ T.push (lift p (q ≫ d))) :
    T.conv (T.graphKernel a b L) (T.graphKernel c d N) ≅
      T.graphKernel (p ≫ a) (q ≫ d) (T.ten (L ⋙ T.pull p) (N ⋙ T.pull q)) :=
  T.convGraphLeft hW a b L _ ≪≫
    Functor.isoWhiskerRight
      (T.tenCongr (Iso.refl _) e ≪≫ (T.pushTen (lift p (q ≫ d)) _ _).symm) _ ≪≫
    T.pushPush (h := lift (p ≫ a) (q ≫ d)) (by ext <;> simp) _ ≪≫
    Functor.isoWhiskerRight (T.tenCongr (T.pullPull (by simp) L) (Iso.refl _)) _

/-- Two correspondences convolve to their fibre product when the first one is flat enough for
base change. -/
def convGraphGraphOfMem {P M M' X Y Z : S} (a : M ⟶ X) {b : M ⟶ Y} {c : M' ⟶ Y} (d : M' ⟶ Z)
    {p : P ⟶ M} {q : P ⟶ M'} (h : IsPullback p q b c) (hb : W (b ▷ Z)) (L : A ⥤ D M)
    (N : A ⥤ D M') :
    T.conv (T.graphKernel a b L) (T.graphKernel c d N) ≅
      T.graphKernel (p ≫ a) (q ≫ d) (T.ten (L ⋙ T.pull p) (N ⋙ T.pull q)) :=
  T.convGraphGraph hW a b c d p q L N (T.pushPull (isPullback_graph h d) hb N)

end KernelTheory

end FourierMukai
