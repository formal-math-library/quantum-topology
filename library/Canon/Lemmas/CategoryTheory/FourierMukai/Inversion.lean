import Canon.Lemmas.CategoryTheory.FourierMukai.Adjoints
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Fourier inversion for kernels on a group object

Let `A` be a group object, `P` a kernel on `A ⊗ B` which is multiplicative in `A`, and suppose
that the pushforward of `P` to `A` is supported at the origin, `e_* Σ`. In any kernel theory with
base change along the projections and the multiplication, the transform by `P` followed by the
transform in the other direction is inversion twisted by `Σ`, and the transform by `P` turns
convolution into tensor product.

## Main results

* `FourierMukai.KernelTheory.inversion`: `Ψ_P Φ_P ≅ inv^* (-) ⊗ Σ`.
* `FourierMukai.KernelTheory.inversionExchange`: the same when `P` is multiplicative in the second
  factor, for `Φ_P Ψ_P`.
* `FourierMukai.KernelTheory.transformPushMul`: `Φ_P (m_*(F ⊠ G)) ≅ Φ_P F ⊗ Φ_P G`.
-/

universe w v₁ v₂ u₁ u₂ u₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Limits

noncomputable section

namespace FourierMukai

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]

/-- The antidiagonal is the fibre of the multiplication over the origin. -/
theorem isPullback_lift_inv_id (A : S) [GrpObj A] :
    IsPullback (toUnit A) (lift ι[A] (𝟙 A)) η[A] μ[A] :=
  ⟨⟨(GrpObj.left_inv (X := A)).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd ≫ snd A A)
    (fun s => toUnit_unique _ _)
    (fun s => by
      have h : (s.snd ≫ fst A A) * (s.snd ≫ snd A A) = 1 := by
        rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id, ← s.condition, Hom.one_def,
          toUnit_unique s.fst (toUnit _)]
      ext
      · rw [Category.assoc, Category.assoc, lift_fst, ← Category.assoc, ← Hom.inv_def]
        exact (eq_inv_of_mul_eq_one_left h).symm
      · simp)
    (fun s m _ h₂ => by simp [← h₂])⟩⟩

/-- Pulling `f` back along a first projection gives `f ▷ B`. -/
theorem isPullback_whiskerRight_fst {X' X : S} (f : X' ⟶ X) (B : S) :
    IsPullback (fst X' B) (f ▷ B) f (fst X B) :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.fst (s.snd ≫ snd X B))
    (fun s => by simp)
    (fun s => by
      ext
      · simp [s.condition]
      · simp)
    (fun s m h₁ h₂ => by
      ext
      · simp [h₁]
      · simp [← h₂])⟩⟩

/-- Two copies of a product over the second factor. -/
theorem isPullback_whiskerRight_snd (X Y B : S) :
    IsPullback (fst X Y ▷ B) (snd X Y ▷ B) (snd X B) (snd Y B) :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift (lift (s.fst ≫ fst X B) (s.snd ≫ fst Y B)) (s.fst ≫ snd X B))
    (fun s => by ext <;> simp)
    (fun s => by
      ext
      · simp
      · simp [s.condition])
    (fun s m h₁ h₂ => by ext <;> simp [← h₁, ← h₂])⟩⟩

/-- Multiplication of the first factors of `A ⊗ (A ⊗ B)` over the projection to `A ⊗ A`. -/
theorem isPullback_associator_whiskerRight {A' A : S} (f : A' ⊗ A' ⟶ A) (B : S) :
    IsPullback ((α_ A' A' B).inv ≫ f ▷ B) (A' ◁ fst A' B) (fst A B) f :=
  (isPullback_whiskerRight_fst f B).flip.of_iso (α_ A' A' B) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by ext <;> simp) (by simp) (by simp)

/-- Multiplication of the last factors of `(A ⊗ B) ⊗ B` over the projection to `B ⊗ B`. -/
theorem isPullback_associator_whiskerLeft (A : S) {B' B : S} (f : B' ⊗ B' ⟶ B) :
    IsPullback ((α_ A B' B').hom ≫ A ◁ f) (snd A B' ▷ B') (snd A B) f :=
  (isPullback_snd_whiskerLeft A f).flip.of_iso (α_ A B' B').symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by ext <;> simp) (by simp) (by simp)

namespace KernelTheory

variable {W : MorphismProperty S} {D : S → Type u₂} [∀ X, Category.{v₂} (D X)]
  (T : KernelTheory W D) {I : Type u₃} [Category.{w} I]

/-- The four factors of a product of two products, exchanged in the middle. -/
def tenTenTenComm {X : S} (a b c d : I ⥤ D X) :
    T.ten (T.ten a b) (T.ten c d) ≅ T.ten (T.ten a c) (T.ten b d) :=
  T.tenAssoc _ _ _ ≪≫
    T.tenCongr (Iso.refl a)
      ((T.tenAssoc _ _ _).symm ≪≫ T.tenCongr (T.tenComm b c) (Iso.refl d) ≪≫ T.tenAssoc _ _ _) ≪≫
    (T.tenAssoc _ _ _).symm

/-- A constant family at a tensor product. -/
def constTen {X : S} (x y : D X) :
    (Functor.const I).obj ((T.tensor X).obj (x, y)) ≅
      T.ten ((Functor.const I).obj x) ((Functor.const I).obj y) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp [← prod_id])

/-- **The Künneth formula over a cartesian square.** -/
def pushTenPullPull {P X Y Z : S} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (hg : W g) {c : P ⟶ Z} (hc : b ≫ g = c) (u : I ⥤ D X)
    (v : I ⥤ D Y) :
    T.ten (u ⋙ T.pull a) (v ⋙ T.pull b) ⋙ T.push c ≅ T.ten (u ⋙ T.push f) (v ⋙ T.push g) :=
  (T.pushPush hc _).symm ≪≫
    Functor.isoWhiskerRight
      (T.tenPush b _ v ≪≫ T.tenCongr (T.pushPull h hg u).symm (Iso.refl v)) _ ≪≫
    T.pushTen g _ v

variable {A B : S}

/-- Two pullbacks of a multiplicative kernel multiply to its pullback along the product, after
any further pullback. -/
def tensorPullPull {M X : S} {p₁ p₂ p : M ⟶ X} {P : D X}
    (bx : (T.pull p).obj P ≅ (T.tensor M).obj ((T.pull p₁).obj P, (T.pull p₂).obj P)) {N : S}
    {c : N ⟶ M} {q₁ q₂ q : N ⟶ X} (h₁ : c ≫ p₁ = q₁) (h₂ : c ≫ p₂ = q₂) (h : c ≫ p = q) :
    (T.tensor N).obj ((T.pull q₁).obj P, (T.pull q₂).obj P) ≅ (T.pull q).obj P :=
  (T.tensor N).mapIso (Iso.prod
      ((T.pullComp c p₁ ≪≫ eqToIso (congrArg T.pull h₁)).app P).symm
      ((T.pullComp c p₂ ≪≫ eqToIso (congrArg T.pull h₂)).app P).symm) ≪≫
    ((T.pullTensor c).app ((T.pull p₁).obj P, (T.pull p₂).obj P)).symm ≪≫
    (T.pull c).mapIso bx.symm ≪≫ (T.pullComp c p ≪≫ eqToIso (congrArg T.pull h)).app P

variable [GrpObj A]

/-- The transform by the pullback along the multiplication of an object supported at the origin
is inversion twisted by that object. -/
def transformPullMul (hm : W μ[A]) (E : D (𝟙_ S)) {K : D (A ⊗ A)}
    (e : K ≅ (T.pull μ[A]).obj ((T.push η[A]).obj E)) :
    T.kernelTransform K ≅ T.pull ι[A] ⋙ T.tenRight ((T.pull (toUnit A)).obj E) :=
  T.transformCongr
      ((Functor.const (D A)).mapIso (e ≪≫ (T.baseChange (isPullback_lift_inv_id A) hm).app E) ≪≫
        (Functor.constComp (D A) ((T.pull (toUnit A)).obj E)
          (T.push (lift ι[A] (𝟙 A)))).symm) (Iso.refl _) ≪≫
    T.transformGraph ι[A] (𝟙 A) ((Functor.const (D A)).obj ((T.pull (toUnit A)).obj E))
      (𝟭 (D A)) ≪≫ T.pushSelf rfl _

variable (hW : ProjectionsIn W)
include hW

/-- **Fourier inversion.** If the kernel `P` is multiplicative in the group object `A` and its
pushforward to `A` is `e_* Σ`, the transform by `P` followed by the transform in the other
direction is inversion twisted by `Σ`. -/
def inversion (hm : W μ[A]) (P : D (A ⊗ B)) (E : D (𝟙_ S))
    (bx : (T.pull (μ[A] ▷ B)).obj P ≅ (T.tensor _).obj
      ((T.pull (fst A A ▷ B)).obj P, (T.pull (snd A A ▷ B)).obj P))
    (sigma : (T.push (fst A B)).obj P ≅ (T.push η[A]).obj E) :
    T.kernelTransform P ⋙ (T.pull (snd A B) ⋙ T.tenRight P ⋙ T.push (fst A B)) ≅
      T.pull ι[A] ⋙ T.tenRight ((T.pull (toUnit A)).obj E) :=
  Functor.isoWhiskerLeft _ (T.transformExchange P).symm ≪≫
    (T.kernelTransformConv hW P (T.exchange P)).symm ≪≫
    T.transformPullMul hm E
      ((T.convExchange hW A P).app P ≪≫
        (T.push (A ◁ fst A B)).mapIso
          (T.tensorPullPull bx (c := (α_ A A B).inv) (by ext <;> simp) (by ext <;> simp) rfl) ≪≫
        (T.baseChange (isPullback_associator_whiskerRight μ[A] B) hm).symm.app P ≪≫
        (T.pull μ[A]).mapIso sigma)

/-- **Fourier inversion on the other side.** If the kernel `P` on `B ⊗ A` is multiplicative in
the group object `A` and its pushforward to `A` is `e_* Σ`, the transform in the other direction
followed by the transform by `P` is inversion twisted by `Σ`. -/
def inversionExchange (hm : W μ[A]) (P : D (B ⊗ A)) (E : D (𝟙_ S))
    (bx : (T.pull (B ◁ μ[A])).obj P ≅ (T.tensor _).obj
      ((T.pull (B ◁ fst A A)).obj P, (T.pull (B ◁ snd A A)).obj P))
    (sigma : (T.push (snd B A)).obj P ≅ (T.push η[A]).obj E) :
    (T.pull (snd B A) ⋙ T.tenRight P ⋙ T.push (fst B A)) ⋙ T.kernelTransform P ≅
      T.pull ι[A] ⋙ T.tenRight ((T.pull (toUnit A)).obj E) :=
  Functor.isoWhiskerRight (T.transformExchange P).symm _ ≪≫
    (T.kernelTransformConv hW (T.exchange P) P).symm ≪≫
    T.transformPullMul hm E
      ((T.convGraphLeft hW (snd B A) (fst B A) ((Functor.const (Discrete PUnit.{1})).obj P)
            ((Functor.const _).obj P)).app ⟨PUnit.unit⟩ ≪≫
        (T.push (snd B A ▷ A)).mapIso
          (T.tensorPullPull bx (c := (α_ B A A).hom) (by ext <;> simp) (by ext <;> simp) rfl) ≪≫
        (T.baseChange (isPullback_associator_whiskerLeft B μ[A]) hm).symm.app P ≪≫
        (T.pull μ[A]).mapIso sigma)

/-- **The transform turns convolution into tensor product**, naturally in the two families. -/
def transformPushMul (P : D (A ⊗ B))
    (bx : (T.pull (μ[A] ▷ B)).obj P ≅ (T.tensor _).obj
      ((T.pull (fst A A ▷ B)).obj P, (T.pull (snd A A ▷ B)).obj P))
    (F G : I ⥤ D A) :
    T.transform ((Functor.const I).obj P)
        (T.ten (F ⋙ T.pull (fst A A)) (G ⋙ T.pull (snd A A)) ⋙ T.push μ[A]) ≅
      T.ten (T.transform ((Functor.const I).obj P) F)
        (T.transform ((Functor.const I).obj P) G) :=
  Functor.isoWhiskerRight
      (T.tenCongr
          (T.pushPull (isPullback_whiskerRight_fst μ[A] B) (hW.fst_mem A B) _) (Iso.refl _) ≪≫
        (T.tenPush (μ[A] ▷ B) _ _).symm) _ ≪≫
    T.pushPush (h := snd (A ⊗ A) B) (by simp) _ ≪≫
    Functor.isoWhiskerRight
      (T.tenCongr
          (T.tenPull _ _ _ ≪≫ T.tenCongr
            (T.pullPull rfl F ≪≫
              (T.pullPull (f := fst A A ▷ B) (g := fst A B) (by simp) F).symm)
            (T.pullPull rfl G ≪≫
              (T.pullPull (f := snd A A ▷ B) (g := fst A B) (by simp) G).symm))
          (Functor.constComp _ _ _ ≪≫ (Functor.const I).mapIso bx ≪≫
            T.constTen _ _ ≪≫
            T.tenCongr (Functor.constComp _ _ _).symm (Functor.constComp _ _ _).symm) ≪≫
        T.tenTenTenComm _ _ _ _ ≪≫
        T.tenCongr (T.tenPull (fst A A ▷ B) _ _).symm (T.tenPull (snd A A ▷ B) _ _).symm) _ ≪≫
    T.pushTenPullPull (isPullback_whiskerRight_snd A A B) (hW.snd_mem A B) (by simp) _ _

end KernelTheory

end FourierMukai
