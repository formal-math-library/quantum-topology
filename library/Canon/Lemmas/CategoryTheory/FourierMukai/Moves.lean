import Canon.Lemmas.CategoryTheory.FourierMukai.Graph

/-!
# Moves on composites of correspondence kernels

Invariance of the Cautis–Kamnitzer kernels under the planar moves reduces to two shapes: a
composite of two correspondences whose fibre product maps isomorphically to the diagonal with
trivial twist, and two composites whose fibre products are isomorphic over the two ends with
matching twists.  We prove both for any kernel theory.

## Main results

* `FourierMukai.KernelTheory.graphKernelCongr`: isomorphic correspondences give isomorphic
  kernels.
* `FourierMukai.KernelTheory.convGraphGraphDiagonal`: a zigzag is the identity kernel.
* `FourierMukai.KernelTheory.convGraphGraphExchange`: two composites over isomorphic fibre
  products agree.
-/

universe w v₁ v₂ u₁ u₂ u₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace FourierMukai.KernelTheory

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S] {W : MorphismProperty S}
  {D : S → Type u₂} [∀ X, Category.{v₂} (D X)] (T : KernelTheory W D)
  {A : Type u₃} [Category.{w} A]

/-- Pushforward along an isomorphism is pullback along its inverse, if base change holds along
the identity of the source. -/
def pushIso {X Y : S} (e : X ≅ Y) (hY : W e.hom) (F : A ⥤ D X) :
    F ⋙ T.push e.hom ≅ F ⋙ T.pull e.inv :=
  (T.pullSelf (f := e.inv ≫ e.hom) e.inv_hom_id _).symm ≪≫ (T.pullPull rfl _).symm ≪≫
    Functor.isoWhiskerRight
      (T.pushPull (IsPullback.of_horiz_isIso (fst := 𝟙 X) (snd := 𝟙 X) ⟨rfl⟩) hY F ≪≫
        T.pushSelf rfl _ ≪≫ T.pullSelf rfl F) _

/-- Isomorphic correspondences with isomorphic twists give isomorphic kernels. -/
def graphKernelCongr {M M' X Y : S} (e : M ≅ M') (he : W e.hom) {a : M ⟶ X} {b : M ⟶ Y}
    {a' : M' ⟶ X} {b' : M' ⟶ Y} (ha : e.hom ≫ a' = a) (hb : e.hom ≫ b' = b)
    {L : A ⥤ D M} {L' : A ⥤ D M'} (l : L ≅ L' ⋙ T.pull e.hom) :
    T.graphKernel a b L ≅ T.graphKernel a' b' L' :=
  (T.pushPush (f := e.hom) (g := lift a' b') (by ext <;> simp [ha, hb]) L).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight l _ ≪≫ T.pushIso e he _ ≪≫ T.pullPull e.inv_hom_id L' ≪≫
        T.pullSelf rfl L') _

variable (hW : ProjectionsIn W)
include hW

/-- **A zigzag of correspondences is the identity kernel**: the fibre product maps isomorphically
to `X` by both outer maps and the product of the twists is trivial. -/
def convGraphGraphDiagonal {M M' X Y : S} (a : M ⟶ X) (b : M ⟶ Y) (c : M' ⟶ Y) (d : M' ⟶ X)
    {P : S} (e : P ≅ X) (he : W e.hom) (p : P ⟶ M) (q : P ⟶ M') (hp : p ≫ a = e.hom)
    (hq : q ≫ d = e.hom) (L : A ⥤ D M) (N : A ⥤ D M')
    (bc : (N ⋙ T.push (lift c d)) ⋙ T.pull (b ▷ X) ≅
      (N ⋙ T.pull q) ⋙ T.push (lift p (q ≫ d)))
    (twist : T.ten (L ⋙ T.pull p) (N ⋙ T.pull q) ≅ T.unitFamily P) :
    T.conv (T.graphKernel a b L) (T.graphKernel c d N) ≅
      T.graphKernel (𝟙 X) (𝟙 X) (T.unitFamily X) :=
  T.convGraphGraph hW a b c d p q L N bc ≪≫
    T.graphKernelCongr e he (by simp [hp]) (by simp [hq]) (twist ≪≫ (T.unitPull e.hom).symm)

/-- **Two composites of correspondences agree** when their fibre products are isomorphic over
both ends, with isomorphic twists. -/
def convGraphGraphExchange {M M' N₁ N₂ X Y Y' Z P P' : S} (a : M ⟶ X) (b : M ⟶ Y) (c : M' ⟶ Y)
    (d : M' ⟶ Z) (a' : N₁ ⟶ X) (b' : N₁ ⟶ Y') (c' : N₂ ⟶ Y') (d' : N₂ ⟶ Z) (p : P ⟶ M)
    (q : P ⟶ M') (p' : P' ⟶ N₁) (q' : P' ⟶ N₂) (L : A ⥤ D M) (N : A ⥤ D M') (L' : A ⥤ D N₁)
    (N' : A ⥤ D N₂)
    (bc : (N ⋙ T.push (lift c d)) ⋙ T.pull (b ▷ Z) ≅
      (N ⋙ T.pull q) ⋙ T.push (lift p (q ≫ d)))
    (bc' : (N' ⋙ T.push (lift c' d')) ⋙ T.pull (b' ▷ Z) ≅
      (N' ⋙ T.pull q') ⋙ T.push (lift p' (q' ≫ d')))
    (e : P ≅ P') (he : W e.hom) (hl : e.hom ≫ p' ≫ a' = p ≫ a) (hr : e.hom ≫ q' ≫ d' = q ≫ d)
    (twist : T.ten (L ⋙ T.pull p) (N ⋙ T.pull q) ≅
      T.ten (L' ⋙ T.pull p') (N' ⋙ T.pull q') ⋙ T.pull e.hom) :
    T.conv (T.graphKernel a b L) (T.graphKernel c d N) ≅
      T.conv (T.graphKernel a' b' L') (T.graphKernel c' d' N') :=
  T.convGraphGraph hW a b c d p q L N bc ≪≫ T.graphKernelCongr e he hl hr twist ≪≫
    (T.convGraphGraph hW a' b' c' d' p' q' L' N' bc').symm

end FourierMukai.KernelTheory
