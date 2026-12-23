import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.Convolution
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The Fourier–Deligne transform of a convolution product

For a pairing that is additive in its first variable the Fourier–Deligne transform turns the
convolution product into the tensor product (Laumon, 1.2.2.7). It uses all laws of the direct image
with compact supports.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.ShriekSheaf

variable {C : Type u} [Category.{v} C] (F : ShriekSheafFormalism.{w} C)

/-- The Künneth formula: over a cartesian square of compactifiable maps to `S`, the direct image of
an external product is the tensor product of the direct images. -/
theorem nonempty_kunneth {W X Y S : C} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (sq : IsPullback p q f g) (hf : F.compactifiable f) (hg : F.compactifiable g) (K : F.D X)
    (L : F.D Y) : Nonempty ((F.pushShriek (p ≫ f)).obj ((F.pull p).obj K ⊗ (F.pull q).obj L) ≅
      (F.pushShriek f).obj K ⊗ (F.pushShriek g).obj L) := by
  have hp : F.compactifiable p := F.compactifiable_baseChange sq.flip hg
  obtain ⟨c⟩ := F.pushShriekComp hp hf
  obtain ⟨l⟩ := F.projectionLeft hp
  obtain ⟨b⟩ := F.baseChange sq.flip hg
  obtain ⟨r⟩ := F.projectionRight hf
  exact ⟨c.app _ ≪≫ (F.pushShriek f).mapIso (l.app (K, (F.pull q).obj L) ≪≫
    whiskerLeftIso K (b.app L).symm) ≪≫ r.app (K, (F.pushShriek g).obj L)⟩

variable [CartesianMonoidalCategory C]

/-- The square of the two projections `E × E × E' → E × E'` over `E'` is cartesian. -/
lemma isPullback_projections (E E' : C) :
    IsPullback (fst E E ▷ E') (snd E E ▷ E') (snd E E') (snd E E') := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s => lift (lift (s.fst ≫ fst E E') (s.snd ≫ fst E E')) (s.fst ≫ snd E E'))
    (fun s => ?_) (fun s => ?_) (fun s m h h' => ?_)⟩⟩
  · ext <;> simp
  · ext
    · simp
    · simpa using s.condition
  · ext
    · simpa using h =≫ fst E E'
    · simpa using h' =≫ fst E E'
    · simpa using h =≫ snd E E'

/-- The pullback of a character sheaf along the sum of two maps is the tensor product of its
pullbacks along the two maps. -/
lemma nonempty_pull_add {X G : C} [AddMonObj G] (L : F.NontrivialCharacterSheaf G) (a b : X ⟶ G) :
    Nonempty ((F.pull (lift a b ≫ AddMonObj.add)).obj L.obj ≅
      (F.pull a).obj L.obj ⊗ (F.pull b).obj L.obj) :=
  ⟨(F.pullComp _ _).app _ ≪≫ (F.pull (lift a b)).mapIso L.addIso ≪≫
    (Functor.Monoidal.μIso (F.pull (lift a b)) _ _).symm ≪≫
      ((((F.pullComp _ _).app _).symm ≪≫ eqToIso (by rw [lift_fst])) ⊗ᵢ
        (((F.pullComp _ _).app _).symm ≪≫ eqToIso (by rw [lift_snd])))⟩

/-- The Fourier–Deligne transform turns the convolution product into the tensor product
(Laumon, 1.2.2.7): `F_ψ(K₁ * K₂) ≅ (F₀ K₁ ⊗ F₀ K₂)[r]`, with `F₀` the transform without its shift,
for a pairing that is additive in the first variable. -/
theorem nonempty_fourierDeligne_convolution {E E' G : C} [AddMonObj E] [AddMonObj G]
    [BraidedCategory (F.D ((E ⊗ E) ⊗ E'))] (pairing : E ⊗ E' ⟶ G)
    (hp : (AddMonObj.add : E ⊗ E ⟶ E) ▷ E' ≫ pairing =
      lift (fst E E ▷ E' ≫ pairing) (snd E E ▷ E' ≫ pairing) ≫ AddMonObj.add)
    (L : F.NontrivialCharacterSheaf G) (r : ℕ)
    (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E)) (hE' : F.compactifiable (snd E E'))
    (K₁ K₂ : F.D E) :
    Nonempty ((F.fourierDeligne pairing L r hE').obj ((F.convolution E hE).obj (K₁, K₂)) ≅
      ((F.fourierDeligne pairing L 0 hE').obj K₁ ⊗
        (F.fourierDeligne pairing L 0 hE').obj K₂)⟦(r : ℤ)⟧) := by
  let m := (AddMonObj.add : E ⊗ E ⟶ E) ▷ E'
  have hm : F.compactifiable m := F.compactifiable_baseChange (isPullback_whiskerRight _ E') hE
  let P := (F.pull pairing).obj L.obj
  let N (K : F.D E) : F.D (E ⊗ E') := (F.pull (fst E E')).obj K ⊗ P
  obtain ⟨b⟩ := F.baseChange (isPullback_whiskerRight (AddMonObj.add : E ⊗ E ⟶ E) E') hE
  obtain ⟨j⟩ := F.projectionRight hm
  obtain ⟨c⟩ := F.pushShriekComp hm hE'
  obtain ⟨k⟩ := nonempty_kunneth F (isPullback_projections E E') hE' hE' (N K₁) (N K₂)
  obtain ⟨l⟩ := nonempty_pull_add F L (fst E E ▷ E' ≫ pairing) (snd E E ▷ E' ≫ pairing)
  let M := (F.pull (fst E E)).obj K₁ ⊗ (F.pull (snd E E)).obj K₂
  -- the two factors of the sheaf on `E × E × E'`
  let u : (F.pull (fst (E ⊗ E) E')).obj M ≅
      (F.pull (fst E E ▷ E')).obj ((F.pull (fst E E')).obj K₁) ⊗
        (F.pull (snd E E ▷ E')).obj ((F.pull (fst E E')).obj K₂) :=
    (Functor.Monoidal.μIso (F.pull _) _ _).symm ≪≫
      ((((F.pullComp _ _).app _).symm ≪≫ eqToIso (by rw [whiskerRight_fst]) ≪≫
          (F.pullComp _ _).app _) ⊗ᵢ
        (((F.pullComp _ _).app _).symm ≪≫ eqToIso (by rw [whiskerRight_fst]) ≪≫
          (F.pullComp _ _).app _))
  let v : (F.pull m).obj P ≅ (F.pull (fst E E ▷ E')).obj P ⊗ (F.pull (snd E E ▷ E')).obj P :=
    ((F.pullComp _ _).app _).symm ≪≫ eqToIso (by rw [hp]) ≪≫ l ≪≫
      ((F.pullComp _ _).app _ ⊗ᵢ (F.pullComp _ _).app _)
  let t : ((F.pull (fst (E ⊗ E) E')).obj M ⊗ (F.pull m).obj P) ≅
      (F.pull (fst E E ▷ E')).obj (N K₁) ⊗ (F.pull (snd E E ▷ E')).obj (N K₂) :=
    (u ⊗ᵢ v) ≪≫ ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _,
      tensorδ_tensorμ _ _ _ _⟩ ≪≫ (Functor.Monoidal.μIso (F.pull _) _ _ ⊗ᵢ
        Functor.Monoidal.μIso (F.pull _) _ _)
  let z (K : F.D E) : (F.fourierDeligne pairing L 0 hE').obj K ≅
      (F.pushShriek (snd E E')).obj (N K) :=
    (shiftFunctorZero' (F.D E') _ rfl).app _
  exact ⟨(shiftFunctor _ (r : ℤ)).mapIso ((F.pushShriek _).mapIso (whiskerRightIso (b.app M) P ≪≫
    (j.app (_, P)).symm) ≪≫ (c.app _).symm ≪≫ (F.pushShriek _).mapIso t ≪≫
      eqToIso (by rw [whiskerRight_snd, whiskerRight_snd]) ≪≫ k ≪≫ ((z K₁).symm ⊗ᵢ (z K₂).symm))⟩

end ComplementaryLemmas.ShriekSheaf
