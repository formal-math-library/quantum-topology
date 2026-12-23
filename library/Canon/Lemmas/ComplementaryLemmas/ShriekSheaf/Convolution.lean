import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The unit of the convolution product

In a sheaf formalism the direct image with compact supports of the constant sheaf along the zero
of an additive monoid object is a unit of the convolution product, once the addition is
compactifiable. So the convolution product determines its factors, and it is not constant unless all
objects are isomorphic.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.ShriekSheaf

variable {C : Type u} [Category.{v} C]

section Section

variable (F : ShriekSheafFormalism.{w} C)

/-- For a section `s` of a compactifiable map `f`, `f_! s_! K ≅ K`. -/
lemma nonempty_pushShriek_section {X Y : C} {s : Y ⟶ X} {f : X ⟶ Y} (hs : s ≫ f = 𝟙 Y)
    (hf : F.compactifiable f) (K : F.D Y) :
    Nonempty ((F.pushShriek f).obj ((F.pushShriek s).obj K) ≅ K) := by
  obtain ⟨i⟩ := F.pushShriekComp (F.compactifiable_section hs hf) hf
  exact ⟨(i.app K).symm ≪≫ eqToIso (by rw [hs]) ≪≫ (F.pushShriekId Y).app K⟩

/-- For `s ≫ g = 𝟙`, `s^* g^* K ≅ K`. -/
lemma nonempty_pull_section {X Y : C} {s : Y ⟶ X} {g : X ⟶ Y} (hs : s ≫ g = 𝟙 Y) (K : F.D Y) :
    Nonempty ((F.pull s).obj ((F.pull g).obj K) ≅ K) :=
  ⟨((F.pullComp s g).app K).symm ≪≫ eqToIso (by rw [hs]) ≪≫ (F.pullId Y).app K⟩

end Section

variable [CartesianMonoidalCategory C]

section Product

/-- The map `f × 𝟙` is the base change of `f` along the first projection. -/
lemma isPullback_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    IsPullback (fst X Z) (f ▷ Z) f (fst Y Z) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => lift s.fst (s.snd ≫ snd Y Z))
    (fun s => by simp) (fun s => ?_) (fun s m h h' => ?_)⟩⟩
  · ext
    · simpa using s.condition
    · simp
  · ext
    · simpa using h
    · simpa using h' =≫ snd Y Z

/-- The map `𝟙 × f` is the base change of `f` along the second projection. -/
lemma isPullback_whiskerLeft {X Y : C} (Z : C) (f : X ⟶ Y) :
    IsPullback (snd Z X) (Z ◁ f) f (snd Z Y) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => lift (s.snd ≫ fst Z Y) s.fst)
    (fun s => by simp) (fun s => ?_) (fun s m h h' => ?_)⟩⟩
  · ext
    · simp
    · simpa using s.condition
  · ext
    · simpa using h' =≫ fst Z Y
    · simpa using h

/-- Products of compactifiable maps are compactifiable. -/
lemma compactifiable_tensorHom (F : ShriekSheafFormalism.{w} C) {X Y X' Y' : C} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : F.compactifiable f) (hf' : F.compactifiable f') :
    F.compactifiable (f ⊗ₘ f') := by
  rw [tensorHom_def]
  exact F.compactifiable_comp (F.compactifiable_baseChange (isPullback_whiskerRight f X') hf)
    (F.compactifiable_baseChange (isPullback_whiskerLeft Y f') hf')

end Product

variable (E : C) [AddMonObj E]

/-- The map `x ↦ (x, 0)`. -/
abbrev inl : E ⟶ E ⊗ E := lift (𝟙 E) (toUnit E ≫ AddMonObj.zero)

/-- The map `x ↦ (0, x)`. -/
abbrev inr : E ⟶ E ⊗ E := lift (toUnit E ≫ AddMonObj.zero) (𝟙 E)

/-- The square of `x ↦ (x, 0)` and `y ↦ (0, y)` is cartesian: the two agree only at `0`. -/
lemma isPullback_zero_zero :
    IsPullback (AddMonObj.zero : 𝟙_ C ⟶ E) (AddMonObj.zero : 𝟙_ C ⟶ E) (inl E) (inr E) := by
  refine ⟨⟨?_⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => toUnit _) (fun s => ?_) (fun s => ?_)
    (fun s m _ _ => toUnit_unique _ _)⟩⟩
  · ext
    · simp
    · simp
  · have h := s.condition =≫ fst E E
    simpa using h.symm
  · have h := s.condition =≫ snd E E
    simpa using h

/-- The point `0` of `E` pulled back along the second projection is `x ↦ (x, 0)`. -/
lemma isPullback_zero_snd :
    IsPullback (toUnit E) (inl E) (AddMonObj.zero : 𝟙_ C ⟶ E) (snd E E) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd ≫ fst E E)
    (fun s => toUnit_unique _ _) (fun s => ?_) (fun s m _ hm => ?_)⟩⟩
  · ext
    · simp
    · simpa using (toUnit_unique _ s.fst =≫ AddMonObj.zero).trans s.condition
  · simpa using hm =≫ fst E E

/-- The point `0` of `E` pulled back along the first projection is `x ↦ (0, x)`. -/
lemma isPullback_zero_fst :
    IsPullback (toUnit E) (inr E) (AddMonObj.zero : 𝟙_ C ⟶ E) (fst E E) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd ≫ snd E E)
    (fun s => toUnit_unique _ _) (fun s => ?_) (fun s m _ hm => ?_)⟩⟩
  · ext
    · simpa using (toUnit_unique _ s.fst =≫ AddMonObj.zero).trans s.condition
    · simp
  · simpa using hm =≫ snd E E

section Unit

variable {E} (F : ShriekSheafFormalism.{w} C)
  (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E))

include hE

/-- With the addition of `E` the map `x ↦ (x, 0)` is compactifiable, as a section of it. -/
lemma compactifiable_inl : F.compactifiable (inl E) :=
  F.compactifiable_section (AddMonObj.lift_comp_zero_right _ _) hE

/-- With the addition of `E` the map `x ↦ (0, x)` is compactifiable, as a section of it. -/
lemma compactifiable_inr : F.compactifiable (inr E) :=
  F.compactifiable_section (AddMonObj.lift_comp_zero_left _ _) hE

/-- With the addition of `E` the zero of `E` is compactifiable. -/
lemma compactifiable_zero : F.compactifiable (AddMonObj.zero : 𝟙_ C ⟶ E) :=
  F.compactifiable_baseChange (isPullback_zero_zero E) (compactifiable_inl F hE)

/-- The skyscraper `0_! ℚ_ℓ` is a right unit of the convolution product: `K * 0_! ℚ_ℓ ≅ K`. -/
theorem nonempty_convolution_zero (K : F.D E) : Nonempty ((F.convolution E hE).obj
    (K, (F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ E)).obj (𝟙_ _)) ≅ K) := by
  obtain ⟨b⟩ := F.baseChange (isPullback_zero_snd E) (compactifiable_zero F hE)
  obtain ⟨p⟩ := F.projectionLeft (compactifiable_inl F hE)
  obtain ⟨i⟩ := nonempty_pushShriek_section F (AddMonObj.lift_comp_zero_right (𝟙 E) (toUnit E)) hE K
  obtain ⟨j⟩ := nonempty_pull_section F (show inl E ≫ fst E E = 𝟙 E from lift_fst _ _) K
  let e : (F.pull (snd E E)).obj ((F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ E)).obj (𝟙_ _)) ≅
      (F.pushShriek (inl E)).obj (𝟙_ _) :=
    b.app _ ≪≫ (F.pushShriek _).mapIso (Functor.Monoidal.εIso (F.pull (toUnit E))).symm
  exact ⟨(F.pushShriek _).mapIso (whiskerLeftIso _ e ≪≫
    (p.app ((F.pull (fst E E)).obj K, 𝟙_ _)).symm ≪≫
      (F.pushShriek _).mapIso (ρ_ _ ≪≫ j)) ≪≫ i⟩

/-- The skyscraper `0_! ℚ_ℓ` is a left unit of the convolution product: `0_! ℚ_ℓ * K ≅ K`. -/
theorem nonempty_zero_convolution (K : F.D E) : Nonempty ((F.convolution E hE).obj
    ((F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ E)).obj (𝟙_ _), K) ≅ K) := by
  obtain ⟨b⟩ := F.baseChange (isPullback_zero_fst E) (compactifiable_zero F hE)
  obtain ⟨p⟩ := F.projectionRight (compactifiable_inr F hE)
  obtain ⟨i⟩ := nonempty_pushShriek_section F (AddMonObj.lift_comp_zero_left (toUnit E) (𝟙 E)) hE K
  obtain ⟨j⟩ := nonempty_pull_section F (show inr E ≫ snd E E = 𝟙 E from lift_snd _ _) K
  let e : (F.pull (fst E E)).obj ((F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ E)).obj (𝟙_ _)) ≅
      (F.pushShriek (inr E)).obj (𝟙_ _) :=
    b.app _ ≪≫ (F.pushShriek _).mapIso (Functor.Monoidal.εIso (F.pull (toUnit E))).symm
  exact ⟨(F.pushShriek _).mapIso (whiskerRightIso e _ ≪≫
    (p.app (𝟙_ _, (F.pull (snd E E)).obj K)).symm ≪≫
      (F.pushShriek _).mapIso (λ_ _ ≪≫ j)) ≪≫ i⟩

end Unit

end ComplementaryLemmas.ShriekSheaf
