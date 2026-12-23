import Canon.AlgebraicGeometry.Perverse.FourierDeligne.Finite
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.Convolution
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# The Fourier–Deligne transform through compactifications

Formula (1.4.1.1) of Laumon: for monomorphisms `a : A → D` and `a' : A' → D'` the transform through
the compactified kernel is the Fourier–Deligne transform extended by zero along `a'`. It uses all
laws of the direct image with compact supports.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.ShriekSheaf

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

variable (F : ShriekSheafFormalism.{w} C)

omit [CartesianMonoidalCategory C] in
/-- For a compactifiable monomorphism `f`, `f^* f_! K ≅ K`: extension by zero changes nothing on the
subspace. -/
lemma nonempty_pull_pushShriek_of_mono {X Y : C} {f : X ⟶ Y} [Mono f] (hf : F.compactifiable f)
    (K : F.D X) : Nonempty ((F.pull f).obj ((F.pushShriek f).obj K) ≅ K) := by
  obtain ⟨b⟩ := F.baseChange (IsKernelPair.id_of_mono f) hf
  exact ⟨b.app K ≪≫ (F.pushShriekId X).app _ ≪≫ (F.pullId X).app K⟩

/-- Formula (1.4.1.1): the transform through the compactified kernel is the Fourier–Deligne
transform extended by zero along `a'`. -/
theorem nonempty_rankOneFourierDeligneCompactified {A A' D D' G : C} [AddMonObj G] (a : A ⟶ D)
    (a' : A' ⟶ D') [Mono a] (pairing : A ⊗ A' ⟶ G) (L : F.NontrivialCharacterSheaf G)
    (ha : F.compactifiable a) (ha' : F.compactifiable a') (hD : F.compactifiable (snd D D'))
    (hA : F.compactifiable (snd A A')) (K : F.D A) :
    Nonempty ((F.rankOneFourierDeligneCompactified a a' pairing L ha ha' hD).obj K ≅
      (F.pushShriek a').obj ((F.fourierDeligne pairing L 1 hA).obj K)) := by
  have hj := compactifiable_tensorHom F ha ha'
  obtain ⟨p⟩ := F.projectionLeft hj
  obtain ⟨i⟩ := nonempty_pull_pushShriek_of_mono F ha K
  obtain ⟨c⟩ := F.pushShriekComp hj hD
  obtain ⟨c'⟩ := F.pushShriekComp hA ha'
  obtain ⟨t⟩ := F.pushShriekShift ha' 1
  let P := (F.pull pairing).obj L.obj
  let e : (F.pull (a ⊗ₘ a')).obj ((F.pull (fst D D')).obj ((F.pushShriek a).obj K)) ≅
      (F.pull (fst A A')).obj K :=
    ((F.pullComp _ _).app _).symm ≪≫ eqToIso (by rw [tensorHom_fst]) ≪≫ (F.pullComp _ _).app _ ≪≫
      (F.pull _).mapIso i
  let q : (F.pushShriek (snd D D')).obj ((F.pull (fst D D')).obj ((F.pushShriek a).obj K) ⊗
      F.compactifiedKernel a a' pairing L ha ha') ≅
      (F.pushShriek a').obj ((F.pushShriek (snd A A')).obj ((F.pull (fst A A')).obj K ⊗ P)) :=
    (F.pushShriek _).mapIso ((p.app (_, P)).symm ≪≫
      (F.pushShriek _).mapIso (whiskerRightIso e P)) ≪≫ (c.app _).symm ≪≫
        eqToIso (by rw [tensorHom_snd]) ≪≫ c'.app _
  exact ⟨(shiftFunctor _ (1 : ℤ)).mapIso q ≪≫ (t.app _).symm⟩

end ComplementaryLemmas.ShriekSheaf
