import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiWhisker
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.HomBijective

/-!
# Line bundles isomorphic locally on the base

Let `(X, x)` be a pointed scheme over `B`. Being isomorphic locally on `S` is an equivalence
relation on modules on `X ×_B S`, stable under base change. If functions on opens of every
`B`-scheme `S` give all functions over their preimages in `X ×_B S`, line bundles related in this
way have the same morphisms as their restrictions along `x`.

## Main results

* `AlgebraicGeometry.IsLocallyIsoOverBase`, `AlgebraicGeometry.bijective_pullback_sectionAlong_map`,
  `AlgebraicGeometry.exists_iso_map_eq`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- The two ways round a commutative square of inverse images agree. -/
def squareIso {P Q S T : Scheme.{u}} {s : S ⟶ P} {s' : T ⟶ Q} {m : Q ⟶ P} {f : T ⟶ S}
    (h : s' ≫ m = f ≫ s) (L : P.Modules) :
    (pullback s').obj ((pullback m).obj L) ≅ (pullback f).obj ((pullback s).obj L) :=
  (pullbackComp s' m).app L ≪≫ (pullbackCongr h).app L ≪≫ ((pullbackComp f s).app L).symm

end Scheme.Modules

open Scheme.Modules

variable {B : Scheme.{u}} {X : Over B}

/-- Two modules on `X ×_B S` are isomorphic locally on `S`. -/
def IsLocallyIsoOverBase {S : Over B} (L L' : (X ⊗ S).left.Modules) : Prop :=
  ∀ q : S.left, ∃ (U : Over B) (j : U ⟶ S), IsOpenImmersion j.left ∧ q ∈ Set.range j.left ∧
    Nonempty ((Scheme.Modules.pullback (X ◁ j).left).obj L ≅
      (Scheme.Modules.pullback (X ◁ j).left).obj L')

/-- Inverse images along composites of base changes. -/
def pullbackWhiskerIso {R T S : Over B} (a : R ⟶ T) (f : T ⟶ S) (L : (X ⊗ S).left.Modules) :
    (Scheme.Modules.pullback (X ◁ a).left).obj ((Scheme.Modules.pullback (X ◁ f).left).obj L) ≅
      (Scheme.Modules.pullback (X ◁ (a ≫ f)).left).obj L :=
  (pullbackComp _ _).app L ≪≫ (pullbackCongr (by
    rw [← Over.comp_left, MonoidalCategory.whiskerLeft_comp])).app L

namespace IsLocallyIsoOverBase

variable {S : Over B} {L L' L'' : (X ⊗ S).left.Modules}

lemma of_iso (e : L ≅ L') : IsLocallyIsoOverBase L L' := fun q ↦
  ⟨S, 𝟙 S, inferInstanceAs (IsOpenImmersion (𝟙 S.left)), ⟨q, rfl⟩,
    ⟨(Scheme.Modules.pullback (X ◁ 𝟙 S).left).mapIso e⟩⟩

lemma symm (h : IsLocallyIsoOverBase L L') : IsLocallyIsoOverBase L' L := fun q ↦ by
  obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h q
  exact ⟨U, j, hj, hq, ⟨e.symm⟩⟩

lemma trans (h : IsLocallyIsoOverBase L L') (h' : IsLocallyIsoOverBase L' L'') :
    IsLocallyIsoOverBase L L'' := fun q ↦ by
  obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h q
  obtain ⟨U', j', hj', hq', ⟨e'⟩⟩ := h' q
  let R : Over B := Over.mk (pullback.fst j.left j'.left ≫ U.hom)
  let a : R ⟶ U := Over.homMk (pullback.fst j.left j'.left)
  let b : R ⟶ U' := Over.homMk (pullback.snd j.left j'.left) (by
    change pullback.snd _ _ ≫ U'.hom = pullback.fst _ _ ≫ U.hom
    rw [← Over.w j', ← Over.w j, pullback.condition_assoc])
  have hab : a ≫ j = b ≫ j' := Over.OverMorphism.ext pullback.condition
  refine ⟨R, a ≫ j, ?_, ?_, ⟨?_⟩⟩
  · rw [Over.comp_left]
    exact inferInstanceAs (IsOpenImmersion (pullback.fst j.left j'.left ≫ j.left))
  · rw [Over.comp_left]
    change q ∈ Set.range (pullback.fst j.left j'.left ≫ j.left)
    rw [IsOpenImmersion.range_pullback_to_base_of_left]
    exact ⟨hq, hq'⟩
  · exact (pullbackWhiskerIso a j L).symm ≪≫
      (Scheme.Modules.pullback (X ◁ a).left).mapIso e ≪≫ pullbackWhiskerIso a j L' ≪≫
      (pullbackCongr (by rw [hab])).app L' ≪≫ (pullbackWhiskerIso b j' L').symm ≪≫
      (Scheme.Modules.pullback (X ◁ b).left).mapIso e' ≪≫ pullbackWhiskerIso b j' L'' ≪≫
      (pullbackCongr (by rw [hab])).app L''

lemma pullback {T : Over B} (h : IsLocallyIsoOverBase L L') (f : T ⟶ S) :
    IsLocallyIsoOverBase ((Scheme.Modules.pullback (X ◁ f).left).obj L)
      ((Scheme.Modules.pullback (X ◁ f).left).obj L') := fun q ↦ by
  obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h (f.left q)
  let R : Over B := Over.mk (Limits.pullback.fst f.left j.left ≫ T.hom)
  let a : R ⟶ T := Over.homMk (Limits.pullback.fst f.left j.left)
  let b : R ⟶ U := Over.homMk (Limits.pullback.snd f.left j.left) (by
    change Limits.pullback.snd _ _ ≫ U.hom = Limits.pullback.fst _ _ ≫ T.hom
    rw [← Over.w j, ← Over.w f, Limits.pullback.condition_assoc])
  have hab : a ≫ f = b ≫ j := Over.OverMorphism.ext Limits.pullback.condition
  refine ⟨R, a, inferInstanceAs (IsOpenImmersion (Limits.pullback.fst f.left j.left)), ?_, ⟨?_⟩⟩
  · change q ∈ Set.range (Limits.pullback.fst f.left j.left)
    rw [IsOpenImmersion.range_pullbackFst]
    exact hq
  · exact pullbackWhiskerIso a f L ≪≫ (pullbackCongr (by rw [hab])).app L ≪≫
      (pullbackWhiskerIso b j L).symm ≪≫
      (Scheme.Modules.pullback (X ◁ b).left).mapIso e ≪≫ pullbackWhiskerIso b j L' ≪≫
      (pullbackCongr (by rw [hab])).app L' ≪≫ (pullbackWhiskerIso a f L').symm

/-- A module locally isomorphic over the base to an invertible one is invertible. -/
lemma isInvertible (h : IsLocallyIsoOverBase L L') (hL' : L'.IsInvertible) : L.IsInvertible := by
  choose U j hj hq e using h
  refine IsInvertible.of_forall_restrict (fun q ↦ (X ◁ j q).left)
    (eq_top_iff.2 fun z _ ↦ Opens.mem_iSup.2 ⟨(snd X S).left z, ?_⟩) fun q ↦ ?_
  · rw [opensRange_whiskerLeft_left]
    exact hq _
  · exact ((hL'.pullback _).of_iso (e q).some.symm).of_iso
      ((restrictFunctorIsoPullback _).app L).symm

end IsLocallyIsoOverBase

variable (x : 𝟙_ (Over B) ⟶ X)
  (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))

include hS

/-- In one class, morphisms of line bundles are morphisms of their restrictions along `x`. -/
theorem bijective_pullback_sectionAlong_map {S : Over B} {L L' : (X ⊗ S).left.Modules}
    (hL : L.IsInvertible) (hL' : L'.IsInvertible) (h : IsLocallyIsoOverBase L L') :
    Function.Bijective fun φ : L ⟶ L' ↦
      (Scheme.Modules.pullback (sectionAlong x S).left).map φ :=
  bijective_pullback_map (sectionAlong_snd x S) (hS S) hL hL' fun q ↦ by
    obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h q
    exact ⟨_, (X ◁ j).left, inferInstance, j.left.opensRange, hq, opensRange_whiskerLeft_left X j,
      ⟨(restrictFunctorIsoPullback _).app L ≪≫ e ≪≫
        ((restrictFunctorIsoPullback _).app L').symm⟩⟩

/-- In one class, every isomorphism along `x` is the restriction of an isomorphism. -/
theorem exists_iso_map_eq {S : Over B} {L L' : (X ⊗ S).left.Modules} (hL : L.IsInvertible)
    (hL' : L'.IsInvertible) (h : IsLocallyIsoOverBase L L')
    (β : (Scheme.Modules.pullback (sectionAlong x S).left).obj L ≅
      (Scheme.Modules.pullback (sectionAlong x S).left).obj L') :
    ∃ e : L ≅ L', (Scheme.Modules.pullback (sectionAlong x S).left).map e.hom = β.hom := by
  obtain ⟨φ, hφ⟩ := (bijective_pullback_sectionAlong_map x hS hL hL' h).2 β.hom
  obtain ⟨ψ, hψ⟩ := (bijective_pullback_sectionAlong_map x hS hL' hL h.symm).2 β.inv
  refine ⟨⟨φ, ψ, ?_, ?_⟩, hφ⟩
  · refine (bijective_pullback_sectionAlong_map x hS hL hL (.of_iso (Iso.refl L))).1 ?_
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at hφ hψ ⊢
    rw [hφ, hψ]
    exact β.hom_inv_id
  · refine (bijective_pullback_sectionAlong_map x hS hL' hL' (.of_iso (Iso.refl L'))).1 ?_
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at hφ hψ ⊢
    rw [hφ, hψ]
    exact β.inv_hom_id

end AlgebraicGeometry
