import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiCovers
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiFunctions
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiSheaf
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# The Picard functors on the big Zariski site

The rigidified Picard functor of a pointed scheme `(X, x)` over `B` is a sheaf on the big Zariski
site of `B` once the functions on every open of every `B`-scheme `S` give all functions over its
preimage in `X ×_B S`; so are then its parts of fixed fibre degree. A smooth projective curve
over an algebraically closed field has this property.

## Main results

* `AlgebraicGeometry.isSheaf_rigidifiedPicard`, `AlgebraicGeometry.isSheaf_picardDegreeFunctor`.
* `AlgebraicGeometry.surjective_app_snd_left`: the hypothesis for a curve.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {X : Over B}

/-- The rigidified Picard functor is a sheaf for the Zariski topology. -/
theorem isSheaf_rigidifiedPicard (x : 𝟙_ (Over B) ⟶ X)
    (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V)) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over B) (rigidifiedPicard x) :=
  isSheaf_over_of_forall_openCover fun j _ hcov ↦ isSheafFor_rigidifiedPicard x (hS _) j hcov

/-- Having degree `d` on each fibre is invariant under isomorphisms. -/
lemma HasFibreDegree.of_iso {S : Over B} {L L' : (X ⊗ S).left.Modules} {d : ℤ}
    (h : HasFibreDegree L d) (e : L ≅ L') : HasFibreDegree L' d := fun K _ b s ↦
  (h K b s).of_iso ((Scheme.Modules.pullback (X ◁ s).left).mapIso e)

/-- Having degree `d` on each fibre is local on the base. -/
lemma hasFibreDegree_of_forall_pullback {S : Over B} {L : (X ⊗ S).left.Modules} {d : ℤ}
    {ι : Type*} {U : ι → Over B} (j : ∀ i, U i ⟶ S) [∀ i, IsOpenImmersion (j i).left]
    (hcov : ⨆ i, (j i).left.opensRange = ⊤)
    (h : ∀ i, HasFibreDegree ((Scheme.Modules.pullback (X ◁ j i).left).obj L) d) :
    HasFibreDegree L d := by
  intro K _ b s
  let p : Spec (CommRingCat.of K) := default
  obtain ⟨i, hi⟩ : ∃ i, s.left p ∈ (j i).left.opensRange :=
    TopologicalSpace.Opens.mem_iSup.1 (hcov ▸ trivial)
  have hrange : Set.range s.left ⊆ Set.range (j i).left := by
    rintro _ ⟨q, rfl⟩
    rwa [Subsingleton.elim (α := Spec (CommRingCat.of K)) q p]
  let a : Over.mk b ⟶ U i := Over.homMk (IsOpenImmersion.lift (j i).left s.left hrange) <| by
    rw [← Over.w (j i), IsOpenImmersion.lift_fac_assoc]
    exact Over.w s
  have ha : a ≫ j i = s := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hrange)
  have e : (X ◁ a).left ≫ (X ◁ j i).left = (X ◁ s).left := by
    rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, ha]
  exact (h i K b a).of_iso ((Scheme.Modules.pullbackComp _ _).app L ≪≫
    (Scheme.Modules.pullbackCongr e).app L)

/-- The parts of fixed fibre degree of the rigidified Picard functor are Zariski sheaves. -/
theorem isSheaf_picardDegreeFunctor (x : 𝟙_ (Over B) ⟶ X)
    (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V)) (d : ℤ) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over B) (picardDegreeFunctor x d) := by
  refine (Subfunctor.isSheaf_iff _ (isSheaf_rigidifiedPicard x hS)).2 fun S q hq ↦ ?_
  obtain ⟨L, rfl⟩ := Quotient.exists_rep q
  refine ⟨L, rfl, ?_⟩
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
    ((GrothendieckTopology.mem_over_iff _ _).1 hq)
  let j (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ S.unop.hom) ⟶ S.unop := Over.homMk (𝒰.f i)
  have : ∀ i, IsOpenImmersion (j i).left := fun i ↦ inferInstanceAs (IsOpenImmersion (𝒰.f i))
  refine hasFibreDegree_of_forall_pullback j (Scheme.OpenCover.iSup_opensRange 𝒰) fun i ↦ ?_
  obtain ⟨M, hM, hdeg⟩ := (Sieve.overEquiv_iff _ (𝒰.f i)).1 (h𝒰 _ _ ⟨i⟩)
  obtain ⟨e, -⟩ : (L.pullback (j i)).Isomorphic M :=
    Quotient.exact (s := RigidifiedLineBundle.setoid x _) hM
  exact hdeg.of_iso e.symm

/-- For a smooth projective connected curve over an algebraically closed field the functions on
every open of the base are all functions over its preimage. -/
theorem surjective_app_snd_left {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (S : Over (Spec (CommRingCat.of k)))
    (V : S.left.Opens) : Function.Surjective ((snd X S).left.app V) := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connected X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  exact surjective_app_snd (IsPullback.of_hasPullback X.hom S.hom)
    (bijective_appTop_of_universallyClosed X.hom) (sectionAlong x S).left (sectionAlong_snd x S) V

end AlgebraicGeometry

end
