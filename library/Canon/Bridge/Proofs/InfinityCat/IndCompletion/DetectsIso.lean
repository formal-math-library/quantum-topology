import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndPresentable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.CategoryTheory.RightAdjointCoproducts
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.Stable.ExactLift
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# The generators of a stable Ind-completion detect isomorphisms

Let `j : C ⟶ D` exhibit an Ind-completion, with `C` and `D` stable.  The values of `j` are closed
under shifts and detect zero objects, so a morphism of the homotopy category of `D` that is
bijective on the morphisms out of every value is an isomorphism.  Applied to the transpose of a
pairing this computes the value at an object of `C'` of the right adjoint of an extension to
Ind-completions `D ⟶ D'` of a functor `C ⟶ C'`.

See more: Lurie, *Higher algebra*, Section 1.4.4; Gaitsgory–Rozenblyum, *A study in derived
algebraic geometry* I.4, 5.1.

## Main results

* `InfinityCat.IsIndCompletion.isIso_of_bijective`: detection of isomorphisms.
* `InfinityCat.IsIndCompletion.nonempty_iso_rightAdjoint`: the value of the right adjoint.
-/

universe w u

open CategoryTheory CategoryTheory.Pretriangulated SSet Simplicial MonoidalCategory Opposite
open InfinityFoundations (SuspensionIso IsCofiberTriangle exists_isTriangulated_hoFunctor)
open scoped Cardinal

namespace InfinityCat

/-- A fully faithful map of quasicategories is fully faithful on homotopy categories. -/
theorem nonempty_fullyFaithful_hoFunctor {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : C ⟶ D} (hF : Quasicategory.IsFullyFaithful F) :
    Nonempty (hoFunctor.map F).toFunctor.FullyFaithful := by
  have h : ∀ X Y, Function.Bijective ((hoFunctor.map F).toFunctor.map : (X ⟶ Y) → _) := by
    intro X Y
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact MappingClass.bijective_map_of_isHomotopyEquivalence F (hF x y)
  have : (hoFunctor.map F).toFunctor.Full := ⟨fun {X Y} => (h X Y).2⟩
  have : (hoFunctor.map F).toFunctor.Faithful := ⟨fun {X Y} _ _ e => (h X Y).1 e⟩
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

variable {C D : SSet.{u}} {j : C ⟶ D}

/-- **The generators of a stable Ind-completion detect isomorphisms**: a morphism that is
bijective on the morphisms out of every value is invertible. -/
theorem IsIndCompletion.isIso_of_bijective (hj : IsIndCompletion.{w} j)
    (hC : SSet.IsStableCategory C) (hD : SSet.IsStableCategory D) {X Y : hoFunctor.obj D}
    (f : X ⟶ Y)
    (h : ∀ c : C _⦋0⦌, Function.Bijective fun g : hoObj (j.app _ c) ⟶ X => g ≫ f) :
    IsIso f := by
  have := hC.quasicategory
  have := hD.quasicategory
  have hfin : ∀ (N : SSet.{u}) [N.Finite], HasColimitsOfShape N D := fun N _ =>
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hD) N
  have hjx := hj.isRightExact hfin
  obtain ⟨_, _, _, _, _, φ, _, hφ⟩ := exists_isTriangulated_hoFunctor C hC
  obtain ⟨_, _, _, _, _, ψ, _, hψ⟩ := exists_isTriangulated_hoFunctor D hD
  obtain ⟨_, -⟩ := exists_isTriangulated_of_preservesPushouts
    ((isRightExact_iff_isColimitCocone j).1 hjx _)
    (fun _ hx => isZeroVertex_app_of_isRightExact hC hD hjx hx) φ ψ hC.exists_zero
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _) hφ hψ
  let S : ObjectProperty (hoFunctor.obj D) := fun Z => ∃ c, Nonempty (Z ≅ hoObj (j.app _ c))
  refine Pretriangulated.isIso_of_bijective_on_generators S ?_ (fun Z hZ => ?_) f ?_
  · rintro Z n ⟨c, ⟨i⟩⟩
    obtain ⟨c', hc'⟩ := Truncated.HomotopyCategory.mk_surjective
      ((shiftFunctor (hoFunctor.obj C) n).obj (hoObj c))
    exact ⟨c', ⟨(shiftFunctor _ n).mapIso i ≪≫
      (((hoFunctor.map j).toFunctor.commShiftIso n).app (hoObj c)).symm ≪≫
      (hoFunctor.map j).toFunctor.mapIso (eqToIso hc'.symm)⟩⟩
  · obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    refine isZero_of_forall_hom_eq_zero_of_detectsInvertible ψ hD
      (hj.detectsInvertible (Set.range fun c => j.app (op ⦋0⦌) c)
        fun a => ⟨_, ⟨a, rfl⟩, Edge.id _, isInvertibleEdge_id _⟩) ?_
    rintro _ ⟨c, rfl⟩ n g
    obtain ⟨c', hc'⟩ := Truncated.HomotopyCategory.mk_surjective
      ((shiftFunctor (hoFunctor.obj C) n).obj (hoObj c))
    exact hZ _ ⟨c', ⟨(((hoFunctor.map j).toFunctor.commShiftIso n).app (hoObj c)).symm ≪≫
      (hoFunctor.map j).toFunctor.mapIso (eqToIso hc'.symm)⟩⟩ g
  · rintro Z ⟨c, ⟨i⟩⟩
    have hi : (fun g : Z ⟶ X => g ≫ f) = ⇑(i.symm.homCongr (Iso.refl Y)) ∘
        (fun g => g ≫ f) ∘ ⇑(i.homCongr (Iso.refl X)) := funext fun g => by simp [Iso.homCongr]
    rw [hi]
    exact (Equiv.bijective _).comp ((h c).comp (Equiv.bijective _))

variable {C' : SSet.{u}} {I I' : SSet.QCat.{u}}
  {j : C ⟶ I.obj} {j' : C' ⟶ I'.obj}

/-- **The right adjoint of an extension, at an object of `C'`.**  Let `F : I ⟶ I'` restrict to
`f : C ⟶ C'` on Ind-completions of stable categories and `ε : f ω ⟶ o` make `ω` represent the
morphisms from values of `f` to `o`.  Every right adjoint of `F` carries `o` to `ω`. -/
theorem IsIndCompletion.nonempty_iso_rightAdjoint (hj : IsIndCompletion.{w} j)
    (hj' : IsIndCompletion.{w} j') (hC : SSet.IsStableCategory C)
    (hI : SSet.IsStableCategory I.obj) {f : C ⟶ C'} {F : I ⟶ I'} {G : I' ⟶ I}
    (adj : InfinityCat.Adjunction F G) (hF : AreNaturallyEquivalent (j ≫ F.hom) (f ≫ j'))
    {ω : C _⦋0⦌} {o : C' _⦋0⦌} (ε : hoObj (f.app _ ω) ⟶ hoObj o)
    (hε : ∀ c : C _⦋0⦌, Function.Bijective fun g : hoObj c ⟶ hoObj ω =>
      (hoFunctor.map f).toFunctor.map g ≫ ε) :
    Nonempty (hoObj (G.hom.app _ (j'.app _ o)) ≅ hoObj (j.app _ ω)) := by
  have := hj.fst
  have := hj'.fst
  have := I.property
  have := I'.property
  obtain ⟨J⟩ := nonempty_fullyFaithful_hoFunctor hj.2.2.2.1
  obtain ⟨J'⟩ := nonempty_fullyFaithful_hoFunctor hj'.2.2.2.1
  let Fh := (hoFunctor.map F.hom).toFunctor
  let Gh := (hoFunctor.map G.hom).toFunctor
  let A : Fh ⊣ Gh := adj.homotopyCategoryAdjunction
  let Jh := (hoFunctor.map j).toFunctor
  let Jh' := (hoFunctor.map j').toFunctor
  let fh := (hoFunctor.map f).toFunctor
  obtain ⟨θ₀⟩ := AreNaturallyEquivalent.nonempty_iso_hoFunctor hF
  let θ : Jh ⋙ Fh ≅ fh ⋙ Jh' :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp j F.hom)).symm ≪≫ θ₀ ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f j'))
  let m : Jh.obj (hoObj ω) ⟶ Gh.obj (Jh'.obj (hoObj o)) :=
    A.homEquiv _ _ (θ.hom.app (hoObj ω) ≫ Jh'.map ε)
  suffices IsIso m from ⟨(asIso m).symm⟩
  refine hj.isIso_of_bijective hC hI m fun c => ?_
  have h₁ : Function.Bijective fun g : hoObj c ⟶ hoObj ω => Jh.map g :=
    J.homEquiv.bijective
  have h₂ : Function.Bijective fun g : hoObj c ⟶ hoObj ω =>
      A.homEquiv _ _ (θ.hom.app (hoObj c) ≫ Jh'.map (fh.map g ≫ ε)) :=
    (A.homEquiv (Jh.obj (hoObj c)) (Jh'.obj (hoObj o))).bijective.comp
      ((((θ.app (hoObj c)).homFromEquiv (Z := Jh'.obj (hoObj o))).symm.bijective).comp
        (J'.homEquiv.bijective.comp (hε c)))
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp h₂
  show A.homEquiv _ _ _ = Jh.map g ≫ m
  refine Eq.trans ?_ (A.homEquiv_naturality_left _ _)
  refine congrArg (A.homEquiv _ _) ?_
  refine (congrArg (θ.hom.app (hoObj c) ≫ ·) (Jh'.map_comp _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Jh'.map ε) (θ.hom.naturality g).symm).trans (Category.assoc _ _ _))

end InfinityCat
