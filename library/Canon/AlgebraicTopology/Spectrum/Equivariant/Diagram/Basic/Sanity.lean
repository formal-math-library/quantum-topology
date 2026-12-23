import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Algebra.Ring.Int.Units

/-!
# Tests of the underlying `G`-space of an `I_G`-space

The wedge `SX = ⋁_V X(V)` is the coproduct of the based `G`-spaces `X(V)` over the skeleton, and it
contains each `X(V)`. For the group of order two and the collection of the trivial line and the sign
line, it has both summands of the sphere `I_G`-space.
-/

noncomputable section

namespace IGSpaceSanity

universe v v'

open CategoryTheory ContAction ContAction.Based

section General

variable {G : Type v} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  {𝒱 : Set (GInnerProductSpace.{v, v'} G)}

/-- The inclusion `X(V) → SX` of the summand of an object `V` of the skeleton, a based `G`-map. -/
def ι (X : IGSpace G 𝒱) (i : ComplementaryLemmas.SkIsoCat 𝒱) : (X.obj i.obj).obj ⟶ X.underlyingSpace :=
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun x => Quot.mk _ (.inr ⟨i, x⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩, fun _ => rfl⟩) (by
      ext
      exact Quot.sound ⟨rfl, trivial⟩)

/-- The map `SX → Y` with given restrictions `X(V) → Y` to the summands. -/
def desc (X : IGSpace G 𝒱) {Y : Based G}
    (f : ∀ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj ⟶ Y) : X.underlyingSpace ⟶ Y :=
  have hpt (i : ComplementaryLemmas.SkIsoCat 𝒱) : (f i).right.hom.hom.hom (pt (X.obj i.obj).obj) = pt Y :=
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.hom) (Under.w (f i))) PUnit.unit
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨Quot.lift
      (Sum.elim (fun _ => pt Y) fun p => (f p.1).right.hom.hom.hom p.2) (by
        rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) ⟨h₁, h₂⟩
        · rfl
        · exact (hpt j).symm.trans (congrArg _ (h₂ : y = pt _).symm)
        · exact (congrArg _ (h₁ : x = pt _)).trans (hpt i)
        · exact ((congrArg _ (h₁ : x = pt _)).trans (hpt i)).trans
            ((hpt j).symm.trans (congrArg _ (h₂ : y = pt _).symm))),
      continuous_quot_lift _ (continuous_const.sumElim
        (continuous_sigma fun i => (f i).right.hom.hom.hom.continuous))⟩, fun g => by
      ext ⟨_ | ⟨i, x⟩⟩
      · exact (act_pt_eq Y g).symm
      · exact ConcreteCategory.congr_hom ((f i).right.hom.comm g) x⟩) (by ext; rfl)

/-- `SX` is the coproduct of the based `G`-spaces `X(V)`, for `V` in the skeleton: based `G`-maps
out of it are families of based `G`-maps out of the `X(V)`. -/
theorem existsUnique_desc (X : IGSpace G 𝒱) {Y : Based G}
    (f : ∀ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj ⟶ Y) :
    ∃! h : X.underlyingSpace ⟶ Y, ∀ i, ι X i ≫ h = f i := by
  refine ⟨desc X f, fun i => by ext; rfl, fun h hh => ?_⟩
  ext ⟨_ | ⟨i, x⟩⟩
  · exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.hom) (Under.w h)) PUnit.unit
  · exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.right.hom.hom) (hh i)) x

omit [LocallyCompactSpace G] in
/-- Two points of `∗ ⊔ Σ_V X(V)` with the same image in the wedge agree or are both at the base. -/
theorem eq_or_isWedgeBase (X : IGSpace G 𝒱) {p q : X.WedgeSum}
    (h : (Quot.mk (fun p q : X.WedgeSum => X.IsWedgeBase p ∧ X.IsWedgeBase q) p) = Quot.mk _ q) :
    p = q ∨ X.IsWedgeBase p ∧ X.IsWedgeBase q := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact .inr h
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      exacts [.inr h₁, .inr ⟨h₁.1, h₂.2⟩]

/-- The inclusions of the summands are injective. -/
theorem ι_injective (X : IGSpace G 𝒱) (i : ComplementaryLemmas.SkIsoCat 𝒱) :
    Function.Injective (ι X i).right.hom.hom.hom := fun x y h => by
  rcases eq_or_isWedgeBase X h with h | ⟨h₁, h₂⟩
  · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  · exact (show x = pt _ from h₁).trans (show y = pt _ from h₂).symm

/-- An arrow of `T_G` fixed by the conjugation action is a based `G`-map. -/
def ofFixed {A B : Arrows G} (f : A ⟶ B) (hf : ∀ g : G, g • f = f) : A.obj ⟶ B.obj :=
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom f.1, fun g => by
      ext x
      have h : act B.obj g (f.1 (act A.obj g⁻¹ (act A.obj g x))) = f.1 (act A.obj g x) :=
        congrArg (fun φ : A ⟶ B => φ.1 (act A.obj g x)) (hf g)
      rw [← act_mul_apply, inv_mul_cancel, act_one_apply] at h
      exact h.symm⟩) (by ext; exact f.2)

/-- For every object `V` of `I_G`, in the skeleton or not, `SX` contains `X(V)` as a based `G`-space:
there is an injective based `G`-map `X(V) → SX`. -/
theorem exists_injective_hom (X : IGSpace G 𝒱) (V : GIsoCat 𝒱) :
    ∃ j : (X.obj V).obj ⟶ X.underlyingSpace, Function.Injective j.right.hom.hom.hom := by
  obtain ⟨i, hi⟩ := (equivShrink (Skeleton (ComplementaryLemmas.GFixedIsoCat 𝒱))).symm.surjective
    (toSkeleton ⟨V⟩)
  have e : (fromSkeleton _).obj ((equivShrink _).symm i) ≅ (⟨V⟩ : ComplementaryLemmas.GFixedIsoCat 𝒱) :=
    eqToIso (congrArg _ hi) ≪≫ fromSkeletonToSkeletonIso _
  refine ⟨ofFixed (X.map e.inv.hom) (fun g => ?_) ≫ ι X i, (ι_injective X i).comp
    (Function.LeftInverse.injective (g := (X.map e.hom.hom).1) fun x => ?_)⟩
  · rw [← X.map_smul, e.inv.property g]
  · refine congrArg (fun f : X.obj V ⟶ X.obj V => f.1 x) ((X.map_comp e.inv.hom e.hom.hom).symm.trans
      ((congrArg X.map (congrArg InducedWideCategory.Hom.hom e.inv_hom_id)).trans (X.map_id V)))

end General

section Lines

/-- The sign character of the group of order two. -/
def flip : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g := if (g : ℤ) = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => ?_ <;>
      simp [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_neg]

/-- The sign line `σ` of the group of order two. -/
abbrev signLine : GInnerProductSpace.{0, 0} ℤˣ :=
  { carrier := ℝ, act := flip, continuous_act := fun _ => continuous_of_discreteTopology }

/-- The trivial line of the group of order two. -/
abbrev trivialLine : GInnerProductSpace.{0, 0} ℤˣ :=
  { carrier := ℝ, act := 1, continuous_act := fun _ => continuous_const }

/-- For the group of order two, the wedge of the sphere `I_G`-space over the trivial line and the sign
line contains both `S¹`, with the trivial action, and `S^σ`. -/
theorem exists_injective_hom_lines
    (V : GIsoCat ({trivialLine, signLine} : Set (GInnerProductSpace.{0, 0} ℤˣ))) :
    ∃ j : V.obj.sphere ⟶ IGSpace.underlyingSpace (GIsoCat.sphereFunctor {trivialLine, signLine}),
      Function.Injective j.right.hom.hom.hom :=
  exists_injective_hom (GIsoCat.sphereFunctor {trivialLine, signLine}) V

end Lines

end IGSpaceSanity

end
