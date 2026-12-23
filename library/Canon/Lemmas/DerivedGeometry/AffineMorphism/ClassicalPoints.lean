import Canon.Lemmas.DerivedGeometry.AffineMorphism.Presheaves
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.InfinityCat.UnderNerve

/-!
# Affines over a classical prestack

A classical prestack is the nerve of a category `E` over a category of algebras, and the affines
over it are the objects of `E`.  The fibre product of two affines over it is their coproduct in `E`.
So the affine of `x` is affine over the prestack, with base changes in a property of maps of
algebras, exactly when the coproducts with `x` exist and lie over maps with this property.

## Main results

* `DerivedGeometry.isAffineMorphismWith_point_nerve_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {D : Type (u + 1)} [Category.{u} D] (W : MorphismProperty D) [W.IsMultiplicative]
  [W.RespectsIso]

/-- An invertible edge of a nerve is an isomorphism, so it has every property of morphisms. -/
theorem hom_mem_of_isInvertibleEdge {a b : (nerve D) _⦋0⦌} (e : SSet.Edge a b)
    (he : IsInvertibleEdge e) : W (show ComposableArrows D 1 from e.edge).hom := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := he
  let g' : b ⟶ a := nerve.homEquiv g
  let l' : b ⟶ a := nerve.homEquiv l
  have hs : f ≫ g' = 𝟙 a := (congrArg (· ≫ g') (nerve.homEquiv_edgeMk f)).symm.trans
    ((nerve.homEquiv_comp s).trans (nerve.homEquiv_id _))
  have ht : l' ≫ f = 𝟙 b := (congrArg (l' ≫ ·) (nerve.homEquiv_edgeMk f)).symm.trans
    ((nerve.homEquiv_comp t).trans (nerve.homEquiv_id _))
  have hl : l' = g' := by rw [← Category.comp_id l', ← hs, reassoc_of% ht]
  have : IsIso f := ⟨g', hs, hl ▸ ht⟩
  exact W.of_isIso f

/-- **Affines over a classical prestack.**  The affine of `x` is affine over the prestack with base
changes in `W` exactly when `x` has a coproduct with every object `y`, and the map from `y` to the
coproduct lies over a map with the property `W`. -/
theorem isAffineMorphismWith_point_nerve_iff {E : Type (u + 1)} [Category.{u} E] {Q : E ⥤ D}
    (hQ : leftFibrations (nerveMap Q)) (x : E) :
    IsAffineMorphismWith (nerveMap Q) {e | W (show ComposableArrows D 1 from e).hom}
        (altSlice.forget (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve E)) ↔
      ∀ y : E, ∃ c : BinaryCofan x y, Nonempty (IsColimit c) ∧ W (Q.map c.inr) := by
  let S : Set ((nerve D) _⦋1⦌) := {e | W (show ComposableArrows D 1 from e).hom}
  have hcomp (t : ComposableArrows D 2) (h₂ : (nerve D).δ 2 t ∈ S) (h₀ : (nerve D).δ 0 t ∈ S) :
      (nerve D).δ 1 t ∈ S := by
    have h := W.comp_mem (t.map' 0 1) (t.map' 1 2) h₂ h₀
    rw [← t.map'_comp 0 1 2] at h
    exact h
  let i : (nerve (Under x)) _⦋0⦌ := nerveEquiv.symm (Under.mk (𝟙 x))
  have hi : IsStronglyInitial i := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial Under.mkIdInitial n σ hσ
  have hx : (altSlice.forget (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve E)).app _
      (sliceIdentity _) = (nerveMap (Under.forget x)).app _ i :=
    (SSet.yonedaEquiv_const _).trans (ComposableArrows.ext₀ rfl)
  have key : IsAffineMorphismWith (nerveMap Q) S
      (altSlice.forget (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve E)) ↔
      IsAffineMorphismWith (nerveMap Q) S (nerveMap (Under.forget x)) :=
    ⟨fun h => h.of_isStronglyInitial hcomp (hom_mem_of_isInvertibleEdge W) hQ
        (altSlice.leftFibrations_forget _) (leftFibrations_nerveMap_under x)
        (HomInitial.isStronglyInitial_identity _) hi hx.symm,
      fun h => h.of_isStronglyInitial hcomp (hom_mem_of_isInvertibleEdge W) hQ
        (leftFibrations_nerveMap_under x) (altSlice.leftFibrations_forget _) hi
        (HomInitial.isStronglyInitial_identity _) hx⟩
  refine key.trans ((isAffineMorphismWith_nerveMap_iff Q W hQ
    (MorphismProperty.comp_mem (MorphismProperty.rlp _) _ _
      (leftFibrations_nerveMap_under x) hQ)).trans
      (forall_congr' fun y => ?_))
  constructor
  · rintro ⟨z, η, hη, hz⟩
    have h (s : BinaryCofan x y) : ∃! g : z ⟶ Under.mk s.inl, η ≫ g.right = s.inr :=
      (hz (Under.mk s.inl)).existsUnique s.inr
    exact ⟨BinaryCofan.mk z.hom η, ⟨BinaryCofan.isColimitMk (fun s => (h s).choose.right)
      (fun s => Under.w (h s).choose) (fun s => (h s).choose_spec.1) fun s m h₁ h₂ =>
        congrArg (fun g => g.right) ((h s).choose_spec.2 (Under.homMk m h₁) h₂)⟩, hη⟩
  · rintro ⟨c, ⟨hc⟩, h⟩
    refine ⟨Under.mk c.inl, c.inr, h, fun w => ⟨fun g g' hg => ?_, fun k => ?_⟩⟩
    · exact Under.UnderMorphism.ext
        (BinaryCofan.IsColimit.hom_ext hc ((Under.w g).trans (Under.w g').symm) hg)
    · obtain ⟨l, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' hc w.hom k
      exact ⟨Under.homMk l h₁, h₂⟩

end DerivedGeometry

end
