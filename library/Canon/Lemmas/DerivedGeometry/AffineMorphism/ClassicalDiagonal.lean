import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.UniversalArrow
import Canon.Lemmas.FurtherTheory.LocallyCoCartesian.Nerve

/-!
# Affine diagonals of prestacks read on components

Let `Y` be the base change along `π₀` of a category `D` over commutative algebras.  Its pairs of
points over one algebra are the base change of the category of pairs of objects of `D` over one
algebra, and the diagonal is that of the functor `d ↦ (d, d)`.  So `Y` has affine diagonal when the
isomorphisms of any two objects of `D` over one algebra are represented by an étale algebra.

## Main results

* `DerivedGeometry.hasAffineDiagonal_of_universalPair`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat FurtherTheory.LocallyCoCartesian

noncomputable section

namespace DerivedGeometry

/-- **Affine diagonal from universal pairs of maps**: any two objects `a`, `b` of `D` over one
algebra have a universal pair of maps `a ⟶ z ⟵ b` over one étale map of algebras, whose target may
be replaced by an isomorphic algebra. -/
theorem hasAffineDiagonal_of_universalPair {k : Type u} [CommRing k] [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {D : Type (u + 1)} [Category.{u} D]
    (P : D ⥤ CommAlgCat.{u} k) {Y : SSet.{u + 1}} {p : Y ⟶ nerve D} {q : Y ⟶ animatedAlgebras k}
    (sq : IsPullback p q (nerveMap P) (animatedAlgebras.piZero k)) (hq : leftFibrations q)
    (hu : ∀ (a b : D) (w : P.obj a = P.obj b), ∃ (R : CommAlgCat.{u} k) (φ : P.obj a ⟶ R),
      φ.hom.toRingHom.Etale ∧ ∀ (S : CommAlgCat.{u} k) (i : R ≅ S),
        ∃ (z : D) (s : a ⟶ z) (t : b ⟶ z), P.map s = eqToHom w ≫ P.map t ∧
          ComposableArrows.mk₁ (P.map s) = ComposableArrows.mk₁ (φ ≫ i.hom) ∧
            ∀ {z' : D} (s' : a ⟶ z') (t' : b ⟶ z'), P.map s' = eqToHom w ≫ P.map t' →
              ∃! h : z ⟶ z', s ≫ h = s' ∧ t ≫ h = t') :
    HasAffineDiagonal q := by
  obtain ⟨a, b, sqY, ha, hb⟩ : ∃ (a b : (fibreProduct q q : SSet.{u + 1}) ⟶ Y),
      IsPullback a b q q ∧ diagonal q ≫ a = 𝟙 Y ∧ diagonal q ≫ b = 𝟙 Y :=
    ⟨_, _, isPullback_fibreProduct q q, rfl, rfl⟩
  -- Pairs of points lie over pairs of objects.
  let p₂ : (fibreProduct q q : SSet.{u + 1}) ⟶ nerve (FibreProduct P P) :=
    (isPullback_nerveMap P P).lift (a ≫ p) (b ≫ p) (by
      rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, sqY.w, Category.assoc])
  have h₁ : p₂ ≫ nerveMap (FibreProduct.fst P P) = a ≫ p := IsPullback.lift_fst _ _ _ _
  have h₂ : p₂ ≫ nerveMap (FibreProduct.snd P P) = b ≫ p := IsPullback.lift_snd _ _ _ _
  have sq₁ : IsPullback p₂ a (nerveMap (FibreProduct.fst P P)) p := by
    refine IsPullback.of_right ?_ h₁ (isPullback_nerveMap P P).flip
    rw [h₂, sq.w]
    exact sqY.flip.paste_horiz sq
  -- The diagonal is the base change of the diagonal functor.
  let Δ : D ⥤ FibreProduct P P := FibreProduct.lift (𝟭 D) (𝟭 D) rfl
  have sq₂ : IsPullback p (diagonal q) (nerveMap Δ) p₂ := by
    have h : p ≫ nerveMap Δ = diagonal q ≫ p₂ := (isPullback_nerveMap P P).hom_ext
      (by rw [Category.assoc, Category.assoc, h₁, ← Category.assoc (diagonal q), ha]; rfl)
      (by rw [Category.assoc, Category.assoc, h₂, ← Category.assoc (diagonal q), hb]; rfl)
    refine IsPullback.of_bot ?_ h sq₁
    rw [ha]
    exact IsPullback.id_vert p
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (fibreProduct q q : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqY.flip hq) hq)
  have key := isAffineMorphismWith_isEtale_of_universalArrow hT (FibreProduct.fst P P ⋙ P)
    (sq₁.paste_vert sq) Δ sq₂ fun c => by
      obtain ⟨R, φ, hφ, h⟩ := hu c.left c.right c.w
      refine ⟨R, φ, hφ, fun S i => ?_⟩
      obtain ⟨z, s, t, hst, hs, hz⟩ := h S i
      refine ⟨z, ⟨(s, t), hst.trans (congrArg _ (Category.comp_id _).symm)⟩, hs, fun m => ?_⟩
      obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ := hz m.1.1 m.1.2 (m.2.trans (congrArg _ (Category.comp_id _)))
      exact ⟨r, Subtype.ext (Prod.ext hr₁ hr₂), fun r' hr' => hr r'
        ⟨congrArg (fun f => f.1.1) hr', congrArg (fun f => f.1.2) hr'⟩⟩
  exact fun y => (key y).imp fun _ hc => hc.1

end DerivedGeometry
