/-
Planar isotopies as morphisms modulo the local relations.
-/
import Canon.BarNatan.PlanarAlgebra.EqualComplexes
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.EmbeddedLocal.HomeomorphicSmoothings
import Canon.Lemmas.BarNatan.Underlying.Quotient

/-!
# Planar isotopies as morphisms of `Cob³/l(B)`

If the functor to abstract cobordisms is faithful, then the morphisms that are swept out by planar
isotopies are those which it takes to the renamings of the loops along homeomorphisms of the disc.
So their inverses and composites are of the same kind, and equality of formal complexes up to planar
isotopy is an equivalence relation.

## Main results

* `RefinedNotions.planarIsotopies_iff`: the description by homeomorphisms.
* `RefinedNotions.exists_iso_planarIsotopies`: every homeomorphism gives such an isomorphism.
* `RefinedNotions.equivalence_isRelabelled`: equality of complexes up to planar isotopy.
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  RefinedNotions.EmbeddedLocal ComplementaryLemmas.PlanarMorphisms

noncomputable section

namespace RefinedNotions

variable {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg) {B : Set ℂ} (hB : range b = B)
  {X Y : EmbeddedCob3l B}

/-- The renaming of the loops of a curve along a homeomorphism of the plane that keeps the points of
the circle. -/
abbrev renameAlong (e : ℂ ≃ₜ ℂ) (he : ∀ z, ‖z‖ = 1 → e z = z)
    (h : e '' curve X.as = curve Y.as) :
    (EmbeddedCob3l.forget hb hB).obj X ≅ (EmbeddedCob3l.forget hb hB).obj Y :=
  renameLoops (isoOfHomeomorph hb (isSmoothing_of_range_eq hB X.as)
    (isSmoothing_of_range_eq hB Y.as) e he h)

/-- A planar isotopy renames the loops. -/
theorem forget_map_homMk_trackIso {Θ : ℝ → ℂ → ℂ} (h : IsDiscIsotopy Θ)
    (hΘ : Θ 1 '' curve X.as = curve Y.as) {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z)
    (heX : e '' curve X.as = curve Y.as)
    (hK : ∀ K ∈ FurtherNotions.pieces (curve X.as), Θ 1 '' K = e '' K) :
    (EmbeddedCob3l.forget hb hB).map (EmbeddedCob3l.homMk (trackIso h hΘ).hom) =
      (renameAlong hb hB e he heX).hom :=
  (EmbeddedCob3l.forget_map_homMk' hb hB _).trans
    (congrArg Cob3l.homMk (forget_map_trackIso hb hB h hΘ he heX hK))

/-- **A homeomorphism of the disc** gives an isomorphism that is swept out by a planar isotopy. -/
theorem exists_iso_planarIsotopies {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z)
    (h : e '' curve X.as = curve Y.as) : ∃ i : X ≅ Y, planarIsotopies B i.hom ∧
      (EmbeddedCob3l.forget hb hB).map i.hom = (renameAlong hb hB e he h).hom := by
  obtain ⟨Θ, hΘ, hK⟩ := exists_isDiscIsotopy X.as.2 Y.as.2 he h
  have hΘX := (image_eq_of_pieces hK).trans h
  exact ⟨(Free.embedding ℤ (BarNatan.EmbeddedCob3 B) ⋙ EmbeddedCob3l.quotient B).mapIso
    (trackIso hΘ hΘX), planarIsotopies_iff_trackIso.2 ⟨Θ, hΘ, hΘX, rfl⟩,
    forget_map_homMk_trackIso hb hB hΘ hΘX he h hK⟩

variable [(EmbeddedCob3l.forget hb hB).Faithful]

/-- **The morphisms that are swept out by planar isotopies** are those over the renamings of the
loops along homeomorphisms of the disc. -/
theorem planarIsotopies_iff {f : X ⟶ Y} : planarIsotopies B f ↔
    ∃ (e : ℂ ≃ₜ ℂ) (he : ∀ z, ‖z‖ = 1 → e z = z) (h : e '' curve X.as = curve Y.as),
      (EmbeddedCob3l.forget hb hB).map f = (renameAlong hb hB e he h).hom := by
  constructor
  · rw [planarIsotopies_iff_trackIso]
    rintro ⟨Θ, h, hΘ, rfl⟩
    obtain ⟨g, hg, -⟩ := FurtherNotions.AnnularCobordism.exists_homeomorph h.1 1
    exact ⟨g, fun z hz => by rw [hg, h.2 1 z hz], by rwa [hg],
      forget_map_homMk_trackIso hb hB h hΘ _ _ fun K _ => by rw [hg]⟩
  · rintro ⟨e, he, heX, hf⟩
    obtain ⟨i, hi, hif⟩ := exists_iso_planarIsotopies hb hB he heX
    exact (EmbeddedCob3l.forget hb hB).map_injective (hf.trans hif.symm) ▸ hi

include hb hB

/-- Identities and composites of planar isotopies are planar isotopies. -/
theorem isMultiplicative_planarIsotopies : (planarIsotopies B).IsMultiplicative where
  id_mem X := by
    refine (planarIsotopies_iff hb hB).2 ⟨.refl ℂ, fun _ _ => rfl, image_id _, ?_⟩
    exact ((EmbeddedCob3l.forget hb hB).map_id X).trans ((congrArg Iso.hom
      (renameLoops_refl _)).symm.trans (congrArg (fun a => (renameLoops a).hom)
        (Smoothing.Iso.ext (Equiv.ext fun K => Subtype.ext (image_id K.1).symm))))
  comp_mem {X Y Z} f g hf hg := by
    obtain ⟨e, he, heX, hf⟩ := (planarIsotopies_iff hb hB).1 hf
    obtain ⟨e', he', heY, hg⟩ := (planarIsotopies_iff hb hB).1 hg
    refine (planarIsotopies_iff hb hB).2 ⟨e.trans e', fun z hz =>
      (congrArg e' (he z hz)).trans (he' z hz),
      (image_comp e' e _).trans ((congrArg _ heX).trans heY), ?_⟩
    rw [Functor.map_comp, hf, hg]
    exact (congrArg Iso.hom (renameLoops_trans _ _)).symm.trans
      (congrArg (fun a => (renameLoops a).hom) (Smoothing.Iso.ext (Equiv.ext fun K =>
        Subtype.ext (image_comp e' e K.1).symm)))

/-- The inverse of a planar isotopy is a planar isotopy. -/
theorem planarIsotopies_inv (i : X ≅ Y) (h : planarIsotopies B i.hom) :
    planarIsotopies B i.inv := by
  obtain ⟨e, he, heX, hi⟩ := (planarIsotopies_iff hb hB).1 h
  have heY : e.symm '' curve Y.as = curve X.as := by
    rw [← heX, ← image_comp, e.symm_comp_self, image_id]
  refine (planarIsotopies_iff hb hB).2 ⟨e.symm, fun z hz => e.symm_apply_eq.2 (he z hz).symm, heY,
    ?_⟩
  exact congrArg Iso.inv (Iso.ext hi : (EmbeddedCob3l.forget hb hB).mapIso i =
    renameAlong hb hB e he heX)

/-- **Equality of formal complexes up to planar isotopy** is an equivalence relation. -/
theorem equivalence_isRelabelled : Equivalence (IsRelabelled (planarIsotopies B)) :=
  have := isMultiplicative_planarIsotopies hb hB
  ⟨.refl, fun h => h.symm (planarIsotopies_inv hb hB), .trans⟩

end RefinedNotions
