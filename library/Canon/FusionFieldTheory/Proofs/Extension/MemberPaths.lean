/-
Two different arrows under simultaneous conjugation.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget

/-!
# Two different arrows between conjugate cells

Having two different arrows from one of two parallel cells to the other is invariant under
simultaneous conjugation.

* `FusionFieldTheory.Extension.hasTwoArrows_conj_iff`: two different arrows are kept by
  simultaneous conjugation when source and target have a common section.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace FusionFieldTheory.Extension

section Conjugation

variable {H' : Type u₁} [Category.{v₁} H'] {H : Type u₂} [Category.{v₂} H] {s t : H' ⥤ H}
  (i : H ⥤ H') (es : i ⋙ s ≅ 𝟭 H) (et : i ⋙ t ≅ 𝟭 H)

/-- Two different arrows from `p` to `q` are kept when `p` and `q` are conjugated by one pair of
isomorphisms, source and target having a common section. -/
theorem hasTwoArrows_conj_iff {x y x' y' : H} (a : x ≅ x') (b : y ≅ y') {p q : x ⟶ y}
    {p' q' : x' ⟶ y'} (hp : p ≫ b.hom = a.hom ≫ p') (hq : q ≫ b.hom = a.hom ≫ q') :
    HasTwoArrows s t (es.hom.app x ≫ p ≫ es.inv.app y) (et.hom.app x ≫ q ≫ et.inv.app y) ↔
      HasTwoArrows s t (es.hom.app x' ≫ p' ≫ es.inv.app y')
        (et.hom.app x' ≫ q' ≫ et.inv.app y') := by
  suffices ∀ {x y x' y' : H} (a : x ≅ x') (b : y ≅ y') {p q : x ⟶ y} {p' q' : x' ⟶ y'},
      p ≫ b.hom = a.hom ≫ p' → q ≫ b.hom = a.hom ≫ q' →
      HasTwoArrows s t (es.hom.app x ≫ p ≫ es.inv.app y) (et.hom.app x ≫ q ≫ et.inv.app y) →
      HasTwoArrows s t (es.hom.app x' ≫ p' ≫ es.inv.app y')
        (et.hom.app x' ≫ q' ≫ et.inv.app y') from
    ⟨this a b hp hq, this a.symm b.symm
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hp,
        Iso.inv_hom_id_assoc])
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hq,
        Iso.inv_hom_id_assoc])⟩
  rintro x y x' y' a b p q p' q' hp hq ⟨θ, θ', hne, h₁, h₂, h₃, h₄⟩
  have hc : ∀ {s : H' ⥤ H} (e : i ⋙ s ≅ 𝟭 H) {p : x ⟶ y} {p' : x' ⟶ y'}
      (θ : i.obj x ⟶ i.obj y), p ≫ b.hom = a.hom ≫ p' →
      s.map θ = e.hom.app x ≫ p ≫ e.inv.app y →
      s.map (i.map a.inv ≫ θ ≫ i.map b.hom) = e.hom.app x' ≫ p' ≫ e.inv.app y' := by
    intro s e p p' θ hpb hθ
    have ha : s.map (i.map a.inv) ≫ e.hom.app x = e.hom.app x' ≫ a.inv :=
      e.hom.naturality a.inv
    have hb : e.inv.app y ≫ s.map (i.map b.hom) = b.hom ≫ e.inv.app y' :=
      (e.inv.naturality b.hom).symm
    simp only [Functor.map_comp, hθ, Category.assoc, hb]
    rw [reassoc_of% ha, reassoc_of% hpb, Iso.inv_hom_id_assoc]
  refine ⟨i.map a.inv ≫ θ ≫ i.map b.hom, i.map a.inv ≫ θ' ≫ i.map b.hom,
    fun h ↦ hne ?_, hc es θ hp h₁, hc es θ' hp h₂, hc et θ hq h₃, hc et θ' hq h₄⟩
  rwa [cancel_epi, cancel_mono] at h

end Conjugation

end FusionFieldTheory.Extension
