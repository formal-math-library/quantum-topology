/-
Tensor products of families of objects over pointed finite sets.
-/
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Pairing

/-!
# Tensor products of two maps over pointed finite sets

The tensor product of two maps to a symmetric monoidal infinity-category over one map to
`N(Fin_*)` is the pushforward along the fold of their pairing.  It exists, is unique up to natural
equivalence over the base, keeps the coCartesian edges that both keep, is preserved by families
of symmetric monoidal functors, and tensoring with a family of units changes nothing.

See more: Lurie, *Higher algebra*, 3.2.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.IsTensor`, `FieldTheoryResults.DefectTriple.exists_isTensor`
* `FieldTheoryResults.DefectTriple.IsTensor.unique`, `FieldTheoryResults.DefectTriple.IsTensor.image`
* `FieldTheoryResults.DefectTriple.isTensor_unit_right`, `FieldTheoryResults.DefectTriple.isTensor_unit_left`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {K L V X : SSet.{u}} {q : V ⟶ NFin.{u}} {b : K ⟶ NFin.{u}}

/-- The map `c` is a tensor product of `a` and `a'`. -/
def IsTensor (q : V ⟶ NFin.{u}) (b : K ⟶ NFin.{u}) (c a a' : K ⟶ V) : Prop :=
  ∃ d, IsPairing q b d a a' ∧ IsPushforward q b FinPtd.fold₂.{u} d c

/-- A map over the base of a tensor product. -/
theorem indexMap_id : indexMap (𝟭 FinPtd.{u}) = 𝟙 NFin.{u} :=
  rfl

/-- **Tensor products exist**, and keep the coCartesian edges that both maps keep. -/
theorem exists_isTensor (hq : IsSymmetricMonoidal q) {a a' : K ⟶ V} (ha : a ≫ q = b)
    (ha' : a' ≫ q = b) : ∃ c, IsTensor q b c a a' ∧ c ≫ q = b ∧ ∀ e : K _⦋1⦌,
      IsCoCartesianEdge q (a.app _ e) → IsCoCartesianEdge q (a'.app _ e) →
        IsCoCartesianEdge q (c.app _ e) := by
  obtain ⟨d, hd, hde⟩ := exists_isPairing hq ha ha'
  obtain ⟨c, hc⟩ := exists_isPushforward hq.isCoCartesianFibration FinPtd.fold₂.{u}
    hd.1.comp_source
  exact ⟨c, ⟨d, hd, hc⟩, hc.comp_target.trans (Category.comp_id b), fun e he he' =>
    hc.isCoCartesianEdge_app hq.isCoCartesianFibration (hde e he he')⟩

namespace IsTensor

variable {c c' a a' : K ⟶ V}

/-- **Tensor products are unique** up to natural equivalence over the base. -/
theorem unique (hq : IsSymmetricMonoidal q) (h : IsTensor q b c a a')
    (h' : IsTensor q b c' a a') : AreNaturallyEquivalentOver q c c' := by
  obtain ⟨d, hd, hc⟩ := h
  obtain ⟨d', hd', hc'⟩ := h'
  exact (hc.congr_source hq.isCoCartesianFibration (hd'.unique hq hd)).unique
    hq.isCoCartesianFibration hc'

/-- Tensor products restrict along maps of the parameters. -/
theorem precomp (h : IsTensor q b c a a') (g : L ⟶ K) :
    IsTensor q (g ≫ b) (g ≫ c) (g ≫ a) (g ≫ a') :=
  let ⟨d, hd, hc⟩ := h
  ⟨g ≫ d, ⟨hd.1.precomp g, hd.2.precomp g⟩, hc.precomp g⟩

/-- **Families of maps that keep coCartesian edges keep tensor products.** -/
theorem image {r : X ⟶ NFin.{u}} {c a a' : K ⟶ X} (h : IsTensor r b c a a')
    (Ψ : X ⊗ L ⟶ V) (hΨ : Ψ ≫ q = fst X L ≫ r)
    (hΨc : ∀ e, IsCoCartesianEdge r e → ∀ l : L _⦋0⦌,
      IsCoCartesianEdge q (Ψ.app _ (e, L.σ 0 l))) :
    IsTensor q (fst K L ≫ b) (c ▷ L ≫ Ψ) (a ▷ L ≫ Ψ) (a' ▷ L ≫ Ψ) :=
  let ⟨d, hd, hc⟩ := h
  ⟨d ▷ L ≫ Ψ, ⟨hd.1.image Ψ hΨ hΨc, hd.2.image Ψ hΨ hΨc⟩, hc.image Ψ hΨ hΨc⟩

end IsTensor

/-- Two maps into the fibre over `{*}` are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_fibre_point (hq : IsSymmetricMonoidal q) {z z' : K ⟶ V}
    (hz : z ≫ q = SSet.const (NFin.pt 0)) (hz' : z' ≫ q = SSet.const (NFin.pt 0)) :
    AreNaturallyEquivalentOver q z z' := by
  have := hq.isCoCartesianFibration.1
  obtain ⟨F, -, hF, -, G, hη, -⟩ := hq.segal 0
  have : Quasicategory V := quasicategory_of_innerFibration q
  let g : K ⟶ fibre q (NFin.pt 0) := Subcomplex.lift z (range_le_fibre q _ _ hz)
  let g' : K ⟶ fibre q (NFin.pt 0) := Subcomplex.lift z' (range_le_fibre q _ _ hz')
  have hgg : g ≫ Limits.Pi.lift F = g' ≫ Limits.Pi.lift F := Pi.hom_ext _ _ fun i => i.elim0
  have hg := hη.comp_left g
  have hg' := hη.comp_left g'
  rw [← Category.assoc g, hgg, Category.assoc, Category.comp_id] at hg
  rw [Category.comp_id] at hg'
  obtain ⟨H, H₀, H₁, hH⟩ := hg.trans hg'.symm
  refine areNaturallyEquivalentOver_of_transformation (H ≫ (fibre q (NFin.pt 0)).ι)
    (by rw [reassoc_of% H₀, Subcomplex.lift_ι]) (by rw [reassoc_of% H₁, Subcomplex.lift_ι])
    (by rw [Category.assoc, fibre_ι_comp, hz, comp_const, comp_const]) ?_
  exact hH.image _

/-- The map `a'` is a family of units: a pushforward of a map to the fibre over `{*}` along
the maps from `{*}`. -/
def IsUnitFamily (q : V ⟶ NFin.{u}) (b : K ⟶ NFin.{u}) (a' : K ⟶ V) : Prop :=
  ∃ y, IsPushforward q b fromPoint.{u} y a'

namespace IsUnitFamily

variable {a' : K ⟶ V}

/-- Families of maps that keep coCartesian edges keep families of units. -/
theorem image {r : X ⟶ NFin.{u}} {a' : K ⟶ X} (h : IsUnitFamily r b a') (Ψ : X ⊗ L ⟶ V)
    (hΨ : Ψ ≫ q = fst X L ≫ r)
    (hΨc : ∀ e, IsCoCartesianEdge r e → ∀ l : L _⦋0⦌,
      IsCoCartesianEdge q (Ψ.app _ (e, L.σ 0 l))) :
    IsUnitFamily q (fst K L ≫ b) (a' ▷ L ≫ Ψ) :=
  let ⟨y, hy⟩ := h
  ⟨y ▷ L ≫ Ψ, hy.image Ψ hΨ hΨc⟩

end IsUnitFamily

variable {a a' : K ⟶ V}

/-- Beside a map, the pairing has a unit in the copy it avoids. -/
theorem exists_unitPairing (hq : IsSymmetricMonoidal q) (ha : a ≫ q = b)
    (ha' : IsUnitFamily q b a') {k l : Fin 2} (hkl : k ≠ l) :
    ∃ d, IsPushforward q b (copyProj k) d a ∧
      IsPushforward q b (copyProj l) d a' ∧ IsPushforward q b FinPtd.fold₂.{u} d a := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hsymm : ∀ {f g : K ⟶ V}, AreNaturallyEquivalentOver q f g →
      AreNaturallyEquivalentOver q g f := fun h => AreNaturallyEquivalentOver.symm_of_nerve h
  obtain ⟨d, hd⟩ := exists_isPushforward (b := b) hc (FinPtd.copy.{u} k) (d := a)
    (ha.trans (Category.comp_id b).symm)
  refine ⟨d, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_isPushforward hc (copyProj.{u} k) hd.comp_target
    have h := hd.trans hc hx
    rw [copy_comp_copyProj] at h
    exact hx.congr_target hc (hsymm (h.areNaturallyEquivalentOver_of_id hc))
  · obtain ⟨x, hx⟩ := exists_isPushforward hc (copyProj.{u} l) hd.comp_target
    obtain ⟨z, hz⟩ := exists_isPushforward (b := b) hc toPoint.{u} (d := a)
      (ha.trans (Category.comp_id b).symm)
    obtain ⟨y, hy⟩ := ha'
    have hpt : (b ≫ indexMap ((Functor.const FinPtd.{u}).obj (FinPtd.of 0))) =
        SSet.const (NFin.pt 0) := by
      rw [show indexMap ((Functor.const FinPtd.{u}).obj (FinPtd.of 0)) =
        SSet.const (NFin.pt 0) from nerveMap_const _, comp_const]
    have hz' := hz.congr_target hc (areNaturallyEquivalentOver_of_fibre_point hq
      (hz.comp_target.trans hpt) (hy.comp_source.trans hpt))
    have h := hd.trans hc hx
    rw [copy_comp_copyProj_of_ne hkl] at h
    exact hx.congr_target hc (h.unique hc (hz'.trans hc hy))
  · obtain ⟨x, hx⟩ := exists_isPushforward hc FinPtd.fold₂.{u} hd.comp_target
    have h := hd.trans hc hx
    rw [FinPtd.copy_comp_fold₂] at h
    exact hx.congr_target hc (hsymm (h.areNaturallyEquivalentOver_of_id hc))

/-- **Tensoring with units on the right changes nothing.** -/
theorem isTensor_unit_right (hq : IsSymmetricMonoidal q) (ha : a ≫ q = b)
    (ha' : IsUnitFamily q b a') : IsTensor q b a a a' :=
  let ⟨d, h₀, h₁, h⟩ := exists_unitPairing hq ha ha' (k := 0) (l := 1) (by decide)
  ⟨d, ⟨h₀, h₁⟩, h⟩

/-- **Tensoring with units on the left changes nothing.** -/
theorem isTensor_unit_left (hq : IsSymmetricMonoidal q) (ha : a ≫ q = b)
    (ha' : IsUnitFamily q b a') : IsTensor q b a a' a :=
  let ⟨d, h₁, h₀, h⟩ := exists_unitPairing hq ha ha' (k := 1) (l := 0) (by decide)
  ⟨d, ⟨h₀, h₁⟩, h⟩

end FieldTheoryResults.DefectTriple
