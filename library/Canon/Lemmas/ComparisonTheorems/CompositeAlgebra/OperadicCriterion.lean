import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.AxisFibre
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.AxisPushforward
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.BinaryTensorExists
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeMaps
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.SumTensor
import Canon.Lemmas.InfinityCat.ColimitIso

/-!
# Operadic colimits and tensor products

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be an infinity-category with `n` compatible tensor products.  The sum of a
cone with an object is pushed forward to the tensor product of the pushforward of the cone with an
object.  So a weak operadic colimit is an operadic colimit if tensoring with objects preserves the
colimit that it is pushed forward to (compare Gepner and Haugseng, *Enriched infinity-categories via
non-symmetric infinity-operads*, Proposition A.2.10).

## Main results

* `ComparisonTheorems.CompositeAlgebra.isDeltaOperadicColimit_of_isBinaryTensor`
* `ComparisonTheorems.CompositeAlgebra.isDeltaOperadicColimit_iff_isWeak`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C K L : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- A diagram in the fibre over the corolla that is naturally equivalent to a pushforward is a
pushforward. -/
theorem IsUnderlyingPushforward.of_areNaturallyEquivalent [Quasicategory C] {F : L ⟶ C}
    {E E' : L ⟶ (deltaUnderlying n p : SSet.{u})} (h : IsUnderlyingPushforward p F E)
    (e : AreNaturallyEquivalent E E') : IsUnderlyingPushforward p F E' := by
  obtain ⟨G, hG, rfl, h₁⟩ := h
  obtain ⟨W, rfl, rfl, hW⟩ := e
  have hp : InnerFibration p := innerFibration_of_quasicategory_nerve p
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have hW' : IsActivePushforward p (W ≫ (deltaUnderlying n p).ι) := fun l => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    obtain ⟨g, l', ⟨s⟩, ⟨t⟩⟩ := (hW l).map (deltaUnderlying n p).ι
    refine ⟨isCoCartesianEdge_of_isInvertibleEdge hp (Edge.map _ _)
      (SSet.isInvertibleEdge_of_left_right _ s t), ?_⟩
    have := (deltaUnderlying_le_activePart p) _
      (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ W)).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  obtain ⟨c, hc, hc₀, hc₁⟩ := exists_comp_isActivePushforward hG hW'
    (h₁.trans (Category.assoc _ _ _))
  exact ⟨c, hc, hc₀, hc₁.trans (Category.assoc _ _ _).symm⟩

/-- The edges of a constant diagram lie over active edges. -/
theorem isActiveEdge_const (p : C ⟶ NDelta.{u} n) (X : C _⦋0⦌) (y : L _⦋1⦌) :
    NDelta.IsActiveEdge (((const X : L ⟶ C) ≫ p).app _ y) := by
  rw [const_comp]
  obtain ⟨Z, hZ⟩ := ComposableArrows.mk₀_surjective (p.app _ X)
  rw [hZ]
  exact fun _ => ⟨rfl, rfl⟩

/-- A constant diagram has a constant pushforward. -/
theorem exists_isUnderlyingPushforward_const (hp : IsCoCartesianFibration p) (X : C _⦋0⦌) :
    ∃ Y : (deltaUnderlying n p : SSet.{u}) _⦋0⦌, ∀ L : SSet.{u},
      IsUnderlyingPushforward p (const X : L ⟶ C) (const Y) := by
  obtain ⟨F', hF'⟩ := exists_isUnderlyingPushforward hp (isActiveEdge_const (L := Δ[0]) p X)
  refine ⟨SSet.yonedaEquiv F', fun L => ?_⟩
  have e : F' = const (SSet.yonedaEquiv F') := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have h := hF'.comp (stdSimplex.isTerminalObj₀.from L)
  rwa [comp_const, e, comp_const] at h

/-- A weak operadic colimit is pushed forward to a colimit. -/
theorem IsWeakDeltaOperadicColimit.isColimitCocone [Quasicategory C]
    {F : cone K ⟶ (activePart p : SSet.{u})} (hF : IsWeakDeltaOperadicColimit p F)
    {E : cone K ⟶ (deltaUnderlying n p : SSet.{u})}
    (hE : IsUnderlyingPushforward p (F ≫ (activePart p).ι) E) :
    IsColimitCocone (pushout.inl _ _ ≫ E) (E.app _ (coneVertex K)) := by
  obtain ⟨G, hG, h₀, h₁⟩ := hE
  exact (isWeakDeltaOperadicColimit_iff hG h₀ h₁).1 hF

/-- **Operadic colimits and tensor products.**  A weak operadic colimit is an operadic colimit if in
each direction tensoring with objects, on either side, preserves the colimit that it is pushed
forward to. -/
theorem isDeltaOperadicColimit_of_isBinaryTensor (hp : IsCoCartesianFibration p)
    (hr : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C),
      IsPullback t r p (NDelta.incl k) → IsDeltaMonoidal 1 r)
    {F : cone K ⟶ (activePart p : SSet.{u})} (hF : IsWeakDeltaOperadicColimit p F)
    (H : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C)
      (e : (deltaUnderlying 1 r : SSet.{u}) ≅ (deltaUnderlying n p : SSet.{u}))
      (E : cone K ⟶ (deltaUnderlying 1 r : SSet.{u})) (Y : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌)
      (T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r),
      IsPullback t r p (NDelta.incl k) →
        e.hom ≫ (deltaUnderlying n p).ι = (deltaUnderlying 1 r).ι ≫ t →
          IsUnderlyingPushforward p (F ≫ (activePart p).ι) (E ≫ e.hom) →
            IsBinaryTensor r (𝟙 _) (const Y) T ∨ IsBinaryTensor r (const Y) (𝟙 _) T →
              IsColimitCocone (pushout.inl _ _ ≫ E ≫ T) ((E ≫ T).app _ (coneVertex K))) :
    IsDeltaOperadicColimit p F := by
  have := hp.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  refine ⟨hF, fun k D r t F' S X sq hax hsum => ?_⟩
  have hrm := hr k D r t sq
  have hrc := hrm.isCoCartesianFibration
  have := hrc.1
  have : Quasicategory D := quasicategory_of_innerFibration r
  have hact : ∀ (S : cone K ⟶ (activePart r : SSet.{u})) (y : (cone K) _⦋1⦌),
      NDelta.IsActiveEdge (((S ≫ (activePart r).ι) ≫ r).app _ y) := isActiveEdge_app
  obtain ⟨E, hE⟩ := exists_isUnderlyingPushforward hrc (hact F')
  obtain ⟨S₁, hS₁⟩ := exists_isUnderlyingPushforward hrc (hact S)
  obtain ⟨Y, hY⟩ := exists_isUnderlyingPushforward_const hrc X
  obtain ⟨e, he⟩ := exists_corollaIso sq
  have hEp : IsUnderlyingPushforward p (F ≫ (activePart p).ι) (E ≫ e.hom) := by
    obtain ⟨G', hG', h₀, h₁⟩ := hE
    obtain ⟨G, hG, hG₀, hG₁⟩ := IsAxisPushforward.exists_isActivePushforward hp sq
      (by rw [Category.assoc]; exact hax) hG' h₀
    exact ⟨G, hG, hG₀, by rw [hG₁, reassoc_of% h₁, Category.assoc, he]⟩
  have hE' : IsUnderlyingPushforward r (F' ≫ (activePart r).ι) (E ≫ 𝟙 _) := by
    rwa [Category.comp_id]
  have hY' : IsUnderlyingPushforward r (const X : cone K ⟶ D) (E ≫ const Y) := by
    rw [comp_const]
    exact hY _
  obtain ⟨T, hT, hTE⟩ : ∃ T, (IsBinaryTensor r (𝟙 _) (const Y) T ∨
      IsBinaryTensor r (const Y) (𝟙 _) T) ∧ AreNaturallyEquivalent (E ≫ T) S₁ := by
    obtain hsum | hsum := hsum
    · obtain ⟨T, hT⟩ := exists_isBinaryTensor hrm (𝟙 _) (const Y)
      exact ⟨T, .inl hT, areNaturallyEquivalent_of_isSum hrm (hact F') (hact S) hsum
        hT hE' hY' hS₁⟩
    · obtain ⟨T, hT⟩ := exists_isBinaryTensor hrm (const Y) (𝟙 _)
      exact ⟨T, .inr hT, areNaturallyEquivalent_of_isSum hrm (isActiveEdge_const r X)
        (hact S) hsum hT hY' hE' hS₁⟩
  have : Quasicategory (deltaUnderlying 1 r : SSet.{u}) := quasicategory_fibre r _
  obtain ⟨G, hG, h₀, h₁⟩ := hS₁.of_areNaturallyEquivalent hTE.symm
  exact (isWeakDeltaOperadicColimit_iff hG h₀ h₁).2 (H k D r t e E Y T sq he hEp hT)

/-- If in each direction tensoring with objects preserves colimits of the shape `K`, then every weak
operadic colimit of this shape is an operadic colimit. -/
theorem isDeltaOperadicColimit_iff_isWeak (hp : IsCoCartesianFibration p)
    (hr : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C),
      IsPullback t r p (NDelta.incl k) → IsDeltaMonoidal 1 r)
    (H : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C)
      (Y : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌)
      (T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r),
      IsPullback t r p (NDelta.incl k) →
        IsBinaryTensor r (𝟙 _) (const Y) T ∨ IsBinaryTensor r (const Y) (𝟙 _) T →
          PreservesColimitsOfShape K T)
    (F : cone K ⟶ (activePart p : SSet.{u})) :
    IsDeltaOperadicColimit p F ↔ IsWeakDeltaOperadicColimit p F := by
  refine ⟨fun h => h.1, fun hF => isDeltaOperadicColimit_of_isBinaryTensor hp hr hF
    fun k D r t e E Y T sq he hE hT => ?_⟩
  have := hp.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have h := hF.isColimitCocone hE
  rw [← Category.assoc] at h ⊢
  exact H k D r t Y T sq hT _ _ ((isColimitCocone_comp_iso_iff e.hom _ _).1 h)

end ComparisonTheorems.CompositeAlgebra
