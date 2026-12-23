import Canon.InfinityCat.CompositeAlgebra.OperadicExtension
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.EmptyDiagram
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.NoDirection
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.SingleObject
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.SumCongr
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.WordSums
import Canon.InfinityCat.CompositeAlgebra.Sanity
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.ShortObjects
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.SymmetricMonoidal
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.TensorSums
import Mathlib.Algebra.Order.Group.End
import Mathlib.Computability.Language

/-!
# Tests for operadic colimits and operadic left Kan extensions

In an infinity-category with tensor products a cocone in the underlying infinity-category is an
operadic colimit exactly when it is a colimit that tensoring with objects preserves.  The operadic
colimits of single objects are the tensor products.

In the truth values with `n` compatible tensor products, all of them disjunction, a cone is a weak
operadic colimit when the value of its cone point is the disjunction of the others.  This is an
operadic colimit if the diagram is not empty.  The operadic left Kan extensions from the cellular
objects over `I` are then the composite algebras: the constant ones are examples, the algebra of the
boxes with a side of length at least two is not.

In the monoidal infinity-category of an ordered monoid, which need not be commutative, operadic
colimits are the least upper bounds that multiplication on either side preserves.

In the types with the product an algebra over `Δ_{/[2]}` consists of three monoids, two bimodules
over the middle one and a balanced pairing of them.  It is the operadic left Kan extension of its
restriction to the cellular objects exactly when the target of the pairing is the balanced product.

With no tensor products operadic colimits are colimits, and operadic left Kan extensions are left
Kan extensions.
-/

namespace ComparisonTheorems.CompositeAlgebra

namespace OperadicExtensionSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

section OneDirection

variable {C K : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- For one direction, as in an operad over `Δᵒᵖ`, a cone of active morphisms is an operadic colimit
exactly when it and its sums with each object, on either side, are weak operadic colimits. -/
theorem isDeltaOperadicColimit_iff_isSum (hp : InnerFibration p)
    (F : cone K ⟶ (activePart p : SSet.{u})) :
    IsDeltaOperadicColimit p F ↔ IsWeakDeltaOperadicColimit p F ∧
      ∀ (X : C _⦋0⦌) (H : cone K ⟶ (activePart p : SSet.{u})),
        IsSum p (F ≫ (activePart p).ι) (const X) (H ≫ (activePart p).ι) ∨
          IsSum p (const X) (F ≫ (activePart p).ι) (H ≫ (activePart p).ι) →
            IsWeakDeltaOperadicColimit p H := by
  refine ⟨fun h => ⟨h.1, fun X H hH => h.isWeak_of_isSum hp hH⟩,
    fun ⟨hF, h⟩ => ⟨hF, fun k D r t F' H X sq hF' hH => ?_⟩⟩
  have := hp
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨i, rfl, rfl, hc⟩ := exists_iso_of_isPullback_incl sq
  have : Quasicategory D := quasicategory_of_iso i.symm
  have hX : (const X : cone K ⟶ D) ≫ i.hom = const (i.hom.app _ X) := const_comp _ _
  refine (isWeakDeltaOperadicColimit_iff_of_isIso i.hom rfl).2
    (h (i.hom.app _ X) (H ≫ activeMap i.hom) (hH.imp (fun hH => ?_) fun hH => ?_))
  · exact (hX ▸ hH.comp rfl hc).congr hp (hF'.areNaturallyEquivalent hp)
      (areNaturallyEquivalent_refl _)
  · exact (hX ▸ hH.comp rfl hc).congr hp (areNaturallyEquivalent_refl _)
      (hF'.areNaturallyEquivalent hp)

end OneDirection

section TensorProducts

variable {n : ℕ} {C C' K : SSet.{u}} {p : C ⟶ NDelta.{u} n} {p' : C' ⟶ NDelta.{u} n}

/-- In an infinity-category with tensor products a cone of active morphisms is a weak operadic
colimit exactly when its active pushforward to the underlying infinity-category is a colimit. -/
theorem isWeakDeltaOperadicColimit_iff_isColimitCocone (hp : IsDeltaMonoidal n p)
    {F : cone K ⟶ (activePart p : SSet.{u})} {E : cone K ⟶ (deltaUnderlying n p : SSet.{u})}
    (hE : IsUnderlyingPushforward p (F ≫ (activePart p).ι) E) :
    IsWeakDeltaOperadicColimit p F ↔
      IsColimitCocone (pushout.inl _ _ ≫ E) (E.app _ (coneVertex K)) := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨G, hG, h₀, h₁⟩ := hE
  exact CompositeAlgebra.isWeakDeltaOperadicColimit_iff hG h₀ h₁

/-- In an infinity-category with tensor products weak operadic colimits are invariant under natural
transformations of active morphisms with coCartesian components. -/
theorem isWeakDeltaOperadicColimit_congr (hp : IsDeltaMonoidal n p)
    (W : cone K ⊗ Δ[1] ⟶ (activePart p : SSet.{u}))
    (hW : ∀ v, IsCoCartesianEdge p (component (W ≫ (activePart p).ι) v)) :
    IsWeakDeltaOperadicColimit p (ι₀ ≫ W) ↔ IsWeakDeltaOperadicColimit p (ι₁ ≫ W) := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨E, G, hG, h₀, h₁⟩ := exists_isUnderlyingPushforward hp.isCoCartesianFibration
    (F := (ι₁ ≫ W) ≫ (activePart p).ι) (isActiveEdge_app _)
  have hW' : IsActivePushforward p (W ≫ (activePart p).ι) := fun v =>
    ⟨hW v, isActiveEdge_app (lift (const v) (𝟙 Δ[1]) ≫ W) (yonedaEquiv (𝟙 _))⟩
  obtain ⟨c, hc, hc₀, hc₁⟩ := exists_comp_isActivePushforward hW' hG h₀.symm
  exact (isWeakDeltaOperadicColimit_iff_isColimitCocone hp ⟨c, hc, hc₀, hc₁.trans h₁⟩).trans
    (isWeakDeltaOperadicColimit_iff_isColimitCocone hp ⟨G, hG, h₀, h₁⟩).symm

/-- In an infinity-category with tensor products a cocone `F` in the underlying infinity-category is
an operadic colimit exactly when it is a colimit and tensoring with any object `Y`, in each
direction and on either side, carries it to a colimit. -/
theorem isDeltaOperadicColimit_underlying_iff (hp : IsDeltaMonoidal n p)
    (F : cone K ⟶ (deltaUnderlying n p : SSet.{u})) :
    IsDeltaOperadicColimit p (F ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart p)) ↔
      IsColimitCocone (pushout.inl _ _ ≫ F) (F.app _ (coneVertex K)) ∧
        ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C)
          (E : cone K ⟶ (deltaUnderlying 1 r : SSet.{u}))
          (Y : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌)
          (T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r),
          IsPullback t r p (NDelta.incl k) →
            E ≫ (deltaUnderlying 1 r).ι ≫ t = F ≫ (deltaUnderlying n p).ι →
              IsBinaryTensor r (𝟙 _) (const Y) T ∨ IsBinaryTensor r (const Y) (𝟙 _) T →
                IsColimitCocone (pushout.inl _ _ ≫ E ≫ T) ((E ≫ T).app _ (coneVertex K)) := by
  have hc := hp.isCoCartesianFibration
  have hF := isUnderlyingPushforward_refl hc.1 F
  have hw := isWeakDeltaOperadicColimit_iff_isColimitCocone hp
    (F := F ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart p)) hF
  have hr : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C),
      IsPullback t r p (NDelta.incl k) → IsDeltaMonoidal 1 r := fun k D r t sq =>
    DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal ⟨hp, t, sq⟩
  refine ⟨fun h => ⟨hw.1 h.1, fun k D r t E Y T sq hE hT => ?_⟩,
    fun ⟨hcol, h⟩ => isDeltaOperadicColimit_of_isBinaryTensor hc hr (hw.2 hcol)
      fun k D r t e E Y T sq he hE hT => ?_⟩
  · have hax : IsAxisPushforward p k
        ((F ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart p)) ≫ (activePart p).ι)
        ((E ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart r)) ≫ (activePart r).ι ≫ t) := by
      have := isAxisPushforward_refl hc.1 k (F ≫ (deltaUnderlying n p).ι)
      nth_rw 2 [← hE] at this
      exact this
    have h₁ : (E ≫ 𝟙 _) ≫ (deltaUnderlying 1 r).ι =
        (E ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart r)) ≫ (activePart r).ι := by
      rw [Category.comp_id]
      rfl
    have h₂ : (E ≫ const Y) ≫ (deltaUnderlying 1 r).ι = const Y.1 := by
      rw [comp_const, const_comp]
      rfl
    have hr' := hr k D r t sq
    rcases hT with hT | hT
    all_goals
      obtain ⟨H, hs, hH⟩ := exists_isSum_of_isBinaryTensor hr'.isCoCartesianFibration.1 hT E
      rw [h₁, h₂] at hs
      refine (isWeakDeltaOperadicColimit_iff_isColimitCocone hr' hH).1
        (h.2 k D r t _ H Y.1 sq hax ?_)
    exacts [.inl hs, .inr hs]
  · have hr' := hr k D r t sq
    have := hr'.isCoCartesianFibration.1
    have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
    have : Quasicategory D := quasicategory_of_innerFibration r
    have : Quasicategory (deltaUnderlying 1 r : SSet.{u}) := quasicategory_fibre r _
    have hE' : AreNaturallyEquivalent ((F ≫ e.inv) ≫ T) (E ≫ T) := by
      simpa using (hF.areNaturallyEquivalent hc hE).comp_right (e.inv ≫ T)
    have hT' := isUnderlyingPushforward_refl hr'.isCoCartesianFibration.1 ((F ≫ e.inv) ≫ T)
    exact (isWeakDeltaOperadicColimit_iff_isColimitCocone hr'
      (F := ((F ≫ e.inv) ≫ T) ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart r))
      (hT'.of_areNaturallyEquivalent hE')).1
        ((isWeakDeltaOperadicColimit_iff_isColimitCocone hr' hT').2
          (h k D r t (F ≫ e.inv) Y T sq (by rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]) hT))

/-- If tensoring with objects preserves colimits of the shape `K`, then all weak operadic colimits
of this shape are operadic colimits.  If the underlying infinity-category also has these colimits,
then every diagram of active morphisms has an operadic colimit with cone point over the corolla. -/
theorem exists_isDeltaOperadicColimit (hp : IsDeltaMonoidal n p)
    (hT : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C)
      (Y : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌)
      (T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r),
      IsPullback t r p (NDelta.incl k) →
        IsBinaryTensor r (𝟙 _) (const Y) T ∨ IsBinaryTensor r (const Y) (𝟙 _) T →
          PreservesColimitsOfShape K T) :
    (∀ F : cone K ⟶ (activePart p : SSet.{u}),
      IsDeltaOperadicColimit p F ↔ IsWeakDeltaOperadicColimit p F) ∧
    (HasColimitsOfShape K (deltaUnderlying n p : SSet.{u}) →
      ∀ F : K ⟶ (activePart p : SSet.{u}), ∃ F' : cone K ⟶ (activePart p : SSet.{u}),
        coneBase K ≫ F' = F ∧ p.app _ (F'.app _ (coneVertex K)).1 = NDelta.corolla n ∧
          IsDeltaOperadicColimit p F') := by
  have key := isDeltaOperadicColimit_iff_isWeak hp.isCoCartesianFibration
    (fun k D r t sq => DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal ⟨hp, t, sq⟩) hT
  refine ⟨key, fun hK F => ?_⟩
  obtain ⟨F', h₀, h₁, h⟩ := exists_isWeakDeltaOperadicColimit hp.isCoCartesianFibration hK F
  exact ⟨F', h₀, h₁, (key F').2 h⟩

/-- The operadic colimits of single objects are the tensor products: in an infinity-category with
tensor products an active morphism to an object over the corolla, as a cone on its source, is an
operadic colimit exactly when it is coCartesian. -/
theorem isDeltaOperadicColimit_point_iff (hp : IsDeltaMonoidal n p)
    {F : cone Δ[0] ⟶ (activePart p : SSet.{u})}
    (hF : p.app _ (F.app _ (coneVertex Δ[0])).1 = NDelta.corolla n) :
    IsDeltaOperadicColimit p F ↔
      IsCoCartesianEdge p (pointEdge (pushout.inl _ _ ≫ F ≫ (activePart p).ι)) := by
  have quasi : ∀ {m : ℕ} {D : SSet.{u}} {r : D ⟶ NDelta.{u} m}, IsDeltaMonoidal m r →
      Quasicategory (deltaUnderlying m r : SSet.{u}) := fun {m D r} hr => by
    have := hr.isCoCartesianFibration.1
    have : Quasicategory (NDelta.{u} m) := inferInstanceAs (Quasicategory (nerve _))
    have : Quasicategory D := quasicategory_of_innerFibration r
    exact quasicategory_fibre r _
  have := quasi hp
  obtain ⟨E, hE⟩ := exists_isUnderlyingPushforward hp.isCoCartesianFibration
    (F := F ≫ (activePart p).ι) (isActiveEdge_app F)
  let e : Edge _ (coneVertex (Δ[0] : SSet.{u})) := Edge.mk (pointEdge (pushout.inl _ _)) rfl
    ((δ_zero_component _ _).trans (by rw [ι₁_inl, InfinityCat.const_app_vertex]))
  refine ((exists_isDeltaOperadicColimit hp fun k D r t Y T sq _ => ?_).1 F).trans
    ((isWeakDeltaOperadicColimit_iff_isColimitCocone hp hE).trans
      ((isColimitCocone_point_iff (by rw [← Category.assoc, ι₁_inl, const_comp])).trans ?_))
  · have := quasi (DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal ⟨hp, t, sq⟩)
    exact preservesColimitsOfShape_point T
  · refine Iff.trans ?_ (hE.isCoCartesianEdge_map_iff hp.isCoCartesianFibration.1 e hF).symm
    exact ⟨isInvertibleEdge_of_edge_eq rfl, isInvertibleEdge_of_edge_eq rfl⟩

/-- A functor that is monoidal for all tensor products and preserves colimits of the shape `K`
carries weak operadic colimits of this shape to weak operadic colimits. -/
theorem isWeakDeltaOperadicColimit_comp (hp : IsDeltaMonoidal n p) (hp' : IsDeltaMonoidal n p')
    {t : C ⟶ C'} (ht : t ≫ p' = p)
    (hc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge p' (t.app _ e))
    (hK : PreservesColimitsOfShape K (fibreMap t ht (NDelta.corolla n)))
    {F : cone K ⟶ (activePart p : SSet.{u})} {F' : cone K ⟶ (activePart p' : SSet.{u})}
    (hF : F ≫ (activePart p).ι ≫ t = F' ≫ (activePart p').ι)
    (h : IsWeakDeltaOperadicColimit p F) : IsWeakDeltaOperadicColimit p' F' := by
  obtain ⟨E, G, hG, h₀, h₁⟩ := exists_isUnderlyingPushforward hp.isCoCartesianFibration
    (F := F ≫ (activePart p).ι) (isActiveEdge_app F)
  refine (isWeakDeltaOperadicColimit_iff_isColimitCocone hp'
    (E := E ≫ fibreMap t ht (NDelta.corolla n)) ⟨G ≫ t, fun k => ?_, ?_, ?_⟩).2 ?_
  · obtain ⟨a, b⟩ := hG k
    rw [← ht] at b
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact ⟨hc _ a, b⟩
  · rw [← Category.assoc, h₀, Category.assoc, hF]
  · rw [← Category.assoc, h₁]
    rfl
  · rw [← Category.assoc]
    exact hK _ _ ((isWeakDeltaOperadicColimit_iff_isColimitCocone hp ⟨G, hG, h₀, h₁⟩).1 h)

end TensorProducts

section TruthValues

variable {n : ℕ} {C D K L : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}

/-- In truth values a cone of active morphisms is a weak operadic colimit exactly when the value of
the cone point implies the disjunction of the values of the diagram. -/
theorem isWeakDeltaOperadicColimit_iff {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}}
    (hΦ : IsTruthValued t p Φ) (F : cone K ⟶ (activePart p : SSet.{u})) :
    IsWeakDeltaOperadicColimit p F ↔
      (disjunction t (F.app _ (coneVertex K)).1 →
        ∃ k, disjunction t (F.app _ ((coneBase K).app _ k)).1) :=
  isEquivalence_coneBase_iff hΦ F (Subcomplex.lift_ι _ _)

/-- In truth values a weak operadic colimit of a non-empty diagram is an operadic colimit. -/
theorem isDeltaOperadicColimit_of_nonempty
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) (k₀ : K _⦋0⦌)
    {F : cone K ⟶ (activePart p : SSet.{u})} (hF : IsWeakDeltaOperadicColimit p F) :
    IsDeltaOperadicColimit p F := by
  refine ⟨hF, fun k D r t' F' H X sq' ⟨G, h₀, h₁, hG, _⟩ hH => isEquivalence_coneBase_of_sum sq sq'
    k₀ hG h₀ h₁ ((isWeakDeltaOperadicColimit_iff (.of_cut sq) F).1 hF)
    (P := disjunction (t' ≫ t) X) (fun l => ?_) (Subcomplex.lift_ι _ _)⟩
  have hX : (const X : cone K ⟶ D).app _ l = X := InfinityCat.const_app_vertex X l
  rcases hH with ⟨a, b, a₀, a₁, b₀, b₁, h⟩ | ⟨a, b, a₀, a₁, b₀, b₁, h⟩
  · have := disjunction_iff_of_components sq sq' a₀ a₁ b₀ b₁ l rfl rfl (h l).1 (h l).2.1 (h l).2.2.2
    rwa [hX] at this
  · have := disjunction_iff_of_components sq sq' a₀ a₁ b₀ b₁ l rfl rfl (h l).1 (h l).2.1 (h l).2.2.2
    rw [hX] at this
    exact this.trans or_comm

/-- In truth values, if every object over the corolla has an active morphism from an object of `A`,
then an algebra is the operadic left Kan extension of its restriction to `A` exactly when its value
at an object over the corolla implies its value at an object of `A` with an active morphism to it.
-/
theorem isDeltaOperadicLeftKanExtension_iff
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) {B : SSet.{u}} {π : B ⟶ NDelta.{u} n}
    {A : B.Subcomplex} {M : B ⟶ C} (hM : IsDeltaAlg π p M)
    (hA : ∀ b : (activePart π : SSet.{u}) _⦋0⦌, π.app _ b.1 = NDelta.corolla n →
      ∃ e : (activePart π : SSet.{u}) _⦋1⦌, (activePart π : SSet.{u}).δ 0 e = b ∧
        ((activePart π : SSet.{u}).δ 1 e).1 ∈ A.obj _) :
    IsDeltaOperadicLeftKanExtension π A p M ↔
      ∀ b : (activePart π : SSet.{u}) _⦋0⦌, π.app _ b.1 = NDelta.corolla n →
        disjunction t (M.app _ b.1) →
          ∃ e : (activePart π : SSet.{u}) _⦋1⦌, (activePart π : SSet.{u}).δ 0 e = b ∧
            ((activePart π : SSet.{u}).δ 1 e).1 ∈ A.obj _ ∧
              disjunction t (M.app _ ((activePart π : SSet.{u}).δ 1 e).1) := by
  constructor
  · rintro ⟨-, h⟩ b hb hv
    obtain ⟨G, hG, hcol, -⟩ := h b hb
    exact (exists_disjunction_coneBase_iff hG).1 ((isWeakDeltaOperadicColimit_iff (.of_cut sq) G).1
      hcol ((congrArg (disjunction t) (app_coneVertex hG)).mpr hv))
  · refine fun h => ⟨hM, fun b hb => ?_⟩
    obtain ⟨k₀⟩ := nonempty_objectsOver_iff.2 (hA b hb)
    obtain ⟨G, hG⟩ := exists_coneOver (A := A) (b := b) hM.1
    exact ⟨G, hG, isDeltaOperadicColimit_of_nonempty sq k₀
      ((isWeakDeltaOperadicColimit_iff (.of_cut sq) G).2 fun hv =>
        (exists_disjunction_coneBase_iff hG).2
          (h b hb ((congrArg (disjunction t) (app_coneVertex hG)).mp hv)))⟩

/-- Non-example: in truth values with at least one tensor product, the cone on the empty diagram
with a false cone point over the corolla is a weak operadic colimit, but no operadic colimit:
`False` is initial, and its disjunction with `True` is not. -/
theorem isWeakDeltaOperadicColimit_and_not_isDeltaOperadicColimit
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) (k : Fin n) [IsEmpty (K _⦋0⦌)]
    {F : cone K ⟶ (activePart p : SSet.{u})}
    (hF : p.app _ (F.app _ (coneVertex K)).1 = NDelta.corolla n)
    (hf : ¬ disjunction t (F.app _ (coneVertex K)).1) :
    IsWeakDeltaOperadicColimit p F ∧ ¬ IsDeltaOperadicColimit p F :=
  ⟨(isWeakDeltaOperadicColimit_iff (.of_cut sq) F).2 fun h => absurd h hf,
    not_isDeltaOperadicColimit_of_isEmpty sq k hF⟩

/-- Non-example: so no algebra with an object over the corolla is the operadic left Kan extension of
its restriction to the empty subset. -/
theorem not_isDeltaOperadicLeftKanExtension_bot
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) (k : Fin n) {B : SSet.{u}}
    {π : B ⟶ NDelta.{u} n} {M : B ⟶ C} {b : B _⦋0⦌} (hb : π.app _ b = NDelta.corolla n) :
    ¬ IsDeltaOperadicLeftKanExtension π ⊥ p M := by
  rintro ⟨hM, h⟩
  obtain ⟨G, hG, hcol⟩ := h ⟨b, vertex_mem_activeMorphisms b⟩ hb
  have : IsEmpty ((activeOver π ⊥ ⟨b, vertex_mem_activeMorphisms b⟩ : SSet.{u}) _⦋0⦌) :=
    ⟨fun s => s.2⟩
  exact not_isDeltaOperadicColimit_of_isEmpty sq k ((congrArg (p.app _) (app_coneVertex hG)).trans
    ((congrArg (fun φ : B ⟶ NDelta.{u} n => φ.app _ b) hM.1).trans hb)) hcol

end TruthValues

section Boxes

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- In the truth values with `n` compatible tensor products, the algebra over `Δⁿ_{/I}` of a
monotone predicate on boxes is the operadic left Kan extension of its restriction to the cellular
objects exactly when each box with the predicate has a cellular subdivision with a cell that has it.
-/
theorem isCellularKanExtension_boxAlg_iff (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    IsCellularKanExtension (PropFam.deltaProj.{u} n) I
        (PropFam.boxAlg (PropFam.isPullback_deltaProj n) I Pval hmono) ↔
      ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, Pval ξ →
        ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
          Pval (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell) := by
  have sq := PropFam.isPullback_deltaProj.{u} n
  let P : (NDelta.over.{u} I) _⦋0⦌ → Prop := fun y =>
    disjunction (PropFam.deltaFst.{u} n) ((PropFam.boxAlg sq I Pval hmono).app _ y)
  refine (isDeltaOperadicLeftKanExtension_iff sq (PropFam.isDeltaAlg_boxAlg sq hmono)
    fun b hb => ?_).trans ⟨fun h ξ hξ => ?_, fun h b hb hv => ?_⟩
  · obtain ⟨ξ, hξ⟩ := exists_eq_over_mk hb
    obtain ⟨e, h₀, h₁, -⟩ :=
      (exists_activeEdge_iff ξ hξ fun _ => True).2 ⟨DeltaN.ActCell.padded ξ, trivial⟩
    exact ⟨e, h₀, h₁⟩
  · obtain ⟨a, ha⟩ := (exists_activeEdge_iff ξ rfl P).1
      (h ⟨ComposableArrows.mk₀ (op (Over.mk ξ)), vertex_mem_activeMorphisms _⟩ rfl
        ((disjunction_boxAlg_corolla_iff sq hmono ξ).2 hξ))
    exact ⟨a, (disjunction_boxAlg_iff sq hmono (Over.mk a.cell)).1 ha⟩
  · obtain ⟨ξ, hξ⟩ := exists_eq_over_mk hb
    rw [hξ] at hv
    obtain ⟨a, ha⟩ := h ξ ((disjunction_boxAlg_corolla_iff sq hmono ξ).1 hv)
    exact (exists_activeEdge_iff ξ hξ P).2
      ⟨a, (disjunction_boxAlg_iff sq hmono (Over.mk a.cell)).2 ha⟩

/-- In the truth values with `n` compatible tensor products, the operadic left Kan extensions from
the cellular objects among the algebras of monotone predicates on boxes are the composite ones. -/
theorem isCellularKanExtension_boxAlg_iff_isComposite
    (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    IsCellularKanExtension (PropFam.deltaProj.{u} n) I
        (PropFam.boxAlg (PropFam.isPullback_deltaProj n) I Pval hmono) ↔
      DeltaAlg.IsComposite (PropFam.deltaProj.{u} n) I
        (PropFam.boxAlg (PropFam.isPullback_deltaProj n) I Pval hmono) :=
  (isCellularKanExtension_boxAlg_iff Pval hmono).trans
    (CompositeAlgebraSanity.isComposite_boxAlg_iff Pval hmono).symm

/-- In the truth values with `n` compatible tensor products, the operadic left Kan extensions from
the cellular objects are the free algebras: the algebra of a monotone predicate `Pval` on boxes is
one exactly when `Pval` implies each monotone predicate that it implies on the cellular boxes. -/
theorem isCellularKanExtension_boxAlg_iff_free
    (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    IsCellularKanExtension (PropFam.deltaProj.{u} n) I
        (PropFam.boxAlg (PropFam.isPullback_deltaProj n) I Pval hmono) ↔
      ∀ Q : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop,
        (∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Q ξ → Q ξ') → (∀ ζ, DeltaN.IsCellular ζ → Pval ζ → Q ζ) →
          ∀ ξ, Pval ξ → Q ξ := by
  refine (isCellularKanExtension_boxAlg_iff Pval hmono).trans
    ⟨fun h Q hQ hPQ ξ hξ => ?_, fun h ξ hξ => ?_⟩
  · obtain ⟨a, c, hc⟩ := h ξ hξ
    have hle : DeltaN.BoxLE (DeltaN.cellHom.{u} a.mid.shape c) a.act := fun k =>
      ⟨(a.2.1 k).1.trans_le (Fin.zero_le _), (Fin.le_last _).trans_eq (a.2.1 k).2.symm⟩
    exact (congrArg Q a.fac).mp (hQ _ _ (DeltaN.boxLE_comp hle a.cell)
      (hPQ _ (isCellular_cellHom_comp a.2.2.1 c) hc))
  · obtain ⟨ζ, hζ, hc, hv⟩ := h (fun ξ => ∃ ζ, DeltaN.BoxLE ζ ξ ∧ DeltaN.IsCellular ζ ∧ Pval ζ)
      (fun ξ ξ' h ⟨ζ, hζ, hc, hv⟩ =>
        ⟨ζ, fun k => ⟨(h k).1.trans (hζ k).1, (hζ k).2.trans (h k).2⟩, hc, hv⟩)
      (fun ζ hc hv => ⟨ζ, fun _ => ⟨le_rfl, le_rfl⟩, hc, hv⟩) ξ hξ
    obtain ⟨c, hle⟩ := exists_cell_boxLE hζ hc
    exact ⟨_, c, hmono _ _ hle hv⟩

/-- In the truth values with `n` compatible tensor products, for every algebra over `Δⁿ_{/I}` there
is exactly one operadic left Kan extension from the cellular objects with the same restriction to
them. -/
theorem existsUnique_isCellularKanExtension {M : NDelta.over.{u} I ⟶ _}
    (hM : IsDeltaAlg (NDelta.overProj I) (PropFam.deltaProj.{u} n) M) :
    ∃! M' : NDelta.over.{u} I ⟶ _, IsCellularKanExtension (PropFam.deltaProj.{u} n) I M' ∧
      nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M' = nerveMap (DeltaN.cellular I).ι.op ≫ M := by
  have sq := PropFam.isPullback_deltaProj.{u} n
  obtain ⟨P, hP, rfl⟩ := PropFam.exists_eq_boxAlg sq M hM
  have hres : ∀ {Q hQ}, nerveMap (DeltaN.cellular.{u} I).ι.op ≫ PropFam.boxAlg sq I Q hQ =
      nerveMap (DeltaN.cellular I).ι.op ≫ PropFam.boxAlg sq I P hP ↔
        ∀ ζ, DeltaN.IsCellular ζ → (Q ζ ↔ P ζ) := by
    refine fun {Q hQ} => ⟨fun h ζ hζ => ?_, fun h => PropFam.pull_hom_ext (Φ := DeltaN.cut n) sq ?_
      fun k => ?_⟩
    · have he := congrArg (fun φ => disjunction (PropFam.deltaFst.{u} n)
        (φ.app _ (ComposableArrows.mk₀ (op ⟨Over.mk ζ, hζ⟩)))) h
      exact (disjunction_boxAlg_corolla_iff sq hQ ζ).symm.trans
        (he.to_iff.trans (disjunction_boxAlg_corolla_iff sq hP ζ))
    · exact (Category.assoc _ _ _).trans ((congrArg (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ ·)
        ((PropFam.isDeltaAlg_boxAlg sq hQ).1.trans hM.1.symm)).trans (Category.assoc _ _ _).symm)
    · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective k
      refine (PropFam.pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ (op x.unop.obj)).trans
        (Eq.trans ?_ (PropFam.pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ (op x.unop.obj)).symm)
      exact congrArg (PropFam.pullVertex (Φ := DeltaN.cut n) sq _)
        (funext fun a => propext (h _ (isCellular_cellHom_comp x.unop.property _)))
  let P' : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop := fun ξ =>
    ∃ ζ, DeltaN.BoxLE ζ ξ ∧ DeltaN.IsCellular ζ ∧ P ζ
  have hP' : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P' ξ → P' ξ' := fun ξ ξ' h ⟨ζ, hζ, hc, hv⟩ =>
    ⟨ζ, fun k => ⟨(h k).1.trans (hζ k).1, (hζ k).2.trans (h k).2⟩, hc, hv⟩
  have hPP' : ∀ ζ, DeltaN.IsCellular ζ → (P' ζ ↔ P ζ) := fun ζ hc =>
    ⟨fun ⟨ζ', hζ', _, hv⟩ => hP _ _ hζ' hv, fun hv => ⟨ζ, fun _ => ⟨le_rfl, le_rfl⟩, hc, hv⟩⟩
  have hfree : ∀ Q : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop,
      (∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Q ξ → Q ξ') → (∀ ζ, DeltaN.IsCellular ζ → P ζ → Q ζ) →
        ∀ ξ, P' ξ → Q ξ := fun Q hQ h ξ ⟨ζ, hζ, hc, hv⟩ => hQ _ _ hζ (h ζ hc hv)
  refine ⟨PropFam.boxAlg sq I P' hP', ⟨(isCellularKanExtension_boxAlg_iff_free P' hP').2
    fun Q hQ h => hfree Q hQ fun ζ hc hv => h ζ hc ((hPP' ζ hc).2 hv), hres.2 hPP'⟩, fun M' h => ?_⟩
  obtain ⟨Q, hQ, rfl⟩ := PropFam.exists_eq_boxAlg sq M' h.1.1
  have hQP := hres.1 h.2
  obtain rfl : Q = P' := funext fun ξ => propext
    ⟨(isCellularKanExtension_boxAlg_iff_free Q hQ).1 h.1 P' hP'
      (fun ζ hc hv => (hPP' ζ hc).2 ((hQP ζ hc).1 hv)) ξ,
      hfree Q hQ (fun ζ hc hv => (hQP ζ hc).2 hv) ξ⟩
  rfl

/-- Example: the constant algebra over `Δⁿ_{/I}` at a truth value is the operadic left Kan extension
of its restriction to the cellular objects. -/
theorem isCellularKanExtension_boxAlg_const (P : Prop) :
    IsCellularKanExtension (PropFam.deltaProj.{u} n) I
      (PropFam.boxAlg (PropFam.isPullback_deltaProj n) I (fun _ => P) fun _ _ _ h => h) :=
  (isCellularKanExtension_boxAlg_iff_isComposite _ _).2
    (CompositeAlgebraSanity.isComposite_boxAlg_const P)

/-- Non-example: the algebra of the boxes with a side of length at least two is not, when `I` has
such a box: its value at `I` holds, and its values at the cells of `I` do not. -/
theorem not_isCellularKanExtension_boxAlg_long (hI : ∃ k, 2 ≤ (I k).len) :
    ¬ IsCellularKanExtension (PropFam.deltaProj.{u} n) I
      (PropFam.boxAlg (PropFam.isPullback_deltaProj n) I
        (fun ξ => ∃ k, ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 2 ≤ (ξ k).toOrderHom (1 : Fin 2))
        DeltaN.exists_long_of_boxLE) := fun h =>
  CompositeAlgebraSanity.not_isComposite_boxAlg_long hI
    ((isCellularKanExtension_boxAlg_iff_isComposite _ _).1 h)

/-- Non-example: let the members at an object over `[2]` all say that its image does not contain
`2`. This is a map over the base whose value at each morphism from the corolla is the colimit of its
values at the cellular objects, but its value at `[2]` is not given by the values at the cells: it
is no algebra. -/
theorem not_isCellularKanExtension_shortMap :
    ¬ IsCellularKanExtension (PropFam.deltaProj.{u} 1) DeltaN.two
      (shortMap (PropFam.isPullback_deltaProj 1)) :=
  fun h => not_isDeltaAlg_shortMap _ h.1

end Boxes

section OrderedMonoids

open InfinityCat.MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M] {K : SSet.{u}}

/-- In the monoidal infinity-category of an ordered monoid, whose objects are words, a cone of
active morphisms is a weak operadic colimit exactly when the product of the word at the cone point
is the least upper bound of the products of the others. -/
theorem isWeakDeltaOperadicColimit_words_iff
    (F : cone K ⟶ (activePart (orderedBarProj M) : SSet.{u})) :
    IsWeakDeltaOperadicColimit (orderedBarProj M) F ↔
      IsLUB (Set.range fun k => wordProd (F.app _ ((coneBase K).app _ k)).1)
        (wordProd (F.app _ (coneVertex K)).1) :=
  (hasActiveValues_orderedBarProj M).isEquivalence_coneBase_iff F (Subcomplex.lift_ι _ _)

/-- In an ordered monoid a cone of active morphisms of words is an operadic colimit exactly when the
product of the word at the cone point is the least upper bound of the products of the others and
remains it after multiplication by any element on either side. -/
theorem isDeltaOperadicColimit_words_iff
    (F : cone K ⟶ (activePart (orderedBarProj M) : SSet.{u})) :
    IsDeltaOperadicColimit (orderedBarProj M) F ↔ ∀ x,
      IsLUB (Set.range fun k => wordProd (F.app _ ((coneBase K).app _ k)).1 * x)
        (wordProd (F.app _ (coneVertex K)).1 * x) ∧
      IsLUB (Set.range fun k => x * wordProd (F.app _ ((coneBase K).app _ k)).1)
        (x * wordProd (F.app _ (coneVertex K)).1) := by
  constructor
  · intro h x
    let X : (nerve (OrderedElements (orderedBarFunctor M))) _⦋0⦌ :=
      nerveEquiv.symm ⟨op (DeltaN.corolla 1), fun _ => x⟩
    let G : cone K ⟶ (activePart (orderedBarProj M) : SSet.{u}) :=
      toActivePart (const X) fun _ _ => ⟨rfl, rfl⟩
    have hG : ∀ l, wordProd ((G ≫ (activePart _).ι).app _ l) = x := fun l =>
      (congrArg wordProd (SSet.const_app_vertex X l)).trans
        (segProd_succ (fun _ : Fin 1 => x) 0 Nat.one_pos)
    have hw := fun (H : cone K ⟶ (activePart (orderedBarProj M) : SSet.{u})) hH =>
      (isWeakDeltaOperadicColimit_words_iff H).1
        (h.isWeak_of_isSum (X := X) (innerFibration_nerveMap _) hH)
    obtain ⟨H, hH⟩ := exists_isSum F G
    obtain ⟨H', hH'⟩ := exists_isSum G F
    have key : ∀ l, wordProd (F.app _ l).1 * x = wordProd (H.app _ l).1 := fun l =>
      ((hH.wordProd_eq (Category.id_comp _) (fun _ h => h) l).trans (congrArg (_ * ·) (hG l))).symm
    have key' : ∀ l, x * wordProd (F.app _ l).1 = wordProd (H'.app _ l).1 := fun l =>
      ((hH'.wordProd_eq (Category.id_comp _) (fun _ h => h) l).trans
        (congrArg (· * _) (hG l))).symm
    simp only [key, key']
    exact ⟨hw H (.inl hH), hw H' (.inr hH')⟩
  · intro h
    refine ⟨(isWeakDeltaOperadicColimit_words_iff F).2 (by simpa using (h 1).1),
      fun k D r t F' H X sq hF' hH => ?_⟩
    obtain ⟨i, rfl, ht, hc⟩ := exists_iso_of_isPullback_incl sq
    refine (((hasActiveValues_orderedBarProj M).of_iso i ht).isEquivalence_coneBase_iff H
      (Subcomplex.lift_ι _ _)).2 ?_
    have hX : ∀ l, wordProd (i.hom.app _ ((const X : cone K ⟶ D).app _ l)) =
        wordProd (i.hom.app _ X) := fun l =>
      congrArg (fun x => wordProd (i.hom.app _ x)) (SSet.const_app_vertex X l)
    rcases hH with hH | hH
    · have key : ∀ l, wordProd (i.hom.app _ (H.app _ l).1) =
          wordProd (F.app _ l).1 * wordProd (i.hom.app _ X) := fun l =>
        (hH.wordProd_eq ht hc l).trans (congrArg₂ (· * ·) (hF'.wordProd_eq l) (hX l))
      exact (congrArg₂ (fun f z => IsLUB (Set.range f) z) (funext fun k => key _) (key _)).mpr
        (h _).1
    · have key : ∀ l, wordProd (i.hom.app _ (H.app _ l).1) =
          wordProd (i.hom.app _ X) * wordProd (F.app _ l).1 := fun l =>
        (hH.wordProd_eq ht hc l).trans (congrArg₂ (· * ·) (hX l) (hF'.wordProd_eq l))
      exact (congrArg₂ (fun f z => IsLUB (Set.range f) z) (funext fun k => key _) (key _)).mpr
        (h _).2

/-- Example: concatenation of languages distributes over unions, so a cone of words of languages is
an operadic colimit as soon as its product at the cone point is the union of the others. -/
theorem isDeltaOperadicColimit_languages_iff {α : Type u}
    (F : cone K ⟶ (activePart (orderedBarProj (Language α)) : SSet.{u})) :
    IsDeltaOperadicColimit (orderedBarProj (Language α)) F ↔
      wordProd (F.app _ (coneVertex K)).1 = ⨆ k, wordProd (F.app _ ((coneBase K).app _ k)).1 := by
  rw [isDeltaOperadicColimit_words_iff]
  constructor
  · intro h
    simpa using (h 1).1.iSup_eq.symm
  · intro h x
    rw [h, Language.iSup_mul, Language.mul_iSup]
    exact ⟨isLUB_iSup, isLUB_iSup⟩

local instance : MulLeftMono (Bool →o Bool) := ⟨fun f _ _ h x => f.monotone (h x)⟩

local instance : MulRightMono (Bool →o Bool) := ⟨fun f _ _ h x => h (f x)⟩

/-- Non-example: sums with objects on one side alone do not suffice.  Among the order-preserving
self-maps of `{false < true}` the constant map at `false`, as a cone on the empty diagram, is a weak
operadic colimit, and so are its sums with an object behind it.  But it is no operadic colimit: the
map that is constant at `true`, composed with it, is not the least map. -/
theorem exists_not_isDeltaOperadicColimit_of_isSum {K : SSet.{0}} [IsEmpty (K _⦋0⦌)] :
    ∃ F : cone K ⟶ (activePart (orderedBarProj (Bool →o Bool)) : SSet.{0}),
      IsWeakDeltaOperadicColimit (orderedBarProj _) F ∧
      (∀ X (H : cone K ⟶ (activePart (orderedBarProj (Bool →o Bool)) : SSet.{0})),
        IsSum (orderedBarProj _) (F ≫ (activePart _).ι) (const X) (H ≫ (activePart _).ι) →
          IsWeakDeltaOperadicColimit (orderedBarProj _) H) ∧
      ¬ IsDeltaOperadicColimit (orderedBarProj _) F := by
  obtain ⟨F, -, hF⟩ := exists_cone_wordProd (M := Bool →o Bool) (K := K)
    (φ := fun _ => 1) (m := OrderHom.const Bool false) (fun _ => le_rfl) (fun k => isEmptyElim k)
  refine ⟨F, ?_, fun X H h => ?_, fun h => ?_⟩
  · rw [isWeakDeltaOperadicColimit_words_iff, Set.range_eq_empty, isLUB_empty_iff, hF]
    exact fun f x => Bool.false_le _
  · rw [isWeakDeltaOperadicColimit_words_iff, Set.range_eq_empty, isLUB_empty_iff]
    have := (h.wordProd_eq (Category.id_comp _) (fun _ h => h) (coneVertex K)).trans
      (congrArg (· * _) hF)
    exact fun f x => (congrArg (fun f : Bool →o Bool => f x) this).le.trans (Bool.false_le _)
  · have := ((isDeltaOperadicColimit_words_iff F).1 h (OrderHom.const Bool true)).2
    rw [Set.range_eq_empty, isLUB_empty_iff, hF] at this
    exact absurd (this 1 false) (by decide)

end OrderedMonoids

section Bisets

open FurtherNotions.CompositeChains CompositeAlgebraSanity

/-- In the types with the product an algebra over `Δ_{/I}` is the operadic left Kan extension of its
restriction to the cellular objects exactly when it is composite. -/
theorem isCellularKanExtension_typeProd_iff {I : Fin 1 → SimplexCategory}
    {M : NDelta.over.{1} I ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1)}
    (hM : IsDeltaAlg (NDelta.overProj I) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) M) :
    IsCellularKanExtension (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) I M ↔
      DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) I M :=
  isCellularKanExtension_iff_isComposite (P := TypeProd.index) ⟨_, .of_hasPullback _ _⟩
    TypeProd.isSymmetricMonoidal_proj (fun K _ => TypeProd.isCompatibleWithColimitsOfShape_proj K)
    hM

variable {A B C M N Q : Type} [Monoid A] [Monoid B] [Monoid C]
  [MulAction A M] [MulAction Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [MulAction B N] [MulAction Cᵐᵒᵖ N] [SMulCommClass B Cᵐᵒᵖ N]
  [MulAction A Q] [MulAction Cᵐᵒᵖ Q] [SMulCommClass A Cᵐᵒᵖ Q]

/-- The algebra of a balanced pairing of two bimodules `M` and `N` over a monoid `B` is the operadic
left Kan extension of its restriction to the cellular objects exactly when the pairing makes its
target the balanced product, the quotient of `M × N` by `(m b, n) ∼ (m, b n)`. -/
theorem isCellularKanExtension_bisets_iff (μ : BisetPairing A B C M N Q) :
    IsCellularKanExtension (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two μ.alg ↔
      Function.Bijective μ.lift :=
  (isCellularKanExtension_typeProd_iff μ.isDeltaAlg_alg).trans μ.isComposite_alg_iff

variable (A B C M N) in
/-- Example: two bimodules over a monoid, which need not be commutative, and their balanced product.
-/
theorem isCellularKanExtension_balancedPairing :
    IsCellularKanExtension (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
      (balancedPairing A B C M N).alg :=
  (isCellularKanExtension_typeProd_iff (balancedPairing A B C M N).isDeltaAlg_alg).2
    (isComposite_alg_balancedPairing A B C M N)

/-- Non-examples: a map `f : N → X` of bimodules over `B` and `C` is a balanced pairing of `B` and
`N` with values in `X`.  Its algebra is the operadic left Kan extension of its restriction to the
cellular objects exactly when `f` is bijective, so for the identity of `N`, but not for the diagonal
`N → N × N` if `N` has two different elements. -/
theorem isCellularKanExtension_mapPairing_iff {X : Type} [MulAction B X] [MulAction Cᵐᵒᵖ X]
    [SMulCommClass B Cᵐᵒᵖ X] {f : N → X} (hB : ∀ (b : B) n, f (b • n) = b • f n)
    (hC : ∀ (c : C) n, f (MulOpposite.op c • n) = MulOpposite.op c • f n) :
    IsCellularKanExtension (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
      (mapPairing f hB hC).alg ↔ Function.Bijective f :=
  (isCellularKanExtension_typeProd_iff (mapPairing f hB hC).isDeltaAlg_alg).trans
    (isComposite_mapPairing_iff hB hC)

end Bisets

section NoDirection

variable {B C K : SSet.{u}} [Quasicategory C] (p : C ⟶ NDelta.{u} 0)

/-- In an infinity-category with no tensor products the operadic colimits are the colimits. -/
theorem isDeltaOperadicColimit_iff_isColimitCocone {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : ι₁ ≫ h = const x) {F : cone K ⟶ (activePart p : SSet.{u})}
    (hF : F ≫ (activePart p).ι = coneDesc h x hx) :
    IsDeltaOperadicColimit p F ↔ IsColimitCocone h x :=
  isDeltaOperadicColimit_zero_iff p hx hF

/-- Between infinity-categories with no tensor products a map is the operadic left Kan extension of
its restriction to `A` exactly when its value at each object `b` is the colimit of its values at the
objects of `A` over `b`. -/
theorem isDeltaOperadicLeftKanExtension_iff_isColimitCocone [Quasicategory B]
    (π : B ⟶ NDelta.{u} 0) (A : B.Subcomplex) (F : B ⟶ C) :
    IsDeltaOperadicLeftKanExtension π A p F ↔ ∀ b : B _⦋0⦌,
      IsColimitCocone ((A.preimage (altSliceOver.forget (yonedaEquiv.symm b))).ι ▷ Δ[1] ≫
        altSliceOver.cocone b ≫ F) (F.app _ b) :=
  isDeltaOperadicLeftKanExtension_zero_iff π A p F

/-- With no tensor products every algebra is the operadic left Kan extension of its restriction to
the cellular objects. -/
theorem isCellularKanExtension_of_noDirection (I : Fin 0 → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C) : IsCellularKanExtension p I M :=
  isCellularKanExtension_zero p I M

end NoDirection

end OperadicExtensionSanity

end ComparisonTheorems.CompositeAlgebra
