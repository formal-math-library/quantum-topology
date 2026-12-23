import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Monoidal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitHigher

/-!
# Good relative tensor products along trivial fibrations

For a trivial fibration `ψ : D' ⟶ D` and `r : D ⟶ N(Δᵒᵖ)`, the map `ψ ≫ r` has good relative
tensor products exactly when `r` has. Algebras, bar diagrams, cocones and tensor functors lift;
tensor functors are pushed down up to natural equivalence.

## Main results

* `InfinityCat.hasGoodRelativeTensorProducts_comp_iff_of_rlp`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {K A X Y : SSet.{u}}

/-- Natural equivalence of maps into a quasicategory is transitive. -/
theorem AreNaturallyEquivalent.trans_of_quasicategory [Quasicategory X] {f g l : A ⟶ X}
    (h : AreNaturallyEquivalent f g) (h' : AreNaturallyEquivalent g l) :
    AreNaturallyEquivalent f l := by
  rw [areNaturallyEquivalent_iff] at h h' ⊢
  exact h.elim fun _ hH => h'.elim fun _ hK => hH.exists_comp hK

/-- Natural equivalence of maps into a quasicategory is symmetric. -/
theorem AreNaturallyEquivalent.symm_of_quasicategory [Quasicategory X] {f g : A ⟶ X}
    (h : AreNaturallyEquivalent f g) : AreNaturallyEquivalent g f := by
  rw [areNaturallyEquivalent_iff] at h ⊢
  exact h.elim fun _ hH => hH.exists_reverse

/-- Naturally equivalent maps carry a cocone to colimit cocones at the same time. -/
theorem isColimitCocone_comp_iff_of_areNaturallyEquivalent [Quasicategory Y] {g g' : X ⟶ Y}
    (hg : AreNaturallyEquivalent g g') {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₁ ≫ h = const x) :
    IsColimitCocone (h ≫ g) (g.app _ x) ↔ IsColimitCocone (h ≫ g') (g'.app _ x) := by
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1 hg
  have e := fun f : X ⟶ Y => isColimitCylinder_comp_iff (Homotopy.ofCylinder h rfl hx) f
  rw [isColimitCocone_iff_isColimitCylinder, isColimitCocone_iff_isColimitCylinder]
  exact (e g).trans ((isColimitCocone_map_iff_of_homotopy H hH _).trans (e g').symm)

variable {D D' : SSet.{u}} {ψ : D' ⟶ D}
  (hψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ) {r : D ⟶ NDelta.{u} 1}
include hψ

/-- A cocone under the image of a diagram lifts along the trivial fibration of fibres. -/
theorem exists_lift_cocone (s : (NDelta.{u} 1) _⦋0⦌) {d' : K ⟶ (fibre (ψ ≫ r) s : SSet.{u})}
    {h : K ⊗ Δ[1] ⟶ (fibre r s : SSet.{u})} {x : (fibre r s : SSet.{u}) _⦋0⦌}
    (h₀ : ι₀ ≫ h = d' ≫ fibreComp ψ r s) (h₁ : ι₁ ≫ h = const x) :
    ∃ (h' : K ⊗ Δ[1] ⟶ (fibre (ψ ≫ r) s : SSet.{u})) (x' : (fibre (ψ ≫ r) s : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h' = d' ∧ ι₁ ≫ h' = const x' ∧ h' ≫ fibreComp ψ r s = h ∧
        (fibreComp ψ r s).app _ x' = x := by
  obtain ⟨x', hx'⟩ := exists_app_eq_of_rlp (rlp_fibreComp hψ r s) x
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp (rlp_fibreComp hψ r s) (f := d') (g := const x')
    (Homotopy.ofCylinder h h₀ h₁) rfl (by rw [const_comp, hx'])
  exact ⟨H.h, x', H.h₀, H.h₁, hH, hx'⟩

/-- Goodness of relative tensor products passes up along a trivial fibration. -/
theorem HasGoodRelativeTensorProducts.comp_of_rlp (hr : HasGoodRelativeTensorProducts r) :
    HasGoodRelativeTensorProducts (ψ ≫ r) := by
  obtain ⟨hm, hgood⟩ := hr
  have hm' := (isDeltaMonoidal_comp_iff_of_rlp hψ r).2 hm
  have := hm.isCoCartesianFibration.1
  have := hm'.isCoCartesianFibration.1
  refine ⟨hm', fun A' d' G' hA hG h₀ h₁ => ?_⟩
  let c := fibreComp ψ r (NDelta.corolla 1)
  have hc := rlp_fibreComp hψ r (NDelta.corolla 1)
  obtain ⟨hex, hpres⟩ := hgood (A' ≫ ψ) (d' ≫ c) (G' ≫ ψ)
    ((isDeltaAlg_comp_iff_of_rlp hψ r _ A').1 hA)
    ((isActivePushforward_comp_iff_of_rlp hψ r G').1 hG)
    (by rw [← Category.assoc, h₀, Category.assoc])
    (by rw [← Category.assoc, h₁, Category.assoc, Category.assoc]; rfl)
  refine ⟨?_, ?_⟩
  · obtain ⟨h, x, e₀, hh⟩ := hex
    obtain ⟨h', x', e₀', e₁', hh', hx'⟩ := exists_lift_cocone hψ _ e₀ hh.1
    refine ⟨h', x', e₀', (isColimitCocone_comp_iff_of_trivialFibration (F := c)
      hc e₁').1 ?_⟩
    rw [hh', hx']
    exact hh
  · intro h' x' y' T' e₀ hh' hT
    have hdown : IsColimitCocone (h' ≫ c) (c.app _ x') :=
      (isColimitCocone_comp_iff_of_trivialFibration (F := c)
        hc hh'.1).2 hh'
    obtain ⟨s, hs⟩ := exists_hom_of_rlp hc (𝟙 _)
    obtain ⟨r₂, hr₂⟩ := exists_hom_of_rlp
      (rlp_fibreComp hψ r (NDelta.pt DeltaN.two)) (𝟙 _)
    have hcs : AreNaturallyEquivalent (c ≫ s) (𝟙 _) :=
      areNaturallyEquivalent_of_comp_rlp hc (by
        rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
        exact areNaturallyEquivalent_refl c)
    have h2 : AreNaturallyEquivalent (fibreComp ψ r (NDelta.pt DeltaN.two) ≫ r₂) (𝟙 _) :=
      areNaturallyEquivalent_of_comp_rlp (rlp_fibreComp hψ r _) (by
        rw [Category.assoc, hr₂, Category.comp_id, Category.id_comp]
        exact areNaturallyEquivalent_refl _)
    -- the pushed tensor functor
    have key : ∀ (P Q : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r)
        (P' Q' : (deltaUnderlying 1 (ψ ≫ r) : SSet.{u}) ⟶ deltaUnderlying 1 (ψ ≫ r)),
        s ≫ P' ≫ c = P → s ≫ Q' ≫ c = Q → IsBinaryTensor (ψ ≫ r) P' Q' T' →
        ∃ T, IsBinaryTensor r P Q T ∧ AreNaturallyEquivalent (c ≫ T) (T' ≫ c) := by
      rintro P Q P' Q' hP hQ ⟨F', T₀, L', hF, hT₀, rfl, hA, hB⟩
      let L := s ≫ L' ≫ fibreComp ψ r (NDelta.pt DeltaN.two)
      have comm : ∀ (E : (fibre (ψ ≫ r) (NDelta.pt DeltaN.two) : SSet.{u}) ⟶
          deltaUnderlying 1 (ψ ≫ r)),
          AreNaturallyEquivalent (L ≫ r₂ ≫ E ≫ c) (s ≫ L' ≫ E ≫ c) := fun E => by
        have := ((h2.comp_right (E ≫ c)).comp_left L').comp_left s
        simpa [L] using this
      refine ⟨L ≫ r₂ ≫ T₀ ≫ c, ⟨fun i => r₂ ≫ F' i ≫ c, r₂ ≫ T₀ ≫ c, L,
        fun i => (hF i).push hψ hr₂, hT₀.push hψ hr₂, rfl, ?_, ?_⟩, ?_⟩
      · refine (comm (F' 0)).trans_of_quasicategory ?_
        have := (hA.comp_right c).comp_left s
        rw [hP] at this
        simpa using this
      · refine (comm (F' 1)).trans_of_quasicategory ?_
        have := (hB.comp_right c).comp_left s
        rw [hQ] at this
        simpa using this
      · refine ((comm T₀).comp_left c).trans_of_quasicategory ?_
        simpa using hcs.comp_right ((L' ≫ T₀) ≫ c)
    have hy : s ≫ const y' ≫ c = const (c.app _ y') := by rw [const_comp, comp_const]
    have hid : s ≫ 𝟙 _ ≫ c = 𝟙 _ := by rw [Category.id_comp, hs]
    obtain ⟨T, hT₁, hT₂⟩ : ∃ T, (IsBinaryTensor r (𝟙 _) (const (c.app _ y')) T ∨
        IsBinaryTensor r (const (c.app _ y')) (𝟙 _) T) ∧
          AreNaturallyEquivalent (c ≫ T) (T' ≫ c) := by
      rcases hT with hT | hT
      · obtain ⟨T, a, b⟩ := key _ _ _ _ hid hy hT
        exact ⟨T, Or.inl a, b⟩
      · obtain ⟨T, a, b⟩ := key _ _ _ _ hy hid hT
        exact ⟨T, Or.inr a, b⟩
    have := hpres (h' ≫ c) (c.app _ x') (c.app _ y') T (by rw [← Category.assoc, e₀]) hdown hT₁
    refine (isColimitCocone_comp_iff_of_trivialFibration (F := c) hc
      (ι₁_comp_comp_eq_const T' hh'.1)).1 ?_
    rw [Category.assoc] at this ⊢
    exact (isColimitCocone_comp_iff_of_areNaturallyEquivalent hT₂ hh'.1).1 this

/-- Goodness of relative tensor products passes down along a trivial fibration. -/
theorem HasGoodRelativeTensorProducts.of_comp_rlp
    (hr : HasGoodRelativeTensorProducts (ψ ≫ r)) : HasGoodRelativeTensorProducts r := by
  obtain ⟨hm', hgood⟩ := hr
  have hm := (isDeltaMonoidal_comp_iff_of_rlp hψ r).1 hm'
  have := hm.isCoCartesianFibration.1
  have := hm'.isCoCartesianFibration.1
  refine ⟨hm, fun A d G hA hG h₀ h₁ => ?_⟩
  let c := fibreComp ψ r (NDelta.corolla 1)
  have hc := rlp_fibreComp hψ r (NDelta.corolla 1)
  obtain ⟨A', rfl⟩ := exists_hom_of_rlp hψ A
  have : Mono (ι₀ : NDelta.{u} 1 ⟶ NDelta.{u} 1 ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨G', hG₀, hGψ⟩ := exists_lift_of_rlp_mono hψ ι₀ (NDelta.bar ≫ A') G
    (by rw [Category.assoc, h₀])
  have hG₁ : (ι₁ ≫ G') ≫ ψ = d ≫ (deltaUnderlying 1 r).ι := by rw [Category.assoc, hGψ, h₁]
  let d' : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (ψ ≫ r) : SSet.{u}) :=
    Subcomplex.lift (ι₁ ≫ G') (range_le_fibre _ _ _ (by
      rw [← Category.assoc, hG₁, Category.assoc, fibre_ι_comp, comp_const]))
  have hd : d' ≫ c = d := (cancel_mono (deltaUnderlying 1 r).ι).1
    ((Category.assoc _ _ _).trans ((Category.assoc d' _ ψ).symm.trans
      ((congrArg (· ≫ ψ) (Subcomplex.lift_ι _ _)).trans hG₁)))
  obtain ⟨hex, hpres⟩ := hgood A' d' G' ((isDeltaAlg_comp_iff_of_rlp hψ r _ A').2 hA)
    ((isActivePushforward_comp_iff_of_rlp hψ r G').2 (by rwa [hGψ])) hG₀
    (Subcomplex.lift_ι _ _).symm
  refine ⟨?_, ?_⟩
  · obtain ⟨h', x', e₀, hh'⟩ := hex
    exact ⟨h' ≫ c, c.app _ x', by rw [← Category.assoc, e₀, hd],
      (isColimitCocone_comp_iff_of_trivialFibration (F := c)
        hc hh'.1).2 hh'⟩
  · intro h x y T e₀ hh hT
    obtain ⟨h', x', e₀', e₁', rfl, rfl⟩ :=
      exists_lift_cocone hψ _ (e₀.trans hd.symm) hh.1
    obtain ⟨y', rfl⟩ := exists_app_eq_of_rlp hc y
    have hh' : IsColimitCocone h' x' :=
      (isColimitCocone_comp_iff_of_trivialFibration (F := c)
        hc e₁').1 hh
    obtain ⟨r₂, hr₂⟩ := exists_hom_of_rlp
      (rlp_fibreComp hψ r (NDelta.pt DeltaN.two)) (𝟙 _)
    -- the lifted tensor functor
    have key : ∀ (P Q : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r)
        (P' Q' : (deltaUnderlying 1 (ψ ≫ r) : SSet.{u}) ⟶ deltaUnderlying 1 (ψ ≫ r)),
        P' ≫ c = c ≫ P → Q' ≫ c = c ≫ Q → IsBinaryTensor r P Q T →
        ∃ T', IsBinaryTensor (ψ ≫ r) P' Q' T' ∧ T' ≫ c = c ≫ T := by
      rintro P Q P' Q' hP hQ ⟨F, T₀, L, hF, hT₀, rfl, hA, hB⟩
      choose F' hF' hw using fun i => (hF i).exists_lift_of_rlp hψ
      obtain ⟨T₀', hT₀', hw₀⟩ := hT₀.exists_lift_of_rlp hψ
      let L' := c ≫ L ≫ r₂
      have comm : ∀ {E : (fibre r (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 r}
          {E' : (fibre (ψ ≫ r) (NDelta.pt DeltaN.two) : SSet.{u}) ⟶
            deltaUnderlying 1 (ψ ≫ r)},
          E' ≫ c = fibreComp ψ r (NDelta.pt DeltaN.two) ≫ E →
            (L' ≫ E') ≫ c = c ≫ L ≫ E := fun he => by
        rw [Category.assoc, he]
        simp [L', reassoc_of% hr₂]
      refine ⟨L' ≫ T₀', ⟨F', T₀', L', hF', hT₀', rfl, ?_, ?_⟩, comm hw₀⟩
      · refine areNaturallyEquivalent_of_comp_rlp hc ?_
        rw [comm (hw 0), hP]
        exact hA.comp_left c
      · refine areNaturallyEquivalent_of_comp_rlp hc ?_
        rw [comm (hw 1), hQ]
        exact hB.comp_left c
    have hy : const y' ≫ c = c ≫ const (c.app _ y') := by rw [const_comp, comp_const]
    have hid : 𝟙 _ ≫ c = c ≫ 𝟙 _ := by rw [Category.id_comp, Category.comp_id]
    obtain ⟨T', hT₁, hT₂⟩ : ∃ T', (IsBinaryTensor (ψ ≫ r) (𝟙 _) (const y') T' ∨
        IsBinaryTensor (ψ ≫ r) (const y') (𝟙 _) T') ∧ T' ≫ c = c ≫ T := by
      rcases hT with hT | hT
      · obtain ⟨T', a, b⟩ := key _ _ _ _ hid hy hT
        exact ⟨T', Or.inl a, b⟩
      · obtain ⟨T', a, b⟩ := key _ _ _ _ hy hid hT
        exact ⟨T', Or.inr a, b⟩
    have := (isColimitCocone_comp_iff_of_trivialFibration (F := c)
      hc (ι₁_comp_comp_eq_const T' e₁')).2
        (hpres h' x' y' T' e₀' hh' hT₁)
    rw [Category.assoc, hT₂] at this
    rw [Category.assoc]
    have e : c.app _ (T'.app _ x') = T.app _ (c.app _ x') :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hT₂ _) x'
    rwa [e] at this

/-- Goodness of relative tensor products is invariant under trivial fibrations over the base. -/
theorem hasGoodRelativeTensorProducts_comp_iff_of_rlp :
    HasGoodRelativeTensorProducts (ψ ≫ r) ↔ HasGoodRelativeTensorProducts r :=
  ⟨fun h => h.of_comp_rlp hψ, fun h => h.comp_of_rlp hψ⟩

end InfinityCat
