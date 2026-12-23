import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.NerveCone.JoinToCocone
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.KanExtension.Decompose
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation

/-!
# Colimit cocones in the fibres give colimit cones over a coCartesian fibration

Let `p` be a coCartesian fibration over the nerve of a category.  A cone in the fibre over `s`
that the functors associated to the arrows out of `s` send to colimit cocones is a colimit cone
over `p`: transport of the cone agrees with the associated functor up to natural equivalence
(Lurie, *Higher topos theory*, Proposition 4.3.1.10).  So, when these functors preserve colimits
indexed by `K`, every colimit cocone in the fibre gives one.  Conversely, the functors associated
to the arrows out of `s` send every colimit cone over `p` in the fibre over `s` to colimit
cocones.

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_isColimitCocone_comp`
* `InfinityCat.NerveCone.isColimitOver_fibre_iff`
* `InfinityCat.NerveCone.isColimitOver_of_isColimitCocone_fibre`
* `InfinityCat.NerveCone.exists_isColimitOver_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {K D : Type u} [Category.{0} K] [Category.{0} D]

/-- A natural transformation between constants is the edge of its arrow. -/
theorem lift_leftHomotopy_const {J : Type u} [Category.{0} J] {s t : D} (φ : s ⟶ t) :
    lift (snd (nerve J) Δ[1]) (fst (nerve J) Δ[1]) ≫
        leftHomotopy ((Functor.const J).map φ) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := by
  have e : transformationFunctor ((Functor.const J).map φ) =
      CategoryTheory.Prod.fst (Fin 2) J ⋙ ComposableArrows.mk₁ φ := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, z⟩
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, z⟩ ⟨i', z'⟩ ⟨g, g'⟩
      match i, i' with
      | 0, 0 => exact heq_of_eq (Category.id_comp _)
      | 0, 1 => exact heq_of_eq (Category.comp_id _)
      | 1, 0 => exact absurd (leOfHom g) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      | 1, 1 => exact heq_of_eq (Category.id_comp _)
  ext d ⟨x, e'⟩
  exact congrArg
    (((SimplexCategory.toCat.map (stdSimplex.objEquiv e')).toFunctor.prod' x) ⋙ ·) e

variable {X : SSet.{u}} {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) {s : D}

include hp

/-- **A cone in a fibre is a colimit cone over the fibration** when all associated functors out
of the fibre send it to a colimit cocone. -/
theorem isColimitOver_of_isColimitCocone_comp
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})}
    (himage : ∀ {t : D} (φ : s ⟶ t)
      {G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)},
      IsAssociatedFunctor p (nerve.edgeMk φ) G →
        IsColimitCocone ((cylinder K ≫ F) ≫ G) (G.app _ (F.app _ (rightVertex K 0 0)))) :
    IsColimitOver p (F ≫ (fibre p _).ι) := by
  have := hp.1
  refine isColimitOver_of_fibre (s := s) hp
    ((Category.assoc _ _ _).trans
      ((congrArg (F ≫ ·) (fibre_ι_comp p _)).trans (comp_const _ _)))
    fun t φ H hH h₀ hHp F₁ hF₁ ↦ ?_
  have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨G, h, hh, hh₀, hh₁⟩ := hp.exists_isAssociatedFunctor (nerve.edgeMk φ)
  have hG : IsAssociatedFunctor p (nerve.edgeMk φ) G := ⟨h, hh, hh₀, hh₁⟩
  let H' : nerve (Join K (Fin 1)) ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ H
  have hH' : IsCoCartesianTransformation p (nerve.edgeMk φ).edge H' := by
    refine ⟨(Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hHp).trans (lift_leftHomotopy_const φ)), fun k ↦ ?_⟩
    have e : lift (const k) (𝟙 Δ[1]) ≫ H' = lift (𝟙 Δ[1]) (const k) ≫ H := by
      change lift (const k) (𝟙 Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ H = _
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    rw [e]
    exact hH k
  have hFh : IsCoCartesianTransformation p (nerve.edgeMk φ).edge (F ▷ Δ[1] ≫ h) := by
    refine ⟨by rw [Category.assoc, hh.1, whiskerRight_snd_assoc], fun k ↦ ?_⟩
    have e : lift (const k) (𝟙 Δ[1]) ≫ F ▷ Δ[1] ≫ h = lift (const (F.app _ k)) (𝟙 Δ[1]) ≫ h := by
      rw [lift_whiskerRight_assoc, const_comp]
    rw [e]
    exact hh.2 _
  have hne : AreNaturallyEquivalent F₁ (F ≫ G) := by
    refine hp.areNaturallyEquivalent_transport (nerve.edgeMk φ) hH' hFh ?_ ?_ ?_
    · refine Eq.trans (Eq.trans rfl h₀) ?_
      rw [ι₀_comp_assoc, hh₀]
    · exact Eq.trans rfl hF₁.symm
    · rw [ι₁_comp_assoc, hh₁, Category.assoc]
  obtain ⟨L, hL⟩ := areNaturallyEquivalent_iff.1 hne
  refine isColimitOver_of_isColimitCocone Limits.terminalIsTerminal _
    (isColimitCocone_iff_isColimitCylinder.2 ?_)
  refine (IsColimitCylinder.comp_iff_of_equivalent (k := cylinder K) (z := rightVertex K 0 0)
    ι₁_cylinder (AreEquivalentMaps.of_homotopy L hL)).2 ?_
  refine isColimitCocone_iff_isColimitCylinder.1 ?_
  simpa using himage φ hG

omit hp in
/-- Associated functors send the cocone of a colimit cone over an inner fibration that lies in a
fibre to colimit cocones. -/
theorem isColimitCocone_comp_of_isColimitOver [InnerFibration p]
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})}
    (hF : IsColimitOver p (F ≫ (fibre p _).ι)) {t : D} {φ : s ⟶ t}
    {G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)}
    (hG : IsAssociatedFunctor p (nerve.edgeMk φ) G) :
    IsColimitCocone (cylinder K ≫ F ≫ G) ((F ≫ G).app _ (rightVertex K 0 0)) := by
  have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨h, hh, hh₀, hh₁⟩ := hG
  have h₁ := IsColimitOver.comp_transformation h hh.2
    (Eq.mpr (congrArg (fun ψ ↦ IsColimitOver p (F ≫ ψ)) hh₀) hF)
  rw [hh₁, ← Category.assoc] at h₁
  exact isColimitCocone_of_isColimitOver Limits.terminalIsTerminal _
    (isColimitOver_of_comp_ι h₁ Limits.terminalIsTerminal (Limits.terminal.from _))

/-- **A cone in a fibre is a colimit cone over the fibration exactly when all associated functors
send its cocone to colimit cocones.** -/
theorem isColimitOver_fibre_iff
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})} :
    IsColimitOver p (F ≫ (fibre p _).ι) ↔
      ∀ {t : D} (φ : s ⟶ t)
        (G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)),
        IsAssociatedFunctor p (nerve.edgeMk φ) G →
          IsColimitCocone (cylinder K ≫ F ≫ G) ((F ≫ G).app _ (rightVertex K 0 0)) := by
  have := hp.1
  refine ⟨fun hF _ _ _ hG ↦ isColimitCocone_comp_of_isColimitOver hF hG, fun hF ↦ ?_⟩
  exact isColimitOver_of_isColimitCocone_comp hp fun φ G hG ↦ by simpa using hF φ G hG

variable (hpres : ∀ {t : D} (φ : s ⟶ t)
    {G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)},
    IsAssociatedFunctor p (nerve.edgeMk φ) G → PreservesColimitsOfShape (nerve K) G)

include hpres

/-- **A cone in a fibre whose cocone is a colimit cocone is a colimit cone over the fibration**
when the associated functors out of the fibre preserve colimits of its shape. -/
theorem isColimitOver_of_isColimitCocone_fibre
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})}
    (hF : IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0))) :
    IsColimitOver p (F ≫ (fibre p _).ι) :=
  isColimitOver_of_isColimitCocone_comp hp fun φ _ hG ↦ hpres φ hG _ _ hF

/-- **Colimit cones exist in a fibre** when it has colimits of their shape. -/
theorem exists_isColimitOver_fibre
    (hcol : HasColimitsOfShape (nerve K) (fibre p (nerveEquiv.symm s) : SSet.{u}))
    (d : nerve K ⟶ X) (hd : d ≫ p = SSet.const (nerveEquiv.symm s)) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, F ≫ p = SSet.const (nerveEquiv.symm s) ∧
      nerveMap (Join.inclLeft K (Fin 1)) ≫ F = d ∧ IsColimitOver p F := by
  have := hp.1
  have : Quasicategory (fibre p (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨h, x, h₀, hh⟩ := hcol (Subcomplex.lift d (range_le_fibre p _ _ hd))
  obtain ⟨F, hFd, hFx, hFc⟩ := exists_cone h x hh.1
  refine ⟨F ≫ (fibre p _).ι, (Category.assoc _ _ _).trans
    ((congrArg (F ≫ ·) (fibre_ι_comp p _)).trans (comp_const _ _)), ?_,
    isColimitOver_of_isColimitCocone_fibre hp hpres ?_⟩
  · rw [← Category.assoc, hFd, h₀, Subcomplex.lift_ι]
  · rw [hFx]
    simpa using hFc (𝟙 _) (by simpa using hh)

end InfinityCat.NerveCone
