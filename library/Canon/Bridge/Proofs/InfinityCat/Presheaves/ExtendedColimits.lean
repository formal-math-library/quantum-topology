import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CollageUnit
import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.LeftExtension
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.DensityExtension
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Colimits read off from a map extended to the collage

Let `K` be a map out of the collage of a fully faithful `f : C ⟶ D` that is given by colimit
cocones at the vertices of `D`, and let `F` be its restriction to `D`.  As the unit is invertible
`K` is equivalent to the composite of the projection with `F`, so `F` carries the tautological
cocone on every slice `C ×_D D_{/y}` to a colimit cocone.  Over `C` the slice and the arrows from
the values of `f` to `y` are right fibrations, fibrewise both the mapping space to `y`; so `F` also
carries the tautological cocone on these arrows to a colimit cocone.  This is the form in which
pointwise left extensions preserve colimits.

See more: Lurie, *Higher topos theory*, Proposition 4.3.3.7 and Lemma 5.1.5.5.

## Main results

* `InfinityCat.KanExtensions.areNaturallyEquivalent_proj_comp`
* `InfinityCat.KanExtensions.exists_isCofinal_commaToArrows`
* `InfinityCat.KanExtensions.isColimitCylinder_cyl_comp_inclBase`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase toSlice)

universe u

noncomputable section

namespace InfinityCat

open SSet.arrowsInto (src tgt cyl ofCyl ι₀_cyl ι₁_cyl ofCyl_src ofCyl_tgt ofCyl_cyl)

variable {C P : SSet.{u}} {j : C ⟶ P}

/-- The arrows from one value of `j` are the arrows out of that vertex into the diagram. -/
theorem exists_isPullback_vertexFibre_src {T : SSet.{u}} (t : T ⟶ P) (c : C _⦋0⦌) :
    ∃ g : (vertexFibre (src j t) (SSet.const c) : SSet.{u}) ⟶
        altSlice (SSet.const (j.app _ c) : (Δ[0] : SSet.{u}) ⟶ P),
      altSlice.family g = (vertexFibre (src j t) (SSet.const c)).ι ▷ Δ[1] ≫ cyl j t ∧
      IsPullback g ((vertexFibre (src j t) (SSet.const c)).ι ≫ tgt j t)
        (altSlice.forget _) t := by
  let F := vertexFibre (src j t) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
  have hF : F.ι ≫ src j t = SSet.const c :=
    (SSet.isPullback_vertexFibre (src j t) (SSet.const c)).w.trans (SSet.comp_const _ _)
  obtain ⟨g, hg⟩ := altSlice.exists_family_eq (s := j.app _ c) (F.ι ▷ Δ[1] ≫ cyl j t)
    (by rw [ι₀_comp_assoc, ι₀_cyl, reassoc_of% hF, SSet.const_comp])
  have hg₁ : g ≫ altSlice.forget _ = (F.ι ≫ tgt j t) ≫ t := by
    rw [← altSlice.ι₁_family, hg, ι₁_comp_assoc, ι₁_cyl, Category.assoc]
  refine ⟨g, hg, IsPullback.mk' hg₁ (fun Z φ φ' h₁ h₂ ↦ ?_) fun Z a b h ↦ ?_⟩
  · rw [← cancel_mono F.ι]
    refine SSet.arrowsInto.hom_ext ?_ (by simpa only [Category.assoc] using h₂) ?_
    · rw [Category.assoc, Category.assoc, hF, SSet.comp_const, SSet.comp_const]
    · have := congrArg altSlice.family h₁
      rw [altSlice.family_comp, altSlice.family_comp, hg,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc] at this
      exact this
  · let z := ofCyl (j := j) (t := t) (SSet.const c) b (altSlice.family a)
      (by rw [altSlice.ι₀_family, SSet.const_comp])
      (by rw [altSlice.ι₁_family, h])
    have hz : toPt_o Z ≫ SSet.const c = z ≫ src j t := by rw [ofCyl_src, SSet.comp_const]
    obtain ⟨l, hl⟩ : ∃ l : Z ⟶ (F : SSet.{u}), l ≫ F.ι = z :=
      ⟨Subcomplex.lift z (by
        rintro m - ⟨x, rfl⟩
        exact ⟨(toPt_o Z).app m x, ConcreteCategory.congr_hom (NatTrans.congr_app hz m) x⟩),
        Subcomplex.lift_ι _ _⟩
    refine ⟨l, altSlice.family_injective ?_, ?_⟩
    · rw [altSlice.family_comp, hg, ← comp_whiskerRight_assoc, hl, ofCyl_cyl]
    · rw [reassoc_of% hl, ofCyl_tgt]

end InfinityCat

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} [Quasicategory E] {f : C ⟶ D}

omit [Quasicategory E] in
/-- A map out of the collage with invertible unit is equivalent to the projection followed by its
restriction to the base. -/
theorem areNaturallyEquivalent_proj_comp (K : mapCollage f ⟶ E)
    (hK : IsInvertibleTransformation (inclSource f ▷ Δ[1] ≫ toBase f ≫ K)) :
    AreNaturallyEquivalent K (proj f ≫ inclBase f ≫ K) := by
  refine ⟨toBase f ≫ K, by rw [← Category.assoc, SSet.mapCollage.ι₀_toBase, Category.id_comp],
    by rw [← Category.assoc, SSet.mapCollage.ι₁_toBase, Category.assoc], fun z ↦ ?_⟩
  have e : ∀ {A : SSet.{u}} (i : A ⟶ mapCollage f) (a : A _⦋0⦌),
      lift (SSet.const (X := (Δ[1] : SSet.{u})) (i.app _ a)) (𝟙 Δ[1]) ≫ toBase f ≫ K =
        lift (SSet.const a) (𝟙 Δ[1]) ≫ i ▷ Δ[1] ≫ toBase f ≫ K := fun i a ↦ by
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  by_cases hz : IsSource f z
  · have hz' : ∀ i, stdSimplex.asOrderHom z.time i = 0 :=
      fun i ↦ by rw [Subsingleton.elim (α := Fin 1) i 0]; exact hz
    rw [← SSet.mapCollage.inclSource_source f z hz', e]
    exact hK _
  · have hz' : (inclBase f).app _ z.base = z := by
      refine (SSet.mapCollage.Simplex.eq_of rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
        fun _ _ h _ ↦ (SSet.mapCollage.false_of_time_one h).elim)
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact (Fin.eq_one_of_ne_zero _ hz).symm
    rw [← hz', e, reassoc_of% SSet.mapCollage.inclBase_toBase,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    exact isInvertibleEdge_of_edge_eq (f := SSet.Edge.id _)
      ((SSet.Edge.id_edge _).trans (SSet.yonedaEquiv_const_one _).symm) (isInvertibleEdge_id _)

variable [Quasicategory C] [Quasicategory D]

/-- The restriction to the base of a map extended to the collage of a fully faithful map carries
the tautological cocone on every slice to a colimit cocone. -/
theorem isColimitCylinder_commaCone_comp (hf : IsFullyFaithful f) (K : mapCollage f ⟶ E)
    (hK : ∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) (d : D _⦋0⦌) :
    SSet.IsColimitCylinder (commaCone f d ≫ inclBase f ≫ K) ((inclBase f ≫ K).app _ d) := by
  have hn := areNaturallyEquivalent_proj_comp K (isInvertibleTransformation_toBase hf K hK)
  have hx : ι₁ ≫ sliceCylinder (IsSource f) ((inclBase f).app _ d) =
      SSet.const ((inclBase f).app _ d) := ι₁_sliceCylinder _ _
  have h := isColimitCocone_iff_isColimitCylinder.1
    ((isColimitCocone_comp_iff_of_areNaturallyEquivalent hn hx).1
      (isColimitCocone_iff_isColimitCylinder.2 (hK d)))
  exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (toSlice f d) h

omit [Quasicategory E] in
/-- The slice over a vertex maps cofinally to the arrows from the values of `f` into it, carrying
the tautological cone to the tautological cylinder. -/
theorem exists_isCofinal_commaToArrows (f : C ⟶ D) (y : D _⦋0⦌) :
    ∃ v : comma f y ⟶ (arrowsInto f (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) : SSet.{u}),
      v ≫ arrowsInto.src f _ = commaProj f y ∧
        v ▷ Δ[1] ≫ arrowsInto.cyl f _ = commaCone f y ∧ SSet.IsCofinal v := by
  let t : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  let a : comma f y ⟶ overVertex y := (baseChange.complex f (overVertex.forget y)).ι ≫ fst _ _
  have hA : IsPullback (commaProj f y) a f (overVertex.forget y) := baseChange.isPullback f _
  have h₁ : ι₁ ≫ commaCone f y = SSet.const y := by
    rw [commaCone, ι₁_comp_assoc, (overVertex.toConst y).h₁, SSet.comp_const]
  let v : comma f y ⟶ (arrowsInto f t : SSet.{u}) :=
    arrowsInto.ofCyl (commaProj f y) (stdSimplex.isTerminalObj₀.from _) (commaCone f y)
      (by rw [commaCone, ι₀_comp_assoc, (overVertex.toConst y).h₀]; exact hA.w.symm)
      (by rw [h₁, SSet.comp_const])
  have hv : v ≫ arrowsInto.src f t = commaProj f y := arrowsInto.ofCyl_src _ _ _ _ _
  have hvc : v ▷ Δ[1] ≫ arrowsInto.cyl f t = commaCone f y := arrowsInto.ofCyl_cyl _ _ _ _ _
  have hfib : ∀ s : (Δ[0] : SSet.{u}) ⟶ C, Canon.IsWeakEquivalence
      (baseChange.map (coconeSpace_o.apex s) (π := v ≫ arrowsInto.src f t) v rfl) := fun s ↦ by
    have hright : IsRightFibration_o (commaProj f y) := (Export.isRightFibration_iff_o _).1
      (Export.isRightFibration_of_isPullback hA.flip (altSliceOver.isRightFibration_overVertex y))
    refine isWeakEquivalence_baseChange_map_of_vertexFibreMap v hv s ?_
      (arrowsInto.isWeakEquivalence_fibreInclusion s)
      (coconeSpace_o.isWeakEquivalence_fibreInclusion s hright)
    obtain ⟨c, rfl⟩ : ∃ c, s = SSet.const c :=
      ⟨SSet.yonedaEquiv s, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    -- both fibres are the mapping space
    let F := vertexFibre (commaProj f y) (SSet.const c)
    have hR : IsPullback (F.ι ≫ a) (toPt_o _) (overVertex.forget y) (SSet.const (f.app _ c)) := by
      have h := ((SSet.isPullback_vertexFibre (commaProj f y) (SSet.const c)).flip.paste_vert hA).flip
      rwa [SSet.const_comp] at h
    obtain ⟨θR, hθR, hθRf⟩ := exists_slimFibre_mapSpace hR
    obtain ⟨g, hg, hgP⟩ := exists_isPullback_vertexFibre_src (j := f) t c
    have hgP' : IsPullback g (toPt_o _) (altSlice.forget _)
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) :=
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ arrowsInto.tgt f t) (toPt_o _) ▸ hgP
    obtain ⟨θ, hθ, hθf⟩ := altSliceUnder.exists_isIso_fibre hgP' (altSlice.family g)
      (altSlice.ι₀_family g) (altSlice.family_injective (altSliceUnder.family_mk _ _))
    have e : θR = vertexFibreMap v hv (SSet.const c) ≫ θ := by
      apply MapSpace.family_injective
      have hι : vertexFibreMap v hv (SSet.const c) ≫ (vertexFibre (arrowsInto.src f t) _).ι =
          F.ι ≫ v := Subcomplex.lift_ι _ _
      rw [MapSpace.family_comp, hθf, hg, hθRf, ← comp_whiskerRight_assoc, hι]
      refine (comp_whiskerRight_assoc _ _ _ _).trans (Eq.trans ?_
        (comp_whiskerRight_assoc _ _ _ _).symm)
      exact congrArg (F.ι ▷ Δ[1] ≫ ·) hvc.symm
    have hw := (HigherCat.Bridge.isWeakEquivalence_iff _).2 hθR
    rw [e] at hw
    exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso θ)).1 hw
  obtain ⟨Z, i, q, l, hi, hl, hiq, hlq⟩ := exists_finalFactorisation_over
    (arrowsInto.isRightFibration_src t) v hfib
  exact ⟨v, hv, hvc, isCofinal_of_factorisation hi hl hlq hiq⟩

/-- The restriction to the base of a map extended to the collage of a fully faithful map carries
the tautological cocone on the arrows into every vertex to a colimit cocone. -/
theorem isColimitCylinder_cyl_comp_inclBase (hf : IsFullyFaithful f) (K : mapCollage f ⟶ E)
    (hK : ∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) (y : D _⦋0⦌) :
    SSet.IsColimitCylinder
      (arrowsInto.cyl f (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ≫ inclBase f ≫ K)
      ((inclBase f ≫ K).app _ y) := by
  obtain ⟨v, -, hvc, hv⟩ := exists_isCofinal_commaToArrows f y
  refine (hv.isColimitCylinder_precomp_iff ?_).1
    (by rw [reassoc_of% hvc]; exact isColimitCylinder_commaCone_comp hf K hK y)
  rw [← Category.assoc, arrowsInto.ι₁_cyl, SSet.comp_const, SSet.const_comp]

end InfinityCat.KanExtensions
