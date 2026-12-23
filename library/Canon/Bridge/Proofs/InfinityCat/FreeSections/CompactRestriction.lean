import Canon.Bridge.Proofs.InfinityCat.FreeSections.CompactSection
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianSectionsColimit
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FullInclusionFullyFaithful
import Canon.Lemmas.InfinityCat.Limits.ZeroSections
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Tower
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Compact coCartesian sections through a restriction to semisimplices

Let `q` be a family of stable presentable infinity-categories over `S` and `j` a diagram in `S`
indexed by a category that the semisimplices fill up, along which restriction of coCartesian
sections is fully faithful.  A coCartesian section with compact values at the semisimplices is
compact when the maps from its values to those of every other are the cochains of cartesian
modules over one admissible nerve.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `InfinityCat.FreeSections.exists_restriction_sectionsIn_along`: restriction along a map.
* `InfinityCat.FreeSections.exists_restriction_sectionsIn`
* `InfinityCat.FreeSections.isCardinalCompact_of_restriction`
-/

universe w w' u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityFoundations

noncomputable section

namespace InfinityCat.FreeSections

variable {B : Type u} [Category.{0} B] {S Z : SSet.{u}} {q : Z ⟶ S}
  (hq : IsCoCartesianFibration q) (j : nerve B ⟶ S)

include hq in
/-- **The coCartesian sections along a diagram form a full part of all sections of the pulled back
family**, with the same values. -/
theorem exists_isFullInclusion_sectionsIn [Quasicategory S] {g : nerve B ⊗ Δ[0] ⟶ S}
    (hg : g = fst _ _ ≫ j) :
    ∃ u : (coCartesianSections q g : SSet.{u}) ⟶ sectionsIn (pullback.snd q j) Set.univ,
      IsFullInclusion u ∧
      (∀ b, u ≫ value (pullback.snd q j) Set.univ b ≫
          (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)).hom ≫
            (fibre q (j.app _ (nerveEquiv.symm b))).ι =
        coCartesianSectionsEval q g (nerveEquiv.symm b)) ∧
      (∀ (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) (e : (nerve B) _⦋1⦌),
        IsCoCartesianEdge (pullback.snd q j)
          (((homVertexEquiv _ (pullback q j)).symm (u.app _ x).1).app _ e)) ∧
      ∀ x : (coCartesianSections q g : SSet.{u}) _⦋0⦌,
        (homVertexEquiv _ (pullback q j)).symm (u.app _ x).1 ≫ pullback.fst q j =
          (homVertexEquiv (nerve B) Z).symm x.1.1 := by
  have sq := IsPullback.of_hasPullback q j
  let p := pullback.snd q j
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hp.1
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq
    (fst (nerve B) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
  have hg' : (fst (nerve B) (Δ[0] : SSet.{u}) ≫ 𝟙 _) ≫ j = g := by
    rw [Category.comp_id, hg]
  revert ψ
  rw [hg']
  intro ψ hψ hψι
  let P : Set (((ihom (nerve B)).obj (pullback q j)) _⦋0⦌) :=
    {s | ∀ e, IsCoCartesianEdge p (((homVertexEquiv _ (pullback q j)).symm s).app _ e)}
  let φ := fullSectionsIsoCoCartesianSections p (𝟙 (nerve B))
  let incl : (fullSections p (𝟙 (nerve B)) P : SSet.{u}) ⟶ sectionsIn p Set.univ :=
    Subcomplex.homOfLE (inf_le_inf_left _ (fun _ _ _ _ => trivial))
  let i₁ : (coCartesianSections q g : SSet.{u}) ≅ fullSections p (𝟙 (nerve B)) P :=
    (@asIso _ _ _ _ ψ hψ).symm ≪≫ φ.symm
  have hu : IsFullInclusion (i₁.hom ≫ incl) :=
    { mono := inferInstance
      exists_lift := fun {T} f hf => by
        refine ⟨Subcomplex.lift (f ≫ (sectionsIn p Set.univ).ι)
          (le_inf ?_ (range_le_fullSubcomplex _ ?_)) ≫ i₁.inv, ?_⟩
        · rintro n _ ⟨t, rfl⟩
          exact (f.app n t).2.1
        · intro t
          obtain ⟨s, hs⟩ := hf t
          change (f.app _ t).1 ∈ P
          rw [← hs]
          exact (vertex_mem_fullSubcomplex_iff _).1 (i₁.hom.app _ s).2.2
        · rw [Category.assoc, Iso.inv_hom_id_assoc, ← cancel_mono (sectionsIn p Set.univ).ι,
            Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι] }
  refine ⟨i₁.hom ≫ incl, hu, ?_⟩
  have hφ : φ.inv ≫ incl ≫ (sectionsIn p Set.univ).ι =
      (coCartesianSections p _).ι ≫ fst _ _ := by
    rw [Subcomplex.homOfLE_ι]
    ext d a
    rfl
  have hv : (i₁.hom ≫ incl) ≫ (sectionsIn p Set.univ).ι ≫
      (ihom (nerve B)).map (pullback.fst q j) = (coCartesianSections q g).ι ≫ fst _ _ := by
    have h₁ : @CategoryTheory.inv _ _ _ _ ψ hψ ≫
        (coCartesianSections p _).ι ≫ (ihom (nerve B)).map (pullback.fst q j) ▷ Δ[0] =
          (coCartesianSections q g).ι := by
      rw [← hψι, IsIso.inv_hom_id_assoc]
    simp only [i₁, Category.assoc, Iso.trans_hom, Iso.symm_hom, asIso_inv]
    rw [reassoc_of% hφ, show fst _ (Δ[0] : SSet.{u}) ≫ (ihom (nerve B)).map (pullback.fst q j) =
      (ihom (nerve B)).map (pullback.fst q j) ▷ Δ[0] ≫ fst _ _ from (whiskerRight_fst _ _).symm,
      reassoc_of% h₁]
  refine ⟨fun b => ?_, fun x e => ?_, fun x => ?_⟩
  · refine (congrArg ((i₁.hom ≫ incl) ≫ value p Set.univ b ≫ ·)
      (fibreIsoOfIsPullback_hom_ι sq _)).trans ?_
    refine (congrArg ((i₁.hom ≫ incl) ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst q j) (value_ι p Set.univ b)).trans
        (Category.assoc _ _ _)))).trans ?_
    have h : (i₁.hom ≫ incl) ≫ (sectionsIn p Set.univ).ι ≫
        SSet.evalAt (pullback q j) (nerveEquiv.symm b) ≫ pullback.fst q j =
      ((i₁.hom ≫ incl) ≫ (sectionsIn p Set.univ).ι ≫ (ihom (nerve B)).map (pullback.fst q j)) ≫
        SSet.evalAt Z (nerveEquiv.symm b) := by
      ext d a
      rfl
    refine h.trans ?_
    rw [hv]
    exact (comp_evalAt _ _).trans rfl
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
    have h := congrArg
      (fun φ => ((homVertexEquiv (nerve B) Z).symm (φ.app (op ⦋0⦌) x)).app _ e) hv
    exact Set.mem_of_eq_of_mem (s := {a | IsCoCartesianEdge q a}) h
      ((vertex_mem_fullSubcomplex_iff _).1 x.2.2 e)
  · exact ((homVertexEquiv_symm_map_app (pullback.fst q j) _).symm.trans
      (congrArg (fun φ => (homVertexEquiv (nerve B) Z).symm (φ.app (op ⦋0⦌) x)) hv))

include hq in
/-- The coCartesian sections along a diagram `c` restrict to sections of the family pulled back
along `c` composed with a map from a nerve, keeping the values; this restriction is followed by
the inclusion of a full part. -/
theorem exists_restriction_sectionsIn_along [Quasicategory S] {L : SSet.{u}} (a : nerve B ⟶ L)
    (c : L ⟶ S) (hj : a ≫ c = j) :
    ∃ (u : (coCartesianSections q (a ▷ Δ[0] ≫ fst L Δ[0] ≫ c) : SSet.{u}) ⟶
        sectionsIn (pullback.snd q j) Set.univ)
      (v : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) ⟶
        sectionsIn (pullback.snd q j) Set.univ),
      IsFullInclusion u ∧ coCartesianSectionsRestrict q (fst L Δ[0] ≫ c) a ≫ u = v ∧
      (∀ b, v ≫ value (pullback.snd q j) Set.univ b ≫
          (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)).hom ≫
            (fibre q (j.app _ (nerveEquiv.symm b))).ι =
        coCartesianSectionsEval q (fst L Δ[0] ≫ c) (a.app _ (nerveEquiv.symm b))) ∧
      (∀ (x : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) _⦋0⦌) (e : (nerve B) _⦋1⦌),
        IsCoCartesianEdge (pullback.snd q j)
          (((homVertexEquiv _ (pullback q j)).symm (v.app _ x).1).app _ e)) ∧
      ∀ x : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) _⦋0⦌,
        (homVertexEquiv _ (pullback q j)).symm (v.app _ x).1 ≫ pullback.fst q j =
          a ≫ (homVertexEquiv L Z).symm x.1.1 := by
  obtain ⟨u, hu, hval, hedge, hsec⟩ := exists_isFullInclusion_sectionsIn hq j
    (g := a ▷ Δ[0] ≫ fst L Δ[0] ≫ c) (by rw [whiskerRight_fst_assoc, hj])
  refine ⟨u, _, hu, rfl, fun b => ?_, fun x e => hedge _ e, fun x => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hval b)).trans
      (coCartesianSectionsRestrict_comp_eval q (fst L Δ[0] ≫ c) a _))
  · exact (hsec _).trans (homVertexEquiv_symm_pre_app a x.1.1)

include hq in
/-- A fully faithful restriction of coCartesian sections gives a fully faithful map into all
sections of the pulled back family, keeping the values. -/
theorem exists_restriction_sectionsIn [Quasicategory S]
    [Quasicategory (coCartesianSections q (fst S Δ[0]) : SSet.{u})]
    [Quasicategory (coCartesianSections q (j ▷ Δ[0] ≫ fst S Δ[0]) : SSet.{u})]
    [Quasicategory (sectionsIn (pullback.snd q j) Set.univ : SSet.{u})]
    (hres : SSet.Quasicategory.IsFullyFaithful
      (coCartesianSectionsRestrict q (fst S Δ[0]) j)) :
    ∃ v : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) ⟶
        sectionsIn (pullback.snd q j) Set.univ,
      SSet.Quasicategory.IsFullyFaithful v ∧
      (∀ b, v ≫ value (pullback.snd q j) Set.univ b ≫
          (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)).hom ≫
            (fibre q (j.app _ (nerveEquiv.symm b))).ι =
        coCartesianSectionsEval q (fst S Δ[0]) (j.app _ (nerveEquiv.symm b))) ∧
      (∀ (x : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) _⦋0⦌) (e : (nerve B) _⦋1⦌),
        IsCoCartesianEdge (pullback.snd q j)
          (((homVertexEquiv _ (pullback q j)).symm (v.app _ x).1).app _ e)) ∧
      ∀ x : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) _⦋0⦌,
        (homVertexEquiv _ (pullback q j)).symm (v.app _ x).1 ≫ pullback.fst q j =
          j ≫ (homVertexEquiv S Z).symm x.1.1 := by
  obtain ⟨u, hu, hval, hedge, hsec⟩ := exists_isFullInclusion_sectionsIn hq j
    (g := j ▷ Δ[0] ≫ fst S Δ[0]) (whiskerRight_fst _ _)
  refine ⟨_, isFullyFaithful_comp_fullInclusion hres hu, fun b => ?_, fun x e => hedge _ e,
    fun x => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hval b)).trans
      (coCartesianSectionsRestrict_comp_eval q (fst S Δ[0]) j _))
  · exact (hsec _).trans (homVertexEquiv_symm_pre_app j x.1.1)

open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.SupportConditions (IsAdmissible NerveModule)

variable (hfib : ∀ s, ∃ _ : (fibre q s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre q s : SSet.{u}))
  (hF : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre q s : SSet.{u}) ⟶ fibre q t),
    IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{w} T)

omit [Category.{0} B] in
/-- The fibres of a pulled back family are stable when those of the family are. -/
theorem isStableCategory_fibre_pullback {X : SSet.{u}} (j : X ⟶ S)
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u})) (s : X _⦋0⦌) :
    IsStableCategory (fibre (pullback.snd q j) s : SSet.{u}) :=
  isStableCategory_of_iso (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) s).symm (hst _)

omit [Category.{0} B] in
include hq hfib in
/-- The fibres of a pulled back family are presentable when those of the family are. -/
theorem exists_isPresentable_fibre_pullback {X : SSet.{u}} (j : X ⟶ S) (s : X _⦋0⦌) :
    ∃ _ : (fibre (pullback.snd q j) s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre (pullback.snd q j) s : SSet.{u}) := by
  have := hq.1
  have := (hq.of_isPullback (IsPullback.of_hasPullback q j)).1
  have := quasicategory_fibre q (j.app _ s)
  have := quasicategory_fibre (pullback.snd q j) s
  have hI := isEquivalence_of_isIso_map
    (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) s).hom
  obtain ⟨_, hs⟩ := hfib (j.app _ s)
  exact ⟨inferInstance, hI.isPresentable_iff.2 hs⟩

omit [Category.{0} B] in
include hq hfib hF in
/-- The transports of a pulled back family preserve small colimits when those of the family do. -/
theorem preservesSmallColimits_transport_pullback [Quasicategory S] {X : SSet.{u}} (j : X ⟶ S)
    (s t : X _⦋0⦌) (f : Edge s t)
    (T : (fibre (pullback.snd q j) s : SSet.{u}) ⟶ fibre (pullback.snd q j) t)
    (hT : IsAssociatedFunctor (pullback.snd q j) f T) :
    SSet.PreservesSmallColimits.{w} T := by
  have sq := IsPullback.of_hasPullback q j
  have := hq.1
  have hp : IsCoCartesianFibration (pullback.snd q j) := hq.of_isPullback sq
  have := hp.1
  have := quasicategory_fibre q
  have := quasicategory_fibre (pullback.snd q j)
  obtain ⟨G, hG⟩ := hq.exists_isAssociatedFunctor (f.map j)
  have hG' := IsAssociatedFunctor.of_isPullback sq f hG
  refine preservesSmallColimits_of_areNaturallyEquivalent (fun K hK => ?_) ?_
    (hT.areNaturallyEquivalent hp rfl hG').symm
  · obtain ⟨_, hs⟩ := exists_isPresentable_fibre_pullback hq hfib j t
    exact hs.hasColimitsOfShape hK
  · rw [preservesSmallColimits_iff]
    exact fun L hL => ((preservesSmallColimits_iff _).1 (hF _ _ _ G hG) L hL).iso_comp_iso
      (fibreIsoOfIsPullback sq s) (fibreIsoOfIsPullback sq t).symm

omit [Category.{0} B] in
include hq hfib hF in
/-- **A functor with the values of an evaluation of coCartesian sections preserves small
colimits**, when the fibres are presentable and the transports preserve them. -/
theorem preservesSmallColimits_of_coCartesianSectionsEval [Quasicategory S] {K : SSet.{u}}
    {M : K ⟶ S} {g : K ⊗ Δ[0] ⟶ S} (hg : g = fst _ _ ≫ M)
    [Quasicategory (coCartesianSections q g : SSet.{u})] (k : K _⦋0⦌) {s : S _⦋0⦌}
    (hs : M.app _ k = s) (f : (coCartesianSections q g : SSet.{u}) ⟶ (fibre q s : SSet.{u}))
    (hf : f ≫ (fibre q s).ι = coCartesianSectionsEval q g k) :
    SSet.PreservesSmallColimits.{w} f := by
  subst hs
  have := hq.1
  have := quasicategory_fibre q (M.app _ k)
  rw [preservesSmallColimits_iff]
  intro L hL
  let ev : ∀ k, (coCartesianSections q g : SSet.{u}) ⟶ (fibre q (M.app _ k) : SSet.{u}) :=
    fun k => Subcomplex.lift (coCartesianSectionsEval q g k) (range_le_fibre _ _ _ (by
      rw [coCartesianSectionsEval_comp, hg, lift_fst_assoc, const_comp]))
  have hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}) := fun s => by
    obtain ⟨_, hs⟩ := hfib s
    exact hs.hasColimitsOfShape hL
  have hev : PreservesColimitsOfShape L (ev k) := fun h y hh =>
    (isColimitCocone_coCartesianSections_iff hq hg hcol (fun f => by
      obtain ⟨T, hT⟩ := hq.exists_isAssociatedFunctor f
      exact ⟨T, hT, (preservesSmallColimits_iff _).1 (hF _ _ f T hT) L hL⟩) ev
      (fun k => Subcomplex.lift_ι _ _) hh.1).1 hh _
  rwa [show f = ev k from (cancel_mono (fibre q _).ι).1 (by rw [Subcomplex.lift_ι, hf])]

include hq hfib hF in
/-- The values of the restriction to sections of the pulled back family preserve small colimits. -/
theorem preservesSmallColimits_value_of_eval [Quasicategory S] {K : SSet.{u}} {M : K ⟶ S}
    {g : K ⊗ Δ[0] ⟶ S} (hg : g = fst _ _ ≫ M)
    [Quasicategory (coCartesianSections q g : SSet.{u})]
    [InnerFibration (pullback.snd q j)] (b : B) (k : K _⦋0⦌)
    (hk : M.app _ k = j.app (op ⦋0⦌) (nerveEquiv.symm b))
    {v : (coCartesianSections q g : SSet.{u}) ⟶ sectionsIn (pullback.snd q j) Set.univ}
    (hval : v ≫ value (pullback.snd q j) Set.univ b ≫
        (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)).hom ≫
          (fibre q (j.app _ (nerveEquiv.symm b))).ι = coCartesianSectionsEval q g k) :
    SSet.PreservesSmallColimits.{w} (v ≫ value (pullback.snd q j) Set.univ b) := by
  have := hq.1
  have := quasicategory_fibre q
  have := quasicategory_fibre (pullback.snd q j) (nerveEquiv.symm b)
  let I := fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)
  let f := (v ≫ value (pullback.snd q j) Set.univ b) ≫ I.hom
  have hf := preservesSmallColimits_of_coCartesianSectionsEval hq hfib hF hg k hk f
    (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans hval)
  rw [preservesSmallColimits_iff] at hf ⊢
  intro L hL
  refine (congrArg (PreservesColimitsOfShape L) ?_).mp
    ((hf L hL).iso_comp_iso (Iso.refl _) I.symm)
  exact (Category.id_comp _).trans ((Iso.eq_comp_inv I).2 rfl).symm

include hq hfib hF in
/-- **Compact coCartesian sections**: compact values at the semisimplices and cartesian maps between
the values make a coCartesian section compact. -/
theorem isCardinalCompact_of_restriction [UnivLE.{w, u}] [Quasicategory S]
    [Quasicategory (coCartesianSections q (fst S Δ[0]) : SSet.{u})]
    [InnerFibration (pullback.snd q j)]
    [Quasicategory (sectionsIn (pullback.snd q j) Set.univ : SSet.{u})]
    [∀ b, Preadditive ((truncation 2).obj
      (fibre (pullback.snd q j) (nerveEquiv.symm b) : SSet.{u})).HomotopyCategory]
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hC : IsStableCategory (coCartesianSections q (fst S Δ[0]) : SSet.{u}))
    (Δ' : SemiSimplexCategory ⥤ B) [Δ'.Full] [Δ'.Faithful] (hΔ : ∀ b, ∃ n : ℕ, Δ'.obj ⦋n⦌ₛ = b)
    (hfin : ∀ (n : ℕ) d, Finite (Δ'.obj ⦋n⦌ₛ ⟶ d))
    {v : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) ⟶
      sectionsIn (pullback.snd q j) Set.univ}
    (hv : SSet.Quasicategory.IsFullyFaithful v)
    (hval : ∀ b, v ≫ value (pullback.snd q j) Set.univ b ≫
        (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)).hom ≫
          (fibre q (j.app _ (nerveEquiv.symm b))).ι =
      coCartesianSectionsEval q (fst S Δ[0]) (j.app _ (nerveEquiv.symm b)))
    {x : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) _⦋0⦌}
    (hx : ∀ e : (nerve B) _⦋1⦌, IsCoCartesianEdge (pullback.snd q j)
      (((homVertexEquiv _ (pullback q j)).symm (v.app _ x).1).app _ e))
    (hxc : ∀ (n : ℕ) (a : (fibre q (j.app _ (nerveEquiv.symm (Δ'.obj ⦋n⦌ₛ))) : SSet.{u}) _⦋0⦌),
      a.1 = (coCartesianSectionsEval q (fst S Δ[0])
        (j.app _ (nerveEquiv.symm (Δ'.obj ⦋n⦌ₛ)))).app _ x →
        SSet.IsCardinalCompact.{w} Cardinal.aleph0 a)
    {U : FintypeCat.{0} ⥤ CommRingCat.{w'}} {m : ℕ} (hU : IsAdmissible U m)
    (hM : ∀ y : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) _⦋0⦌,
      ∃ M : NerveModule U, NerveModule.IsCartesian M ∧
        ∃ e : ∀ n : ℕ, ((NerveModule.cochains U).obj M).X n ≃+
            ((mapHo (value (pullback.snd q j) Set.univ (Δ'.obj ⦋n⦌ₛ))).obj
                (HomotopyCategory.mk (v.app _ x)) ⟶
              (mapHo (value (pullback.snd q j) Set.univ (Δ'.obj ⦋n⦌ₛ))).obj
                (HomotopyCategory.mk (v.app _ y))),
          ∀ n z, e (n + 1) (((NerveModule.cochains U).obj M).d n (n + 1) z) =
            ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
              (valueArrows (pullback.snd q j) Set.univ).transportMap (isFibreModel_fibreι _)
                (fun θ => isStronglyCocartesian_valueArrows _ Set.univ
                  (fun {_ _} θ => hx (nerve.edgeMk θ).edge) θ)
                (Δ'.map (SemiSimplexCategory.semiFace i)) _ (e n z)) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := by
  have sq := IsPullback.of_hasPullback q j
  have hp : IsCoCartesianFibration (pullback.snd q j) := hq.of_isPullback sq
  have := hq.1
  have := quasicategory_fibre q
  have := quasicategory_fibre (pullback.snd q j)
  have := fun b : B => quasicategory_fibre (pullback.snd q j) (nerveEquiv.symm b)
  -- the pulled back family
  let I := fun s => fibreIsoOfIsPullback sq s
  have hI : ∀ s, IsEquivalence (I s).hom := fun s => isEquivalence_of_isIso_map _
  have hfib' := exists_isPresentable_fibre_pullback hq hfib j
  have hst' := isStableCategory_fibre_pullback j hst
  have hFq : ∀ {s t : S _⦋0⦌} (f : Edge s t) (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)),
      ∃ T, IsAssociatedFunctor q f T ∧ PreservesColimitsOfShape L T := fun f L hL => by
    obtain ⟨T, hT⟩ := hq.exists_isAssociatedFunctor f
    exact ⟨T, hT, (preservesSmallColimits_iff _).1 (hF _ _ f T hT) L hL⟩
  have hF' := preservesSmallColimits_transport_pullback hq hfib hF j
  -- the values
  have hvc : ∀ b, SSet.PreservesSmallColimits.{w}
      (v ≫ value (pullback.snd q j) Set.univ b) := fun b =>
    preservesSmallColimits_value_of_eval hq j hfib hF (M := 𝟙 S) (Category.comp_id _).symm b _
      rfl (hval b)
  refine isCardinalCompact_of_cartesianTransport hp hfib' hF' v hvc hst' Δ' hΔ hfin hC ?_ hv
    (fun {_ _} θ => hx (nerve.edgeMk θ).edge) (fun n => ?_) hU hM
  · refine InfinityCat.hasColimitsOfShape_coCartesianSections hq (Category.comp_id _).symm
      (fun s => ?_) fun f => hFq f _ fun n => ?_
    · obtain ⟨_, hs⟩ := hfib s
      exact hs.hasColimitsOfShape fun n => by
        have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
        exact Countable.toSmall _
    · have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
      exact Countable.toSmall _
  · refine ((hI _).isCardinalCompact_iff _ _).1 (hxc n _ ?_)
    exact congrArg (fun φ : (coCartesianSections q (fst S Δ[0]) : SSet.{u}) ⟶ Z => φ.app _ x)
      (hval (Δ'.obj ⦋n⦌ₛ))

end InfinityCat.FreeSections
