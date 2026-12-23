import Canon.Bridge.Proofs.InfinityCat.Presheaves.FilteredConditions
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.InfinityCat.FilteredExtension

/-!
# The sphere is a compact spectrum

A filtered colimit of spectrum diagrams of spaces, taken vertex by vertex, is a spectrum diagram,
as terminal objects and pullback squares of spaces pass to filtered colimits.  So `Ω^∞` preserves
filtered colimits, and the image of the point under its left adjoint is compact.

See more: Lurie, *Higher algebra*, Proposition 1.4.3.7; Lurie, *Higher topos theory*,
Proposition 5.3.3.3.

## Main results

* `InfinityFoundations.mem_spectrumDiagrams_of_filtered`
* `InfinityFoundations.preservesFilteredColimits_omegaInfinity`
* `InfinityFoundations.isCardinalCompact_sphere`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open scoped Cardinal

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band)

variable {K : SSet.{w + 1}} [∀ n, Small.{w} (K.obj n)]

/-- **A filtered colimit of spectrum diagrams of spaces is a spectrum diagram.** -/
theorem mem_spectrumDiagrams_of_filtered (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K)
    {h : K ⊗ Δ[1] ⟶ (ihom (nerve Band.{w + 1} ⊗ Δ[1])).obj kanComplexNerve.{w}}
    {G : ((ihom (nerve Band.{w + 1} ⊗ Δ[1])).obj kanComplexNerve.{w}) _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h G)
    (hk : ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈
      (spectrumDiagrams kanComplexNerve.{w}).obj (op ⦋0⦌)) :
    G ∈ (spectrumDiagrams kanComplexNerve.{w}).obj (op ⦋0⦌) := by
  let B := nerve Band.{w + 1} ⊗ Δ[1]
  let S := kanComplexNerve.{w}
  have : Quasicategory S := quasicategory_kanComplexNerve
  have : Quasicategory S.op := JoyalHorn.quasicategory_op
  have : Quasicategory (Δ[1] : SSet.{w + 1}) := ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory B := quasicategory_tensor
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  have hBn : ∀ n, Small.{w} (B.obj n) := fun n => by
    have := small_nerve_band.{w} n
    have : Small.{w} ((Δ[1] : SSet.{w + 1}).obj n) := InfinityCat.small_obj_stdSimplex 1 n
    exact small_of_injective (β := (nerve Band.{w + 1}).obj n × (Δ[1] : SSet.{w + 1}).obj n)
      (f := fun x => (x.1, x.2)) fun x y h =>
        Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : ∀ n, Small.{w} (B.op.obj n) := fun n => by
    have := hBn n
    exact small_map opObjEquiv
  let i₀ : B ≅ B.op.op := eqToIso (LeftExactCone.op_op B).symm
  have : IsIso ((pre i₀.hom).app S) :=
    ⟨(pre i₀.inv).app S, by rw [← NatTrans.comp_app, ← pre_map, i₀.inv_hom_id, pre_id,
        NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← pre_map, i₀.hom_inv_id, pre_id, NatTrans.id_app]⟩
  obtain ⟨e, he⟩ : ∃ e : presheaves.{w} B.op ≅ (ihom B).obj S, e.hom = (pre i₀.hom).app S :=
    ⟨asIso ((pre i₀.hom).app S), rfl⟩
  -- a condition of finite shape passes to the colimit
  have key : ∀ {U : SSet.{w + 1}} [U.Finite] (g : U ⊗ Δ[1] ⟶ B.op) (x : B.op _⦋0⦌),
      ι₁ ≫ g = SSet.const x →
      (∀ k, InfinityCat.IsColimitCocone (g ≫ opFunctor.map (homOfVertex ((ι₀ ≫ h).app _ k)))
        ((opFunctor.map (homOfVertex ((ι₀ ≫ h).app _ k))).app _ x)) →
      InfinityCat.IsColimitCocone (g ≫ opFunctor.map (homOfVertex G))
        ((opFunctor.map (homOfVertex G)).app _ x) := by
    intro U _ g x hx hg
    have hop : ∀ X : (presheaves.{w} B.op) _⦋0⦌, LeftExactCone.opMap (homOfVertex X) =
        opFunctor.map (homOfVertex (e.hom.app _ X)) := fun X => by
      rw [he, homOfVertex_pre_app_vertex, LeftExactCone.opMap, Functor.map_comp,
        show i₀.hom = eqToHom (LeftExactCone.op_op B).symm from rfl, eqToHom_map]
    have hG : e.hom.app _ (e.inv.app _ G) = G :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) G
    have hd : InfinityCat.IsColimitCocone (h ≫ e.inv) (e.inv.app _ G) := (InfinityCat.isColimitCocone_comp_iso_iff e.inv h G).2 hh
    have h' := isColimitCocone_opMap_of_filtered g x hx hK hd fun k => by
      have hv : e.hom.app _ ((ι₀ ≫ h ≫ e.inv).app _ k) = (ι₀ ≫ h).app _ k :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _
      rw [hop, hv]
      exact hg k
    rwa [hop, hG] at h'
  let O : SSet.{w + 1} := ((⊥ : (Δ[0] : SSet.{w + 1}).Subcomplex) : SSet.{w + 1})
  have hO : ∀ n, IsEmpty (O.obj n) := fun n => ⟨fun s => s.2⟩
  have : IsEmpty ((O ⊗ Δ[1]) _⦋0⦌) := ⟨fun s => (hO _).false s.1⟩
  have : IsEmpty (O _⦋0⦌) := hO _
  obtain ⟨g⟩ := InfinityCat.nonempty_hom_of_isEmpty (X := O ⊗ Δ[1]) B.op
  have hterm : ∀ b : B _⦋0⦌,
      (∀ k, IsHomTerminal S ((homOfVertex ((ι₀ ≫ h).app _ k)).app _ b)) →
        IsHomTerminal S ((homOfVertex G).app _ b) := fun b hb =>
    (isColimitCocone_iff_isHomTerminal_of_isEmpty (g ≫ opFunctor.map (homOfVertex G)) _).1
      (key g (opObjEquiv.symm b) (InfinityCat.hom_ext_of_isEmpty_vertex (X := O) _ _) fun k =>
        (isColimitCocone_iff_isHomTerminal_of_isEmpty _ _).2 (hb k))
  have hmem : ∀ F : ((ihom B).obj S) _⦋0⦌,
      F ∈ (spectrumDiagrams S).obj (op ⦋0⦌) ↔
        (∀ p : (nerve Band.{w + 1}) _⦋0⦌,
          IsHomTerminal S ((homOfVertex F).app _ (p, stdSimplex.obj₀Equiv.symm 0))) ∧
        ∀ m, IsHomTerminal S ((bandSquare m ≫ homOfVertex F).app _ (unitSquareVertex 0 1)) ∧
          IsHomTerminal S ((bandSquare m ≫ homOfVertex F).app _ (unitSquareVertex 1 0)) ∧
          IsPullbackSquare ((unitSquareTriangle 0 1).map (bandSquare m ≫ homOfVertex F))
            ((unitSquareTriangle 1 0).map (bandSquare m ≫ homOfVertex F)) :=
    fun F => InfinityCat.vertex_mem_fullSubcomplex_iff F
  refine (hmem G).2 ⟨fun p => hterm _ fun k => ((hmem _).1 (hk k)).1 p, fun m =>
    ⟨hterm ((bandSquare m).app _ (unitSquareVertex 0 1)) fun k => (((hmem _).1 (hk k)).2 m).1,
      hterm ((bandSquare m).app _ (unitSquareVertex 1 0)) fun k => (((hmem _).1 (hk k)).2 m).2.1,
      (isColimitCocone_opSquare_iff (homOfVertex G) m).1 ?_⟩⟩
  rw [Category.assoc]
  have := key (InfinityCat.spanCollapse ≫ InfinityCat.opSquare (bandSquare m))
    ((InfinityCat.opSquare (bandSquare m)).app _ (unitSquareVertex 1 1))
    (InfinityCat.ι₁_spanCollapse_comp _) fun k =>
      (isColimitCocone_opSquare_iff _ m).2 (((hmem _).1 (hk k)).2 m).2.2
  simpa only [Category.assoc] using this

/-- Evaluation of spectrum diagrams of spaces preserves filtered colimits. -/
theorem preservesColimitsOfShape_evalAt_spectrumDiagrams
    (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K) (b : (nerve Band.{w + 1} ⊗ Δ[1]) _⦋0⦌) :
    InfinityCat.PreservesColimitsOfShape K
      ((spectrumDiagrams kanComplexNerve.{w}).ι ≫ evalAt kanComplexNerve.{w} b) := by
  let S := kanComplexNerve.{w}
  have : Quasicategory S := quasicategory_kanComplexNerve
  intro h x hh
  obtain ⟨h', x', h₀, hh', -⟩ := InfinityCat.exists_isColimitCocone_evalAt
    (ι₀ ≫ h ≫ (spectrumDiagrams S).ι) fun k => InfinityCat.hasColimitsOfShape_kanComplexNerve inferInstance _
  have hx' : x' ∈ (spectrumDiagrams S).obj (op ⦋0⦌) :=
    mem_spectrumDiagrams_of_filtered hK hh' fun k => by
      rw [h₀]
      exact ((ι₀ ≫ h).app _ k).2
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  obtain ⟨d, hd, hda⟩ := exists_coconeCylinder_eq
    (p := (ι₀ ≫ h) ≫ (spectrumDiagrams S).ι) h' x' (h₀.trans (Category.assoc _ _ _).symm) hh'.1
  rw [← hc, ← ha] at hh
  rw [← hd, ← hda] at hh'
  have hι : MapsToColimit (spectrumDiagrams S).ι c :=
    InfinityCat.mapsToColimit_fullSubcomplex_ι (C := (ihom (nerve Band.{w + 1} ⊗ Δ[1])).obj S)
      hh'.sset (hda ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hx') hh.sset
  have hev := ((InfinityCat.mapsToColimit_iff_isColimitCocone _ c).1 hι).evalAt
    (fun _ => InfinityCat.hasColimitsOfShape_kanComplexNerve inferInstance _) b
  rw [hc, ha, Category.assoc] at hev
  exact hev

/-- **`Ω^∞` preserves filtered colimits.** -/
theorem preservesFilteredColimits_omegaInfinity :
    InfinityCat.PreservesFilteredColimits.{w} omegaInfinity.{w} := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory infinityCategoryOfSpaces.{w} := quasicategory_kanComplexNerve
  have : Quasicategory spectra.{w} := quasicategory_spectra
  intro K hK p c hKf hc
  obtain ⟨ψ, ⟨hX, -, G, h₁, h₂⟩, -, hψΩ⟩ := exists_isEquivalence_spectra.{w}
  have := hX
  have hG : InfinityCat.IsEquivalence G := ⟨inferInstance, hX, ψ, h₂.symm, h₁.symm⟩
  have hGc := (InfinityCat.preservesSmallColimits_iff G).1 hG.preservesSmallColimits K hK _ _
    (InfinityCat.isColimitCocone_of_sset hc)
  have hF := preservesColimitsOfShape_evalAt_spectrumDiagrams hKf
    ((ι₁ : nerve Band.{w + 1} ⟶ nerve Band.{w + 1} ⊗ Δ[1]).app _
      (staircaseToBand.app _ (staircaseVertex 0))) _ _ hGc
  rw [← hψΩ] at hF
  refine (InfinityCat.mapsToColimit_iff_isColimitCocone _ c).2
    ((InfinityCat.IsColimitCocone.comp_iff_of_areNaturallyEquivalent (g := G ≫ ψ ≫ omegaInfinity.{w})
      ?_ (ι₁_coconeCylinder c)).1 ?_)
  · have := h₂.comp_right omegaInfinity.{w}
    rwa [Category.id_comp, Category.assoc] at this
  · rw [← Category.assoc, NatTrans.comp_app_apply]
    exact hF

/-- **The sphere is a compact spectrum.** -/
theorem isCardinalCompact_sphere {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}}
    (hL : InfinityCat.IsLeftAdjoint L omegaInfinity.{w}) {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) :
    SSet.IsCardinalCompact.{w} κ (L.app (op ⦋0⦌) kanComplexNerve.point.{w}) := by
  have : Quasicategory infinityCategoryOfSpaces.{w} := quasicategory_kanComplexNerve
  have : Quasicategory spectra.{w} := quasicategory_spectra
  obtain ⟨v, -, -, hv⟩ := id hL
  obtain ⟨e, -, he⟩ := hv kanComplexNerve.point.{w}
  exact InfinityCat.isCardinalCompact_of_isUniversalArrow he
    (InfinityCat.isCardinalCompact_point hκ) fun K hK p a hKf ha =>
      preservesFilteredColimits_omegaInfinity K hK p a
        ⟨hKf.1, fun A q h => hKf.2 A q (h.trans_le (Cardinal.lift_le.2 hκ))⟩ ha

end InfinityFoundations
