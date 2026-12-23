/-
Cofinality of the targets of arrows of a slice.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.FamilyCofinal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.LandingCollapse

/-!
# Cofinality of the targets of arrows of a slice

Let a growing family of arrows cover a slice and, over every image, the arrows of the slice with
sources in a part `H` of a fibre and images in a class.  Let the parts of `H` landing in the
arrows be weakly contractible.  Then the targets of these arrows of the slice are cofinal in it.

## Main results

* `SSet.coneSlice.isCofinal_arrowsTarget`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve Limits
open CartesianMonoidalCategory (fst snd)

universe w v u

noncomputable section

namespace SSet

/-- Arrows with values in a part have values there at a vertex. -/
theorem preimage_range_ihom_map_le {P S : SSet.{u}} (A : ((ihom P).obj S).Subcomplex)
    (L : S.Subcomplex) (v : P _⦋0⦌) :
    (Subcomplex.range ((ihom P).map L.ι)).preimage A.ι ≤
      L.preimage (A.ι ≫ Canon.evalVertex v S) := by
  rintro m σ ⟨τ, hτ⟩
  show (Canon.evalVertex v S).app m σ.1 ∈ L.obj m
  refine Set.mem_of_eq_of_mem ?_ ((Canon.evalVertex v (L : SSet.{u})).app m τ).2
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Canon.ihom_map_evalVertex L.ι v) m) τ)
  exact congrArg ((Canon.evalVertex v S).app m) hτ.symm

namespace coneSlice

open overVertex (fullSlice)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {T : SSet.{max w v}} {G : T _⦋0⦌ → Arrow (point y)}
  {Q : (SimplicialNerve C) _⦋0⦌ → Prop} (hG : IsGrowing G)
  (hQ : ∀ t z, point z = (G t).obj → Q z)
  (H : (fullSlice y Q : SSet.{max w v}).Subcomplex)
  (B : ((ihom (Δ[1] : SSet.{max w v})).obj
    ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})).Subcomplex)

/-- The arrows of the slice with source in `H`, over `B`. -/
abbrev sourceArrows : ((ihom (Δ[1] : SSet.{max w v})).obj
    (fullSlice y Q : SSet.{max w v})).Subcomplex :=
  arrowsPart (toPart (fullSlice y Q) le_rfl) (intervalVertex 0) H B

variable (G) in
/-- Those landing in the arrows of the family. -/
abbrev sourceArrowsFamily (t : T _⦋0⦌) : (sourceArrows H B : SSet.{max w v}).Subcomplex :=
  (Subcomplex.range ((ihom (Δ[1] : SSet.{max w v})).map (landingFamily G Q t).ι)).preimage
    (sourceArrows H B).ι

variable (G) in
/-- The arrows landing in one arrow, over the projection of that part. -/
abbrev landingArrows (t : T _⦋0⦌) : ((ihom (Δ[1] : SSet.{max w v})).obj
    (landingFamily G Q t : SSet.{max w v})).Subcomplex :=
  arrowsPart ((landingFamily G Q t).ι ≫ toPart (fullSlice y Q) le_rfl) (intervalVertex 0)
    (H.preimage (landingFamily G Q t).ι) B

variable (G) in
/-- The inclusion of the arrows landing in one arrow. -/
def landingArrowsMap (t : T _⦋0⦌) : (landingArrows G H B t : SSet.{max w v}) ⟶
    (sourceArrowsFamily G H B t : SSet.{max w v}) :=
  Subcomplex.lift (Subcomplex.lift ((landingArrows G H B t).ι ≫
      (ihom (Δ[1] : SSet.{max w v})).map (landingFamily G Q t).ι) (by
    rintro m - ⟨σ, rfl⟩
    refine ⟨?_, ?_⟩
    · show _ ∈ H.obj m
      refine Set.mem_of_eq_of_mem ?_ (show _ ∈ H.obj m from σ.2.1)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.ihom_map_evalVertex
        (landingFamily G Q t).ι (intervalVertex 0)) m) σ.1
    · show _ ∈ B.obj m
      refine Set.mem_of_eq_of_mem ?_ (show _ ∈ B.obj m from σ.2.2)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((ihom (Δ[1] : SSet.{max w v})).map_comp (landingFamily G Q t).ι
          (toPart (fullSlice y Q) le_rfl)) m) σ.1).symm)) (by
    rintro m - ⟨σ, rfl⟩
    exact ⟨σ.1, rfl⟩)

theorem isIso_landingArrowsMap (t : T _⦋0⦌) : IsIso (landingArrowsMap G H B t) := by
  have : Mono ((ihom (Δ[1] : SSet.{max w v})).map (landingFamily G Q t).ι) := inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun σ σ' h ↦ ?_, fun σ ↦ ?_⟩
  · refine Subtype.ext ?_
    have hm := (NatTrans.mono_iff_mono_app _).1 this m
    exact (mono_iff_injective _).1 hm (congrArg (fun z ↦ z.1.1) h)
  · obtain ⟨τ, hτ⟩ := σ.2
    refine ⟨⟨τ, ?_, ?_⟩, Subtype.ext (Subtype.ext hτ)⟩
    · show _ ∈ H.obj m
      refine Set.mem_of_eq_of_mem ?_ (show _ ∈ H.obj m from σ.1.2.1)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.ihom_map_evalVertex
        (landingFamily G Q t).ι (intervalVertex 0)) m) τ).symm.trans ?_
      exact congrArg ((Canon.evalVertex (intervalVertex 0) _).app m) hτ
    · show _ ∈ B.obj m
      refine Set.mem_of_eq_of_mem ?_ (show _ ∈ B.obj m from σ.1.2.2)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((ihom (Δ[1] : SSet.{max w v})).map_comp (landingFamily G Q t).ι
          (toPart (fullSlice y Q) le_rfl)) m) τ).trans ?_
      exact congrArg (((ihom _).map (toPart (fullSlice y Q) le_rfl)).app m) hτ

include hG in
theorem sourceArrowsFamily_mono (e : T _⦋1⦌) :
    sourceArrowsFamily G H B (T.δ 1 e) ≤ sourceArrowsFamily G H B (T.δ 0 e) := by
  rintro m σ ⟨τ, hτ⟩
  refine ⟨((ihom (Δ[1] : SSet.{max w v})).map
    (Subcomplex.homOfLE (landingFamily_mono hG e))).app m τ, Eq.trans ?_ hτ⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (((ihom (Δ[1] : SSet.{max w v})).map_comp _ _).symm.trans
      (congrArg (ihom (Δ[1] : SSet.{max w v})).map
        (Subcomplex.homOfLE_ι (landingFamily_mono hG e)))) m) τ

/-- The target of an arrow of the slice. -/
abbrev arrowsTarget : (sourceArrows H B : SSet.{max w v}) ⟶
    (fullSlice y Q : SSet.{max w v}) :=
  (sourceArrows H B).ι ≫ Canon.evalVertex (intervalVertex 1) _

theorem sourceArrowsFamily_le (t : T _⦋0⦌) :
    sourceArrowsFamily G H B t ≤ (landingFamily G Q t).preimage (arrowsTarget H B) :=
  preimage_range_ihom_map_le (sourceArrows H B) (landingFamily G Q t) (intervalVertex 1)

theorem landingArrowsMap_fibreMap (t : T _⦋0⦌) :
    landingArrowsMap G H B t ≫ mappingSimplex.fibreMap (sourceArrowsFamily_le H B) t =
      (landingArrows G H B t).ι ≫ Canon.evalVertex (intervalVertex 1) _ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.ihom_map_evalVertex
    (landingFamily G Q t).ι (intervalVertex 1)) m) σ.1

/-- The targets of the arrows with source in `H` over `B` are cofinal in the slice when a family
of arrows covers both. -/
theorem isCofinal_arrowsTarget
    [Quasicategory (SimplicialNerve C)] (x : T _⦋0⦌ → (SimplicialNerve C) _⦋0⦌)
    (hx : ∀ t, point (x t) = (G t).obj)
    (W : ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v}) _⦋0⦌)
    [Quasicategory (B : SSet.{max w v})] [KanComplex (H : SSet.{max w v})]
    (hH : H.ι ≫ toPart (fullSlice y Q) le_rfl = SSet.const W)
    (hB₀ : B.ι ≫ Canon.evalVertex (intervalVertex 0) _ = SSet.const W)
    (hKt : ∀ t, KanComplex (H.preimage (landingFamily G Q t).ι : SSet.{max w v}))
    (hct : ∀ t, Canon.IsWeakEquivalence
      (toPt_o (H.preimage (landingFamily G Q t).ι : SSet.{max w v})))
    (hclosed : ∀ t, IsCollapse.IsClosedClass (H.preimage (landingFamily G Q t).ι)
      ((landingFamily G Q t).ι ≫ toPart (fullSlice y Q) le_rfl) B)
    (hfine : ∀ t z, ((ihom _).map ((landingFamily G Q t).ι ≫ toPart (fullSlice y Q) le_rfl)).app _
      ((IsCollapse.path (H.preimage (landingFamily G Q t).ι) (contractAt hG hQ t)).app (op ⦋0⦌) z)
        ∈ B.obj _)
    (hfib : ∀ b : (Δ[0] : SSet.{max w v}) ⟶ (B : SSet.{max w v}), Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ (sourceArrowsFamily G H B t).preimage
        (vertexFibre (arrowsPartToBase (toPart (fullSlice y Q) le_rfl) (intervalVertex 0) H B)
          b).ι).ι ≫ snd T _))
    (hK : ∀ z, KanComplex (homSpace z y))
    (hKG : ∀ t z, KanComplex (upPart.{w} (factorPart (G t) (point z)) : SSet.{max w v}))
    (hmono : ∀ (e : T _⦋1⦌) (A : C), factorPart (G (T.δ 1 e)) A ≤ factorPart (G (T.δ 0 e)) A)
    (hcover : ∀ z, Q z → Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ upPart.{w} (factorPart (G t) (point z))).ι ≫
        snd T (homSpace z y))) :
    IsCofinal (arrowsTarget H B) := by
  let π := toPart (fullSlice y Q) le_rfl
  have hF : ∀ t, IsRightFibration_o ((sourceArrowsFamily G H B t).ι ≫
      arrowsPartToBase π (intervalVertex 0) H B) := fun t ↦ by
    have := hKt t
    have := isIso_landingArrowsMap (G := G) H B t
    have hπt : IsRightFibration_o ((landingFamily G Q t).ι ≫ π) := by
      show IsRightFibration_o ((landingIn (Q := Q) (factorPart (G t))).ι ≫ _)
      rw [← landingInIso_hom_toPart (G t)]
      exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
        (isRightFibration_toPart_arrowPart (hx t))
    have h' : IsRightFibration_o (arrowsPartToBase ((landingFamily G Q t).ι ≫ π)
        (intervalVertex 0) (H.preimage (landingFamily G Q t).ι) B) := by
      refine isRightFibration_arrowsPartToBase hπt (x := W) ?_ hB₀
      let j : (H.preimage (landingFamily G Q t).ι : SSet.{max w v}) ⟶ (H : SSet.{max w v}) :=
        Subcomplex.lift ((H.preimage (landingFamily G Q t).ι).ι ≫ (landingFamily G Q t).ι) (by
          rintro m - ⟨σ, rfl⟩
          exact σ.2)
      show (j ≫ H.ι) ≫ π = _
      rw [Category.assoc, hH, comp_const]
    have e : (sourceArrowsFamily G H B t).ι ≫ arrowsPartToBase π (intervalVertex 0) H B =
        inv (landingArrowsMap G H B t) ≫ arrowsPartToBase ((landingFamily G Q t).ι ≫ π)
          (intervalVertex 0) (H.preimage (landingFamily G Q t).ι) B := by
      rw [IsIso.eq_inv_comp]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((ihom (Δ[1] : SSet.{max w v})).map_comp (landingFamily G Q t).ι π) m) σ.1).symm
    rw [e]
    exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance) h'
  have := quasicategory_fullSubcomplex (X := SimplicialNerve C) Q
  have hR : ∀ t, IsRightFibration_o ((landingFamily G Q t).ι ≫ π) := fun t ↦ by
    show IsRightFibration_o ((landingIn (Q := Q) (factorPart (G t))).ι ≫ _)
    rw [← landingInIso_hom_toPart (G t)]
    exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
      (isRightFibration_toPart_arrowPart (hx t))
  refine mappingSimplex.isCofinal_of_fibreMap isRightFibration_toPart_fullSlice
    (sourceArrowsFamily_le H B)
    (sourceArrowsFamily_mono hG H B) (landingFamily_mono hG) ?_ ?_ fun t ↦ ?_
  · exact mappingSimplex.isCofinal_snd_of_enlargement
      (isRightFibration_arrowsPartToBase isRightFibration_toPart_fullSlice hH hB₀)
      (sourceArrowsFamily_mono hG H B) hF hfib le_rfl
      (mappingSimplex.isRaisable_mappingSimplex (sourceArrowsFamily_mono hG H B))
      mappingSimplex.isBoundedBy_mappingSimplex
  · refine mappingSimplex.isCofinal_snd_of_enlargement isRightFibration_toPart_fullSlice
      (landingFamily_mono hG) hR (fun a ↦ ?_) le_rfl
      (mappingSimplex.isRaisable_mappingSimplex (landingFamily_mono hG))
      mappingSimplex.isBoundedBy_mappingSimplex
    have := hK (underVertex a)
    refine (mappingSimplex.isWeakEquivalence_snd_iff_of_map
      (upPart_le_preimage_fibreUnit a fun t ↦ factorPart (G t)) (fun e _ _ hf ↦ hmono e _ _ hf)
      (fun e _ _ hσ ↦ landingFamily_mono hG e _ hσ) (isWeakEquivalence_fibreUnit a)
      fun t ↦ ?_).1 (hcover _ (prop_of_mem_fullSubcomplex (yonedaEquiv a).2))
    have := hKG t (underVertex a)
    exact isWeakEquivalence_fibreMap_fibreUnit a (fun t ↦ factorPart (G t)) t
  · have := isIso_landingArrowsMap (G := G) H B t
    refine (isCofinal_of_rightAnodyne
      (f := landingArrowsMap G H B t) (fun _ _ _ _ ↦ inferInstance)).of_comp ?_
    rw [landingArrowsMap_fibreMap]
    exact (isCollapse_contractAt hG hQ t).isCofinal_arrowsPart _ B (hclosed t) (hfine t) (hct t)

end coneSlice

end SSet
