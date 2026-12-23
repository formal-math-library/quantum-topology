import Canon.Bridge.Proofs.InfinityCat.FreeSections.CompactRestriction
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulExact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Lemmas.InfinityCat.ApexSections
import Canon.Lemmas.InfinityCat.LocalAlongSections
import Canon.Lemmas.InfinityCat.MappingClassesPoint

/-!
# Locality along a cone from bijectivity out of generators

Let `q` be a family of stable presentable infinity-categories with cocontinuous transports, `c`
a diagram in its base with a left anodyne vertex `k` and `a` a map from a nerve into the shape of
`c`.  The coCartesian sections along `c` are those of the fibre at `k`.  Their restriction along
`a` is fully faithful as soon as the restriction to sections of the pulled back family is
bijective on the homotopy classes of maps out of the sections whose values at `k` are generators
of that fibre; then arrows between coCartesian sections are local along `a`.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2; Lurie, *Higher topos theory*, Proposition 5.3.5.11.

## Main results

* `InfinityCat.FreeSections.isFullyFaithful_coCartesianSectionsRestrict_of_bijective`
* `InfinityCat.FreeSections.isLocalAlong_sectionArrows_of_bijective`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace InfinityCat.FreeSections

/-- The image of a category in its Ind-completion generates it under filtered colimits. -/
theorem generatesUnderFilteredColimits_range_of_isIndCompletion {C D : SSet.{u}} {f : C ⟶ D}
    (hf : IsIndCompletion.{w} f) :
    GeneratesUnderFilteredColimits.{w} (Set.range fun x => f.app (op ⦋0⦌) x) := by
  obtain ⟨_, _, -, -, -, h⟩ := hf
  exact fun P hP hcl => h P (fun a => hP _ ⟨a, rfl⟩) hcl

variable {S Z : SSet.{u}} {q : Z ⟶ S} [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hfib : ∀ s, ∃ _ : (fibre q s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre q s : SSet.{u}))
  (hF : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre q s : SSet.{u}) ⟶ fibre q t),
    IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{w} T)

include hq hfib hF in
/-- Sections of a presentable family with cocontinuous transports have small colimits. -/
theorem hasColimitsOfShape_coCartesianSections_of_isPresentable {K : SSet.{u}} {M : K ⟶ S}
    {g : K ⊗ Δ[0] ⟶ S} (hg : g = fst _ _ ≫ M) {L : SSet.{u}} (hL : ∀ n, Small.{w} (L.obj n)) :
    HasColimitsOfShape L (coCartesianSections q g : SSet.{u}) := by
  have := hq.1
  have := quasicategory_fibre q
  refine InfinityCat.hasColimitsOfShape_coCartesianSections hq hg (fun s => ?_) fun f => ?_
  · obtain ⟨_, hs⟩ := hfib s
    exact hs.hasColimitsOfShape hL
  · obtain ⟨T, hT⟩ := hq.exists_isAssociatedFunctor f
    exact ⟨T, hT, (preservesSmallColimits_iff _).1 (hF _ _ f T hT) L hL⟩

include hq hfib hF in
/-- **Sections of a stable presentable family with cocontinuous transports are stable.** -/
theorem isStableCategory_coCartesianSections_of_isPresentable [UnivLE.{w, u}]
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u})) {K : SSet.{u}} {M : K ⟶ S}
    {g : K ⊗ Δ[0] ⟶ S} (hg : g = fst _ _ ≫ M) :
    IsStableCategory (coCartesianSections q g : SSet.{u}) := by
  have := hq.1
  have := quasicategory_fibre q
  have hhorn : ∀ (i : Fin 3) (n : SimplexCategoryᵒᵖ),
      Small.{w} ((Λ[2, i] : SSet.{u}).obj n) := fun i n => by
    have : Finite ((Λ[2, i] : SSet.{u}).obj n) := Subtype.finite
    exact Countable.toSmall _
  refine InfinityCat.isStableCategory_coCartesianSections hq hg hst (fun s d => ?_) (fun s => ?_)
    fun f => ?_
  · obtain ⟨_, hs⟩ := hfib s
    obtain ⟨c, hc⟩ := hs.hasSmallLimits _ (hhorn 2) d
    exact ⟨coneCylinder c, coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
      (isLimitCone_iff_isFinalCone c).1 hc⟩
  · obtain ⟨_, hs⟩ := hfib s
    exact hs.hasColimitsOfShape (hhorn 0)
  · obtain ⟨T, hT⟩ := hq.exists_isAssociatedFunctor f
    exact ⟨T, hT, (preservesSmallColimits_iff _).1 (hF _ _ f T hT) _ (hhorn 0), fun v hv =>
      isZeroVertex_app_of_preservesSmallColimits (hF _ _ f T hT) (hst _).exists_zero hv⟩

include hq in
/-- **Evaluation at a left anodyne vertex is bijective on homotopy classes of maps.** -/
theorem exists_eval_bijective_map_of_leftAnodyne {L : SSet.{u}} (c : L ⟶ S) (k : L _⦋0⦌)
    (hk : leftAnodyne (SSet.const k : (Δ[0] : SSet.{u}) ⟶ L)) :
    ∃ ev : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) ⟶
        (fibre q (c.app _ k) : SSet.{u}),
      ev ≫ (fibre q (c.app _ k)).ι = coCartesianSectionsEval q (fst L Δ[0] ≫ c) k ∧
        ∀ x y, Function.Bijective ((mapHo ev).map : (hoObj x ⟶ hoObj y) → _) := by
  obtain ⟨ev, hev, hι⟩ := exists_isEquivalence_eval_of_leftAnodyne hq c k hk
  have := hev.1
  have := hev.2.1
  exact ⟨ev, hι, fun x y =>
    MappingClass.bijective_map_of_isHomotopyEquivalence ev
      (isFullyFaithful_iff.1 hev.isFullyFaithful_mapSpace x y)⟩

variable {B : Type u} [Category.{0} B] (j : nerve B ⟶ S) [UnivLE.{w, u}]

include hq hfib hF in
/-- **Bijectivity out of generators makes restriction to the nerve fully faithful.** -/
theorem isFullyFaithful_coCartesianSectionsRestrict_of_bijective
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u})) {L : SSet.{u}} (a : nerve B ⟶ L)
    (c : L ⟶ S) (k : L _⦋0⦌) (hk : leftAnodyne (SSet.const k : (Δ[0] : SSet.{u}) ⟶ L))
    {u : (coCartesianSections q (a ▷ Δ[0] ≫ fst L Δ[0] ≫ c) : SSet.{u}) ⟶
      sectionsIn (pullback.snd q j) Set.univ}
    {v : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) ⟶
      sectionsIn (pullback.snd q j) Set.univ}
    (hu : IsFullInclusion u) (huv : coCartesianSectionsRestrict q (fst L Δ[0] ≫ c) a ≫ u = v)
    (hj : a ≫ c = j)
    (hval : ∀ b, v ≫ value (pullback.snd q j) Set.univ b ≫
        (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)).hom ≫
          (fibre q (j.app _ (nerveEquiv.symm b))).ι =
      coCartesianSectionsEval q (fst L Δ[0] ≫ c) (a.app _ (nerveEquiv.symm b)))
    {G : Set ((fibre q (c.app _ k) : SSet.{u}) _⦋0⦌)}
    (hG : GeneratesUnderFilteredColimits.{w} G)
    (h : ∀ (x : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) _⦋0⦌)
      (z z' : (fibre q (c.app _ k) : SSet.{u}) _⦋0⦌), z ∈ G →
        z'.1 = (coCartesianSectionsEval q (fst L Δ[0] ≫ c) k).app _ x →
        SSet.VertexIso (fibre q (c.app _ k) : SSet.{u}) z z' →
        ∀ y, Function.Bijective ((mapHo v).map : (hoObj x ⟶ hoObj y) → _)) :
    IsFullyFaithful (coCartesianSectionsRestrict q (fst L Δ[0] ≫ c) a) := by
  have := hq.1
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have hp : IsCoCartesianFibration (pullback.snd q j) :=
    hq.of_isPullback (IsPullback.of_hasPullback q j)
  have := hp.1
  have := quasicategory_coCartesianSections_of_innerFibration q (fst L (Δ[0] : SSet.{u}) ≫ c)
  have := quasicategory_coCartesianSections_of_innerFibration q
    (a ▷ (Δ[0] : SSet.{u}) ≫ fst L Δ[0] ≫ c)
  have := quasicategory_fibre q (c.app _ k)
  have hfib' := exists_isPresentable_fibre_pullback hq hfib j
  have hF' := preservesSmallColimits_transport_pullback hq hfib hF j
  have hW := isStableCategory_sectionsIn hp hfib' hF' (isStableCategory_fibre_pullback j hst)
  have := hW.quasicategory
  have hC := isStableCategory_coCartesianSections_of_isPresentable hq hfib hF hst
    (g := fst L (Δ[0] : SSet.{u}) ≫ c) rfl
  have hvc : ∀ b, SSet.PreservesSmallColimits.{w}
      (v ≫ value (pullback.snd q j) Set.univ b) := fun b =>
    preservesSmallColimits_value_of_eval hq j hfib hF rfl b _
      (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm b)) hj) (hval b)
  have hv := preservesSmallColimits_of_values hp hfib' hF' v hvc
  obtain ⟨ev, hev, hι⟩ := exists_isEquivalence_eval_of_leftAnodyne hq c k hk
  obtain ⟨-, -, R, hR₁, hR₂⟩ := hev
  have hR : IsEquivalence R := ⟨inferInstance, inferInstance, ev, hR₂.symm, hR₁.symm⟩
  have hgen : GeneratesUnderFilteredColimits.{w}
      {x | ∃ z ∈ G, SSet.VertexIso (fibre q (c.app _ k) : SSet.{u}) z (ev.app _ x)} :=
    generatesUnderFilteredColimits_of_isEquivalence hR
      (fun K hK p d _ hd => (preservesSmallColimits_iff R).2
        (fun L _ => preservesColimitsOfShape_of_isEquivalence hR L) K hK p d hd) hG
      fun z hz => ⟨_, ⟨z, hz, vertexIso_app_of_areNaturallyEquivalent hR₂.symm z⟩, ⟨Iso.refl _⟩⟩
  have hff : IsFullyFaithful v :=
    isFullyFaithful_of_bijective_map_of_generates hC hW hv (fun n => by
      have : Finite ((Λ[2, 0] : SSet.{u}).obj n) := Subtype.finite
      exact Countable.toSmall _) hgen fun x ⟨z, hz, e⟩ =>
        h x z _ hz (congrArg (fun f => f.app (op ⦋0⦌) x) hι) e
  exact isFullyFaithful_of_fullInclusion hu (huv ▸ hff)

include hq hfib hF in
/-- **Bijectivity out of generators makes arrows between coCartesian sections local along the
map from the nerve.** -/
theorem isLocalAlong_sectionArrows_of_bijective
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u})) {L : SSet.{u}} (a : nerve B ⟶ L)
    (c : L ⟶ S) (k : L _⦋0⦌) (hk : leftAnodyne (SSet.const k : (Δ[0] : SSet.{u}) ⟶ L))
    {u : (coCartesianSections q (a ▷ Δ[0] ≫ fst L Δ[0] ≫ c) : SSet.{u}) ⟶
      sectionsIn (pullback.snd q j) Set.univ}
    {v : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) ⟶
      sectionsIn (pullback.snd q j) Set.univ}
    (hu : IsFullInclusion u) (huv : coCartesianSectionsRestrict q (fst L Δ[0] ≫ c) a ≫ u = v)
    (hj : a ≫ c = j)
    (hval : ∀ b, v ≫ value (pullback.snd q j) Set.univ b ≫
        (fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm b)).hom ≫
          (fibre q (j.app _ (nerveEquiv.symm b))).ι =
      coCartesianSectionsEval q (fst L Δ[0] ≫ c) (a.app _ (nerveEquiv.symm b)))
    {G : Set ((fibre q (c.app _ k) : SSet.{u}) _⦋0⦌)}
    (hG : GeneratesUnderFilteredColimits.{w} G)
    (h : ∀ (x : (coCartesianSections q (fst L Δ[0] ≫ c) : SSet.{u}) _⦋0⦌)
      (z z' : (fibre q (c.app _ k) : SSet.{u}) _⦋0⦌), z ∈ G →
        z'.1 = (coCartesianSectionsEval q (fst L Δ[0] ≫ c) k).app _ x →
        SSet.VertexIso (fibre q (c.app _ k) : SSet.{u}) z z' →
        ∀ y, Function.Bijective ((mapHo v).map : (hoObj x ⟶ hoObj y) → _))
    (A A' : S ⟶ Z) (hA : A ≫ q = 𝟙 S) (hA' : A' ≫ q = 𝟙 S)
    (hAc : ∀ e, IsCoCartesianEdge q (A.app _ e)) (hA'c : ∀ e, IsCoCartesianEdge q (A'.app _ e)) :
    IsLocalAlong (Over.homMk a : Over.mk (a ≫ c) ⟶ Over.mk c)
      (Over.mk (sectionArrows.proj q A A')) :=
  isLocalAlong_sectionArrows_of_isFullyFaithful hq a c A A' hA hA' hAc hA'c
    (isFullyFaithful_coCartesianSectionsRestrict_of_bijective hq hfib hF j hst a c k hk hu huv hj
      hval hG h)

end InfinityCat.FreeSections
