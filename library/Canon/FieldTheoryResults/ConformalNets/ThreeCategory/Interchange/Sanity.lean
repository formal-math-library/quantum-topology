/-
Tests for the relaxed morphisms and the interchange maps.
-/
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Interchange
import Canon.FieldTheoryResults.ConformalNets.Basic.Sanity
import Canon.Lemmas.FurtherTheory.ConformalNets.AssociatorNorm
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeExist
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeNatural
import Canon.Lemmas.FurtherTheory.ConformalNets.RelaxedMaps
import Canon.Lemmas.FurtherTheory.ConformalNets.TrivialComposites
import Canon.Lemmas.FurtherNotions.FockNet.IdentityDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumFusionExists

/-!
# Tests for the interchange maps

Morphisms of sectors are relaxed morphisms, relaxed morphisms compose and commute with the two
gluing intervals, and the exchange of the coordinates of `ℂ²` is relaxed around the upper point
only. Between vacuum sectors a relaxed morphism is a morphism followed by one element of the third
of the circle that it may move, and every sector is a summand of a multiple of a vacuum sector.

There is exactly one `1 ⊠ 1` isomorphism, exactly one dewhisker on either side, one switch and one
whisker associator of each kind, and all of them are isomorphisms. On vacuum sectors the dewhiskers
and the half switches are the composites of unitors and `1 ⊠ 1`. They are natural in relaxed
morphisms of all sectors, though their definitions only speak of those into vacuum sectors. The
whisker associators carry `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)` with `1 ⊠ 1` in one place, and are natural
and isometric. Over the trivial net the negative of each map is none.
-/

noncomputable section

namespace FurtherTheory.ConformalNets.InterchangeTests

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section RelaxedSectors

variable {O : FieldTheoryResults.ConformalNets.Operations}

section RelaxedVacuum

open FurtherNotions.ConformalNets

/-- The chosen vacuum sectors are vacuum sectors. -/
theorem isVacuum_vacuum {A B : FiniteNet} (D : Defect A B) : (O.vacuum D).sector.IsVacuum :=
  ⟨O.standard D, O.vacuumIso D, O.isBimoduleUnitary_vacuumIso D⟩

/-- **Between vacuum sectors the maps relaxed around the upper point are the `b ∘ H₀(δ)`**, each
for one element `b` of the interval `[1, 2]`. -/
theorem isUpperRelaxedMap_vacuum_iff {X Y : DefectObj} (δ : X ⟶ Y)
    (T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space) :
    IsUpperRelaxedMap δ.iso (O.vacuum X.defect).sector (O.vacuum Y.defect).sector T ↔
      ∃! b, T = (O.vacuum Y.defect).sector.upper middleThird isUpper_middleThird b ∘L
        (O.vacuumFunctor.map δ).toCLM := by
  have hl : SectorObj.lowerFunctor.map (O.vacuumFunctor.map δ) = δ :=
    (O.exists_vacuumHom δ).choose_spec.2.1
  refine linear_lower_iff δ.iso (isVacuum_vacuum Y.defect) Y.src.isConformal Y.tgt.isConformal
    Y.defect.isDefect (U' := (O.vacuumFunctor.map (inv δ)).toCLM) ?_ ?_ T fun x => ?_
  · exact congrArg SectorHom.toCLM ((O.vacuumFunctor.map_comp (inv δ) δ).symm.trans
      ((congrArg O.vacuumFunctor.map (IsIso.inv_hom_id δ)).trans (O.vacuumFunctor.map_id Y)))
  · exact congrArg SectorHom.toCLM ((O.vacuumFunctor.map_comp δ (inv δ)).symm.trans
      ((congrArg O.vacuumFunctor.map (IsIso.hom_inv_id δ)).trans (O.vacuumFunctor.map_id X)))
  · refine ((O.vacuumFunctor.map δ).comm_lower _ _ x).trans ?_
    exact congrArg (fun ε : X ⟶ Y => (O.vacuum Y.defect).sector.lower _ _ (ε.iso.hom _ x) ∘L
      (O.vacuumFunctor.map δ).toCLM) hl

/-- **Between vacuum sectors the maps relaxed around the lower point are the `b ∘ H₀(δ)`**, each
for one element `b` of the interval `[4, 5]`. -/
theorem isLowerRelaxedMap_vacuum_iff {X Y : DefectObj} (δ : X ⟶ Y)
    (T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space) :
    IsLowerRelaxedMap δ.iso (O.vacuum X.defect).sector (O.vacuum Y.defect).sector T ↔
      ∃! b, T = (O.vacuum Y.defect).sector.lower middleThird.reverse isLower_middleThird_reverse b
        ∘L (O.vacuumFunctor.map δ).toCLM := by
  have hu : SectorObj.upperFunctor.map (O.vacuumFunctor.map δ) = δ :=
    (O.exists_vacuumHom δ).choose_spec.1
  refine linear_upper_iff δ.iso (isVacuum_vacuum Y.defect) Y.src.isConformal Y.tgt.isConformal
    Y.defect.isDefect (U' := (O.vacuumFunctor.map (inv δ)).toCLM) ?_ ?_ T fun x => ?_
  · exact congrArg SectorHom.toCLM ((O.vacuumFunctor.map_comp (inv δ) δ).symm.trans
      ((congrArg O.vacuumFunctor.map (IsIso.inv_hom_id δ)).trans (O.vacuumFunctor.map_id Y)))
  · exact congrArg SectorHom.toCLM ((O.vacuumFunctor.map_comp δ (inv δ)).symm.trans
      ((congrArg O.vacuumFunctor.map (IsIso.hom_inv_id δ)).trans (O.vacuumFunctor.map_id X)))
  · refine ((O.vacuumFunctor.map δ).comm_upper _ _ x).trans ?_
    exact congrArg (fun ε : X ⟶ Y => (O.vacuum Y.defect).sector.upper _ _ (ε.iso.hom _ x) ∘L
      (O.vacuumFunctor.map δ).toCLM) hu

/-- **The elements of an interval of the Fock net are relaxed around the upper point exactly if the
interval lies in `[1, 2]`.** -/
theorem forall_isUpperRelaxedMap_upper_iff
    {V : DefectSector (Defect.identity FurtherNotions.FockNet.finiteNet)
      (Defect.identity FurtherNotions.FockNet.finiteNet)} (hV : V.sector.IsVacuum) {J : BiInterval}
    (hJ : J.IsUpper) :
    (∀ x, IsUpperRelaxedMap (DefectIsoOver.id _) V.sector V.sector (V.sector.upper J hJ x)) ↔
      -(1 / 3) ≤ J.lo ∧ J.hi ≤ 1 / 3 := by
  refine ⟨fun h => FurtherNotions.FockNet.subset_of_upper hV isUpper_middleThird hJ fun x => ?_, ?_⟩
  · exact exists_upper_of_commute_lower hV FurtherNotions.FockNet.isConformal
      FurtherNotions.FockNet.isConformal FurtherNotions.FockNet.isDefect_identity _ (h x)
  · rintro ⟨h₁, h₂⟩ x y
    exact V.sector.upper_lower_comm hJ isLower_awayFromDefect_reverse
      (show J.hi + 5 / 3 ≤ 2 by linarith) (show (-2 : ℝ) ≤ J.lo + -(5 / 3) by linarith) x y

/-- **The elements of an interval of the Fock net are relaxed around the lower point exactly if the
interval lies in `[4, 5]`.** -/
theorem forall_isLowerRelaxedMap_lower_iff
    {V : DefectSector (Defect.identity FurtherNotions.FockNet.finiteNet)
      (Defect.identity FurtherNotions.FockNet.finiteNet)} (hV : V.sector.IsVacuum) {J : BiInterval}
    (hJ : J.IsLower) :
    (∀ x, IsLowerRelaxedMap (DefectIsoOver.id _) V.sector V.sector (V.sector.lower J hJ x)) ↔
      -(1 / 3) ≤ J.lo ∧ J.hi ≤ 1 / 3 := by
  refine ⟨fun h => FurtherNotions.FockNet.subset_of_lower hV isLower_middleThird_reverse hJ
    fun x => ?_, ?_⟩
  · exact exists_lower_of_commute_upper hV FurtherNotions.FockNet.isConformal
      FurtherNotions.FockNet.isConformal FurtherNotions.FockNet.isDefect_identity _ (h x)
  · rintro ⟨h₁, h₂⟩ x y
    exact (V.sector.upper_lower_comm isUpper_awayFromDefect hJ
      (show 5 / 3 + J.hi ≤ 2 by linarith) (show (-2 : ℝ) ≤ -(5 / 3) + J.lo by linarith) y x).symm

/-- **Some map is relaxed around the upper point and belongs to no morphism of sectors.** -/
theorem exists_isUpperRelaxedMap_ne_toCLM :
    ∃ (X : SectorObj) (T : X.sector.sector.space →L[ℂ] X.sector.sector.space),
      IsUpperRelaxedMap (DefectIsoOver.id _) X.sector.sector X.sector.sector T ∧
        ∀ f : X ⟶ X, f.toCLM ≠ T := by
  obtain ⟨O⟩ := nonempty_operations
  let D := Defect.identity FurtherNotions.FockNet.finiteNet
  have hV := isVacuum_vacuum (O := O) D
  obtain ⟨b, hb⟩ := FurtherNotions.FockNet.exists_not_intertwines middleThird
  refine ⟨⟨_, _, D, D, O.vacuum D⟩, (O.vacuum D).sector.upper _ isUpper_middleThird b,
    (forall_isUpperRelaxedMap_upper_iff hV isUpper_middleThird).2 ⟨le_rfl, le_rfl⟩ b,
    fun f hf => ?_⟩
  obtain ⟨x, hx⟩ := hb (f.upper.hom middleThird)
  refine hx (injective_upper_of_both hV FurtherNotions.FockNet.isConformal
    FurtherNotions.FockNet.isConformal FurtherNotions.FockNet.isDefect_identity isUpper_middleThird ?_)
  have h := f.comm_upper _ isUpper_middleThird x
  rw [hf] at h
  exact (map_mul _ _ _).trans (h.trans (map_mul _ _ _).symm)

/-- **Some map is relaxed around the lower point and belongs to no morphism of sectors.** -/
theorem exists_isLowerRelaxedMap_ne_toCLM :
    ∃ (X : SectorObj) (T : X.sector.sector.space →L[ℂ] X.sector.sector.space),
      IsLowerRelaxedMap (DefectIsoOver.id _) X.sector.sector X.sector.sector T ∧
        ∀ f : X ⟶ X, f.toCLM ≠ T := by
  obtain ⟨O⟩ := nonempty_operations
  let D := Defect.identity FurtherNotions.FockNet.finiteNet
  have hV := isVacuum_vacuum (O := O) D
  obtain ⟨b, hb⟩ := FurtherNotions.FockNet.exists_not_intertwines middleThird.reverse
  refine ⟨⟨_, _, D, D, O.vacuum D⟩, (O.vacuum D).sector.lower _ isLower_middleThird_reverse b,
    (forall_isLowerRelaxedMap_lower_iff hV isLower_middleThird_reverse).2 ⟨le_rfl, le_rfl⟩ b,
    fun f hf => ?_⟩
  obtain ⟨x, hx⟩ := hb (f.lower.hom middleThird.reverse)
  refine hx (injective_lower hV FurtherNotions.FockNet.isConformal
    FurtherNotions.FockNet.isConformal FurtherNotions.FockNet.isDefect_identity isUpper_middleThird ?_)
  have h := f.comm_lower _ isLower_middleThird_reverse x
  rw [hf] at h
  exact (map_mul _ _ _).trans (h.trans (map_mul _ _ _).symm)

end RelaxedVacuum

section Categories

/-- The category `CN^∼`: its objects are the sectors. -/
structure UpperRelaxed where
  /-- The sector. -/
  obj : SectorObj

/-- A morphism of `CN^∼` is a morphism of the lower defects with a map relaxed over it. -/
instance : Category UpperRelaxed where
  Hom X Y := {f : (SectorObj.lowerFunctor.obj X.obj ⟶ SectorObj.lowerFunctor.obj Y.obj) ×
    (X.obj.sector.sector.space →L[ℂ] Y.obj.sector.sector.space) //
      IsUpperRelaxedMap f.1.iso X.obj.sector.sector Y.obj.sector.sector f.2}
  id _ := ⟨(𝟙 _, .id ℂ _), fun _ => rfl⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, g.1.2 ∘L f.1.2), fun x => by
    rw [ContinuousLinearMap.comp_assoc, f.2, ← ContinuousLinearMap.comp_assoc, g.2]
    rfl⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp _) f.1.2.comp_id)
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id _) f.1.2.id_comp)
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc _ _ _)
    (ContinuousLinearMap.comp_assoc h.1.2 g.1.2 f.1.2).symm)

/-- Morphisms of sectors, in `CN^∼`. -/
def toUpperRelaxed : SectorObj ⥤ UpperRelaxed where
  obj X := ⟨X⟩
  map f := ⟨(SectorObj.lowerFunctor.map f, f.toCLM), f.comm_lower _ _⟩

/-- **`CN^∼` has more morphisms than `CN₂`.** -/
theorem not_full_toUpperRelaxed : ¬ toUpperRelaxed.Full := fun h => by
  obtain ⟨X, T, hT, hne⟩ := exists_isUpperRelaxedMap_ne_toCLM
  obtain ⟨f, hf⟩ := h.map_surjective (X := X) (Y := X) ⟨(𝟙 _, T), hT⟩
  exact hne f (congrArg (fun k => k.1.2) hf)

/-- The category `CN_∼`: its objects are the sectors. -/
structure LowerRelaxed where
  /-- The sector. -/
  obj : SectorObj

/-- A morphism of `CN_∼` is a morphism of the upper defects with a map relaxed over it. -/
instance : Category LowerRelaxed where
  Hom X Y := {f : (SectorObj.upperFunctor.obj X.obj ⟶ SectorObj.upperFunctor.obj Y.obj) ×
    (X.obj.sector.sector.space →L[ℂ] Y.obj.sector.sector.space) //
      IsLowerRelaxedMap f.1.iso X.obj.sector.sector Y.obj.sector.sector f.2}
  id _ := ⟨(𝟙 _, .id ℂ _), fun _ => rfl⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, g.1.2 ∘L f.1.2), fun x => by
    rw [ContinuousLinearMap.comp_assoc, f.2, ← ContinuousLinearMap.comp_assoc, g.2]
    rfl⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp _) f.1.2.comp_id)
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id _) f.1.2.id_comp)
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc _ _ _)
    (ContinuousLinearMap.comp_assoc h.1.2 g.1.2 f.1.2).symm)

/-- Morphisms of sectors, in `CN_∼`. -/
def toLowerRelaxed : SectorObj ⥤ LowerRelaxed where
  obj X := ⟨X⟩
  map f := ⟨(SectorObj.upperFunctor.map f, f.toCLM), f.comm_upper _ _⟩

/-- **`CN_∼` has more morphisms than `CN₂`.** -/
theorem not_full_toLowerRelaxed : ¬ toLowerRelaxed.Full := fun h => by
  obtain ⟨X, T, hT, hne⟩ := exists_isLowerRelaxedMap_ne_toCLM
  obtain ⟨f, hf⟩ := h.map_surjective (X := X) (Y := X) ⟨(𝟙 _, T), hT⟩
  exact hne f (congrArg (fun k => k.1.2) hf)

end Categories

section Fusion

variable {A B : FiniteNet} {D D' E F F' : Defect A B}

/-- **A sector is a summand in `CN^∼` of a multiple of a vacuum sector**: relaxed maps into the
vacuum sector of its lower defect are the components of an isometry. -/
theorem exists_isometry_isUpperRelaxedMap (H : DefectSector D E) :
    ∃ (ι : Type) (T : ι → (H.sector.space →L[ℂ] (O.vacuum E).sector.space)),
      (∀ i, IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector (O.vacuum E).sector (T i)) ∧
        ∀ v, HasSum (fun i => ‖T i v‖ ^ 2) (‖v‖ ^ 2) := by
  obtain ⟨ι, T, hT, h⟩ := exists_resolution_upperRelaxed H.sector (isVacuum_vacuum (O := O) E)
    A.isConformal B.isConformal E.isDefect
  exact ⟨ι, T, h, hT.hasSum_norm_sq⟩

/-- **A sector is a summand in `CN_∼` of a multiple of a vacuum sector.** -/
theorem exists_isometry_isLowerRelaxedMap (H : DefectSector D E) :
    ∃ (ι : Type) (T : ι → (H.sector.space →L[ℂ] (O.vacuum D).sector.space)),
      (∀ i, IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector (O.vacuum D).sector (T i)) ∧
        ∀ v, HasSum (fun i => ‖T i v‖ ^ 2) (‖v‖ ^ 2) := by
  obtain ⟨ι, T, hT, h⟩ := exists_resolution_lowerRelaxed H.sector (isVacuum_vacuum (O := O) D)
    A.isConformal B.isConformal D.isDefect
  exact ⟨ι, T, h, hT.hasSum_norm_sq⟩

variable (O) in
/-- A map `f` relaxed around the upper point and a map `g` relaxed around the lower one give one map
`T` of vertical fusions with `T (ξ ⊠ η) = f ξ ⊠ g η`. -/
def RelaxedMapsFuse : Prop :=
  ∀ (A B : FiniteNet) (D D' E F F' : Defect A B) (H : DefectSector D E) (H' : DefectSector D' E)
    (K : DefectSector E F) (K' : DefectSector E F') (f : H.sector.space →L[ℂ] H'.sector.space)
    (g : K.sector.space →L[ℂ] K'.sector.space),
    IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector H'.sector f →
    IsLowerRelaxedMap (DefectIsoOver.id E.net) K.sector K'.sector g →
      ∃! T : (O.vertical H K).sector.space →L[ℂ] (O.vertical H' K').sector.space,
        ∀ (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
          (ξ' : (O.standard E).boundedVectors H'.sector.toBimodule) η,
          (∀ v, ξ'.1 v = f (ξ.1 v)) →
            T ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η)) =
              (O.verticalFusion H' K').iso ((O.verticalFusion H' K').product.tmul ξ' (g η))

/-- **Relaxed maps fuse vertically**, one relaxed around the upper point and one around the lower
one. -/
theorem existsUnique_verticalFusion_relaxed : RelaxedMapsFuse O := by
  intro A B D D' E F F' H H' K K' f g hf hg
  have hi : awayFromDefect.reverse.lo ≤ BiInterval.standard.reverse.lo :=
    show -(5 / 3 : ℝ) ≤ -1 by norm_num
  have hi' : BiInterval.standard.reverse.hi ≤ awayFromDefect.reverse.hi :=
    show (1 : ℝ) ≤ 5 / 3 by norm_num
  have hr : ∀ y, f ∘L (H.sector.toBimodule.right y).unop =
      (H'.sector.toBimodule.right y).unop ∘L f := fun y => by
    have h := hf (E.net.map (BiInterval.Emb.incl hi hi') (E.net.map BiInterval.standard.flip y))
    rw [H.sector.lower_incl BiInterval.isLower_standard_reverse] at h
    exact h.trans (congrArg (· ∘L f) (H'.sector.lower_incl BiInterval.isLower_standard_reverse
      isLower_awayFromDefect_reverse hi hi' _))
  have hl : ∀ x, g ∘L K.sector.toBimodule.left x = K'.sector.toBimodule.left x ∘L g :=
    comp_upper_incl isUpper_awayFromDefect hg BiInterval.isUpper_standard hi hi'
  let c := O.verticalFusion H K
  let c' := O.verticalFusion H' K'
  obtain ⟨R⟩ := (O.standard E).nonempty_relativeTensorProduct H'.sector.toBimodule
    K.sector.toBimodule
  let T₀ : (O.vertical H K).sector.space →L[ℂ] (O.vertical H' K').sector.space :=
    (c'.iso : c'.product.toBimodule.space →L[ℂ] _) ∘L R.mapSecond c'.product g hl ∘L
      c.product.mapFirst R f hr ∘L (c.iso.symm : _ →L[ℂ] c.product.toBimodule.space)
  have hT₀ : ∀ ξ η, T₀ (c.iso (c.product.tmul ξ η)) =
      c'.iso (c'.product.tmul ((O.standard E).boundedVectorsComp f hr ξ) (g η)) := fun ξ η => by
    refine (congrArg (fun ζ => c'.iso (R.mapSecond c'.product g hl
      (c.product.mapFirst R f hr ζ))) (c.iso.symm_apply_apply _)).trans (congrArg c'.iso ?_)
    exact (congrArg (R.mapSecond c'.product g hl) (c.product.mapFirst_tmul R f hr ξ η)).trans
      (R.mapSecond_tmul c'.product g hl _ η)
  refine ⟨T₀, fun ξ ξ' η h => (hT₀ ξ η).trans ?_, fun T hT =>
    c.ext_tmul fun ξ η => (hT ξ _ η fun _ => rfl).trans (hT₀ ξ η).symm⟩
  exact congrArg (fun ζ => c'.iso (c'.product.tmul ζ (g η)))
    (Subtype.ext (ContinuousLinearMap.ext fun v => (h v).symm))

end Fusion

end RelaxedSectors

/-- **Morphisms of sectors induce their horizontal fusion.** -/
theorem isFusedMap_toCLM_iff {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {F₁ F₂ : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
    {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H H' : Sector D₁ E₁}
    {K K' : Sector D₂ E₂} {L L' : Sector F₁ F₂} (c : HorizontalFusion S φ ψ H K L)
    (c' : HorizontalFusion S φ ψ H' K' L') (f : Sector.Hom H H') (g : Sector.Hom K K')
    (h : Sector.Hom L L') : IsFusedMap c c' f.toCLM g.toCLM h.toCLM ↔ c.IsFused c' f g h :=
  Iff.rfl

section Relaxed

variable {A B : FiniteNet} {D E : Defect A B}

/-- **A morphism of sectors is relaxed around the upper point**, over its lower defect map. -/
theorem isUpperRelaxedMap_of_hom {H K : SectorObj} (f : SectorHom H K) :
    IsUpperRelaxedMap f.lower H.sector.sector K.sector.sector f.toCLM :=
  f.comm_lower _ isLower_awayFromDefect_reverse

/-- **A morphism of sectors is relaxed around the lower point**, over its upper defect map. -/
theorem isLowerRelaxedMap_of_hom {H K : SectorObj} (f : SectorHom H K) :
    IsLowerRelaxedMap f.upper H.sector.sector K.sector.sector f.toCLM :=
  f.comm_upper _ isUpper_awayFromDefect

/-- **Relaxed morphisms compose.** -/
theorem isUpperRelaxedMap_comp {D' D'' : Defect A B} {H : DefectSector D E} {K : DefectSector D' E}
    {L : DefectSector D'' E} {f : H.sector.space →L[ℂ] K.sector.space}
    {g : K.sector.space →L[ℂ] L.sector.space}
    (hf : IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector K.sector f)
    (hg : IsUpperRelaxedMap (DefectIsoOver.id E.net) K.sector L.sector g) :
    IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector L.sector (g ∘L f) := fun x =>
  ContinuousLinearMap.ext fun v => (congrArg g (DFunLike.congr_fun (hf x) v)).trans
    (DFunLike.congr_fun (hg x) (f v))

/-- **Upper elements of the middle third are relaxed around the upper point.** -/
theorem isUpperRelaxedMap_upper (H : DefectSector D E) {J : BiInterval} (hJ : J.IsUpper)
    (h₁ : -(1 / 3 : ℝ) ≤ J.lo) (h₂ : J.hi ≤ 1 / 3) (x : (D.net.alg J).Elements) :
    IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector H.sector (H.sector.upper J hJ x) := fun y =>
  H.sector.upper_lower_comm hJ isLower_awayFromDefect_reverse
    (show J.hi + 5 / 3 ≤ 2 by linarith) (show (-2 : ℝ) ≤ J.lo + -(5 / 3) by linarith) x y

/-- **They forget to maps that commute with both gluing intervals.** -/
theorem commutes_gluing_of_isUpperRelaxedMap {H : DefectSector D E}
    {K : DefectSector E E} {f : H.sector.space →L[ℂ] K.sector.space}
    (hf : IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector K.sector f) :
    CommutesFirst H.sector K.sector f ∧ CommutesSecond H.sector K.sector f :=
  ⟨hf.commutesFirst, hf.commutesSecond⟩

/-- **So do those relaxed around the lower point.** -/
theorem commutes_gluing_of_isLowerRelaxedMap {H : DefectSector D E} {K : DefectSector D D}
    {f : H.sector.space →L[ℂ] K.sector.space}
    (hf : IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector K.sector f) :
    CommutesFirst H.sector K.sector f ∧ CommutesSecond H.sector K.sector f :=
  ⟨hf.isBlackEndMap.commutesFirst, hf.isWhiteEndMap.commutesSecond⟩

/-- **The exchange of two coordinates over scalars below is relaxed around the upper point.** -/
theorem isUpperRelaxedMap_halfSwap :
    IsUpperRelaxedMap (DefectIsoOver.id BasicTests.scalarDefect.net)
      BasicTests.halfSectorObj.sector.sector BasicTests.halfSectorObj.sector.sector
      BasicTests.halfSwap.toCLM :=
  BasicTests.halfSwap.comm_lower _ isLower_awayFromDefect_reverse

/-- **It is not relaxed around the lower point.** -/
theorem not_isLowerRelaxedMap_halfSwap :
    ¬IsLowerRelaxedMap (DefectIsoOver.id BasicTests.diagDefect.net)
      BasicTests.halfSectorObj.sector.sector BasicTests.halfSectorObj.sector.sector
      BasicTests.halfSwap.toCLM := fun h => by
  have h' := (h Constant.firstProjection).symm.trans
    (BasicTests.swapUnitary_intertwines Constant.firstProjection)
  refine Constant.swap_firstProjection_ne (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
  obtain ⟨w, rfl⟩ := Constant.swapUnitary.surjective v
  exact (DFunLike.congr_fun h' w).symm

/-- **Some map is not relaxed around the lower point**: the exchange of the two coordinates. -/
theorem exists_not_isLowerRelaxedMap :
    ∃ (A B : FiniteNet) (D E : Defect A B) (H : DefectSector D E)
      (T : H.sector.space →L[ℂ] H.sector.space),
      ¬IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector H.sector T :=
  ⟨_, _, _, _, BasicTests.halfSectorObj.sector, BasicTests.halfSwap.toCLM,
    not_isLowerRelaxedMap_halfSwap⟩

/-- **Some map is not relaxed around the upper point**: the exchange of two coordinates, with the
diagonal operators below and scalars above. -/
theorem exists_not_isUpperRelaxedMap :
    ∃ (A B : FiniteNet) (D E : Defect A B) (H : DefectSector D E)
      (T : H.sector.space →L[ℂ] H.sector.space),
      ¬IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector H.sector T := by
  refine ⟨BasicTests.trivialFiniteNet, BasicTests.trivialFiniteNet, BasicTests.scalarDefect,
    BasicTests.diagDefect,
    ⟨Constant.sector scalarAlgebra_mul_comm Constant.isCommutative_diag StandardForm.C2
      (ScalarBimodule.act StandardForm.C2) Constant.diagRep (ScalarBimodule.isNormalMap_act _)
      StandardForm.diagStd.rep_normal (fun x _ => Constant.act_mul_comm x _),
     inferInstanceAs (TopologicalSpace.SeparableSpace StandardForm.C2)⟩,
    (Constant.swapUnitary : StandardForm.C2 →L[ℂ] StandardForm.C2), fun h => ?_⟩
  have h' := (h Constant.firstProjection).symm.trans
    (BasicTests.swapUnitary_intertwines Constant.firstProjection)
  refine Constant.swap_firstProjection_ne (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
  obtain ⟨w, rfl⟩ := Constant.swapUnitary.surjective v
  exact (DFunLike.congr_fun h' w).symm

end Relaxed

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B C N : FiniteNet}

/-- An isomorphism out of a nonzero sector is not its negative. -/
theorem iso_ne_negHom {X Y : SectorObj} (e : X ≅ Y) [Nontrivial X.sector.sector.space] :
    e.hom ≠ negHom e.hom := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : X.sector.sector.space)
  have hinv : SectorHom.toCLM e.inv (SectorHom.toCLM e.hom v) = v :=
    DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id) v
  refine hv (hinv.symm.trans ?_)
  rw [eq_zero_of_eq_neg (DFunLike.congr_fun (congrArg SectorHom.toCLM h) v :), map_zero]

section Unique

variable {Ω : VacuumFusion O}

variable (Ω) in
/-- **There is only one `1 ⊠ 1` isomorphism.** -/
theorem _root_.Supplements.ConformalNets.eq_vacuumFusion : Ω = vacuumFusion O :=
  Subsingleton.elim _ _

/-- **There is at most one right dewhisker.** -/
theorem rightDewhisker_unique {D₁ D₂ D₃ : Defect A B} {H : DefectSector D₁ D₂}
    {K : DefectSector D₂ D₃} {E : Defect B C} {f g} (hf : IsRightDewhiskerMap O Ω H K E f)
    (hg : IsRightDewhiskerMap O Ω H K E g) : f = g :=
  hf.unique hg

/-- **There is at most one left dewhisker.** -/
theorem leftDewhisker_unique {D : Defect A B} {E₁ E₂ E₃ : Defect B C} {H : DefectSector E₁ E₂}
    {K : DefectSector E₂ E₃} {f g} (hf : IsLeftDewhiskerMap O Ω D H K f)
    (hg : IsLeftDewhiskerMap O Ω D H K g) : f = g :=
  hf.unique hg

/-- **There is at most one first half switch** to a given horizontal fusion. -/
theorem firstHalfSwitch_unique {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector}
    {r l σ τ} (hσ : IsFirstHalfSwitch O H K r l c σ) (hτ : IsFirstHalfSwitch O H K r l c τ) :
    σ = τ :=
  Iso.ext (Operations.sectorHom_eq (hσ.2.1.1.trans hτ.2.1.1.symm) (hσ.2.1.2.trans hτ.2.1.2.symm)
    fun v => (DFunLike.congr_fun (hσ.comp_comparison hτ (isPairMap_id c)) v).symm)

/-- **There is at most one second half switch** from a given horizontal fusion. -/
theorem secondHalfSwitch_unique {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector}
    {r l σ τ} (hσ : IsSecondHalfSwitch O Ω H K r l c σ)
    (hτ : IsSecondHalfSwitch O Ω H K r l c τ) : σ = τ := by
  obtain ⟨h₁, h₂⟩ := map_inv_boundary _ hσ.2.1.1 hσ.2.1.2
  obtain ⟨k₁, k₂⟩ := map_inv_boundary _ hτ.2.1.1 hτ.2.1.2
  exact Iso.ext_inv (Operations.sectorHom_eq (h₁.trans k₁.symm) (h₂.trans k₂.symm)
    fun v => (DFunLike.congr_fun (hσ.comp_comparison hτ (isPairMap_id c)) v).symm)

/-- **There is at most one switch.** -/
theorem switch_unique {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {f g} (hf : IsSwitchMap O H K f) (hg : IsSwitchMap O H K g) : f = g :=
  hf.unique hg

/-- The maps `r` and `l` of a first half switch are the `1 ⊠ 1` isomorphism. -/
def FirstHalfSwitchExpansion (Ω : VacuumFusion O) : Prop :=
  ∀ (A B C : FiniteNet) (D D' : Defect A B) (E E' : Defect B C) (H : DefectSector D D')
    (K : DefectSector E E') (Y : DefectSector (O.comp D E) (O.comp D' E'))
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    (r l σ), IsFirstHalfSwitch O H K r l c σ → r = Ω.hom D' E ∧ l = Ω.hom D' E

/-- **The maps `r` and `l` of a half switch are not free**: both are the `1 ⊠ 1` isomorphism. -/
theorem firstHalfSwitch_expansion : FirstHalfSwitchExpansion Ω := by
  intro A B C D D' E E' H K Y c r l σ hσ
  obtain rfl := eq_vacuumFusion Ω
  exact hσ.1

/-- The switch is the composite of the two half switches through any horizontal fusion `c`. -/
def SwitchEqComp (Ω : VacuumFusion O) : Prop :=
  ∀ (A B C : FiniteNet) (D D' : Defect A B) (E E' : Defect B C) (H : DefectSector D D')
    (K : DefectSector E E') (Y : DefectSector (O.comp D E) (O.comp D' E'))
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    (r l r' l' f σ τ), IsSwitchMap O H K f → IsFirstHalfSwitch O H K r l c σ →
      IsSecondHalfSwitch O Ω H K r' l' c τ → f = σ.hom ≫ τ.hom

/-- **The switch is the composite of the half switches through any horizontal fusion**, so that
neither the fusion in the middle nor the maps to vacuum sectors are a choice. -/
theorem switch_eq_comp : SwitchEqComp Ω := by
  intro A B C D D' E E' H K Y c r l r' l' f σ τ hf hσ hτ
  obtain rfl := eq_vacuumFusion Ω
  obtain ⟨rfl, rfl⟩ := hσ.1
  obtain ⟨rfl, rfl⟩ := hτ.1
  exact hf.unique ⟨Y, c, σ, τ, hσ, hτ, rfl⟩

/-- **There is at most one associator of two right whiskers.** -/
theorem rightWhiskerAssociator_unique {D D' : Defect A B} {H : DefectSector D D'} {E : Defect B C}
    {G : Defect C N} {f g} (hf : IsRightWhiskerAssociatorMap O Ω H E G f)
    (hg : IsRightWhiskerAssociatorMap O Ω H E G g) : f = g :=
  hf.unique hg

/-- **There is at most one associator of two left whiskers.** -/
theorem leftWhiskerAssociator_unique {D : Defect A B} {E : Defect B C} {G G' : Defect C N}
    {K : DefectSector G G'} {f g} (hf : IsLeftWhiskerAssociatorMap O Ω D E K f)
    (hg : IsLeftWhiskerAssociatorMap O Ω D E K g) : f = g :=
  hf.unique hg

/-- **There is at most one associator of a left and a right whisker.** -/
theorem middleWhiskerAssociator_unique {D : Defect A B} {E E' : Defect B C}
    {K : DefectSector E E'} {G : Defect C N} {f g}
    (hf : IsMiddleWhiskerAssociatorMap O D K G f) (hg : IsMiddleWhiskerAssociatorMap O D K G g) :
    f = g :=
  hf.unique hg

end Unique

section Existence

variable (Ω : VacuumFusion O)

/-- **There is a right dewhisker**, and it is invertible. -/
theorem exists_rightDewhisker {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
    (K : DefectSector D₂ D₃) (E : Defect B C) :
    ∃ e : (⟨A, C, _, _, O.whiskerRight (O.vertical H K) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerRight K E)⟩,
      IsRightDewhiskerMap O Ω H K E e.hom :=
  exists_isRightDewhiskerMap Ω H K E

/-- **There is a left dewhisker**, and it is invertible. -/
theorem exists_leftDewhisker (D : Defect A B) {E₁ E₂ E₃ : Defect B C} (H : DefectSector E₁ E₂)
    (K : DefectSector E₂ E₃) :
    ∃ e : (⟨A, C, _, _, O.whiskerLeft D (O.vertical H K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D H) (O.whiskerLeft D K)⟩,
      IsLeftDewhiskerMap O Ω D H K e.hom :=
  exists_isLeftDewhiskerMap Ω D H K

/-- There is exactly one first half switch of `H` and `K` to the horizontal fusion `c`. -/
def HasFirstHalfSwitch {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector) :
    Prop :=
  ∀ {r l}, IsVacuumExpansion O (vacuumFusion O) D' E r l → ∃! σ, IsFirstHalfSwitch O H K r l c σ

/-- **There is a first half switch** to every horizontal fusion. -/
theorem exists_firstHalfSwitch {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector) :
    HasFirstHalfSwitch c := by
  intro r l h
  obtain ⟨σ, hσ⟩ := exists_isFirstHalfSwitch c h
  exact ⟨σ, hσ, fun τ hτ => firstHalfSwitch_unique hτ hσ⟩

/-- There is exactly one second half switch of `H` and `K` from the horizontal fusion `c`. -/
def HasSecondHalfSwitch {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector) :
    Prop :=
  ∀ {r l}, IsVacuumExpansion O Ω D E' r l → ∃! σ, IsSecondHalfSwitch O Ω H K r l c σ

/-- **There is a second half switch** from every horizontal fusion. -/
theorem exists_secondHalfSwitch {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector) :
    HasSecondHalfSwitch Ω c := by
  intro r l h
  obtain rfl := eq_vacuumFusion Ω
  obtain ⟨σ, hσ⟩ := exists_isSecondHalfSwitch c h
  exact ⟨σ, hσ, fun τ hτ => secondHalfSwitch_unique hτ hσ⟩

/-- **There is a switch**, and it is invertible. -/
theorem exists_switch {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
    (K : DefectSector E E') :
    ∃ e : (⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D' K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E')⟩,
      IsSwitchMap O H K e.hom :=
  exists_isSwitchMap H K

/-- **There is an associator of two right whiskers**, and it is invertible. -/
theorem exists_rightWhiskerAssociator {D D' : Defect A B} (H : DefectSector D D') (E : Defect B C)
    (G : Defect C N) :
    ∃ e : (⟨A, N, _, _, O.whiskerRight (O.whiskerRight H E) G⟩ : SectorObj) ≅
      ⟨A, N, _, _, O.whiskerRight H (O.comp E G)⟩, IsRightWhiskerAssociatorMap O Ω H E G e.hom :=
  exists_isRightWhiskerAssociatorMap Ω H E G

/-- **There is an associator of two left whiskers**, and it is invertible. -/
theorem exists_leftWhiskerAssociator (D : Defect A B) (E : Defect B C) {G G' : Defect C N}
    (K : DefectSector G G') :
    ∃ e : (⟨A, N, _, _, O.whiskerLeft (O.comp D E) K⟩ : SectorObj) ≅
      ⟨A, N, _, _, O.whiskerLeft D (O.whiskerLeft E K)⟩,
      IsLeftWhiskerAssociatorMap O Ω D E K e.hom :=
  exists_isLeftWhiskerAssociatorMap Ω D E K

/-- **There is an associator of a left and a right whisker**, and it is invertible. -/
theorem exists_middleWhiskerAssociator (D : Defect A B) {E E' : Defect B C}
    (K : DefectSector E E') (G : Defect C N) :
    ∃ e : (⟨A, N, _, _, O.whiskerRight (O.whiskerLeft D K) G⟩ : SectorObj) ≅
        ⟨A, N, _, _, O.whiskerLeft D (O.whiskerRight K G)⟩,
      IsMiddleWhiskerAssociatorMap O D K G e.hom :=
  ⟨_, isMiddleWhiskerAssociatorMap_whiskerAssociator D K G⟩

end Existence

section Invertible

variable {Ω : VacuumFusion O}

/-- **Every right dewhisker is invertible.** -/
theorem rightDewhisker_isIso {D₁ D₂ D₃ : Defect A B} {H : DefectSector D₁ D₂}
    {K : DefectSector D₂ D₃} {E : Defect B C} {f} (hf : IsRightDewhiskerMap O Ω H K E f) :
    IsIso f := by
  obtain ⟨e, he⟩ := exists_rightDewhisker Ω H K E
  exact hf.unique he ▸ inferInstance

/-- **Every left dewhisker is invertible.** -/
theorem leftDewhisker_isIso {D : Defect A B} {E₁ E₂ E₃ : Defect B C} {H : DefectSector E₁ E₂}
    {K : DefectSector E₂ E₃} {f} (hf : IsLeftDewhiskerMap O Ω D H K f) : IsIso f := by
  obtain ⟨e, he⟩ := exists_leftDewhisker Ω D H K
  exact hf.unique he ▸ inferInstance

end Invertible

section VacuumValue

variable {Ω : VacuumFusion O} {D : Defect A B} {E : Defect B C}

/-- The identities induce the identity of a vertical fusion. -/
theorem isVerticalMap_id {A B : Net} {D E G : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E G}
    {L : Sector D G} (c : VerticalFusion S H K L) :
    IsVerticalMap c c (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
      (ContinuousLinearMap.id ℂ _) :=
  isFusedOperator_of_linear (fun _ => rfl) (fun _ => rfl) fun _ _ η e =>
    (c.iso.symm_apply_apply _).trans (congrArg (fun z => c.product.tmul z η)
      (Subtype.ext (ContinuousLinearMap.ext fun v => (e v).symm)))

/-- **There is one map of a doubled sector.** -/
theorem vacuumDoubling_unique {F : Defect A C} {W : DefectSector F F} {r t t'}
    (ht : IsVacuumDoubling O (W := W) r t) (ht' : IsVacuumDoubling O r t') : t = t' :=
  ht.unique ht'

variable (Ω D E) in
/-- Every right dewhisker of vacuum sectors is `τ₀`, which is `p` followed by `t`. -/
def RightDewhiskerOnVacuum : Prop :=
  ∀ f i p t, IsRightDewhiskerMap O Ω (O.vacuum D) (O.vacuum D) E f →
    IsTopUnitMap O (O.vacuum D) i →
    IsFusedMap (O.rightFusion (O.vertical (O.vacuum D) (O.vacuum D)) E)
      (O.rightFusion (O.vacuum D) E) i.toCLM (ContinuousLinearMap.id ℂ _) p →
    IsVacuumDoubling O (Ω.hom D E) t → f.toCLM = t ∘L p

/-- **On vacuum sectors the right dewhisker is `τ₀`**: the top identity beside the vacuum sector of
the other defect, `1 ⊠ 1`, the top identity backwards and `1 ⊠ 1` backwards in both rows. -/
theorem rightDewhisker_vacuum : RightDewhiskerOnVacuum Ω D E := by
  intro f i p t hf hi hp ht
  obtain ⟨-, i', p', t', hi', hp', ht', h⟩ := hf
  obtain ⟨e, he, rfl⟩ := exists_iso_of_isTopUnitMap hi
  obtain ⟨e', he', rfl⟩ := exists_iso_of_isTopUnitMap hi'
  obtain rfl := he.unique he'
  obtain rfl := hp.isPairMap.unique hp.first_linear hp'.isPairMap
  obtain rfl := ht.unique ht'
  have hid := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
    (isPairMap_id (O.rightFusion (O.vacuum D) E))
  exact h _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (isVerticalMap_id _)
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _)) hid hid
    (isVerticalMap_id _)

variable (Ω D E) in
/-- Every left dewhisker of vacuum sectors is `p` followed by `t`. -/
def LeftDewhiskerOnVacuum : Prop :=
  ∀ f i p l t, IsLeftDewhiskerMap O Ω D (O.vacuum E) (O.vacuum E) f →
    IsTopUnitMap O (O.vacuum E) i →
    IsFusedMap (O.leftFusion D (O.vertical (O.vacuum E) (O.vacuum E)))
      (O.leftFusion D (O.vacuum E)) (ContinuousLinearMap.id ℂ _) i.toCLM p →
    IsVacuumExpansion O Ω D E (Ω.hom D E) l → IsVacuumDoubling O l t → f.toCLM = t ∘L p

/-- **On vacuum sectors the left dewhisker is that composite too**, with `1 ⊠ 1` on the left
whisker. -/
theorem leftDewhisker_vacuum : LeftDewhiskerOnVacuum Ω D E := by
  intro f i p l t hf hi hp hl ht
  obtain ⟨-, i', p', l', t', hi', hp', hl', ht', h⟩ := hf
  obtain ⟨e, he, rfl⟩ := exists_iso_of_isTopUnitMap hi
  obtain ⟨e', he', rfl⟩ := exists_iso_of_isTopUnitMap hi'
  obtain rfl := he.unique he'
  obtain rfl := hp.isPairMap.unique hp.first_linear hp'.isPairMap
  obtain rfl := hl.eq_left hl'
  obtain rfl := ht.unique ht'
  have hid := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
    (isPairMap_id (O.leftFusion D (O.vacuum E)))
  exact h _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (isVerticalMap_id _)
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _)) hid hid
    (isVerticalMap_id _)

variable (Ω D E) in
/-- A right dewhisker `f` of vacuum sectors, followed by the pairing `Z` of both rows, is the bottom
identity beside `E`, followed by `1 ⊠ 1`. -/
def RightDewhiskerPairing : Prop :=
  ∀ f t Y Z, IsRightDewhiskerMap O Ω (O.vacuum D) (O.vacuum D) E f →
    IsBottomUnitMap O (O.vacuum D) t →
    IsFusedMap (O.rightFusion (O.vertical (O.vacuum D) (O.vacuum D)) E)
      (O.rightFusion (O.vacuum D) E) t.toCLM (ContinuousLinearMap.id ℂ _) Y →
    IsVacuumPairing
      (O.verticalFusion (O.whiskerRight (O.vacuum D) E) (O.whiskerRight (O.vacuum D) E))
      (O.vacuumIso (O.comp D E)) (Ω.hom D E).toCLM (Ω.hom D E).toCLM Z →
      Z ∘L f.toCLM = (Ω.hom D E).toCLM ∘L Y

/-- **Into the vacuum sector of the fused defect, a right dewhisker of vacuum sectors matches the
bottom identity beside the second defect with the pairing of both rows.** -/
theorem rightDewhisker_vacuum_pairing : RightDewhiskerPairing Ω D E := by
  intro f t Y Z hf ht hY hZ
  refine (isRightDewhiskerMap_iff.1 hf).2 (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    t.toCLM Y (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) Z (fun _ => rfl)
    (fun _ => rfl) ?_ hY
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _)) ?_
  · intro ξ η
    obtain ⟨w, rfl⟩ := (O.vacuumIso D).surjective η
    exact (ht.2.2.map_tmul ξ w).trans (congrArg ξ.1 ((O.vacuumIso D).symm_apply_apply w).symm)
  · rw [ContinuousLinearMap.comp_id]
    exact hZ

variable (O D E) in
/-- A first half switch `σ` of vacuum sectors, followed by `1 ⊠ 1`, is `1 ⊠ 1` in both rows followed
by the unitor. -/
def FirstHalfSwitchOnVacuum : Prop :=
  ∀ r l σ Z,
    IsFirstHalfSwitch O (O.vacuum D) (O.vacuum E) r l (O.rightFusion (O.vacuum D) E) σ →
    IsVacuumPairing
      (O.verticalFusion (O.whiskerRight (O.vacuum D) E) (O.whiskerLeft D (O.vacuum E)))
      (O.vacuumIso (O.comp D E)) r.toCLM l.toCLM Z → r.toCLM ∘L σ.hom.toCLM = Z

/-- **On vacuum sectors the first half switch is `1 ⊠ 1` twice, the unitor and `1 ⊠ 1`
backwards.** -/
theorem firstHalfSwitch_vacuum : FirstHalfSwitchOnVacuum O D E := by
  intro r l σ Z hσ hZ
  have h := hσ.2.2 (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) Z
    (fun _ => rfl) (fun _ => rfl)
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
    (by rwa [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id])
  rwa [ContinuousLinearMap.id_comp] at h

variable (Ω D E) in
/-- A second half switch `σ` of vacuum sectors, followed by `1 ⊠ 1` in both rows and the unitor, is
`1 ⊠ 1`. -/
def SecondHalfSwitchOnVacuum : Prop :=
  ∀ r l σ Z,
    IsSecondHalfSwitch O Ω (O.vacuum D) (O.vacuum E) r l (O.rightFusion (O.vacuum D) E) σ →
    IsVacuumPairing
      (O.verticalFusion (O.whiskerLeft D (O.vacuum E)) (O.whiskerRight (O.vacuum D) E))
      (O.vacuumIso (O.comp D E)) l.toCLM r.toCLM Z → Z ∘L σ.hom.toCLM = r.toCLM

/-- **On vacuum sectors the second half switch is `1 ⊠ 1`, the unitor backwards and `1 ⊠ 1`
backwards twice.** -/
theorem secondHalfSwitch_vacuum : SecondHalfSwitchOnVacuum Ω D E := by
  intro r l σ Z hσ hZ
  have h := hσ.2.2 (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) Z
    (fun _ => rfl) (fun _ => rfl)
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
    (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
    (by rwa [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id])
  rw [ContinuousLinearMap.comp_id] at h
  exact h.symm

variable (O D E) in
/-- The switch `f` of vacuum sectors matches the maps `Z` and `Z'` of the two composites of whiskers
to the vacuum sector: `1 ⊠ 1` in both rows and the unitor. -/
def SwitchOnVacuum : Prop :=
  ∀ f r l Z Z', IsSwitchMap O (O.vacuum D) (O.vacuum E) f →
    IsVacuumExpansion O (vacuumFusion O) D E r l →
    IsVacuumPairing
      (O.verticalFusion (O.whiskerRight (O.vacuum D) E) (O.whiskerLeft D (O.vacuum E)))
      (O.vacuumIso (O.comp D E)) r.toCLM l.toCLM Z →
    IsVacuumPairing
      (O.verticalFusion (O.whiskerLeft D (O.vacuum E)) (O.whiskerRight (O.vacuum D) E))
      (O.vacuumIso (O.comp D E)) l.toCLM r.toCLM Z' → Z' ∘L f.toCLM = Z

/-- **On vacuum sectors the switch matches the two maps to the vacuum sector**: both composites of
whiskers go there by `1 ⊠ 1` twice and the unitor. -/
theorem switch_vacuum : SwitchOnVacuum O D E := by
  intro f r l Z Z' hf hl hZ hZ'
  obtain ⟨Y, c, σ, τ, hσ, hτ, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hl
  have hid := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
    (isPairMap_id (O.rightFusion (O.vacuum D) E))
  have hid' := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
    (isPairMap_id (O.leftFusion D (O.vacuum E)))
  obtain ⟨M, hM⟩ := exists_isPairMap c (O.rightFusion (O.vacuum D) E) (commutesFirst_id _)
    (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hM := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) hM
  have h₁ := hσ.2.2 _ _ _ _ _ Z (fun _ => rfl) (fun _ => rfl) hid hid' hM hZ
  have h₂ := hτ.2.2 _ _ _ _ _ Z' (fun _ => rfl) (fun _ => rfl) hid' hid hM hZ'
  exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun h₂ (σ.hom.toCLM v)).symm.trans
    (DFunLike.congr_fun h₁ v)

variable (Ω) in
/-- The associator `f` of two right whiskers carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (1 ⊠ 1)(η ⊠ ζ)`. -/
def RightWhiskerAssociatorTmul {D' : Defect A B} (H : DefectSector D D') (E : Defect B C)
    (G : Defect C N) : Prop :=
  ∀ f, IsRightWhiskerAssociatorMap O Ω H E G f →
    ∀ (ξ : (O.middle B).boundedVectors H.sector.firstBimodule)
      (η : (O.middle C).boundedVectors (O.vacuum E).sector.firstBimodule)
      (θ : (O.middle C).boundedVectors (O.whiskerRight H E).sector.firstBimodule) ζ,
      (∀ v, θ.1 v = (O.rightFusion H E).iso ((O.rightFusion H E).product.tmul ξ (η.1 v))) →
        f.toCLM ((O.rightFusion (O.whiskerRight H E) G).iso
            ((O.rightFusion (O.whiskerRight H E) G).product.tmul θ ζ)) =
          (O.rightFusion H (O.comp E G)).iso ((O.rightFusion H (O.comp E G)).product.tmul ξ
            ((Ω.hom E G).toCLM ((O.rightFusion (O.vacuum E) G).iso
              ((O.rightFusion (O.vacuum E) G).product.tmul η ζ))))

/-- **The associator of two right whiskers carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (1 ⊠ 1)(η ⊠ ζ)`.** -/
theorem rightWhiskerAssociator_tmul {D' : Defect A B} {H : DefectSector D D'} {G : Defect C N} :
    RightWhiskerAssociatorTmul Ω H E G := by
  intro f hf ξ η θ ζ hθ
  obtain ⟨c₀, hr, -⟩ := Ω.exists_presentation E G
  exact ((hf.isTripleAssociator hr).2 ξ η θ ζ hθ).trans (congrArg (fun v =>
    (O.rightFusion H (O.comp E G)).iso ((O.rightFusion H (O.comp E G)).product.tmul ξ v))
      (hr.id_tmul η η (fun _ => rfl) ζ).symm)

variable (Ω) in
/-- The associator `f` of two left whiskers carries `(1 ⊠ 1)(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`. -/
def LeftWhiskerAssociatorTmul (D : Defect A B) (E : Defect B C) {G G' : Defect C N}
    (K : DefectSector G G') : Prop :=
  ∀ f, IsLeftWhiskerAssociatorMap O Ω D E K f →
    ∀ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
      (η : (O.middle C).boundedVectors (O.vacuum E).sector.firstBimodule)
      (θ : (O.middle C).boundedVectors (O.vacuum (O.comp D E)).sector.firstBimodule) ζ,
      (∀ v, θ.1 v = (Ω.hom D E).toCLM ((O.rightFusion (O.vacuum D) E).iso
          ((O.rightFusion (O.vacuum D) E).product.tmul ξ (η.1 v)))) →
        f.toCLM ((O.leftFusion (O.comp D E) K).iso
            ((O.leftFusion (O.comp D E) K).product.tmul θ ζ)) =
          (O.leftFusion D (O.whiskerLeft E K)).iso
            ((O.leftFusion D (O.whiskerLeft E K)).product.tmul ξ
              ((O.leftFusion E K).iso ((O.leftFusion E K).product.tmul η ζ)))

/-- **The associator of two left whiskers carries `(1 ⊠ 1)(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`.** -/
theorem leftWhiskerAssociator_tmul {G G' : Defect C N} {K : DefectSector G G'} :
    LeftWhiskerAssociatorTmul Ω D E K := by
  intro f hf ξ η θ ζ hθ
  obtain ⟨c₀, hr, -⟩ := Ω.exists_presentation D E
  exact (hf.isTripleAssociator hr).2 ξ η θ ζ fun v =>
    (hθ v).trans (hr.id_tmul ξ ξ (fun _ => rfl) _)

/-- **The associator of a left and a right whisker is the associator of Connes fusion.** -/
theorem isMiddleWhiskerAssociatorMap_iff {D : Defect A B} {E E' : Defect B C}
    {K : DefectSector E E'} {G : Defect C N} {f} : IsMiddleWhiskerAssociatorMap O D K G f ↔
      (IsDefectAssociatorMap O D E G (SectorObj.upperFunctor.map f) ∧
        IsDefectAssociatorMap O D E' G (SectorObj.lowerFunctor.map f)) ∧
          IsTripleAssociator (O.leftFusion D K) (O.rightFusion (O.whiskerLeft D K) G)
            (O.rightFusion K G) (O.leftFusion D (O.whiskerRight K G)) f.toCLM :=
  Iff.rfl

end VacuumValue

section Natural

variable {Ω : VacuumFusion O}

/-- The right dewhisker is natural in relaxed morphisms `a` of the upper and `b` of the lower
sector. -/
def RightDewhiskerNatural (Ω : VacuumFusion O) : Prop :=
  ∀ (A B C : FiniteNet) (D₁ D₁' D₂ D₃ D₃' : Defect A B) (H : DefectSector D₁ D₂)
    (H' : DefectSector D₁' D₂) (K : DefectSector D₂ D₃) (K' : DefectSector D₂ D₃') (E : Defect B C)
    (f f'),
    IsRightDewhiskerMap O Ω H K E f →
    IsRightDewhiskerMap O Ω H' K' E f' →
    ∀ (a b V Y P Q W),
    IsUpperRelaxedMap (DefectIsoOver.id D₂.net) H.sector H'.sector a →
    IsLowerRelaxedMap (DefectIsoOver.id D₂.net) K.sector K'.sector b →
    IsVerticalMap (O.verticalFusion H K) (O.verticalFusion H' K') a b V →
    IsFusedMap (O.rightFusion (O.vertical H K) E) (O.rightFusion (O.vertical H' K') E) V
      (ContinuousLinearMap.id ℂ _) Y →
    IsFusedMap (O.rightFusion H E) (O.rightFusion H' E) a (ContinuousLinearMap.id ℂ _) P →
    IsFusedMap (O.rightFusion K E) (O.rightFusion K' E) b (ContinuousLinearMap.id ℂ _) Q →
    IsVerticalMap (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E))
      (O.verticalFusion (O.whiskerRight H' E) (O.whiskerRight K' E)) P Q W →
      W ∘L f.toCLM = f'.toCLM ∘L Y

/-- **The right dewhisker is natural in relaxed morphisms of all sectors**, though it is only asked
to be in those into vacuum sectors. -/
theorem rightDewhisker_natural : RightDewhiskerNatural Ω := by
  intro A B C D₁ D₁' D₂ D₃ D₃' H H' K K' E f f' hf hf' a b V Y P Q W ha hb hV hY hP hQ hW
  exact hf.natural hf' ha hb hV hY hP hQ hW

/-- The left dewhisker is natural in relaxed morphisms `a` of the upper and `b` of the lower sector.
-/
def LeftDewhiskerNatural (Ω : VacuumFusion O) : Prop :=
  ∀ (A B C : FiniteNet) (D : Defect A B) (E₁ E₁' E₂ E₃ E₃' : Defect B C) (H : DefectSector E₁ E₂)
    (H' : DefectSector E₁' E₂) (K : DefectSector E₂ E₃) (K' : DefectSector E₂ E₃') (f f'),
    IsLeftDewhiskerMap O Ω D H K f →
    IsLeftDewhiskerMap O Ω D H' K' f' →
    ∀ (a b V Y P Q W),
    IsUpperRelaxedMap (DefectIsoOver.id E₂.net) H.sector H'.sector a →
    IsLowerRelaxedMap (DefectIsoOver.id E₂.net) K.sector K'.sector b →
    IsVerticalMap (O.verticalFusion H K) (O.verticalFusion H' K') a b V →
    IsFusedMap (O.leftFusion D (O.vertical H K)) (O.leftFusion D (O.vertical H' K'))
      (ContinuousLinearMap.id ℂ _) V Y →
    IsFusedMap (O.leftFusion D H) (O.leftFusion D H') (ContinuousLinearMap.id ℂ _) a P →
    IsFusedMap (O.leftFusion D K) (O.leftFusion D K') (ContinuousLinearMap.id ℂ _) b Q →
    IsVerticalMap (O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K))
      (O.verticalFusion (O.whiskerLeft D H') (O.whiskerLeft D K')) P Q W →
      W ∘L f.toCLM = f'.toCLM ∘L Y

/-- **So is the left dewhisker.** -/
theorem leftDewhisker_natural : LeftDewhiskerNatural Ω := by
  intro A B C D E₁ E₁' E₂ E₃ E₃' H H' K K' f f' hf hf' a b V Y P Q W ha hb hV hY hP hQ hW
  exact hf.natural hf' ha hb hV hY hP hQ hW

/-- The first half switch is natural in relaxed morphisms `a` and `b`. -/
def FirstHalfSwitchNatural (O : FieldTheoryResults.ConformalNets.Operations) : Prop :=
  ∀ (A B C : FiniteNet) (D D₁ D' : Defect A B) (E E' E₁' : Defect B C) (H : DefectSector D D')
    (H₁ : DefectSector D₁ D') (K : DefectSector E E') (K₁ : DefectSector E E₁')
    (Y : DefectSector (O.comp D E) (O.comp D' E'))
    (Y₁ : DefectSector (O.comp D₁ E) (O.comp D' E₁'))
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    (c₁ : HorizontalFusion (O.middle B) (O.fusion D₁ E) (O.fusion D' E₁') H₁.sector K₁.sector
      Y₁.sector)
    (r l σ σ₁),
    IsFirstHalfSwitch O H K r l c σ →
    IsFirstHalfSwitch O H₁ K₁ r l c₁ σ₁ →
    ∀ (a b P Q M W),
    IsUpperRelaxedMap (DefectIsoOver.id D'.net) H.sector H₁.sector a →
    IsLowerRelaxedMap (DefectIsoOver.id E.net) K.sector K₁.sector b →
    IsFusedMap (O.rightFusion H E) (O.rightFusion H₁ E) a (ContinuousLinearMap.id ℂ _) P →
    IsFusedMap (O.leftFusion D' K) (O.leftFusion D' K₁) (ContinuousLinearMap.id ℂ _) b Q →
    IsFusedMap c c₁ a b M →
    IsVerticalMap (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
      (O.verticalFusion (O.whiskerRight H₁ E) (O.whiskerLeft D' K₁)) P Q W →
      M ∘L σ.hom.toCLM = σ₁.hom.toCLM ∘L W

/-- **The first half switch is natural in relaxed morphisms of all sectors.** -/
theorem firstHalfSwitch_natural : FirstHalfSwitchNatural O := by
  intro A B C D D₁ D' E E' E₁' H H₁ K K₁ Y Y₁ c c₁ r l σ σ₁ hσ hσ₁ a b P Q M W ha hb hP hQ hM hW
  exact hσ.natural hσ₁ ha hb hP hQ hM hW

/-- The second half switch is natural in relaxed morphisms `a` and `b`. -/
def SecondHalfSwitchNatural (Ω : VacuumFusion O) : Prop :=
  ∀ (A B C : FiniteNet) (D D' D₁' : Defect A B) (E E₁ E' : Defect B C) (H : DefectSector D D')
    (H₁ : DefectSector D D₁') (K : DefectSector E E') (K₁ : DefectSector E₁ E')
    (Y : DefectSector (O.comp D E) (O.comp D' E'))
    (Y₁ : DefectSector (O.comp D E₁) (O.comp D₁' E'))
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    (c₁ : HorizontalFusion (O.middle B) (O.fusion D E₁) (O.fusion D₁' E') H₁.sector K₁.sector
      Y₁.sector)
    (r l σ σ₁),
    IsSecondHalfSwitch O Ω H K r l c σ →
    IsSecondHalfSwitch O Ω H₁ K₁ r l c₁ σ₁ →
    ∀ (a b P Q M W),
    IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector H₁.sector a →
    IsUpperRelaxedMap (DefectIsoOver.id E'.net) K.sector K₁.sector b →
    IsFusedMap (O.leftFusion D K) (O.leftFusion D K₁) (ContinuousLinearMap.id ℂ _) b P →
    IsFusedMap (O.rightFusion H E') (O.rightFusion H₁ E') a (ContinuousLinearMap.id ℂ _) Q →
    IsFusedMap c c₁ a b M →
    IsVerticalMap (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
      (O.verticalFusion (O.whiskerLeft D K₁) (O.whiskerRight H₁ E')) P Q W →
      W ∘L σ.hom.toCLM = σ₁.hom.toCLM ∘L M

/-- **The second half switch is natural in relaxed morphisms of all sectors.** -/
theorem secondHalfSwitch_natural : SecondHalfSwitchNatural Ω := by
  intro A B C D D' D₁' E E₁ E' H H₁ K K₁ Y Y₁ c c₁ r l σ σ₁ hσ hσ₁ a b P Q M W ha hb hP hQ hM hW
  exact hσ.natural hσ₁ ha hb hP hQ hM hW

/-- The switch is natural in maps `a` and `b` that are relaxed around both points. -/
def SwitchNatural (O : FieldTheoryResults.ConformalNets.Operations) : Prop :=
  ∀ (A B C : FiniteNet) (D D' : Defect A B) (E E' : Defect B C) (H H₁ : DefectSector D D')
    (K K₁ : DefectSector E E') (f f₁),
    IsSwitchMap O H K f →
    IsSwitchMap O H₁ K₁ f₁ →
    ∀ (a b P Q W P' Q' W'),
    IsUpperRelaxedMap (DefectIsoOver.id D'.net) H.sector H₁.sector a →
    IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector H₁.sector a →
    IsUpperRelaxedMap (DefectIsoOver.id E'.net) K.sector K₁.sector b →
    IsLowerRelaxedMap (DefectIsoOver.id E.net) K.sector K₁.sector b →
    IsFusedMap (O.rightFusion H E) (O.rightFusion H₁ E) a (ContinuousLinearMap.id ℂ _) P →
    IsFusedMap (O.leftFusion D' K) (O.leftFusion D' K₁) (ContinuousLinearMap.id ℂ _) b Q →
    IsVerticalMap (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
      (O.verticalFusion (O.whiskerRight H₁ E) (O.whiskerLeft D' K₁)) P Q W →
    IsFusedMap (O.leftFusion D K) (O.leftFusion D K₁) (ContinuousLinearMap.id ℂ _) b P' →
    IsFusedMap (O.rightFusion H E') (O.rightFusion H₁ E') a (ContinuousLinearMap.id ℂ _) Q' →
    IsVerticalMap (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
      (O.verticalFusion (O.whiskerLeft D K₁) (O.whiskerRight H₁ E')) P' Q' W' →
      W' ∘L f.toCLM = f₁.toCLM ∘L W

/-- **The switch is natural** in maps of both sectors that are relaxed around both points. -/
theorem switch_natural : SwitchNatural O := by
  intro A B C D D' E E' H H₁ K K₁ f f₁ hf hf₁ a b P Q W P' Q' W' ha ha' hb hb' hP hQ hW hP' hQ' hW'
  exact hf.natural hf₁ ha ha' hb hb' hP hQ hW hP' hQ' hW'

/-- The associator of two right whiskers is natural in maps `a` of the sector. -/
def RightWhiskerAssociatorNatural (Ω : VacuumFusion O) : Prop :=
  ∀ (A B C N : FiniteNet) (D D' D₁ D₁' : Defect A B) (H : DefectSector D D')
    (H₁ : DefectSector D₁ D₁') (E : Defect B C) (G : Defect C N) (f f₁),
    IsRightWhiskerAssociatorMap O Ω H E G f →
    IsRightWhiskerAssociatorMap O Ω H₁ E G f₁ →
    ∀ (a P Q R),
    IsFusedMap (O.rightFusion H E) (O.rightFusion H₁ E) a (ContinuousLinearMap.id ℂ _) P →
    IsFusedMap (O.rightFusion (O.whiskerRight H E) G) (O.rightFusion (O.whiskerRight H₁ E) G) P
      (ContinuousLinearMap.id ℂ _) Q →
    IsFusedMap (O.rightFusion H (O.comp E G)) (O.rightFusion H₁ (O.comp E G)) a
      (ContinuousLinearMap.id ℂ _) R →
      R ∘L f.toCLM = f₁.toCLM ∘L Q

/-- **The associator of two right whiskers is natural.** -/
theorem rightWhiskerAssociator_natural : RightWhiskerAssociatorNatural Ω := by
  intro A B C N D D' D₁ D₁' H H₁ E G f f₁ hf hf₁ a P Q R hP hQ hR
  exact hf.natural hf₁ hP hQ hR

/-- The associator of two left whiskers is natural in maps `b` of the sector. -/
def LeftWhiskerAssociatorNatural (Ω : VacuumFusion O) : Prop :=
  ∀ (A B C N : FiniteNet) (D : Defect A B) (E : Defect B C) (G G' G₁ G₁' : Defect C N)
    (K : DefectSector G G') (K₁ : DefectSector G₁ G₁') (f f₁),
    IsLeftWhiskerAssociatorMap O Ω D E K f →
    IsLeftWhiskerAssociatorMap O Ω D E K₁ f₁ →
    ∀ (b P Q R),
    IsFusedMap (O.leftFusion (O.comp D E) K) (O.leftFusion (O.comp D E) K₁)
      (ContinuousLinearMap.id ℂ _) b P →
    IsFusedMap (O.leftFusion E K) (O.leftFusion E K₁) (ContinuousLinearMap.id ℂ _) b Q →
    IsFusedMap (O.leftFusion D (O.whiskerLeft E K)) (O.leftFusion D (O.whiskerLeft E K₁))
      (ContinuousLinearMap.id ℂ _) Q R →
      R ∘L f.toCLM = f₁.toCLM ∘L P

/-- **The associator of two left whiskers is natural.** -/
theorem leftWhiskerAssociator_natural : LeftWhiskerAssociatorNatural Ω := by
  intro A B C N D E G G' G₁ G₁' K K₁ f f₁ hf hf₁ b P Q R hP hQ hR
  exact hf.natural hf₁ hP hQ hR

/-- The associator of a left and a right whisker is natural in maps `k` of the sector. -/
def MiddleWhiskerAssociatorNatural (O : FieldTheoryResults.ConformalNets.Operations) : Prop :=
  ∀ (A B C N : FiniteNet) (D : Defect A B) (E E' E₁ E₁' : Defect B C) (K : DefectSector E E')
    (K₁ : DefectSector E₁ E₁') (G : Defect C N) (f f₁),
    IsMiddleWhiskerAssociatorMap O D K G f →
    IsMiddleWhiskerAssociatorMap O D K₁ G f₁ →
    ∀ (k P P' Q Q'),
    IsFusedMap (O.leftFusion D K) (O.leftFusion D K₁) (ContinuousLinearMap.id ℂ _) k P →
    IsFusedMap (O.rightFusion (O.whiskerLeft D K) G) (O.rightFusion (O.whiskerLeft D K₁) G) P
      (ContinuousLinearMap.id ℂ _) P' →
    IsFusedMap (O.rightFusion K G) (O.rightFusion K₁ G) k (ContinuousLinearMap.id ℂ _) Q →
    IsFusedMap (O.leftFusion D (O.whiskerRight K G)) (O.leftFusion D (O.whiskerRight K₁ G))
      (ContinuousLinearMap.id ℂ _) Q Q' →
      Q' ∘L f.toCLM = f₁.toCLM ∘L P'

/-- **The associator of a left and a right whisker is natural.** -/
theorem middleWhiskerAssociator_natural : MiddleWhiskerAssociatorNatural O := by
  intro A B C N D E E' E₁ E₁' K K₁ G f f₁ hf hf₁ k P P' Q Q' hP hP' hQ hQ'
  exact hf.natural hf₁ hP hP' hQ hQ'

end Natural

section Isometric

variable {Ω : VacuumFusion O}

/-- **The associator of two right whiskers is isometric.** -/
theorem rightWhiskerAssociator_norm {D D' : Defect A B} {H : DefectSector D D'} {E : Defect B C}
    {G : Defect C N} {f} (hf : IsRightWhiskerAssociatorMap O Ω H E G f) (v) :
    ‖SectorHom.toCLM f v‖ = ‖v‖ :=
  hf.norm_apply v

/-- **The associator of two left whiskers is isometric.** -/
theorem leftWhiskerAssociator_norm {D : Defect A B} {E : Defect B C} {G G' : Defect C N}
    {K : DefectSector G G'} {f} (hf : IsLeftWhiskerAssociatorMap O Ω D E K f) (v) :
    ‖SectorHom.toCLM f v‖ = ‖v‖ :=
  hf.norm_apply v

/-- **The associator of a left and a right whisker is isometric.** -/
theorem middleWhiskerAssociator_norm {D : Defect A B} {E E' : Defect B C} {K : DefectSector E E'}
    {G : Defect C N} {f} (hf : IsMiddleWhiskerAssociatorMap O D K G f) (v) :
    ‖SectorHom.toCLM f v‖ = ‖v‖ :=
  hf.norm_apply v

end Isometric

/-- **Nothing is assumed**: operations and a `1 ⊠ 1` isomorphism exist, and for these any sectors
have exactly one right dewhisker. -/
theorem exists_existsUnique_rightDewhisker :
    ∃ (O : FieldTheoryResults.ConformalNets.Operations) (Ω : VacuumFusion O), ∀ (A B C : FiniteNet)
      (D₁ D₂ D₃ : Defect A B) (H : DefectSector D₁ D₂) (K : DefectSector D₂ D₃) (E : Defect B C),
      ∃! f, IsRightDewhiskerMap O Ω H K E f := by
  obtain ⟨c⟩ := nonempty_choices
  obtain ⟨Ω⟩ := nonempty_vacuumFusion c.op
  refine ⟨_, Ω, fun A B C D₁ D₂ D₃ H K E => ?_⟩
  obtain ⟨e, he⟩ := exists_rightDewhisker Ω H K E
  exact ⟨_, he, fun f hf => rightDewhisker_unique hf he⟩

section Trivial

variable (Ω : VacuumFusion O)

/-- **Over the trivial net some map is no right dewhisker**: the negative of one. -/
theorem exists_not_rightDewhisker :
    let D := Defect.identity FiniteNet.trivial
    ∃ f, ¬IsRightDewhiskerMap O Ω (O.vacuum D) (O.vacuum D) D f := by
  intro D
  have := nontrivial_vacuum O
  have := nontrivial_vertical_trivial O
  have := nontrivial_horizontalFusion (O.rightFusion (O.vertical (O.vacuum D) (O.vacuum D)) D)
  obtain ⟨e, he⟩ := exists_rightDewhisker Ω (O.vacuum D) (O.vacuum D) D
  exact ⟨_, fun h => iso_ne_negHom e (he.unique h)⟩

/-- **Over the trivial net some map is no left dewhisker.** -/
theorem exists_not_leftDewhisker :
    let D := Defect.identity FiniteNet.trivial
    ∃ f, ¬IsLeftDewhiskerMap O Ω D (O.vacuum D) (O.vacuum D) f := by
  intro D
  have := nontrivial_vacuum O
  have := nontrivial_vertical_trivial O
  have := nontrivial_horizontalFusion (O.leftFusion D (O.vertical (O.vacuum D) (O.vacuum D)))
  obtain ⟨e, he⟩ := exists_leftDewhisker Ω D (O.vacuum D) (O.vacuum D)
  exact ⟨_, fun h => iso_ne_negHom e (he.unique h)⟩

variable (O) in
/-- Between vacuum sectors of `D` some isomorphisms `σ` and `τ` are no half switches. -/
def HasOtherIsomorphisms (D : Defect A A) : Prop :=
  ∃ r l σ τ, IsVacuumExpansion O (vacuumFusion O) D D r l ∧
    ¬IsFirstHalfSwitch O (O.vacuum D) (O.vacuum D) r l (O.rightFusion (O.vacuum D) D) σ ∧
      ¬IsSecondHalfSwitch O (vacuumFusion O) (O.vacuum D) (O.vacuum D) r l
        (O.rightFusion (O.vacuum D) D) τ

variable (O) in
/-- **Over the trivial net some isomorphisms are no half switches**: the negatives of two. -/
theorem exists_not_halfSwitches :
    HasOtherIsomorphisms O (Defect.identity FiniteNet.trivial) := by
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum O
  have := nontrivial_horizontalFusion (O.rightFusion (O.vacuum D) D)
  obtain ⟨l, hl⟩ := (vacuumFusion O).exists_expansionLeft D D
  obtain ⟨σ, hσ, -⟩ := exists_firstHalfSwitch (H := O.vacuum D) (K := O.vacuum D)
    (O.rightFusion (O.vacuum D) D) hl
  obtain ⟨τ, hτ, -⟩ := exists_secondHalfSwitch _ (H := O.vacuum D) (K := O.vacuum D)
    (O.rightFusion (O.vacuum D) D) hl
  have := nontrivial_of_iso σ
  refine ⟨_, _, σ ≪≫ negation.app _, τ ≪≫ negation.app _, hl, fun h => ?_, fun h => ?_⟩
  · exact iso_ne_negHom σ ((congrArg Iso.hom (firstHalfSwitch_unique hσ h)).trans
      (comp_negation σ.hom))
  · exact iso_ne_negHom τ ((congrArg Iso.hom (secondHalfSwitch_unique hτ h)).trans
      (comp_negation τ.hom))

variable (O) in
/-- **Over the trivial net some map is no switch.** -/
theorem exists_not_switch :
    let D := Defect.identity FiniteNet.trivial
    ∃ f, ¬IsSwitchMap O (O.vacuum D) (O.vacuum D) f := by
  intro D
  have := nontrivial_vacuum O
  have := nontrivial_horizontalFusion (O.rightFusion (O.vacuum D) D)
  obtain ⟨l, hl⟩ := (vacuumFusion O).exists_expansionLeft D D
  obtain ⟨σ, -⟩ := exists_firstHalfSwitch (H := O.vacuum D) (K := O.vacuum D)
    (O.rightFusion (O.vacuum D) D) hl
  have := nontrivial_of_iso σ
  obtain ⟨e, he⟩ := exists_switch (O.vacuum D) (O.vacuum D)
  exact ⟨_, fun h => iso_ne_negHom e (he.unique h)⟩

/-- **Over the trivial net some map is no associator of two right whiskers.** -/
theorem exists_not_rightWhiskerAssociator :
    let D := Defect.identity FiniteNet.trivial
    ∃ f, ¬IsRightWhiskerAssociatorMap O Ω (O.vacuum D) D D f := by
  intro D
  have := nontrivial_vacuum O
  have := nontrivial_horizontalFusion (O.rightFusion (O.vacuum D) D)
  have := nontrivial_horizontalFusion (O.rightFusion (O.whiskerRight (O.vacuum D) D) D)
  obtain ⟨e, he⟩ := exists_rightWhiskerAssociator Ω (O.vacuum D) D D
  exact ⟨_, fun h => iso_ne_negHom e (he.unique h)⟩

/-- **Over the trivial net some map is no associator of two left whiskers.** -/
theorem exists_not_leftWhiskerAssociator :
    let D := Defect.identity FiniteNet.trivial
    ∃ f, ¬IsLeftWhiskerAssociatorMap O Ω D D (O.vacuum D) f := by
  intro D
  have := nontrivial_vacuum O
  have := nontrivial_vacuum_comp_trivial O
  have := nontrivial_horizontalFusion (O.leftFusion (O.comp D D) (O.vacuum D))
  obtain ⟨e, he⟩ := exists_leftWhiskerAssociator Ω D D (O.vacuum D)
  exact ⟨_, fun h => iso_ne_negHom e (he.unique h)⟩

variable (O) in
/-- **Over the trivial net some map is no associator of a left and a right whisker.** -/
theorem exists_not_middleWhiskerAssociator :
    let D := Defect.identity FiniteNet.trivial
    ∃ f, ¬IsMiddleWhiskerAssociatorMap O D (O.vacuum D) D f := by
  intro D
  have := nontrivial_vacuum O
  have := nontrivial_horizontalFusion (O.leftFusion D (O.vacuum D))
  have := nontrivial_horizontalFusion (O.rightFusion (O.whiskerLeft D (O.vacuum D)) D)
  obtain ⟨e, he⟩ := exists_middleWhiskerAssociator (O := O) D (O.vacuum D) D
  exact ⟨_, fun h => iso_ne_negHom e (he.unique h)⟩

end Trivial

end FurtherTheory.ConformalNets.InterchangeTests

end
