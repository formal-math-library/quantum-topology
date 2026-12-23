/-
The 3-category of conformal nets with any natural isomorphism of fused vacuum sectors.
-/
import Canon.Lemmas.AdditionalLemmas.ConformalNets.InterchangeChoice
import Canon.Lemmas.AdditionalLemmas.ConformalNets.VacuumFusionSign
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeOver
import Canon.Lemmas.FieldTheoryResults.Dicategory.Forget

/-!
# The 3-category of conformal nets with any isomorphism of fused vacuum sectors

Let unitary isomorphisms from the fusions of two vacuum sectors to the vacuum sectors of the fused
defects be given, natural in isomorphisms of defects. They differ from the positive ones by central
unitaries of the fused defects. These act on all horizontal fusions, and with the identifications of
horizontal fusions changed by them the given isomorphisms are the positive ones, while the structure
functors stay the same. So the 3-category of conformal nets exists with the given isomorphisms as
its vertical identity expansions.

## Main definitions

* `FieldTheoryResults.ConformalNets.VacuumIsomorphism`: the given isomorphisms.
* `FieldTheoryResults.ConformalNets.CentralTurn`: natural central unitaries of fused defects.
* `FieldTheoryResults.ConformalNets.Operations.turn`: horizontal fusions with changed identifications.

## Main results

* `FieldTheoryResults.ConformalNets.VacuumIsomorphism.exists_turn`: the given isomorphisms are the positive
  ones for changed identifications.
* `FieldTheoryResults.ConformalNets.VacuumIsomorphism.exists_dicategory`: the 3-category with the given
  isomorphisms.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra AdditionalLemmas.ConformalNets
open FurtherTheory.ConformalNets

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard isUpper_standard isLower_standard_reverse)

/-- Unitary isomorphisms from the fusions of the vacuum sectors of two defects to the vacuum sectors
of the fused defects, over the identities of these and natural in isomorphisms of defects. Nothing
is said of positive cones. Conformal nets III, Theorem 6.2, gives such isomorphisms. -/
structure VacuumIsomorphism (O : Operations) where
  /-- The component at a composable pair of defects. -/
  hom {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩
  /-- It lies over the identities of the fused defect. -/
  boundary {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    SectorObj.upperFunctor.map (hom D E) = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map (hom D E) = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)
  /-- It is unitary. -/
  exists_unitary {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    ∃ W : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp D E)).sector.space, ∀ v, (hom D E).toCLM v = W v
  /-- It is natural in isomorphisms of the two defects. -/
  natural {A B C A₁ B₁ C₁ : FiniteNet} {α : NetIso A.net A₁.net} {β : NetIso B.net B₁.net}
    {γ : NetIso C.net C₁.net} {D : Defect A B} {D₁ : Defect A₁ B₁} {E : Defect B C}
    {E₁ : Defect B₁ C₁} {ε : DefectIsoOver α β D.net D₁.net} {δ : DefectIsoOver β γ E.net E₁.net}
    {κ : DefectIsoOver α γ (O.comp D E).net (O.comp D₁ E₁).net}
    (hκ : IsFusedIso (O.fusion D E) (O.fusion D₁ E₁) ε δ κ) {v w t X}
    (hv : IsVacuumMapOver O ε v) (hw : IsVacuumMapOver O δ w) (ht : IsVacuumMapOver O κ t)
    (hX : IsFusedMapOver β (O.horizontalFusion (O.vacuum D) (O.vacuum E))
      (O.horizontalFusion (O.vacuum D₁) (O.vacuum E₁)) v w X) :
    (hom D₁ E₁).toCLM ∘L X = t ∘L (hom D E).toCLM

/-- Central unitaries of the fused defects, on the upper half circle, natural in isomorphisms of the
two defects. -/
structure CentralTurn (O : Operations) where
  /-- The unitary. -/
  elt {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    ((O.comp D E).net.alg standard).Elements
  /-- It is central. -/
  commute {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) (x) :
    elt D E * x = x * elt D E
  /-- It is unitary. -/
  star_mul {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) : star (elt D E) * elt D E = 1
  /-- It is natural. -/
  natural {A B C A₁ B₁ C₁ : FiniteNet} {α : NetIso A.net A₁.net} {β : NetIso B.net B₁.net}
    {γ : NetIso C.net C₁.net} {D : Defect A B} {D₁ : Defect A₁ B₁} {E : Defect B C}
    {E₁ : Defect B₁ C₁} {ε : DefectIsoOver α β D.net D₁.net} {δ : DefectIsoOver β γ E.net E₁.net}
    {κ : DefectIsoOver α γ (O.comp D E).net (O.comp D₁ E₁).net}
    (hκ : IsFusedIso (O.fusion D E) (O.fusion D₁ E₁) ε δ κ) :
    κ.hom standard (elt D E) = elt D₁ E₁

section Unitary

variable {A B : FiniteNet} {F G : Defect A B} {c : (F.net.alg standard).Elements}

/-- The action of a central unitary of the upper defect on a sector. -/
def turnIso (L : DefectSector F G) (hc : ∀ x, c * x = x * c) (hu : star c * c = 1) :
    L.sector.space ≃ₗᵢ[ℂ] L.sector.space where
  toLinearEquiv := LinearEquiv.ofLinear (L.sector.upper _ isUpper_standard c).toLinearMap
    (L.sector.upper _ isUpper_standard (star c)).toLinearMap
    (LinearMap.ext fun v => DFunLike.congr_fun ((map_mul (L.sector.upper _ isUpper_standard) c
      (star c)).symm.trans ((congrArg _ ((hc _).trans hu)).trans (map_one _))) v)
    (LinearMap.ext fun v => DFunLike.congr_fun ((map_mul (L.sector.upper _ isUpper_standard)
      (star c) c).symm.trans ((congrArg _ hu).trans (map_one _))) v)
  norm_map' v := by
    have h : ContinuousLinearMap.adjoint (L.sector.upper _ isUpper_standard c)
        (L.sector.upper _ isUpper_standard c v) = v := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      exact DFunLike.congr_fun ((map_mul (L.sector.upper _ isUpper_standard)
        (star c) c).symm.trans ((congrArg _ hu).trans (map_one _))) v
    have h' : ‖L.sector.upper _ isUpper_standard c v‖ ^ 2 = ‖v‖ ^ 2 := by
      have e := ContinuousLinearMap.adjoint_inner_left (L.sector.upper _ isUpper_standard c) v
        (L.sector.upper _ isUpper_standard c v)
      rw [h, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
      exact_mod_cast e.symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-- It is an automorphism of the sector. -/
theorem exists_hom_turnIso (L : DefectSector F G) (hc : ∀ x, c * x = x * c)
    (hu : star c * c = 1) :
    ∃ k : Sector.Hom L.sector L.sector, ∀ v, k.toCLM v = turnIso L hc hu v := by
  obtain ⟨k, hk⟩ := Sector.exists_hom_of_halves (H := L.sector) (K := L.sector) A.isConformal
    B.isConformal F.isDefect G.isDefect (L.sector.upper _ isUpper_standard c)
    (fun x => (map_mul (L.sector.upper _ isUpper_standard) c x).symm.trans
      ((congrArg _ (hc x)).trans (map_mul (L.sector.upper _ isUpper_standard) x c)))
    fun x => L.sector.upper_lower_comm _ _ (by norm_num [BiInterval.standard, BiInterval.reverse])
      (by norm_num [BiInterval.standard, BiInterval.reverse]) c x
  exact ⟨k, fun v => DFunLike.congr_fun hk v⟩

end Unitary

/-- A horizontal fusion stays one after an automorphism of the fused sector. -/
theorem IsHorizontalFusionUnitary.trans_aut {A B C : Net} {D₁ E₁ : BicolouredNet A B}
    {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
    {G : Sector.Gluing H K} {U : G.space ≃ₗᵢ[ℂ] L.space}
    (h : IsHorizontalFusionUnitary φ ψ L G U) {Z : L.space ≃ₗᵢ[ℂ] L.space} {k : Sector.Hom L L}
    (hk : ∀ v, k.toCLM v = Z v) : IsHorizontalFusionUnitary φ ψ L G (U.trans Z) := by
  have key : ∀ T : L.space →L[ℂ] L.space, k.toCLM ∘L T = T ∘L k.toCLM →
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
        (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) =
      (((U.trans Z).symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
        ((U.trans Z).toContinuousLinearEquiv : G.space →L[ℂ] L.space)) := fun T hT =>
    ContinuousLinearMap.ext fun v => by
      show U.symm (T (U v)) = U.symm (Z.symm (T (Z (U v))))
      refine congrArg U.symm (Z.symm_apply_eq.2 ?_).symm
      exact ((congrArg T (hk _)).symm.trans (DFunLike.congr_fun hT (U v)).symm).trans (hk _)
  exact ⟨fun J hJ x => key _ (k.comm_white J hJ x) ▸ h.white J hJ x,
    fun J hJ x => key _ (k.comm_black J hJ x) ▸ h.black J hJ x,
    fun I hI x => key _ (k.comm_upper I hI _) ▸ h.upper_first I hI x,
    fun I hI x => key _ (k.comm_upper I hI _) ▸ h.upper_second I hI x,
    fun I hI x => key _ (k.comm_lower I hI _) ▸ h.lower_first I hI x,
    fun I hI x => key _ (k.comm_lower I hI _) ▸ h.lower_second I hI x⟩

namespace Operations

variable {O : Operations}

/-- The same operations, with the identifications of horizontal fusions changed by central unitaries
of the fused upper defects. Nets, defects, vacuum sectors, fused sectors and Connes fusions stay. -/
def turn (O : Operations) (c : CentralTurn O) : Operations :=
  { O with
    horizontalFusion := fun {A B C D D' E E'} H K =>
      { product := (O.horizontalFusion H K).product
        iso := (O.horizontalFusion H K).iso.trans
          (turnIso (O.horizontal H K) (c.commute D E) (c.star_mul D E))
        isHorizontalFusionUnitary :=
          (O.horizontalFusion H K).isHorizontalFusionUnitary.trans_aut
            (exists_hom_turnIso (O.horizontal H K) (c.commute D E) (c.star_mul D E)).choose_spec } }

end Operations

/-- A map of Connes fusions is one for identifications changed by unitaries that it intertwines. -/
theorem isConnesFusionMap_trans {M M' N N' P P' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
    {S' : StandardForm N'.alg} {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
    {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg} {L L' : Type}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L']
    [InnerProductSpace ℂ L'] {σ : NormalStarAlgHom N.alg N'.alg} {R : RelativeTensorProduct S X Y}
    {U : R.toBimodule.space ≃ₗᵢ[ℂ] L} {R' : RelativeTensorProduct S' X' Y'}
    {U' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'} {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    {T : L →L[ℂ] L'} {Z : L ≃ₗᵢ[ℂ] L} {Z' : L' ≃ₗᵢ[ℂ] L'} (h : ∀ v, T (Z v) = Z' (T v)) :
    IsConnesFusionMap σ R (U.trans Z) R' (U'.trans Z') f g T ↔
      IsConnesFusionMap σ R U R' U' f g T := by
  have e : (((U'.trans Z').symm.toContinuousLinearEquiv : L' →L[ℂ] R'.toBimodule.space) ∘L T ∘L
      ((U.trans Z).toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L)) =
      ((U'.symm.toContinuousLinearEquiv : L' →L[ℂ] R'.toBimodule.space) ∘L T ∘L
        (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L)) :=
    ContinuousLinearMap.ext fun v => congrArg U'.symm (Z'.symm_apply_eq.2 (h (U v)))
  unfold IsConnesFusionMap
  rw [e]

section Functors

variable {O : Operations} (c : CentralTurn O)

/-- A morphism of sectors over a fused isomorphism of the upper defects respects the central
unitaries. -/
theorem CentralTurn.apply_turnIso {A B C A₁ B₁ C₁ : FiniteNet} {α : NetIso A.net A₁.net}
    {β : NetIso B.net B₁.net} {γ : NetIso C.net C₁.net} {D : Defect A B} {D₁ : Defect A₁ B₁}
    {E : Defect B C} {E₁ : Defect B₁ C₁} {ε : DefectIsoOver α β D.net D₁.net}
    {δ : DefectIsoOver β γ E.net E₁.net}
    {κ : DefectIsoOver α γ (O.comp D E).net (O.comp D₁ E₁).net}
    (hκ : IsFusedIso (O.fusion D E) (O.fusion D₁ E₁) ε δ κ) {G : Defect A C} {G₁ : Defect A₁ C₁}
    {L : DefectSector (O.comp D E) G} {L₁ : DefectSector (O.comp D₁ E₁) G₁}
    {h : (⟨A, C, O.comp D E, G, L⟩ : SectorObj) ⟶ ⟨A₁, C₁, O.comp D₁ E₁, G₁, L₁⟩}
    (hh : SectorObj.upperFunctor.map h =
      (⟨α, γ, κ⟩ : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶ ⟨A₁, C₁, O.comp D₁ E₁⟩)) (v) :
    h.toCLM (turnIso L (c.commute D E) (c.star_mul D E) v) =
      turnIso L₁ (c.commute D₁ E₁) (c.star_mul D₁ E₁) (h.toCLM v) := by
  have e := h.comm_upper _ isUpper_standard (c.elt D E)
  have e' : h.upper.hom standard (c.elt D E) = c.elt D₁ E₁ :=
    (congrArg (fun q : DefectHom _ _ => q.iso.hom standard (c.elt D E)) hh).trans (c.natural hκ)
  exact (DFunLike.congr_fun e v).trans
    (congrArg (fun y => L₁.sector.upper _ isUpper_standard y (h.toCLM v)) e')

/-- The right whisker is the same functor. -/
theorem isRightWhiskerFunctor_turn {F : RightWhiskerPairs ⥤ SectorObj}
    (h : IsRightWhiskerFunctor (O.turn c) F) : IsRightWhiskerFunctor O F := by
  refine ⟨fun {A A₁ B B₁ C C₁ D D' D₁ D₁' H H₁ E E₁} f γ ε => ?_⟩
  obtain ⟨k, κ, κ', g, hX, hY, e, hu, hl, hg, hk⟩ := h.map_eq f γ ε
  exact ⟨k, κ, κ', g, hX, hY, e, hu, hl, hg,
    (isConnesFusionMap_trans (c.apply_turnIso hu.1 hu.2)).1 hk⟩

/-- The left whisker is the same functor. -/
theorem isLeftWhiskerFunctor_turn {F : LeftWhiskerPairs ⥤ SectorObj}
    (h : IsLeftWhiskerFunctor (O.turn c) F) : IsLeftWhiskerFunctor O F := by
  refine ⟨fun {A A₁ B B₁ C C₁ D D₁ E E' E₁ E₁' K K₁} α g δ => ?_⟩
  obtain ⟨k, κ, κ', f, hX, hY, e, hu, hl, hf, hk⟩ := h.map_eq α g δ
  exact ⟨k, κ, κ', f, hX, hY, e, hu, hl, hf,
    (isConnesFusionMap_trans (c.apply_turnIso hu.1 hu.2)).1 hk⟩

/-- **The structure functors are the same.** -/
theorem hasNetOperations_turn {K : ConcreteTwoCategory.{1, 0}} {C : Dicategory.Operations K}
    (h : HasNetOperations (O.turn c) C) : HasNetOperations O C where
  cells := h.cells
  id₁ := h.id₁
  hcomp := h.hcomp
  id₂ := h.id₂.imp fun _ hF => ⟨hF.1, ⟨hF.2.map_eq⟩⟩
  vcomp := h.vcomp.imp fun _ hF => ⟨hF.1, ⟨hF.2.map_eq⟩⟩
  whiskerR := h.whiskerR.imp fun _ hF => ⟨hF.1, isRightWhiskerFunctor_turn c hF.2⟩
  whiskerL := h.whiskerL.imp fun _ hF => ⟨hF.1, isLeftWhiskerFunctor_turn c hF.2⟩
  identities := by
    obtain ⟨Φ, u, v, F, G, hF, hG, e⟩ := h.identities
    exact ⟨Φ, u, v, F, G, ⟨hF.isCollapse, hF.twist⟩, ⟨hG.exists_twist⟩, e⟩

end Functors

namespace VacuumIsomorphism

variable {O : Operations} (ω : VacuumIsomorphism O)

/-- Two unitary isomorphisms from a fusion of vacuum sectors differ by a central unitary. -/
theorem exists_central (Ω : VacuumFusion O) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    ∃ c : ((O.comp D E).net.alg standard).Elements, (∀ x, c * x = x * c) ∧ star c * c = 1 ∧
      ∀ v, (O.vacuum (O.comp D E)).sector.upper _ isUpper_standard c ((ω.hom D E).toCLM v) =
        (Ω.hom D E).toCLM v := by
  obtain ⟨W, hW⟩ := ω.exists_unitary D E
  obtain ⟨W', hW'⟩ := Ω.exists_unitary D E
  obtain ⟨hu, hl⟩ := ω.boundary D E
  obtain ⟨hu', hl'⟩ := Ω.hom_boundary D E
  obtain ⟨huL, huR⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  let S := O.standard (O.comp D E)
  let u := O.vacuumIso (O.comp D E)
  let z₀ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D E)).sector.space :=
    W.symm.trans W'
  let z : S.space ≃ₗᵢ[ℂ] S.space := u.trans (z₀.trans u.symm)
  have hz : ∀ v, u (z v) = z₀ (u v) := fun v => u.apply_symm_apply _
  have comm : ∀ {a : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space →L[ℂ]
      (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space}
      {b : (O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space},
      (ω.hom D E).toCLM ∘L a = b ∘L (ω.hom D E).toCLM →
        (Ω.hom D E).toCLM ∘L a = b ∘L (Ω.hom D E).toCLM →
        ∀ v, z₀ (b v) = b (z₀ v) := fun {a b} h₁ h₂ v => by
    obtain ⟨w, rfl⟩ := W.surjective v
    refine (congrArg z₀ ((congrArg b (hW w).symm).trans
      ((DFunLike.congr_fun h₁ w).symm.trans (hW _)))).trans ?_
    refine (congrArg W' (W.symm_apply_apply _)).trans ((hW' _).symm.trans
      ((DFunLike.congr_fun h₂ w).trans ?_))
    exact congrArg b ((hW' w).trans (congrArg W' (W.symm_apply_apply w).symm))
  have hzl : ∀ x v, z (S.rep x v) = S.rep x (z v) := fun x v => u.injective <| by
    refine (hz _).trans ((congrArg z₀ (huL x v)).trans
      ((comm (comp_upper hu _ _ _) (comp_upper hu' _ _ _) _).trans ?_))
    exact (congrArg _ (hz v).symm).trans (huL x _).symm
  have hzr : ∀ y v, z ((S.right y).unop v) = (S.right y).unop (z v) := fun y v => u.injective <| by
    refine (hz _).trans ((congrArg z₀ (huR y v)).trans
      ((comm (comp_lower hl _ _ _) (comp_lower hl' _ _ _) _).trans ?_))
    exact (congrArg _ (hz v).symm).trans (huR y _).symm
  obtain ⟨c, hc⟩ := S.mem_range_rep (z.toContinuousLinearEquiv : S.space →L[ℂ] S.space)
    fun g hg => by
      obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
      exact ContinuousLinearMap.ext fun v => (hzr y v).symm
  have hcz : ∀ v, S.rep c v = z v := fun v => DFunLike.congr_fun hc v
  refine ⟨c, fun x => S.rep_injective <| ContinuousLinearMap.ext fun v => ?_,
    S.rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_, fun v => ?_⟩
  · rw [S.rep_mul_apply, S.rep_mul_apply, hcz, hcz, hzl]
  · rw [S.rep_mul_apply, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hcz, hcz, z.inner_map_map, map_one]
    rfl
  · obtain ⟨x, hx⟩ := u.surjective ((ω.hom D E).toCLM v)
    rw [← hx]
    refine (huL c x).symm.trans ((congrArg u (hcz x)).trans ((hz x).trans ?_))
    refine (congrArg z₀ (hx.trans (hW v))).trans ?_
    exact (congrArg W' (W.symm_apply_apply v)).trans (hW' v).symm

/-- **Natural isomorphisms differ from the positive ones by natural central unitaries.** -/
theorem exists_centralTurn (Ω : VacuumFusion O) : ∃ c : CentralTurn O,
    ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) v,
      (O.vacuum (O.comp D E)).sector.upper _ isUpper_standard (c.elt D E) ((ω.hom D E).toCLM v) =
        (Ω.hom D E).toCLM v := by
  choose c hc hu h using fun (A B C : FiniteNet) (D : Defect A B) (E : Defect B C) =>
    ω.exists_central Ω D E
  refine ⟨⟨fun {A B C} D E => c A B C D E, fun {A B C} D E => hc A B C D E,
    fun {A B C} D E => hu A B C D E,
    fun {A B C A₁ B₁ C₁ α β γ D D₁ E E₁ ε δ κ} hκ => ?_⟩, fun {A B C} D E => h A B C D E⟩
  let d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A₁, B₁, D₁⟩ := ⟨α, β, ε⟩
  let e : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B₁, C₁, E₁⟩ := ⟨β, γ, δ⟩
  let k : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶ ⟨A₁, C₁, O.comp D₁ E₁⟩ := ⟨α, γ, κ⟩
  have hv : IsVacuumMapOver O ε _ := O.isVacuumMap_vacuumFunctor d
  have hw : IsVacuumMapOver O δ _ := O.isVacuumMap_vacuumFunctor e
  have ht : IsVacuumMapOver O κ _ := O.isVacuumMap_vacuumFunctor k
  obtain ⟨X, hX⟩ := hv.exists_fusedMap hw
  have h₁ := ω.natural hκ hv hw ht hX
  have h₂ := vacuumFusion_comp_fusedMap Ω hκ hv hw ht hX
  obtain ⟨t', ht₁, -, htu, -⟩ := ht.exists_inverse
  obtain ⟨W, hW⟩ := ω.exists_unitary D E
  obtain ⟨huL, -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D₁ E₁)
  refine (O.standard (O.comp D₁ E₁)).rep_injective (ContinuousLinearMap.ext fun x => ?_)
  refine (O.vacuumIso (O.comp D₁ E₁)).injective ((huL _ x).trans (Eq.trans ?_ (huL _ x).symm))
  obtain ⟨y, hy⟩ := W.surjective (t' (O.vacuumIso (O.comp D₁ E₁) x))
  have hx : SectorHom.toCLM (O.vacuumFunctor.map k) ((ω.hom D E).toCLM y) =
      O.vacuumIso (O.comp D₁ E₁) x := (congrArg _ ((hW y).trans hy)).trans (ht₁ _)
  refine (congrArg _ hx.symm).trans ?_
  refine (DFunLike.congr_fun (htu _ isUpper_standard (c A B C D E)) _).symm.trans ?_
  refine (congrArg _ (h A B C D E y)).trans ((DFunLike.congr_fun h₂ y).symm.trans ?_)
  refine (h A₁ B₁ C₁ D₁ E₁ (X y)).symm.trans ?_
  exact congrArg _ ((DFunLike.congr_fun h₁ y).trans hx)

/-- **Any natural unitary isomorphisms of fused vacuum sectors are the positive ones** once the
identifications of horizontal fusions are changed by central unitaries. -/
theorem exists_turn : ∃ (c : CentralTurn O) (Ω : VacuumFusion (O.turn c)),
    ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C), Ω.hom D E = ω.hom D E := by
  obtain ⟨Ω⟩ := nonempty_vacuumFusion O
  obtain ⟨c, hc⟩ := ω.exists_centralTurn Ω
  obtain ⟨Ω'⟩ := nonempty_vacuumFusion (O.turn c)
  refine ⟨c, Ω', fun {A B C} D E => ((Ω'.isPositiveUnitary_iff D E (ω.hom D E)).1
    ⟨ω.boundary D E, ω.exists_unitary D E, fun R ξ η hR hξ hη => ?_⟩).symm⟩
  have h := (Ω.isPositiveUnitary D E).2.2 R ξ η hR hξ hη
  let y := (O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
    ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η)
  have e : (ω.hom D E).toCLM ((O.horizontal (O.vacuum D) (O.vacuum E)).sector.upper _
      isUpper_standard (c.elt D E) y) = (Ω.hom D E).toCLM y :=
    (DFunLike.congr_fun (comp_upper (ω.boundary D E).1 _ isUpper_standard (c.elt D E)) y).trans
      (hc D E y)
  exact (congrArg (fun z => (O.vacuumIso (O.comp D E)).symm z ∈
    (O.standard (O.comp D E)).cone) e).mpr h

/-- **The 3-category of conformal nets exists with any natural unitary isomorphisms `ω` of fused
vacuum sectors as its vertical identity expansions.** Its structure functors are those of the given
operations `O`. Its other cells are those of the source for the operations `O.turn c`, which differ
from `O` only in the identifications of horizontal fusions, by central unitaries, and whose positive
isomorphisms are `ω`. The framed field theories of finite nets (`exists_framedFieldTheory`) are for
all operations, so they exist for this 3-category too. -/
theorem exists_dicategory : ∃ (c : CentralTurn O) (T : SpatialTensor)
    (C : Dicategory ConcreteTwoCategory.smc.{1, 0}),
    (HasNetTensorCells T C.toCells ∧ HasNetOperations O C.toOperations) ∧
      IsNetsDicategory (O.turn c) C.toTransformations ∧
      (∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N) x y e,
        HEq x (⟨A, B, D⟩ : DefectObj) → HEq y (⟨B, N, E⟩ : DefectObj) →
          HEq (C.expandR x y e).hom (ω.hom D E) ∧ HEq (C.expandL x y e).hom (ω.hom D E)) ∧
      ∃ C' : Dicategory ConcreteTwoCategory.cat.{1, 0},
        C'.toTransformations = C.toTransformations.forget ∧ HasNetMorphisms C'.toCells := by
  obtain ⟨c, Ω, hΩ⟩ := ω.exists_turn
  obtain ⟨K, hK, hl, hr⟩ := exists_choices (O.turn c)
  let L : LawfulChoices := ⟨K, hl, hr⟩
  have h : IsNetsDicategory (O.turn c) L.dicategory.toTransformations :=
    hK ▸ isNetsDicategory L
  obtain ⟨T, hT⟩ := h.tensor
  refine ⟨c, T, L.dicategory, ⟨hT, hasNetOperations_turn c h.operations⟩, h,
    fun {A B N} D E x y e hx hy => ?_, L.dicategory.forget, rfl,
    HasNetCells.hasNetMorphisms h.operations.cells⟩
  have := heq_expand h.interchange Ω D E e hx hy
  rwa [hΩ] at this

end VacuumIsomorphism

end FieldTheoryResults.ConformalNets

end
