/-
Tests for the composition operations on morphisms.
-/
import Canon.FieldTheoryResults.ConformalNets.Composition
import Canon.ConformalNet.Adjunction.Sanity
import Canon.Lemmas.FurtherNotions.ConformalNets.HorizontalDetermined
import Canon.Lemmas.FurtherNotions.ConformalNets.PlaneFusion
import Canon.Lemmas.FurtherNotions.ConformalNets.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TwoPointExchange
import Canon.Models.ConformalNet.ConstantFusion
import Canon.Models.FurtherNotions.ConformalNets.SubsetHorizontal
import Canon.Models.FurtherNotions.ConformalNets.VacuumPresentations
import Canon.VonNeumann.BimoduleAdjunction

/-!
# Tests for the composition operations on morphisms

* Two isomorphisms of defects have exactly one fusion. Identities fuse to the identity; the exchange
  of the two lines of `ℂ²` fused with an identity on either side is that exchange and not the
  identity.
* A canonical unitary exists over isomorphisms and over nothing else; it is unique, respects
  composition and commutes with the conjugations. Over the exchange of the entries it is the
  exchange of the coordinates; the negative of the identity is none over the identity.
* Bimodule unitaries are those of unitary equivalence. On a standard form they are the central
  unitaries; the exchange of the coordinates of `ℂ²` is none.
* An identification of a horizontal fusion determines the fused sector, and between conformal nets
  and for defects the two halves of the circle are enough. It sees how each half is read. Over the
  net of functions of sets of points it glues two sets, and there the halves are not enough.
* Two maps that are linear over an isomorphism have exactly one fused operator, maps that are not
  have none, and there is none over a unitary that is not canonical. Over the identity it is the
  fused map of horizontal fusion.
* Over identity identifications the coherence maps are the unitors and the associator of
  bimodules. For all identifications they exist, are unique, unitary and natural, agree on the
  vacuum, and satisfy the unit laws and the pentagon. A unitary that is not one of bimodules reads
  no standard form and no fusion.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.CompositionTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet ConformalNet.Constant
open FurtherNotions FurtherNotions.ConformalNets FurtherNotions.PlaneFusion
open scoped InnerProductSpace ComplexOrder

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **Identities fuse to the identity.** -/
theorem isFusedIso_id {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C}
    {F : BicolouredNet A C} (φ : BicolouredNet.Fusion D E F) :
    IsFusedIso φ φ (DefectIsoOver.id D) (DefectIsoOver.id E) (DefectIsoOver.id F) :=
  fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The exchange fused with an identity is the exchange.** -/
theorem isFusedIso_swap (S : StandardForm Exchange.alg.alg) :
    IsFusedIso (LineFusion.twoPointFusion S) (LineFusion.twoPointFusion S) LineFusion.exchangeOver
      (DefectIsoOver.id LineTensor.line) LineFusion.exchangeOver :=
  fun _ => ⟨fun _ => rfl, LineFusion.diagPower_unitHom⟩

/-- The identity is no fusion of the exchange with an identity. -/
theorem not_isFusedIso_swap (S : StandardForm Exchange.alg.alg) :
    ¬IsFusedIso (LineFusion.twoPointFusion S) (LineFusion.twoPointFusion S) LineFusion.exchangeOver
      (DefectIsoOver.id LineTensor.line) (DefectIsoOver.id LineTensor.twoPoint) := fun h =>
  Plane.swap_first_ne (congrArg Subtype.val
    ((h BiInterval.standard).1 (⟨Plane.first, Plane.first_mem_diag⟩ : Exchange.alg.Elements)).symm)

/-- **An identity fused with the exchange is the exchange.** -/
theorem isFusedIso_swap_right :
    IsFusedIso VacuumPresentations.fusionDiag VacuumPresentations.fusionDiag
      (DefectIsoOver.id lineDefect) swapIso.over swapIso.over :=
  fun _ => ⟨fun x => by
    show swap.toStarAlgHom (coeff x • 1) = coeff x • 1
    rw [map_smul, map_one], fun _ => rfl⟩

/-- The identity is no fusion of an identity with the exchange. -/
theorem not_isFusedIso_swap_right :
    ¬IsFusedIso VacuumPresentations.fusionDiag VacuumPresentations.fusionDiag
      (DefectIsoOver.id lineDefect) swapIso.over (DefectIsoOver.id diag) := fun h =>
  swap_firstProjection_ne ((h BiInterval.standard).2 firstProjection).symm

/-- **Two isomorphisms of defects have exactly one fusion.** -/
theorem existsUnique_isFusedIso {A B C A' B' C' : Net} (hB : B.IsConformal)
    {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
    {D' : BicolouredNet A' B'} {E' : BicolouredNet B' C'} {F' : BicolouredNet A' C'}
    (φ : BicolouredNet.Fusion D E F) (φ' : BicolouredNet.Fusion D' E' F') {α : NetIso A A'}
    {β : NetIso B B'} {γ : NetIso C C'} (δ : DefectIsoOver α β D D')
    (ε : DefectIsoOver β γ E E') : ∃! κ : DefectIsoOver α γ F F', IsFusedIso φ φ' δ ε κ :=
  existsUnique_fusedIso hB φ φ' δ ε

/-- A fusion of two isomorphisms is the identity only if the first fixes the images of the first
defect. -/
theorem isFusedIso_self_left {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C}
    {F : BicolouredNet A C} (φ : BicolouredNet.Fusion D E F)
    {δ : DefectIsoOver (NetIso.id A) (NetIso.id B) D D}
    {ε : DefectIsoOver (NetIso.id B) (NetIso.id C) E E}
    (h : IsFusedIso φ φ δ ε (DefectIsoOver.id F)) (I : BiInterval)
    (x : (D.alg I.leftPart).Elements) : φ.left I (δ.hom I.leftPart x) = φ.left I x :=
  ((h I).1 x).symm

section CanonicalUnitaries

variable {M N P : VonNeumannAlgCat.{0}}

/-- **An isomorphism has exactly one canonical unitary**, and no other map has one. -/
theorem existsUnique_isCanonicalUnitary_iff (S : StandardForm M.alg) (S' : StandardForm N.alg)
    (σ : NormalStarAlgHom M.alg N.alg) :
    (∃! U, IsCanonicalUnitary S S' σ U) ↔ Function.Bijective σ.toStarAlgHom := by
  refine ⟨fun ⟨U, hU, _⟩ => bijective_of_isCanonicalUnitary hU, fun hσ => ?_⟩
  obtain ⟨U, hU⟩ := exists_isCanonicalUnitary S S' σ hσ
  exact ⟨U, hU, fun V hV => hV.unique hσ hU⟩

/-- **Canonical unitaries respect identities and composition.** -/
theorem isCanonicalUnitary_comp {S : StandardForm M.alg} {S' : StandardForm N.alg}
    {S'' : StandardForm P.alg} {σ : NormalStarAlgHom M.alg N.alg}
    {τ : NormalStarAlgHom N.alg P.alg} {U : S.space ≃ₗᵢ[ℂ] S'.space}
    {V : S'.space ≃ₗᵢ[ℂ] S''.space} (hU : IsCanonicalUnitary S S' σ U)
    (hV : IsCanonicalUnitary S' S'' τ V) :
    IsCanonicalUnitary S S (NormalStarAlgHom.id M.alg) (LinearIsometryEquiv.refl ℂ _) ∧
      IsCanonicalUnitary S S'' (τ.comp σ) (U.trans V) :=
  ⟨isCanonicalUnitary_id S, hU.trans hV⟩

/-- **A canonical unitary commutes with the conjugations**, so it carries right actions to right
actions. -/
theorem isCanonicalUnitary_map_conj {S : StandardForm M.alg} {S' : StandardForm N.alg}
    {σ : NormalStarAlgHom M.alg N.alg} {U : S.space ≃ₗᵢ[ℂ] S'.space}
    (h : IsCanonicalUnitary S S' σ U) (v : S.space) (y : M.Elements) :
    U (S.J v) = S'.J (U v) ∧ U ((S.right y).unop v) = (S'.right (σ y)).unop (U v) :=
  ⟨h.map_J v, h.right y v⟩

/-- **The exchange of coordinates is canonical over the exchange of entries.** -/
theorem isCanonicalUnitary_swap :
    IsCanonicalUnitary (M := Exchange.alg) (N := Exchange.alg) Plane.diagStandard
      Plane.diagStandard exchangeHom exchange := by
  refine ⟨exchange_rep, fun ξ => ?_⟩
  have h : ∀ ζ : Plane.Space, (∀ i, 0 ≤ ζ i) ↔ ∀ i, 0 ≤ exchange ζ i := fun ζ => by
    simp [exchange_apply, Fin.forall_fin_two, and_comm]
  exact h ξ

/-- The negative of the identity is no canonical unitary. -/
theorem not_isCanonicalUnitary_neg :
    ¬IsCanonicalUnitary (M := ⟨ℂ, scalar⟩) (N := ⟨ℂ, scalar⟩) standard standard
      (NormalStarAlgHom.id scalar) (LinearIsometryEquiv.neg ℂ) := fun h => by
  have h1 : (show standard.space from (1 : ℂ)) ∈ standard.cone := zero_le_one (α := ℂ)
  have h2 : (0 : ℂ) ≤ -1 := (h.2 _).1 h1
  exact absurd h2 (by norm_num [Complex.le_def])

end CanonicalUnitaries

section BimoduleUnitaries

/-- **Unitary equivalence is a bimodule unitary.** -/
theorem isUnitarilyEquivalent_iff {M N : VonNeumannAlgCat.{0}} (X Y : Bimodule M.alg N.alg) :
    X.IsUnitarilyEquivalent Y ↔ ∃ U, IsBimoduleUnitary X Y U :=
  Iff.rfl

/-- **The unitaries of a standard bimodule are the central unitaries.** -/
theorem isBimoduleUnitary_standard_iff {M : VonNeumannAlgCat.{0}} (S : StandardForm M.alg)
    (U : S.space ≃ₗᵢ[ℂ] S.space) :
    IsBimoduleUnitary (M := M) (N := M) S.toBimodule S.toBimodule U ↔
      ∃ z : M.Elements, (∀ x, x * z = z * x) ∧ ∀ v, U v = S.rep z v := by
  refine ⟨fun h => ?_, fun ⟨z, hz, hU⟩ => ⟨fun x v => ?_, fun y v => ?_⟩⟩
  · obtain ⟨z, hz⟩ := ConnesFusion.exists_rep_eq (S := S)
      ⟨(U.toContinuousLinearEquiv : S.space →L[ℂ] S.space),
        StandardForm.mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => h.2 y v⟩
    have hU : ∀ v, U v = S.rep z v := fun v => (DFunLike.congr_fun hz v).symm
    refine ⟨z, fun x => S.rep_injective (ContinuousLinearMap.ext fun v => ?_), hU⟩
    rw [map_mul, map_mul]
    exact (congrArg (S.rep x) (hU v)).symm.trans ((h.1 x v).symm.trans (hU _))
  · refine (hU _).trans (Eq.trans ?_ (congrArg (S.rep x) (hU v)).symm)
    exact DFunLike.congr_fun ((map_mul S.rep z x).symm.trans
      ((congrArg S.rep (hz x).symm).trans (map_mul S.rep x z))) v
  · refine (hU _).trans (Eq.trans ?_ (congrArg (S.right y).unop (hU v)).symm)
    exact DFunLike.congr_fun (S.toBimodule.left_right_comm z y) v

/-- Bimodule unitaries respect identities, inverses and composition. -/
theorem isBimoduleUnitary_groupoid {M N : VonNeumannAlgCat.{0}} {X Y Z : Bimodule M.alg N.alg}
    {U : X.space ≃ₗᵢ[ℂ] Y.space} {V : Y.space ≃ₗᵢ[ℂ] Z.space} (hU : IsBimoduleUnitary X Y U)
    (hV : IsBimoduleUnitary Y Z V) :
    IsBimoduleUnitary X X (LinearIsometryEquiv.refl ℂ _) ∧ IsBimoduleUnitary Y X U.symm ∧
      IsBimoduleUnitary X Z (U.trans V) :=
  ⟨isBimoduleUnitary_refl X, isBimoduleUnitary_symm hU, isBimoduleUnitary_trans hU hV⟩

/-- The exchange of coordinates is no unitary of the standard bimodule of `ℂ²`. -/
theorem not_isBimoduleUnitary_swap :
    ¬IsBimoduleUnitary (M := Exchange.alg) (N := Exchange.alg) bimodule
      bimodule exchange := fun h =>
  not_exchange_comm (h.1 Exchange.firstElement)

/-- The identity is no unitary of the bimodules of two plane sectors whose halves are read
differently. -/
theorem not_isBimoduleUnitary_twisted :
    ¬IsBimoduleUnitary (LineTensor.planeSector false false).firstBimodule
      (LineTensor.planeSector true true).firstBimodule
      (LinearIsometryEquiv.refl ℂ Plane.Space) := fun h =>
  Plane.swap_first_ne (ContinuousLinearMap.ext fun ξ =>
    (h.1 (⟨Plane.first, Plane.first_mem_diag⟩ : Exchange.alg.Elements) ξ).symm)

/-- The identity is no unitary from the plane to the plane with the exchanged right action: both
actions count. -/
theorem not_isBimoduleUnitary_turned :
    ¬IsBimoduleUnitary (M := Exchange.alg) (N := Exchange.alg) bimodule turned
      (LinearIsometryEquiv.refl ℂ Plane.Space) := fun h =>
  Plane.swap_first_ne (ContinuousLinearMap.ext fun v => (h.2 Exchange.firstElement v).symm)

end BimoduleUnitaries

section HorizontalFusions

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ : BicolouredNet A C}

/-- **A horizontal fusion is a sector with an identification of one.** -/
theorem isHorizontalFusion_iff (φ : BicolouredNet.Fusion D₁ D₂ F₁)
    (ψ : BicolouredNet.Fusion E₁ E₂ F₂) (H : Sector D₁ E₁) (K : Sector D₂ E₂) (L : Sector F₁ F₂) :
    Sector.IsHorizontalFusion φ ψ H K L ↔
      ∃ (G : Sector.Gluing H K) (U : G.space ≃ₗᵢ[ℂ] L.space),
        IsHorizontalFusionUnitary φ ψ L G U :=
  ⟨fun ⟨G, U, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨G, U, h₁, h₂, h₃, h₄, h₅, h₆⟩, fun ⟨G, U, h⟩ =>
    ⟨G, U, h.white, h.black, h.upper_first, h.upper_second, h.lower_first, h.lower_second⟩⟩

/-- **Between conformal nets and for defects the two halves of the circle are enough**: their actions
determine those of all intervals. -/
theorem isHorizontalFusionUnitary_iff_isRealisedBy (hA : A.IsConformal) (hC : C.IsConformal)
    (hD₁ : D₁.IsDefect) (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect)
    {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁}
    {K : Sector D₂ E₂} {L : Sector F₁ F₂} {G : Sector.Gluing H K} {U : G.space ≃ₗᵢ[ℂ] L.space} :
    IsHorizontalFusionUnitary φ ψ L G U ↔ IsRealisedBy φ ψ G L U :=
  ⟨fun h => h.halves, fun h => isHorizontalFusionUnitary_of_halves h hA hC hD₁ hD₂ hE₁ hE₂⟩

/-- **The glued space determines the fused sector**, for all nets: two sectors identified with it are
isomorphic. -/
theorem isHorizontalFusionUnitary_determined {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L L' : Sector F₁ F₂}
    {G : Sector.Gluing H K} {U : G.space ≃ₗᵢ[ℂ] L.space} {U' : G.space ≃ₗᵢ[ℂ] L'.space}
    (h : IsHorizontalFusionUnitary φ ψ L G U) (h' : IsHorizontalFusionUnitary φ ψ L' G U') :
    ∃ f : Sector.Hom L L', ∀ v, f.toCLM (U v) = U' v :=
  exists_horizontalComparison h h'

/-- The line fused horizontally with itself is the line, by the identity. -/
theorem isHorizontalFusionUnitary_line :
    IsHorizontalFusionUnitary lineFusion lineFusion (lineSector ℂ)
      (⟨standard, lineRight _⟩ : Sector.Gluing (lineSector ℂ) (lineSector ℂ))
      (LinearIsometryEquiv.refl ℂ _) where
  white _ _ x ξ ξ' η h := (lineRight _).left_tmul x ξ ξ' η h
  black _ _ y ξ η := (lineRight _).tmul_right y ξ η
  upper_first _ _ x ξ ξ' η h := (lineRight _).left_tmul x ξ ξ' η h
  upper_second _ _ y ξ η := (lineRight _).tmul_right y ξ η
  lower_first _ _ x ξ ξ' η h := (lineRight _).left_tmul x ξ ξ' η h
  lower_second _ _ y ξ η := (lineRight _).tmul_right y ξ η

/-- **Both halves of the first sector count**: `ℂ²` fused with the line is `ℂ²` by the identity, and
it is no `ℂ²` where one half is read through the exchange. -/
theorem isHorizontalFusionUnitary_plane_iff (S : StandardForm Exchange.alg.alg)
    (upper lower : Bool) :
    IsHorizontalFusionUnitary (LineFusion.twoPointFusion S) (LineFusion.twoPointFusion S)
        (LineTensor.planeSector upper lower)
        (⟨standard, LineFusion.lineRight _⟩ :
          Sector.Gluing (LineTensor.planeSector false false) ZeroDefect.lineSector₀)
        (LinearIsometryEquiv.refl ℂ Plane.Space) ↔ upper = false ∧ lower = false := by
  let p : Exchange.alg.Elements := ⟨Plane.first, Plane.first_mem_diag⟩
  let G : Sector.Gluing (LineTensor.planeSector false false) ZeroDefect.lineSector₀ :=
    ⟨standard, LineFusion.lineRight _⟩
  have h₀ : IsHorizontalFusionUnitary (LineFusion.twoPointFusion S) (LineFusion.twoPointFusion S)
      (LineTensor.planeSector false false) G (LinearIsometryEquiv.refl ℂ Plane.Space) := by
    have h₁ : ∀ a : Plane.Space →L[ℂ] Plane.Space, G.ActsOnFirst a a := fun a ξ ξ' η h =>
      (a.map_smul (show ℂ from η) (ξ.1 (show standard.space from (1 : ℂ)))).trans
        (congrArg ((show ℂ from η) • ·) (DFunLike.congr_fun h _).symm)
    have h₂ : ∀ (y : scalarAlgebra.Elements) ξ η,
        LineTensor.plane false (Exchange.unitMap _ y) (G.product.tmul ξ η) =
          G.product.tmul ξ (((ofSpace ℂ).right y).unop η) := fun y ξ η =>
      (congrArg (fun T : Plane.Space →L[ℂ] Plane.Space => T (G.product.tmul ξ η))
        (LineTensor.apply_unitMap (LineTensor.plane false) y)).trans (G.product.tmul_right y ξ η)
    exact ⟨fun _ _ _ => h₁ _, fun _ _ y ξ η => G.product.tmul_right y ξ η, fun _ _ _ => h₁ _,
      fun _ _ => h₂, fun _ _ _ => h₁ _, fun _ _ => h₂⟩
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact h₀⟩
  obtain ⟨f, hf⟩ := isHorizontalFusionUnitary_determined h h₀
  have hf' : f.toCLM = ContinuousLinearMap.id ℂ Plane.Space := ContinuousLinearMap.ext hf
  constructor
  · cases upper
    · rfl
    · have e := f.comm_upper _ BiInterval.isUpper_standard p
      rw [hf'] at e
      exact (Plane.swap_first_ne e).elim
  · cases lower
    · rfl
    · have e := f.comm_lower _ BiInterval.isLower_standard_reverse p
      rw [hf'] at e
      exact (Plane.swap_first_ne e).elim

/-- **Both halves of the second sector count**: the line fused with `ℂ²` is `ℂ²` by the identity,
and it is no `ℂ²` where one half is read through the exchange. -/
theorem isHorizontalFusionUnitary_second :
    let G : Sector.Gluing (lineSector ℂ) diagSector := ⟨standard, VacuumPresentations.lineLeft _⟩
    IsHorizontalFusionUnitary VacuumPresentations.fusionDiag VacuumPresentations.fusionDiag
        diagSector G (LinearIsometryEquiv.refl ℂ Plane.Space) ∧
      ¬IsHorizontalFusionUnitary VacuumPresentations.fusionDiag VacuumPresentations.fusionDiag
        (diagSector.congrUpper swapIso.over) G (LinearIsometryEquiv.refl ℂ Plane.Space) ∧
      ¬IsHorizontalFusionUnitary VacuumPresentations.fusionDiag VacuumPresentations.fusionDiag
        (diagSector.congrLower swapIso.over) G (LinearIsometryEquiv.refl ℂ Plane.Space) := by
  have h₀ := (VacuumPresentations.lineDiag).isHorizontalFusionUnitary
  refine ⟨h₀, fun h => swap_firstProjection_ne (Subtype.ext ?_),
    fun h => swap_firstProjection_ne (Subtype.ext ?_)⟩
  · obtain ⟨f, hf⟩ := isHorizontalFusionUnitary_determined h h₀
    have e := f.comm_upper _ BiInterval.isUpper_standard firstProjection
    rwa [show f.toCLM = ContinuousLinearMap.id ℂ Plane.Space from ContinuousLinearMap.ext hf] at e
  · obtain ⟨f, hf⟩ := isHorizontalFusionUnitary_determined h h₀
    have e := f.comm_lower _ BiInterval.isLower_standard_reverse firstProjection
    rwa [show f.toCLM = ContinuousLinearMap.id ℂ Plane.Space from ContinuousLinearMap.ext hf] at e

section Subsets

open ConformalNet.SubsetNet Diagonal Subsets

/-- **Over the net of functions of sets of points**, where the gluing interval carries a large
algebra, the vacuum sector of the identity defect fuses with itself to the functions of two sets
that agree on that interval. -/
theorem isHorizontalFusionUnitary_doubled :
    IsHorizontalFusionUnitary fusion fusion doubled gluing (LinearIsometryEquiv.refl ℂ _) :=
  ⟨fun J _ => actsOnFirst_pullHom (pull J (whiteMap id)),
    fun J _ => actsOnSecond_pullHom (pull J (blackMap id)),
    fun _ _ => actsOnFirst_pairAt fun _ _ => rfl, fun _ _ => actsOnSecond_pairAt _,
    fun _ _ => actsOnFirst_pairAt fun _ _ => rfl, fun _ _ => actsOnSecond_pairAt _⟩

/-- The two halves of the circle act on the sector `marked` as on the fusion. -/
theorem isRealisedBy_marked :
    IsRealisedBy fusion fusion gluing marked (LinearIsometryEquiv.refl ℂ _) :=
  have h : ∀ x > (-1 : ℝ), (if x = -1 then 0 else lowerMap id id x) = lowerMap id id x :=
    fun _ hx => if_neg hx.ne'
  ⟨actsOnFirst_pairAt h, actsOnSecond_pairAt _, actsOnFirst_pairAt h, actsOnSecond_pairAt _⟩

/-- **All intervals are prescribed, and not the two halves alone**: a sector on which the point
between the white quarters acts differently is no horizontal fusion. -/
theorem not_isHorizontalFusionUnitary_marked :
    ¬IsHorizontalFusionUnitary fusion fusion marked gluing (LinearIsometryEquiv.refl ℂ _) :=
  fun h => by
  let J : Interval := ⟨-3 / 2, -1 / 2, by norm_num⟩
  have hJ : J.IsWhite := ⟨by norm_num [J], by norm_num [J]⟩
  obtain ⟨x, hx⟩ := exists_pointFunction J (-1)
  obtain ⟨c, hc⟩ := pairOfFibre_surjective
    (({⟨0, zero_mem_oriented _⟩} : Set (Point (BiInterval.leftPart BiInterval.standard).oriented)),
      (∅ : Set (Point (BiInterval.rightPart BiInterval.standard).oriented)))
  have h₀ : (0 : ℝ) ∈ points c.1.1 := zero_mem_points_pullLower (I := BiInterval.standard.leftPart).1
    (by rw [show pullLower id id BiInterval.standard.leftPart c.1.1 = _ from congrArg Prod.fst hc]
        exact ⟨_, rfl, rfl⟩)
  obtain ⟨f, hf⟩ := isHorizontalFusionUnitary_determined h isHorizontalFusionUnitary_doubled
  have e : toOp (pullHom (fun c : Glued => pull J (fun x => if x = -1 then 0 else whiteMap id x)
      c.1.1) x) (lp.single 2 c (1 : ℂ)) =
        toOp (pullHom (fun c : Glued => pull J (whiteMap id) c.1.1) x) (lp.single 2 c (1 : ℂ)) :=
    (hf _).symm.trans ((DFunLike.congr_fun (f.comm_white J hJ x) _).trans (congrArg _ (hf _)))
  have e' := congrArg (fun v : lp (fun _ : Glued => ℂ) 2 => v c) e
  have h₁ : (-1 : ℝ) ∈ points (pull J (fun x => if x = -1 then 0 else whiteMap id x) c.1.1) :=
    ⟨⟨-1, by norm_num [J]⟩, show (if (-1 : ℝ) = -1 then 0 else whiteMap id (-1)) ∈ points c.1.1 by
      rwa [if_pos rfl], rfl⟩
  have h₂ : (-1 : ℝ) ∉ points (pull J (whiteMap id) c.1.1) := by
    rintro ⟨y, ⟨z, -, hz⟩, hy⟩
    have hz' : (-1 : ℝ) < z := z.2.1
    rw [hz, hy, whiteMap, if_pos le_rfl] at hz'
    norm_num at hz'
  simp only [toOp_apply, entry_pullHom, hx, Set.indicator_of_mem h₁, Set.indicator_of_notMem h₂,
    one_mul, zero_mul, lp.single_apply_self] at e'
  exact one_ne_zero e'

end Subsets

end HorizontalFusions

section FusedOperators

variable {M M' M'' N N' N'' P P' P'' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
  {S' : StandardForm N'.alg} {S'' : StandardForm N''.alg} {X : Bimodule M.alg N.alg}
  {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
  {X'' : Bimodule M''.alg N''.alg} {Y'' : Bimodule N''.alg P''.alg}

/-- **Over the identity the fused operator is the fused map of horizontal fusion.** -/
theorem isFusedMap_iff {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {H H' : Sector D₁ E₁} {K K' : Sector D₂ E₂} (f : Sector.Hom H H') (g : Sector.Hom K K')
    (G : Sector.Gluing H K)
    (R : RelativeTensorProduct G.std H'.firstBimodule K'.secondBimodule)
    (T : G.space →L[ℂ] R.toBimodule.space) :
    Sector.Gluing.IsFusedMap f g G R T ↔
      IsFusedOperator (N := B.alg gluingInterval) (N' := B.alg gluingInterval)
        (NormalStarAlgHom.id _) G.product R (LinearIsometryEquiv.refl ℂ _) f.toCLM g.toCLM T :=
  ⟨fun h => isFusedOperator_of_linear (fun _ => f.comm_black _ _ _) (fun _ => g.comm_white _ _ _)
      fun ξ ξ' η hξ => h ξ ξ' η (ContinuousLinearMap.ext hξ),
    fun h ξ ξ' η hξ => h.map_tmul ξ ξ' η fun v => congrArg (fun u => u v) hξ⟩

/-- **Two maps that are linear over an isomorphism have exactly one fused operator.** -/
theorem existsUnique_fusedOperator (R : RelativeTensorProduct S X Y)
    (R' : RelativeTensorProduct S' X' Y') {σ : NormalStarAlgHom N.alg N'.alg}
    {W : S.space ≃ₗᵢ[ℂ] S'.space} (hW : IsCanonicalUnitary S S' σ W)
    {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    (hf : ∀ n, f ∘L (X.right n).unop = (X'.right (σ n)).unop ∘L f)
    (hg : ∀ n, g ∘L Y.left n = Y'.left (σ n) ∘L g) :
    ∃! T : R.toBimodule.space →L[ℂ] R'.toBimodule.space, IsFusedOperator σ R R' W f g T :=
  existsUnique_isFusedOperator R R' hW hf hg

variable {R : RelativeTensorProduct S X Y} {R' : RelativeTensorProduct S' X' Y'}
  {R'' : RelativeTensorProduct S'' X'' Y''} {σ : NormalStarAlgHom N.alg N'.alg}
  {W : S.space ≃ₗᵢ[ℂ] S'.space} {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
  {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}

/-- **Fused operators respect identities and composition.** -/
theorem isFusedOperator_comp (hT : IsFusedOperator σ R R' W f g T)
    {τ : NormalStarAlgHom N'.alg N''.alg} {V : S'.space ≃ₗᵢ[ℂ] S''.space}
    {f' : X'.space →L[ℂ] X''.space} {g' : Y'.space →L[ℂ] Y''.space}
    {T' : R'.toBimodule.space →L[ℂ] R''.toBimodule.space}
    (hT' : IsFusedOperator τ R' R'' V f' g' T') :
    IsFusedOperator (NormalStarAlgHom.id N.alg) R R (LinearIsometryEquiv.refl ℂ _)
        (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) ∧
      IsFusedOperator (τ.comp σ) R R'' (W.trans V) (f' ∘L f) (g' ∘L g) (T' ∘L T) :=
  ⟨isFusedOperator_id R, hT.comp hT'⟩

/-- **A fused operator commutes with the outer actions** as its two parts do, and it is isometric
when they are. -/
theorem isFusedOperator_outer (hT : IsFusedOperator σ R R' W f g T) :
    (∀ m m', f ∘L X.left m = X'.left m' ∘L f →
        T ∘L R.toBimodule.left m = R'.toBimodule.left m' ∘L T) ∧
      (∀ z z', g ∘L (Y.right z).unop = (Y'.right z').unop ∘L g →
        T ∘L (R.toBimodule.right z).unop = (R'.toBimodule.right z').unop ∘L T) ∧
      ((∀ u v, ⟪f u, f v⟫_ℂ = ⟪u, v⟫_ℂ) → (∀ u v, ⟪g u, g v⟫_ℂ = ⟪u, v⟫_ℂ) →
        ∀ v, ‖T v‖ = ‖v‖) :=
  ⟨fun _ _ => hT.comp_left, fun _ _ => hT.comp_right, fun hf hg => hT.norm_apply hf hg⟩

/-- On the plane, multiplications by two elements of `ℂ²` fuse to the multiplication by their
product. -/
theorem isFusedOperator_plane (m n : Exchange.alg.Elements) :
    IsFusedOperator (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
      (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) (NormalStarAlgHom.id _) product
      product (LinearIsometryEquiv.refl ℂ _) (Plane.diagStandard.rep m) (Plane.diagStandard.rep n)
      (Plane.diagStandard.rep (m * n)) := by
  refine isFusedOperator_of_linear
    (fun k => congrArg Plane.diagStandard.rep (Plane.diag_mul_comm m k))
    (fun k => congrArg Plane.diagStandard.rep (Plane.diag_mul_comm n k))
    fun ξ ξ' η h => Eq.trans ?_ (h (Plane.diagStandard.rep n η)).symm
  exact congrArg (Plane.diagStandard.rep m)
    (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 n) η).symm

/-- The exchange of the coordinates, fused with itself over the exchange of the entries, is again
that exchange. -/
theorem isFusedOperator_swap :
    IsFusedOperator (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
      (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) exchangeHom product product
      exchange
      (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space)
      (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space)
      (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space) where
  bijective := bijective_exchangeHom
  isCanonicalUnitary := isCanonicalUnitary_swap
  first_linear n := ContinuousLinearMap.ext (exchange_rep n)
  second_linear n := ContinuousLinearMap.ext (exchange_rep n)
  map_tmul _ _ η h := (h η).symm

/-- A map that does not commute with the algebra has no fused operator, as the first map. -/
theorem not_isFusedOperator_first (T : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsFusedOperator (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
      (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) (NormalStarAlgHom.id _) product
      product (LinearIsometryEquiv.refl ℂ _)
      (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space)
      (ContinuousLinearMap.id ℂ _) T := fun h =>
  not_exchange_comm (DFunLike.congr_fun (h.first_linear Exchange.firstElement))

/-- It has none as the second map, also when the first map is zero. -/
theorem not_isFusedOperator_second (T : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsFusedOperator (M := Exchange.alg) (M' := Exchange.alg) (N := Exchange.alg)
      (N' := Exchange.alg) (P := Exchange.alg) (P' := Exchange.alg) (NormalStarAlgHom.id _) product
      product (LinearIsometryEquiv.refl ℂ _) (0 : Plane.Space →L[ℂ] Plane.Space)
      (exchange.toContinuousLinearEquiv : Plane.Space →L[ℂ] Plane.Space) T := fun h =>
  not_exchange_comm (DFunLike.congr_fun (h.second_linear Exchange.firstElement))

/-- Over the negative of the identity of the line, which is not canonical, two identities have no
fused operator. -/
theorem not_isFusedOperator_neg (T : ℂ →L[ℂ] ℂ) :
    ¬IsFusedOperator (M := ⟨ℂ, scalar⟩) (M' := ⟨ℂ, scalar⟩) (N := ⟨ℂ, scalar⟩)
      (N' := ⟨ℂ, scalar⟩) (P := ⟨ℂ, scalar⟩) (P' := ⟨ℂ, scalar⟩) (NormalStarAlgHom.id _)
      (LineFusion.lineRight (ofSpace ℂ)) (LineFusion.lineRight (ofSpace ℂ))
      (LinearIsometryEquiv.neg ℂ) (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ) T :=
  fun h => not_isCanonicalUnitary_neg h.isCanonicalUnitary

end FusedOperators

section Units

variable {M N P : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}

/-- **Over the identity the top identity is the left unitor.** -/
theorem isLeftUnitor_iff {Y : Bimodule N.alg P.alg} (R : RelativeTensorProduct S S.toBimodule Y)
    (i : R.toBimodule ≅ Y) :
    IsTopIdentity (X := S.toBimodule) (LinearIsometryEquiv.refl ℂ _) R i.hom.toCLM ↔
      Bimodule.IsLeftUnitor R i := by
  refine ⟨fun h n η => h.map_tmul _ n η fun _ => rfl,
    fun h => ⟨isBimoduleUnitary_refl _, fun ξ n η hξ => ?_⟩⟩
  obtain ⟨ξ, hmem⟩ := ξ
  obtain rfl : ξ = S.rep n := ContinuousLinearMap.ext hξ
  exact h n η

/-- **Over the identity the bottom identity is the right unitor.** -/
theorem isRightUnitor_iff {X : Bimodule M.alg N.alg} (R : RelativeTensorProduct S X S.toBimodule)
    (i : R.toBimodule ≅ X) :
    IsBottomIdentity (Y := S.toBimodule) (LinearIsometryEquiv.refl ℂ _) R i.hom.toCLM ↔
      Bimodule.IsRightUnitor R i :=
  ⟨fun h => h.map_tmul, fun h => ⟨isBimoduleUnitary_refl _, h⟩⟩

/-- **For every identification of the standard form there is exactly one top identity**, and it is a
unitary of bimodules. -/
theorem exists_unitary_isTopIdentity_iff {X : Bimodule N.alg N.alg} (Y : Bimodule N.alg P.alg)
    {u : S.space ≃ₗᵢ[ℂ] X.space} (hu : IsBimoduleUnitary S.toBimodule X u)
    (R : RelativeTensorProduct S X Y) :
    ∃ U : R.toBimodule.space ≃ₗᵢ[ℂ] Y.space, IsBimoduleUnitary R.toBimodule Y U ∧
      ∀ i : R.toBimodule.space →L[ℂ] Y.space, IsTopIdentity u R i ↔
        i = (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] Y.space) :=
  exists_topIdentity Y hu R

/-- **For every identification of the standard form there is exactly one bottom identity**, and it
is a unitary of bimodules. -/
theorem exists_unitary_isBottomIdentity_iff (X : Bimodule M.alg N.alg) {Y : Bimodule N.alg N.alg}
    {u : S.space ≃ₗᵢ[ℂ] Y.space} (hu : IsBimoduleUnitary S.toBimodule Y u)
    (R : RelativeTensorProduct S X Y) :
    ∃ U : R.toBimodule.space ≃ₗᵢ[ℂ] X.space, IsBimoduleUnitary R.toBimodule X U ∧
      ∀ i : R.toBimodule.space →L[ℂ] X.space, IsBottomIdentity u R i ↔
        i = (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] X.space) :=
  exists_bottomIdentity X hu R

/-- **Top and bottom identity agree on the vacuum**: axiom [3-1]. -/
theorem isTopIdentity_eq_isBottomIdentity {X : Bimodule N.alg N.alg}
    {u : S.space ≃ₗᵢ[ℂ] X.space} {R : RelativeTensorProduct S X X}
    {i j : R.toBimodule.space →L[ℂ] X.space} (hi : IsTopIdentity u R i)
    (hj : IsBottomIdentity u R j) : i = j :=
  topIdentity_eq_bottomIdentity hi hj

/-- **The top identity is natural**, also in isomorphisms `σ` of the algebras: there `f` is the
canonical unitary between the standard forms. -/
theorem isTopIdentity_natural {N' P' : VonNeumannAlgCat.{0}} {S' : StandardForm N'.alg}
    {σ : NormalStarAlgHom N.alg N'.alg} {W : S.space ≃ₗᵢ[ℂ] S'.space} {X : Bimodule N.alg N.alg}
    {Y : Bimodule N.alg P.alg} {X' : Bimodule N'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
    {u : S.space ≃ₗᵢ[ℂ] X.space} {u' : S'.space ≃ₗᵢ[ℂ] X'.space} {R : RelativeTensorProduct S X Y}
    {R' : RelativeTensorProduct S' X' Y'} {i : R.toBimodule.space →L[ℂ] Y.space}
    {i' : R'.toBimodule.space →L[ℂ] Y'.space} (hi : IsTopIdentity u R i)
    (hi' : IsTopIdentity u' R' i') {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    (hf : ∀ v, f (u v) = u' (W v)) {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) : i' ∘L T = g ∘L i :=
  topIdentity_natural hi hi' hf hT

/-- **The bottom identity is natural**, also in isomorphisms `σ` of the algebras: there `g` is the
canonical unitary between the standard forms. -/
theorem isBottomIdentity_natural {M' N' : VonNeumannAlgCat.{0}} {S' : StandardForm N'.alg}
    {σ : NormalStarAlgHom N.alg N'.alg} {W : S.space ≃ₗᵢ[ℂ] S'.space} {X : Bimodule M.alg N.alg}
    {Y : Bimodule N.alg N.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg N'.alg}
    {u : S.space ≃ₗᵢ[ℂ] Y.space} {u' : S'.space ≃ₗᵢ[ℂ] Y'.space} {R : RelativeTensorProduct S X Y}
    {R' : RelativeTensorProduct S' X' Y'} {i : R.toBimodule.space →L[ℂ] X.space}
    {i' : R'.toBimodule.space →L[ℂ] X'.space} (hi : IsBottomIdentity u R i)
    (hi' : IsBottomIdentity u' R' i') {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    (hg : ∀ v, g (u v) = u' (W v)) {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) : i' ∘L T = f ∘L i :=
  bottomIdentity_natural hi hi' hg hT

/-- The identity is the top identity of the line. -/
theorem isTopIdentity_line :
    IsTopIdentity (N := ⟨ℂ, scalar⟩) (P := ⟨ℂ, scalar⟩) (X := standard.toBimodule) (Y := ofSpace ℂ)
      (LinearIsometryEquiv.refl ℂ _) (LineFusion.lineRight standard.toBimodule)
      (ContinuousLinearMap.id ℂ ℂ) := by
  refine ⟨isBimoduleUnitary_refl _, fun ξ n η h => ?_⟩
  show (show ℂ from η) • ξ.1 (show standard.space from (1 : ℂ)) =
    (n.1 : ℂ →L[ℂ] ℂ) 1 • (show ℂ from η)
  rw [h (show standard.space from (1 : ℂ))]
  show (show ℂ from η) * ((n.1 : ℂ →L[ℂ] ℂ) 1 * (1 : ℂ)) =
    (n.1 : ℂ →L[ℂ] ℂ) 1 * (show ℂ from η)
  rw [mul_one, mul_comm]

/-- The identity is the bottom identity of the line. -/
theorem isBottomIdentity_line :
    IsBottomIdentity (M := ⟨ℂ, scalar⟩) (N := ⟨ℂ, scalar⟩) (Y := standard.toBimodule)
      (LinearIsometryEquiv.refl ℂ _) (LineFusion.lineRight (ofSpace ℂ))
      (ContinuousLinearMap.id ℂ ℂ) :=
  ⟨isBimoduleUnitary_refl _, fun ξ v =>
    (map_smul ξ.1 _ _).symm.trans (congrArg ξ.1 (mul_one (show ℂ from v)))⟩

/-- **On the plane both are the identity**, and when the standard form is read through a unitary `p`
of `ℂ²`, both are multiplication by the inverse of `p`. -/
theorem isTopIdentity_plane {p q : Exchange.alg.Elements} (hpq : q * p = 1)
    (u : Plane.Space ≃ₗᵢ[ℂ] Plane.Space) (hu : ∀ v, u v = Plane.diagStandard.rep p v) :
    IsTopIdentity (N := Exchange.alg) (P := Exchange.alg) (X := bimodule)
        (Y := bimodule) u product (Plane.diagStandard.rep q) ∧
      IsBottomIdentity (M := Exchange.alg) (N := Exchange.alg) (X := bimodule)
        (Y := bimodule) u product (Plane.diagStandard.rep q) := by
  have hu' : IsBimoduleUnitary (M := Exchange.alg) (N := Exchange.alg) bimodule
      bimodule u :=
    (isBimoduleUnitary_standard_iff (M := Exchange.alg) Plane.diagStandard u).2
      ⟨p, fun x => Plane.diag_mul_comm x p, hu⟩
  have hq : ∀ v : Plane.Space, Plane.diagStandard.rep q (Plane.diagStandard.rep p v) = v := fun v =>
    DFunLike.congr_fun ((map_mul Plane.diagStandard.rep q p).symm.trans
      ((congrArg Plane.diagStandard.rep hpq).trans (map_one Plane.diagStandard.rep))) v
  refine ⟨⟨hu', fun ξ n η h => ?_⟩, ⟨hu', fun ξ v => ?_⟩⟩
  · exact (congrArg (Plane.diagStandard.rep q) ((h η).trans (hu _))).trans (hq _)
  · exact (congrArg (Plane.diagStandard.rep q) ((congrArg ξ.1 (hu v)).trans
      (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 p) v))).trans (hq _)

/-- The exchange of the coordinates reads no standard form, so it has no top identity. -/
theorem not_isTopIdentity_swap (i : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsTopIdentity (N := Exchange.alg) (P := Exchange.alg) (X := bimodule)
      (Y := bimodule) exchange product i := fun h =>
  not_isBimoduleUnitary_swap h.isBimoduleUnitary

/-- The plane with the exchanged right action is no standard form, so it has no bottom identity. -/
theorem not_isBottomIdentity_turned (i : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsBottomIdentity (M := Exchange.alg) (N := Exchange.alg) (X := bimodule)
      (Y := turned) (LinearIsometryEquiv.refl ℂ Plane.Space)
      turnedProduct i := fun h =>
  not_isBimoduleUnitary_turned h.isBimoduleUnitary

end Units

section Associators

variable {M N P Q : VonNeumannAlgCat.{0}} {S : StandardForm N.alg} {T : StandardForm P.alg}

/-- **Over identities the vertical associator is the associator of bimodules.** -/
theorem isAssociator_iff {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
    {Z : Bimodule P.alg Q.alg} (XY : RelativeTensorProduct S X Y)
    (YZ : RelativeTensorProduct T Y Z) (VZ : RelativeTensorProduct T XY.toBimodule Z)
    (XV : RelativeTensorProduct S X YZ.toBimodule) (a : VZ.toBimodule ≅ XV.toBimodule) :
    IsVerticalAssociator XY (LinearIsometryEquiv.refl ℂ _) YZ (LinearIsometryEquiv.refl ℂ _) VZ XV
        a.hom.toCLM ↔
      Bimodule.IsAssociator XY YZ VZ XV a := by
  refine ⟨fun h ξ η ζ => h.map_tmul ξ η _ ζ fun _ => rfl,
    fun h => ⟨isBimoduleUnitary_refl _, isBimoduleUnitary_refl _, fun ξ η θ ζ hθ => ?_⟩⟩
  have e : θ = T.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ) η :=
    Subtype.ext (ContinuousLinearMap.ext hθ)
  rw [e]
  exact h ξ η ζ

/-- **For all identifications of the two fusions there is exactly one associator**, and it is a
unitary of bimodules. -/
theorem exists_unitary_isVerticalAssociator_iff {X : Bimodule M.alg N.alg}
    {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg Q.alg} {V : Bimodule M.alg P.alg}
    {V' : Bimodule N.alg Q.alg} {XY : RelativeTensorProduct S X Y}
    {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
    {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space}
    (hu : IsBimoduleUnitary XY.toBimodule V u) (hw : IsBimoduleUnitary YZ.toBimodule V' w)
    (VZ : RelativeTensorProduct T V Z) (XV : RelativeTensorProduct S X V') :
    ∃ U : VZ.toBimodule.space ≃ₗᵢ[ℂ] XV.toBimodule.space,
      IsBimoduleUnitary VZ.toBimodule XV.toBimodule U ∧
        ∀ a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space,
          IsVerticalAssociator XY u YZ w VZ XV a ↔
            a = (U.toContinuousLinearEquiv : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space) :=
  exists_verticalAssociator hu hw VZ XV

/-- The identity is the associator of three lines. -/
theorem isVerticalAssociator_line :
    IsVerticalAssociator (M := ⟨ℂ, scalar⟩) (N := ⟨ℂ, scalar⟩) (P := ⟨ℂ, scalar⟩)
      (Q := ⟨ℂ, scalar⟩) (V := ofSpace ℂ) (V' := ofSpace ℂ) (LineFusion.lineRight (ofSpace ℂ))
      (LinearIsometryEquiv.refl ℂ _) (LineFusion.lineRight (ofSpace ℂ))
      (LinearIsometryEquiv.refl ℂ _) (LineFusion.lineRight (ofSpace ℂ))
      (LineFusion.lineRight (ofSpace ℂ)) (ContinuousLinearMap.id ℂ ℂ) := by
  refine ⟨isBimoduleUnitary_refl _, isBimoduleUnitary_refl _, fun ξ η θ ζ h => ?_⟩
  show (show ℂ from ζ) • θ.1 (show standard.space from (1 : ℂ)) =
    ((show ℂ from ζ) • (show ℂ from η.1 (show standard.space from (1 : ℂ)))) •
      ξ.1 (show standard.space from (1 : ℂ))
  rw [h (show standard.space from (1 : ℂ))]
  exact (smul_smul _ _ _)

/-- The exchange of the coordinates reads no fusion of the plane with itself, so there is no
associator over it. -/
theorem not_isVerticalAssociator_swap (a : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsVerticalAssociator (M := Exchange.alg) (N := Exchange.alg) (P := Exchange.alg)
      (Q := Exchange.alg) (V := bimodule) (V' := bimodule) product
      exchange product (LinearIsometryEquiv.refl ℂ _) product product a := fun h =>
  not_isBimoduleUnitary_swap h.first_isBimoduleUnitary

/-- The plane with the exchanged right action is no fusion of the plane with itself, so there is no
associator over it. -/
theorem not_isVerticalAssociator_turned (a : Plane.Space →L[ℂ] Plane.Space) :
    ¬IsVerticalAssociator (M := Exchange.alg) (N := Exchange.alg) (P := Exchange.alg)
      (Q := Exchange.alg) (V := bimodule) (V' := turned) product
      (LinearIsometryEquiv.refl ℂ _) product (LinearIsometryEquiv.refl ℂ Plane.Space) product
      turnedProduct a := fun h =>
  not_isBimoduleUnitary_turned h.second_isBimoduleUnitary

end Associators

section Coherence

variable {M N P Q : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}

/-- **The vertical associator is natural**, also in isomorphisms of the algebras: it carries
`(f ⊠ g) ⊠ h` to `f ⊠ (g ⊠ h)`. -/
theorem isVerticalAssociator_natural {T : StandardForm P.alg} {X : Bimodule M.alg N.alg}
    {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg Q.alg} {V : Bimodule M.alg P.alg}
    {V' : Bimodule N.alg Q.alg} {XY : RelativeTensorProduct S X Y}
    {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
    {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space}
    {M' N' P' Q' : VonNeumannAlgCat.{0}} {S' : StandardForm N'.alg}
    {T' : StandardForm P'.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
    {Z' : Bimodule P'.alg Q'.alg} {V₁ : Bimodule M'.alg P'.alg} {V₁' : Bimodule N'.alg Q'.alg}
    {XY' : RelativeTensorProduct S' X' Y'} {u' : XY'.toBimodule.space ≃ₗᵢ[ℂ] V₁.space}
    {YZ' : RelativeTensorProduct T' Y' Z'} {w' : YZ'.toBimodule.space ≃ₗᵢ[ℂ] V₁'.space}
    {VZ : RelativeTensorProduct T V Z} {XV : RelativeTensorProduct S X V'}
    {VZ' : RelativeTensorProduct T' V₁ Z'} {XV' : RelativeTensorProduct S' X' V₁'}
    {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    {a' : VZ'.toBimodule.space →L[ℂ] XV'.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a)
    (ha' : IsVerticalAssociator XY' u' YZ' w' VZ' XV' a')
    {σ : NormalStarAlgHom N.alg N'.alg} {τ : NormalStarAlgHom P.alg P'.alg}
    {W₁ : S.space ≃ₗᵢ[ℂ] S'.space} {W₂ : T.space ≃ₗᵢ[ℂ] T'.space} {f : X.space →L[ℂ] X'.space}
    {g : Y.space →L[ℂ] Y'.space} {h : Z.space →L[ℂ] Z'.space}
    {fg : XY.toBimodule.space →L[ℂ] XY'.toBimodule.space}
    {gh : YZ.toBimodule.space →L[ℂ] YZ'.toBimodule.space} {p : V.space →L[ℂ] V₁.space}
    {q : V'.space →L[ℂ] V₁'.space} {p_h : VZ.toBimodule.space →L[ℂ] VZ'.toBimodule.space}
    {f_q : XV.toBimodule.space →L[ℂ] XV'.toBimodule.space}
    (hfg : IsFusedOperator σ XY XY' W₁ f g fg) (hgh : IsFusedOperator τ YZ YZ' W₂ g h gh)
    (hp : ∀ v, p (u v) = u' (fg v)) (hq : ∀ v, q (w v) = w' (gh v))
    (hp_h : IsFusedOperator τ VZ VZ' W₂ p h p_h) (hf_q : IsFusedOperator σ XV XV' W₁ f q f_q) :
    a' ∘L p_h = f_q ∘L a :=
  verticalAssociator_natural ha ha' hfg hgh hp hq hp_h hf_q

/-- **Top identity and associator**: the top identity of `Y ⊠ Z` is that of `Y`, fused with `Z`. -/
theorem isVerticalAssociator_top {T : StandardForm P.alg} {X : Bimodule N.alg N.alg}
    {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg Q.alg} {V : Bimodule N.alg P.alg}
    {V' : Bimodule N.alg Q.alg} {XY : RelativeTensorProduct S X Y}
    {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
    {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space} {VZ : RelativeTensorProduct T V Z}
    {XV : RelativeTensorProduct S X V'} {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a) {u₀ : S.space ≃ₗᵢ[ℂ] X.space}
    {i : XY.toBimodule.space →L[ℂ] Y.space} (hi : IsTopIdentity u₀ XY i)
    {i' : XV.toBimodule.space →L[ℂ] V'.space} (hi' : IsTopIdentity u₀ XV i')
    {p : V.space →L[ℂ] Y.space} (hp : ∀ v, p (u v) = i v)
    {k : VZ.toBimodule.space →L[ℂ] YZ.toBimodule.space}
    (hk : IsFusedOperator (NormalStarAlgHom.id P.alg) VZ YZ (LinearIsometryEquiv.refl ℂ _) p
      (ContinuousLinearMap.id ℂ _) k) (v : VZ.toBimodule.space) : i' (a v) = w (k v) :=
  verticalAssociator_top ha hi hi' hp hk v

/-- **Triangle**: in the middle of a fusion of three, bottom and top identity agree. -/
theorem isVerticalAssociator_triangle {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg N.alg}
    {Z : Bimodule N.alg Q.alg} {V : Bimodule M.alg N.alg} {V' : Bimodule N.alg Q.alg}
    {XY : RelativeTensorProduct S X Y} {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space}
    {YZ : RelativeTensorProduct S Y Z} {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space}
    {VZ : RelativeTensorProduct S V Z} {XV : RelativeTensorProduct S X V'}
    {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a) {u₀ : S.space ≃ₗᵢ[ℂ] Y.space}
    {j : XY.toBimodule.space →L[ℂ] X.space} (hj : IsBottomIdentity u₀ XY j)
    {i : YZ.toBimodule.space →L[ℂ] Z.space} (hi : IsTopIdentity u₀ YZ i)
    {p : V.space →L[ℂ] X.space} (hp : ∀ v, p (u v) = j v) {q : V'.space →L[ℂ] Z.space}
    (hq : ∀ v, q (w v) = i v) (XZ : RelativeTensorProduct S X Z)
    {k : VZ.toBimodule.space →L[ℂ] XZ.toBimodule.space}
    (hk : IsFusedOperator (NormalStarAlgHom.id N.alg) VZ XZ (LinearIsometryEquiv.refl ℂ _) p
      (ContinuousLinearMap.id ℂ _) k) {l : XV.toBimodule.space →L[ℂ] XZ.toBimodule.space}
    (hl : IsFusedOperator (NormalStarAlgHom.id N.alg) XV XZ (LinearIsometryEquiv.refl ℂ _)
      (ContinuousLinearMap.id ℂ _) q l) : l ∘L a = k :=
  verticalAssociator_triangle ha hj hi hp hq XZ hk hl

/-- **Bottom identity and associator**: the bottom identity of `X ⊠ Y` is that of `Y`, fused with
`X`. -/
theorem isVerticalAssociator_bottom {T : StandardForm P.alg} {X : Bimodule M.alg N.alg}
    {Y : Bimodule N.alg P.alg} {Z : Bimodule P.alg P.alg} {V : Bimodule M.alg P.alg}
    {V' : Bimodule N.alg P.alg} {XY : RelativeTensorProduct S X Y}
    {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space} {YZ : RelativeTensorProduct T Y Z}
    {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space} {VZ : RelativeTensorProduct T V Z}
    {XV : RelativeTensorProduct S X V'} {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    (ha : IsVerticalAssociator XY u YZ w VZ XV a) {u₀ : T.space ≃ₗᵢ[ℂ] Z.space}
    {j : VZ.toBimodule.space →L[ℂ] V.space} (hj : IsBottomIdentity u₀ VZ j)
    {j' : YZ.toBimodule.space →L[ℂ] Y.space} (hj' : IsBottomIdentity u₀ YZ j')
    {q : V'.space →L[ℂ] Y.space} (hq : ∀ v, q (w v) = j' v)
    {l : XV.toBimodule.space →L[ℂ] XY.toBimodule.space}
    (hl : IsFusedOperator (NormalStarAlgHom.id N.alg) XV XY (LinearIsometryEquiv.refl ℂ _)
      (ContinuousLinearMap.id ℂ _) q l) (v : VZ.toBimodule.space) : u (l (a v)) = j v :=
  verticalAssociator_bottom ha hj hj' hq hl v

/-- **Pentagon** for four bimodules `A`, `B`, `C` and `D`, where each fusion of two or three of them
is read as a bimodule. -/
theorem isVerticalAssociator_pentagon {O : VonNeumannAlgCat.{0}} {T : StandardForm P.alg}
    {R : StandardForm Q.alg} {A : Bimodule M.alg N.alg} {B : Bimodule N.alg P.alg}
    {C : Bimodule P.alg Q.alg} {D : Bimodule Q.alg O.alg} {AB : Bimodule M.alg P.alg}
    {BC : Bimodule N.alg Q.alg} {CD : Bimodule P.alg O.alg} {AB_C A_BC : Bimodule M.alg Q.alg}
    {BC_D B_CD : Bimodule N.alg O.alg} {rAB : RelativeTensorProduct S A B}
    {uAB : rAB.toBimodule.space ≃ₗᵢ[ℂ] AB.space} {rBC : RelativeTensorProduct T B C}
    {uBC : rBC.toBimodule.space ≃ₗᵢ[ℂ] BC.space} {rCD : RelativeTensorProduct R C D}
    {uCD : rCD.toBimodule.space ≃ₗᵢ[ℂ] CD.space} {rAB_C : RelativeTensorProduct T AB C}
    {uAB_C : rAB_C.toBimodule.space ≃ₗᵢ[ℂ] AB_C.space} {rA_BC : RelativeTensorProduct S A BC}
    {uA_BC : rA_BC.toBimodule.space ≃ₗᵢ[ℂ] A_BC.space} {rBC_D : RelativeTensorProduct R BC D}
    {uBC_D : rBC_D.toBimodule.space ≃ₗᵢ[ℂ] BC_D.space} {rB_CD : RelativeTensorProduct T B CD}
    {uB_CD : rB_CD.toBimodule.space ≃ₗᵢ[ℂ] B_CD.space} {r₁ : RelativeTensorProduct R AB_C D}
    {r₂ : RelativeTensorProduct R A_BC D} {r₃ : RelativeTensorProduct S A BC_D}
    {r₄ : RelativeTensorProduct S A B_CD} {r₅ : RelativeTensorProduct T AB CD}
    {aABC : rAB_C.toBimodule.space →L[ℂ] rA_BC.toBimodule.space}
    (hABC : IsVerticalAssociator rAB uAB rBC uBC rAB_C rA_BC aABC)
    {aBCD : rBC_D.toBimodule.space →L[ℂ] rB_CD.toBimodule.space}
    (hBCD : IsVerticalAssociator rBC uBC rCD uCD rBC_D rB_CD aBCD)
    {a₁ : r₂.toBimodule.space →L[ℂ] r₃.toBimodule.space}
    (h₁ : IsVerticalAssociator rA_BC uA_BC rBC_D uBC_D r₂ r₃ a₁)
    {a₂ : r₁.toBimodule.space →L[ℂ] r₅.toBimodule.space}
    (h₂ : IsVerticalAssociator rAB_C uAB_C rCD uCD r₁ r₅ a₂)
    {a₃ : r₅.toBimodule.space →L[ℂ] r₄.toBimodule.space}
    (h₃ : IsVerticalAssociator rAB uAB rB_CD uB_CD r₅ r₄ a₃) {p : AB_C.space →L[ℂ] A_BC.space}
    (hp : ∀ v, p (uAB_C v) = uA_BC (aABC v)) {p_D : r₁.toBimodule.space →L[ℂ] r₂.toBimodule.space}
    (hp_D : IsFusedOperator (NormalStarAlgHom.id Q.alg) r₁ r₂ (LinearIsometryEquiv.refl ℂ _) p
      (ContinuousLinearMap.id ℂ _) p_D) {q : BC_D.space →L[ℂ] B_CD.space}
    (hq : ∀ v, q (uBC_D v) = uB_CD (aBCD v)) {A_q : r₃.toBimodule.space →L[ℂ] r₄.toBimodule.space}
    (hA_q : IsFusedOperator (NormalStarAlgHom.id N.alg) r₃ r₄ (LinearIsometryEquiv.refl ℂ _)
      (ContinuousLinearMap.id ℂ _) q A_q) : A_q ∘L a₁ ∘L p_D = a₃ ∘L a₂ :=
  verticalAssociator_pentagon hABC hBCD h₁ h₂ h₃ hp hp_D hq hA_q

end Coherence

end FieldTheoryResults.ConformalNets.CompositionTests

end
