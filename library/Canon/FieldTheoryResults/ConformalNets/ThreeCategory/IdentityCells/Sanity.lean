/-
Tests for the cells of conformal nets made of identity sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells
import Canon.FieldTheoryResults.Dicategory.Forget
import Canon.Lemmas.AdditionalLemmas.ConformalNets.QuasiIdentityNatural
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeUnique
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeMaps
import Canon.Lemmas.Supplements.ConformalNets.GivenIdentities
import Canon.Lemmas.Supplements.ConformalNets.HasIdentityCells
import Canon.Lemmas.Supplements.ConformalNets.NegativeIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.DicategoryObject
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplitValues
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Unique
import Canon.Lemmas.AdditionalLemmas.ConformalNets.OrientedHom
import Canon.Lemmas.Supplements.ConformalNets.Collapses

/-!
# Tests for the cells of conformal nets made of identity sectors

Each of these maps exists and is determined. Every sector has exactly one left quasi-identity along
each left collapse and one right quasi-identity along each right collapse, whatever reading of the
vacuum sector and whatever unitary of the net they are built from. For all identity sectors along a
collapse and its mirror image there are exactly one pass on either side and one identity expansion;
for a certain element of the central extension there are a flip of any two composable defects, with
exactly one operator, and one swap of any net. The quasi-identities are natural and, on vacuum
sectors, they are the `1 ⊠ 1` isomorphism followed by the map of vacuum sectors along the collapse;
the passes through a vacuum sector are the unit laws of vertical fusion. The quasi-identities of all
sectors are given by the same elements of the net, so the `1 ⊠ 1` isomorphism is natural in them. A
multiple of one of these maps is none. Other identifications of the vacuum sectors change the
passes, the identity expansions, the flips and the swaps by automorphisms of the identity sectors
alone. All flips are made for elements over one diffeomorphism, and there is no flip for the empty
product, as the left and the right collapse differ. The cells of nets belong to a dicategory object,
and with the negatives of any one of the six cells alone the data of nets have no identity cells.
-/

noncomputable section

namespace Supplements.ConformalNets.IdentityCellsTests

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults FieldTheoryResults.ConformalNets FurtherTheory.ConformalNets
open AdditionalLemmas.ConformalNets
open BiInterval (standard isUpper_standard)

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Types

variable (O : FieldTheoryResults.ConformalNets.Operations) {A B C : FiniteNet}

/-- The identifications of the vacuum sectors with the left identity sectors. -/
abbrev LeftReading : Type _ :=
  ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space

/-- The identifications of the vacuum sectors with the right identity sectors. -/
abbrev RightReading : Type _ :=
  ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space

/-- The type of the left pass of a sector. -/
abbrev LeftPass {D E : Defect A B} (H : DefectSector D E) : Type :=
  (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).toObj ≅
    (O.vertical (O.leftUnit D) H).toObj

/-- The type of the right pass of a sector. -/
abbrev RightPass {D E : Defect A B} (H : DefectSector D E) : Type :=
  (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).toObj ≅
    (O.vertical (O.rightUnit D) H).toObj

/-- The type of the left identity expansion of two defects. -/
abbrev LeftExpansion (D : Defect A B) (E : Defect B C) : Type :=
  (O.whiskerRight (O.leftUnit D) E).toObj ≅ (O.leftUnit (O.comp D E)).toObj

/-- The type of the right identity expansion of two defects. -/
abbrev RightExpansion (D : Defect A B) (E : Defect B C) : Type :=
  (O.whiskerLeft D (O.rightUnit E)).toObj ≅ (O.rightUnit (O.comp D E)).toObj

/-- The type of the flip of two defects. -/
abbrev Flip (D : Defect A B) (E : Defect B C) : Type :=
  (O.whiskerRight (O.rightUnit D) E).toObj ≅ (O.whiskerLeft D (O.leftUnit E)).toObj

/-- The type of the swap of a net. -/
abbrev Swap (A : FiniteNet) : Type :=
  (O.leftUnit (Defect.identity A)).toObj ≅ (O.rightUnit (Defect.identity A)).toObj

end Types

variable {O : FieldTheoryResults.ConformalNets.Operations} {Ω : VacuumFusion O} {Φ : ℝ → ℝ}
  {u : LeftReading O} {v : RightReading O} {S T : DefectObj ⥤ SectorObj} {A B C : FiniteNet}
  {D E F G : Defect A B}

/-- The bounded vectors separate the vectors of a bimodule. -/
theorem eq_of_inner_bounded {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {S : StandardForm N} {X : Bimodule M N}
    {w w' : X.space} (h : ∀ (ξ : S.boundedVectors X) v, inner ℂ (ξ.1 v) w = inner ℂ (ξ.1 v) w') :
    w = w' := by
  refine ext_inner_left ℂ fun z => ?_
  have hz : z ∈ S.boundedRange X :=
    (StandardForm.topologicalClosure_boundedRange_eq_top S X).ge Submodule.mem_top
  refine Set.EqOn.closure (f := fun z => inner ℂ z w) (g := fun z => inner ℂ z w') ?_
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) hz
  intro z hz
  change z ∈ Submodule.span ℂ {x | ∃ ξ : S.boundedVectors X, ∃ v, ξ.1 v = x} at hz
  induction hz using Submodule.span_induction with
  | mem _ hz => obtain ⟨ξ, v, rfl⟩ := hz; exact h ξ v
  | zero => simp
  | add u w _ _ hu hw => simp only [inner_add_left, hu, hw]
  | smul c u _ hu => simp only [inner_smul_left, hu]

/-- Bounded vectors with equal tensors are equal, if the second bimodule is faithful. -/
theorem eq_of_tmul {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
    {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (R : RelativeTensorProduct S X Y)
    (hY : Function.Injective Y.left) {ξ ξ' : S.boundedVectors X}
    (h : ∀ η, R.tmul ξ η = R.tmul ξ' η) : ξ = ξ' := by
  have hi : ∀ ζ : S.boundedVectors X, StandardForm.innerN ζ ξ = StandardForm.innerN ζ ξ' :=
    fun ζ => hY (ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun η' => by
      rw [← R.inner_tmul, ← R.inner_tmul, h])
  refine Subtype.ext (ContinuousLinearMap.ext fun v => eq_of_inner_bounded (S := S) fun ζ s => ?_)
  have e : ContinuousLinearMap.adjoint (ζ : S.space →L[ℂ] X.space) ((ξ : S.space →L[ℂ] X.space) v) =
      ContinuousLinearMap.adjoint (ζ : S.space →L[ℂ] X.space) ((ξ' : S.space →L[ℂ] X.space) v) := by
    have e := StandardForm.rep_innerN ζ ξ
    rw [hi ζ, StandardForm.rep_innerN] at e
    exact (DFunLike.congr_fun e v).symm
  rw [← ContinuousLinearMap.adjoint_inner_right, e, ContinuousLinearMap.adjoint_inner_right]

section Fused

variable {A B C : Net} {D₁ E₁ D₁' E₁' : BicolouredNet A B} {D₂ E₂ D₂' E₂' : BicolouredNet B C}
  {F₁ F₂ F₁' F₂' : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {φ' : BicolouredNet.Fusion D₁' D₂' F₁'} {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂} {H' : Sector D₁' E₁'}
  {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'} {c : HorizontalFusion S φ ψ H K L}
  {c' : HorizontalFusion S φ' ψ' H' K' L'}

/-- A map that intertwines two operators has an inverse that does. -/
theorem symm_comp_eq {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {e : X ≃ₗᵢ[ℂ] Y} {a : X →L[ℂ] X}
    {b : Y →L[ℂ] Y} (h : (e : X →L[ℂ] Y) ∘L a = b ∘L (e : X →L[ℂ] Y)) :
    (e.symm : Y →L[ℂ] X) ∘L b = a ∘L (e.symm : Y →L[ℂ] X) :=
  ContinuousLinearMap.ext fun y => e.symm_apply_eq.2 <|
    (congrArg b (e.apply_symm_apply y).symm).trans (DFunLike.congr_fun h (e.symm y)).symm

/-- The fused map of two unitary maps is onto. -/
theorem surjective_of_isFusedMap {f : H.space ≃ₗᵢ[ℂ] H'.space} {g : K.space ≃ₗᵢ[ℂ] K'.space} {P}
    (h : IsFusedMap c c' (f : H.space →L[ℂ] H'.space) (g : K.space →L[ℂ] K'.space) P) :
    Function.Surjective P := by
  have hf : CommutesFirst H' H (f.symm : H'.space →L[ℂ] H.space) := fun n =>
    symm_comp_eq (X := H.space) (Y := H'.space) (h.first_linear n)
  have hg : CommutesSecond K' K (g.symm : K'.space →L[ℂ] K.space) := fun n =>
    symm_comp_eq (X := K.space) (Y := K'.space) (h.second_linear n)
  obtain ⟨Q, hQ⟩ := exists_isPairMap c' c hf hg
  have e := IsPairMap.eq_comp h.isPairMap hf hQ h.first_linear (isPairMap_id c')
    (ContinuousLinearMap.ext f.apply_symm_apply) (ContinuousLinearMap.ext g.apply_symm_apply)
  exact fun w => ⟨Q w, DFunLike.congr_fun e w⟩

/-- The fused map of two maps that keep norms keeps norms. -/
theorem norm_of_isFusedMap {f : H.space →L[ℂ] H'.space} {g : K.space →L[ℂ] K'.space} {P}
    (h : IsFusedMap c c' f g P) (hf : ∀ x, ‖f x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖) (x) :
    ‖P x‖ = ‖x‖ := by
  obtain ⟨M, hM, hr⟩ := exists_isPairMap_resolution c c' (T := fun _ : PUnit.{1} => f)
    (T' := fun _ : PUnit.{1} => g) (fun _ => h.first_linear) fun _ => h.second_linear
  have hP := h.isPairMap.unique h.first_linear (hM (⟨⟩, ⟨⟩))
  have h₁ := (hr (isResolution_one.comp_isometry f hf) (isResolution_one.comp_isometry g
    hg)).hasSum_norm_sq x
  have h₂ := h₁.unique (hasSum_single (⟨⟩, ⟨⟩) fun p hp => (hp rfl).elim)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hP ▸ h₂.symm)

/-- The first of two fused maps is determined by their fused map, if the second sector is
faithful. -/
theorem eq_of_isFusedMap {f f' : H.space →L[ℂ] H'.space} {g : K.space →L[ℂ] K'.space} {P}
    (hg : Function.Surjective g) (hK : Function.Injective K'.secondBimodule.left)
    (h : IsFusedMap c c' f g P) (h' : IsFusedMap c c' f' g P) : f = f' := by
  have key : ∀ (ξ : S.boundedVectors H.firstBimodule) v, f (ξ.1 v) = f' (ξ.1 v) := fun ξ v => by
    let ξ₁ := S.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) f
      h.first_linear ξ
    let ξ₂ := S.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) f'
      h'.first_linear ξ
    have e : ∀ η, c'.product.tmul ξ₁ η = c'.product.tmul ξ₂ η := fun η => by
      obtain ⟨η, rfl⟩ := hg η
      exact c'.iso.injective ((h.isPairMap.apply ξ ξ₁ η rfl).symm.trans
        (h'.isPairMap.apply ξ ξ₂ η rfl))
    exact DFunLike.congr_fun (congrArg Subtype.val (eq_of_tmul c'.product hK e)) v
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.2
    (StandardForm.topologicalClosure_boundedRange_eq_top S H.firstBimodule)
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨ξ, v, rfl⟩
  exact key ξ v

/-- The fused map of multiples of two maps is a multiple. -/
theorem eq_smul_of_isFusedMap {f f' : H.space →L[ℂ] H'.space} {g g' : K.space →L[ℂ] K'.space}
    {P P'} (h : IsFusedMap c c' f g P) (h' : IsFusedMap c c' f' g' P') {y z : ℂ} (ef : f' = y • f)
    (eg : g' = z • g) : P' = (y * z) • P := by
  subst ef eg
  refine c.ext_tmul fun ξ η => ?_
  let ξ' := S.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) f h.first_linear ξ
  refine (h'.isPairMap.apply ξ (y • ξ') η rfl).trans (Eq.trans ?_
    (congrArg ((y * z) • ·) (h.isPairMap.apply ξ ξ' η rfl)).symm)
  refine (congrArg c'.iso ((c'.product.smul_tmul y ξ' _).trans (congrArg (y • ·)
    (c'.product.tmul_smul z ξ' _)))).trans ?_
  rw [smul_smul, map_smul]
  rfl

end Fused

/-! ### The collapse of the gap -/

/-- Two actions of a fused defect on the upper half circle are intertwined by a map that intertwines
those of the two defects. -/
theorem comp_eq_of_fusion {N : FiniteNet} {D₁ : Defect A N} {D₂ : Defect N B}
    (φ : BicolouredNet.Fusion D₁.net D₂.net F.net) {X Y : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] {π : (F.net.alg standard).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)}
    {π' : (F.net.alg standard).Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)} (hπ : IsNormalMap fun x => π x)
    (hπ' : IsNormalMap fun x => π' x) (f : X →L[ℂ] Y)
    (h₁ : ∀ x w, f (π (φ.left standard x) w) = π' (φ.left standard x) (f w))
    (h₂ : ∀ y w, f (π (φ.right standard y) w) = π' (φ.right standard y) (f w)) (z w) :
    f (π z w) = π' z (f w) :=
  DFunLike.congr_fun (Sector.comp_eq_of_generated (f₁ := fun x => φ.left standard x)
    (f₂ := fun y => φ.right standard y) hπ hπ' (map_star (φ.left standard).toStarAlgHom)
    (map_star (φ.right standard).toStarAlgHom) (φ.generate standard) f
    (fun x => ContinuousLinearMap.ext (h₁ x)) (fun y => ContinuousLinearMap.ext (h₂ y)) z) w

/-- The upper half circle acts faithfully on a vacuum sector. -/
theorem eq_of_upper {x y : (D.net.alg standard).Elements}
    (h : ∀ ξ, (O.vacuum D).sector.upper _ isUpper_standard x ξ =
      (O.vacuum D).sector.upper _ isUpper_standard y ξ) : x = y :=
  injective_upper_of_both (isVacuum_vacuum (O := O) D) A.isConformal B.isConformal D.isDefect
    isUpper_standard (ContinuousLinearMap.ext h)

/-- The action of the upper half circle on a vacuum sector stays normal after a homomorphism. -/
theorem normal_upper_comp (σ : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg) :
    IsNormalMap fun x => ((O.vacuum D).sector.upper _ isUpper_standard).comp σ.toStarAlgHom x :=
  isNormalMap_comp (φ := fun x => σ.toStarAlgHom x) σ.isNormal
    ((O.vacuum D).sector.upper_normal _ _)

/-- **A left collapse gives at most one isomorphism** of the composite with an identity defect. -/
theorem isLeftCollapseIso_unique {σ σ'} (h : IsLeftCollapseIso O Φ D σ)
    (h' : IsLeftCollapseIso O Φ D σ') : σ = σ' := by
  obtain ⟨-, l, r, ⟨hl, hr⟩, h₁, h₂⟩ := h
  obtain ⟨-, l', r', ⟨hl', hr'⟩, h₁', h₂'⟩ := h'
  obtain rfl : l = l' :=
    BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext ((hl t).trans (hl' t).symm))
  obtain rfl : r = r' :=
    BiInterval.Emb.ext (funext fun t => Subtype.ext ((hr t).trans (hr' t).symm))
  exact NormalStarAlgHom.ext fun z => eq_of_upper (O := O) <| comp_eq_of_fusion (O.fusion _ D)
    (normal_upper_comp σ) (normal_upper_comp σ') (ContinuousLinearMap.id ℂ _)
    (fun x w => congrArg (fun x => (O.vacuum D).sector.upper _ isUpper_standard x w)
      ((h₁ x).trans (h₁' x).symm))
    (fun y w => congrArg (fun x => (O.vacuum D).sector.upper _ isUpper_standard x w)
      ((h₂ y).trans (h₂' y).symm)) z

/-- **A right collapse gives at most one isomorphism** of the composite with an identity defect. -/
theorem isRightCollapseIso_unique {σ σ'} (h : IsRightCollapseIso O Φ D σ)
    (h' : IsRightCollapseIso O Φ D σ') : σ = σ' := by
  obtain ⟨-, l, r, ⟨hl, hr⟩, h₁, h₂⟩ := h
  obtain ⟨-, l', r', ⟨hl', hr'⟩, h₁', h₂'⟩ := h'
  obtain rfl : l = l' :=
    BiInterval.Emb.ext (funext fun t => Subtype.ext ((hl t).trans (hl' t).symm))
  obtain rfl : r = r' :=
    BiInterval.BlackEmb.ext (funext fun t => Subtype.ext ((hr t).trans (hr' t).symm))
  exact NormalStarAlgHom.ext fun z => eq_of_upper (O := O) <| comp_eq_of_fusion (O.fusion D _)
    (normal_upper_comp σ) (normal_upper_comp σ') (ContinuousLinearMap.id ℂ _)
    (fun x w => congrArg (fun x => (O.vacuum D).sector.upper _ isUpper_standard x w)
      ((h₁ x).trans (h₁' x).symm))
    (fun y w => congrArg (fun x => (O.vacuum D).sector.upper _ isUpper_standard x w)
      ((h₂ y).trans (h₂' y).symm)) z

/-- **The composite with the identity defect acts on the left identity sector along the
collapse.** -/
theorem leftUnit_upper (hS : IsLeftUnitFunctor O Φ u S) {σ} (hσ : IsLeftCollapseIso O Φ D σ) (x ξ) :
    u D ((O.vacuum D).sector.upper _ isUpper_standard (σ x) ξ) =
      (O.leftUnit D).sector.upper _ isUpper_standard x (u D ξ) := by
  obtain ⟨-, l, r, ⟨hl, hr⟩, h₁, h₂⟩ := hσ
  obtain ⟨hL, hR, -⟩ := hS.twist.1 D
  exact comp_eq_of_fusion (O.fusion _ D) (normal_upper_comp σ)
    ((O.leftUnit D).sector.upper_normal _ _)
    (u D : (O.vacuum D).sector.space →L[ℂ] (O.leftUnit D).sector.space)
    (fun x w => (congrArg (fun x => u D ((O.vacuum D).sector.upper _ isUpper_standard x w))
      (h₁ x)).trans (hL isUpper_standard isUpper_standard l hl x w))
    (fun y w => (congrArg (fun x => u D ((O.vacuum D).sector.upper _ isUpper_standard x w))
      (h₂ y)).trans (hR isUpper_standard isUpper_standard r hr y w)) x ξ

/-- **The composite with the identity defect acts on the right identity sector along the
collapse.** -/
theorem rightUnit_upper (hT : IsRightUnitFunctor O Φ v T) {σ} (hσ : IsRightCollapseIso O Φ D σ)
    (x ξ) : v D ((O.vacuum D).sector.upper _ isUpper_standard (σ x) ξ) =
      (O.rightUnit D).sector.upper _ isUpper_standard x (v D ξ) := by
  obtain ⟨-, l, r, ⟨hl, hr⟩, h₁, h₂⟩ := hσ
  obtain ⟨l', r', ⟨-, hl', hr'⟩, hv, -⟩ := hT.exists_twist
  obtain rfl : l = l' :=
    BiInterval.Emb.ext (funext fun t => Subtype.ext ((hl t).trans (hl' t).symm))
  obtain rfl : r = r' :=
    BiInterval.BlackEmb.ext (funext fun t => Subtype.ext ((hr t).trans (hr' t).symm))
  obtain ⟨hL, hR, -⟩ := hv D
  exact comp_eq_of_fusion (O.fusion D _) (normal_upper_comp σ)
    ((O.rightUnit D).sector.upper_normal _ _)
    (v D : (O.vacuum D).sector.space →L[ℂ] (O.rightUnit D).sector.space)
    (fun x w => (congrArg (fun x => v D ((O.vacuum D).sector.upper _ isUpper_standard x w))
      (h₁ x)).trans (hL x w))
    (fun y w => (congrArg (fun x => v D ((O.vacuum D).sector.upper _ isUpper_standard x w))
      (h₂ y)).trans (hR y w)) x ξ

/-- `c` is the map of vacuum sectors over the isomorphism `σ`. -/
abbrev IsVacuumMapOver (σ : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg)
    (c : (O.vacuum F).sector.space →L[ℂ] (O.vacuum D).sector.space) : Prop :=
  IsVacuumMap (X := (O.vacuum F).sector.toBimodule) (X' := (O.vacuum D).sector.toBimodule) σ
    (O.vacuumIso F) (O.vacuumIso D) c

/-- The isomorphism through which a defect acts on an identity sector is unique. -/
theorem closing_unique {L : DefectSector F D}
    {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space}
    {σ σ' : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg}
    (h : ∀ x ξ, r ((O.vacuum D).sector.upper _ isUpper_standard (σ x) ξ) =
      L.sector.upper _ isUpper_standard x (r ξ))
    (h' : ∀ x ξ, r ((O.vacuum D).sector.upper _ isUpper_standard (σ' x) ξ) =
      L.sector.upper _ isUpper_standard x (r ξ)) : σ = σ' :=
  NormalStarAlgHom.ext fun x => eq_of_upper fun ξ => r.injective ((h x ξ).trans (h' x ξ).symm)

/-- **There is at most one closing of the gap.** -/
theorem isClosingMap_unique {L : DefectSector F D}
    {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space} {c c'} (h : IsClosingMap O r c)
    (h' : IsClosingMap O r c') : c = c' := by
  obtain ⟨σ, hσ, hc⟩ := h
  obtain ⟨σ', hσ', hc'⟩ := h'
  obtain rfl := closing_unique hσ hσ'
  exact hc.unique hc'

/-- **The closing of the gap of left identity sectors is the map of vacuum sectors along the
collapse.** -/
theorem isClosingMap_left_iff (hS : IsLeftUnitFunctor O Φ u S) {σ} (hσ : IsLeftCollapseIso O Φ D σ)
    {c} : IsClosingMap O (u D) c ↔ IsVacuumMapOver σ c := by
  refine ⟨fun ⟨σ', hσ', hc⟩ => ?_, fun hc => ⟨σ, leftUnit_upper hS hσ, hc⟩⟩
  obtain rfl := closing_unique hσ' (leftUnit_upper hS hσ)
  exact hc

/-- **The closing of the gap of right identity sectors is the map of vacuum sectors along the
collapse.** -/
theorem isClosingMap_right_iff (hT : IsRightUnitFunctor O Φ v T) {σ}
    (hσ : IsRightCollapseIso O Φ D σ) {c} : IsClosingMap O (v D) c ↔ IsVacuumMapOver σ c := by
  refine ⟨fun ⟨σ', hσ', hc⟩ => ?_, fun hc => ⟨σ, rightUnit_upper hT hσ, hc⟩⟩
  obtain rfl := closing_unique hσ' (rightUnit_upper hT hσ)
  exact hc

/-! ### Quasi-identities -/

/-- Maps to the vacuum sector of the upper defect that are linear for two intervals around the upper
point, and relaxed around the lower one, separate the vectors of a sector. -/
theorem exists_resolution_linear (H : DefectSector D E) {I J : BiInterval} (hI : I.IsUpper)
    (hJ : J.IsUpper) :
    ∃ (κ : Type) (b : κ → (H.sector.space →L[ℂ] (O.vacuum D).sector.space)), IsResolution b ∧
      ∀ i, IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector (O.vacuum D).sector (b i) ∧
        (∀ x, b i ∘L H.sector.upper I hI x = (O.vacuum D).sector.upper I hI x ∘L b i) ∧
          ∀ x, b i ∘L H.sector.upper J hJ x = (O.vacuum D).sector.upper J hJ x ∘L b i := by
  let K : BiInterval := ⟨⟨min (min I.lo J.lo) (-(5 / 3)), max (max I.hi J.hi) (5 / 3),
    (min_le_right _ _).trans_lt ((by norm_num : (-(5 / 3) : ℝ) < 5 / 3).trans_le
      (le_max_right _ _))⟩, (min_le_right _ _).trans_lt (by norm_num),
    (by norm_num : (0 : ℝ) < 5 / 3).trans_le (le_max_right _ _), true⟩
  have hK : K.IsUpper := ⟨rfl, lt_min (lt_min hI.2.1 hJ.2.1) (by norm_num),
    max_lt (max_lt hI.2.2 hJ.2.2) (by norm_num)⟩
  obtain ⟨κ, b, hb, hr⟩ := exists_resolution (H.sector.upper K hK) (H.sector.upper_normal _ _)
    ((O.vacuum D).sector.upper K hK) ((O.vacuum D).sector.upper_normal _ _)
    (injective_upper_of_both (isVacuum_vacuum (O := O) D) A.isConformal B.isConformal D.isDefect hK)
  refine ⟨κ, b, hb, fun i => ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact comp_upper_incl hK (hr i) isUpper_awayFromDefect (min_le_right _ _) (le_max_right _ _) x
  · exact comp_upper_incl hK (hr i) hI ((min_le_left _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_left _ _)) x
  · exact comp_upper_incl hK (hr i) hJ ((min_le_left _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) x

/-- There is at most one left quasi-identity of a sector, along all collapses that give the same
isomorphism. -/
theorem isLeftQuasiIdentity_congr {Φ' : ℝ → ℝ} {H : DefectSector D E} {q q'}
    (hD : ∀ {σ σ'}, IsLeftCollapseIso O Φ D σ → IsLeftCollapseIso O Φ' D σ' → σ = σ')
    (h : IsLeftQuasiIdentity O Φ H q) (h' : IsLeftQuasiIdentity O Φ' H q') : q = q' := by
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_left_natural h (vacuumFusion O)
  obtain ⟨σ', c', hσ', hc', I', hI', hq'⟩ := exists_left_natural h' (vacuumFusion O)
  obtain rfl := hD hσ hσ'
  obtain rfl := hc.unique hc'
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_linear (O := O) H hI hI'
  refine LinearIsometryEquiv.ext fun w => hb.ext fun i => ?_
  have hs := (hbr i).1.isWhiteEndMap.commutesSecond
  obtain ⟨Q, hQ⟩ := exists_isPairMap (O.leftFusion (Defect.identity A) H)
    (O.leftFusion _ (O.vacuum D)) (commutesFirst_id _) hs
  have hQ' := isFusedMap_of_isPairMap (commutesFirst_id _) hs hQ
  exact DFunLike.congr_fun ((hq (b i) _ (hbr i).2.1 hQ').trans (hq' (b i) _ (hbr i).2.2 hQ').symm) w

/-- **There is at most one left quasi-identity of a sector.** -/
theorem isLeftQuasiIdentity_unique {H : DefectSector D E} {q q'}
    (h : IsLeftQuasiIdentity O Φ H q) (h' : IsLeftQuasiIdentity O Φ H q') : q = q' :=
  isLeftQuasiIdentity_congr isLeftCollapseIso_unique h h'

/-- **There is at most one right quasi-identity of a sector.** -/
theorem isRightQuasiIdentity_unique {H : DefectSector D E} {q q'}
    (h : IsRightQuasiIdentity O Φ H q) (h' : IsRightQuasiIdentity O Φ H q') : q = q' := by
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_right_natural h (vacuumFusion O)
  obtain ⟨σ', c', hσ', hc', I', hI', hq'⟩ := exists_right_natural h' (vacuumFusion O)
  obtain rfl := isRightCollapseIso_unique hσ hσ'
  obtain rfl := hc.unique hc'
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_linear (O := O) H hI hI'
  refine LinearIsometryEquiv.ext fun w => hb.ext fun i => ?_
  have hs := (hbr i).1.isBlackEndMap.commutesFirst
  obtain ⟨Q, hQ⟩ := exists_isPairMap (O.rightFusion H (Defect.identity B))
    (O.rightFusion (O.vacuum D) _) hs (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hQ' := isFusedMap_of_isPairMap hs (fun _ => rfl) hQ
  exact DFunLike.congr_fun ((hq (b i) _ (hbr i).2.1 hQ').trans (hq' (b i) _ (hbr i).2.2 hQ').symm) w

/-- **On vacuum sectors the left quasi-identity is the `1 ⊠ 1` isomorphism followed by the map of
vacuum sectors along the collapse.** -/
theorem isLeftQuasiIdentity_vacuum {q} (h : IsLeftQuasiIdentity O Φ (O.vacuum D) q)
    (Ω : VacuumFusion O) {σ c} (hσ : IsLeftCollapseIso O Φ D σ) (hc : IsVacuumMapOver σ c) (x) :
    q x = c ((Ω.hom (Defect.identity A) D).toCLM x) := by
  obtain ⟨σ', c', hσ', hc', I, hI, hq⟩ := exists_left_natural h Ω
  obtain rfl := isLeftCollapseIso_unique hσ hσ'
  obtain rfl := hc.unique hc'
  exact DFunLike.congr_fun (hq (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    (fun _ => rfl) (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))) x

/-- **On vacuum sectors the right quasi-identity is the `1 ⊠ 1` isomorphism followed by the map of
vacuum sectors along the collapse.** -/
theorem isRightQuasiIdentity_vacuum {q} (h : IsRightQuasiIdentity O Φ (O.vacuum D) q)
    (Ω : VacuumFusion O) {σ c} (hσ : IsRightCollapseIso O Φ D σ) (hc : IsVacuumMapOver σ c) (x) :
    q x = c ((Ω.hom D (Defect.identity B)).toCLM x) := by
  obtain ⟨σ', c', hσ', hc', I, hI, hq⟩ := exists_right_natural h Ω
  obtain rfl := isRightCollapseIso_unique hσ hσ'
  obtain rfl := hc.unique hc'
  exact DFunLike.congr_fun (hq (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    (fun _ => rfl) (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))) x

/-- **The composite with the identity defect acts on the left whisker along the collapse.** -/
theorem isLeftQuasiIdentity_upper {H : DefectSector D E} {q} (h : IsLeftQuasiIdentity O Φ H q)
    {σ} (hσ : IsLeftCollapseIso O Φ D σ) (x ξ) :
    q ((O.whiskerLeft (Defect.identity A) H).sector.upper _ isUpper_standard x ξ) =
      H.sector.upper _ isUpper_standard (σ x) (q ξ) := by
  obtain ⟨-, ⟨σ', τ, hσ', -, hq, -⟩, -⟩ := h
  obtain rfl := isLeftCollapseIso_unique hσ hσ'
  exact hq x ξ

/-- **The left quasi-identity is natural** in the morphisms of sectors over the identities. -/
theorem isLeftQuasiIdentity_natural {H H' : DefectSector D E} {q q'}
    (h : IsLeftQuasiIdentity O Φ H q) (h' : IsLeftQuasiIdentity O Φ H' q')
    (f : Sector.Hom H.sector H'.sector) {P}
    (hP : IsFusedMap (O.leftFusion _ H) (O.leftFusion _ H') (ContinuousLinearMap.id ℂ _) f.toCLM P)
    (ξ) : q' (P ξ) = f.toCLM (q ξ) := by
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_left_natural h (vacuumFusion O)
  obtain ⟨σ', c', hσ', hc', I', hI', hq'⟩ := exists_left_natural h' (vacuumFusion O)
  obtain rfl := isLeftCollapseIso_unique hσ hσ'
  obtain rfl := hc.unique hc'
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_linear (O := O) H' hI hI'
  refine hb.ext fun i => ?_
  have hs := (hbr i).1.isWhiteEndMap.commutesSecond
  obtain ⟨Q, hQ⟩ := exists_isPairMap (O.leftFusion (Defect.identity A) H')
    (O.leftFusion _ (O.vacuum D)) (commutesFirst_id _) hs
  have hQ' := isFusedMap_of_isPairMap (commutesFirst_id _) hs hQ
  have hr : ∀ x, (b i ∘L f.toCLM) ∘L H.sector.upper I hI x =
      (O.vacuum D).sector.upper I hI x ∘L (b i ∘L f.toCLM) := fun x =>
    ContinuousLinearMap.ext fun w =>
      (congrArg (b i) (DFunLike.congr_fun (f.comm_upper I hI x) w)).trans
        (DFunLike.congr_fun ((hbr i).2.1 x) (f.toCLM w))
  exact (DFunLike.congr_fun (hq' (b i) _ (hbr i).2.2 hQ') (P ξ)).trans
    (DFunLike.congr_fun (hq _ _ hr (hQ'.comp hP)) ξ).symm

/-- **The right quasi-identity is natural** in the morphisms of sectors over the identities. -/
theorem isRightQuasiIdentity_natural {H H' : DefectSector D E} {q q'}
    (h : IsRightQuasiIdentity O Φ H q) (h' : IsRightQuasiIdentity O Φ H' q')
    (f : Sector.Hom H.sector H'.sector) {P}
    (hP : IsFusedMap (O.rightFusion H _) (O.rightFusion H' _) f.toCLM (ContinuousLinearMap.id ℂ _)
      P) (ξ) : q' (P ξ) = f.toCLM (q ξ) := by
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_right_natural h (vacuumFusion O)
  obtain ⟨σ', c', hσ', hc', I', hI', hq'⟩ := exists_right_natural h' (vacuumFusion O)
  obtain rfl := isRightCollapseIso_unique hσ hσ'
  obtain rfl := hc.unique hc'
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_linear (O := O) H' hI hI'
  refine hb.ext fun i => ?_
  have hs := (hbr i).1.isBlackEndMap.commutesFirst
  obtain ⟨Q, hQ⟩ := exists_isPairMap (O.rightFusion H' (Defect.identity B))
    (O.rightFusion (O.vacuum D) _) hs (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hQ' := isFusedMap_of_isPairMap hs (fun _ => rfl) hQ
  have hr : ∀ x, (b i ∘L f.toCLM) ∘L H.sector.upper I hI x =
      (O.vacuum D).sector.upper I hI x ∘L (b i ∘L f.toCLM) := fun x =>
    ContinuousLinearMap.ext fun w =>
      (congrArg (b i) (DFunLike.congr_fun (f.comm_upper I hI x) w)).trans
        (DFunLike.congr_fun ((hbr i).2.1 x) (f.toCLM w))
  exact (DFunLike.congr_fun (hq' (b i) _ (hbr i).2.2 hQ') (P ξ)).trans
    (DFunLike.congr_fun (hq _ _ hr (hQ'.comp hP)) ξ).symm

/-- **A multiple of a left quasi-identity is none.** -/
theorem eq_one_of_isLeftQuasiIdentity_smul {H : DefectSector D E} {q q'} {z : ℂ}
    (h : IsLeftQuasiIdentity O Φ H q) (h' : IsLeftQuasiIdentity O Φ H q')
    (hz : ∀ ξ, q' ξ = z • q ξ) {ξ : (O.whiskerLeft (Defect.identity A) H).sector.space}
    (hξ : ξ ≠ 0) : z = 1 := by
  obtain rfl := isLeftQuasiIdentity_unique h h'
  exact smul_left_injective ℂ (q.map_eq_zero_iff.not.mpr hξ) ((hz ξ).symm.trans (one_smul ℂ _).symm)

/-- **A multiple of a right quasi-identity is none.** -/
theorem eq_one_of_isRightQuasiIdentity_smul {H : DefectSector D E} {q q'} {z : ℂ}
    (h : IsRightQuasiIdentity O Φ H q) (h' : IsRightQuasiIdentity O Φ H q')
    (hz : ∀ ξ, q' ξ = z • q ξ) {ξ : (O.whiskerRight H (Defect.identity B)).sector.space}
    (hξ : ξ ≠ 0) : z = 1 := by
  obtain rfl := isRightQuasiIdentity_unique h h'
  exact smul_left_injective ℂ (q.map_eq_zero_iff.not.mpr hξ) ((hz ξ).symm.trans (one_smul ℂ _).symm)

/-! ### Expansions -/

/-- Maps that agree after a map onto are equal. -/
theorem eq_of_comp_surjective {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P : X →L[ℂ] Y} (hP : Function.Surjective P) {f g : Y →L[ℂ] Z} (h : f ∘L P = g ∘L P) : f = g :=
  ContinuousLinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := hP y
    exact DFunLike.congr_fun h x

/-- **The identity expansions are unique.** -/
theorem isIdentityExpansion_unique {D : Defect A B} {E : Defect B C} {f f' : LeftExpansion O D E}
    {g g' : RightExpansion O D E} (h : IsIdentityExpansion O Ω Φ u v S T D E f g)
    (h' : IsIdentityExpansion O Ω Φ u v S T D E f' g') : f = f' ∧ g = g' := by
  obtain ⟨-, ⟨⟨hu, hv⟩, hl, hm⟩, P, Q, hP, hQ, hf, hg⟩ := h
  obtain ⟨-, ⟨⟨hu', hv'⟩, hl', hm'⟩, P', Q', hP', hQ', hf', hg'⟩ := h'
  obtain rfl : P = P' := hP.isPairMap.unique hP.first_linear hP'.isPairMap
  obtain rfl : Q = Q' := hQ.isPairMap.unique hQ.first_linear hQ'.isPairMap
  have hP₀ : Function.Surjective P :=
    surjective_of_isFusedMap (f := u D) (g := LinearIsometryEquiv.refl ℂ _) hP
  have hQ₀ : Function.Surjective Q :=
    surjective_of_isFusedMap (f := LinearIsometryEquiv.refl ℂ _) (g := v E) hQ
  have hg₀ : SectorObj.upperFunctor.mapIso g = SectorObj.upperFunctor.mapIso g' :=
    Iso.ext_inv (hv.unique hv')
  exact ⟨Iso.ext (SectorObj.hom_ext (hu.unique hu') (hl.trans hl'.symm)
      (eq_of_comp_surjective hP₀ (hf.trans hf'.symm))),
    Iso.ext (SectorObj.hom_ext (congrArg Iso.hom hg₀) (hm.trans hm'.symm)
      (eq_of_comp_surjective hQ₀ (hg.trans hg'.symm)))⟩

/-- **Multiples of the identity expansions are none.** -/
theorem eq_one_of_isIdentityExpansion_smul {D : Defect A B} {E : Defect B C}
    {f f' : LeftExpansion O D E} {g g' : RightExpansion O D E} {z w : ℂ}
    (h : IsIdentityExpansion O Ω Φ u v S T D E f g)
    (h' : IsIdentityExpansion O Ω Φ u v S T D E f' g')
    (hf : f'.hom.toCLM = z • f.hom.toCLM) (hg : g'.hom.toCLM = w • g.hom.toCLM)
    (hf₀ : f.hom.toCLM ≠ 0) (hg₀ : g.hom.toCLM ≠ 0) : z = 1 ∧ w = 1 := by
  obtain ⟨rfl, rfl⟩ := isIdentityExpansion_unique h h'
  exact ⟨smul_left_injective ℂ hf₀ (hf.symm.trans (one_smul ℂ _).symm),
    smul_left_injective ℂ hg₀ (hg.symm.trans (one_smul ℂ _).symm)⟩

/-! ### Flips -/

/-- **The diffeomorphisms that are the identity near the ends** of an interval carry each inner
point to each other one. -/
theorem exists_mem_supportedDiffeos {J : Interval} {p q : ℝ} (hp : p ∈ Set.Ioo J.lo J.hi)
    (hq : q ∈ Set.Ioo J.lo J.hi) :
    ∃ f ∈ supportedDiffeos J, ∀ x : J.carrier, (x : ℝ) = p → (f x : ℝ) = q := by
  obtain ⟨φ, -, hφ, hε, h⟩ := Interval.Emb.exists_moving hp hq
  exact ⟨φ, ⟨hφ, hε⟩, h⟩

/-- **The left and the right collapse differ**, so there is no flip for the empty product. -/
theorem not_isIdentityFlip_nil {D : Defect A B} {E : Defect B C} {J : Interval} (f : Flip O D E) :
    ¬ IsIdentityFlip O Φ u v S T D E (J := J) [] f := by
  rintro ⟨⟨hS, -⟩, -, ⟨-, -, h⟩, -⟩
  obtain ⟨-, hd, ε, hε, hl, -⟩ := hS.isCollapse
  have h₀ : -Φ (-0) - 1 / 3 = Φ (0 - 2 / 3) + 1 / 3 := h 0
  have h₁ : -Φ (-(1 / 3)) - 1 / 3 = Φ (1 / 3 - 2 / 3) + 1 / 3 := h (1 / 3)
  rw [neg_zero, hl (0 - 2 / 3) (by linarith)] at h₀
  rw [show (1 / 3 - 2 / 3 : ℝ) = -(1 / 3) by norm_num] at h₁
  have h₂ := strictMono_of_deriv_pos hd (show (-(1 / 3) : ℝ) < 0 by norm_num)
  linarith

/-- A left collapse is onto. -/
theorem surjective_of_isLeftCollapse (h : Sector.IsLeftCollapse Φ) : Function.Surjective Φ := by
  obtain ⟨hc, -, ε, -, hl, hr⟩ := h
  refine hc.continuous.surjective ?_ ?_
  · refine (Filter.tendsto_atTop_add_const_right _ (-(1 / 3) : ℝ) Filter.tendsto_id).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 / 3 - ε)] with s hs using by
      rw [hr s hs, id, sub_eq_add_neg]
  · refine (Filter.tendsto_atBot_add_const_right _ (1 / 3 : ℝ) Filter.tendsto_id).congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (-(2 / 3) + ε)] with s hs using (hl s hs).symm

open scoped commutatorElement in
/-- **All flips are made for elements over one diffeomorphism**, the one between the right collapse
and the left one. -/
theorem prod_eq_of_isIdentityFlip {A' B' C' : FiniteNet} {D : Defect A B} {E : Defect B C}
    {D' : Defect A' B'} {E' : Defect B' C'} {J J' : Interval}
    {w : List (supportedDiffeos J × supportedDiffeos J)}
    {w' : List (supportedDiffeos J' × supportedDiffeos J')} {f : Flip O D E} {f' : Flip O D' E'}
    (h : IsIdentityFlip O Φ u v S T D E w f) (h' : IsIdentityFlip O Φ u v S T D' E' w' f') :
    (w.map fun p => ⁅diffeoPerm p.1, diffeoPerm p.2⁆).prod =
      (w'.map fun p => ⁅diffeoPerm p.1, diffeoPerm p.2⁆).prod := by
  refine Equiv.ext fun y => ?_
  obtain ⟨t, ht⟩ := surjective_of_isLeftCollapse h.1.1.isCollapse (-(y + 1 / 3))
  have hy : y = -Φ (-(-t)) - 1 / 3 := by rw [neg_neg, ht]; ring
  rw [hy, h.2.2.1.2.2, h'.2.2.1.2.2]

open scoped commutatorElement in
/-- **A flip for a longer word** exists only if the commutator put before it is trivial. -/
theorem commutator_eq_one_of_isIdentityFlip_cons {D : Defect A B} {E : Defect B C} {J : Interval}
    {p : supportedDiffeos J × supportedDiffeos J}
    {w : List (supportedDiffeos J × supportedDiffeos J)} {f f' : Flip O D E}
    (h : IsIdentityFlip O Φ u v S T D E w f) (h' : IsIdentityFlip O Φ u v S T D E (p :: w) f') :
    ⁅diffeoPerm p.1, diffeoPerm p.2⁆ = 1 := by
  simpa using prod_eq_of_isIdentityFlip h' h

/-- **An interval across the junction of two defects acts in one way.** -/
theorem isMiddleRep_unique {A B C : Net} (hB : B.IsConformal) {D : BicolouredNet A B}
    {E : BicolouredNet B C} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S] {ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
    {r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)} {J : Interval}
    (hJ : -(1 / 3) < J.lo ∧ J.hi < 1 / 3) {γ γ' : (B.alg J).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
    (h : IsMiddleRep ℓ r γ) (h' : IsMiddleRep ℓ r γ') : γ = γ' := by
  have hl : ∀ (I : Interval) (j : Interval.Emb I J), (∀ t, (j t : ℝ) = t) →
      -(1 / 3) < I.lo → I.hi ≤ 0 → ∀ y, γ (B.map j y) = γ' (B.map j y) := fun I j hj h₁ h₂ y => by
    let g : BiInterval.BlackEmb I standard.leftPart :=
      ⟨Interval.Emb.shift (J := standard.leftPart.toInterval) (1 / 3)
        (show (-1 : ℝ) ≤ I.lo + 1 / 3 by linarith) (show I.hi + 1 / 3 ≤ 1 / 3 by linarith),
        fun t => show (0 : ℝ) < (t : ℝ) + 1 / 3 by linarith [show I.lo ≤ (t : ℝ) from t.2.1]⟩
    have hg : ∀ t, (g.toFun t : ℝ) = (j t : ℝ) + 1 / 3 := fun t =>
      congrArg (· + 1 / 3) (hj t).symm
    exact (h.2.1 I j g hg y).trans (h'.2.1 I j g hg y).symm
  have hr : ∀ (I : Interval) (j : Interval.Emb I J), (∀ t, (j t : ℝ) = t) →
      0 ≤ I.lo → I.hi < 1 / 3 → ∀ y, γ (B.map j y) = γ' (B.map j y) := fun I j hj h₁ h₂ y => by
    let g : BiInterval.WhiteEmb I standard.rightPart :=
      ⟨Interval.Emb.shift (J := standard.rightPart.toInterval) (-(1 / 3))
        (show -(1 / 3 : ℝ) ≤ I.lo + -(1 / 3) by linarith)
        (show I.hi + -(1 / 3) ≤ (1 : ℝ) by linarith),
        fun t => show (t : ℝ) + -(1 / 3) < 0 by linarith [show (t : ℝ) ≤ I.hi from t.2.2]⟩
    have hg : ∀ t, (g.toFun t : ℝ) = (j t : ℝ) - 1 / 3 := fun t =>
      (congrArg (· + -(1 / 3)) (hj t).symm).trans (sub_eq_add_neg _ _).symm
    exact (h.2.2 I j g hg y).trans (h'.2.2 I j g hg y).symm
  have hid : ∀ y, B.map (Interval.Emb.id J) y = y := fun y => B.map_id J y
  refine StarAlgHom.ext fun z => ?_
  rcases le_or_gt J.hi 0 with h₀ | h₀
  · exact hid z ▸ hl J (Interval.Emb.id J) (fun _ => rfl) hJ.1 h₀ z
  rcases le_or_gt 0 J.lo with h₁ | h₁
  · exact hid z ▸ hr J (Interval.Emb.id J) (fun _ => rfl) h₁ hJ.2 z
  let I : Interval := ⟨J.lo, 0, h₁⟩
  let I' : Interval := ⟨0, J.hi, h₀⟩
  have key := Sector.comp_eq_of_generated (f₁ := B.map (Interval.Emb.incl (I := I) (J := J) le_rfl
    h₀.le)) (f₂ := B.map (Interval.Emb.incl (I := I') (J := J) h₁.le le_rfl)) h.1 h'.1
    (B.map_star _) (B.map_star _) (hB.strongAdditivity _ _ (by
      rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
      exact Set.Icc_union_Icc_eq_Icc h₁.le h₀.le)) (ContinuousLinearMap.id ℂ S)
    (fun x => hl I _ (fun _ => rfl) hJ.1 le_rfl x) (fun x => hr I' _ (fun _ => rfl) le_rfl hJ.2 x) z
  exact key

/-- **The flips for an element of the universal central extension** have the same operator. -/
theorem isIdentityFlip_unique {D : Defect A B} {E : Defect B C} {J : Interval}
    {w : List (supportedDiffeos J × supportedDiffeos J)} {f f' : Flip O D E}
    (h : IsIdentityFlip O Φ u v S T D E w f) (h' : IsIdentityFlip O Φ u v S T D E w f') :
    f.hom.toCLM = f'.hom.toCLM := by
  obtain ⟨-, -, ⟨hJ₁, hJ₂, -⟩, P, Q, γ, cs, hP, hQ, hγ, hw, hf⟩ := h
  obtain ⟨-, -, -, P', Q', γ', cs', hP', hQ', hγ', hw', hf'⟩ := h'
  obtain rfl : P = P' := hP.isPairMap.unique hP.first_linear hP'.isPairMap
  obtain rfl : Q = Q' := hQ.isPairMap.unique hQ.first_linear hQ'.isPairMap
  obtain rfl := isMiddleRep_unique B.isConformal ⟨hJ₁, hJ₂⟩ hγ hγ'
  obtain rfl : cs = cs' := by
    clear hf hf'
    induction hw generalizing cs' with
    | nil => cases hw'; rfl
    | cons hp _ ih =>
      cases hw' with
      | cons hp' ht => exact congrArg₂ List.cons (hp.eq hp') (ih _ ht)
  exact eq_of_comp_surjective (surjective_of_isFusedMap (f := v D)
    (g := LinearIsometryEquiv.refl ℂ _) hP) (hf.trans hf'.symm)

/-- **A multiple of a flip is none.** -/
theorem eq_one_of_isIdentityFlip_smul {D : Defect A B} {E : Defect B C} {J : Interval}
    {w : List (supportedDiffeos J × supportedDiffeos J)} {f f' : Flip O D E} {z : ℂ}
    (h : IsIdentityFlip O Φ u v S T D E w f) (h' : IsIdentityFlip O Φ u v S T D E w f')
    (hf : f'.hom.toCLM = z • f.hom.toCLM) (hf₀ : f.hom.toCLM ≠ 0) : z = 1 :=
  smul_left_injective ℂ hf₀ (hf.symm.trans
    ((isIdentityFlip_unique h' h).trans (one_smul ℂ _).symm))

/-! ### Swaps -/

/-- The gluing interval acts faithfully on the vacuum sector of a net. -/
theorem injective_second_vacuum (A : FiniteNet) :
    Function.Injective (O.vacuum (Defect.identity A)).sector.secondBimodule.left := by
  let I : BiInterval := ⟨⟨-(5 / 3), 1, by norm_num⟩, by norm_num, one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, by norm_num, by norm_num⟩
  have h : I.lo ≤ gluingWhite.lo := by norm_num [gluingWhite]
  have hi := injective_upper_of_both (isVacuum_vacuum (O := O) (Defect.identity A)) A.isConformal
    A.isConformal (Defect.identity A).isDefect hI
  intro x y hxy
  have e := fun x => (O.vacuum (Defect.identity A)).sector.upper_white isWhite_gluingWhite hI h
    (A.net.map toGluingWhite x)
  exact A.net.map_injective _ (A.net.map_injective _ (hi ((e x).trans (hxy.trans (e y).symm))))

/-- **The flips keep norms.** -/
theorem isIdentityFlip_norm {D : Defect A B} {E : Defect B C} {J : Interval}
    {w : List (supportedDiffeos J × supportedDiffeos J)} {f : Flip O D E}
    (h : IsIdentityFlip O Φ u v S T D E w f) (x) : ‖f.hom.toCLM x‖ = ‖x‖ := by
  obtain ⟨-, -, -, P, Q, γ, cs, hP, hQ, hγ, hw, hf⟩ := h
  obtain ⟨x, rfl⟩ := surjective_of_isFusedMap (f := v D) (g := LinearIsometryEquiv.refl ℂ _) hP x
  have hc : cs.prod ∈ unitary (B.net.alg J).Elements := by
    clear hf
    induction hw with
    | nil => exact one_mem _
    | cons hp _ ih => exact mul_mem hp.mem_unitary ih
  have hn : ∀ y, ‖γ cs.prod y‖ = ‖y‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem γ hc)
  exact (congrArg norm (DFunLike.congr_fun hf x)).trans <|
    (norm_of_isFusedMap hQ (fun _ => rfl) (u E).norm_map _).trans <| (hn x).trans
      (norm_of_isFusedMap hP (v D).norm_map (fun _ => rfl) x).symm

/-- **There is at most one swap** for an element of the universal central extension. -/
theorem isIdentitySwap_unique {J : Interval} {w : List (supportedDiffeos J × supportedDiffeos J)}
    {s s' : Swap O A} (h : IsIdentitySwap O Φ u v S T A w s)
    (h' : IsIdentitySwap O Φ u v S T A w s') : s = s' := by
  obtain ⟨⟨hu, hl⟩, f, q, r, P, hf, hq, hr, hP, e⟩ := h
  obtain ⟨⟨hu', hl'⟩, f', q', r', P', hf', hq', hr', hP', e'⟩ := h'
  obtain rfl := isLeftQuasiIdentity_unique hq hq'
  obtain rfl := isLeftQuasiIdentity_unique hr hr'
  have hi : Function.Injective f.hom.toCLM :=
    (AddMonoidHomClass.isometry_of_norm _ (isIdentityFlip_norm hf)).injective
  obtain rfl : P = P' := ContinuousLinearMap.ext fun x =>
    hi (q.injective ((e x).trans ((e' x).symm.trans
      (congrArg q (DFunLike.congr_fun (isIdentityFlip_unique hf' hf) (P' x))))))
  have key := eq_of_isFusedMap (g := ContinuousLinearMap.id ℂ _) Function.surjective_id
    (injective_second_vacuum A) hP hP'
  exact Iso.ext (SectorObj.hom_ext (hu.trans hu'.symm) (hl.trans hl'.symm)
    (eq_of_comp_surjective (u (Defect.identity A)).surjective key))

/-- **A multiple of a swap is none.** -/
theorem eq_one_of_isIdentitySwap_smul {J : Interval}
    {w : List (supportedDiffeos J × supportedDiffeos J)} {s s' : Swap O A} {z : ℂ}
    (h : IsIdentitySwap O Φ u v S T A w s) (h' : IsIdentitySwap O Φ u v S T A w s')
    (hs : s'.hom.toCLM = z • s.hom.toCLM) (hs₀ : s.hom.toCLM ≠ 0) : z = 1 := by
  obtain rfl := isIdentitySwap_unique h h'
  exact smul_left_injective ℂ hs₀ (hs.symm.trans (one_smul ℂ _).symm)

/-! ### Passes -/

/-- The closing of the gap is onto. -/
theorem isClosingMap_surjective {L : DefectSector F D}
    {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space} {c} (h : IsClosingMap O r c) :
    Function.Surjective c := fun y => by
  obtain ⟨σ, -, -, -, -, W, -, hc⟩ := h
  refine ⟨O.vacuumIso F (W.symm ((O.vacuumIso D).symm y)), ?_⟩
  exact (hc _).trans ((congrArg (O.vacuumIso D) (W.apply_symm_apply _)).trans
    ((O.vacuumIso D).apply_symm_apply y))

/-- The value of a map of vertical fusions with identical first sectors. -/
theorem isVerticalMap_apply {A B : Net} {D E G G' : BicolouredNet A B}
    {S : StandardForm (E.alg standard).alg} {H : Sector D E} {K : Sector E G}
    {L : Sector D G} {K' : Sector E G'} {L' : Sector D G'} {c : VerticalFusion S H K L}
    {c' : VerticalFusion S H K' L'} {b : K.space →L[ℂ] K'.space} {V}
    (h : IsVerticalMap c c' (ContinuousLinearMap.id ℂ _) b V) (ξ η) :
    V (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ (b η)) :=
  c'.iso.symm_apply_eq.1 (h.map_tmul ξ ξ η fun _ => rfl)

/-- **There is at most one pass along a map.** -/
theorem isPassAlong_unique {H : DefectSector D E} {X : DefectSector F G} {L : DefectSector F D}
    {M : DefectSector G E} {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space}
    {s : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] M.sector.space} {q : X.sector.space ≃ₗᵢ[ℂ] H.sector.space}
    {f f'} (h : IsPassAlong O r s q f) (h' : IsPassAlong O r s q f') : f = f' := by
  obtain ⟨⟨hu, hl⟩, i, j, V, W, c, hi, hj, hc, hV, hW, hf⟩ := h
  obtain ⟨⟨hu', hl'⟩, i', j', V', W', c', hi', hj', hc', hV', hW', hf'⟩ := h'
  obtain rfl := isClosingMap_unique hc hc'
  obtain rfl := hV.unique hV'
  obtain rfl := hW.unique hW'
  have ei : i.toCLM = i'.toCLM := (O.verticalFusion X (O.vacuum G)).ext_tmul fun ξ η => by
    obtain ⟨v, rfl⟩ := (O.vacuumIso G).surjective η
    exact (hi.2.2.map_tmul ξ v).trans (hi'.2.2.map_tmul ξ v).symm
  obtain ⟨e, he, rfl⟩ := exists_iso_of_isTopUnitMap hj
  obtain ⟨e', he', rfl⟩ := exists_iso_of_isTopUnitMap hj'
  obtain rfl := he.unique he'
  refine Iso.ext (SectorObj.hom_ext (hu.trans hu'.symm) (hl.trans hl'.symm)
    ((O.verticalFusion X M).ext_tmul fun ξ η => ?_))
  obtain ⟨ζ, hζ⟩ : ∃ ζ, s (c ζ) = η := by
    obtain ⟨y, rfl⟩ := s.surjective η
    obtain ⟨ζ, rfl⟩ := isClosingMap_surjective hc y
    exact ⟨ζ, rfl⟩
  subst hζ
  let w := (O.verticalFusion X (O.vacuum G)).iso
    ((O.verticalFusion X (O.vacuum G)).product.tmul ξ ζ)
  have hy := (Operations.toCLM_hom_inv e (q (i.toCLM w))).symm
  exact (congrArg f.hom.toCLM (isVerticalMap_apply hV ξ ζ)).symm.trans <| (hf w _ hy).trans <|
    (hf' w _ ((congrArg q (DFunLike.congr_fun ei w)).symm.trans hy)).symm.trans <|
      congrArg f'.hom.toCLM (isVerticalMap_apply hV ξ ζ)

/-- `f` is given by the unit laws of vertical fusion: followed by the bottom identity of `L` it is
the top identity, after `X` has been read as the vacuum sector by `ω`. -/
def IsUnitPass {X : DefectSector F F} (L : DefectSector F D)
    (ω : X.sector.space →L[ℂ] (O.vacuum F).sector.space)
    (f : (O.vertical X L).toObj ≅ (O.vertical L (O.vacuum D)).toObj) : Prop :=
  ∀ b t P, IsBottomUnitMap O L b → IsTopUnitMap O L t →
    IsVerticalMap (O.verticalFusion X L) (O.verticalFusion (O.vacuum F) L) ω
      (ContinuousLinearMap.id ℂ _) P → b.toCLM ∘L f.hom.toCLM = t.toCLM ∘L P

/-- **A pass through the vacuum sector** is given by the unit laws. -/
theorem isPassAlong_vacuum {X : DefectSector F F} {L : DefectSector F D}
    {r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space} {c₀} (hc₀ : IsClosingMap O r c₀)
    {ω : X.sector.space →L[ℂ] (O.vacuum F).sector.space}
    {q : X.sector.space ≃ₗᵢ[ℂ] (O.vacuum D).sector.space} (hq : ∀ x, q x = c₀ (ω x))
    {f : (O.vertical X L).toObj ≅ (O.vertical L (O.vacuum D)).toObj}
    (h : IsPassAlong O (H := O.vacuum D) r r q f) : IsUnitPass L ω f := by
  intro b t P hb ht hP
  obtain ⟨-, i, j, V, W, c, hi, hj, hc, hV, hW, hf⟩ := h
  obtain rfl := isClosingMap_unique hc hc₀
  obtain ⟨e, he, rfl⟩ := exists_iso_of_isTopUnitMap hj
  -- the bottom identity after the identification of vacuum sectors
  have hbW : b.toCLM ∘L W = r ∘L e.hom.toCLM :=
    (O.verticalFusion (O.vacuum D) (O.vacuum D)).ext_tmul fun ξ η => by
      obtain ⟨v, rfl⟩ := (O.vacuumIso D).surjective η
      let ξ' := (O.standard D).boundedVectorsComp (X := (O.vacuum D).sector.toBimodule)
        (X' := L.sector.toBimodule) (r : (O.vacuum D).sector.space →L[ℂ] L.sector.space)
        hW.first_linear ξ
      have e₁ : W ((O.verticalFusion (O.vacuum D) (O.vacuum D)).iso
          ((O.verticalFusion (O.vacuum D) (O.vacuum D)).product.tmul ξ (O.vacuumIso D v))) =
          (O.verticalFusion L (O.vacuum D)).iso
            ((O.verticalFusion L (O.vacuum D)).product.tmul ξ' (O.vacuumIso D v)) :=
        (O.verticalFusion L (O.vacuum D)).iso.symm_apply_eq.1
          (hW.map_tmul ξ ξ' (O.vacuumIso D v) fun _ => rfl)
      exact (congrArg b.toCLM e₁).trans ((hb.2.2.map_tmul ξ' v).trans
        (congrArg r (he.isBottomUnit_vacuum.2.2.map_tmul ξ v).symm))
  refine (O.verticalFusion X L).ext_tmul fun ξ η => ?_
  obtain ⟨ζ, rfl⟩ : ∃ ζ, r (c ζ) = η := by
    obtain ⟨y, rfl⟩ := r.surjective η
    obtain ⟨ζ, rfl⟩ := isClosingMap_surjective hc y
    exact ⟨ζ, rfl⟩
  obtain ⟨v, rfl⟩ := (O.vacuumIso F).surjective ζ
  let w := (O.verticalFusion X (O.vacuum F)).iso
    ((O.verticalFusion X (O.vacuum F)).product.tmul ξ (O.vacuumIso F v))
  have hw := isVerticalMap_apply hV ξ (O.vacuumIso F v)
  have hy := (hq (i.toCLM w)).trans (Operations.toCLM_hom_inv e (c (ω (i.toCLM w)))).symm
  let ξ' := (O.standard F).boundedVectorsComp (X := X.sector.toBimodule)
    (X' := (O.vacuum F).sector.toBimodule) ω hP.first_linear ξ
  obtain ⟨n, hn⟩ := Operations.exists_vacuum_coord ξ'
  have h₁ : b.toCLM (f.hom.toCLM (V w)) = r (c (ω (ξ.1 v))) :=
    (congrArg b.toCLM (hf w _ hy)).trans <| (DFunLike.congr_fun hbW _).trans <|
      (congrArg r (Operations.toCLM_hom_inv e _)).trans
        (congrArg (fun z => r (c (ω z))) (hi.2.2.map_tmul ξ v))
  have h₂ : t.toCLM (P (V w)) = r (c (ω (ξ.1 v))) := by
    let η := r (c (O.vacuumIso F v))
    have e₁ : P (V w) = (O.verticalFusion (O.vacuum F) L).iso
        ((O.verticalFusion (O.vacuum F) L).product.tmul ξ' η) :=
      (congrArg P hw).trans ((O.verticalFusion (O.vacuum F) L).iso.symm_apply_eq.1
        (hP.map_tmul ξ ξ' η fun _ => rfl))
    have e₂ := (DFunLike.congr_fun (hV.second_linear n) (O.vacuumIso F v)).symm
    have e₃ := ((O.isBimoduleUnitary_vacuumIso F).1 n v).symm.trans (hn v).symm
    exact (congrArg t.toCLM e₁).trans <| (ht.2.2.map_tmul ξ' n η hn).trans <| e₂.trans <|
      congrArg (fun z => r (c z)) e₃
  exact (congrArg (fun z => b.toCLM (f.hom.toCLM z)) hw).symm.trans
    ((h₁.trans h₂.symm).trans (congrArg (fun z => t.toCLM (P z)) hw))

/-- **The left pass through a vacuum sector is given by the unit laws** and the `1 ⊠ 1`
isomorphism. -/
theorem isIdentityPass_vacuum {f : LeftPass O (O.vacuum D)} {g : RightPass O (O.vacuum D)}
    (h : IsIdentityPass O Φ u v S T (O.vacuum D) f g) (Ω : VacuumFusion O) :
    IsUnitPass (O.leftUnit D) (Ω.hom (Defect.identity A) D).toCLM f := by
  obtain ⟨⟨hS, -⟩, ⟨q, hq, hf⟩, -⟩ := h
  obtain ⟨σ, c, hσ, hc, -⟩ := exists_left_natural hq Ω
  exact isPassAlong_vacuum ((isClosingMap_left_iff hS hσ).2 hc)
    (isLeftQuasiIdentity_vacuum hq Ω hσ hc) hf

/-- **The right pass through a vacuum sector is given by the unit laws** and the `1 ⊠ 1`
isomorphism. -/
theorem isIdentityPass_vacuum_right {f : LeftPass O (O.vacuum D)} {g : RightPass O (O.vacuum D)}
    (h : IsIdentityPass O Φ u v S T (O.vacuum D) f g) (Ω : VacuumFusion O) :
    IsUnitPass (O.rightUnit D) (Ω.hom D (Defect.identity B)).toCLM g := by
  obtain ⟨⟨-, hT⟩, -, q, hq, hg⟩ := h
  obtain ⟨σ, c, hσ, hc, -⟩ := exists_right_natural hq Ω
  exact isPassAlong_vacuum ((isClosingMap_right_iff hT hσ).2 hc)
    (isRightQuasiIdentity_vacuum hq Ω hσ hc) hg

/-- **The passes of a vacuum sector do not depend on the collapse** nor on the identifications of
the identity sectors with vacuum sectors. -/
theorem isIdentityPass_vacuum_unique {Φ' : ℝ → ℝ} {u' : LeftReading O} {v' : RightReading O}
    {S' T' : DefectObj ⥤ SectorObj} {f f' : LeftPass O (O.vacuum D)}
    {g g' : RightPass O (O.vacuum D)} (h : IsIdentityPass O Φ u v S T (O.vacuum D) f g)
    (h' : IsIdentityPass O Φ' u' v' S' T' (O.vacuum D) f' g') : f = f' ∧ g = g' := by
  have hr : ∀ {D' : Defect A B} {H K : DefectSector D' D'}
      (ω : (⟨A, B, D', D', H⟩ : SectorObj) ⟶ ⟨A, B, D', D', K⟩),
      SectorObj.lowerFunctor.map ω = 𝟙 (⟨A, B, D'⟩ : DefectObj) → ∀ y,
        ω.toCLM ∘L (H.sector.toBimodule.right y).unop =
          (K.sector.toBimodule.right y).unop ∘L ω.toCLM := fun ω hω y =>
    comp_lower_of_map_eq_id hω _ BiInterval.isLower_standard_reverse _
  have hi : ∀ {X Y : SectorObj} (e : X ≅ Y), Function.Injective (SectorHom.toCLM e.hom) := fun e =>
    Function.LeftInverse.injective (Operations.toCLM_hom_inv e.symm)
  let Ω := vacuumFusion O
  have k := isIdentityPass_vacuum h Ω
  have k' := isIdentityPass_vacuum h' Ω
  have l := isIdentityPass_vacuum_right h Ω
  have l' := isIdentityPass_vacuum_right h' Ω
  obtain ⟨-, ⟨-, -, ⟨fu, fl⟩, -⟩, -, -, ⟨gu, gl⟩, -⟩ := h
  obtain ⟨-, ⟨-, -, ⟨fu', fl'⟩, -⟩, -, -, ⟨gu', gl'⟩, -⟩ := h'
  constructor
  · obtain ⟨b, hb⟩ := O.exists_isBottomUnit (O.leftUnit D)
    obtain ⟨t, ht⟩ := O.exists_isTopUnit (O.leftUnit D)
    obtain ⟨P, hP⟩ := exists_isVerticalMap
      (O.verticalFusion (O.whiskerLeft _ (O.vacuum D)) (O.leftUnit D))
      (O.verticalFusion (O.vacuum _) (O.leftUnit D)) (hr _ (Ω.hom_boundary _ D).2)
      (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    exact Iso.ext (SectorObj.hom_ext (fu.trans fu'.symm) (fl.trans fl'.symm)
      (ContinuousLinearMap.ext fun x => hi b (DFunLike.congr_fun
        ((k _ _ _ hb ht hP).trans (k' _ _ _ hb ht hP).symm) x)))
  · obtain ⟨b, hb⟩ := O.exists_isBottomUnit (O.rightUnit D)
    obtain ⟨t, ht⟩ := O.exists_isTopUnit (O.rightUnit D)
    obtain ⟨P, hP⟩ := exists_isVerticalMap
      (O.verticalFusion (O.whiskerRight (O.vacuum D) _) (O.rightUnit D))
      (O.verticalFusion (O.vacuum _) (O.rightUnit D)) (hr _ (Ω.hom_boundary D _).2)
      (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    exact Iso.ext (SectorObj.hom_ext (gu.trans gu'.symm) (gl.trans gl'.symm)
      (ContinuousLinearMap.ext fun x => hi b (DFunLike.congr_fun
        ((l _ _ _ hb ht hP).trans (l' _ _ _ hb ht hP).symm) x)))

/-- **The passes of a sector are unique.** -/
theorem isIdentityPass_unique {H : DefectSector D E} {f f' : LeftPass O H} {g g' : RightPass O H}
    (h : IsIdentityPass O Φ u v S T H f g) (h' : IsIdentityPass O Φ u v S T H f' g') :
    f = f' ∧ g = g' := by
  obtain ⟨-, ⟨q, hq, hf⟩, r, hr, hg⟩ := h
  obtain ⟨-, ⟨q', hq', hf'⟩, r', hr', hg'⟩ := h'
  obtain rfl := isLeftQuasiIdentity_unique hq hq'
  obtain rfl := isRightQuasiIdentity_unique hr hr'
  exact ⟨isPassAlong_unique hf hf', isPassAlong_unique hg hg'⟩

/-- **Multiples of the passes are none.** -/
theorem eq_one_of_isIdentityPass_smul {H : DefectSector D E} {f f' : LeftPass O H}
    {g g' : RightPass O H} {z w : ℂ}
    (h : IsIdentityPass O Φ u v S T H f g) (h' : IsIdentityPass O Φ u v S T H f' g')
    (hf : f'.hom.toCLM = z • f.hom.toCLM) (hg : g'.hom.toCLM = w • g.hom.toCLM)
    (hf₀ : f.hom.toCLM ≠ 0) (hg₀ : g.hom.toCLM ≠ 0) : z = 1 ∧ w = 1 :=
  let e := isIdentityPass_unique h' h
  ⟨smul_left_injective ℂ hf₀ ((hf.symm.trans (congrArg (SectorHom.toCLM ·.hom) e.1)).trans
      (one_smul ℂ _).symm),
    smul_left_injective ℂ hg₀ ((hg.symm.trans (congrArg (SectorHom.toCLM ·.hom) e.2)).trans
      (one_smul ℂ _).symm)⟩

/-! ### Other choices -/

section Change

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] (r r' : H ≃ₗᵢ[ℂ] K)

/-- The map of a sector to itself that leads from one reading of a vacuum sector in it to
another. -/
abbrev change : K →L[ℂ] K :=
  (r.symm.trans r' : K →L[ℂ] K)

theorem change_apply (x : H) : change r r' (r x) = r' x :=
  congrArg r' (r.symm_apply_apply x)

theorem change_comp {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (w : X →L[ℂ] H) :
    change r r' ∘L (r : H →L[ℂ] K) ∘L w = (r' : H →L[ℂ] K) ∘L w :=
  ContinuousLinearMap.ext fun x => change_apply r r' (w x)

theorem change_comp_self : change r r' ∘L (r : H →L[ℂ] K) = r' :=
  ContinuousLinearMap.ext (change_apply r r')

/-- What acts alike in both readings commutes with the change of reading. -/
theorem change_comm {x : H →L[ℂ] H} {y : K →L[ℂ] K}
    (h : (r : H →L[ℂ] K) ∘L x = y ∘L (r : H →L[ℂ] K))
    (h' : (r' : H →L[ℂ] K) ∘L x = y ∘L (r' : H →L[ℂ] K)) :
    change r r' ∘L y = y ∘L change r r' := ContinuousLinearMap.ext fun η => by
  obtain ⟨ζ, rfl⟩ := r.surjective η
  exact (congrArg (change r r') (DFunLike.congr_fun h ζ)).symm.trans ((change_apply r r' _).trans
    ((DFunLike.congr_fun h' ζ).trans (congrArg y (change_apply r r' ζ).symm)))

end Change

/-- **Other readings of the vacuum sectors change a pass by automorphisms** of the sectors that they
are read in. -/
theorem isPassAlong_conj {H : DefectSector D E} {X : DefectSector F G} {L : DefectSector F D}
    {M : DefectSector G E} {r r' : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space}
    {s s' : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] M.sector.space}
    {q : X.sector.space ≃ₗᵢ[ℂ] H.sector.space} {c} (hs : IsClosingMap O s c)
    (hs' : IsClosingMap O s' c) {f f'} (h : IsPassAlong O r s q f) (h' : IsPassAlong O r' s' q f') :
    ∃ P Q, IsVerticalMap (O.verticalFusion X M) (O.verticalFusion X M) (ContinuousLinearMap.id ℂ _)
        (change s s') P ∧
      IsVerticalMap (O.verticalFusion L H) (O.verticalFusion L H) (change r r')
        (ContinuousLinearMap.id ℂ _) Q ∧ f'.hom.toCLM ∘L P = Q ∘L f.hom.toCLM := by
  obtain ⟨-, i, j, V, W, c₁, hi, hj, hc, hV, hW, hf⟩ := h
  obtain ⟨-, i', j', V', W', c₂, hi', hj', hc', hV', hW', hf'⟩ := h'
  obtain rfl := isClosingMap_unique hc hs
  obtain rfl := isClosingMap_unique hc' hs'
  have ei : i.toCLM = i'.toCLM := (O.verticalFusion X (O.vacuum G)).ext_tmul fun ξ η => by
    obtain ⟨v, rfl⟩ := (O.vacuumIso G).surjective η
    exact (hi.2.2.map_tmul ξ v).trans (hi'.2.2.map_tmul ξ v).symm
  obtain ⟨e, he, rfl⟩ := exists_iso_of_isTopUnitMap hj
  obtain ⟨e', he', rfl⟩ := exists_iso_of_isTopUnitMap hj'
  obtain rfl := he.unique he'
  have hsc (η : M.sector.space) : ∃ ζ, s (c₂ ζ) = η := by
    obtain ⟨y, rfl⟩ := s.surjective η
    obtain ⟨ζ, rfl⟩ := isClosingMap_surjective hc y
    exact ⟨ζ, rfl⟩
  obtain ⟨P, hP⟩ := exists_isVerticalMap (O.verticalFusion X M) (O.verticalFusion X M)
    (a := ContinuousLinearMap.id ℂ _) (b := change s s') (fun _ => rfl)
    fun n => ContinuousLinearMap.ext fun η => by
      obtain ⟨ζ, rfl⟩ := hsc η
      exact (congrArg (change s s') (DFunLike.congr_fun (hV.second_linear n) ζ)).symm.trans
        ((change_apply s s' _).trans ((DFunLike.congr_fun (hV'.second_linear n) ζ).trans
          (congrArg _ (change_apply s s' _).symm)))
  obtain ⟨Q, hQ⟩ := exists_isVerticalMap (O.verticalFusion L H) (O.verticalFusion L H)
    (a := change r r') (b := ContinuousLinearMap.id ℂ _)
    (fun n => change_comm r r' (hW.first_linear n) (hW'.first_linear n)) fun _ => rfl
  have hQW : Q ∘L W = W' := (O.verticalFusion (O.vacuum D) H).ext_tmul fun ξ η => by
    let ξ₁ := (O.standard D).boundedVectorsComp (X := (O.vacuum D).sector.toBimodule)
      (X' := L.sector.toBimodule) (r : (O.vacuum D).sector.space →L[ℂ] L.sector.space)
      hW.first_linear ξ
    let ξ₂ := (O.standard D).boundedVectorsComp (X := (O.vacuum D).sector.toBimodule)
      (X' := L.sector.toBimodule) (r' : (O.vacuum D).sector.space →L[ℂ] L.sector.space)
      hW'.first_linear ξ
    exact (congrArg Q ((O.verticalFusion L H).iso.symm_apply_eq.1
      (hW.map_tmul ξ ξ₁ η fun _ => rfl))).trans (((O.verticalFusion L H).iso.symm_apply_eq.1
        (hQ.map_tmul ξ₁ ξ₂ η fun v => (change_apply r r' (ξ.1 v)).symm)).trans
          ((O.verticalFusion L H).iso.symm_apply_eq.1 (hW'.map_tmul ξ ξ₂ η fun _ => rfl)).symm)
  refine ⟨P, Q, hP, hQ, (O.verticalFusion X M).ext_tmul fun ξ η => ?_⟩
  obtain ⟨ζ, rfl⟩ := hsc η
  let w := (O.verticalFusion X (O.vacuum G)).iso
    ((O.verticalFusion X (O.vacuum G)).product.tmul ξ ζ)
  have hy := (Operations.toCLM_hom_inv e (q (i.toCLM w))).symm
  have hPV : P ((O.verticalFusion X M).iso ((O.verticalFusion X M).product.tmul ξ (s (c₂ ζ)))) =
      V' w := (isVerticalMap_apply hP ξ _).trans ((congrArg (fun η => (O.verticalFusion X M).iso
        ((O.verticalFusion X M).product.tmul ξ η)) (change_apply s s' (c₂ ζ))).trans
          (isVerticalMap_apply hV' ξ ζ).symm)
  exact (congrArg f'.hom.toCLM hPV).trans <|
    (hf' w _ ((congrArg q (DFunLike.congr_fun ei w)).symm.trans hy)).trans <|
      (DFunLike.congr_fun hQW _).symm.trans (congrArg Q ((hf w _ hy).symm.trans
        (congrArg f.hom.toCLM (isVerticalMap_apply hV ξ ζ))))

variable {u' : LeftReading O} {v' : RightReading O} {S' T' : DefectObj ⥤ SectorObj}

/-- **Other identity sectors change the passes by their automorphisms**, so the choices do no harm:
the automorphisms `u' u⁻¹` and `v' v⁻¹` of the identity sectors carry the passes for one choice to
those for the other. -/
theorem isIdentityPass_conj {H : DefectSector D E} {f f' : LeftPass O H} {g g' : RightPass O H}
    (h : IsIdentityPass O Φ u v S T H f g) (h' : IsIdentityPass O Φ u' v' S' T' H f' g') :
    (∃ P Q, IsVerticalMap (O.verticalFusion (O.whiskerLeft _ H) (O.leftUnit E))
        (O.verticalFusion (O.whiskerLeft _ H) (O.leftUnit E)) (ContinuousLinearMap.id ℂ _)
          (change (u E) (u' E)) P ∧
      IsVerticalMap (O.verticalFusion (O.leftUnit D) H) (O.verticalFusion (O.leftUnit D) H)
        (change (u D) (u' D)) (ContinuousLinearMap.id ℂ _) Q ∧
      f'.hom.toCLM ∘L P = Q ∘L f.hom.toCLM) ∧
    ∃ P Q, IsVerticalMap (O.verticalFusion (O.whiskerRight H _) (O.rightUnit E))
        (O.verticalFusion (O.whiskerRight H _) (O.rightUnit E)) (ContinuousLinearMap.id ℂ _)
          (change (v E) (v' E)) P ∧
      IsVerticalMap (O.verticalFusion (O.rightUnit D) H) (O.verticalFusion (O.rightUnit D) H)
        (change (v D) (v' D)) (ContinuousLinearMap.id ℂ _) Q ∧
      g'.hom.toCLM ∘L P = Q ∘L g.hom.toCLM := by
  obtain ⟨⟨hS, hT⟩, ⟨q, hq, hf⟩, r, hr, hg⟩ := h
  obtain ⟨⟨hS', hT'⟩, ⟨q', hq', hf'⟩, r', hr', hg'⟩ := h'
  obtain rfl := isLeftQuasiIdentity_unique hq hq'
  obtain rfl := isRightQuasiIdentity_unique hr hr'
  obtain ⟨-, ⟨-, τ, -, hτ, -⟩, -⟩ := hq
  obtain ⟨-, ⟨-, σ, -, hσ, -⟩, -⟩ := hr
  obtain ⟨-, -, -, -, -, c, -, -, hc, -⟩ := id hf
  obtain ⟨-, -, -, -, -, d, -, -, hd, -⟩ := id hg
  exact ⟨isPassAlong_conj hc ((isClosingMap_left_iff hS' hτ).2 ((isClosingMap_left_iff hS hτ).1 hc))
      hf hf',
    isPassAlong_conj hd ((isClosingMap_right_iff hT' hσ).2 ((isClosingMap_right_iff hT hσ).1 hd))
      hg hg'⟩

/-- **Other choices change the identity expansions by automorphisms of the identity sectors**, and
the `1 ⊠ 1` isomorphism leaves no choice. -/
theorem isIdentityExpansion_conj {Ω' : VacuumFusion O} {Φ' : ℝ → ℝ} {D : Defect A B}
    {E : Defect B C} {f f' : LeftExpansion O D E} {g g' : RightExpansion O D E}
    (h : IsIdentityExpansion O Ω Φ u v S T D E f g)
    (h' : IsIdentityExpansion O Ω' Φ' u' v' S' T' D E f' g') :
    (∃ P, IsFusedMap (O.rightFusion (O.leftUnit D) E) (O.rightFusion (O.leftUnit D) E)
        (change (u D) (u' D)) (ContinuousLinearMap.id ℂ _) P ∧
      f'.hom.toCLM ∘L P = change (u (O.comp D E)) (u' (O.comp D E)) ∘L f.hom.toCLM) ∧
    ∃ Q, IsFusedMap (O.leftFusion D (O.rightUnit E)) (O.leftFusion D (O.rightUnit E))
        (ContinuousLinearMap.id ℂ _) (change (v E) (v' E)) Q ∧
      g'.hom.toCLM ∘L Q = change (v (O.comp D E)) (v' (O.comp D E)) ∘L g.hom.toCLM := by
  obtain ⟨-, -, P, Q, hP, hQ, hf, hg⟩ := h
  obtain ⟨-, -, P', Q', hP', hQ', hf', hg'⟩ := h'
  have hΩ : Ω.hom D E = Ω'.hom D E := (Ω'.isPositiveUnitary_iff D E _).1 (Ω.isPositiveUnitary D E)
  constructor
  · have hc : CommutesFirst (O.leftUnit D).sector (O.leftUnit D).sector (change (u D) (u' D)) :=
      fun n => change_comm (u D) (u' D) (hP.first_linear n) (hP'.first_linear n)
    obtain ⟨R, hR⟩ := exists_isPairMap (O.rightFusion (O.leftUnit D) E)
      (O.rightFusion (O.leftUnit D) E) hc (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    have hR' := isFusedMap_of_isPairMap hc (fun _ => rfl) hR
    have hRP := (hR'.comp hP).isPairMap
    rw [change_comp_self, ContinuousLinearMap.id_comp] at hRP
    obtain rfl := hP'.isPairMap.unique hP'.first_linear hRP
    refine ⟨R, hR', eq_of_comp_surjective (surjective_of_isFusedMap (f := u D)
      (g := LinearIsometryEquiv.refl ℂ _) hP) ?_⟩
    exact hf'.trans ((congrArg _ (congrArg SectorHom.toCLM hΩ.symm)).trans
      ((change_comp _ _ _).symm.trans (congrArg _ hf.symm)))
  · have hc : CommutesSecond (O.rightUnit E).sector (O.rightUnit E).sector (change (v E) (v' E)) :=
      fun n => change_comm (v E) (v' E) (hQ.second_linear n) (hQ'.second_linear n)
    obtain ⟨R, hR⟩ := exists_isPairMap (O.leftFusion D (O.rightUnit E))
      (O.leftFusion D (O.rightUnit E)) (a := ContinuousLinearMap.id ℂ _) (fun _ => rfl) hc
    have hR' := isFusedMap_of_isPairMap (fun _ => rfl) hc hR
    have hRQ := (hR'.comp hQ).isPairMap
    rw [change_comp_self, ContinuousLinearMap.id_comp] at hRQ
    obtain rfl := hQ'.isPairMap.unique hQ'.first_linear hRQ
    refine ⟨R, hR', eq_of_comp_surjective (surjective_of_isFusedMap
      (f := LinearIsometryEquiv.refl ℂ _) (g := v E) hQ) ?_⟩
    exact hg'.trans ((congrArg _ (congrArg SectorHom.toCLM hΩ.symm)).trans
      ((change_comp _ _ _).symm.trans (congrArg _ hg.symm)))

/-- **Other identity sectors change the flip by their automorphisms.** -/
theorem isIdentityFlip_conj {D : Defect A B} {E : Defect B C} {J : Interval}
    {w : List (supportedDiffeos J × supportedDiffeos J)} {f f' : Flip O D E}
    (h : IsIdentityFlip O Φ u v S T D E w f) (h' : IsIdentityFlip O Φ u' v' S' T' D E w f') :
    ∃ P Q, IsFusedMap (O.rightFusion (O.rightUnit D) E) (O.rightFusion (O.rightUnit D) E)
        (change (v D) (v' D)) (ContinuousLinearMap.id ℂ _) P ∧
      IsFusedMap (O.leftFusion D (O.leftUnit E)) (O.leftFusion D (O.leftUnit E))
        (ContinuousLinearMap.id ℂ _) (change (u E) (u' E)) Q ∧
      f'.hom.toCLM ∘L P = Q ∘L f.hom.toCLM := by
  obtain ⟨-, -, ⟨hJ₁, hJ₂, -⟩, P, Q, γ, cs, hP, hQ, hγ, hw, hf⟩ := h
  obtain ⟨-, -, -, P', Q', γ', cs', hP', hQ', hγ', hw', hf'⟩ := h'
  obtain rfl := isMiddleRep_unique B.isConformal ⟨hJ₁, hJ₂⟩ hγ hγ'
  obtain rfl : cs = cs' := by
    clear hf hf'
    induction hw generalizing cs' with
    | nil => cases hw'; rfl
    | cons hp _ ih =>
      cases hw' with
      | cons hp' ht => exact congrArg₂ List.cons (hp.eq hp') (ih _ ht)
  have hb : CommutesFirst (O.rightUnit D).sector (O.rightUnit D).sector (change (v D) (v' D)) :=
    fun n => change_comm (v D) (v' D) (hP.first_linear n) (hP'.first_linear n)
  have ha : CommutesSecond (O.leftUnit E).sector (O.leftUnit E).sector (change (u E) (u' E)) :=
    fun n => change_comm (u E) (u' E) (hQ.second_linear n) (hQ'.second_linear n)
  obtain ⟨M, hM⟩ := exists_isPairMap (O.rightFusion (O.rightUnit D) E)
    (O.rightFusion (O.rightUnit D) E) hb (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hM := isFusedMap_of_isPairMap hb (fun _ => rfl) hM
  obtain ⟨N, hN⟩ := exists_isPairMap (O.leftFusion D (O.leftUnit E)) (O.leftFusion D (O.leftUnit E))
    (commutesFirst_id _) ha
  have hN := isFusedMap_of_isPairMap (commutesFirst_id _) ha hN
  have hMP := hM.comp hP
  have hNQ := hN.comp hQ
  rw [change_comp_self] at hMP hNQ
  obtain rfl : M ∘L P = P' := hMP.isPairMap.unique hMP.first_linear hP'.isPairMap
  obtain rfl : N ∘L Q = Q' := hNQ.isPairMap.unique hNQ.first_linear hQ'.isPairMap
  exact ⟨M, N, hM, hN, eq_of_comp_surjective (surjective_of_isFusedMap (f := v D)
    (g := LinearIsometryEquiv.refl ℂ _) hP) (hf'.trans (congrArg (N ∘L ·) hf.symm))⟩

/-- **Two readings of a vacuum sector as the left identity sector** differ by an automorphism of
it. -/
theorem exists_hom_change (hS : IsLeftUnitFunctor O Φ u S) (hS' : IsLeftUnitFunctor O Φ u' S') {σ}
    (hσ : IsLeftCollapseIso O Φ D σ) :
    ∃ a : Sector.Hom (O.leftUnit D).sector (O.leftUnit D).sector,
      a.toCLM = change (u D) (u' D) := by
  have hl := (hS.twist.1 D).2.2 BiInterval.isLower_standard_reverse le_rfl le_rfl
  have hl' := (hS'.twist.1 D).2.2 BiInterval.isLower_standard_reverse le_rfl le_rfl
  exact Sector.exists_hom A.isConformal B.isConformal (O.comp _ D).isDefect D.isDefect
    { toCLM := change (u D) (u' D)
      comp_left := fun x => ContinuousLinearMap.ext fun ξ => by
        obtain ⟨ξ, rfl⟩ := (u D).surjective ξ
        refine (congrArg (change _ _) (leftUnit_upper hS hσ x ξ).symm).trans ?_
        refine (change_apply _ _ _).trans ((leftUnit_upper hS' hσ x ξ).trans ?_)
        exact congrArg _ (change_apply _ _ ξ).symm
      comp_right := fun y => ContinuousLinearMap.ext fun ξ => by
        obtain ⟨ξ, rfl⟩ := (u D).surjective ξ
        refine (congrArg (change _ _) (hl _ ξ).symm).trans ((change_apply _ _ _).trans ?_)
        exact (hl' _ ξ).trans (congrArg _ (change_apply _ _ ξ).symm) }

/-- **Other identity sectors change the swap by their automorphisms.** -/
theorem isIdentitySwap_conj {J : Interval} {w : List (supportedDiffeos J × supportedDiffeos J)}
    {s s' : Swap O A} (h : IsIdentitySwap O Φ u v S T A w s)
    (h' : IsIdentitySwap O Φ u' v' S' T' A w s') :
    s'.hom.toCLM ∘L change (u (Defect.identity A)) (u' (Defect.identity A)) =
      change (v (Defect.identity A)) (v' (Defect.identity A)) ∘L s.hom.toCLM := by
  obtain ⟨-, f, q, r, P, hf, hq, hr, hP, e⟩ := h
  obtain ⟨-, f', q', r', P', hf', hq', hr', hP', e'⟩ := h'
  obtain rfl := isLeftQuasiIdentity_unique hq hq'
  obtain rfl := isLeftQuasiIdentity_unique hr hr'
  obtain ⟨M, N, hM, hN, h⟩ := isIdentityFlip_conj hf hf'
  obtain ⟨σ, -, hσ, -⟩ := hr.2.1
  obtain ⟨a, ha⟩ := exists_hom_change hf.1.1 hf'.1.1 hσ
  have hi : Function.Injective f'.hom.toCLM :=
    (AddMonoidHomClass.isometry_of_norm _ (isIdentityFlip_norm hf')).injective
  have hMP : M ∘L P = P' := ContinuousLinearMap.ext fun y => hi (q.injective (by
    refine (congrArg q (DFunLike.congr_fun h (P y))).trans ?_
    refine (isLeftQuasiIdentity_natural hq hq a (ha ▸ hN) _).trans ?_
    exact (congrArg a.toCLM (e y)).trans ((DFunLike.congr_fun ha _).trans
      ((change_apply _ _ _).trans (e' y).symm))))
  refine ContinuousLinearMap.ext fun ξ => ?_
  obtain ⟨ξ, rfl⟩ := (u (Defect.identity A)).surjective ξ
  refine (congrArg s'.hom.toCLM (change_apply _ _ ξ)).trans ?_
  exact DFunLike.congr_fun (eq_of_isFusedMap (g := ContinuousLinearMap.id ℂ _)
    Function.surjective_id (injective_second_vacuum A) hP' (hMP ▸ hM.comp hP)) ξ

/-! ### The trivial net -/

/-- The composite of the identity defect of the trivial net with itself has scalar algebras. -/
theorem isScalar_comp (O : FieldTheoryResults.ConformalNets.Operations) (I : BiInterval) :
    IsScalar ((O.comp Line.defect Line.defect).net.alg I).alg := fun x => by
  let h := O.compUnit.iso.hom I
  obtain ⟨r, hr⟩ := ConformalNet.TensorUnit.isScalar_scalarAlgebra (h x)
  refine ⟨r, (O.compUnit.iso.bijective I).1 (hr.trans ?_)⟩
  show r • 1 = h.toStarAlgHom (r • 1)
  rw [map_smul, map_one]

/-- Unitaries from a vacuum sector with a scalar algebra differ by a scalar. -/
theorem exists_eq_smul (hD : IsScalar (D.net.alg standard).alg) {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (r r' : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] X) :
    ∃ z : ℂ, ∀ x, r' x = z • r x := by
  rcases subsingleton_or_nontrivial (O.standard D).space with h | h
  · refine ⟨1, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (O.vacuumIso D).surjective x
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, smul_zero]
  · obtain ⟨e, he⟩ := exists_norm_eq (O.standard D).space zero_le_one
    obtain ⟨y, hy⟩ := (O.vacuumIso D).surjective (r.symm (r' (O.vacuumIso D e)))
    refine ⟨inner ℂ e y, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (O.vacuumIso D).surjective x
    have h₁ : r' (O.vacuumIso D e) = inner ℂ e y • r (O.vacuumIso D e) := by
      rw [← map_smul, ← map_smul, ← hD.eq_inner_smul _ he, hy, r.apply_symm_apply]
    rw [hD.eq_inner_smul _ he x, map_smul, map_smul, map_smul, h₁, smul_comm]

/-- An isomorphism into a scalar algebra is unique. -/
theorem eq_of_isScalar {M N : VonNeumannAlgCat.{0}} (hN : IsScalar N.alg)
    {σ σ' : NormalStarAlgHom M.alg N.alg} (h : Function.Injective σ.toStarAlgHom) : σ = σ' := by
  refine NormalStarAlgHom.ext fun x => ?_
  obtain ⟨r, hr⟩ := hN (σ x)
  obtain rfl : x = r • 1 := h (hr.trans ((map_smul σ.toStarAlgHom r 1).trans
    (congrArg (r • ·) (map_one σ.toStarAlgHom))).symm)
  exact hr.trans ((map_smul σ'.toStarAlgHom r 1).trans
    (congrArg (r • ·) (map_one σ'.toStarAlgHom))).symm

section Trivial

variable {Φ' : ℝ → ℝ} {u' : LeftReading O} {v' : RightReading O} {S' T' : DefectObj ⥤ SectorObj}

/-- **On the trivial net the swap and the flip fix each other**: if multiples of both are a swap and
a flip for other choices, the product of the factors is one. -/
theorem mul_eq_one_of_isIdentitySwap {J J' : Interval}
    {w : List (supportedDiffeos J × supportedDiffeos J)}
    {w' : List (supportedDiffeos J' × supportedDiffeos J')} {s s' : Swap O FiniteNet.trivial}
    {f f' : Flip O Line.defect Line.defect} {a b : ℂ}
    (hs : IsIdentitySwap O Φ u v S T FiniteNet.trivial w s)
    (hs' : IsIdentitySwap O Φ' u' v' S' T' FiniteNet.trivial w' s')
    (hf : IsIdentityFlip O Φ u v S T Line.defect Line.defect w f)
    (hf' : IsIdentityFlip O Φ' u' v' S' T' Line.defect Line.defect w' f')
    (ea : s'.hom.toCLM = a • s.hom.toCLM) (eb : f'.hom.toCLM = b • f.hom.toCLM) : a * b = 1 := by
  obtain ⟨-, f₁, q, r, P, hf₁, hq, hr, hP, e⟩ := hs
  obtain ⟨-, f₂, q', r', P', hf₂, hq', hr', hP', e'⟩ := hs'
  rw [isIdentityFlip_unique hf₁ hf] at e
  rw [isIdentityFlip_unique hf₂ hf', eb] at e'
  obtain rfl := isLeftQuasiIdentity_congr (fun h _ => eq_of_isScalar (isScalar_comp O _) h.1.1)
    hq hq'
  obtain rfl := isLeftQuasiIdentity_congr (fun h _ => eq_of_isScalar
    TrivialOperations.isScalar_defect h.1.1) hr hr'
  obtain ⟨z, hz⟩ := exists_eq_smul TrivialOperations.isScalar_defect (u Line.defect) (u' _)
  obtain rfl : P' = (a * z) • P := by
    refine (eq_smul_of_isFusedMap hP hP' (y := a * z) (z := 1) (ContinuousLinearMap.ext fun x => ?_)
      (one_smul ℂ _).symm).trans (by rw [mul_one])
    exact (congrArg (fun y => s'.hom.toCLM y) (hz x)).trans <| (DFunLike.congr_fun ea _).trans <|
      (congrArg (a • ·) (map_smul s.hom.toCLM z _)).trans (smul_smul a z _)
  obtain ⟨y, hy⟩ := TrivialOperations.exists_ne_zero_whiskerRight O
  have hy₀ : u' Line.defect (r y) ≠ 0 := fun h =>
    hy (r.map_eq_zero_iff.1 ((u' Line.defect).map_eq_zero_iff.1 h))
  have h₁ : q ((b • f.hom.toCLM) (((a * z) • P) y)) = (b * (a * z)) • q (f.hom.toCLM (P y)) :=
    (map_smul q b _).trans <| (congrArg (fun x => b • q x) (map_smul f.hom.toCLM _ _)).trans <|
      (congrArg (b • ·) (map_smul q _ _)).trans (smul_smul _ _ _)
  have h₂ : (a * b) • u' Line.defect (r y) = u' Line.defect (r y) :=
    (congrArg _ (hz _)).trans ((smul_smul _ _ _).trans ((congrArg₂ (· • ·) (by ring)
      (e y).symm).trans (h₁.symm.trans (e' y))))
  exact smul_left_injective ℂ hy₀ (h₂.trans (one_smul ℂ _).symm)

/-- Two readings of the vacuum sectors of the identity defect of the trivial net and of its
composite with itself that are natural for the same map differ by one scalar. -/
theorem exists_eq_smul_of_natural {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {r r' : (O.vacuum (O.comp Line.defect Line.defect)).sector.space ≃ₗᵢ[ℂ] X}
    {s s' : (O.vacuum Line.defect).sector.space ≃ₗᵢ[ℂ] Y} {k : X →L[ℂ] Y} {g σ}
    (hg : IsVacuumMap (X := (O.vacuum (O.comp Line.defect Line.defect)).sector.toBimodule)
      (X' := (O.vacuum Line.defect).sector.toBimodule) σ (O.vacuumIso _) (O.vacuumIso _) g)
    (h : ∀ x, k (r x) = s (g x)) (h' : ∀ x, k (r' x) = s' (g x)) :
    ∃ z : ℂ, (∀ x, s' x = z • s x) ∧ ∀ x, r' x = z • r x := by
  obtain ⟨z, hz⟩ := exists_eq_smul TrivialOperations.isScalar_defect s s'
  obtain ⟨y, hy⟩ := exists_eq_smul (isScalar_comp O standard) r r'
  obtain ⟨x, hx⟩ := TrivialOperations.exists_norm_eq_one_vacuum O
  obtain ⟨x, rfl⟩ : ∃ w, g w = x := by
    obtain ⟨-, -, -, W, -, hW⟩ := hg
    exact ⟨O.vacuumIso _ (W.symm ((O.vacuumIso Line.defect).symm x)), (hW _).trans ((congrArg
      (O.vacuumIso _) (W.apply_symm_apply _)).trans ((O.vacuumIso _).apply_symm_apply x))⟩
  have e : z • s (g x) = y • s (g x) := (hz _).symm.trans <| (h' x).symm.trans <|
    (congrArg k (hy x)).trans <| (map_smul k y _).trans (congrArg (y • ·) (h x))
  obtain rfl : z = y := smul_left_injective ℂ (fun h => one_ne_zero (hx.symm.trans
    (norm_eq_zero.2 (s.map_eq_zero_iff.1 h)))) e
  exact ⟨z, hz, hy⟩

/-- A scalar that two commuting squares with proportional sides fix. -/
theorem eq_one_of_comp {X X' Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup X'] [NormedSpace ℂ X'] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {P : X →L[ℂ] X'} {f : X' →L[ℂ] Z}
    {W : X →L[ℂ] Y} {r r' : Y ≃ₗᵢ[ℂ] Z} {a z : ℂ} (hr : ∀ x, r' x = z • r x)
    (h : f ∘L P = r ∘L W) (h' : (a • f) ∘L (z • P) = r' ∘L W) {y} (hy : W y ≠ 0) : a = 1 := by
  have h₁ : f (P y) = r (W y) := DFunLike.congr_fun h y
  have h₂ : a • f (z • P y) = r' (W y) := DFunLike.congr_fun h' y
  rw [map_smul, h₁, ← hr] at h₂
  exact smul_left_injective ℂ (r'.map_eq_zero_iff.not.2 hy) (h₂.trans (one_smul ℂ _).symm)

/-- **On the trivial net the functors of identity sectors fix the identity expansions**: no multiple
of them is one, whatever the other choices are. -/
theorem eq_one_of_unitFunctors {Ω' : VacuumFusion O}
    {f f' : LeftExpansion O Line.defect Line.defect}
    {g g' : RightExpansion O Line.defect Line.defect} {a b : ℂ}
    (h : IsIdentityExpansion O Ω Φ u v S T Line.defect Line.defect f g)
    (h' : IsIdentityExpansion O Ω' Φ' u' v' S T Line.defect Line.defect f' g')
    (ea : f'.hom.toCLM = a • f.hom.toCLM) (eb : g'.hom.toCLM = b • g.hom.toCLM) :
    a = 1 ∧ b = 1 := by
  obtain rfl := Subsingleton.elim Ω Ω'
  obtain ⟨⟨hS, hT⟩, -, P, Q, hP, hQ, hf, hg⟩ := h
  obtain ⟨⟨hS', hT'⟩, -, P', Q', hP', hQ', hf', hg'⟩ := h'
  obtain ⟨y, hy⟩ := TrivialOperations.exists_ne_zero_whiskerRight O
  obtain ⟨W, hW⟩ := (Ω.isPositiveUnitary Line.defect Line.defect).2.1
  have hy₀ : (Ω.hom Line.defect Line.defect).toCLM y ≠ 0 := fun h =>
    hy (W.map_eq_zero_iff.1 ((hW y).symm.trans h))
  constructor
  · obtain ⟨k, -, c, hX, hY, e, -, -, -, hc, hk⟩ := hS.twist.2
      (D := O.comp Line.defect Line.defect) (D' := Line.defect) O.compUnit
    obtain ⟨k', -, c', hX', hY', e', -, -, -, hc', hk'⟩ := hS'.twist.2
      (D := O.comp Line.defect Line.defect) (D' := Line.defect) O.compUnit
    obtain rfl : k = k' := (cancel_epi (eqToHom hX)).1 (e.symm.trans e')
    obtain rfl := hc.unique hc'
    obtain ⟨z, hz, hz'⟩ := exists_eq_smul_of_natural hc hk hk'
    obtain rfl : P' = z • P := by
      simpa using eq_smul_of_isFusedMap hP hP' (ContinuousLinearMap.ext hz) (one_smul ℂ _).symm
    exact eq_one_of_comp hz' hf (ea ▸ hf') hy₀
  · obtain ⟨-, -, -, -, hT⟩ := hT.exists_twist
    obtain ⟨-, -, -, -, hT'⟩ := hT'.exists_twist
    obtain ⟨k, -, c, hX, hY, e, -, -, -, hc, hk⟩ := hT
      (D := O.comp Line.defect Line.defect) (D' := Line.defect) O.compUnit
    obtain ⟨k', -, c', hX', hY', e', -, -, -, hc', hk'⟩ := hT'
      (D := O.comp Line.defect Line.defect) (D' := Line.defect) O.compUnit
    obtain rfl : k = k' := (cancel_epi (eqToHom hX)).1 (e.symm.trans e')
    obtain rfl := hc.unique hc'
    obtain ⟨z, hz, hz'⟩ := exists_eq_smul_of_natural hc hk hk'
    obtain rfl : Q' = z • Q := by
      simpa using eq_smul_of_isFusedMap hQ hQ' (one_smul ℂ _).symm (ContinuousLinearMap.ext hz)
    exact eq_one_of_comp hz' hg (eb ▸ hg') hy₀

end Trivial

/-! ### The cells of a dicategory object -/

/-- **The passes of nets through vacuum sectors are the unit laws**: whatever the other choices are,
they are determined by the `1 ⊠ 1` isomorphism. -/
theorem hasIdentityCells_pass_vacuum {K : ConcreteTwoCategory.{1, 0}}
    {C : Dicategory.Transformations K} (h : HasIdentityCells O C) (Ω : VacuumFusion O)
    (D : Defect A B) {x} (hx : HEq x (⟨A, B, D, D, O.vacuum D⟩ : SectorObj)) :
    ∃ (f : LeftPass O (O.vacuum D)) (g : RightPass O (O.vacuum D)),
      (HEq (C.passL x).hom f.hom ∧ HEq (C.passR x).hom g.hom) ∧
        IsUnitPass (O.leftUnit D) (Ω.hom (Defect.identity A) D).toCLM f ∧
          IsUnitPass (O.rightUnit D) (Ω.hom D (Defect.identity B)).toCLM g := by
  obtain ⟨-, Φ, u, v, S, T, J, w, -, hp, -⟩ := h.exists_choices
  obtain ⟨f, g, hf, hg, hfg⟩ := hp (O.vacuum D) x hx
  exact ⟨f, g, ⟨hf, hg⟩, isIdentityPass_vacuum hfg Ω, isIdentityPass_vacuum_right hfg Ω⟩

/-- **Any two data with identity cells have the same passes through vacuum sectors.** -/
theorem hasIdentityCells_pass_unique {K : ConcreteTwoCategory.{1, 0}}
    {C C' : Dicategory.Transformations K} (h : HasIdentityCells O C) (h' : HasIdentityCells O C')
    (D : Defect A B) {x x'} (hx : HEq x (⟨A, B, D, D, O.vacuum D⟩ : SectorObj))
    (hx' : HEq x' (⟨A, B, D, D, O.vacuum D⟩ : SectorObj)) :
    HEq (C.passL x).hom (C'.passL x').hom ∧ HEq (C.passR x).hom (C'.passR x').hom := by
  obtain ⟨-, Φ, u, v, S, T, J, w, -, hp, -⟩ := h.exists_choices
  obtain ⟨-, Φ', u', v', S', T', J', w', -, hp', -⟩ := h'.exists_choices
  obtain ⟨f, g, hf, hg, hfg⟩ := hp (O.vacuum D) x hx
  obtain ⟨f', g', hf', hg', hfg'⟩ := hp' (O.vacuum D) x' hx'
  obtain ⟨rfl, rfl⟩ := isIdentityPass_vacuum_unique hfg hfg'
  exact ⟨hf.trans hf'.symm, hg.trans hg'.symm⟩

/-! ### Existence -/

/-- **Every sector has exactly one left quasi-identity** along each left collapse. -/
theorem existsUnique_leftQuasiIdentity (O : FieldTheoryResults.ConformalNets.Operations)
    (hΦ : Sector.IsLeftCollapse Φ) (H : DefectSector D E) : ∃! q, IsLeftQuasiIdentity O Φ H q := by
  obtain ⟨u, hu⟩ := O.exists_isLeftTwist (isGapCollapse_of_isLeftCollapse hΦ)
  have hΦ' : Sector.IsRightCollapse fun s => -Φ (-s) := by simpa [Sector.IsRightCollapse] using hΦ
  obtain ⟨v, hv⟩ := O.exists_isRightTwist (isGapCollapse_of_isLeftCollapse hΦ')
  obtain ⟨f, g, -, ⟨q, hq, -⟩, -⟩ :=
    exists_isIdentityPass (O.isLeftUnitFunctor hΦ hu) (O.isRightUnitFunctor hΦ' hv) H
  exact ⟨q, hq, fun _ h => isLeftQuasiIdentity_unique h hq⟩

/-- **Every sector has exactly one right quasi-identity** along each right collapse. -/
theorem existsUnique_rightQuasiIdentity (O : FieldTheoryResults.ConformalNets.Operations)
    (hΦ : Sector.IsRightCollapse Φ) (H : DefectSector D E) :
    ∃! q, IsRightQuasiIdentity O Φ H q := by
  obtain ⟨Ψ, hΨ, rfl⟩ : ∃ Ψ, Sector.IsLeftCollapse Ψ ∧ Φ = fun s => -Ψ (-s) :=
    ⟨_, hΦ, by simp⟩
  obtain ⟨u, hu⟩ := O.exists_isLeftTwist (isGapCollapse_of_isLeftCollapse hΨ)
  obtain ⟨v, hv⟩ := O.exists_isRightTwist (isGapCollapse_of_isLeftCollapse hΦ)
  obtain ⟨f, g, -, -, r, hr, -⟩ :=
    exists_isIdentityPass (O.isLeftUnitFunctor hΨ hu) (O.isRightUnitFunctor hΦ hv) H
  exact ⟨r, hr, fun _ h => isRightQuasiIdentity_unique h hr⟩

/-- **Every sector has exactly one pass on either side** for all identity sectors along a collapse
and its mirror image. -/
theorem existsUnique_isIdentityPass (hS : IsLeftUnitFunctor O Φ u S)
    (hT : IsRightUnitFunctor O (fun s => -Φ (-s)) v T) (H : DefectSector D E) :
    ∃! p : LeftPass O H × RightPass O H, IsIdentityPass O Φ u v S T H p.1 p.2 := by
  obtain ⟨f, g, hfg⟩ := exists_isIdentityPass hS hT H
  exact ⟨(f, g), hfg, fun _ h => Prod.ext_iff.2 (isIdentityPass_unique h hfg)⟩

/-- **Composable defects have exactly one identity expansion on either side** for all identity
sectors along a collapse and its mirror image. -/
theorem existsUnique_isIdentityExpansion (hS : IsLeftUnitFunctor O Φ u S)
    (hT : IsRightUnitFunctor O (fun s => -Φ (-s)) v T) (Ω : VacuumFusion O) (D : Defect A B)
    (E : Defect B C) : ∃! p : LeftExpansion O D E × RightExpansion O D E,
      IsIdentityExpansion O Ω Φ u v S T D E p.1 p.2 := by
  obtain ⟨f, g, hfg⟩ := exists_isIdentityExpansion hS hT Ω D E
  exact ⟨(f, g), hfg, fun _ h => Prod.ext_iff.2 (isIdentityExpansion_unique h hfg)⟩

/-- **For a certain collapse and element, the same for all defects, there are a flip of any two
composable defects, with exactly one operator, and exactly one swap of any net.** -/
theorem existsUnique_isIdentityFlip (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ (Φ : ℝ → ℝ) (u : LeftReading O) (v : RightReading O) (S T : DefectObj ⥤ SectorObj)
      (J : Interval) (w : List (supportedDiffeos J × supportedDiffeos J)),
      (∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
        ∃ f, IsIdentityFlip O Φ u v S T D E w f ∧
          ∀ f', IsIdentityFlip O Φ u v S T D E w f' → f'.hom.toCLM = f.hom.toCLM) ∧
        ∀ A, ∃! s, IsIdentitySwap O Φ u v S T A w s := by
  obtain ⟨C, rfl, hl, hr⟩ := exists_choices O
  obtain ⟨Ω, Φ, u, v, S, T, J, w, -, -, hc, hs⟩ := (hasIdentityCells ⟨C, hl, hr⟩).exists_choices
  refine ⟨Φ, u, v, S, T, J, w, fun {A B N} D E => ?_, fun A => ?_⟩
  · obtain ⟨-, f, -, hf⟩ := hc D E ⟨A, B, D⟩ ⟨B, N, E⟩ rfl HEq.rfl HEq.rfl
    exact ⟨f, hf, fun _ h => isIdentityFlip_unique h hf⟩
  · obtain ⟨s, -, hs⟩ := hs A A HEq.rfl
    exact ⟨s, hs, fun _ h => isIdentitySwap_unique h hs⟩

/-- **There are flips for a certain element, but none for the neutral one.** -/
theorem exists_isIdentityFlip_not_nil (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ (Φ : ℝ → ℝ) (u : LeftReading O) (v : RightReading O) (S T : DefectObj ⥤ SectorObj)
      (J : Interval) (w : List (supportedDiffeos J × supportedDiffeos J)),
      ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
        (∃ f, IsIdentityFlip O Φ u v S T D E w f) ∧
          ∀ f, ¬IsIdentityFlip O Φ u v S T D E (J := J) [] f := by
  obtain ⟨Φ, u, v, S, T, J, w, h, -⟩ := existsUnique_isIdentityFlip O
  exact ⟨Φ, u, v, S, T, J, w, fun D E => ⟨(h D E).imp fun _ h => h.1, not_isIdentityFlip_nil⟩⟩

/-- **The cells of nets made of identity sectors exist**, for all operations. -/
theorem exists_hasIdentityCells (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ C : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}, HasIdentityCells O C := by
  obtain ⟨C, rfl, hl, hr⟩ := exists_choices O
  exact ⟨_, hasIdentityCells ⟨C, hl, hr⟩⟩

/-- **They belong to a dicategory object** in symmetric monoidal categories. -/
theorem exists_dicategory_hasIdentityCells (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ C : Dicategory ConcreteTwoCategory.smc.{1, 0}, HasIdentityCells O C.toTransformations := by
  obtain ⟨C, rfl, hl, hr⟩ := exists_choices O
  exact ⟨LawfulChoices.dicategory ⟨C, hl, hr⟩, hasIdentityCells ⟨C, hl, hr⟩⟩

/-- **There are operations on nets, defects and sectors with such cells.** -/
theorem exists_operations_hasIdentityCells : ∃ (O : FieldTheoryResults.ConformalNets.Operations)
    (C : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}), HasIdentityCells O C :=
  nonempty_operations.elim fun O => ⟨O, exists_hasIdentityCells O⟩

/-- The cells of the trivial net, for the same choices. -/
theorem exists_choices_trivial {K : ConcreteTwoCategory.{1, 0}} {C : Dicategory.Transformations K}
    (h : HasIdentityCells O C) {S T : DefectObj ⥤ SectorObj} (hS : HEq C.leftId.toFunctor S)
    (hT : HEq C.rightId.toFunctor T) {k : LeftExpansion O Line.defect Line.defect}
    {l : RightExpansion O Line.defect Line.defect} {f : Flip O Line.defect Line.defect}
    {s : Swap O FiniteNet.trivial} {x e a} (hx : HEq x (⟨_, _, Line.defect⟩ : DefectObj))
    (ha : HEq a FiniteNet.trivial) (hk : HEq (C.idExpandL x x e).hom k.hom)
    (hl : HEq (C.idExpandR x x e).hom l.hom) (hf : HEq (C.flip x x e).hom f.hom)
    (hs : HEq (C.swap a).hom s.hom) :
    ∃ (Ω : VacuumFusion O) (Φ : ℝ → ℝ) (u : LeftReading O) (v : RightReading O) (J : Interval)
      (w : List (supportedDiffeos J × supportedDiffeos J)),
      IsIdentityExpansion O Ω Φ u v S T Line.defect Line.defect k l ∧
        IsIdentityFlip O Φ u v S T Line.defect Line.defect w f ∧
          IsIdentitySwap O Φ u v S T FiniteNet.trivial w s := by
  obtain ⟨Ω, Φ, u, v, S', T', J, w, ⟨-, -, hS', hT'⟩, -, hc, hw⟩ := h.exists_choices
  obtain rfl := eq_of_heq (hS.symm.trans hS')
  obtain rfl := eq_of_heq (hT.symm.trans hT')
  obtain ⟨⟨k', l', hk', hl', h₁⟩, f', hf', h₂⟩ := hc Line.defect Line.defect x x e hx hx
  obtain ⟨s', hs', h₃⟩ := hw _ _ ha
  obtain rfl : k = k' := Iso.ext (eq_of_heq (hk.symm.trans hk'))
  obtain rfl : l = l' := Iso.ext (eq_of_heq (hl.symm.trans hl'))
  obtain rfl : f = f' := Iso.ext (eq_of_heq (hf.symm.trans hf'))
  obtain rfl : s = s' := Iso.ext (eq_of_heq (hs.symm.trans hs'))
  exact ⟨Ω, Φ, u, v, J, w, h₁, h₂, h₃⟩

/-- An isomorphism onto the fusion of an identity sector with the vacuum sector of the trivial net
is not its negative. -/
theorem hom_ne_negIso {D : Defect FiniteNet.trivial FiniteNet.trivial}
    {X : DefectSector D Line.defect}
    (r : (O.vacuum Line.defect).sector.space ≃ₗᵢ[ℂ] X.sector.space) {Y}
    (f : Y ≅ (O.vertical X (O.vacuum Line.defect)).toObj) : f.hom ≠ (negIso f).hom := fun e => by
  obtain ⟨b, -⟩ := O.exists_isBottomUnit X
  obtain ⟨y, hy⟩ := TrivialOperations.exists_norm_eq_one_vacuum O
  have h := (Operations.toCLM_hom_inv b (r y)).symm.trans ((congrArg (SectorHom.toCLM b.hom)
    (eq_zero_of_negIso (congrArg SectorHom.toCLM e.symm) _)).trans (map_zero _))
  exact one_ne_zero (hy.symm.trans (norm_eq_zero.2 (r.map_eq_zero_iff.1 h)))

/-- **Each of the six cells matters**: the data of nets have identity cells, but not with the
negatives of one of them alone. -/
theorem exists_not_hasIdentityCells (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ C : Dicategory.Transformations ConcreteTwoCategory.cat.{1, 0}, HasIdentityCells O C ∧
      ((∃ φ h₁ h₂ h₃, ¬ HasIdentityCells O
          { C with passL := φ, passL_source := h₁, passL_target := h₂, passL_isTwoIso := h₃ }) ∧
        ∃ φ h₁ h₂ h₃, ¬ HasIdentityCells O
          { C with passR := φ, passR_source := h₁, passR_target := h₂, passR_isTwoIso := h₃ }) ∧
      ((∃ φ h₁ h₂ h₃, ¬ HasIdentityCells O { C with
          idExpandL := φ, idExpandL_source := h₁, idExpandL_target := h₂,
          idExpandL_isTwoIso := h₃ }) ∧
        ∃ φ h₁ h₂ h₃, ¬ HasIdentityCells O { C with
          idExpandR := φ, idExpandR_source := h₁, idExpandR_target := h₂,
          idExpandR_isTwoIso := h₃ }) ∧
      (∃ φ h₁ h₂ h₃, ¬ HasIdentityCells O
        { C with flip := φ, flip_source := h₁, flip_target := h₂, flip_isTwoIso := h₃ }) ∧
      ∃ φ h₁ h₂ h₃, ¬ HasIdentityCells O
        { C with swap := φ, swap_source := h₁, swap_target := h₂, swap_isTwoIso := h₃ } := by
  obtain ⟨C, rfl, hl, hr⟩ := exists_choices O
  let C : LawfulChoices := ⟨C, hl, hr⟩
  let K := C.transformations.forget
  have h : HasIdentityCells C.op K := ⟨(hasIdentityCells C).exists_choices⟩
  obtain ⟨Ω, Φ, u, v, J, w, he, hf, hs⟩ := exists_choices_trivial h HEq.rfl HEq.rfl (e := rfl)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  have hn : (-1 : ℂ) ≠ 1 := by norm_num
  refine ⟨K, h,
    ⟨⟨fun x => negIso (K.passL x), K.passL_source, K.passL_target, isTwoIso_neg K.passL_isTwoIso,
      fun h' => ?_⟩, fun x => negIso (K.passR x), K.passR_source, K.passR_target,
      isTwoIso_neg K.passR_isTwoIso, fun h' => ?_⟩,
    ⟨⟨fun D E e => negIso (K.idExpandL D E e), K.idExpandL_source, K.idExpandL_target,
      isTwoIso_neg K.idExpandL_isTwoIso, fun h' => ?_⟩, fun D E e => negIso (K.idExpandR D E e),
      K.idExpandR_source, K.idExpandR_target, isTwoIso_neg K.idExpandR_isTwoIso, fun h' => ?_⟩,
    ⟨fun D E e => negIso (K.flip D E e), K.flip_source, K.flip_target,
      isTwoIso_neg K.flip_isTwoIso, fun h' => ?_⟩,
    fun a => negIso (K.swap a), K.swap_source, K.swap_target, isTwoIso_neg K.swap_isTwoIso,
      fun h' => ?_⟩
  · exact hom_ne_negIso (u Line.defect) _
      (eq_of_heq (hasIdentityCells_pass_unique h h' Line.defect HEq.rfl HEq.rfl).1)
  · exact hom_ne_negIso (v Line.defect) _
      (eq_of_heq (hasIdentityCells_pass_unique h h' Line.defect HEq.rfl HEq.rfl).2)
  · obtain ⟨Ω', Φ', u', v', J', w', he', -⟩ := exists_choices_trivial h' (S := K.leftId.toFunctor)
      (T := K.rightId.toFunctor) HEq.rfl HEq.rfl (e := rfl) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl
    exact hn (eq_one_of_unitFunctors he he' rfl (one_smul ℂ _).symm).1
  · obtain ⟨Ω', Φ', u', v', J', w', he', -⟩ := exists_choices_trivial h' (S := K.leftId.toFunctor)
      (T := K.rightId.toFunctor) HEq.rfl HEq.rfl (e := rfl) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl
    exact hn (eq_one_of_unitFunctors he he' (one_smul ℂ _).symm rfl).2
  · obtain ⟨Ω', Φ', u', v', J', w', -, hf', hs'⟩ := exists_choices_trivial h' HEq.rfl HEq.rfl
      (e := rfl) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    exact hn ((one_mul _).symm.trans
      (mul_eq_one_of_isIdentitySwap hs hs' hf hf' (one_smul ℂ _).symm rfl))
  · obtain ⟨Ω', Φ', u', v', J', w', -, hf', hs'⟩ := exists_choices_trivial h' HEq.rfl HEq.rfl
      (e := rfl) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    exact hn ((mul_one _).symm.trans
      (mul_eq_one_of_isIdentitySwap hs hs' hf hf' rfl (one_smul ℂ _).symm))

/-! ### Quasi-identities and the fusion of defects -/

/-- **The left quasi-identities of all sectors are given by the same elements of the net**: `ξ ⊠ η`
goes to `x η`, where `x` depends on `ξ` alone. -/
theorem exists_left_white (O : FieldTheoryResults.ConformalNets.Operations) (hΦ : Sector.IsLeftCollapse Φ)
    (A : FiniteNet) : ∃ (J : Interval) (hJ : J.IsWhite), ∀ ξ, ∃ x : (A.net.alg J).Elements,
      ∀ {B : FiniteNet} {D E : Defect A B} {H : DefectSector D E} {q},
        IsLeftQuasiIdentity O Φ H q → ∀ η,
          q ((O.leftFusion (Defect.identity A) H).iso
            ((O.leftFusion (Defect.identity A) H).product.tmul ξ η)) = H.sector.white J hJ x η := by
  obtain ⟨C, rfl, -, -⟩ := exists_choices O
  obtain ⟨s, hs⟩ := C.op.exists_isLeftTwist (isGapCollapse_of_isLeftCollapse hΦ)
  let u : LeftReading C.op := fun _ _ D => (C.op.vacuumIso D).symm.trans (s D)
  have hu : ∀ {A B : FiniteNet} (D : Defect A B),
      IsLeftTwist C.op (isGapCollapse_of_isLeftCollapse hΦ) (u D) := fun D =>
    (hs D).elim fun _ h => isLeftTwist_of_standard h.1 h.2.1 h.2.2
  obtain ⟨M⟩ := nonempty_leftMoves hu
  obtain ⟨J, hJ, w, ⟨h₁, h₂⟩, -, hw⟩ := exists_white
    (BiInterval.WhiteEmb.incl M.neg_one_lt.le M.hi_lt_zero) (M.element_mem_unitary hu A)
  let U := C.leftGapUnit A
  have hU := (C.isGapUnit A).1
  refine ⟨J, hJ, fun ξ => ?_⟩
  obtain ⟨n, hn⟩ := exists_rep_eq (C.op.middle A) (z := (U.symm : (C.op.vacuum
      (Defect.identity A)).sector.space →L[ℂ] (C.op.middle A).space) ∘L ξ.1) fun y v => by
    refine U.injective ((U.apply_symm_apply _).trans ?_)
    refine (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 y) v).trans ?_
    exact (Eq.trans (hU y _) (congrArg ((C.op.vacuum (Defect.identity A)).sector.firstBimodule.right
      y).unop (U.apply_symm_apply (ξ.1 v)))).symm
  refine ⟨w * A.net.map (Interval.Emb.incl h₁ h₂) (A.net.map toGluingWhite n),
    fun {B D E H q} hq η => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_translatedQuasiLeft hU (M.move_mem_unitary (hu D))
    (M.move_mem_unitary (hu E)) H
  obtain rfl := isLeftQuasiIdentity_unique hq (M.isLeftQuasiIdentity hΦ hu hΨ)
  obtain ⟨Q, hQ, hΨQ⟩ := hΨ
  rw [map_mul, H.sector.white_incl isWhite_gluingWhite hJ]
  refine (congrArg q (hQ ξ n η fun v => ?_).symm).trans ((hΨQ _).trans (Eq.trans ?_ (hw H _)))
  · rw [hn]
    exact U.apply_symm_apply _
  · exact congrArg (fun y => H.sector.upper _ isUpper_standard (M.move D)
      ((H.sector.toBimodule.right y).unop (H.sector.secondBimodule.left n η)))
        ((E.net.white_oriented _).map_star (M.element A)).symm

/-- **The `1 ⊠ 1` isomorphism is natural in the left quasi-identity**: `ξ ⊠ η ⊠ ζ` goes to the same
vector whether the quasi-identity `q` of the first defect is applied first or the quasi-identity `r`
of the fused defect last. -/
theorem hom_leftQuasiIdentity (Ω : VacuumFusion O) {D : Defect A B} {E : Defect B C} {q r}
    (hq : IsLeftQuasiIdentity O Φ (O.vacuum D) q)
    (hr : IsLeftQuasiIdentity O Φ (O.vacuum (O.comp D E)) r) {ξ}
    {η θ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule}
    (hθ : ∀ v, θ.1 v = q ((O.leftFusion _ (O.vacuum D)).iso
      ((O.leftFusion _ (O.vacuum D)).product.tmul ξ (η.1 v)))) (ζ) :
    r ((O.leftFusion _ (O.vacuum (O.comp D E))).iso
        ((O.leftFusion _ (O.vacuum (O.comp D E))).product.tmul ξ
          ((Ω.hom D E).toCLM ((O.rightFusion (O.vacuum D) E).iso
            ((O.rightFusion (O.vacuum D) E).product.tmul η ζ))))) =
      (Ω.hom D E).toCLM
        ((O.rightFusion (O.vacuum D) E).iso ((O.rightFusion (O.vacuum D) E).product.tmul θ ζ)) := by
  obtain ⟨J, hJ, h⟩ := exists_left_white O hq.1 A
  obtain ⟨x, hx⟩ := h ξ
  let c := O.rightFusion (O.vacuum D) E
  have e : x = (Ω.hom D E).src.hom J x :=
    (congrArg (fun q : DefectHom _ _ => q.src.hom J x) (Ω.hom_boundary D E).1 :).symm
  refine (hx hr _).trans (Eq.trans ?_ (congrArg (Ω.hom D E).toCLM (c.iso.symm_apply_eq.1
    (c.isHorizontalFusionUnitary.white J hJ x η θ ζ
      (ContinuousLinearMap.ext fun v => (hθ v).trans (hx hq _))))))
  conv_lhs => rw [e]
  exact (DFunLike.congr_fun ((Ω.hom D E).comm_white J hJ x) _).symm

/-- **The right quasi-identities of all sectors are given by the same element of the net**:
`ξ ⊠ U z` goes to `y ξ(z)`. -/
theorem exists_right_black (O : FieldTheoryResults.ConformalNets.Operations) (hΦ : Sector.IsRightCollapse Φ)
    (B : FiniteNet) : ∃ (J : Interval) (hJ : J.IsBlack) (y : (B.net.alg J).Elements)
      (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space),
      ∀ {A : FiniteNet} {D E : Defect A B} {H : DefectSector D E} {q},
        IsRightQuasiIdentity O Φ H q → ∀ ξ z,
          q ((O.rightFusion H (Defect.identity B)).iso
            ((O.rightFusion H (Defect.identity B)).product.tmul ξ (U z))) =
              H.sector.black J hJ y (ξ.1 z) := by
  obtain ⟨C, rfl, -, -⟩ := exists_choices O
  obtain ⟨s, hs⟩ := C.op.exists_isRightTwist (isGapCollapse_of_isLeftCollapse hΦ)
  let v : RightReading C.op := fun _ _ D => (C.op.vacuumIso D).symm.trans (s D)
  have hv : ∀ {A B : FiniteNet} (D : Defect A B),
      IsRightTwist C.op (isGapCollapse_of_isLeftCollapse hΦ) (v D) := fun D =>
    (hs D).elim fun _ h => isRightTwist_of_standard h.1 h.2.1 h.2.2
  obtain ⟨M⟩ := nonempty_rightMoves hv
  obtain ⟨J, hJ, w, -, -, hw⟩ := exists_black
    (BiInterval.BlackEmb.incl M.zero_lt_lo M.hi_lt_one.le) (M.element_mem_unitary hv B)
  refine ⟨J, hJ, w, C.rightGapUnit B, fun {A D E H q} hq ξ z => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_translatedQuasi (C.isGapUnitRight B).1 (M.move_mem_unitary (hv D))
    (M.move_mem_unitary (hv E)) H
  obtain rfl := isRightQuasiIdentity_unique hq (M.isRightQuasiIdentity hΦ hv hΨ)
  obtain ⟨Q, hQ, hΨQ⟩ := hΨ
  refine (congrArg q (hQ ξ z).symm).trans ((hΨQ _).trans (Eq.trans ?_ (hw H _)))
  exact congrArg (fun y => H.sector.upper _ isUpper_standard (M.move D)
    ((H.sector.toBimodule.right y).unop (ξ.1 z)))
      ((E.net.black_oriented _).map_star (M.element B)).symm

/-- **The `1 ⊠ 1` isomorphism is natural in the right quasi-identity**: `η ⊠ ξ ⊠ w` goes to the same
vector whether the quasi-identity `q` of the second defect is applied first or the quasi-identity
`r` of the fused defect last. -/
theorem hom_rightQuasiIdentity (Ω : VacuumFusion O) {D : Defect A B} {E : Defect B C} {q r}
    (hq : IsRightQuasiIdentity O Φ (O.vacuum E) q)
    (hr : IsRightQuasiIdentity O Φ (O.vacuum (O.comp D E)) r) {η}
    {ξ : (O.middle C).boundedVectors (O.vacuum E).sector.firstBimodule}
    {θ : (O.middle C).boundedVectors (O.vacuum (O.comp D E)).sector.firstBimodule}
    (hθ : ∀ z, θ.1 z = (Ω.hom D E).toCLM
      ((O.rightFusion (O.vacuum D) E).iso ((O.rightFusion (O.vacuum D) E).product.tmul η (ξ.1 z))))
    (w) :
    r ((O.rightFusion (O.vacuum (O.comp D E)) _).iso
        ((O.rightFusion (O.vacuum (O.comp D E)) _).product.tmul θ w)) =
      (Ω.hom D E).toCLM ((O.rightFusion (O.vacuum D) E).iso
        ((O.rightFusion (O.vacuum D) E).product.tmul η
          (q ((O.rightFusion (O.vacuum E) _).iso
            ((O.rightFusion (O.vacuum E) _).product.tmul ξ w))))) := by
  obtain ⟨J, hJ, y, U, h⟩ := exists_right_black O hq.1 C
  obtain ⟨z, rfl⟩ := U.surjective w
  let c := O.rightFusion (O.vacuum D) E
  have e : y = (Ω.hom D E).tgt.hom J y :=
    (congrArg (fun q : DefectHom _ _ => q.tgt.hom J y) (Ω.hom_boundary D E).1 :).symm
  refine (h hr θ z).trans (Eq.trans ?_ (congrArg (fun t => (Ω.hom D E).toCLM
    (c.iso (c.product.tmul η t))) (h hq ξ z).symm))
  refine Eq.trans ?_ (congrArg (Ω.hom D E).toCLM (c.iso.symm_apply_eq.1
    (c.isHorizontalFusionUnitary.black J hJ y η (ξ.1 z))))
  rw [hθ]
  conv_lhs => rw [e]
  exact (DFunLike.congr_fun ((Ω.hom D E).comm_black J hJ y) _).symm

end Supplements.ConformalNets.IdentityCellsTests

end
