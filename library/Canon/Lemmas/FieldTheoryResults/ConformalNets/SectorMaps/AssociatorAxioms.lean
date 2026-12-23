/-
Coherence of horizontal associators and identity expansions.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionPentagon
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TriplePentagon
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# Coherence of the vertical identity expansions with the associators

When the presentations of fused vacuum sectors are associative, the two expansions of vacuum
sectors commute with the associators of whiskers. The associator of composed defects satisfies
the pentagon.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsAssociativeTriple`: associativity of four presentations.
* `FieldTheoryResults.ConformalNets.Operations.IsFusedFirst`,
  `FieldTheoryResults.ConformalNets.Operations.IsFusedSecond`: isomorphisms fused with identities.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.expansionRight_assoc`,
  `FieldTheoryResults.ConformalNets.Operations.expansionLeft_assoc`,
  `FieldTheoryResults.ConformalNets.Operations.expansion_middle_assoc`: the expansions and associators.
* `FieldTheoryResults.ConformalNets.Operations.compAssociator_pentagon`: the pentagon of composed defects.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section

variable {A B C A' B' C' : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C}
  {F₁ F₂ : Defect A C} {D₁' E₁' : Defect A' B'} {D₂' E₂' : Defect B' C'} {F₁' F₂' : Defect A' C'}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {S' : StandardForm (B'.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net F₁'.net}
  {ψ' : BicolouredNet.Fusion E₁'.net E₂'.net F₂'.net}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}
  {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' L'' : DefectSector F₁' F₂'}
  {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
  {c' : HorizontalFusion S' φ' ψ' H'.sector K'.sector L'.sector}
  {c'' : HorizontalFusion S' φ' ψ' H'.sector K'.sector L''.sector}

/-- A value of horizontal fusion followed by a comparison of two fusions is one. -/
theorem isHorizontalValue_comp_id {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩}
    {T : L.sector.space →L[ℂ] L'.sector.space} {T' : L'.sector.space →L[ℂ] L''.sector.space}
    (h : IsHorizontalValue c c' f g T)
    (h' : IsHorizontalValue c' c'' (SectorHom.id ⟨A', B', D₁', E₁', H'⟩)
      (SectorHom.id ⟨B', C', D₂', E₂', K'⟩) T') :
    IsHorizontalValue c c'' f g (T' ∘L T) := by
  have h₁ := isHorizontalValue_comp h h'
  rwa [show f.comp (SectorHom.id _) = f from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) f.toCLM.id_comp,
    show g.comp (SectorHom.id _) = g from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) g.toCLM.id_comp] at h₁

end

namespace Operations

variable {op : Operations} {A B C N M : FiniteNet} {D : Defect A B} {E : Defect B C}
  {F : Defect C N} {G : Defect N M}

/-- Four presentations of fused vacuum sectors are associative: the map of vacuum sectors of the
associator carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`. -/
abbrev IsAssociativeTriple (cDE : op.VacuumPresentation D E) (cEF : op.VacuumPresentation E F)
    (c₁ : op.VacuumPresentation (op.comp D E) F) (c₂ : op.VacuumPresentation D (op.comp E F)) :
    Prop :=
  IsTripleAssociator cDE c₁ cEF c₂
    (SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D E F).hom))

variable {cDE : op.VacuumPresentation D E} {cEF : op.VacuumPresentation E F}
  {c₁ : op.VacuumPresentation (op.comp D E) F} {c₂ : op.VacuumPresentation D (op.comp E F)}

/-- **The right expansions commute with the associators.** -/
theorem expansionRight_assoc (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k : (⟨A, N, _, _, op.whiskerRight (op.whiskerRight (op.vacuum D) E) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.whiskerRight (op.vacuum (op.comp D E)) F⟩}
    (hu : SectorObj.upperFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E) F⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E) F⟩ : DefectObj))
    (hk : IsHorizontalValue (op.rightFusion (op.whiskerRight (op.vacuum D) E) F)
      (op.rightFusion (op.vacuum (op.comp D E)) F) (expansionRight cDE).hom
      (SectorHom.id ⟨C, N, F, F, op.vacuum F⟩) (SectorHom.toCLM k)) :
    k ≫ (expansionRight c₁).hom ≫ op.vacuumFunctor.map (op.compAssociator D E F).hom =
      (whiskerCompositeRight (op.vacuum D) cEF).hom ≫ (expansionRight c₂).hom := by
  obtain ⟨-, -, hv⟩ := (exists_fusionComparison (op.rightFusion (op.vacuum D) E) cDE).choose_spec
  obtain ⟨b₁, b₂, hv₁⟩ := (exists_fusionComparison
    (op.rightFusion (op.vacuum (op.comp D E)) F) c₁).choose_spec
  obtain ⟨d₁, d₂, hv₂⟩ := (exists_fusionComparison
    (op.rightFusion (op.vacuum D) (op.comp E F)) c₂).choose_spec
  obtain ⟨w₁, w₂, hW⟩ := (exists_whiskerCompositeRight (op.vacuum D) cEF).choose_spec
  obtain ⟨v₁, v₂⟩ := op.vacuumFunctor_map_boundary (op.compAssociator D E F).hom
  have key := hW.natural hc (f := SectorHom.id ⟨A, B, D, D, op.vacuum D⟩)
    (g := SectorHom.id ⟨B, C, E, E, op.vacuum E⟩) (h := SectorHom.id ⟨C, N, F, F, op.vacuum F⟩)
    (m₂ := SectorHom.id ⟨B, N, op.comp E F, op.comp E F, op.vacuum (op.comp E F)⟩)
    rfl hv (isHorizontalValue_id cEF) (isHorizontalValue_comp_id hk hv₁) hv₂
  have eu : SectorObj.upperFunctor.map k ≫
        SectorObj.upperFunctor.map (expansionRight c₁).hom ≫
          SectorObj.upperFunctor.map (op.vacuumFunctor.map (op.compAssociator D E F).hom) =
      SectorObj.upperFunctor.map (whiskerCompositeRight (op.vacuum D) cEF).hom ≫
        SectorObj.upperFunctor.map (expansionRight c₂).hom := by
    refine (congrArg₂ (· ≫ ·) hu (congrArg₂ (· ≫ ·) b₁ v₁)).trans ?_
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) w₁.symm d₁.symm))
  have el : SectorObj.lowerFunctor.map k ≫
        SectorObj.lowerFunctor.map (expansionRight c₁).hom ≫
          SectorObj.lowerFunctor.map (op.vacuumFunctor.map (op.compAssociator D E F).hom) =
      SectorObj.lowerFunctor.map (whiskerCompositeRight (op.vacuum D) cEF).hom ≫
        SectorObj.lowerFunctor.map (expansionRight c₂).hom := by
    refine (congrArg₂ (· ≫ ·) hl (congrArg₂ (· ≫ ·) b₂ v₂)).trans ?_
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) w₂.symm d₂.symm))
  exact SectorHom.ext (congrArg DefectHom.src eu :) (congrArg DefectHom.tgt eu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) eu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) el :)) key

/-- **The left expansions commute with the associators.** -/
theorem expansionLeft_assoc (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {l : (⟨A, N, _, _, op.whiskerLeft D (op.whiskerLeft E (op.vacuum F))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.whiskerLeft D (op.vacuum (op.comp E F))⟩}
    (hu : SectorObj.upperFunctor.map l = 𝟙 (⟨A, N, op.comp D (op.comp E F)⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, N, op.comp D (op.comp E F)⟩ : DefectObj))
    (hk : IsHorizontalValue (op.leftFusion D (op.whiskerLeft E (op.vacuum F)))
      (op.leftFusion D (op.vacuum (op.comp E F))) (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩)
      (expansionLeft cEF).hom (SectorHom.toCLM l)) :
    (expansionLeft c₁).hom ≫ op.vacuumFunctor.map (op.compAssociator D E F).hom =
      (whiskerCompositeLeft cDE (op.vacuum F)).hom ≫ l ≫ (expansionLeft c₂).hom := by
  obtain ⟨a₁, -, hv⟩ := (exists_fusionComparison (op.leftFusion E (op.vacuum F)) cEF).choose_spec
  obtain ⟨b₁, b₂, hv₁⟩ := (exists_fusionComparison
    (op.leftFusion (op.comp D E) (op.vacuum F)) c₁).choose_spec
  obtain ⟨d₁, d₂, hv₂⟩ := (exists_fusionComparison
    (op.leftFusion D (op.vacuum (op.comp E F))) c₂).choose_spec
  obtain ⟨w₁, w₂, hW⟩ := (exists_whiskerCompositeLeft cDE (op.vacuum F)).choose_spec
  obtain ⟨v₁, v₂⟩ := op.vacuumFunctor_map_boundary (op.compAssociator D E F).hom
  have key := hW.natural hc (f := SectorHom.id ⟨A, B, D, D, op.vacuum D⟩)
    (g := SectorHom.id ⟨B, C, E, E, op.vacuum E⟩) (h := SectorHom.id ⟨C, N, F, F, op.vacuum F⟩)
    (m₁ := SectorHom.id ⟨A, C, op.comp D E, op.comp D E, op.vacuum (op.comp D E)⟩)
    (congrArg DefectHom.src a₁ :) (isHorizontalValue_id cDE) hv hv₁
    (isHorizontalValue_comp_id hk hv₂)
  have eu : SectorObj.upperFunctor.map (expansionLeft c₁).hom ≫
        SectorObj.upperFunctor.map (op.vacuumFunctor.map (op.compAssociator D E F).hom) =
      SectorObj.upperFunctor.map (whiskerCompositeLeft cDE (op.vacuum F)).hom ≫
        SectorObj.upperFunctor.map l ≫ SectorObj.upperFunctor.map (expansionLeft c₂).hom := by
    refine (congrArg₂ (· ≫ ·) b₁ v₁).trans ((Category.id_comp _).trans ?_)
    exact (Category.comp_id _).symm.trans
      (congrArg₂ (· ≫ ·) w₁.symm ((Category.id_comp _).symm.trans
        (congrArg₂ (· ≫ ·) hu.symm d₁.symm)))
  have el : SectorObj.lowerFunctor.map (expansionLeft c₁).hom ≫
        SectorObj.lowerFunctor.map (op.vacuumFunctor.map (op.compAssociator D E F).hom) =
      SectorObj.lowerFunctor.map (whiskerCompositeLeft cDE (op.vacuum F)).hom ≫
        SectorObj.lowerFunctor.map l ≫ SectorObj.lowerFunctor.map (expansionLeft c₂).hom := by
    refine (congrArg₂ (· ≫ ·) b₂ v₂).trans ((Category.id_comp _).trans ?_)
    exact (Category.comp_id _).symm.trans
      (congrArg₂ (· ≫ ·) w₂.symm ((Category.id_comp _).symm.trans
        (congrArg₂ (· ≫ ·) hl.symm d₂.symm)))
  exact SectorHom.ext (congrArg DefectHom.src eu :) (congrArg DefectHom.tgt eu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) eu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) el :)) key

/-- **The middle expansions commute with the associators.** -/
theorem expansion_middle_assoc (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k : (⟨A, N, _, _, op.whiskerRight (op.whiskerLeft D (op.vacuum E)) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.whiskerRight (op.vacuum (op.comp D E)) F⟩}
    (hu : SectorObj.upperFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E) F⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E) F⟩ : DefectObj))
    (hk : IsHorizontalValue (op.rightFusion (op.whiskerLeft D (op.vacuum E)) F)
      (op.rightFusion (op.vacuum (op.comp D E)) F) (expansionLeft cDE).hom
      (SectorHom.id ⟨C, N, F, F, op.vacuum F⟩) (SectorHom.toCLM k))
    {l : (⟨A, N, _, _, op.whiskerLeft D (op.whiskerRight (op.vacuum E) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.whiskerLeft D (op.vacuum (op.comp E F))⟩}
    (hu' : SectorObj.upperFunctor.map l = 𝟙 (⟨A, N, op.comp D (op.comp E F)⟩ : DefectObj))
    (hl' : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, N, op.comp D (op.comp E F)⟩ : DefectObj))
    (hk' : IsHorizontalValue (op.leftFusion D (op.whiskerRight (op.vacuum E) F))
      (op.leftFusion D (op.vacuum (op.comp E F))) (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩)
      (expansionRight cEF).hom (SectorHom.toCLM l)) :
    k ≫ (expansionRight c₁).hom ≫ op.vacuumFunctor.map (op.compAssociator D E F).hom =
      (op.whiskerAssociator D (op.vacuum E) F).hom ≫ l ≫ (expansionLeft c₂).hom := by
  obtain ⟨-, -, hv⟩ := (exists_fusionComparison (op.leftFusion D (op.vacuum E)) cDE).choose_spec
  obtain ⟨a₁', -, hv'⟩ :=
    (exists_fusionComparison (op.rightFusion (op.vacuum E) F) cEF).choose_spec
  obtain ⟨b₁, b₂, hv₁⟩ := (exists_fusionComparison
    (op.rightFusion (op.vacuum (op.comp D E)) F) c₁).choose_spec
  obtain ⟨d₁, d₂, hv₂⟩ := (exists_fusionComparison
    (op.leftFusion D (op.vacuum (op.comp E F))) c₂).choose_spec
  obtain ⟨w₁, w₂, hW⟩ := (op.exists_whiskerAssociator D (op.vacuum E) F).choose_spec
  obtain ⟨v₁, v₂⟩ := op.vacuumFunctor_map_boundary (op.compAssociator D E F).hom
  have key := hW.natural hc (f := SectorHom.id ⟨A, B, D, D, op.vacuum D⟩)
    (g := SectorHom.id ⟨B, C, E, E, op.vacuum E⟩) (h := SectorHom.id ⟨C, N, F, F, op.vacuum F⟩)
    (congrArg DefectHom.src a₁' :) hv hv' (isHorizontalValue_comp_id hk hv₁)
    (isHorizontalValue_comp_id hk' hv₂)
  have eu : SectorObj.upperFunctor.map k ≫
        SectorObj.upperFunctor.map (expansionRight c₁).hom ≫
          SectorObj.upperFunctor.map (op.vacuumFunctor.map (op.compAssociator D E F).hom) =
      SectorObj.upperFunctor.map (op.whiskerAssociator D (op.vacuum E) F).hom ≫
        SectorObj.upperFunctor.map l ≫ SectorObj.upperFunctor.map (expansionLeft c₂).hom := by
    refine (congrArg₂ (· ≫ ·) hu (congrArg₂ (· ≫ ·) b₁ v₁)).trans ?_
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) w₁.symm
        ((Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) hu'.symm d₁.symm))))
  have el : SectorObj.lowerFunctor.map k ≫
        SectorObj.lowerFunctor.map (expansionRight c₁).hom ≫
          SectorObj.lowerFunctor.map (op.vacuumFunctor.map (op.compAssociator D E F).hom) =
      SectorObj.lowerFunctor.map (op.whiskerAssociator D (op.vacuum E) F).hom ≫
        SectorObj.lowerFunctor.map l ≫ SectorObj.lowerFunctor.map (expansionLeft c₂).hom := by
    refine (congrArg₂ (· ≫ ·) hl (congrArg₂ (· ≫ ·) b₂ v₂)).trans ?_
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) w₂.symm
        ((Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) hl'.symm d₂.symm))))
  exact SectorHom.ext (congrArg DefectHom.src eu :) (congrArg DefectHom.tgt eu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) eu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) el :)) key

/-- `g` is the fusion of `f` with the identity of the second defect. -/
abbrev IsFusedFirst (op : Operations) {A B C : FiniteNet} {D D' : Defect A B}
    (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩) (E : Defect B C)
    (g : (⟨A, C, op.comp D E⟩ : DefectObj) ⟶ ⟨A, C, op.comp D' E⟩) : Prop :=
  g.src = NetIso.id A.net ∧ g.tgt = NetIso.id C.net ∧ ∀ I,
    (∀ x, g.iso.hom I ((op.fusion D E).left I x) =
      (op.fusion D' E).left I (f.iso.hom I.leftPart x)) ∧
      ∀ y, g.iso.hom I ((op.fusion D E).right I y) = (op.fusion D' E).right I y

/-- `g` is the fusion of the identity of the first defect with `f`. -/
abbrev IsFusedSecond (op : Operations) {A B C : FiniteNet} (D : Defect A B) {E E' : Defect B C}
    (f : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B, C, E'⟩)
    (g : (⟨A, C, op.comp D E⟩ : DefectObj) ⟶ ⟨A, C, op.comp D E'⟩) : Prop :=
  g.src = NetIso.id A.net ∧ g.tgt = NetIso.id C.net ∧ ∀ I,
    (∀ x, g.iso.hom I ((op.fusion D E).left I x) = (op.fusion D E').left I x) ∧
      ∀ y, g.iso.hom I ((op.fusion D E).right I y) =
        (op.fusion D E').right I (f.iso.hom I.rightPart y)

/-- **The pentagon of composed defects.** The two associators through `(D E) (F G)` compose to
the three through `(D (E F)) G`, the first and the last fused with identities. -/
theorem compAssociator_pentagon
    {g₁ : (⟨A, M, op.comp (op.comp (op.comp D E) F) G⟩ : DefectObj) ⟶
      ⟨A, M, op.comp (op.comp D (op.comp E F)) G⟩}
    (h₁ : IsFusedFirst op (op.compAssociator D E F).hom G g₁)
    {g₅ : (⟨A, M, op.comp D (op.comp (op.comp E F) G)⟩ : DefectObj) ⟶
      ⟨A, M, op.comp D (op.comp E (op.comp F G))⟩}
    (h₅ : IsFusedSecond op D (op.compAssociator E F G).hom g₅) :
    (op.compAssociator (op.comp D E) F G).hom ≫ (op.compAssociator D E (op.comp F G)).hom =
      g₁ ≫ (op.compAssociator D (op.comp E F) G).hom ≫ g₅ := by
  obtain ⟨s₁, t₁, κ₁⟩ := g₁
  obtain ⟨s₅, t₅, κ₅⟩ := g₅
  obtain ⟨rfl, rfl, hκ₁⟩ := h₁
  obtain ⟨rfl, rfl, hκ₅⟩ := h₅
  have h := associator_pentagon
    (κ₁ := ⟨κ₁.hom, κ₁.bijective, κ₁.natural, κ₁.natural_white, κ₁.natural_black⟩)
    (κ₅ := ⟨κ₅.hom, κ₅.bijective, κ₅.natural, κ₅.natural_white, κ₅.natural_black⟩)
    (op.exists_compAssociator (op.comp D E) F G).choose_spec
    (op.exists_compAssociator D E (op.comp F G)).choose_spec
    (op.exists_compAssociator D E F).choose_spec
    (op.exists_compAssociator D (op.comp E F) G).choose_spec
    (op.exists_compAssociator E F G).choose_spec hκ₁ hκ₅
  exact DefectHom.ext (NetIso.ext fun _ _ => rfl) (NetIso.ext fun _ _ => rfl) fun I x =>
    congrArg (fun α : DefectIso _ _ => α.hom I x) h

end Operations

end FieldTheoryResults.ConformalNets

end
