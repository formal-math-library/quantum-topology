/-
The structure functors of the 3-category of conformal nets.
-/
import Canon.FieldTheoryResults.ConformalNets.Operations
import Canon.FieldTheoryResults.ConcreteTwoCategory

/-!
# The structure functors of the 3-category of conformal nets

Chosen fusions, vacuum sectors and whiskers determine functors between the categories of nets,
defects and sectors and their fibre products: on morphisms a fusion of defects acts on the images
of the two defects, a vacuum sector by the canonical unitary of standard forms, and Connes fusion
by fusing operators over the canonical unitary of the middle algebra. Here we say when given
functors are these.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsDefectFusionFunctor`: horizontal composition of defects.
* `FieldTheoryResults.ConformalNets.IsVacuumFunctor`: the vertical identity.
* `FieldTheoryResults.ConformalNets.IsVerticalFusionFunctor`: vertical composition of sectors.
* `FieldTheoryResults.ConformalNets.IsRightWhiskerFunctor`, `FieldTheoryResults.ConformalNets.IsLeftWhiskerFunctor`:
  the whiskers.
* `FieldTheoryResults.ConformalNets.IsLeftUnitFunctor`, `FieldTheoryResults.ConformalNets.IsRightUnitFunctor`: the
  identity sectors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The composable pairs of defects. -/
abbrev DefectPairs : Type 1 := StrictPullback DefectObj.tgtFunctor DefectObj.srcFunctor

/-- The vertically composable pairs of sectors. -/
abbrev SectorPairs : Type 1 := StrictPullback SectorObj.lowerFunctor SectorObj.upperFunctor

/-- The pairs of a sector and a defect on its black side. -/
abbrev RightWhiskerPairs : Type 1 :=
  StrictPullback (SectorObj.lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor

/-- The pairs of a defect and a sector on its black side. -/
abbrev LeftWhiskerPairs : Type 1 :=
  StrictPullback DefectObj.tgtFunctor (SectorObj.upperFunctor ⋙ DefectObj.srcFunctor)

/-- `F` is the horizontal composition of defects by the fusions `φ`: a pair of defects goes to their
fusion over the middle net and a pair of isomorphisms to the fused isomorphism. The fusion of two
defects is the algebra that the first, acting on the first space, and the second, acting on the
second, generate on the Connes fusion of their vacuum sectors.

See more: bdh-conformal-nets-iv p.11
See more: bdh-conformal-nets-iv p.13
Convention: a fusion of two defects is known up to isomorphism, so one, a defect again, is given for each pair; the functor depends on it up to natural isomorphism. -/
structure IsDefectFusionFunctor
    {comp : ∀ {A B C : FiniteNet}, Defect A B → Defect B C → Defect A C}
    (φ : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      BicolouredNet.Fusion D.net E.net (comp D E).net)
    (F : DefectPairs ⥤ DefectObj) : Prop where
  /-- Pairs of defects go to their fusions, and on morphisms it is the fusion of isomorphisms. -/
  map_eq : ∀ {A A' B B' C C' : FiniteNet} {D : Defect A B} {D' : Defect A' B'} {E : Defect B C}
    {E' : Defect B' C'} (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩) (γ : NetIso C.net C'.net)
    (ε : DefectIsoOver f.tgt γ E.net E'.net),
    ∃ (κ : DefectIsoOver f.src γ (comp D E).net (comp D' E').net)
      (hX : F.obj ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩ = ⟨A, C, comp D E⟩)
      (hY : F.obj ⟨⟨A', B', D'⟩, ⟨B', C', E'⟩, rfl⟩ = ⟨A', C', comp D' E'⟩),
      IsFusedIso (φ D E) (φ D' E') f.iso ε κ ∧
        F.map (X := ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩) (Y := ⟨⟨A', B', D'⟩, ⟨B', C', E'⟩, rfl⟩)
            { fst := f, snd := ⟨f.tgt, γ, ε⟩,
              w := (Category.comp_id _).trans (Category.id_comp _).symm } ≫ eqToHom hY =
          eqToHom hX ≫ (⟨f.src, γ, κ⟩ : (⟨A, C, comp D E⟩ : DefectObj) ⟶ ⟨A', C', comp D' E'⟩)
  /-- On every Connes fusion of vacuum sectors of two defects their composite is the von Neumann
  algebra that they generate, on the upper half circle and on the intervals in it. -/
  isGenerated : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) {H : Sector D.net D.net}
    {K : Sector E.net E.net}, H.IsVacuum → K.IsVacuum → ∀ (G : Sector.Gluing H K) {I : BiInterval}
    (hI : I.IsUpper), I.toInterval.carrier ⊆ BiInterval.standard.toInterval.carrier →
      ∃ (M : VonNeumannAlgebra G.space)
        (π : ((comp D E).net.alg I).Elements ≃⋆ₐ[ℂ] M.toStarSubalgebra),
        (∀ x, G.ActsOnFirst (H.upper _ hI.leftPart x) (π ((φ D E).left I x)).1) ∧
        (∀ y, G.ActsOnSecond (K.upper _ hI.rightPart y) (π ((φ D E).right I y)).1) ∧
        M.IsGeneratedBy (Set.range (fun x => (π ((φ D E).left I x)).1) ∪
          Set.range fun y => (π ((φ D E).right I y)).1)

/-- `F` is the vertical identity: a defect goes to its vacuum sector and an isomorphism to the
canonical unitary of standard forms over it.

See more: bdh-conformal-nets-iv p.12 -/
structure IsVacuumFunctor (O : Operations) (F : DefectObj ⥤ SectorObj) : Prop where
  /-- Defects go to their vacuum sectors, and on morphisms it is the canonical unitary. -/
  map_eq : ∀ {A A' B B' : FiniteNet} {D : Defect A B} {D' : Defect A' B'}
    (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩),
    ∃ (h : (⟨A, B, D, D, O.vacuum D⟩ : SectorObj) ⟶ ⟨A', B', D', D', O.vacuum D'⟩)
      (hX : F.obj (⟨A, B, D⟩ : DefectObj) = ⟨A, B, D, D, O.vacuum D⟩)
      (hY : F.obj (⟨A', B', D'⟩ : DefectObj) = ⟨A', B', D', D', O.vacuum D'⟩),
      F.map f ≫ eqToHom hY = eqToHom hX ≫ h ∧
        SectorObj.upperFunctor.map h = f ∧ SectorObj.lowerFunctor.map h = f ∧
        IsVacuumMap (X := (O.vacuum D).sector.toBimodule) (X' := (O.vacuum D').sector.toBimodule)
          (f.iso.hom BiInterval.standard) (O.vacuumIso D) (O.vacuumIso D') h.toCLM

/-- `F` is the vertical composition of sectors, the first on top: a pair goes to its Connes
fusion over the half circle of the middle defect and a pair of morphisms to their fusion over the
canonical unitary of the middle isomorphism.

See more: bdh-conformal-nets-iv p.12 -/
structure IsVerticalFusionFunctor (O : Operations) (F : SectorPairs ⥤ SectorObj) : Prop where
  /-- Pairs of sectors go to their fusions, and on morphisms it is the fusion of operators. -/
  map_eq : ∀ {A A' B B' : FiniteNet} {D E G : Defect A B} {D' E' G' : Defect A' B'}
    {H : DefectSector D E} {K : DefectSector E G} {H' : DefectSector D' E'}
    {K' : DefectSector E' G'} (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩)
    (g : (⟨A, B, E, G, K⟩ : SectorObj) ⟶ ⟨A', B', E', G', K'⟩)
    (e : SectorObj.lowerFunctor.map f = SectorObj.upperFunctor.map g),
    ∃ (h : (⟨A, B, D, G, O.vertical H K⟩ : SectorObj) ⟶ ⟨A', B', D', G', O.vertical H' K'⟩)
      (hX : F.obj ⟨⟨A, B, D, E, H⟩, ⟨A, B, E, G, K⟩, rfl⟩ = ⟨A, B, D, G, O.vertical H K⟩)
      (hY : F.obj ⟨⟨A', B', D', E', H'⟩, ⟨A', B', E', G', K'⟩, rfl⟩ =
        ⟨A', B', D', G', O.vertical H' K'⟩),
      F.map (X := ⟨⟨A, B, D, E, H⟩, ⟨A, B, E, G, K⟩, rfl⟩)
          (Y := ⟨⟨A', B', D', E', H'⟩, ⟨A', B', E', G', K'⟩, rfl⟩)
          { fst := f, snd := g,
            w := (Category.comp_id _).trans (e.trans (Category.id_comp _).symm) } ≫ eqToHom hY =
        eqToHom hX ≫ h ∧
        SectorObj.upperFunctor.map h = SectorObj.upperFunctor.map f ∧
        SectorObj.lowerFunctor.map h = SectorObj.lowerFunctor.map g ∧
        IsConnesFusionMap (f.lower.hom BiInterval.standard) (O.verticalFusion H K).product
          (O.verticalFusion H K).iso (O.verticalFusion H' K').product
          (O.verticalFusion H' K').iso f.toCLM g.toCLM h.toCLM

/-- `F` is the right whisker: a sector and a defect go to the horizontal fusion of the sector with
the vacuum sector of the defect, a pair of morphisms to their fusion over the middle net.

See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.14 -/
structure IsRightWhiskerFunctor (O : Operations) (F : RightWhiskerPairs ⥤ SectorObj) : Prop where
  /-- Pairs go to their whiskers, and on morphisms it is the fusion with a map of vacuum sectors. -/
  map_eq : ∀ {A A₁ B B₁ C C₁ : FiniteNet} {D D' : Defect A B} {D₁ D₁' : Defect A₁ B₁}
    {H : DefectSector D D'} {H₁ : DefectSector D₁ D₁'} {E : Defect B C} {E₁ : Defect B₁ C₁}
    (f : (⟨A, B, D, D', H⟩ : SectorObj) ⟶ ⟨A₁, B₁, D₁, D₁', H₁⟩) (γ : NetIso C.net C₁.net)
    (ε : DefectIsoOver f.tgt γ E.net E₁.net),
    ∃ (h : (⟨A, C, O.comp D E, O.comp D' E, O.whiskerRight H E⟩ : SectorObj) ⟶
        ⟨A₁, C₁, O.comp D₁ E₁, O.comp D₁' E₁, O.whiskerRight H₁ E₁⟩)
      (κ : DefectIsoOver f.src γ (O.comp D E).net (O.comp D₁ E₁).net)
      (κ' : DefectIsoOver f.src γ (O.comp D' E).net (O.comp D₁' E₁).net)
      (g : (O.vacuum E).sector.space →L[ℂ] (O.vacuum E₁).sector.space)
      (hX : F.obj ⟨⟨A, B, D, D', H⟩, ⟨B, C, E⟩, rfl⟩ =
        ⟨A, C, O.comp D E, O.comp D' E, O.whiskerRight H E⟩)
      (hY : F.obj ⟨⟨A₁, B₁, D₁, D₁', H₁⟩, ⟨B₁, C₁, E₁⟩, rfl⟩ =
        ⟨A₁, C₁, O.comp D₁ E₁, O.comp D₁' E₁, O.whiskerRight H₁ E₁⟩),
      F.map (X := ⟨⟨A, B, D, D', H⟩, ⟨B, C, E⟩, rfl⟩)
          (Y := ⟨⟨A₁, B₁, D₁, D₁', H₁⟩, ⟨B₁, C₁, E₁⟩, rfl⟩)
          { fst := f, snd := ⟨f.tgt, γ, ε⟩,
            w := (Category.comp_id _).trans (Category.id_comp _).symm } ≫ eqToHom hY =
        eqToHom hX ≫ h ∧
        (IsFusedIso (O.fusion D E) (O.fusion D₁ E₁) f.upper ε κ ∧
          SectorObj.upperFunctor.map h = ⟨f.src, γ, κ⟩) ∧
        (IsFusedIso (O.fusion D' E) (O.fusion D₁' E₁) f.lower ε κ' ∧
          SectorObj.lowerFunctor.map h = ⟨f.src, γ, κ'⟩) ∧
        IsVacuumMap (X := (O.vacuum E).sector.toBimodule) (X' := (O.vacuum E₁).sector.toBimodule)
          (ε.hom BiInterval.standard) (O.vacuumIso E) (O.vacuumIso E₁) g ∧
        IsConnesFusionMap (f.tgt.hom gluingInterval) (O.rightFusion H E).product
          (O.rightFusion H E).iso (O.rightFusion H₁ E₁).product (O.rightFusion H₁ E₁).iso
          f.toCLM g h.toCLM

/-- `F` is the left whisker: a defect and a sector go to the horizontal fusion of the vacuum
sector of the defect with the sector, a pair of morphisms to their fusion over the middle net.

See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.14 -/
structure IsLeftWhiskerFunctor (O : Operations) (F : LeftWhiskerPairs ⥤ SectorObj) : Prop where
  /-- Pairs go to their whiskers, and on morphisms it is the fusion with a map of vacuum sectors. -/
  map_eq : ∀ {A A₁ B B₁ C C₁ : FiniteNet} {D : Defect A B} {D₁ : Defect A₁ B₁}
    {E E' : Defect B C} {E₁ E₁' : Defect B₁ C₁} {K : DefectSector E E'}
    {K₁ : DefectSector E₁ E₁'} (α : NetIso A.net A₁.net)
    (g : (⟨B, C, E, E', K⟩ : SectorObj) ⟶ ⟨B₁, C₁, E₁, E₁', K₁⟩)
    (δ : DefectIsoOver α g.src D.net D₁.net),
    ∃ (h : (⟨A, C, O.comp D E, O.comp D E', O.whiskerLeft D K⟩ : SectorObj) ⟶
        ⟨A₁, C₁, O.comp D₁ E₁, O.comp D₁ E₁', O.whiskerLeft D₁ K₁⟩)
      (κ : DefectIsoOver α g.tgt (O.comp D E).net (O.comp D₁ E₁).net)
      (κ' : DefectIsoOver α g.tgt (O.comp D E').net (O.comp D₁ E₁').net)
      (f : (O.vacuum D).sector.space →L[ℂ] (O.vacuum D₁).sector.space)
      (hX : F.obj ⟨⟨A, B, D⟩, ⟨B, C, E, E', K⟩, rfl⟩ =
        ⟨A, C, O.comp D E, O.comp D E', O.whiskerLeft D K⟩)
      (hY : F.obj ⟨⟨A₁, B₁, D₁⟩, ⟨B₁, C₁, E₁, E₁', K₁⟩, rfl⟩ =
        ⟨A₁, C₁, O.comp D₁ E₁, O.comp D₁ E₁', O.whiskerLeft D₁ K₁⟩),
      F.map (X := ⟨⟨A, B, D⟩, ⟨B, C, E, E', K⟩, rfl⟩)
          (Y := ⟨⟨A₁, B₁, D₁⟩, ⟨B₁, C₁, E₁, E₁', K₁⟩, rfl⟩)
          { fst := ⟨α, g.src, δ⟩, snd := g,
            w := (Category.comp_id _).trans (Category.id_comp _).symm } ≫ eqToHom hY =
        eqToHom hX ≫ h ∧
        (IsFusedIso (O.fusion D E) (O.fusion D₁ E₁) δ g.upper κ ∧
          SectorObj.upperFunctor.map h = ⟨α, g.tgt, κ⟩) ∧
        (IsFusedIso (O.fusion D E') (O.fusion D₁ E₁') δ g.lower κ' ∧
          SectorObj.lowerFunctor.map h = ⟨α, g.tgt, κ'⟩) ∧
        IsVacuumMap (X := (O.vacuum D).sector.toBimodule) (X' := (O.vacuum D₁).sector.toBimodule)
          (δ.hom BiInterval.standard) (O.vacuumIso D) (O.vacuumIso D₁) f ∧
        IsConnesFusionMap (g.src.hom gluingInterval) (O.leftFusion D K).product
          (O.leftFusion D K).iso (O.leftFusion D₁ K₁).product (O.leftFusion D₁ K₁).iso
          f g.toCLM h.toCLM

/-- `F` gives the left identity sectors along the collapse `Φ` of the gap: through the
identifications `u` of the vacuum sectors with the left identity sectors, which twist the action
above by `Φ` and keep the one below, a defect goes to its left identity sector and an isomorphism to
its map of vacuum sectors, over it and over its fusion with that of the identity defects.

See more: bdh-conformal-nets-iv p.14
See more: bdh-conformal-nets-iv p.15
Convention: `Φ`, given on the upper half circle and by reflection below, and `u`, picked in the source, are any, `u` once for all defects: `Φ` fixes the functor up to conjugation; the action below is prescribed on the lower half circle, which fixes the rest by strong additivity; circles scaled as for `Sector`. -/
structure IsLeftUnitFunctor (O : Operations) (Φ : ℝ → ℝ)
    (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
    (F : DefectObj ⥤ SectorObj) : Prop where
  /-- `Φ` closes the gap on the white side. -/
  isCollapse : Sector.IsLeftCollapse Φ
  /-- Identity sectors are vacuum sectors on which the intervals around the upper defect point act
  through `Φ`, and morphisms go to maps of vacuum sectors. -/
  twist : (∀ {A B : FiniteNet} (D : Defect A B),
      (∀ {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper)
        (l : BiInterval.WhiteEmb I.leftPart.oriented J), (∀ t, (l.toFun t : ℝ) = Φ (t - 1 / 3)) →
          ∀ x v, u D ((O.vacuum D).sector.upper J hJ (D.net.white l x) v) =
            (O.leftUnit D).sector.upper I hI
              ((O.fusion (Defect.identity A) D).left I x) (u D v)) ∧
      (∀ {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper)
        (r : BiInterval.Emb I.rightPart J), (∀ t, (r.toFun t : ℝ) = Φ (t + 1 / 3)) →
          ∀ y v, u D ((O.vacuum D).sector.upper J hJ (D.net.map r y) v) =
            (O.leftUnit D).sector.upper I hI
              ((O.fusion (Defect.identity A) D).right I y) (u D v)) ∧
      ∀ {I : BiInterval} (hI : I.IsLower), -1 ≤ I.lo → I.hi ≤ 1 → ∀ x v,
        u D ((O.vacuum D).sector.lower I hI x v) = (O.leftUnit D).sector.lower I hI x (u D v)) ∧
    ∀ {A A' B B' : FiniteNet} {D : Defect A B} {D' : Defect A' B'}
      (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩),
      ∃ (h : (⟨A, B, O.comp (Defect.identity A) D, D, O.leftUnit D⟩ : SectorObj) ⟶
          ⟨A', B', O.comp (Defect.identity A') D', D', O.leftUnit D'⟩)
        (κ : DefectIsoOver f.src f.tgt (O.comp (Defect.identity A) D).net
          (O.comp (Defect.identity A') D').net)
        (g : (O.vacuum D).sector.space →L[ℂ] (O.vacuum D').sector.space)
        (hX : F.obj (⟨A, B, D⟩ : DefectObj) =
          ⟨A, B, O.comp (Defect.identity A) D, D, O.leftUnit D⟩)
        (hY : F.obj (⟨A', B', D'⟩ : DefectObj) =
          ⟨A', B', O.comp (Defect.identity A') D', D', O.leftUnit D'⟩),
        F.map f ≫ eqToHom hY = eqToHom hX ≫ h ∧
          SectorObj.upperFunctor.map h = ⟨f.src, f.tgt, κ⟩ ∧
          SectorObj.lowerFunctor.map h = f ∧
          IsFusedIso (α := f.src) (β := f.src) (γ := f.tgt) (O.fusion (Defect.identity A) D)
            (O.fusion (Defect.identity A') D') (identityFunctor.map (X := A) (Y := A') f.src).iso
            f.iso κ ∧
          IsVacuumMap (X := (O.vacuum D).sector.toBimodule) (X' := (O.vacuum D').sector.toBimodule)
            (f.iso.hom BiInterval.standard) (O.vacuumIso D) (O.vacuumIso D') g ∧
          ∀ v, h.toCLM (u D v) = u D' (g v)

/-- `F` gives the right identity sectors along `Φ`, the mirror image of a left collapse: the mirror
image of the left ones, for the fusion of a defect with the identity defect of its black net, read
through identifications `u` of the vacuum sectors with the right identity sectors.

See more: bdh-conformal-nets-iv p.15
Convention: `Φ`, given on the upper half circle and by reflection below, and `u`, picked in the source, are any, `u` once for all defects, so `Φ` fixes the functor up to conjugation; of an identification only the two halves are prescribed, which for defects determines the rest by strong additivity. -/
structure IsRightUnitFunctor (O : Operations) (Φ : ℝ → ℝ)
    (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
    (F : DefectObj ⥤ SectorObj) : Prop where
  /-- Identity sectors are twisted vacuum sectors, and morphisms go to maps of vacuum sectors. -/
  exists_twist : ∃
      (l : BiInterval.Emb BiInterval.standard.leftPart BiInterval.standard)
      (r : BiInterval.BlackEmb BiInterval.standard.rightPart.oriented BiInterval.standard),
    (Sector.IsRightCollapse Φ ∧ (∀ t, (l.toFun t : ℝ) = Φ ((t : ℝ) - 1 / 3)) ∧
      ∀ t, (r.toFun t : ℝ) = Φ ((t : ℝ) + 1 / 3)) ∧
    (∀ {A B : FiniteNet} (D : Defect A B),
      (∀ x v, u D ((O.vacuum D).sector.upper _ BiInterval.isUpper_standard (D.net.map l x) v) =
        (O.rightUnit D).sector.upper _ BiInterval.isUpper_standard
          ((O.fusion D (Defect.identity B)).left _ x) (u D v)) ∧
      (∀ y v, u D ((O.vacuum D).sector.upper _ BiInterval.isUpper_standard (D.net.black r y) v) =
        (O.rightUnit D).sector.upper _ BiInterval.isUpper_standard
          ((O.fusion D (Defect.identity B)).right _ y) (u D v)) ∧
      ∀ x v, u D ((O.vacuum D).sector.lower _ BiInterval.isLower_standard_reverse x v) =
        (O.rightUnit D).sector.lower _ BiInterval.isLower_standard_reverse x (u D v)) ∧
    ∀ {A A' B B' : FiniteNet} {D : Defect A B} {D' : Defect A' B'}
      (f : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩),
      ∃ (h : (⟨A, B, O.comp D (Defect.identity B), D, O.rightUnit D⟩ : SectorObj) ⟶
          ⟨A', B', O.comp D' (Defect.identity B'), D', O.rightUnit D'⟩)
        (κ : DefectIsoOver f.src f.tgt (O.comp D (Defect.identity B)).net
          (O.comp D' (Defect.identity B')).net)
        (g : (O.vacuum D).sector.space →L[ℂ] (O.vacuum D').sector.space)
        (hX : F.obj (⟨A, B, D⟩ : DefectObj) =
          ⟨A, B, O.comp D (Defect.identity B), D, O.rightUnit D⟩)
        (hY : F.obj (⟨A', B', D'⟩ : DefectObj) =
          ⟨A', B', O.comp D' (Defect.identity B'), D', O.rightUnit D'⟩),
        F.map f ≫ eqToHom hY = eqToHom hX ≫ h ∧
          SectorObj.upperFunctor.map h = ⟨f.src, f.tgt, κ⟩ ∧
          SectorObj.lowerFunctor.map h = f ∧
          IsFusedIso (α := f.src) (β := f.tgt) (γ := f.tgt) (O.fusion D (Defect.identity B))
            (O.fusion D' (Defect.identity B')) f.iso
            (identityFunctor.map (X := B) (Y := B') f.tgt).iso κ ∧
          IsVacuumMap (X := (O.vacuum D).sector.toBimodule) (X' := (O.vacuum D').sector.toBimodule)
            (f.iso.hom BiInterval.standard) (O.vacuumIso D) (O.vacuumIso D') g ∧
          ∀ v, h.toCLM (u D v) = u D' (g v)

end FieldTheoryResults.ConformalNets
