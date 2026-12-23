/-
Tests for the canonical maps between composites of sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps
import Canon.FieldTheoryResults.ConformalNets.Basic.Sanity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialOperations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ExpansionSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumFusionExists
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedExpansion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Unique

/-!
# Tests for the canonical maps

The unitors and the associator of vertical fusion exist for every choice of operations, each is
forced, natural in the sectors, and neither zero nor another multiple is one. At a vacuum sector the
two unitors agree, and with the associator they satisfy the triangle and the pentagon.

Every two composable defects have exactly one pair of expansions. Both are the positive unitary, and
they are natural.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.CanonicalMapsTests

open CategoryTheory ConformalNet VonNeumannAlgebra VonNeumannAlgebra.StandardForm

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A B C : FiniteNet} {D E F G : Defect A B}

/-- **Every sector has exactly one top identity, and this is an isomorphism.** -/
theorem isTopUnitMap_iff (O : Operations) (H : DefectSector D E) :
    ∃ e : (⟨A, B, D, E, O.vertical (O.vacuum D) H⟩ : SectorObj) ≅ ⟨A, B, D, E, H⟩,
      ∀ f, IsTopUnitMap O H f ↔ f = e.hom := by
  obtain ⟨e, he⟩ := O.exists_isTopUnit H
  obtain ⟨Υ, hΥ, hinv⟩ := he.inv_apply
  refine ⟨e, fun f => ⟨fun ⟨hu, hl, hf⟩ =>
    Operations.sectorHom_eq (hu.trans he.1.symm) (hl.trans he.2.1.symm) fun v => ?_,
    fun h => h ▸ he⟩⟩
  · obtain ⟨η, rfl⟩ := Υ.surjective v
    refine Eq.trans ?_
      ((congrArg (SectorHom.toCLM e.hom) (hinv η).symm).trans (Operations.toCLM_hom_inv e η)).symm
    rw [hΥ.apply (O.isBimoduleUnitary_vacuumIso D).2 η]
    refine (hf.map_tmul _ 1 η fun v => ?_).trans (by rw [map_one]; rfl)
    rw [map_one]; rfl

/-- **Every sector has exactly one bottom identity, and this is an isomorphism.** -/
theorem isBottomUnitMap_iff (O : Operations) (H : DefectSector D E) :
    ∃ e : (⟨A, B, D, E, O.vertical H (O.vacuum E)⟩ : SectorObj) ≅ ⟨A, B, D, E, H⟩,
      ∀ f, IsBottomUnitMap O H f ↔ f = e.hom := by
  obtain ⟨e, he⟩ := O.exists_isBottomUnit H
  obtain ⟨Υ, hΥ, hinv⟩ := he.inv_apply
  have key : ∀ ξ v, SectorHom.toCLM e.hom ((O.verticalFusion H (O.vacuum E)).iso
      ((O.verticalFusion H (O.vacuum E)).product.tmul ξ (O.vacuumIso E v))) = ξ.1 v := fun ξ v =>
    (congrArg (SectorHom.toCLM e.hom) ((hinv _).trans (hΥ ξ v)).symm).trans
      (Operations.toCLM_hom_inv e _)
  refine ⟨e, fun f => ⟨fun ⟨hu, hl, hf⟩ =>
    Operations.sectorHom_eq (hu.trans he.1.symm) (hl.trans he.2.1.symm) fun v => ?_,
    fun h => h ▸ he⟩⟩
  obtain ⟨x, rfl⟩ := Υ.surjective v
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.standard E)
    (X := H.sector.toBimodule)
    (A := f.toCLM ∘L
      (Υ : H.sector.toBimodule.space →L[ℂ] (O.vertical H (O.vacuum E)).sector.space))
    (B := e.hom.toCLM ∘L
      (Υ : H.sector.toBimodule.space →L[ℂ] (O.vertical H (O.vacuum E)).sector.space))
    fun ξ v => ?_) x
  show f.toCLM (Υ (ξ.1 v)) = SectorHom.toCLM e.hom (Υ (ξ.1 v))
  rw [hΥ ξ v]
  exact (hf.map_tmul ξ v).trans (key ξ v).symm

/-- The zero map from a vertical composite with a vacuum sector to a sector. -/
def zeroMap (H : DefectSector D E) :
    (⟨A, B, D, E, O.vertical (O.vacuum D) H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H⟩ where
  src := NetIso.id A.net
  tgt := NetIso.id B.net
  upper := DefectIsoOver.id D.net
  lower := DefectIsoOver.id E.net
  toCLM := 0
  comm_white _ _ _ := by simp
  comm_black _ _ _ := by simp
  comm_upper _ _ _ := by simp
  comm_lower _ _ _ := by simp

/-- **The zero map is no top unit map of a line.** -/
theorem not_isTopUnitMap_zero :
    ¬IsTopUnitMap O BasicTests.trivialSectorObj.sector
      (zeroMap BasicTests.trivialSectorObj.sector) := fun h => by
    obtain ⟨e, h'⟩ := isTopUnitMap_iff O BasicTests.trivialSectorObj.sector
    have h1 := Operations.toCLM_hom_inv e (show ℂ from 1)
    rw [← congrArg SectorHom.toCLM ((h' _).1 h)] at h1
    exact zero_ne_one (α := ℂ) h1

/-- **Every three composable sectors have exactly one associator, and this is an isomorphism.** -/
theorem isFusionAssociatorMap_iff (O : Operations) (H : DefectSector D E) (K : DefectSector E F)
    (L : DefectSector F G) :
    ∃ e : (⟨A, B, D, G, O.vertical (O.vertical H K) L⟩ : SectorObj) ≅
        ⟨A, B, D, G, O.vertical H (O.vertical K L)⟩,
      ∀ f, IsFusionAssociatorMap O H K L f ↔ f = e.hom := by
  obtain ⟨e, he⟩ := O.exists_isAssociatorIso H K L
  refine ⟨e, fun f => ⟨fun ⟨hu, hl, hf⟩ =>
    Operations.sectorHom_eq (hu.trans he.1.symm) (hl.trans he.2.1.symm) fun v => ?_,
    fun h => h ▸ he⟩⟩
  refine DFunLike.congr_fun (Operations.eq_of_triples fun ξ η θ ζ h => ?_) v
  exact ((LinearIsometryEquiv.symm_apply_eq _).1 (hf.map_tmul ξ η θ ζ h)).trans
    ((LinearIsometryEquiv.symm_apply_eq _).1 (he.2.2.map_tmul ξ η θ ζ h)).symm

open FurtherNotions.ConformalNets
open SectorObj (upperFunctor lowerFunctor)
open TrivialOperations (smulHom)

/-! ### Naturality -/

section Natural

variable {A' B' : FiniteNet} {D' E' F' G' : Defect A' B'} {H : DefectSector D E}
  {H' : DefectSector D' E'} {K : DefectSector E F} {K' : DefectSector E' F'}
  {L : DefectSector F G} {L' : DefectSector F' G'}

/-- **The top identity is natural**: for a morphism `f` of sectors, over any isomorphisms of the
defects, it carries the fusion of the map of vacuum sectors with `f` to `f`. -/
theorem isTopUnitMap_natural {t t'} (ht : IsTopUnitMap O H t) (ht' : IsTopUnitMap O H' t')
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩) (w) :
    O.vertMap (H := O.vacuumFunctor.obj ⟨A, B, D⟩) (K := ⟨A, B, D, E, H⟩)
        (H' := O.vacuumFunctor.obj ⟨A', B', D'⟩) (K' := ⟨A', B', D', E', H'⟩) rfl rfl
        (O.vacuumFunctor.map (upperFunctor.map f)) f w ≫ t' = t ≫ f := by
  obtain ⟨e, ue⟩ := isTopUnitMap_iff O H
  obtain ⟨e', ue'⟩ := isTopUnitMap_iff O H'
  obtain rfl := (ue t).1 ht
  have he : O.IsTopUnit H e := ht
  obtain rfl := (ue' t').1 ht'
  have he' : O.IsTopUnit H' e' := ht'
  obtain ⟨hu, hl, hk⟩ := O.vertMap_spec (H := O.vacuum D) (H' := O.vacuum D')
    (O.vacuumFunctor.map (upperFunctor.map f)) f w
  exact he.natural he' f (O.isVacuumMap_vacuumFunctor (upperFunctor.map f))
    (hu.trans (O.exists_vacuumHom (upperFunctor.map f)).choose_spec.1) hl hk

/-- **The bottom identity is natural.** -/
theorem isBottomUnitMap_natural {b b'} (hb : IsBottomUnitMap O H b) (hb' : IsBottomUnitMap O H' b')
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩) (w) :
    O.vertMap (H := ⟨A, B, D, E, H⟩) (K := O.vacuumFunctor.obj ⟨A, B, E⟩)
        (H' := ⟨A', B', D', E', H'⟩) (K' := O.vacuumFunctor.obj ⟨A', B', E'⟩) rfl rfl f
        (O.vacuumFunctor.map (lowerFunctor.map f)) w ≫ b' = b ≫ f := by
  obtain ⟨e, ue⟩ := isBottomUnitMap_iff O H
  obtain ⟨e', ue'⟩ := isBottomUnitMap_iff O H'
  obtain rfl := (ue b).1 hb
  have he : O.IsBottomUnit H e := hb
  obtain rfl := (ue' b').1 hb'
  have he' : O.IsBottomUnit H' e' := hb'
  obtain ⟨hu, hl, hk⟩ := O.vertMap_spec (K := O.vacuum E) (K' := O.vacuum E') f
    (O.vacuumFunctor.map (lowerFunctor.map f)) w
  obtain ⟨h₁, h₂, -⟩ := (O.exists_vacuumHom (lowerFunctor.map f)).choose_spec
  exact he.natural he' f h₁ (O.isVacuumMap_vacuumFunctor (lowerFunctor.map f)) hu (hl.trans h₂) hk

/-- **The associator is natural** in all three sectors. -/
theorem isFusionAssociatorMap_natural {a a'} (ha : IsFusionAssociatorMap O H K L a)
    (ha' : IsFusionAssociatorMap O H' K' L' a')
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A', B', E', F', K'⟩)
    (h : (⟨A, B, F, G, L⟩ : SectorObj) ⟶ ⟨A', B', F', G', L'⟩) (w₁ w₂ w₃ w₄) :
    O.vertMap (H := ⟨A, B, D, F, O.vertical H K⟩) (K := ⟨A, B, F, G, L⟩)
        (H' := ⟨A', B', D', F', O.vertical H' K'⟩) (K' := ⟨A', B', F', G', L'⟩) rfl rfl
        (O.vertMap (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩) (H' := ⟨A', B', D', E', H'⟩)
          (K' := ⟨A', B', E', F', K'⟩) rfl rfl f g w₁) h w₂ ≫ a' =
      a ≫ O.vertMap (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, G, O.vertical K L⟩)
        (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', G', O.vertical K' L'⟩) rfl rfl f
        (O.vertMap (H := ⟨A, B, E, F, K⟩) (K := ⟨A, B, F, G, L⟩) (H' := ⟨A', B', E', F', K'⟩)
          (K' := ⟨A', B', F', G', L'⟩) rfl rfl g h w₃) w₄ := by
  obtain ⟨e, ue⟩ := isFusionAssociatorMap_iff O H K L
  obtain ⟨e', ue'⟩ := isFusionAssociatorMap_iff O H' K' L'
  obtain rfl := (ue a).1 ha
  have he : O.IsAssociatorIso H K L e := ha
  obtain rfl := (ue' a').1 ha'
  have he' : O.IsAssociatorIso H' K' L' e' := ha'
  obtain ⟨u₁, l₁, v₁⟩ := O.vertMap_spec f g w₁
  obtain ⟨u₂, l₂, v₂⟩ := O.vertMap_spec (H := O.vertical H K) (H' := O.vertical H' K') _ h w₂
  obtain ⟨u₃, l₃, v₃⟩ := O.vertMap_spec g h w₃
  obtain ⟨u₄, l₄, v₄⟩ := O.vertMap_spec (K := O.vertical K L) (K' := O.vertical K' L') f _ w₄
  exact he.natural he' v₁ v₂ v₃
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x) u₃) v₄
    (u₂.trans (u₁.trans u₄.symm)) (l₂.trans (l₃.symm.trans l₄.symm))

end Natural

/-! ### The axioms of the units and the associator -/

/-- **At a vacuum sector the top identity is the bottom identity.** -/
theorem isTopUnitMap_vacuum_iff
    (f : (⟨A, B, D, D, O.vertical (O.vacuum D) (O.vacuum D)⟩ : SectorObj) ⟶
      ⟨A, B, D, D, O.vacuum D⟩) :
    IsTopUnitMap O (O.vacuum D) f ↔ IsBottomUnitMap O (O.vacuum D) f := by
  obtain ⟨e, hu⟩ := isTopUnitMap_iff O (O.vacuum D)
  obtain ⟨e', hu'⟩ := isBottomUnitMap_iff O (O.vacuum D)
  have he : O.IsTopUnit (O.vacuum D) e := (hu _).2 rfl
  obtain rfl := he.eq_bottomUnit ((hu' _).2 rfl)
  rw [hu, hu']

variable {N : Defect A B} {H H' : DefectSector D E} {K K' : DefectSector E F} {L : DefectSector F G}
  {M : DefectSector G N}

/-- The vertical composite of two morphisms over identities, as a morphism. -/
theorem exists_hom_eq {f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H'⟩}
    {g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A, B, E, F, K'⟩} (hf : upperFunctor.map f = 𝟙 _)
    (hm : lowerFunctor.map f = upperFunctor.map g) (hg : lowerFunctor.map g = 𝟙 _) :
    ∃ k : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ⟶ ⟨A, B, D, F, O.vertical H' K'⟩,
      upperFunctor.map k = 𝟙 _ ∧ lowerFunctor.map k = 𝟙 _ ∧ O.IsVerticalValue f g k.toCLM ∧
        ∀ T, O.IsVerticalValue f g T → T = k.toCLM := by
  obtain ⟨k, h₁, h₂, h₃⟩ := O.exists_vertMap f g hm
  exact ⟨k, h₁.trans hf, h₂.trans hg, h₃, fun T hT => hT.unique h₃⟩

/-- **The associator followed by the top identity** is the top identity of the first sector. -/
theorem isVerticalValue_comp_top {a t t'} (ha : IsFusionAssociatorMap O (O.vacuum D) H K a)
    (ht : IsTopUnitMap O H t) (ht' : IsTopUnitMap O (O.vertical H K) t') :
    O.IsVerticalValue t (𝟙 (⟨A, B, E, F, K⟩ : SectorObj)) (t'.toCLM ∘L a.toCLM) := by
  obtain ⟨a₀, ua⟩ := isFusionAssociatorMap_iff O (O.vacuum D) H K
  obtain ⟨t₀, ut⟩ := isTopUnitMap_iff O H
  obtain ⟨t₁, ut'⟩ := isTopUnitMap_iff O (O.vertical H K)
  obtain rfl := (ua a).1 ha
  have h₀ : O.IsAssociatorIso (O.vacuum D) H K a₀ := ha
  obtain rfl := (ut t).1 ht
  have h₁ : O.IsTopUnit H t₀ := ht
  obtain rfl := (ut' t').1 ht'
  have h₂ : O.IsTopUnit (O.vertical H K) t₁ := ht'
  obtain ⟨k, u, l, v, -⟩ := exists_hom_eq (O := O) (g := 𝟙 (⟨A, B, E, F, K⟩ : SectorObj)) h₁.1
    h₁.2.1 rfl
  have e : SectorHom.toCLM t₁.hom ∘L SectorHom.toCLM a₀.hom = k.toCLM :=
    congrArg SectorHom.toCLM (h₀.comp_topUnit h₁ h₂ u l v)
  rwa [e]

/-- **The associator and the bottom identity** of the second sector are that of the composite. -/
theorem comp_eq_bottom {a b b' T} (ha : IsFusionAssociatorMap O H K (O.vacuum F) a)
    (hb : IsBottomUnitMap O K b) (hb' : IsBottomUnitMap O (O.vertical H K) b')
    (hT : O.IsVerticalValue (𝟙 (⟨A, B, D, E, H⟩ : SectorObj)) b T) :
    T ∘L a.toCLM = b'.toCLM := by
  obtain ⟨a₀, ua⟩ := isFusionAssociatorMap_iff O H K (O.vacuum F)
  obtain ⟨t₀, ut⟩ := isBottomUnitMap_iff O K
  obtain ⟨t₁, ut'⟩ := isBottomUnitMap_iff O (O.vertical H K)
  obtain rfl := (ua a).1 ha
  have h₀ : O.IsAssociatorIso H K (O.vacuum F) a₀ := ha
  obtain rfl := (ut b).1 hb
  have h₁ : O.IsBottomUnit K t₀ := hb
  obtain rfl := (ut' b').1 hb'
  have h₂ : O.IsBottomUnit (O.vertical H K) t₁ := hb'
  obtain ⟨k, u, l, v, hk⟩ := exists_hom_eq (O := O) (f := 𝟙 (⟨A, B, D, E, H⟩ : SectorObj)) rfl
    h₁.1.symm h₁.2.1
  rw [hk T hT]
  exact congrArg SectorHom.toCLM (h₀.comp_bottomUnit h₁ h₂ u l v)

/-- **The triangle** of the associator and the two identities of the middle vacuum sector. -/
theorem isVerticalValue_triangle {a t b T} (ha : IsFusionAssociatorMap O H (O.vacuum E) K a)
    (ht : IsTopUnitMap O K t) (hb : IsBottomUnitMap O H b)
    (hT : O.IsVerticalValue (𝟙 (⟨A, B, D, E, H⟩ : SectorObj)) t T) :
    O.IsVerticalValue b (𝟙 (⟨A, B, E, F, K⟩ : SectorObj)) (T ∘L a.toCLM) := by
  obtain ⟨a₀, ua⟩ := isFusionAssociatorMap_iff O H (O.vacuum E) K
  obtain ⟨t₀, ut⟩ := isTopUnitMap_iff O K
  obtain ⟨t₁, ut'⟩ := isBottomUnitMap_iff O H
  obtain rfl := (ua a).1 ha
  have h₀ : O.IsAssociatorIso H (O.vacuum E) K a₀ := ha
  obtain rfl := (ut t).1 ht
  have h₁ : O.IsTopUnit K t₀ := ht
  obtain rfl := (ut' b).1 hb
  have h₂ : O.IsBottomUnit H t₁ := hb
  obtain ⟨k, u, l, v, hk⟩ := exists_hom_eq (O := O) (f := 𝟙 (⟨A, B, D, E, H⟩ : SectorObj)) rfl
    h₁.1.symm h₁.2.1
  obtain ⟨k', u', l', v', -⟩ := exists_hom_eq (O := O) (g := 𝟙 (⟨A, B, E, F, K⟩ : SectorObj))
    h₂.1 h₂.2.1 rfl
  rw [hk T hT]
  have e : k.toCLM ∘L SectorHom.toCLM a₀.hom = k'.toCLM :=
    congrArg SectorHom.toCLM (h₀.triangle h₁ h₂ u l v u' l' v')
  rwa [e]

/-- **The pentagon.** -/
theorem associator_pentagon {a a' b b' b'' S T}
    (ha : IsFusionAssociatorMap O (O.vertical H K) L M a)
    (ha' : IsFusionAssociatorMap O H K (O.vertical L M) a')
    (hb : IsFusionAssociatorMap O H K L b) (hb' : IsFusionAssociatorMap O H (O.vertical K L) M b')
    (hb'' : IsFusionAssociatorMap O K L M b'')
    (hS : O.IsVerticalValue b (𝟙 (⟨A, B, G, N, M⟩ : SectorObj)) S)
    (hT : O.IsVerticalValue (𝟙 (⟨A, B, D, E, H⟩ : SectorObj)) b'' T) :
    a'.toCLM ∘L a.toCLM = T ∘L b'.toCLM ∘L S := by
  obtain ⟨a₀, u₀⟩ := isFusionAssociatorMap_iff O (O.vertical H K) L M
  obtain ⟨a₁, u₁⟩ := isFusionAssociatorMap_iff O H K (O.vertical L M)
  obtain ⟨a₂, u₂⟩ := isFusionAssociatorMap_iff O H K L
  obtain ⟨a₃, u₃⟩ := isFusionAssociatorMap_iff O H (O.vertical K L) M
  obtain ⟨a₄, u₄⟩ := isFusionAssociatorMap_iff O K L M
  obtain rfl := (u₀ a).1 ha
  have h₀ : O.IsAssociatorIso (O.vertical H K) L M a₀ := ha
  obtain rfl := (u₁ a').1 ha'
  have h₁ : O.IsAssociatorIso H K (O.vertical L M) a₁ := ha'
  obtain rfl := (u₂ b).1 hb
  have h₂ : O.IsAssociatorIso H K L a₂ := hb
  obtain rfl := (u₃ b').1 hb'
  have h₃ : O.IsAssociatorIso H (O.vertical K L) M a₃ := hb'
  obtain rfl := (u₄ b'').1 hb''
  have h₄ : O.IsAssociatorIso K L M a₄ := hb''
  obtain ⟨k, u, l, v, hk⟩ := exists_hom_eq (O := O) (g := 𝟙 (⟨A, B, G, N, M⟩ : SectorObj)) h₂.1
    h₂.2.1 rfl
  obtain ⟨k', u', l', v', hk'⟩ := exists_hom_eq (O := O) (f := 𝟙 (⟨A, B, D, E, H⟩ : SectorObj))
    rfl h₄.1.symm h₄.2.1
  rw [hk S hS, hk' T hT]
  exact congrArg SectorHom.toCLM (h₀.pentagon h₁ h₂ h₃ h₄ u l v u' l' v')

/-! ### Multiples and a value -/

/-- **A multiple of the bottom identity is none.** -/
theorem eq_one_of_isBottomUnitMap_smul (hH : ∃ v : H.sector.space, v ≠ 0) {f z}
    (hf : IsBottomUnitMap O H f) (hz : IsBottomUnitMap O H (smulHom z f)) : z = 1 := by
  obtain ⟨e, hu⟩ := isBottomUnitMap_iff O H
  obtain rfl := (hu f).1 hf
  exact eq_one_of_smulHom_eq e hH ((hu _).1 hz)

/-- **A multiple of the top identity is none.** -/
theorem eq_one_of_isTopUnitMap_smul (hH : ∃ v : H.sector.space, v ≠ 0) {f z}
    (hf : IsTopUnitMap O H f) (hz : IsTopUnitMap O H (smulHom z f)) : z = 1 := by
  obtain ⟨e, hu⟩ := isTopUnitMap_iff O H
  obtain rfl := (hu f).1 hf
  exact eq_one_of_smulHom_eq e hH ((hu _).1 hz)

/-- **A multiple of the associator is none.** -/
theorem eq_one_of_isFusionAssociatorMap_smul
    (hH : ∃ v : (O.vertical H (O.vertical K L)).sector.space, v ≠ 0) {f z}
    (hf : IsFusionAssociatorMap O H K L f) (hz : IsFusionAssociatorMap O H K L (smulHom z f)) :
    z = 1 := by
  obtain ⟨e, hu⟩ := isFusionAssociatorMap_iff O H K L
  obtain rfl := (hu f).1 hf
  exact eq_one_of_smulHom_eq e hH ((hu _).1 hz)

/-- **A value at the trivial line**: both identities carry `e ⊠ e` to `e`. -/
theorem isTopUnitMap_line (O : Operations) {f} (hf : IsTopUnitMap O (O.vacuum Line.defect) f) :
    ∃ (e : (O.vacuum Line.defect).sector.space)
      (ξ : (O.standard Line.defect).boundedVectors (O.vacuum Line.defect).sector.toBimodule),
      ‖e‖ = 1 ∧ ξ.1 ((O.vacuumIso Line.defect).symm e) = e ∧
        f.toCLM ((O.verticalFusion (O.vacuum Line.defect) (O.vacuum Line.defect)).iso
          ((O.verticalFusion (O.vacuum Line.defect) (O.vacuum Line.defect)).product.tmul ξ e)) =
            e := by
  obtain ⟨e, he⟩ := TrivialOperations.exists_norm_eq_one_vacuum O
  let ξ : (O.standard Line.defect).boundedVectors (O.vacuum Line.defect).sector.toBimodule :=
    ⟨((O.vacuumIso Line.defect).toContinuousLinearEquiv :
        (O.standard Line.defect).space →L[ℂ] (O.vacuum Line.defect).sector.space),
      TrivialOperations.isScalar_defect.mem_boundedVectors _ _ _⟩
  refine ⟨e, ξ, he, (O.vacuumIso Line.defect).apply_symm_apply e, ?_⟩
  refine (hf.2.2.map_tmul ξ 1 e fun v => ?_).trans (by rw [map_one]; rfl)
  rw [map_one]
  rfl

/-! ### The vertical identity expansions -/

section Expansions

variable {C : FiniteNet}

/-- **Every two composable defects have exactly one pair of expansions**, whichever `1 ⊠ 1`
isomorphism is named, and both are the same isomorphism. -/
theorem isVacuumExpansion_iff (O : Operations) : Nonempty (VacuumFusion O) ∧
    ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      ∃ e : (⟨A, C, O.comp D E, O.comp D E, O.whiskerRight (O.vacuum D) E⟩ : SectorObj) ≅
          ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩,
        ∀ Ω f g, IsVacuumExpansion O Ω D E f g ↔ f = e.hom ∧ g = e.hom := by
  obtain ⟨Ω₀⟩ := nonempty_vacuumFusion O
  refine ⟨⟨Ω₀⟩, fun {A B C} D E => ?_⟩
  have := Ω₀.isIso_hom D E
  exact ⟨asIso (Ω₀.hom D E), fun Ω f g => by rw [Subsingleton.elim Ω Ω₀]; rfl⟩

/-- **The expansions are the positive unitaries** from the fusion of the two vacuum sectors to that
of the fused defect. -/
theorem isVacuumExpansion_iff_isPositiveUnitary (Ω : VacuumFusion O) (D : Defect A B)
    (E : Defect B C) (f g) :
    IsVacuumExpansion O Ω D E f g ↔ IsPositiveUnitary O D E f ∧ IsPositiveUnitary O D E g := by
  have h := Ω.isPositiveUnitary D E
  refine ⟨?_, fun ⟨hf, hg⟩ => ⟨hf.unique h, hg.unique h⟩⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨h, h⟩

/-- **A multiple of an expansion is none** unless the fused vacuum sector is zero. -/
theorem eq_one_of_isVacuumExpansion_smul {Ω : VacuumFusion O} {D : Defect A B} {E : Defect B C}
    (hv : ∃ v : (O.vacuum (O.comp D E)).sector.space, v ≠ 0) {f g z w}
    (h : IsVacuumExpansion O Ω D E f g)
    (h' : IsVacuumExpansion O Ω D E (smulHom z f) (smulHom w g)) : z = 1 ∧ w = 1 := by
  obtain ⟨e, he⟩ := (isVacuumExpansion_iff O).2 D E
  obtain ⟨rfl, rfl⟩ := (he Ω f g).1 h
  obtain ⟨h₁, h₂⟩ := (he Ω _ _).1 h'
  exact ⟨eq_one_of_smulHom_eq e hv h₁, eq_one_of_smulHom_eq e hv h₂⟩

end Expansions

/-- **Every two composable defects have expansions that are natural** in isomorphisms of defects. -/
theorem exists_isVacuumExpansion_natural (O : Operations) :
    ∃ (Ω : VacuumFusion O)
      (f : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
        O.whiskerRightObj (O.vacuumFunctor.obj X) Y e ≅ O.vacuumFunctor.obj (O.compObj X Y e))
      (g : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
        O.whiskerLeftObj X (O.vacuumFunctor.obj Y) e ≅ O.vacuumFunctor.obj (O.compObj X Y e)),
      (∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
        IsVacuumExpansion O Ω D E (f ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom
          (g ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom) ∧
      ∀ {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (a : X ⟶ X')
        (b : Y ⟶ Y') (w : a.tgt ≫ eqToHom e' = eqToHom e ≫ b.src),
        (∀ w', O.whiskerRightMap e e' (O.vacuumFunctor.map a) b w' ≫ (f X' Y' e').hom =
          (f X Y e).hom ≫ O.vacuumFunctor.map (O.compMap e e' a b w)) ∧
        ∀ w', O.whiskerLeftMap e e' a (O.vacuumFunctor.map b) w' ≫ (g X' Y' e').hom =
          (g X Y e).hom ≫ O.vacuumFunctor.map (O.compMap e e' a b w) := by
  obtain ⟨K, rfl, -⟩ := exists_choices O
  obtain ⟨Ω, hΩ⟩ := exists_vacuumFusion K
  exact ⟨Ω, fun X Y => K.expandRight, fun X Y => K.expandLeft,
    fun D E => K.isVacuumExpansion (hΩ D E),
    fun e e' a b w => ⟨K.expandRight_natural e e' a b w, K.expandLeft_natural e e' a b w⟩⟩

end FieldTheoryResults.ConformalNets.CanonicalMapsTests

end
