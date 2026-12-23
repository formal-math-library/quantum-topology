import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SectionHom
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedSquares
import Canon.Lemmas.InfinityCat.CompactObjects.HomSmall
import Canon.Lemmas.InfinityCat.CompactRetract

/-!
# Base change of maps out of supported modules

In a fibrewise Ind-completion of the supported coherent modules, let an arrow of the diagram have
a flat map of algebras over which base change preserves support.  Along arrows out of objects
isomorphic to values of supported modules the actions of degree zero homology correspond, and the
maps completing the squares with any cocartesian arrow exhibit the maps at the target as the base
change of those at the source.  For two coCartesian sections this is base change of the maps
between their values.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, section 7.2.

## Main results

* `DerivedGeometry.Prestack.map_conjScalars_comp`: the actions correspond.
* `DerivedGeometry.Prestack.isSemilinearBaseChange_squareHom`: base change by squares.
* `DerivedGeometry.Prestack.isSemilinearBaseChange_sectionHom`: base change between sections.
* `DerivedGeometry.Prestack.small_hom_of_iso_pairValue`: the maps form small sets.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

namespace DerivedGeometry

namespace SemifreeModule

open DGModule (homClass homId)

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- Base change takes the class of the identity to that of the identity. -/
theorem baseChangeHomHomology_homId (f : A ⟶ B) (P : SemifreeModule A.obj) :
    baseChangeHomHomology f P P 0 (homId P.toDGModule) =
      homId (P.baseChange f.hom).toDGModule := by
  have h₀ : ∀ {R : CommDGAlgCat.{u} k} (Q : SemifreeModule R.obj),
      AddMonoidHom.id Q.toDGModule.carrier ∈
        DGModule.gradedHom Q.toDGModule Q.toDGModule 0 := fun Q =>
    ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩
  exact congrArg homClass (Subtype.ext (hom_ext_gen (φ := f.hom) (homBaseChange_mem (h₀ P))
    (h₀ _) fun i => homBaseChange_toBaseChange (h₀ P) _))

end SemifreeModule

namespace Prestack

open DGModule (homId homHomology)

variable {k : Type u} [CommRing k] {Y : Prestack k} [Algebra ℚ k] {D : Type (u + 1)}
  [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})} {N : SupportCondition Y}
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} [InnerFibration q]
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z} (hi : i ≫ q = supportedModulesProj Y N)
  (hcc : ∀ e, IsCoCartesianEdge (supportedModulesProj Y N) e → IsCoCartesianEdge q (i.app _ e))
  (hind : ∀ s, IsIndCompletion.{u} (fibreMap i hi s))
  [∀ d : D, Preadditive ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory]
  {d d' : D} (l : d ⟶ d') (φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1)
  (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge))
  {M M₁ : SemifreeModule (levelAlgebra j d).1.obj} {M' : SemifreeModule (levelAlgebra j d').1.obj}
  (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩)
  (hM₁ : IsSupportedPair j N d ⟨levelAlgebra j d, M₁⟩)
  (hM' : IsSupportedPair j N d' ⟨levelAlgebra j d', M'⟩)
  (hB : IsSupportedPair j N d' ⟨levelAlgebra j d', M.baseChange φ.hom⟩)
  (hB₁ : IsSupportedPair j N d' ⟨levelAlgebra j d', M₁.baseChange φ.hom⟩)

omit [∀ d : D, Preadditive ((truncation 2).obj
  (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory] in
include hcc in
/-- The arrow to the base change is strongly cocartesian. -/
theorem isStronglyCocartesian_pairArrow :
    (indexFunctor (pullback.snd q j)).IsStronglyCocartesian l
      (pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ) :=
  isStronglyCocartesian_edgeArrow _ _
    (hcc _ (isCoCartesianEdge_pairEdge_toBaseChange φ hM hB l hφ))

omit [InnerFibration q] in
/-- Along the arrow to the base change scalars go to their images. -/
theorem map_pairScalars_comp_pairArrow
    (r : CommDGAlgCat.zeroHomology (levelAlgebra j d).1) :
    (mapHo (fibreTo q j d)).map (pairScalars hi hM hind r) ≫
        pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ =
      pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ ≫
        (mapHo (fibreTo q j d')).map
          (pairScalars hi hB hind ((CommDGAlgCat.zeroHomologyMap φ).toRingHom r)) :=
  (map_pairMap_comp_baseChangeArrow (hi := hi) (hM := hM) (hM₁ := hM) (l := l) (φ := φ) (hφ := hφ)
    (hB := hB) (hB₁ := hB) (r • homId M.toDGModule)).trans
    (congrArg (fun y => pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ ≫
        (mapHo (fibreTo q j d')).map (pairMap hi hB hB y))
      ((map_smulₛₗ _ r _).trans
        (congrArg _ (SemifreeModule.baseChangeHomHomology_homId φ M))))

variable {x : ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory}
  {x' : ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d')) : SSet.{u + 1})).HomotopyCategory}
  (c : x ≅ pairValue hi hM) (c' : x' ≅ pairValue hi hM')
  (e : (mapHo (fibreTo q j d)).obj x ⟶ (mapHo (fibreTo q j d')).obj x')
  [(indexFunctor (pullback.snd q j)).IsHomLift l e]

include hcc hB hφ in
/-- **Along an arrow between objects isomorphic to values the actions correspond.** -/
theorem map_conjScalars_comp (r : CommDGAlgCat.zeroHomology (levelAlgebra j d).1) :
    (mapHo (fibreTo q j d)).map (c.conjScalars (pairScalars hi hM hind) r) ≫ e =
      e ≫ (mapHo (fibreTo q j d')).map (c'.conjScalars (pairScalars hi hM' hind)
        ((CommDGAlgCat.zeroHomologyMap φ).toRingHom r)) := by
  have := isStronglyCocartesian_pairArrow hi hcc l φ hφ hM hB
  exact (isFibreModel_fibreTo q j d).map_conjScalars_comp_of_comm (isFibreModel_fibreTo q j d')
    (pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ) l
    (CommDGAlgCat.zeroHomologyMap φ).toRingHom (pairScalars hi hM hind) (pairScalars hi hB hind)
    (map_pairScalars_comp_pairArrow hi hind l φ hφ hM hB) (pairScalars hi hM' hind) c c' e
    (pairScalars_comm hi hB hM' hind) r

variable (hflat : CommDGAlgCat.IsFlatMap φ)
  [IsNoetherianRing (CommDGAlgCat.zeroHomology (levelAlgebra j d).1)]
  (hfin : ∀ m : ℤ, (DGModule.self (levelAlgebra j d).1.obj).HasFiniteHomology m)

include hflat hfin in
/-- **Base change between values of supported modules.** -/
theorem isSemilinearBaseChange_squareHom_pairArrow
    [(indexFunctor (pullback.snd q j)).IsStronglyCocartesian l
      (pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ)]
    [(indexFunctor (pullback.snd q j)).IsHomLift l
      (pairArrow hi hM₁ hB₁ l (SemifreePair.toBaseChange φ M₁) hφ)] (hadd) :
    letI := homModule (pairScalars hi hM hind) (pairValue hi hM₁)
    letI := homModule (pairScalars hi hB hind) (pairValue hi hB₁)
    ((isFibreModel_fibreTo q j d).squareHom (isFibreModel_fibreTo q j d')
      (pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ)
      (pairArrow hi hM₁ hB₁ l (SemifreePair.toBaseChange φ M₁) hφ) l
      (CommDGAlgCat.zeroHomologyMap φ).toRingHom (pairScalars hi hM hind)
      (pairScalars hi hB hind) (map_pairScalars_comp_pairArrow hi hind l φ hφ hM hB)
      hadd).IsSemilinearBaseChange := by
  let := homModule (pairScalars hi hM hind) (pairValue hi hM₁)
  let := homModule (pairScalars hi hB hind) (pairValue hi hB₁)
  obtain ⟨hMc, -⟩ := (isSupportedPair_iff M).1 hM
  obtain ⟨hM₁c, -⟩ := (isSupportedPair_iff M₁).1 hM₁
  obtain ⟨a, b, hab⟩ := hMc.1
  obtain ⟨a₁, b₁, hab₁⟩ := hM₁c.1
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (levelAlgebra j d).2
  obtain ⟨G'⟩ := FreeGenerators.nonempty_of_isSemifree (levelAlgebra j d').2
  have h := SemifreeModule.isSemilinearBaseChange_homHomology_of_coherent (Q := M₁) (P := M) hflat
    (fun e he => bot_unique fun x hx => (G.eq_zero_of_neg he hx :))
    (fun e he => bot_unique fun x hx => (G'.eq_zero_of_neg he hx :))
    (fun m hm => hab₁ m (.inr hm)) hfin (fun m hm => hab m (.inl hm)) hMc.2 0
  exact h.of_equiv _ (RingHom.id _) (RingHom.id _)
    (pairMapEquiv hi hM hM₁ hind).toAddMonoidHom (pairMapEquiv hi hB hB₁ hind).toAddMonoidHom
    Function.surjective_id (pairMapEquiv hi hM hM₁ hind).surjective
    (pairMapEquiv hi hB hB₁ hind).bijective (fun _ => rfl)
    (fun r y => pairMap_smul hi hM hM₁ hind r y) (fun r y => pairMap_smul hi hB hB₁ hind r y)
    fun y => ((isFibreModel_fibreTo q j d).squareMap_eq_of_square (isFibreModel_fibreTo q j d')
      (pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ)
      (pairArrow hi hM₁ hB₁ l (SemifreePair.toBaseChange φ M₁) hφ) l
      (map_pairMap_comp_baseChangeArrow (hi := hi) (hM := hM) (hM₁ := hM₁) (l := l) (φ := φ)
        (hφ := hφ) (hB := hB) (hB₁ := hB₁) y)).symm

omit [InnerFibration q]
  [IsNoetherianRing (CommDGAlgCat.zeroHomology (levelAlgebra j d).1)]
  [∀ d : D, Preadditive ((truncation 2).obj
  (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory] in
/-- The objects of the image in a fibre are the values of supported modules. -/
theorem exists_toFibre_eq
    (b : (fibre (supportedModulesProj Y N) (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (P : SemifreeModule (levelAlgebra j d).1.obj)
      (hP : IsSupportedPair j N d ⟨levelAlgebra j d, P⟩),
      (fibreMap i hi _).app _ b = (toFibre d hi).app _ (levelVertex hP) := by
  have := isIso_supportedFibreMap Y N (j.app _ (nerveEquiv.symm d))
  obtain ⟨v, rfl⟩ : ∃ v, (supportedFibreMap Y N _).app (op ⦋0⦌) v = b :=
    ⟨(inv (supportedFibreMap Y N (j.app _ (nerveEquiv.symm d)))).app _ b,
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id
        (supportedFibreMap Y N (j.app _ (nerveEquiv.symm d)))) (op ⦋0⦌)) b⟩
  obtain ⟨P, hP⟩ := exists_eq_moduleObject v.1
  have h : moduleObject (levelAlgebra j d) P ∈
      supportedModuleObjects Y N (j.app _ (nerveEquiv.symm d)) :=
    hP ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 v.2
  have hP' : IsSupportedPair j N d ⟨levelAlgebra j d, P⟩ := by
    have h' := (isCoherentWithSupport_moduleObject_iff P).1 h
    exact (isSupportedPair_iff P).2 ⟨h'.1, h'.2⟩
  obtain rfl : v = levelVertex hP' := Subtype.ext hP
  exact ⟨P, _, rfl⟩

variable (hpush : ∀ {P : SemifreeModule (levelAlgebra j d).1.obj},
    IsSupportedPair j N d ⟨levelAlgebra j d, P⟩ →
      IsSupportedPair j N d' ⟨levelAlgebra j d', P.baseChange φ.hom⟩)
  (hT : ∃ T, IsAssociatedFunctor q ((nerve.edgeMk l).map j) T ∧ (mapHo T).Additive)
  (hpres : ∀ T, IsAssociatedFunctor q ((nerve.edgeMk l).map j) T →
    PreservesFilteredColimits.{u} T)
  [(indexFunctor (pullback.snd q j)).IsStronglyCocartesian l e]
  {F : ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory}
  {F' : ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d')) : SSet.{u + 1})).HomotopyCategory}
  (e' : (mapHo (fibreTo q j d)).obj F ⟶ (mapHo (fibreTo q j d')).obj F')
  [(indexFunctor (pullback.snd q j)).IsStronglyCocartesian l e']

include hflat hfin hT hpres in
/-- **Base change of maps out of supported modules.** -/
theorem isSemilinearBaseChange_squareHom (hadd) :
    letI := homModule (c.conjScalars (pairScalars hi hM hind)) F
    letI := homModule (c'.conjScalars (pairScalars hi hM' hind)) F'
    ((isFibreModel_fibreTo q j d).squareHom (isFibreModel_fibreTo q j d') e e' l
      (CommDGAlgCat.zeroHomologyMap φ).toRingHom (c.conjScalars (pairScalars hi hM hind))
      (c'.conjScalars (pairScalars hi hM' hind))
      (map_conjScalars_comp hi hcc hind l φ hφ hM hM' (hpush hM) c c' e)
      hadd).IsSemilinearBaseChange := by
  obtain ⟨T, hTa, hTadd⟩ := hT
  obtain ⟨τ, hτc, hτ⟩ := exists_transportArrows l hTa
  have hι := isFibreModel_fibreTo q j d
  have hκ := isFibreModel_fibreTo q j d'
  let hB := hpush hM
  have := isStronglyCocartesian_pairArrow hi hcc l φ hφ hM hB
  let eM := pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ
  obtain ⟨c₀, hc₀⟩ := hκ.exists_comparison eM l τ
  obtain ⟨c₁, hc₁⟩ := hκ.exists_comparison e l τ
  obtain ⟨d₀, hd₀⟩ := hκ.exists_comparison e' l τ
  have hscal := map_pairScalars_comp_pairArrow hi hind l φ hφ hM hB
  have hcompact : ∀ {e₀ : D} {P : SemifreeModule (levelAlgebra j e₀).1.obj}
      (hP : IsSupportedPair j N e₀ ⟨levelAlgebra j e₀, P⟩),
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 ((toFibre e₀ hi).app _ (levelVertex hP)) :=
    fun {e₀ _} hP => by
      obtain ⟨-, -, -, -, h, -⟩ := hind (j.app _ (nerveEquiv.symm e₀))
      exact h _
  obtain ⟨-, hqc, -⟩ := hind (j.app _ (nerveEquiv.symm d'))
  obtain ⟨Fv, rfl⟩ := HomotopyCategory.mk_surjective F
  have hmap := hκ.map_eq_conjScalars eM l (CommDGAlgCat.zeroHomologyMap φ).toRingHom
    (pairScalars hi hM hind) (pairScalars hi hB hind) hscal τ hτ c₀ hc₀
  have hF : IsHomBaseChange (mapHo T) (CommDGAlgCat.zeroHomologyMap φ).toRingHom
      (pairScalars hi hM hind) (c₀.conjScalars (pairScalars hi hB hind)) hmap
      (HomotopyCategory.mk Fv) := by
    refine isHomBaseChange_of_isIndCompletion (hind _) (hpres T hTa) (hcompact hM)
      (isCardinalCompact_of_retract ⟨c₀.hom, c₀.inv, c₀.hom_inv_id⟩ (hcompact hB))
      (fun b => ?_) Fv
    obtain ⟨P, hP, hb⟩ := exists_toFibre_eq hi b
    refine (congrArg (fun v => IsHomBaseChange (mapHo T)
      (CommDGAlgCat.zeroHomologyMap φ).toRingHom (pairScalars hi hM hind)
      (c₀.conjScalars (pairScalars hi hB hind)) hmap (HomotopyCategory.mk v)) hb).mpr ?_
    let hP' := hpush hP
    have := isStronglyCocartesian_pairArrow hi hcc l φ hφ hP hP'
    let eP := pairArrow hi hP hP' l (SemifreePair.toBaseChange φ P) hφ
    obtain ⟨d₁, hd₁⟩ := hκ.exists_comparison eP l τ
    exact (hι.isHomBaseChange_iff_squareHom hκ eM eP l
      (CommDGAlgCat.zeroHomologyMap φ).toRingHom (pairScalars hi hM hind)
      (pairScalars hi hB hind) hscal (hι.squareMap_add hκ eM eP l τ hτ) τ hτ c₀ hc₀ d₁ hd₁).2
      (isSemilinearBaseChange_squareHom_pairArrow hi hind l φ hφ hM hP hB hP' hflat hfin _)
  obtain ⟨s, hs⟩ := hκ.exists_iso_square eM l τ hτ c₀ hc₀ e c
  exact hι.isSemilinearBaseChange_squareHom_congr hκ eM e' l
    (CommDGAlgCat.zeroHomologyMap φ).toRingHom (pairScalars hi hM hind) (pairScalars hi hB hind)
    hscal (hι.squareMap_add hκ eM e' l τ hτ) e e' c (Iso.refl _) s (Iso.refl _) hs
    ((congrArg (· ≫ e') ((mapHo (fibreTo q j d)).map_id _)).trans ((Category.id_comp e').trans
      ((Category.comp_id e').symm.trans
        (congrArg (e' ≫ ·) ((mapHo (fibreTo q j d')).map_id _).symm))))
    _ _ (fun r => c.conjScalars_comp_hom _ r)
    (fun r => c'.conjScalars_comp_of_comm (pairScalars_comm hi hM' hB hind r) s.hom) _ hadd
    ((hι.isHomBaseChange_iff_squareHom hκ eM e' l (CommDGAlgCat.zeroHomologyMap φ).toRingHom
      (pairScalars hi hM hind) (pairScalars hi hB hind) hscal
      (hι.squareMap_add hκ eM e' l τ hτ) τ hτ c₀ hc₀ d₀ hd₀).1 hF)

variable {σx σF : nerve D ⟶ Z} (hσx : σx ≫ q = j) (hσF : σF ≫ q = j)
  (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  (hFc : IsCoCartesianEdge q (σF.app _ (nerve.edgeMk l).edge))
  (cx : nerveSectionObj σx hσx d ≅ pairValue hi hM)
  (cx' : nerveSectionObj σx hσx d' ≅ pairValue hi hM')
  {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] (ψ : A₀ →+* B₀)
  (ρ : A₀ ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j d).1)
  (ρ' : B₀ ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j d').1)
  (hψ : ∀ r, ρ' (ψ r) = (CommDGAlgCat.zeroHomologyMap φ).toRingHom (ρ r))

omit [IsNoetherianRing (CommDGAlgCat.zeroHomology (levelAlgebra j d).1)] in
include hcc hφ hB hψ in
/-- **The actions on the values of a section correspond.** -/
theorem map_conjScalars_comp_nerveSectionArrow (r : A₀) :
    (mapHo (fibreTo q j d)).map ((cx.conjScalars (pairScalars hi hM hind)).comp ρ.toRingHom r) ≫
        nerveSectionArrow σx hσx l =
      nerveSectionArrow σx hσx l ≫ (mapHo (fibreTo q j d')).map
        ((cx'.conjScalars (pairScalars hi hM' hind)).comp ρ'.toRingHom (ψ r)) := by
  have := isHomLift_nerveSectionArrow σx hσx l
  exact (map_conjScalars_comp hi hcc hind l φ hφ hM hM' hB cx cx'
    (nerveSectionArrow σx hσx l) (ρ r)).trans
    (congrArg (fun t => nerveSectionArrow σx hσx l ≫ (mapHo (fibreTo q j d')).map
      (cx'.conjScalars (pairScalars hi hM' hind) t)) (hψ r).symm)

include hflat hfin hFc hpres hψ in
/-- **Base change between two sections**, the first with supported values at the two objects. -/
theorem isSemilinearBaseChange_sectionHom :
    letI := homModule ((cx.conjScalars (pairScalars hi hM hind)).comp ρ.toRingHom)
      (nerveSectionObj σF hσF d)
    letI := homModule ((cx'.conjScalars (pairScalars hi hM' hind)).comp ρ'.toRingHom)
      (nerveSectionObj σF hσF d')
    (SupportConditions.sectionHom hσx hσF hxc l hT ψ
      ((cx.conjScalars (pairScalars hi hM hind)).comp ρ.toRingHom)
      ((cx'.conjScalars (pairScalars hi hM' hind)).comp ρ'.toRingHom)
      (map_conjScalars_comp_nerveSectionArrow hi hcc hind l φ hφ hM hM' (hpush hM) hσx cx cx'
        ψ ρ ρ' hψ)).IsSemilinearBaseChange := by
  have := isStronglyCocartesian_nerveSectionArrow σx hσx l (hxc l)
  have := isStronglyCocartesian_nerveSectionArrow σF hσF l hFc
  let := homModule (cx.conjScalars (pairScalars hi hM hind)) (nerveSectionObj σF hσF d)
  let := homModule (cx'.conjScalars (pairScalars hi hM' hind)) (nerveSectionObj σF hσF d')
  let i₁ := homModule ((cx.conjScalars (pairScalars hi hM hind)).comp ρ.toRingHom)
    (nerveSectionObj σF hσF d)
  let i₂ := homModule ((cx'.conjScalars (pairScalars hi hM' hind)).comp ρ'.toRingHom)
    (nerveSectionObj σF hσF d')
  refine (isSemilinearBaseChange_squareHom hi hcc hind l φ hφ hM hM' cx cx'
    (nerveSectionArrow σx hσx l) hflat hfin hpush hT hpres (nerveSectionArrow σF hσF l)
    (SupportConditions.sectionMap_add hσx hσF hxc l hT)).of_equiv _ ρ.symm.toRingHom
    ρ'.symm.toRingHom (AddMonoidHom.id _) (AddMonoidHom.id _) ρ'.symm.surjective
    Function.surjective_id Function.bijective_id (fun r => ?_) (fun r g => ?_) (fun r g => ?_)
    fun g => rfl
  · exact ρ'.injective ((ρ'.apply_symm_apply _).trans
      ((congrArg _ (ρ.apply_symm_apply r)).symm.trans
      (hψ (ρ.symm r)).symm))
  · exact congrArg (fun t => cx.conjScalars (pairScalars hi hM hind) t ≫ g)
      (ρ.apply_symm_apply r).symm
  · exact congrArg (fun t => cx'.conjScalars (pairScalars hi hM' hind) t ≫ g)
      (ρ'.apply_symm_apply r).symm

omit [InnerFibration q] [IsNoetherianRing (CommDGAlgCat.zeroHomology (levelAlgebra j d).1)] in
include hind c in
/-- **Maps out of objects isomorphic to values of supported modules form small sets.** -/
theorem small_hom_of_iso_pairValue (W : ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory) :
    Small.{u} (x ⟶ W) := by
  obtain ⟨Wv, rfl⟩ := HomotopyCategory.mk_surjective W
  have h : Small.{u} (pairValue hi hM ⟶ HomotopyCategory.mk Wv) := by
    refine small_hom_of_isIndCompletion (hind _) ?_ (fun b => ?_) Wv
    · obtain ⟨-, -, -, -, h, -⟩ := hind (j.app _ (nerveEquiv.symm d))
      exact h _
    · obtain ⟨P, hP, hb⟩ := exists_toFibre_eq hi b
      exact (congrArg (fun v => Small.{u} (pairValue hi hM ⟶ HomotopyCategory.mk v)) hb).mpr
        (small_map (pairMapEquiv hi hM hP hind).toEquiv.symm)
  exact small_map (c.homFromEquiv)

end Prestack

end DerivedGeometry
