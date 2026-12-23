import Canon.Bridge.Proofs.InfinityCat.BilinearDomain.Ends
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.CommutativeModules.TransformationsConservative
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.FurtherNotions.ModuleUnit.SectionEquivalences

/-!
# Restriction to generators is conservative on linear and bilinear functors

A morphism of colimit-preserving linear functors out of a module is invertible as soon as its
components at generators of the underlying infinity-category are, and a morphism of bilinear
functors as soon as those at the pairs with a generator in the first variable are.  So restriction
along a map that reaches the generators is conservative.

See more: Lurie, *Higher algebra*, Sections 4.8.4 and 4.7.3.

## Main results

* `InfinityCat.isInvertibleEdge_cocontinuousModuleFunctors_of_generators`
* `InfinityCat.isInvertibleEdge_bilinearFunctors_of_generators`
* `InfinityCat.isConservative_cocontinuousModuleFunctors_restriction`
* `InfinityCat.isConservative_bilinearFunctors_restriction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.MapEdge (isInvertibleTransformation_iff)

namespace InfinityCat

variable {K E B : SSet.{u}} {π : E ⟶ B} {v : K ⟶ B} {P : Set (((ihom K).obj E) _⦋0⦌)}

/-- The transformation of a morphism of sections with a property: over the base, with ends that
have the property. -/
theorem exists_transformation_of_edge
    {x y : ((sections π v ⊓ fullSubcomplex _ P : ((ihom K).obj E).Subcomplex) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) :
    ∃ h : K ⊗ Δ[1] ⟶ E, h ≫ π = fst K Δ[1] ≫ v ∧
      homVertexEquiv K E (ι₀ ≫ h) ∈ P ∧ homVertexEquiv K E (ι₁ ≫ h) ∈ P ∧
        SSet.yonedaEquiv (MonoidalClosed.curry h) = e.edge.1 := by
  let g : Δ[1] ⟶ _ := SSet.yonedaEquiv.symm e.edge
  let Z := (sections π v ⊓ fullSubcomplex _ P : ((ihom K).obj E).Subcomplex)
  let h : K ⊗ Δ[1] ⟶ E := MonoidalClosed.uncurry (g ≫ Z.ι)
  have hend : ∀ i : Fin 2,
      homVertexEquiv K E (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h) ∈ P :=
    fun i => by
      have hz := (vertex_mem_fullSubcomplex_iff _).1
        (g.app _ (stdSimplex.obj₀Equiv.symm i)).2.2
      have he := homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ Z.ι)
        (stdSimplex.obj₀Equiv.symm i)
      rw [Equiv.symm_apply_eq] at he
      exact he ▸ hz
  refine ⟨h, uncurry_sections_comp (g ≫ Subcomplex.homOfLE (inf_le_left : Z ≤ sections π v)),
    hend 0, hend 1, ?_⟩
  rw [show MonoidalClosed.curry h = g ≫ Z.ι from MonoidalClosed.curry_uncurry _,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Components are images of a morphism under evaluation. -/
theorem isInvertibleEdge_component_of_pre {K' : SSet.{u}} [Quasicategory E] (G : K' ⟶ K)
    (h : K ⊗ Δ[1] ⟶ E)
    (hh : IsInvertibleEdge (Edge.mk' (X := (ihom K').obj E)
      (((MonoidalClosed.pre G).app E).app _ (SSet.yonedaEquiv (MonoidalClosed.curry h)))))
    (k : K' _⦋0⦌) : IsInvertibleEdge (MapEdge.component h rfl rfl (G.app _ k)) := by
  refine isInvertibleEdge_of_edge_eq ?_ (hh.map (evalVertex E k))
  refine (congrArg ((evalVertex E k).app _) (SSet.yonedaEquiv_comp _ _).symm).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  rw [MonoidalClosed.curry_pre_app, evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp (MonoidalClosed.curry _), ← lift_whiskerLeft_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, ← Category.assoc,
    lift_whiskerRight, const_comp]
  rfl

variable {V N M T : SSet.{u}} {q : V ⟶ NFin.{u}}
  {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}
  {W : SSet.{u} → Prop}

/-- Keeping the marked point is the identity. -/
theorem NMarked.relabel_some : NMarked.relabel.{u} (some : Unit → Option Unit) = 𝟙 _ := by
  rw [NMarked.relabel, MarkedFin.relabel_some some fun _ => rfl]
  rfl

/-- A module is a quasicategory. -/
theorem IsCommutativeModule.quasicategory_total (hE : IsCommutativeModule q sE rE) :
    Quasicategory E :=
  hE.isIsofibration.1

/-- **Linear functors: invertibility on generators.** -/
theorem isInvertibleEdge_cocontinuousModuleFunctors_of_generators
    (hT : IsCommutativeModule q sT rT) (hE : IsCommutativeModule q sE rE)
    (hW : ∀ L, W L → ∀ n, Small.{w} (L.obj n))
    {S : Set ((fibre sT (NMarked.pt 0) : SSet.{u}) _⦋0⦌)} (hS : GeneratesUnderColimits W S)
    {x y : (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : ∀ h : T ⊗ Δ[1] ⟶ E, SSet.yonedaEquiv (MonoidalClosed.curry h) = e.edge.1 →
      ∀ s ∈ S, IsInvertibleEdge (MapEdge.component h rfl rfl s.1)) :
    IsInvertibleEdge e := by
  have := hE.quasicategory_total
  have := hE.innerFibration_lift
  have := hT.isCoCartesianFibration.1
  have := hE.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨h, hπ, hh₀, hh₁, hcur⟩ := exists_transformation_of_edge (π := lift sE rE) e
  refine isInvertibleEdge_of_isInvertibleTransformation (π := lift sE rE) e ?_ hcur
  change IsCocontinuousModuleFunctor.{w} sT rT sE rE _ at hh₀ hh₁
  rw [Equiv.symm_apply_apply] at hh₀ hh₁
  have hs : h ≫ sE = fst T Δ[1] ≫ sT := by
    simpa using congrArg (· ≫ fst _ _) hπ
  have hr : h ≫ rE = fst T Δ[1] ≫ rT := by
    simpa using congrArg (· ≫ snd _ _) hπ
  refine hE.isInvertibleTransformation_of_underlying some hT.isCoCartesianFibration rT h
    (by rw [NMarked.relabel_some, Category.comp_id]; exact hs) hr hh₀.2.2.1 hh₁.2.2.1 fun m => ?_
  let k : (fibre sT (NMarked.pt 0) : SSet.{u}) ⊗ Δ[1] ⟶ fibre sE (NMarked.pt 0) :=
    Subcomplex.lift ((fibre sT (NMarked.pt 0)).ι ▷ Δ[1] ≫ h) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hs, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hk : k ≫ (fibre sE (NMarked.pt 0)).ι = (fibre sT (NMarked.pt 0)).ι ▷ Δ[1] ≫ h :=
    Subcomplex.lift_ι _ _
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sE (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨-, h₀, -, h₀c⟩ := hh₀
  obtain ⟨-, h₁, -, h₁c⟩ := hh₁
  have hk₀ : ι₀ ≫ k = fibreMap (ι₀ ≫ h) h₀ (NMarked.pt 0) :=
    (cancel_mono (fibre sE (NMarked.pt 0)).ι).1 (by
      rw [Category.assoc, hk, fibreMap, Subcomplex.lift_ι, ι₀_comp_assoc])
  have hk₁ : ι₁ ≫ k = fibreMap (ι₁ ≫ h) h₁ (NMarked.pt 0) :=
    (cancel_mono (fibre sE (NMarked.pt 0)).ι).1 (by
      rw [Category.assoc, hk, fibreMap, Subcomplex.lift_ι, ι₁_comp_assoc])
  have hcomp : ∀ z, (MapEdge.component k rfl rfl z).edge.1 =
      (MapEdge.component h rfl rfl z.1).edge := fun z => by
    have e := SSet.yonedaEquiv_comp (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ k)
      (fibre sE (NMarked.pt 0)).ι
    refine Eq.trans ?_ ((e.symm.trans (congrArg SSet.yonedaEquiv ?_)))
    · rfl
    rw [Category.assoc, hk, ← Category.assoc, lift_whiskerRight, const_comp]
    rfl
  have hki : IsInvertibleTransformation k := by
    refine hS.isInvertibleTransformation k (fun L hL => ?_) (fun L hL => ?_) fun z hz => ?_
    · rw [hk₀]
      exact (preservesSmallColimits_iff _).1 h₀c L (hW L hL)
    · rw [hk₁]
      exact (preservesSmallColimits_iff _).1 h₁c L (hW L hL)
    · obtain ⟨z', hz', hzi⟩ := exists_invertible_fibre_edge (q := sE) (he h hcur z hz)
        (s := NMarked.pt 0) (by
          rw [← hcomp]
          exact (congrArg (fun φ : (fibre sE (NMarked.pt 0) : SSet.{u}) ⟶ _ =>
            φ.app (op ⦋1⦌) (MapEdge.component k rfl rfl z).edge)
              (fibre_ι_comp sE (NMarked.pt 0))).trans
              (const_app_one (A := (fibre sE (NMarked.pt 0) : SSet.{u})) _ _))
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' z') (Subtype.ext (hz'.trans (hcomp z).symm))
        hzi
  refine isInvertibleEdge_of_edge_eq
    (f := (MapEdge.component k rfl rfl m).map (fibre sE (NMarked.pt 0)).ι) (hcomp m) ?_
  exact ((isInvertibleEdge_iff_isIso_class (MapEdge.component k rfl rfl m)).2
    ((isInvertibleTransformation_iff k rfl rfl).1 hki m)).map (fibre sE (NMarked.pt 0)).ι

/-- **Bilinear functors: invertibility on generators of the first variable.** -/
theorem isInvertibleEdge_bilinearFunctors_of_generators
    (hN : IsCommutativeModule q sN rN) (hM : IsCommutativeModule q sM rM)
    (hE : IsCommutativeModule q sE rE)
    (hd : IsCoCartesianFibration (bilinearDomain.toBase sN rN sM rM))
    (hEc : ∀ (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)),
      HasColimitsOfShape L (fibre sE (NMarked.pt 0) : SSet.{u}))
    (hW : ∀ L, W L → ∀ n, Small.{w} (L.obj n))
    {S : Set ((fibre sN (NMarked.pt 0) : SSet.{u}) _⦋0⦌)} (hS : GeneratesUnderColimits W S)
    {x y : (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : ∀ h : modulePairs sN rN sM rM ⊗ Δ[1] ⟶ E,
      SSet.yonedaEquiv (MonoidalClosed.curry h) = e.edge.1 → ∀ s ∈ S,
        ∀ m : (fibre sM (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
          ∃ z : (fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) 0) :
              SSet.{u}) _⦋0⦌,
            (∃ f : Edge ((bilinearDomain.ends sN rN sM rM).app _ z) (s, m), IsInvertibleEdge f) ∧
              IsInvertibleEdge (MapEdge.component h rfl rfl z.1)) :
    IsInvertibleEdge e := by
  have := hE.quasicategory_total
  have := hE.innerFibration_lift
  have := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have := hE.isCoCartesianFibration.1
  have := hd.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  let D := modulePairs sN rN sM rM
  let t : D ⟶ NMarked.{u} (Fin 2) := bilinearDomain.toBase sN rN sM rM
  let ρ := NMarked.relabel.{u} NMarked.keepBoth
  let o := NMarked.pt.{u} (ι := Fin 2) 0
  obtain ⟨h, hπ, hh₀, hh₁, hcur⟩ := exists_transformation_of_edge (π := lift sE rE) e
  refine isInvertibleEdge_of_isInvertibleTransformation (π := lift sE rE) e ?_ hcur
  change modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE _ at hh₀ hh₁
  rw [Equiv.symm_apply_apply] at hh₀ hh₁
  have hs : h ≫ sE = fst D Δ[1] ≫ t ≫ ρ := by
    simpa using congrArg (· ≫ fst _ _) hπ
  have hr : h ≫ rE = fst D Δ[1] ≫ bilinearDomain.toAlgebra sN rN sM rM := by
    simpa using congrArg (· ≫ snd _ _) hπ
  obtain ⟨-, h₀, h₀e, H₀, hH₀, heq₀⟩ := modulePairs.isBilinearFunctor_iff.1 hh₀
  obtain ⟨-, h₁, h₁e, H₁, hH₁, heq₁⟩ := modulePairs.isBilinearFunctor_iff.1 hh₁
  refine hE.isInvertibleTransformation_of_underlying NMarked.keepBoth hd _ h hs hr h₀e h₁e
    fun m => ?_
  let k : (fibre t o : SSet.{u}) ⊗ Δ[1] ⟶ fibre sE (ρ.app _ o) :=
    Subcomplex.lift ((fibre t o).ι ▷ Δ[1] ≫ h) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hs, whiskerRight_fst_assoc, reassoc_of% fibre_ι_comp t o, const_comp,
        comp_const]))
  have hk : k ≫ (fibre sE (ρ.app _ o)).ι = (fibre t o).ι ▷ Δ[1] ≫ h := Subcomplex.lift_ι _ _
  have : Quasicategory (fibre t o : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sE (ρ.app _ o) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sN (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sM (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have hk₀ : ι₀ ≫ k = fibreMapOver ρ (ι₀ ≫ h) h₀ o :=
    (cancel_mono (fibre sE (ρ.app _ o)).ι).1 (by
      rw [Category.assoc, hk, fibreMapOver, Subcomplex.lift_ι, ι₀_comp_assoc])
  have hk₁ : ι₁ ≫ k = fibreMapOver ρ (ι₁ ≫ h) h₁ o :=
    (cancel_mono (fibre sE (ρ.app _ o)).ι).1 (by
      rw [Category.assoc, hk, fibreMapOver, Subcomplex.lift_ι, ι₁_comp_assoc])
  have hcomp : ∀ z, (MapEdge.component k rfl rfl z).edge.1 =
      (MapEdge.component h rfl rfl z.1).edge := fun z => by
    have e := SSet.yonedaEquiv_comp (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ k)
      (fibre sE (ρ.app _ o)).ι
    refine Eq.trans ?_ ((e.symm.trans (congrArg SSet.yonedaEquiv ?_)))
    · rfl
    rw [Category.assoc, hk, ← Category.assoc, lift_whiskerRight, const_comp]
    rfl
  -- read on pairs through an inverse of the pair of the variables
  obtain ⟨-, -, G, hη, hε⟩ := bilinearDomain.isEquivalence_ends hN hM
  have hη' : AreNaturallyEquivalent (bilinearDomain.ends sN rN sM rM ≫ G) (𝟙 _) := hη.symm
  let kG := (G ▷ Δ[1]) ≫ k
  have hsurj : ∀ z : (fibre t o : SSet.{u}) _⦋0⦌, ∃ (b : _) (f : Edge (G.app _ b) z),
      IsInvertibleEdge f := fun z => by
    obtain ⟨W', W₀, W₁, hW'⟩ := hη'
    exact ⟨(bilinearDomain.ends sN rN sM rM).app _ z, MapEdge.component W' W₀ W₁ z,
      (isInvertibleEdge_iff_isIso_class _).2 ((isInvertibleTransformation_iff W' W₀ W₁).1 hW' z)⟩
  have hGr : ∀ {P : (fibre t o : SSet.{u}) ⟶ fibre sE (ρ.app _ o)}
      {H : (fibre sN (NMarked.pt 0) : SSet.{u}) ⊗ (fibre sM (NMarked.pt 0) : SSet.{u}) ⟶
        fibre sE (NMarked.pt 0)}, PreservesColimitsInEachVariable.{w} H →
      AreNaturallyEquivalent P (bilinearDomain.ends sN rN sM rM ≫ H) →
        PreservesColimitsInEachVariable.{w} (G ≫ P) := by
    intro P H hH hPH
    have hGP : AreNaturallyEquivalent (G ≫ P) H :=
      (hPH.comp_left G).trans ((congrArg (AreNaturallyEquivalent _) (Category.id_comp H)).mp
        ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mp (hε.comp_right H)))
    exact ⟨fun b => preservesSmallColimits_of_areNaturallyEquivalent hEc (hH.1 b)
        (hGP.symm.comp_left _),
      fun a => preservesSmallColimits_of_areNaturallyEquivalent hEc (hH.2 a)
        (hGP.symm.comp_left _)⟩
  have hkG : IsInvertibleTransformation kG := by
    refine hS.isInvertibleTransformation_of_each_variable hW kG ?_ ?_ fun a ha b => ?_
    · rw [show ι₀ ≫ kG = G ≫ ι₀ ≫ k from ι₀_comp_assoc _ _, hk₀]
      exact hGr hH₀ heq₀
    · rw [show ι₁ ≫ kG = G ≫ ι₁ ≫ k from ι₁_comp_assoc _ _, hk₁]
      exact hGr hH₁ heq₁
    · obtain ⟨z, ⟨f, hf⟩, hz⟩ := he h hcur a ha b
      obtain ⟨z', hz', hzi⟩ := exists_invertible_fibre_edge (q := sE) hz (s := ρ.app _ o) (by
        rw [← hcomp]
        exact (congrArg (fun φ : (fibre sE (ρ.app _ o) : SSet.{u}) ⟶ _ =>
          φ.app (op ⦋1⦌) (MapEdge.component k rfl rfl z).edge) (fibre_ι_comp sE (ρ.app _ o))).trans
            (const_app_one (A := (fibre sE (ρ.app _ o) : SSet.{u})) _ _))
      have hkz : IsInvertibleEdge (MapEdge.component k rfl rfl z) :=
        isInvertibleEdge_of_edge_eq (f := Edge.mk' z') (Subtype.ext (hz'.trans (hcomp z).symm)) hzi
      obtain ⟨W', W₀, W₁, hW'⟩ := hη
      have hkg := isInvertibleEdge_component_of_edge k (MapEdge.component W' W₀ W₁ z)
        ((isInvertibleEdge_iff_isIso_class _).2
          ((isInvertibleTransformation_iff W' W₀ W₁).1 hW' z)) hkz
      refine isInvertibleEdge_of_edge_eq ?_
        (isInvertibleEdge_component_of_edge k (f.map G) (hf.map G) hkg)
      refine (congrArg SSet.yonedaEquiv ?_).trans rfl
      rw [← Category.assoc, lift_whiskerRight]
      exact congrArg (fun c => lift c (𝟙 _) ≫ k) (const_comp _ _).symm
  have hki := isInvertibleTransformation_of_essSurj G hsurj k hkG
  refine isInvertibleEdge_of_edge_eq
    (f := (MapEdge.component k rfl rfl m).map (fibre sE (ρ.app _ o)).ι) (hcomp m) ?_
  exact ((isInvertibleEdge_iff_isIso_class (MapEdge.component k rfl rfl m)).2
    ((isInvertibleTransformation_iff k rfl rfl).1 hki m)).map (fibre sE (ρ.app _ o)).ι

/-- **Restriction to generators is conservative on linear functors.** -/
theorem isConservative_cocontinuousModuleFunctors_restriction
    (hT : IsCommutativeModule q sT rT) (hE : IsCommutativeModule q sE rE)
    (hW : ∀ L, W L → ∀ n, Small.{w} (L.obj n))
    {S : Set ((fibre sT (NMarked.pt 0) : SSet.{u}) _⦋0⦌)} (hS : GeneratesUnderColimits W S)
    {K' : SSet.{u}} (G : K' ⟶ T) (hG : ∀ s ∈ S, ∃ k, G.app _ k = s.1)
    {Z : ((ihom K').obj E).Subcomplex}
    (R : (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}) ⟶ Z)
    (hR : R ≫ Z.ι =
      (cocontinuousModuleFunctors.{w} sT rT sE rE).ι ≫ (MonoidalClosed.pre G).app E) :
    IsConservative R := fun x y e he => by
  have := hE.quasicategory_total
  refine isInvertibleEdge_cocontinuousModuleFunctors_of_generators hT hE hW hS e
    fun h hcur s hs => ?_
  obtain ⟨k, hk⟩ := hG s hs
  rw [← hk]
  refine isInvertibleEdge_component_of_pre G h (isInvertibleEdge_of_edge_eq ?_ (he.map Z.ι)) k
  rw [hcur]
  exact congrArg (fun φ : (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}) ⟶
    (ihom K').obj E => φ.app (op ⦋1⦌) e.edge) hR

/-- **Restriction to generators of the first variable is conservative on bilinear functors.** -/
theorem isConservative_bilinearFunctors_restriction
    (hN : IsCommutativeModule q sN rN) (hM : IsCommutativeModule q sM rM)
    (hE : IsCommutativeModule q sE rE)
    (hd : IsCoCartesianFibration (bilinearDomain.toBase sN rN sM rM))
    (hEc : ∀ (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)),
      HasColimitsOfShape L (fibre sE (NMarked.pt 0) : SSet.{u}))
    (hW : ∀ L, W L → ∀ n, Small.{w} (L.obj n))
    {S : Set ((fibre sN (NMarked.pt 0) : SSet.{u}) _⦋0⦌)} (hS : GeneratesUnderColimits W S)
    {K' : SSet.{u}} (G : K' ⟶ modulePairs sN rN sM rM)
    (hG : ∀ s ∈ S, ∀ m : (fibre sM (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
      ∃ (k : K' _⦋0⦌) (z : (fibre (bilinearDomain.toBase sN rN sM rM)
          (NMarked.pt.{u} (ι := Fin 2) 0) : SSet.{u}) _⦋0⦌),
        G.app _ k = z.1 ∧
          ∃ f : Edge ((bilinearDomain.ends sN rN sM rM).app _ z) (s, m), IsInvertibleEdge f)
    {Z : ((ihom K').obj E).Subcomplex}
    (R : (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}) ⟶ Z)
    (hR : R ≫ Z.ι = (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι ≫
      (MonoidalClosed.pre G).app E) :
    IsConservative R := fun x y e he => by
  have := hE.quasicategory_total
  refine isInvertibleEdge_bilinearFunctors_of_generators hN hM hE hd hEc hW hS e
    fun h hcur s hs m => ?_
  obtain ⟨k, z, hk, hf⟩ := hG s hs m
  refine ⟨z, hf, ?_⟩
  rw [← hk]
  refine isInvertibleEdge_component_of_pre G h (isInvertibleEdge_of_edge_eq ?_ (he.map Z.ι)) k
  rw [hcur]
  exact congrArg (fun φ : (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}) ⟶
    (ihom K').obj E => φ.app (op ⦋1⦌) e.edge) hR

end InfinityCat
