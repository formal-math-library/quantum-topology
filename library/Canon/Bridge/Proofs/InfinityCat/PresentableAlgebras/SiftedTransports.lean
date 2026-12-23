import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.InfinityCat.UnitAndTensor

/-!
# Sifted colimits in the fibres of a symmetric monoidal infinity-category

If the tensor product of a symmetric monoidal infinity-category preserves colimits of a sifted
shape separately in each variable, then all fibres have these colimits as soon as the underlying
infinity-category does, and every edge of the base has an associated functor which preserves them.

See more: Lurie, *Higher algebra*, Proposition 3.2.3.1, and *Higher topos theory*,
Proposition 5.5.8.6.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.hasColimitsOfShape_fibre`
* `InfinityCat.SymmetricMonoidalInfinityCategory.preservesColimitsOfShape_of_isAssociatedFunctor`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {K : SSet.{u}}

/-- Along a categorical equivalence of quasicategories a diagram has a colimit cylinder when its
image has colimits of that shape. -/
theorem exists_isColimitCylinder_of_isCategoricalEquivalence {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f)
    (hY : HasColimitsOfShape K Y) (d : K ⟶ X) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z := by
  obtain ⟨k', z', e₀, hk'⟩ := hY (d ≫ f)
  obtain ⟨k, z, hk₀, hk₁, L, e, hL, he, hLe⟩ := exists_cylinder_of_homotopy
    hf.hasHomotopyLifts d hk'.1
    (Homotopy.ofCylinder (Homotopy.constant (d ≫ f)).h (Homotopy.constant _).h₀
      ((Homotopy.constant _).h₁.trans e₀.symm))
    fun x => isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (d ≫ f)).track x) rfl
      (Homotopy.isInvertible_constant (d ≫ f) x)
  exact ⟨k, z, hk₀, (isColimitCylinder_comp_iff_of_isCategoricalEquivalence hf hk₁).1
    ((IsColimitCylinder.iff_of_homotopy L hL e he hLe).2
      (isColimitCocone_iff_isColimitCylinder.1 hk'))⟩

/-- A trivial fibration has a section. -/
private theorem exists_section_of_rlp {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) : ∃ s, s ≫ f = 𝟙 Y := by
  have : HasLiftingProperty (initial.to Y) f := hf _ (.infer_property _)
  have sq : CommSq (initial.to X) (initial.to Y) f (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

namespace SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u}) (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (ε : ∀ m, S.diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre C.proj (NFin.pt m) : SSet.{u}))
  (hε : ∀ m, IsCategoricalEquivalence_o (ε m))
  (hnat : ∀ {m k} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (F : (fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj (NFin.pt k)),
    IsAssociatedFunctor C.proj (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
      AreNaturallyEquivalent (S.diagram.map g ≫ ε k) (ε m ≫ F))

open Rectification in
/-- All fibres over the nerve of pointed finite sets have the colimits which the underlying
infinity-category has. -/
theorem hasColimitsOfShape_fibre (hcol : HasColimitsOfShape K (underlying C.proj : SSet.{u}))
    (n : ℕ) : HasColimitsOfShape K (fibre C.proj (NFin.pt n) : SSet.{u}) := by
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have := hc.1
  let S := symmetricMonoidal hq
  have := S.isQuasicategory
  have : ∀ m, Quasicategory (fibre C.proj (NFin.pt m) : SSet.{u}) := fun _ => quasicategory_fibre _ _
  let ε : ∀ m, S.diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre C.proj (NFin.pt m) : SSet.{u}) :=
    fun m => evalFibre C.proj (FinPtd.of.{u} m)
  have hε : ∀ m, IsCategoricalEquivalence_o (ε m) := (comparison_straighten hq).1
  obtain ⟨s, hs⟩ : ∃ s, s ≫ ε n = 𝟙 _ :=
    exists_section_of_rlp (rlp_evalFibre hc (FinPtd.of.{u} n))
  intro d
  obtain ⟨k, z, h₀, hk⟩ := S.exists_isColimitCylinder_of_proj (m := n) (d ≫ s) fun i => by
    obtain ⟨k, z, h₀, hk⟩ := exists_isColimitCylinder_of_isCategoricalEquivalence
      (hε 1) hcol ((d ≫ s) ≫ S.projMap i)
    obtain ⟨H, -, hH⟩ := hk.exists_homotopy
    exact h₀ ▸ ⟨_, hH⟩
  obtain ⟨H, eH, -⟩ := hk.exists_homotopy
  refine ⟨k ≫ ε n, (ε n).app _ z, ?_,
    isColimitCocone_iff_isColimitCylinder.2 ((isColimitCylinder_comp_iff_of_isCategoricalEquivalence
      (hε n) (eH ▸ H.h₁)).2 hk)⟩
  rw [← Category.assoc, h₀, Category.assoc, hs, Category.comp_id]

variable (hK : SSet.IsSifted_o K)
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}
  (hT : C.IsTensorProduct T)
  (h₁ : ∀ y, PreservesColimitsOfShape K (lift (𝟙 _) (SSet.const y) ≫ T))
  (h₂ : ∀ x, PreservesColimitsOfShape K (lift (SSet.const x) (𝟙 _) ≫ T))

include hε hnat hK hT h₁ h₂

/-- A tensor product of a comparable symmetric monoidal quasicategory preserves colimits of a
sifted shape which a tensor product preserves separately in each variable. -/
theorem preservesColimitOf_tensor_of_eachVariable
    (d : K ⟶ S.diagram.obj (Canon.SegalGamma.mk 2)) : PreservesColimitOf S.tensor d := by
  intro kk z hk hη
  have := S.isQuasicategory
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : ∀ m, Quasicategory (fibre C.proj (NFin.pt m) : SSet.{u}) := fun _ => quasicategory_fibre _ _
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  obtain ⟨H, eH, -⟩ := hη.exists_homotopy
  rw [← eH] at hη ⊢
  -- each coordinate of the cylinder is a colimit in the underlying infinity-category
  have comp : ∀ i, IsColimitCylinder (((H.h ≫ ε 2) ≫ G i))
      ((ε 2 ≫ G i).app _ z) := fun i => by
    have h := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
      (by rw [← Category.assoc, H.h₁, SSet.const_comp])).2
        ((S.isColimitCylinder_iff_proj H.h₁).1 hη i)
    rw [Category.assoc] at h ⊢
    obtain ⟨K', hK'⟩ := areNaturallyEquivalent_iff.1 (hnat (Canon.SegalGamma.proj 2 i) (G i) (hG i))
    exact (IsColimitCylinder.comp_iff_of_equivalent H.h₁ (.of_homotopy K' hK')).1 h
  have key : IsColimitCylinder (lift ((H.h ≫ ε 2) ≫ G 0) ((H.h ≫ ε 2) ≫ G 1) ≫ T)
      (T.app _ ((ε 2 ≫ G 0).app _ z, (ε 2 ≫ G 1).app _ z)) := by
    obtain ⟨H₀, e₀, -⟩ := (comp 0).exists_homotopy
    obtain ⟨H₁, e₁, -⟩ := (comp 1).exists_homotopy
    refine hK.isColimitCylinder_lift T (e₀ ▸ H₀.h₁) (e₁ ▸ H₁.h₁) ?_ fun a => ?_
    · have h := isColimitCocone_iff_isColimitCylinder.1
        (h₁ ((ε 2 ≫ G 1).app _ z) _ _ (isColimitCocone_iff_isColimitCylinder.2 (comp 0)))
      have hz : (lift (𝟙 _) (SSet.const ((ε 2 ≫ G 1).app _ z)) :
          (underlying C.proj : SSet.{u}) ⟶ _ ⊗ (underlying C.proj : SSet.{u})).app _
            ((ε 2 ≫ G 0).app _ z) = ((ε 2 ≫ G 0).app _ z, (ε 2 ≫ G 1).app _ z) :=
        Prod.ext rfl (by exact app_vertex_const ((ε 2 ≫ G 1).app _ z) ((ε 2 ≫ G 0).app _ z))
      rw [← hz]
      exact h
    · have h := isColimitCocone_iff_isColimitCylinder.1
        (h₂ ((ι₀ ≫ (H.h ≫ ε 2) ≫ G 0).app _ a) _ _
          (isColimitCocone_iff_isColimitCylinder.2 (comp 1)))
      have hz : ∀ x y, (lift (SSet.const x) (𝟙 _) : (underlying C.proj : SSet.{u}) ⟶
          (underlying C.proj : SSet.{u}) ⊗ _).app _ y = (x, y) :=
        fun x y => Prod.ext (by exact app_vertex_const x y) rfl
      rw [← hz]
      exact h
  obtain ⟨K₁, hK₁⟩ := areNaturallyEquivalent_iff.1 (hnat ⟨fun _ => some 0⟩ F hF)
  obtain ⟨K₂, hK₂⟩ := areNaturallyEquivalent_iff.1 hFG
  have e : AreEquivalentMaps (S.tensor ≫ ε 1) (ε 2 ≫ lift (G 0) (G 1) ≫ T) :=
    (AreEquivalentMaps.of_homotopy K₁ hK₁).trans
      ((AreEquivalentMaps.of_homotopy K₂ hK₂).precomp (ε 2))
  refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
    (by rw [← Category.assoc, H.h₁, SSet.const_comp])).1 ?_
  rw [Category.assoc]
  refine (IsColimitCylinder.comp_iff_of_equivalent H.h₁ e).2 ?_
  rw [← Category.assoc, ← Category.assoc, comp_lift]
  exact key

omit hε hnat in
open Rectification in
/-- **Functors associated to the edges preserve sifted colimits** which the tensor product
preserves separately in each variable. -/
theorem preservesColimitsOfShape_of_isAssociatedFunctor {s t : NFin.{u} _⦋0⦌} (f : Edge s t)
    {F : (fibre C.proj s : SSet.{u}) ⟶ fibre C.proj t} (hF : IsAssociatedFunctor C.proj f F) :
    PreservesColimitsOfShape K F := by
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have := hc.1
  obtain ⟨m, rfl⟩ : ∃ m, s = NFin.pt m :=
    ⟨(nerveEquiv s).down, (nerveEquiv.symm_apply_apply s).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n, t = NFin.pt n :=
    ⟨(nerveEquiv t).down, (nerveEquiv.symm_apply_apply t).symm⟩
  obtain ⟨g, rfl⟩ : ∃ g : FinPtd.of.{u} m ⟶ FinPtd.of n, f = nerve.edgeMk g :=
    ⟨nerve.homEquiv f, (nerve.homEquiv.symm_apply_apply f).symm⟩
  let S := symmetricMonoidal hq
  have := S.isQuasicategory
  have : ∀ m, Quasicategory (fibre C.proj (NFin.pt m) : SSet.{u}) := fun _ => quasicategory_fibre _ _
  let ε : ∀ m, S.diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre C.proj (NFin.pt m) : SSet.{u}) :=
    fun m => evalFibre C.proj (FinPtd.of.{u} m)
  have hε : ∀ m, IsCategoricalEquivalence_o (ε m) := (comparison_straighten hq).1
  have hnat : ∀ {m k} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
      (F : (fibre C.proj (NFin.pt m) : SSet.{u}) ⟶ fibre C.proj (NFin.pt k)),
      IsAssociatedFunctor C.proj (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
        AreNaturallyEquivalent (S.diagram.map g ≫ ε k) (ε m ≫ F) := (comparison_straighten hq).2
  obtain ⟨s, hs⟩ : ∃ s, s ≫ ε m = 𝟙 _ :=
    exists_section_of_rlp (rlp_evalFibre hc (FinPtd.of.{u} m))
  intro k z hk
  have hz : ι₁ ≫ k ≫ s = SSet.const (s.app _ z) := by
    rw [← Category.assoc, hk.1, SSet.const_comp]
  have hsz : (ε m).app _ (s.app _ z) = z := by
    rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, hs]
    rfl
  have hlift : IsColimitCylinder (k ≫ s) (s.app _ z) := by
    refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε m) hz).1 ?_
    rw [Category.assoc, hs, Category.comp_id, hsz]
    exact isColimitCocone_iff_isColimitCylinder.1 hk
  let g' : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk n := ⟨g⟩
  have hmap := S.preservesColimitOf_map_of_tensor hK.1 (fun _ => hK.isColimitCylinder_const)
    (C.preservesColimitOf_tensor_of_eachVariable S ε hε hnat hK hT h₁ h₂) g'
    (ι₀ ≫ k ≫ s) (k ≫ s) _ rfl hlift
  obtain ⟨H, eH, -⟩ := hmap.exists_homotopy
  have hmapε := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε n)
    (eH ▸ H.h₁)).2 hmap
  rw [Category.assoc] at hmapε
  obtain ⟨K', hK'⟩ := areNaturallyEquivalent_iff.1 (hnat g' F hF)
  have h := (IsColimitCylinder.comp_iff_of_equivalent hz (.of_homotopy K' hK')).1 hmapε
  rw [Category.assoc, reassoc_of% hs, NatTrans.comp_app, CategoryTheory.comp_apply, hsz] at h
  exact isColimitCocone_iff_isColimitCylinder.2 h

end SymmetricMonoidalInfinityCategory

end InfinityCat
