import Canon.Lemmas.EtaleDuality.BidualitySmooth
import Canon.Lemmas.EtaleDuality.DualShriek
import Canon.Lemmas.EtaleDuality.EtaleBaseChange
import Canon.Lemmas.EtaleDuality.LocalVanishing
import Canon.Lemmas.EtaleDuality.Orthogonal
import Canon.Lemmas.EtaleDuality.ShriekBaseChange

/-!
# Maps from direct images to constant sheaves

Let `j : U ⟶ X` be an open immersion to a smooth scheme over an algebraically closed field, and `K`
a constructible complex of étale sheaves on `U`. By biduality the dual of the direct image of `K` is
an extension by zero. So the morphisms from the direct image to the shifts of the constant sheaf
vanish near all points outside `U`.

## Main results

* `EtaleDuality.exists_dual_push_iso`: duals of direct images are extensions by zero.
* `EtaleDuality.leftOrthogonal_push`: morphisms to constant sheaves vanish near the points outside
  `U`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite DerivedCategory

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- Let `R` be a functor that is compatible with dualities. A morphism `g` to a reflexive object is
taken to zero if its dual is. -/
theorem map_eq_zero_of_dual {𝒯 𝒯' : Type*} [Category* 𝒯] [Category* 𝒯'] [HasZeroMorphisms 𝒯']
    {D : 𝒯ᵒᵖ ⥤ 𝒯} {D' : 𝒯'ᵒᵖ ⥤ 𝒯'} [D'.PreservesZeroMorphisms] {R : 𝒯 ⥤ 𝒯'}
    (e : D ⋙ R ≅ R.op ⋙ D') (η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D) {A B : 𝒯} (g : A ⟶ B) [IsIso (η.app B)]
    (h : R.map (D.map g.op) = 0) : R.map g = 0 := by
  have h₁ : R.map (D.map (D.map g.op).op) = 0 := by
    refine zero_of_comp_mono (e.hom.app _) ((e.hom.naturality (D.map g.op).op).trans ?_)
    rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, h, op_zero, D'.map_zero, comp_zero]
  refine zero_of_comp_mono (R.map (η.app B)) ?_
  rw [← R.map_comp]
  exact (congrArg R.map (η.naturality g)).trans (by
    rw [R.map_comp]
    exact (congrArg _ h₁).trans comp_zero)

/-- The extension by zero vanishes on a scheme that does not meet the image. -/
theorem EtaleSheaf.isZero_pull_shriek {κ : Type u} [CommRing κ] {X U Z : Scheme.{u}} {j : U ⟶ X}
    [Etale j] {i : Z ⟶ X} (h : Disjoint (Set.range i) (Set.range j)) (F : EtaleSheaf κ U) :
    IsZero ((pull κ i).obj ((shriek κ j).obj F)) := by
  refine ((shriek κ (pullback.fst i j)).map_isZero ?_).of_iso
    ((shriekPullIso (IsPullback.of_hasPullback i j)).app F)
  have hp (x : ↥(pullback i j)) : False := h.ne_of_mem ⟨pullback.fst i j x, rfl⟩
    ⟨pullback.snd i j x, rfl⟩ congr(($(pullback.condition (f := i) (g := j))) x)
  exact (jointlyReflectIsomorphisms_pull κ (Y := fun e : Empty ↦ e.elim) (fun e ↦ e.elim)
    fun x ↦ (hp x).elim).isZero_iff.2 fun e ↦ e.elim

attribute [local instance 2000] CommRing.toRing

section

variable {κ : Type u} [Field κ] {X : Scheme.{u}}

/-- A morphism to a reflexive complex is zero on an étale scheme if its dual is. -/
theorem pull_map_eq_zero_of_dual {U : Scheme.{u}} (u : U ⟶ X) [Etale u]
    {A B : DerivedCategory (EtaleSheaf κ X)} (g : A ⟶ B) [IsIso ((toBidual κ X).app B)]
    (h : (EtaleSheaf.pull κ u).mapDerivedCategory.map ((dual κ X).map g.op) = 0) :
    (EtaleSheaf.pull κ u).mapDerivedCategory.map g = 0 :=
  map_eq_zero_of_dual (pullDualIso u) (toBidual κ X) g h

/-- The dual of the constant sheaf in degree `n` is the constant sheaf in degree `-n`. -/
theorem nonempty_single_iso_dual (n : ℤ) :
    Nonempty ((singleFunctor _ (-n)).obj (unitConstant κ X) ≅
      (dual κ X).obj (op (Plus.ι.obj ((Plus.singleFunctor _ n).obj (unitConstant κ X))))) := by
  obtain ⟨e₁⟩ := (dual κ X).nonempty_obj_shift_iso ((singleFunctor _ 0).obj (unitConstant κ X)) (-n)
    n (neg_add_cancel n)
  obtain ⟨e₂⟩ := nonempty_dual_unitConstant_iso κ X
  exact ⟨(((singleFunctors _).shiftIso n (-n) 0 (by lia)).app _).symm ≪≫
    (shiftFunctor _ n).mapIso e₂.symm ≪≫ e₁.symm ≪≫ (dual κ X).mapIso
      ((Plus.singleFunctorιIso _ n).app _ ≪≫
        (((singleFunctors _).shiftIso (-n) n 0 (by lia)).app _).symm).op⟩

/-- The constant sheaf in degree `n` is the dual of its dual. -/
theorem isReflexive_single_unitConstant [Finite κ] [IsNoetherian X] (n : ℤ) :
    isReflexive isConstructible (toBidual κ X)
      (Plus.ι.obj ((Plus.singleFunctor _ n).obj (unitConstant κ X))) :=
  ObjectProperty.prop_of_iso _ (((singleFunctors _).shiftIso (-n) n 0 (by lia)).app _ ≪≫
    ((Plus.singleFunctorιIso _ n).app _).symm)
    (ObjectProperty.le_shift _ (-n) _ (isReflexive_constantSheaf κ X (.of κ κ)))

end

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ] {U X : Scheme.{u}}

include hℓ

/-- The dual of the direct image of a constructible complex along an open immersion to a smooth
noetherian scheme is the extension by zero of a constructible complex. -/
theorem exists_dual_push_iso [IsNoetherian X] (s : X ⟶ Spec (.of k)) [Smooth s] (j : U ⟶ X)
    [IsOpenImmersion j] {K : EtaleComplex κ U} (hK : K.IsConstructible) :
    ∃ L : EtaleComplex κ U, L.IsConstructible ∧
      Nonempty ((dual κ X).obj (op (Plus.ι.obj ((EtaleComplex.push κ j).obj K))) ≅
        Plus.ι.obj ((EtaleComplex.shriek κ j).obj L)) := by
  have := isNoetherian_of_isOpenImmersion j
  have hK' := isReflexive_of_smooth hℓ (j ≫ s) hK
  obtain ⟨L, hL, ⟨e⟩⟩ := hK'.1.2
  have := isIso_of_isReflexive hK'
  have := isIso_of_isReflexive (isReflexive_of_smooth hℓ s (hL.shriek j))
  obtain ⟨e'⟩ := nonempty_push_iso_dual_shriek j (K := L) (L := K)
    (asIso ((toBidual κ U).app (Plus.ι.obj K)) ≪≫ (dual κ U).mapIso e.op)
  exact ⟨L, hL, ⟨(dual κ X).mapIso e'.symm.op ≪≫
    (asIso ((toBidual κ X).app (Plus.ι.obj ((EtaleComplex.shriek κ j).obj L)))).symm⟩⟩

/-- A morphism from the direct image of a constructible complex along an open immersion to a shift
of the constant sheaf is zero on étale neighbourhoods of the points outside the open subscheme. -/
theorem exists_pull_map_eq_zero_of_push [IsNoetherian X] (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : U ⟶ X) [IsOpenImmersion j] {K : EtaleComplex κ U} (hK : K.IsConstructible) {n : ℤ}
    (g : (EtaleComplex.push κ j).obj K ⟶ (Plus.singleFunctor _ n).obj (unitConstant κ X)) {x : X}
    (hx : x ∉ Set.range j) : ∃ (W : Scheme.{u}) (w : W ⟶ X),
      Etale w ∧ x ∈ Set.range w ∧ (EtaleComplex.pull κ w).map g = 0 := by
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_dual_push_iso hℓ s j hK
  obtain ⟨e₃⟩ := nonempty_single_iso_dual (κ := κ) (X := X) n
  have := isIso_of_isReflexive (isReflexive_single_unitConstant (κ := κ) (X := X) n)
  have hz : Disjoint (Set.range (X.fromSpecResidueField x)) (Set.range j) := by
    rw [Scheme.range_fromSpecResidueField]
    exact Set.disjoint_singleton_left.2 hx
  obtain ⟨W, w, hw, hxw, h⟩ := exists_pull_map_eq_zero
    (e₃.hom ≫ (dual κ X).map (Plus.ι.map g).op ≫ e.hom) (X.fromSpecResidueField x)
    ((EtaleSheaf.isZero_pull_shriek hz _).of_iso
      ((EtaleSheaf.pull κ _).mapIso ((EtaleComplex.shriekHomologyIso κ j (-n)).app L))) default
  refine ⟨W, w, hw, by rwa [Scheme.fromSpecResidueField_apply] at hxw,
    Plus.ι.map_eq_zero_iff.1 (pull_map_eq_zero_of_dual w _ ?_)⟩
  rw [Functor.map_comp, Functor.map_comp] at h
  exact zero_of_comp_mono _ (zero_of_epi_comp _ h)

/-- Morphisms from the direct image of a constructible complex along an open immersion to a smooth
scheme to the shifts of the constant sheaf vanish near the points outside the open subscheme. -/
theorem leftOrthogonal_push (s : X ⟶ Spec (.of k)) [Smooth s] (j : U ⟶ X) [IsOpenImmersion j]
    {K : EtaleComplex κ U} (hK : K.IsConstructible) {x : X} (hx : x ∉ Set.range j) :
    EtaleComplex.leftOrthogonal x ((Plus.singleFunctor _ 0).obj (unitConstant κ X))
      ((EtaleComplex.push κ j).obj K) := by
  intro n V v _ y hy g
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  have : IsAffine W.toScheme := hW
  have : IsNoetherian W.toScheme :=
    { LocallyOfFiniteType.isLocallyNoetherian (W.ι ≫ v ≫ s) with }
  let w := W.ι ≫ v
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (j ≫ s)
  have := isNoetherian_of_isOpenImmersion (pullback.fst w j)
  let sq := (IsPullback.of_hasPullback w j).flip
  have := EtaleComplex.isIso_baseChange_of_etale sq K
  let e := EtaleComplex.pullComp (κ := κ) (rfl : W.ι ≫ v = w)
  let e₁ := (e.app ((EtaleComplex.push κ j).obj K)).symm ≪≫
    asIso ((EtaleComplex.baseChange sq.w).app K)
  let e₂ := (e.app (((Plus.singleFunctor _ 0).obj (unitConstant κ X))⟦n⟧)).symm ≪≫
    (EtaleComplex.pull κ w).mapIso (((Plus.singleFunctors _).shiftIso n (-n) 0 (by lia)).app _) ≪≫
    (EtaleComplex.pullSingleIso κ w (-n)).app _ ≪≫
    (Plus.singleFunctor _ (-n)).mapIso ((EtaleSheaf.pullConstantIso κ w).app (.of κ κ))
  have hxW : ⟨y, hyW⟩ ∉ Set.range (pullback.fst w j) := by
    rintro ⟨a, ha⟩
    refine hx ⟨pullback.snd w j a, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, ha, ← hy]
    rfl
  obtain ⟨T, t, ht, ⟨z, hz⟩, h⟩ := exists_pull_map_eq_zero_of_push hℓ (w ≫ s) (pullback.fst w j)
    (hK.pull (pullback.snd w j)) (e₁.inv ≫ (EtaleComplex.pull κ W.ι).map g ≫ e₂.hom) hxW
  rw [Functor.map_comp, Functor.map_comp] at h
  exact EtaleComplex.exists_pull_map_eq_zero_of_pull (w := W.ι) (y' := ⟨y, hyW⟩) rfl
    ⟨T, t, ht, z, hz, zero_of_comp_mono _ (zero_of_epi_comp _ h)⟩

end EtaleDuality
