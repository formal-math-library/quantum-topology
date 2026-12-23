/-
Field theories as symmetric monoidal functors.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Gather
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.PowerObject
import Canon.Lemmas.Bordism.DiffeoAssignment

/-!
# Field theories are symmetric monoidal functors

A field theory for a reductive group `G` with values of finite type is the same as a symmetric
monoidal functor from the two-dimensional bordism category to the category of reductive groups and
affine Hamiltonian schemes that sends a closed one-manifold to the power of `G` indexed by its
components.  It sends a class of bordisms to its value, the groups of the components of an end being
gathered to one action of their product.

## Main definitions

* `HamiltonianAlgebra.gatherHom`: an affine Hamiltonian scheme with incoming and outgoing copies of
  a group, as a morphism between powers of the group.

## Main results

* `HamiltonianAlgebra.isFieldTheory_iff_isFunctorial`,
  `HamiltonianAlgebra.isReducedFieldTheory_iff_isFunctorial`: the laws of a field theory are those
  of a symmetric monoidal functor, see `BordismB.DiffeoFunctor.isFunctorial_iff_exists_braided`.
-/

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra HamiltonianCat
open BordismB BordismB.ClosedOrientedManifold
open GarsideBaxter.MooreTachikawa (isomorphic_refl)

attribute [local instance] finite_connectedComponents isEmpty_components_empty

namespace HamiltonianAlgebra

variable {reduced : Prop} {G : HamiltonianCat reduced}

section Morphisms

variable {ι κ τ ι' κ' ρ μ : Type} [Finite ι] [Finite κ] [Finite τ] [Finite ι'] [Finite κ']
  [Finite ρ] [Finite μ]

/-- An affine Hamiltonian scheme with incoming and outgoing copies of `G` as a morphism between
powers of `G`. -/
def gatherHom (X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G.group) (hX : X.gather.IsMorphism reduced) :
    G.powers.obj ι ⟶ G.powers.obj κ :=
  homMk X.gather hX

/-- Every morphism between powers is given by the actions of the factors. -/
theorem exists_gatherHom_eq (f : G.powers.obj ι ⟶ G.powers.obj κ) :
    ∃ (X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G.group) (hX : X.gather.IsMorphism reduced),
      X.gatherHom hX = f := by
  obtain ⟨Y, hY, rfl⟩ := exists_homMk f
  exact ⟨Y.scatter, (gather_scatter Y).symm ▸ hY,
    homMk_eq.2 ((gather_scatter Y).symm ▸ isomorphic_refl _)⟩

/-- Isomorphic schemes are equal morphisms. -/
theorem gatherHom_eq_iff {X Y : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G.group}
    {hX : X.gather.IsMorphism reduced} {hY : Y.gather.IsMorphism reduced} :
    X.gatherHom hX = Y.gatherHom hY ↔ X.Isomorphic Y :=
  homMk_eq.trans isomorphic_gather

/-- Morphisms compose by Hamiltonian reduction. -/
theorem gatherHom_comp_eq_iff {X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G.group}
    {Y : HamiltonianAlgebra fun _ : κ ⊕ τ ↦ G.group}
    {Z : HamiltonianAlgebra fun _ : ι ⊕ τ ↦ G.group} {hX : X.gather.IsMorphism reduced}
    {hY : Y.gather.IsMorphism reduced} {hZ : Z.gather.IsMorphism reduced} :
    X.gatherHom hX ≫ Y.gatherHom hY = Z.gatherHom hZ ↔
      IsCompositeThrough reduced X.split Y.split Z.split :=
  homMk_comp_eq.trans isCompositeThrough_gather

/-- Morphisms are multiplied as schemes. -/
theorem tensorHom_gatherHom_eq_iff {X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G.group}
    {Y : HamiltonianAlgebra fun _ : ι' ⊕ κ' ↦ G.group}
    {Z : HamiltonianAlgebra fun _ : ρ ⊕ μ ↦ G.group} {hX : X.gather.IsMorphism reduced}
    {hY : Y.gather.IsMorphism reduced} {hZ : Z.gather.IsMorphism reduced} (e : ι ⊕ ι' ≃ ρ)
    (e' : κ ⊕ κ' ≃ μ) :
    (X.gatherHom hX ⊗ₘ Y.gatherHom hY) ≫ (G.powers.sum e').hom =
        (G.powers.sum e).hom ≫ Z.gatherHom hZ ↔
      IsProduct (p := Sum.map (fun i ↦ e (.inl i)) fun i ↦ e' (.inl i))
        (q := Sum.map (fun i ↦ e (.inr i)) fun i ↦ e' (.inr i)) X Y Z := by
  have h₁ : (X.gatherHom hX ⊗ₘ Y.gatherHom hY) ≫ (G.powers.sum e').hom =
    homMk _ (hX.external hY).pullTarget := homMk_ofHom _ _ _
  have h₂ : (G.powers.sum e).hom ≫ Z.gatherHom hZ = homMk _ hZ.pullSource := ofHom_homMk _ _ _
  rw [h₁, h₂]
  exact homMk_eq.trans (isomorphic_gather_external e e')

/-- Relabelling the incoming factors. -/
theorem gatherHom_eq_congr_comp_iff {X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G.group}
    {Y : HamiltonianAlgebra fun _ : ι' ⊕ κ ↦ G.group} {hX : X.gather.IsMorphism reduced}
    {hY : Y.gather.IsMorphism reduced} (σ : ι' ≃ ι) :
    Y.gatherHom hY = (G.powers.congr σ).hom ≫ X.gatherHom hX ↔
      Y.Isomorphic (X.reindex (σ.sumCongr (Equiv.refl κ))) := by
  have h : (X.reindex (σ.sumCongr (Equiv.refl κ))).gather.IsMorphism reduced := ⟨hX.1, hX.2⟩
  have h₁ : (X.reindex (σ.sumCongr (Equiv.refl κ))).gatherHom h =
      (G.powers.congr σ).hom ≫ X.gatherHom hX :=
    (homMk_eq.2 (gather_reindex X σ)).trans (ofHom_homMk _ _ hX).symm
  rw [← h₁, gatherHom_eq_iff]

/-- With one factor on each side the identity is the cotangent bundle of the group. -/
theorem gatherHom_eq_id_iff {X : HamiltonianAlgebra fun _ : ι ⊕ ι ↦ G.group}
    {hX : X.gather.IsMorphism reduced} (σ : Unit ≃ ι) :
    X.gatherHom hX = 𝟙 _ ↔ (X.reindex (σ.sumCongr σ)).split.IsCotangentValue := by
  let e := G.powUnique (σ ()) fun j ↦ (σ.apply_symm_apply j).symm
  let T := (X.reindex (σ.sumCongr σ)).split
  have hT : T.IsMorphism reduced := ⟨hX.1, hX.2⟩
  have h₁ : homMk T hT ≫ e.hom = e.hom ≫ X.gatherHom hX :=
    (homMk_ofHom _ _ _).trans ((homMk_eq.2 (gather_unique X σ σ)).trans (ofHom_homMk _ _ _).symm)
  rw [isCotangentValue_iff, ← homMk_eq_id (G := G) (hT := hT), ← cancel_epi e.hom, ← h₁,
    Category.comp_id, ← cancel_mono e.hom, Category.id_comp]

/-- Without factors the identity is the point. -/
theorem gatherHom_eq_id_iff_bijective [IsEmpty ι] {X : HamiltonianAlgebra fun _ : ι ⊕ ι ↦ G.group}
    {hX : X.gather.IsMorphism reduced} :
    X.gatherHom hX = 𝟙 _ ↔ Function.Bijective (algebraMap ℂ X.carrier) := by
  let e := G.powers.empty ι
  have h₁ : (e.hom ≫ X.gatherHom hX) ≫ e.inv = homMk _ hX.pullSource.pullTarget :=
    (congrArg (· ≫ e.inv) (ofHom_homMk _ _ _)).trans (homMk_ofHom _ _ _)
  rw [← cancel_epi e.hom, ← cancel_mono e.inv, Category.comp_id, e.hom_inv_id, h₁]
  exact homMk_eq_id_unit

end Morphisms

/-- An assignment is functorial exactly when it has the laws of a field theory. -/
theorem isFunctorial_gatherHom_iff
    {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G.group}
    (h : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), (Z f).gather.IsMorphism reduced) :
    G.powers.diffeoFunctor.IsFunctorial (fun f ↦ (Z f).gatherHom (h f)) ↔
      IsMonoidalAssignment Z False ∧ ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
        IsCompositeThrough reduced (Z f).split (Z g).split (Z (f ≫ g)).split := by
  have h₁ : (Z (𝟙 circle)).gatherHom (h _) = 𝟙 _ ↔ _ := gatherHom_eq_id_iff circleComponent
  have h₂ : (Z (𝟙 (empty 1))).gatherHom (h _) = 𝟙 _ ↔ _ := gatherHom_eq_id_iff_bijective
  exact ⟨fun H ↦ ⟨⟨h₁.1 H.map_circle, h₂.1 H.map_empty,
      fun f g ↦ (tensorHom_gatherHom_eq_iff _ _).1 (H.map_sum f g),
      fun d hd g ↦ (gatherHom_eq_congr_comp_iff _).1 (H.map_diffeo d hd g), False.elim⟩,
      fun f g ↦ gatherHom_comp_eq_iff.1 (H.map_comp f g).symm⟩,
    fun H ↦ ⟨h₁.2 H.1.1, h₂.2 H.1.2.1, fun f g ↦ (gatherHom_comp_eq_iff.2 (H.2 f g)).symm,
      fun f g ↦ (tensorHom_gatherHom_eq_iff _ _).2 (H.1.2.2.1 f g),
      fun d hd g ↦ (gatherHom_eq_congr_comp_iff _).2 (H.1.2.2.2.1 d hd g)⟩⟩

variable {H : ComplexAlgebraicGroup} (hH : IsReductive ℂ H.functions)
  {Y : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
    fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ H}
  [hY : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Y f).carrier]

/-- **Field theories are functors.**  An assignment of affine Hamiltonian schemes of finite type is
a field theory exactly when it is a symmetric monoidal functor. -/
theorem isFieldTheory_iff_isFunctorial : IsFieldTheory Y False ↔
    (@powers False ⟨H, hH⟩).diffeoFunctor.IsFunctorial
      fun f ↦ gatherHom (Y f) ⟨hY f, False.elim⟩ := by
  rw [isFieldTheory_iff, isFunctorial_gatherHom_iff]
  exact and_congr_right fun _ ↦ ⟨fun h _ _ _ f g ↦ ⟨False.elim, fun _ ↦ h f g⟩,
    fun h _ _ _ f g ↦ (h f g).2 not_false⟩

/-- **Field theories through reduced loci are functors.**  An assignment of reduced affine
Hamiltonian schemes of finite type is a field theory through reduced loci exactly when it is a
symmetric monoidal functor. -/
theorem isReducedFieldTheory_iff_isFunctorial
    [hY' : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), IsReduced (Y f).carrier] :
    IsReducedFieldTheory Y False ↔
      (@powers True ⟨H, hH⟩).diffeoFunctor.IsFunctorial
        fun f ↦ gatherHom (Y f) ⟨hY f, fun _ ↦ hY' f⟩ := by
  rw [isReducedFieldTheory_iff, isFunctorial_gatherHom_iff]
  exact and_congr_right fun _ ↦ ⟨fun h _ _ _ f g ↦ ⟨fun _ ↦ h f g, fun h ↦ (h trivial).elim⟩,
    fun h _ _ _ f g ↦ (h f g).1 trivial⟩

end HamiltonianAlgebra
