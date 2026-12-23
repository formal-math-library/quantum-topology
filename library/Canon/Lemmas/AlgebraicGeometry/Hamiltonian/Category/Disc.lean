/-
The conjecture of Moore and Tachikawa in terms of symmetric monoidal functors.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Converse
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CylinderValue
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive

/-!
# The value of a symmetric monoidal functor on the disc

An affine Hamiltonian scheme of a group `G` is a morphism from `G` to the trivial group.  A field
theory has it as its value on the disc with incoming circle exactly if its symmetric monoidal
functor sends the disc to this morphism.

## Main definitions

* `HamiltonianAlgebra.toPoint S`: the Hamiltonian algebra `S` of `G`, from `G` to the trivial group.

## Main results

* `HamiltonianAlgebra.exists_isCapValue_iff_exists_functor`: field theories with a given value on
  the disc are symmetric monoidal functors with this value.
* `HamiltonianAlgebra.exists_fieldTheory_kostantSlice_iff`: the conjecture of Moore and Tachikawa
  for symmetric monoidal functors.
-/

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra HamiltonianCat FurtherTheorems.MooreTachikawa
open BordismB BordismB.ClosedOrientedManifold
open Functor.LaxMonoidal
open HamiltonianWitness (trivialGroup trivialAction act_trivialAction)

attribute [local instance] finite_connectedComponents isEmpty_components_empty

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}

/-- A Hamiltonian algebra of `G` as one from `G` to the trivial group. -/
abbrev toPoint (S : HamiltonianAlgebra fun _ : Unit ↦ G) : Between G trivialGroup :=
  ofCommuting (a := S.action ()) (b := trivialAction S.poisson trivialGroup)
    ⟨fun g k x ↦ by rw [act_trivialAction, act_trivialAction], fun _ _ ↦ map_zero _,
      fun k ξ ↦ act_trivialAction _ _ k _⟩

/-- Isomorphisms of Hamiltonian algebras of `G` are those of the morphisms to the trivial group. -/
theorem isomorphic_toPoint_iff {ι κ : Type} [Finite ι] [Finite κ] [IsEmpty κ]
    {S : HamiltonianAlgebra fun _ : Unit ↦ G} {X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G}
    (σ : Unit ≃ ι) : (S.toPoint.pullTarget (powerEmpty G κ).toBialgHom).Isomorphic
      (X.gather.pullSource
        (powerUnique G (σ ()) fun j ↦ (σ.apply_symm_apply j).symm).symm.toBialgHom) ↔
      S.Isomorphic (X.reindex (σ.trans (Equiv.sumEmpty ι κ).symm)) := by
  rw [isomorphic_iff_relates, isomorphic_iff_relates]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ forall_relates_between_iff.trans ?_
  refine (and_iff_left ((relates_power_iff (isAdditive_algEquiv e) (fun _ ↦ rfl)
    fun _ ↦ rfl).2 isEmptyElim)).trans ?_
  have hs : pullAction (powerUnique G (σ ()) fun j ↦ (σ.apply_symm_apply j).symm).symm.toBialgHom
      X.gather.source = X.action (.inl (σ ())) := by
    rw [powerUnique_symm, pullAction_source_gather]
  exact (iff_of_eq (congrArg (Relates (e · = ·) (S.action ())) hs)).trans
    ⟨fun h _ ↦ h, fun h ↦ h ()⟩

/-- A Hamiltonian algebra is the value on the disc exactly if its morphism to the trivial group
is. -/
theorem isCapValue_iff_gatherHom {reduced : Prop} {H : HamiltonianCat reduced}
    {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ H.group}
    (h : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), (Z f).gather.IsMorphism reduced)
    {S : HamiltonianAlgebra fun _ : Unit ↦ H.group} (hS : S.toPoint.IsMorphism reduced) :
    IsCapValue Z S ↔ (homMk S.toPoint hS : H ⟶ 𝟙_ _) ≫
        H.powers.diffeoFunctor.empty.hom =
      H.powCircle.hom ≫ (Z (Hom.mk cap)).gatherHom (h _) := by
  have h₁ : (homMk S.toPoint hS : H ⟶ 𝟙_ _) ≫
      H.powers.diffeoFunctor.empty.hom = homMk _ hS.pullTarget :=
    homMk_ofHom _ _ _
  have h₂ : H.powCircle.hom ≫ (Z (Hom.mk cap)).gatherHom (h _) = homMk _ (h _).pullSource :=
    ofHom_homMk _ _ _
  exact (((Eq.congr h₁ h₂).trans homMk_eq).trans (isomorphic_toPoint_iff circleComponent)).symm

/-- **Field theories with a given value on the disc** are the symmetric monoidal functors that send
the disc to the morphism that this value is. -/
theorem exists_isCapValue_iff_exists_functor (hG : IsReductive ℂ G.functions)
    {S : HamiltonianAlgebra fun _ : Unit ↦ G} (hS : S.toPoint.IsMorphism False) :
    (∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
      IsFieldTheory Z False ∧ (∀ {M N : ClosedOrientedManifold 1} (W : M ⟶ N),
        Algebra.FiniteType ℂ (Z W).carrier) ∧ IsCapValue Z S) ↔
    ∃ (F : ClosedOrientedManifold 1 ⥤ HamiltonianCat False) (_ : F.Braided)
      (i : F.obj circle ≅ ⟨G, hG⟩), F.map (Hom.mk cap) = i.hom ≫ homMk S.toPoint hS ≫ ε F := by
  constructor
  · rintro ⟨Z, hZ, hfin, hcap⟩
    have h := (isFieldTheory_iff_isFunctorial hG).1 hZ
    obtain ⟨hF, -, hε⟩ := h.exists_braided
    have hε' : ε h.functor = _ := congrArg Iso.hom hε
    refine ⟨h.functor, hF, (powCircle _).symm, (Iso.eq_inv_comp _).2 ?_⟩
    rw [hε']
    exact ((isCapValue_iff_gatherHom (H := ⟨G, hG⟩)
      (fun f ↦ ⟨hfin f, False.elim⟩) hS).1 hcap).symm
  · rintro ⟨F, hF, i, hcap⟩
    obtain ⟨Z, hfin, hZ, φ, h₁, h₀, -⟩ := exists_isFieldTheory hG F i
    refine ⟨Z, hZ, hfin, (isCapValue_iff_gatherHom (H := ⟨G, hG⟩)
      (fun f ↦ ⟨hfin f, False.elim⟩) hS).2 ((cancel_epi i.hom).1 ?_)⟩
    have h₂ := φ.hom.naturality (Hom.mk cap)
    rw [hcap, Category.assoc, Category.assoc, h₀] at h₂
    exact h₂.trans ((congrArg (· ≫ _) (congrArg Iso.hom h₁)).trans (Category.assoc _ _ _))

open ComplexAlgebraicGroup in
/-- **The conjecture of Moore and Tachikawa** asks for a symmetric monoidal functor from bordisms to
groups and affine Hamiltonian schemes that sends the circle to `G` and the disc, as a bordism from
the circle to the empty manifold, to `G` times the Kostant slice. -/
theorem exists_fieldTheory_kostantSlice_iff [ConnectedSpace (PrimeSpectrum G.functions)]
    [LieAlgebra.IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f) :
    (∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
      IsFieldTheory Z False ∧ (∀ {M N : ClosedOrientedManifold 1} (W : M ⟶ N),
        Algebra.FiniteType ℂ (Z W).carrier) ∧ (∃ u, (Z (𝟙 circle)).IsCotangentAlong u) ∧
      ∃ S, IsSliceBundle (kostantSlice hehf) S ∧ IsCapValue Z S) ↔
    ∃ (F : ClosedOrientedManifold 1 ⥤ HamiltonianCat False) (_ : F.Braided)
      (i : F.obj circle ≅ ⟨G, isReductive_of_isSemisimple⟩)
      (S : HamiltonianAlgebra fun _ : Unit ↦ G) (hS : S.toPoint.IsMorphism False),
        IsSliceBundle (kostantSlice hehf) S ∧
          F.map (Hom.mk cap) = i.hom ≫ homMk S.toPoint hS ≫ ε F := by
  constructor
  · rintro ⟨Z, hZ, hfin, -, S, hS, hcap⟩
    have hS' : S.toPoint.IsMorphism False := ⟨by
      obtain ⟨e, -⟩ := hcap
      have := hfin (Hom.mk cap)
      exact .equiv this e.symm, False.elim⟩
    obtain ⟨F, hF, i, h⟩ := (exists_isCapValue_iff_exists_functor _ hS').1 ⟨Z, hZ, hfin, hcap⟩
    exact ⟨F, hF, i, S, hS', hS, h⟩
  · rintro ⟨F, hF, i, S, hS', hS, h⟩
    obtain ⟨Z, hZ, hfin, hcap⟩ := (exists_isCapValue_iff_exists_functor _ hS').2 ⟨F, hF, i, h⟩
    exact ⟨Z, hZ, hfin, ⟨_, hZ.isCotangentAlong_cylinder⟩, S, hS, hcap⟩

end HamiltonianAlgebra
