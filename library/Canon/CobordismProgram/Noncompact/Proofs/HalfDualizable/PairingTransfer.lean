import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Push
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.SameComponent
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CapTransfer
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Pairings
import Canon.Lemmas.CobordismLow.DimensionOne.DualizableSub
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Caps in the part on the dualizable objects

The part of a target on the objects with duals is fully faithful on the homotopy categories of the
truncations and contains every object over some labels with dualizable components.  So an object
of the part has a cap in the part exactly when it has one in the target.

## Main results

* `CobordismProgram.Noncompact.full_and_faithful_hoCat_truncation`
* `CobordismProgram.Noncompact.hasCap_map_iff_of_dualizableObjects`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismLow CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {ι : D ⟶ C}
  (hC : IsSymmetricMonoidalComplete C) (hD : IsSymmetricMonoidalComplete D)
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      ∀ v : zeroIndex 2 ⟶ K.unop,
        ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m)

include hι in
/-- The vertices of the objects of the part are dualizable. -/
theorem mem_dualizableObjects_truncVertex {m : SegalGamma}
    (z : ((D ⋙ truncation 1 1).obj m).Obj) :
    ((C.obj m).map truncVertex.op).app (op ⦋0⦌)
        (objMap ((truncation 1 1).map (ι.app m)) z) ∈ dualizableObjects hC m :=
  ((hι m (op truncIndex)).2 _).1 ⟨z, rfl⟩ truncVertex

include hι hD in
/-- **The part is fully faithful** on the homotopy categories of the truncations. -/
theorem full_and_faithful_hoCat_truncation (m : SegalGamma) :
    (hoCat.map ((truncation 1 1).map (ι.app m))).Full ∧
      (hoCat.map ((truncation 1 1).map (ι.app m))).Faithful := by
  refine full_and_faithful_hoCatMap _ (hasCompleteCells hD m).segalTrunc
    (hasCompleteCells hC m).segalTrunc
    (isWeakEquivalence_homSpaceMap_of_componentInclusion _ (fun K ↦ (hι m _).1) fun K z hz ↦ ?_)
  refine ((hι m _).2 z).2 fun v ↦ ?_
  let v' : zeroIndex 1 ⟶ K.unop := fun i ↦ match i with | ⟨0, _⟩ => v 0
  have hv : v = truncVertex ≫ (appendZeroFunctor 1 1).map v' := by
    refine funext fun i ↦ ?_
    match i with
    | ⟨0, _⟩ =>
      refine Eq.trans ?_ (congrArg (· ≫ v 0) (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)
        (𝟙 _) (truncVertex 0)))
      exact (Category.id_comp _).symm
    | ⟨1, _⟩ => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  obtain ⟨y, hy⟩ := hz v'
  rw [hv, op_comp, Functor.map_comp]
  exact Eq.mp (congrArg (fun w ↦ ((C.obj m).map truncVertex.op).app (op ⦋0⦌) w ∈ _) hy)
    (mem_dualizableObjects_truncVertex hC hι y)

include hι in
/-- The objects of the part are dualizable in the target. -/
theorem isDualizable_objMap_of_part (z : ((D ⋙ truncation 1 1).obj (1 : ℕ)).Obj) :
    IsDualizable (Slices.isSymmetricMonoidalComplete_truncation hC).1
      (objMap ((truncation 1 1).map (ι.app (1 : ℕ))) z) := by
  have h := mem_dualizableObjects_truncVertex hC hι z (𝟙 _)
  rw [truncObj_map_truncVertex, CategoryTheory.Functor.map_id] at h
  exact h

include hι in
/-- The part contains the objects over some labels with dualizable components. -/
theorem exists_objMap_eq_of_isDualizable {m : ℕ} (z : ((C ⋙ truncation 1 1).obj m).Obj)
    (hz : ∀ β, IsDualizable (Slices.isSymmetricMonoidalComplete_truncation hC).1
      (objMap ((C ⋙ truncation 1 1).map (SegalGamma.segalMorphism m β)) z)) :
    ∃ d, objMap ((truncation 1 1).map (ι.app (m : SegalGamma))) d = z := by
  refine ((hι _ (op truncIndex)).2 z).2 fun v g ↦ ?_
  obtain rfl : v = truncVertex :=
    funext (Fin.forall_fin_two.2 ⟨Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _,
      Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _⟩)
  rw [truncObj_map_truncVertex]
  exact isDualizable_objMap_of_segalMorphism _ hz g

include hι in
/-- **Caps in the part.**  When adjoint morphisms are reflected, an object of the part has a cap
there exactly when it has one in the target. -/
theorem hasCap_map_iff_of_dualizableObjects (hd : HasDuals (D ⋙ truncation 1 1))
    (hrefl : ∀ {A B : hoCat ((D ⋙ truncation 1 1).obj (1 : ℕ))} (f : A ⟶ B) (g : B ⟶ A),
      AdjHom (hasCompleteCells hC (1 : ℕ))
        ((hoCat.map ((truncation 1 1).map (ι.app (1 : ℕ)))).map f)
        ((hoCat.map ((truncation 1 1).map (ι.app (1 : ℕ)))).map g) →
      AdjHom (hasCompleteCells hD (1 : ℕ)) f g)
    (x : hoCat ((D ⋙ truncation 1 1).obj (1 : ℕ))) :
    HasCap hC ((hoCat.map ((truncation 1 1).map (ι.app (1 : ℕ)))).obj x) ↔ HasCap hD x := by
  let A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) := D ⋙ truncation 1 1
  let A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) := C ⋙ truncation 1 1
  have hA : IsSymmetricMonoidal A := (Slices.isSymmetricMonoidalComplete_truncation hD).1
  have hA' : IsSymmetricMonoidal A' := (Slices.isSymmetricMonoidalComplete_truncation hC).1
  let _ := (hoSymmMonoidal hA').1
  let _ := (hoSymmMonoidal hA').2
  obtain ⟨I⟩ := hoSymmMonoidal_nonempty_comparisons hA'
  let K₀ := hoCat.map ((truncation 1 1).map (ι.app (0 : ℕ)))
  let K₁ := hoCat.map ((truncation 1 1).map (ι.app (1 : ℕ)))
  let K₂ := hoCat.map ((truncation 1 1).map (ι.app (2 : ℕ)))
  obtain ⟨_, _⟩ : K₁.Full ∧ K₁.Faithful := full_and_faithful_hoCat_truncation hC hD hι _
  obtain ⟨_, _⟩ : K₂.Full ∧ K₂.Faithful := full_and_faithful_hoCat_truncation hC hD hι _
  let σ : ∀ i : Fin 2, partFunctor A i ⋙ K₁ ≅ K₂ ⋙ partFunctor A' i :=
    fun i ↦ hoCatSquare ι (SegalGamma.segalMorphism 2 i)
  let τ : foldFunctor A ⋙ K₁ ≅ K₂ ⋙ foldFunctor A' :=
    hoCatSquare ι (SegalGamma.ofFun (m' := 1) ![1, 1])
  let ε := hoCat.map (A.map (SegalGamma.ofFun (m := 0) (m' := 1) ![]))
  let ε' := hoCat.map (A'.map (SegalGamma.ofFun (m := 0) (m' := 1) ![]))
  let υ : ε ⋙ K₁ ≅ K₀ ⋙ ε' := hoCatSquare ι (SegalGamma.ofFun (m := 0) (m' := 1) ![])
  let H := hasCompleteCells hC (1 : ℕ)
  constructor
  · rintro ⟨T', U', c', e', ⟨j⟩, ⟨u', ⟨i⟩⟩, he', hc', hadj⟩
    -- both components are dualizable, so the pair comes from the part
    have hu : (SegalGamma.ofFun (m' := 1) ![] : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) =
        SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_ext (by decide)
    have h₀ : Nonempty (HasRightDual ((partFunctor A' 0).obj T')) :=
      (nonempty_hasRightDual_congr j).2 (isDualizable_objMap_of_part hC hι x.as)
    obtain ⟨p, -⟩ := he'.exists_exactPairing I
      (i ≪≫ eqToIso (by rw [hu]) ≪≫ (I.unitIso.app u').symm) hA' h₀
    obtain ⟨d, hd'⟩ := exists_objMap_eq_of_isDualizable hC hι T'.as fun β ↦ by
      fin_cases β
      · exact h₀
      · exact ⟨{ rightDual := _, exact := p }⟩
    let T : hoCat (A.obj (2 : ℕ)) := hoCat.mk d
    let t : K₂.obj T ≅ T' := eqToIso (congrArg hoCat.mk hd')
    let u : hoCat (A.obj (0 : ℕ)) := (hoCat.map (A.map (gammaToZero 2))).obj T
    obtain ⟨v⟩ := hA'.nonempty_hoCat_zero_hom (K₀.obj u) u'
    have : IsIso v := CobordismLow.DimensionOne.isIso_hoCat_zero hA' v
    let a : K₁.obj (ε.obj u) ≅ U' := υ.app u ≪≫ ε'.mapIso (asIso v) ≪≫ i.symm
    let b : K₁.obj ((foldFunctor A).obj T) ≅ (foldFunctor A').obj T' :=
      τ.app T ≪≫ (foldFunctor A').mapIso t
    obtain ⟨c, hc⟩ := K₁.map_surjective (a.hom ≫ c' ≫ b.inv)
    obtain ⟨e, he⟩ := K₁.map_surjective (b.hom ≫ e' ≫ a.inv)
    obtain ⟨j₀, -⟩ := (Functor.FullyFaithful.ofFullyFaithful K₁).isoEquiv.surjective
      ((σ 0).app T ≪≫ (partFunctor A' 0).mapIso t ≪≫ j)
    refine ⟨T, ε.obj u, c, e, ⟨j₀⟩, ⟨u, ⟨Iso.refl _⟩⟩, ?_, ?_, hrefl c e ?_⟩
    · exact existsUnique_lift_of_map (σ 0) τ e
        (he'.of_iso t a.symm (by rw [he]; simp [b]; rfl))
    · exact (existsUnique_bend_map (σ 1) τ c).2 (hc'.of_iso t.symm a (by rw [hc]; simp [b]; rfl))
    · exact AdjHom.of_iso (hC := hC) hadj a b.symm hc.symm (by simpa using he.symm)
  · rintro ⟨T, U, c, e, ⟨j⟩, ⟨u, ⟨i⟩⟩, he, hc, hadj⟩
    have hTd : IsDualizable hA ((partFunctor A 0).obj T).as :=
      (hasDuals_iff_forall_isDualizable hA).1 hd _
    have he₀ : IsUniversalArrow A (e ≫ i.hom) := he.of_iso (Iso.refl T) i (by simp)
    refine ⟨K₂.obj T, ε'.obj (K₀.obj u), ((υ.app u).inv ≫ K₁.map i.inv) ≫ K₁.map c ≫ τ.hom.app T,
      τ.inv.app T ≫ K₁.map e ≫ K₁.map i.hom ≫ (υ.app u).hom,
      ⟨(σ 0).symm.app T ≪≫ K₁.mapIso j⟩, ⟨K₀.obj u, ⟨Iso.refl _⟩⟩, ?_, ?_, ?_⟩
    · refine IsUniversalArrow.map hA hA' (Functor.whiskerRight ι (truncation 1 1)) he₀ hTd ?_
      simp [τ, υ, hoCatSquare, K₁]
    · have h := (existsUnique_bend_map (σ 1) τ c).1 hc
      exact IsBendingArrow.of_iso (A := A') (c := K₁.map c ≫ τ.hom.app T) h (Iso.refl _)
        ((υ.app u).symm ≪≫ K₁.mapIso i.symm)
        (by simp)
    · exact AdjHom.of_iso (hC := hC) (hadj.map (ι.app (1 : ℕ)) H)
        ((υ.app u).symm ≪≫ K₁.mapIso i.symm) (τ.app T) (by simp; rfl) (by simp; rfl)

end CobordismProgram.Noncompact
