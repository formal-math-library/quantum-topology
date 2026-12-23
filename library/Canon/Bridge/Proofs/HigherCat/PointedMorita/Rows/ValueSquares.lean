/-
Squares of chains of algebras of the rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullPartImages
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.RowValues
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalParts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SquarePoints

/-!
# Homotopy pullback squares of chains of algebras in the rows

The values identify the algebras of a row, up to equivalence, with a full part of the maps into
the images of the row at `(0, …, 0)`. So a square of rows gives a homotopy pullback square of
chains of algebras as soon as it gives one of images over every pointed finite set and the
degeneracy from the row at `(0, …, 0)` is a homotopy monomorphism on the images: an object of the
top corner with both images algebras is an algebra itself.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_coreMap_rowAlgValue`
* `HigherCat.Bridge.exists_rowAlg_chain`
* `HigherCat.Bridge.isHomotopyPullback_coreMap_rowAlgShift`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

section Lift

variable {A X R V : SSet.{u}} [Quasicategory A] [Quasicategory X] [Quasicategory R]
  [Quasicategory V] {i : A ⟶ X} [Mono i] {e : X ⟶ R} {d : V ⟶ R} [Mono d] {u : A ⟶ V}

/-- A map of full parts along a trivial fibration is a homotopy monomorphism of cores of maps. -/
theorem isHomotopyPullback_diag_coreMap_of_rlp (hi : IsFullImage i)
    (he : (MorphismProperty.monomorphisms SSet.{u}).rlp e) (hd : IsFullImage d)
    (w : u ≫ d = i ≫ e) (J : SSet.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom J).map u))
      (SSet.coreMap ((ihom J).map u)) := by
  have := fun (Q : SSet.{u}) [Quasicategory Q] =>
    SSet.kanComplex_core_of_quasicategory ((ihom J).obj Q)
  refine isHomotopyPullback_diag_of_comp (s := SSet.coreMap ((ihom J).map d))
    (isHomotopyPullback_diag_core_of_full _ hd J) ?_
  rw [← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp, w, CategoryTheory.Functor.map_comp,
    SSet.coreMap_comp]
  exact isHomotopyPullback_diag_comp (isHomotopyPullback_diag_core_of_full _ hi J)
    (isHomotopyPullback_diag_of_isWeakEquivalence ((isWeakEquivalence_iff _).1
      ((isCategoricalEquivalence_of_rlp he).ihom J).isWeakEquivalence_coreMap))

/-- Along a trivial fibration a chain in a full part downstairs lifts up to equivalence to one in
a full part upstairs if its values at vertices do. -/
theorem exists_chain_of_rlp (hi : IsFullImage i)
    (he : (MorphismProperty.monomorphisms SSet.{u}).rlp e) (hd : IsFullImage d)
    (w : u ≫ d = i ≫ e) {J : SSet.{u}} (z : (SSet.core ((ihom J).obj V) : SSet.{u}) _⦋0⦌)
    (hz : ∀ v : J _⦋0⦌, ∃ a : A _⦋0⦌,
      coreClass (u.app _ a) = coreClass ((evalAt v V).app _ z.1)) :
    ∃ z' : (SSet.core ((ihom J).obj A) : SSet.{u}) _⦋0⦌,
      SSet.π₀.mk ((SSet.coreMap ((ihom J).map u)).app _ z') = SSet.π₀.mk z := by
  have := fun (Q : SSet.{u}) [Quasicategory Q] =>
    SSet.kanComplex_core_of_quasicategory ((ihom J).obj Q)
  let j := SSet.coreMap ((ihom J).map d)
  have hwe : IsWeakEquivalence (SSet.coreMap ((ihom J).map e)) := (isWeakEquivalence_iff _).1
    ((isCategoricalEquivalence_of_rlp he).ihom J).isWeakEquivalence_coreMap
  have hwe₀ : IsWeakEquivalence (SSet.coreMap e) := (isWeakEquivalence_iff _).1
    (isCategoricalEquivalence_of_rlp he).isWeakEquivalence_coreMap
  obtain ⟨y, hy⟩ := hwe.bijective_mapπ₀.2 (SSet.π₀.mk (j.app _ z))
  induction y using SSet.π₀.rec with | _ y => ?_
  rw [SSet.mapπ₀_mk] at hy
  obtain ⟨z', hz'⟩ := exists_π₀_eq_core_of_full i hi y fun v => by
    obtain ⟨a, ha⟩ := hz v
    refine ⟨a, hwe₀.bijective_mapπ₀.1 ?_⟩
    have h₁ : coreClass (d.app _ (u.app _ a)) = coreClass (d.app _ ((evalAt v _).app _ z.1)) :=
      congrArg (SSet.mapπ₀ (SSet.coreMap d)) ha
    have h₂ := coreClass_eq_of_π₀_mk_eq v hy
    show coreClass (e.app _ _) = coreClass (e.app _ _)
    refine (congrArg coreClass
      (ConcreteCategory.congr_hom (NatTrans.congr_app w _) a).symm).trans (h₁.trans ?_)
    exact ((congrArg coreClass (evalAt_app_map v d z.1)).symm.trans h₂.symm).trans
      (congrArg coreClass (evalAt_app_map v e y.1))
  refine ⟨z', mapπ₀_injective_of_diag (f := j)
    (isHomotopyPullback_diag_core_of_full _ hd J) ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hy, ← NatTrans.comp_app_apply, ← SSet.coreMap_comp,
    ← CategoryTheory.Functor.map_comp, w, CategoryTheory.Functor.map_comp, SSet.coreMap_comp,
    NatTrans.comp_app_apply]
  exact congrArg (SSet.mapπ₀ (SSet.coreMap ((ihom J).map e))) hz'

end Lift

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} {I : Fin n → SimplexCategory}
  {l : Fin m → SimplexCategory} (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))

include hπ

/-- The values form quasicategories. -/
theorem quasicategory_valueHom : Quasicategory (valueHom π k I l : SSet.{u}) :=
  have := innerFibration_imageRowProj (fun l => (hπ l).1) (op l)
  quasicategory_fibre _ _

/-- The maps over the base into a power form a quasicategory. -/
theorem quasicategory_rowHom : Quasicategory (rowHom π n k I l : SSet.{u}) :=
  have := innerFibration_deltaPower_proj (hπ (op l)) (n := n) k
  quasicategory_fibre _ _

omit hπ in
/-- The values inside all maps into the row over the base. -/
noncomputable def valueInto (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (valueHom π k I l : SSet.{u}) ⟶ (fibre (S := (ihom (NDelta.over.{u} I)).obj NFin.{u})
      ((ihom (NDelta.over.{u} I)).map (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}))
      (homVertexEquiv _ NFin.{u} (valueBase k I)) : SSet.{u}) :=
  fibreOverMap ((ihom (NDelta.over.{u} I)).map ((imageRowIncl 𝒱).app (op l)))
    (ihom_map_comp_eq _ _ rfl) _

omit hπ in
/-- The values inside all maps into the row, as maps. -/
theorem valueInto_ι :
    valueInto π k I l ≫ Subcomplex.ι _ = valueIncl π k I l :=
  fibreOverMap_ι _ _ _

omit hπ in
instance : Mono (valueInto π k I l) := by
  have : Mono (valueInto π k I l ≫ Subcomplex.ι _) := by
    rw [valueInto_ι]
    infer_instance
  exact mono_of_mono _ (Subcomplex.ι _)

omit hπ in
/-- The values are a full part of all maps into the row over the base. -/
theorem isFullImage_valueInto : IsFullImage (valueInto π k I l) := by
  intro d σ hv
  obtain ⟨w, hw⟩ := mem_range_ihom_map_fullSubcomplex (imageObjects 𝒱 (op l)) σ.1 fun v => by
    obtain ⟨a, ha⟩ := hv (v.toOrderHom 0)
    rw [SimplexCategory.eq_const_of_zero v]
    exact ⟨a.1, congrArg Subtype.val ha⟩
  refine ⟨⟨w, ?_⟩, Subtype.ext hw⟩
  have h : ((ihom (NDelta.over.{u} I)).map (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})).app d σ.1 ∈
      (Subcomplex.ofSimplex (homVertexEquiv _ NFin.{u} (valueBase k I))).obj d := σ.2
  rw [← hw, ihom_map_app_app] at h
  exact h

omit hπ in
/-- The algebras are a full part of the maps over the base. -/
theorem isFullImage_rowAlg :
    IsFullImage (Subcomplex.homOfLE (rowAlg_le_rowHom π k I l)) := by
  intro d σ hv
  refine ⟨⟨σ.1, mem_rowAlg_of_vertices σ.2 fun v => ?_⟩, rfl⟩
  obtain ⟨a, ha⟩ := hv (v.toOrderHom 0)
  rw [SimplexCategory.eq_const_of_zero v]
  exact Set.mem_of_eq_of_mem (congrArg Subtype.val ha).symm a.2

/-- The values of the algebras, followed by all maps into the row, are those of the maps over
the base. -/
theorem exists_value_rowHom :
    ∃ e : (rowHom π n k I l : SSet.{u}) ⟶ (fibre (S := (ihom (NDelta.over.{u} I)).obj NFin.{u})
        ((ihom (NDelta.over.{u} I)).map (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}))
        (homVertexEquiv _ NFin.{u} (valueBase k I)) : SSet.{u}),
      (MorphismProperty.monomorphisms SSet.{u}).rlp e ∧
        rowAlgValue π k I l ≫ valueInto π k I l =
          Subcomplex.homOfLE (rowAlg_le_rowHom π k I l) ≫ e := by
  obtain ⟨e, he, heι⟩ := exists_rlp_overHom_value (q := π.app (op l)) (hπ (op l)).1 k I
  refine ⟨e, he, (cancel_mono (Subcomplex.ι _)).1 ?_⟩
  rw [Category.assoc, valueInto_ι, Category.assoc, heι]
  refine (rowAlgValue_incl k I l).trans ?_
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl

/-- The values are a homotopy monomorphism of cores of maps on the algebras. -/
theorem isHomotopyPullback_diag_coreMap_rowAlgValue (J : SSet.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom J).map (rowAlgValue π k I l)))
      (SSet.coreMap ((ihom J).map (rowAlgValue π k I l))) := by
  have := quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  have := quasicategory_rowHom hπ (k := k) (I := I) (l := l)
  have := quasicategory_rowAlg (n := n) hπ k I l
  have := (hπ (op l)).1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_of_innerFibration (Y := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})
  obtain ⟨e, he, hev⟩ := exists_value_rowHom hπ (k := k) (I := I) (l := l)
  exact isHomotopyPullback_diag_coreMap_of_rlp isFullImage_rowAlg he isFullImage_valueInto hev J

/-- A chain of values lies in the component of one of algebras if each of its values does. -/
theorem exists_rowAlg_chain {J : SSet.{u}}
    (z : (SSet.core ((ihom J).obj (valueHom π k I l : SSet.{u})) : SSet.{u}) _⦋0⦌)
    (hz : ∀ v : J _⦋0⦌, ∃ a : (rowAlg π n k I l : SSet.{u}) _⦋0⦌,
      have := quasicategory_valueHom hπ (k := k) (I := I) (l := l)
      coreClass ((rowAlgValue π k I l).app _ a) = coreClass ((evalAt v _).app _ z.1)) :
    ∃ z' : (SSet.core ((ihom J).obj (rowAlg π n k I l : SSet.{u})) : SSet.{u}) _⦋0⦌,
      SSet.π₀.mk ((SSet.coreMap ((ihom J).map (rowAlgValue π k I l))).app _ z') =
        SSet.π₀.mk z := by
  have := quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  have := quasicategory_rowHom hπ (k := k) (I := I) (l := l)
  have := quasicategory_rowAlg (n := n) hπ k I l
  have := (hπ (op l)).1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_of_innerFibration (Y := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})
  obtain ⟨e, he, hev⟩ := exists_value_rowHom hπ (k := k) (I := I) (l := l)
  exact exists_chain_of_rlp isFullImage_rowAlg he isFullImage_valueInto hev z hz

end HigherCat.Bridge
