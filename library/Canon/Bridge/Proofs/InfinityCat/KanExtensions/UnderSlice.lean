import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.UnderVertex
import Canon.InfinityFoundations.MappingSpace
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase

/-!
# Base change along the slice under a vertex

Let `ω : W ⟶ S` lift homotopies from the start and let `W` contract along the interval to a point
over a vertex `s`.  If `f : C ⟶ S` is a right anodyne map followed by a right fibration `q`, its
base change along `ω` is then weakly contractible exactly when the fibre of `q` over `s` is.  The
projection of the slice of a quasicategory under a vertex has these properties, the opposite
being the slice over the vertex in the opposite quasicategory.

See more: Lurie, *Higher topos theory*, Proposition 4.1.2.15 and the proof of Theorem 4.1.3.1.

## Main results

* `SSet.baseChange.isWeakEquivalence_toPt_complex_iff`
* `InfinityCat.KanExtensions.exists_lift_sliceUnderVertex`
* `InfinityCat.KanExtensions.exists_contraction_sliceUnderVertex`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet.baseChange

variable {W S C Z : SSet.{u}} (ω : W ⟶ S)

/-- Base change along a map which lifts homotopies from the start carries right anodyne maps to
right anodyne maps. -/
theorem rightAnodyne_map_of_lifting
    (hω : ∀ {P : SSet.{u}} (φ : P ⟶ W) (h : P ⊗ Δ[1] ⟶ S), ι₀ ≫ h = φ ≫ ω →
      ∃ Φ : P ⊗ Δ[1] ⟶ W, ι₀ ≫ Φ = φ ∧ Φ ≫ ω = h)
    {B B' : SSet.{u}} {i : B ⟶ B'} (hi : rightAnodyne i) {π : B ⟶ S} {π' : B' ⟶ S}
    (h : i ≫ π' = π) : rightAnodyne (map ω i h) := by
  refine rightAnodyne_baseChange_map (fun n j hj σ ↦ ?_) hi h
  refine rightAnodyne_map_of_preimage ω Λ[n + 1, j] σ ?_
  let E := complex ω σ
  let pr : (E : SSet.{u}) ⟶ Δ[n + 1] := E.ι ≫ fst _ _
  let h' : (E : SSet.{u}) ⊗ Δ[1] ⟶ S := pr ▷ Δ[1] ≫ hornPush j ≫ σ
  obtain ⟨Φ, hΦ₀, hΦ⟩ := hω (E.ι ≫ snd _ _) h' (by
    rw [ι₀_comp_assoc, reassoc_of% (ι₀_hornPush.{u} j)]
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2)
  refine rightAnodyne_of_deformation _
    (Subcomplex.lift (lift (pr ▷ Δ[1] ≫ hornPush j) Φ) (by
      rintro m - ⟨z, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m) z).symm)) ?_ ?_
  · rw [← cancel_mono E.ι, Category.assoc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      change ι₀ ≫ pr ▷ Δ[1] ≫ hornPush j = pr
      rw [ι₀_comp_assoc, ι₀_hornPush, Category.comp_id]
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      exact hΦ₀
  · rintro m ⟨z, e⟩ hz
    refine horn_unionProd_le_preimage_hornPush hj m
      (a := ((pr.app m z, e) : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj m)) ?_
    rcases hz with ⟨-, he⟩ | ⟨hz, -⟩
    exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hz, trivial⟩]

/-- The map to the point of a simplicial set followed by a weak equivalence to another. -/
theorem isWeakEquivalence_toPt_iff_of_map {A B : SSet.{u}} (g : A ⟶ B)
    (hg : Canon.IsWeakEquivalence g) :
    Canon.IsWeakEquivalence (toPt_o A) ↔ Canon.IsWeakEquivalence (toPt_o B) := by
  rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o A) (g ≫ toPt_o B)]
  exact Canon.IsWeakEquivalence.comp_iff_right hg

/-- For a factorisation of `f` as a right anodyne map and a right fibration, the base change of `f`
along a map lifting homotopies from a contractible source is weakly contractible exactly when
the fibre of the fibration over the image of the centre is. -/
theorem isWeakEquivalence_toPt_complex_iff
    (hω : ∀ {P : SSet.{u}} (φ : P ⟶ W) (h : P ⊗ Δ[1] ⟶ S), ι₀ ≫ h = φ ≫ ω →
      ∃ Φ : P ⊗ Δ[1] ⟶ W, ι₀ ≫ Φ = φ ∧ Φ ≫ ω = h)
    {b₀ : (Δ[0] : SSet.{u}) ⟶ W} {s : (Δ[0] : SSet.{u}) ⟶ S} (hb : b₀ ≫ ω = s)
    {c : W ⊗ Δ[1] ⟶ W} (hc₀ : ι₀ ≫ c = toPt_o W ≫ b₀) (hc₁ : ι₁ ≫ c = 𝟙 W)
    (hc : b₀ ▷ Δ[1] ≫ c = fst _ _ ≫ b₀)
    {f : C ⟶ S} {i : C ⟶ Z} {q : Z ⟶ S} (hi : rightAnodyne i) (hq : IsRightFibration_o q)
    (hiq : i ≫ q = f) :
    Canon.IsWeakEquivalence (toPt_o (complex ω f : SSet.{u})) ↔
      Canon.IsWeakEquivalence (toPt_o (vertexFibre q s : SSet.{u})) :=
  (isWeakEquivalence_toPt_iff_of_map (map ω i hiq) (Canon.IsWeakEquivalence.of_anodyne
    (anodyneExtensions_of_rightAnodyne (rightAnodyne_map_of_lifting ω hω hi hiq)))).trans
  (isWeakEquivalence_toPt_iff_of_map (fibreInclusion ω hb q)
    (isWeakEquivalence_fibreInclusion ω hb hc₀ hc₁ hc hq)).symm

end SSet.baseChange

open SSet

namespace InfinityCat.KanExtensions

variable {A B D : SSet.{u}}

/-- The opposite of a cylinder is a cylinder. -/
instance isIso_opCylinder (A : SSet.{u}) : IsIso (opCylinder A) := by
  have : IsIso (opTensor A Δ[1]) :=
    have : ∀ m, IsIso ((opTensor A Δ[1]).app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun p q h ↦ by
        have h' := congrArg opObjEquiv h
        exact Prod.ext (opObjEquiv.injective (congrArg Prod.fst h'))
          (opObjEquiv.injective (congrArg Prod.snd h')),
      fun z ↦ ⟨(opObjEquiv.symm (opObjEquiv z).1, opObjEquiv.symm (opObjEquiv z).2), rfl⟩⟩
    NatIso.isIso_of_isIso_app _
  rw [opCylinder]
  infer_instance

/-- The comparison of cylinders on opposites is natural. -/
theorem opCylinder_natural (g : A ⟶ B) :
    opFunctor.map g ▷ Δ[1] ≫ opCylinder B = opCylinder A ≫ opFunctor.map (g ▷ Δ[1]) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The projection of the slice under a vertex is the opposite of that of the slice over it in
the opposite. -/
theorem sliceUnder_iso_hom_forget (d : D _⦋0⦌) :
    (SliceUnderVertexBridge.iso d).hom ≫ overVertex.forget _ =
      opFunctor.map (InfinityFoundations.sliceUnderVertexForget d) :=
  SliceUnderVertexBridge.iso_hom_forget d _ fun n η t ↦ by
    obtain rfl : t = Limits.Types.terminalIso.inv PUnit.unit :=
      Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    exact Functor.map_id_apply (Export.SliceOverVertexBridge.aug D) (op (WithInitial.of n)) _

/-- The deformation of the slice over a vertex keeps its centre. -/
theorem const_collapse (x : D _⦋0⦌) :
    (SSet.const (overVertex.idVertex x) : A ⟶ overVertex x) ▷ Δ[1] ≫ overVertex.collapse x =
      SSet.const (overVertex.idVertex x) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  change D.map _ (D.map _ (D.map _ x)) = D.map _ (D.map _ x)
  simp only [← Functor.map_comp_apply]
  exact congrArg (fun g ↦ D.map g x)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

attribute [local instance] SSet.opFunctor_isEquivalence

variable [Quasicategory D]

/-- The projection of the slice under a vertex lifts homotopies from the start. -/
theorem exists_lift_sliceUnderVertex (d : D _⦋0⦌) {P : SSet.{u}} (φ : P ⟶ sliceUnderVertex d)
    (h : P ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = φ ≫ InfinityFoundations.sliceUnderVertexForget d) :
    ∃ Φ : P ⊗ Δ[1] ⟶ sliceUnderVertex d,
      ι₀ ≫ Φ = φ ∧ Φ ≫ InfinityFoundations.sliceUnderVertexForget d = h := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  let e := SliceUnderVertexBridge.iso d
  obtain ⟨L, hL, -, hL₁⟩ := exists_homotopy_lift
    (altSliceOver.isRightFibration_overVertex (opObjEquiv.symm d : D.op _⦋0⦌))
    (⊥ : P.op.Subcomplex).ι (opCylinder P ≫ opFunctor.map h) altSliceOver.ofEmpty
    (opFunctor.map φ ≫ e.hom)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.1.2.elim)
    (by rw [Category.assoc, sliceUnder_iso_hom_forget, ← Category.assoc ι₁, ι₁_opCylinder,
      ← Functor.map_comp, ← Functor.map_comp, h₀])
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.elim)
  have hp : e.inv ≫ opFunctor.map (InfinityFoundations.sliceUnderVertexForget d) =
      overVertex.forget _ := by
    rw [← sliceUnder_iso_hom_forget, e.inv_hom_id_assoc]
  refine ⟨opFunctor.preimage (inv (opCylinder P) ≫ L ≫ e.inv), opFunctor.map_injective ?_,
    opFunctor.map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage, ← ι₁_opCylinder, Category.assoc,
      IsIso.hom_inv_id_assoc, reassoc_of% hL₁, e.hom_inv_id, Category.comp_id]
  · rw [Functor.map_comp, Functor.map_preimage, Category.assoc, Category.assoc, hp, hL,
      IsIso.inv_hom_id_assoc]

omit [Quasicategory D] in
/-- The slice under a vertex contracts along the interval to a point over that vertex, which it
keeps. -/
theorem exists_contraction_sliceUnderVertex (d : D _⦋0⦌) :
    ∃ (b₀ : (Δ[0] : SSet.{u}) ⟶ sliceUnderVertex d)
      (c : sliceUnderVertex d ⊗ Δ[1] ⟶ sliceUnderVertex d),
      b₀ ≫ InfinityFoundations.sliceUnderVertexForget d = yonedaEquiv.symm d ∧
        ι₀ ≫ c = toPt_o _ ≫ b₀ ∧ ι₁ ≫ c = 𝟙 _ ∧ b₀ ▷ Δ[1] ≫ c = fst _ _ ≫ b₀ := by
  let x : D.op _⦋0⦌ := opObjEquiv.symm d
  let e := SliceUnderVertexBridge.iso d
  let v : (sliceUnderVertex d) _⦋0⦌ := opObjEquiv (e.inv.app _ (overVertex.idVertex x))
  let c : sliceUnderVertex d ⊗ Δ[1] ⟶ sliceUnderVertex d := opFunctor.preimage
    (inv (opCylinder _) ≫ e.hom ▷ Δ[1] ≫ overVertex.collapse x ≫ e.inv)
  have hc : opFunctor.map c =
      inv (opCylinder _) ≫ e.hom ▷ Δ[1] ≫ overVertex.collapse x ≫ e.inv :=
    Functor.map_preimage _ _
  have hv : ∀ (Y : SSet.{u}), opFunctor.map (SSet.const v : Y ⟶ _) =
      SSet.const (overVertex.idVertex x) ≫ e.inv := fun Y ↦ by
    rw [opFunctor_map_const, const_comp]
    exact congrArg SSet.const (Equiv.symm_apply_apply _ _)
  refine ⟨SSet.const v, c, opFunctor.map_injective ?_, opFunctor.map_injective ?_,
    opFunctor.map_injective ?_, opFunctor.map_injective ?_⟩
  · rw [Functor.map_comp, hv, InfinityFoundations.yonedaEquiv_symm_vertex, opFunctor_map_const,
      ← sliceUnder_iso_hom_forget, Category.assoc, e.inv_hom_id_assoc, const_comp,
      overVertex.forget_idVertex]
  · rw [comp_const, hv, Functor.map_comp, hc, ← ι₁_opCylinder, Category.assoc,
      IsIso.hom_inv_id_assoc, ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_collapse x),
      ← Category.assoc, comp_const]
  · rw [opFunctor.map_id, Functor.map_comp, hc, ← ι₀_opCylinder, Category.assoc,
      IsIso.hom_inv_id_assoc, ι₀_comp_assoc, reassoc_of% (altSliceOver.ι₀_collapse x),
      e.hom_inv_id]
  · rw [comp_const, hv, Functor.map_comp, hc, ← cancel_epi (opCylinder _),
      ← reassoc_of% opCylinder_natural, IsIso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hv,
      Category.assoc, e.inv_hom_id, Category.comp_id, reassoc_of% (const_collapse x),
      ← Category.assoc, comp_const]

end InfinityCat.KanExtensions
