/-
Fillers along trivial cofibrations and homotopies of paths relative to their ends.
-/
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.TangleGeneral.Fibration.Anodyne

/-!
# Fillers along trivial cofibrations

Lifts against a fibration are determined on a trivial cofibration, also on products with a pair.
So two families of paths in a Kan complex with the same ends, which agree on a trivial
cofibration, are homotopic relative to their ends, and in a family of squares two sides may be
replaced by paths homotopic to them in this way.

## Main results

* `HigherCat.exists_lift_tensor_of_trivialCofibration`: **lifts on products.**
* `HigherCat.exists_homotopy_rel_ends`: **paths which agree on a trivial cofibration.**
* `HigherCat.exists_replaced_sides`: **sides of squares replaced.**
-/

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Limits Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherCat

variable {A B K K' E Z S W : SSet.{u}}

/-- **Lifts on products**: a lifting problem against a fibration with values given on the product
with a trivial cofibration and on that with a part has a solution. -/
theorem exists_lift_tensor_of_trivialCofibration {p : E ⟶ Z} [Fibration p] (j : A ⟶ B) [Mono j]
    (hj : IsWeakEquivalence j) (k : K' ⟶ K) [Mono k] (H : K ⊗ B ⟶ Z) (u : K ⊗ A ⟶ E)
    (v : K' ⊗ B ⟶ E) (huv : k ▷ A ≫ u = K' ◁ j ≫ v) (hu : u ≫ p = K ◁ j ≫ H)
    (hv : v ≫ p = k ▷ B ≫ H) :
    ∃ G : K ⊗ B ⟶ E, G ≫ p = H ∧ K ◁ j ≫ G = u ∧ k ▷ B ≫ G = v := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) k j
  let d : sq.pt ⟶ E := sq.isPushout.desc u v huv
  have hd : CommSq d sq.ι p H := by
    refine ⟨sq.isPushout.hom_ext ?_ ?_⟩
    · rw [sq.isPushout.inl_desc_assoc, hu, Functor.PushoutObjObj.inl_ι_assoc]
      rfl
    · rw [sq.isPushout.inr_desc_assoc, hv, Functor.PushoutObjObj.inr_ι_assoc]
      rfl
  have : HasLiftingProperty sq.ι p :=
    SSet.anodyneExtensions_pushoutObjObjι sq
      (TangleGeneral.anodyneExtensions_of_isWeakEquivalence hj) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  refine ⟨hd.lift, hd.fac_right, ?_, ?_⟩
  · have h := congrArg (sq.inl ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    exact h.trans (sq.isPushout.inl_desc _ _ _)
  · have h := congrArg (sq.inr ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
    exact h.trans (sq.isPushout.inr_desc _ _ _)

/-- The two ends of families of paths. -/
abbrev pathEnds (Z : SSet.{u}) : pathSpace Z ⟶ Z ⊗ Z :=
  lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)

/-- **Paths which agree on a trivial cofibration** and have the same ends are homotopic relative
to their ends. -/
theorem exists_homotopy_rel_ends [SSet.KanComplex Z] (j : A ⟶ B) [Mono j]
    (hj : IsWeakEquivalence j) (p q : B ⟶ pathSpace Z) (hpq : j ≫ p = j ≫ q)
    (he : p ≫ pathEnds Z = q ≫ pathEnds Z) :
    ∃ M : (Δ[1] : SSet.{u}) ⊗ B ⟶ pathSpace Z, pathSpace.incl B 0 ≫ M = p ∧
      pathSpace.incl B 1 ≫ M = q ∧ M ≫ pathEnds Z = snd _ _ ≫ p ≫ pathEnds Z := by
  have : Fibration (pathEnds Z) := fibration_lift_pathSpace_ev Z
  let b := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hk' : ∀ v, pathSpace.incl B v ≫ snd (Δ[1] : SSet.{u}) B = 𝟙 B := fun v ↦
    CartesianMonoidalCategory.lift_snd _ _
  have huv : b ▷ A ≫ snd (Δ[1] : SSet.{u}) A ≫ j ≫ p =
      (∂Δ[1] : SSet.{u}) ◁ j ≫ boundaryOneTensorDesc p q := by
    rw [whiskerLeft_boundaryOneTensorDesc, boundary_ι_whiskerRight_comp, ← hpq]
    simp [pathSpace.incl]
  have hv : boundaryOneTensorDesc p q ≫ pathEnds Z =
      b ▷ B ≫ snd (Δ[1] : SSet.{u}) B ≫ p ≫ pathEnds Z := by
    rw [boundary_ι_whiskerRight_comp, FusionFieldTheory.boundaryOneTensorDesc_comp,
      reassoc_of% (hk' 0), reassoc_of% (hk' 1), he]
  obtain ⟨M, hM, -, hk⟩ := exists_lift_tensor_of_trivialCofibration (p := pathEnds Z) j hj b
    (snd _ _ ≫ p ≫ pathEnds Z) (snd _ _ ≫ j ≫ p) (boundaryOneTensorDesc p q) huv
    (by rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc, Category.assoc, Category.assoc]) hv
  exact ⟨M, (incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hk).1,
    (incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hk).2, hM⟩

/-- The end of a parameter of families over the interval. -/
theorem ι₀_comp_braiding : SSet.ι₀ ≫ (β_ W (Δ[1] : SSet.{u})).hom = pathSpace.incl W 0 := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.ι₀, pathSpace.incl]

/-- The other end. -/
theorem ι₁_comp_braiding : SSet.ι₁ ≫ (β_ W (Δ[1] : SSet.{u})).hom = pathSpace.incl W 1 := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.ι₁, pathSpace.incl]

/-- **Sides of squares replaced**: a family of squares whose sides at the ends of the parameter
are moved over fixed ends has a family with the moved sides and the same ends, homotopic to it
over the ends along the moves of the sides. -/
theorem exists_replaced_sides {p : E ⟶ Z} [Fibration p] (θ : (Δ[1] : SSet.{u}) ⊗ W ⟶ E)
    (k : Fin 2 → ((Δ[1] : SSet.{u}) ⊗ W ⟶ E))
    (hk : ∀ v, pathSpace.incl W 0 ≫ k v = pathSpace.incl W v ≫ θ)
    (hp : ∀ v, k v ≫ p = snd _ _ ≫ pathSpace.incl W v ≫ θ ≫ p) :
    ∃ θ' : (Δ[1] : SSet.{u}) ⊗ W ⟶ E,
      (∀ v, pathSpace.incl W v ≫ θ' = pathSpace.incl W 1 ≫ k v) ∧ θ' ≫ p = θ ≫ p ∧
        ∃ G : ((Δ[1] : SSet.{u}) ⊗ W) ⊗ (Δ[1] : SSet.{u}) ⟶ E, G ≫ p = fst _ _ ≫ θ ≫ p ∧
          SSet.ι₀ ≫ G = θ ∧ SSet.ι₁ ≫ G = θ' ∧
            ∀ v, pathSpace.incl W v ▷ (Δ[1] : SSet.{u}) ≫ G =
              (β_ W (Δ[1] : SSet.{u})).hom ≫ k v := by
  let b := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have : Mono (b ▷ W) := ⟨fun {V} g g' h ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono b).1 (by simpa using congrArg (· ≫ fst (Δ[1] : SSet.{u}) W) h))
    (by simpa using congrArg (· ≫ snd (Δ[1] : SSet.{u}) W) h)⟩
  -- the two homotopies as one on the boundary times the interval
  let top : ((∂Δ[1] : SSet.{u}) ⊗ W) ⊗ (Δ[1] : SSet.{u}) ⟶ E :=
    (α_ _ _ _).hom ≫ boundaryOneTensorDesc ((β_ W (Δ[1] : SSet.{u})).hom ≫ k 0)
      ((β_ W (Δ[1] : SSet.{u})).hom ≫ k 1)
  let e : (∂Δ[1] : SSet.{u}) ⊗ W ⟶ ((∂Δ[1] : SSet.{u}) ⊗ W) ⊗ (Δ[1] : SSet.{u}) :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
  have he : e ≫ (α_ _ _ _).hom = (∂Δ[1] : SSet.{u}) ◁ SSet.ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [e, SSet.ι₀]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [e, SSet.ι₀, SSet.comp_const]
  have htop : top ≫ p = (b ▷ W) ▷ (Δ[1] : SSet.{u}) ≫ fst _ _ ≫ θ ≫ p := by
    have h : ∀ v : Fin 2, (β_ W (Δ[1] : SSet.{u})).hom ≫ k v ≫ p =
        fst _ _ ≫ pathSpace.incl W v ≫ θ ≫ p := fun v ↦ by simp [hp]
    have e₁ : (b ▷ W) ▷ (Δ[1] : SSet.{u}) = (α_ _ _ _).hom ≫
        b ▷ (W ⊗ (Δ[1] : SSet.{u})) ≫ (α_ _ _ _).inv := by simp
    rw [e₁]
    simp only [top, Category.assoc]
    refine congrArg ((α_ _ _ _).hom ≫ ·) ?_
    rw [FusionFieldTheory.boundaryOneTensorDesc_comp, boundary_ι_whiskerRight_comp,
      Category.assoc, Category.assoc, h 0, h 1]
    congr 1
  have he₀ : b ▷ W ≫ θ = e ≫ top := by
    rw [boundary_ι_whiskerRight_comp]
    simp only [top, reassoc_of% he, whiskerLeft_boundaryOneTensorDesc]
    rw [← Category.assoc SSet.ι₀, ι₀_comp_braiding, ← Category.assoc SSet.ι₀, ι₀_comp_braiding,
      hk, hk]
  obtain ⟨G, hG, hj, hl⟩ := exists_lift_cylinder_of_mono (b ▷ W) (p := p) (fst _ _ ≫ θ ≫ p) top 0 θ
    htop (by simp) he₀
  refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G, fun v ↦ ?_, ?_,
    G, hG, hl, rfl, fun v ↦ ?_⟩
  · let e₁ : (∂Δ[1] : SSet.{u}) ⊗ W ⟶ ((∂Δ[1] : SSet.{u}) ⊗ W) ⊗ (Δ[1] : SSet.{u}) :=
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
    have h₁ : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ W ≫
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G) =
          boundaryOneTensorDesc (pathSpace.incl W 1 ≫ k 0) (pathSpace.incl W 1 ≫ k 1) := by
      rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hj]
      have he₁ : e₁ ≫ (α_ _ _ _).hom = (∂Δ[1] : SSet.{u}) ◁ SSet.ι₁ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [e₁, SSet.ι₁]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          simp [e₁, SSet.ι₁, SSet.comp_const]
      rw [reassoc_of% he₁, whiskerLeft_boundaryOneTensorDesc, ← Category.assoc SSet.ι₁,
        ι₁_comp_braiding, ← Category.assoc SSet.ι₁, ι₁_comp_braiding]
    fin_cases v
    exacts [(incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h₁).1,
      (incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h₁).2]
  · rw [Category.assoc, hG, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · have h₂ : b ▷ (W ⊗ (Δ[1] : SSet.{u})) ≫ (α_ _ _ _).inv ≫ G =
        boundaryOneTensorDesc ((β_ W (Δ[1] : SSet.{u})).hom ≫ k 0)
          ((β_ W (Δ[1] : SSet.{u})).hom ≫ k 1) := by
      have h := congrArg ((α_ _ _ _).inv ≫ ·) hj
      simp only [top, Iso.inv_hom_id_assoc] at h
      refine Eq.trans ?_ h
      simp
    have hv : ∀ v, pathSpace.incl W v ▷ (Δ[1] : SSet.{u}) =
        pathSpace.incl (W ⊗ (Δ[1] : SSet.{u})) v ≫ (α_ _ _ _).inv := fun v ↦ by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          simp [pathSpace.incl, SSet.comp_const]
      · simp [pathSpace.incl]
    rw [hv, Category.assoc]
    fin_cases v
    exacts [(incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h₂).1,
      (incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h₂).2]

end HigherCat
