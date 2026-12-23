import Canon.AlgebraicTopology.Quasicategory.Stable.Ind

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet.StableIndWidening.BousfieldLocalization

theorem nonempty_of_trivialFibrations {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty (Y _⦋0⦌) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit Y) (toUnit Δ[0]) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

theorem not_isCocomplete_nerveInt : ¬ IsCocomplete.{w} (nerve (ULift.{u} ℤ)) := fun h => by
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet
  have hK : ∀ n, IsEmpty (K.obj n) := fun n => ⟨fun x => x.2⟩
  let p : K ⟶ nerve (ULift.{u} ℤ) :=
    { app n := TypeCat.ofHom fun x => (hK n).elim x
      naturality _ _ _ := by ext x; exact (hK _).elim x }
  obtain ⟨c, hc⟩ := h K (fun n => by have := hK n; infer_instance) p
  have hu : ∀ (Z Y : SSet.{u}) (f g : Z ⟶ (ihom K).obj Y), f = g := fun Z Y f g => by
    apply ((ihom.adjunction K).homEquiv Z Y).symm.injective
    ext n x
    exact (hK n).elim x.1
  let n : ULift.{u} ℤ := (coconeApex c).obj 0
  let m : (nerve (ULift.{u} ℤ)) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (n.down - 1))
  let v : Δ[0] ⟶ coconeSpace p := pullback.lift (((ihom.adjunction K).homEquiv _ _)
      { app k := TypeCat.ofHom fun x => (hK k).elim x.1
        naturality _ _ _ := by ext x; exact (hK _).elim x.1 }) (yonedaEquiv.symm m)
    (CartesianMonoidalCategory.hom_ext _ _ (hu _ _ _ _) (hu _ _ _ _))
  have hv : coconeApex (yonedaEquiv v) = m := by
    rw [coconeApex, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  obtain ⟨x⟩ := nonempty_of_trivialFibrations (hc (yonedaEquiv v))
  obtain ⟨e, h₁, h₀⟩ := exists_edge_of_homSpace x
  let e' : (nerve (ULift.{u} ℤ)) _⦋1⦌ :=
    (pullback.snd _ _ : coconeSpace p ⟶ nerve (ULift.{u} ℤ)).app _ e
  have hle : e'.obj 0 ≤ e'.obj 1 := leOfHom (e'.map' 0 1)
  have k₀ : e'.obj 0 = n := by
    have hδ := δ_naturality_apply (pullback.snd _ _ : coconeSpace p ⟶ nerve (ULift.{u} ℤ)) 1 e
    rw [h₁] at hδ
    exact (congrArg (fun y : (nerve (ULift.{u} ℤ)) _⦋0⦌ => y.obj 0) hδ).symm
  have k₁ : e'.obj 1 = ULift.up (n.down - 1) := by
    have hδ := δ_naturality_apply (pullback.snd _ _ : coconeSpace p ⟶ nerve (ULift.{u} ℤ)) 0 e
    rw [h₀] at hδ
    have hδ' := congrArg (fun y : (nerve (ULift.{u} ℤ)) _⦋0⦌ => y.obj 0) hδ
    exact hδ'.symm.trans (congrArg (fun y : (nerve (ULift.{u} ℤ)) _⦋0⦌ => y.obj 0) hv)
  rw [k₀, k₁] at hle
  have hle' : n.down ≤ n.down - 1 := hle
  omega

theorem isBousfieldLocalization_id_nerveInt :
    IsBousfieldLocalization (𝟙 (⟨nerve (ULift.{u} ℤ), inferInstance⟩ : QCat.{u})) :=
  ⟨𝟙 _, Bicategory.Adjunction.id _, by dsimp [Bicategory.Adjunction.id]; infer_instance⟩

theorem not_isPresentable_nerveInt : ¬ IsPresentable.{w} (nerve (ULift.{u} ℤ)) :=
  fun h => not_isCocomplete_nerveInt h.2.1

end SSet.StableIndWidening.BousfieldLocalization
