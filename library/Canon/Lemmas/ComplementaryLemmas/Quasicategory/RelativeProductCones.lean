import Canon.Lemmas.Checks.InfinityCat.RelativeProductStars
import Canon.Lemmas.FurtherTheory.ProductTensor.DiscreteFamily
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Limits.FibreLimits
import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Products in a fibre product of quasicategories

Let `D = E ×_S T` for an inner fibration `p : E ⟶ S`.  A cone on a finite family in `D` is a product
when its image in `T` is a product and its edges in `E` exhibit their source as a `p`-product.  In
the same way an object of `D` is initial when it is initial in `T` and initial over `p` in `E`.

See more: Lurie, *Higher topos theory*, Section 4.3.1.

## Main results

* `ComplementaryLemmas.isFinalCone_of_isRelativeProduct`: products in a fibre product.
* `ComplementaryLemmas.isStronglyInitial_of_isPullback`: initial objects of a fibre product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.DiscreteDiagram
open FurtherTheory.DiscreteDiagram (cylinder)

noncomputable section

namespace ComplementaryLemmas

section Members

variable {I : Type u} {X Y C : SSet.{u}}

/-- The inclusion of a member into a family of homotopies. -/
abbrev memberAt (i : (sset I) _⦋0⦌) (X : SSet.{u}) : Δ[1] ⊗ X ⟶ (sset I ⊗ X) ⊗ Δ[1] :=
  lift (lift (SSet.const i) (snd _ _)) (fst _ _)

/-- The members of the family given by homotopies. -/
@[reassoc]
theorem memberAt_cylinder (f : I → (Δ[1] ⊗ X ⟶ C)) (i : (sset I) _⦋0⦌) :
    memberAt i X ≫ cylinder (fun j => (β_ X Δ[1]).hom ≫ f j) = f i := by
  ext d q
  rfl

/-- Families of homotopies are equal if their members are. -/
theorem hom_ext_memberAt {f f' : (sset I ⊗ X) ⊗ Δ[1] ⟶ C}
    (h : ∀ i : (sset I) _⦋0⦌, memberAt i X ≫ f = memberAt i X ≫ f') : f = f' := by
  ext d ⟨⟨i, z⟩, t⟩
  exact congrArg (fun φ : Δ[1] ⊗ X ⟶ C => φ.app d (t, z)) (h i)

/-- The member of a restricted family. -/
@[reassoc]
theorem whiskerLeft_memberAt (i : (sset I) _⦋0⦌) (f : X ⟶ Y) :
    Δ[1] ◁ f ≫ memberAt i Y = memberAt i X ≫ (sset I ◁ f) ▷ Δ[1] := by
  ext d q <;> rfl

/-- The start of a member. -/
@[reassoc]
theorem lift_zero_memberAt (i : (sset I) _⦋0⦌) (X : SSet.{u}) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫ memberAt i X =
      lift (SSet.const i) (𝟙 X) ≫ ι₀ := by
  ext d q <;> rfl

/-- The end of a member. -/
@[reassoc]
theorem lift_one_memberAt (i : (sset I) _⦋0⦌) (X : SSet.{u}) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) ≫ memberAt i X =
      lift (SSet.const i) (𝟙 X) ≫ ι₁ := by
  ext d q <;> rfl

/-- The edge of a member at a vertex. -/
@[reassoc]
theorem lift_id_memberAt (i : (sset I) _⦋0⦌) (z : X _⦋0⦌) :
    lift (𝟙 Δ[1]) (SSet.const z) ≫ memberAt i X =
      lift (SSet.const i) (𝟙 Δ[1]) ≫ lift (𝟙 (sset I)) (SSet.const z) ▷ Δ[1] := by
  ext d q <;> rfl

end Members

variable {D E S T : SSet.{u}} {a : D ⟶ E} {b : D ⟶ T} {p : E ⟶ S} {g : T ⟶ S}

/-- **Products in a fibre product.**  A cone in `E ×_S T` is a product if its image in `T` is a
product and its edges in `E` exhibit their source as a product relative to `E ⟶ S`. -/
theorem isFinalCone_of_isRelativeProduct [InnerFibration p] (sq : IsPullback a b p g) {m : ℕ}
    {h : sset (ULift.{u} (Fin m)) ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌} {y : ULift.{u} (Fin m) → D _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = hom y)
    (hT : IsFinalCone (h ≫ b) (b.app _ x))
    (hE : IsRelativeProduct p (a.app _ x) fun i =>
      a.app _ (MapEdge.component h h₀ h₁ ⟨i⟩).edge) :
    IsFinalCone h x := by
  intro k G e G₀ G₁ Gz ex
  obtain ⟨F, w, hF, hw, hF₀, hF₁⟩ := hT k (G ≫ b) (e ≫ b)
    (by rw [reassoc_of% G₀]) (by rw [reassoc_of% G₁]) (by rw [reassoc_of% Gz])
    (by rw [NatTrans.comp_app_apply, ex])
  have hy (i : (sset (ULift.{u} (Fin m))) _⦋0⦌) {X C : SSet.{u}} (f : D ⟶ C) :
      lift (SSet.const i) (𝟙 X) ≫ fst _ _ ≫ ι₁ ≫ h ≫ f = SSet.const (f.app _ (y i)) := by
    rw [lift_fst_assoc, reassoc_of% h₁, const_comp]
    exact congrArg (fun z => SSet.const (f.app _ z)) (hom_app_zero y i)
  obtain ⟨ω, l, hω, hωp, hl⟩ := Checks.RelativeProductStars.exists_joint_lift (p := p) (m := m)
    (k := k) (c := e ≫ a) (v₀ := w ≫ g) (by rw [Category.assoc, sq.w, reassoc_of% hw])
    (a := fun i => memberAt (I := ULift.{u} (Fin m)) ⟨i⟩ _ ≫ G ≫ a)
    (b := fun i => SSet.const (a.app _ (y ⟨i⟩)))
    (v := fun i => memberAt (I := ULift.{u} (Fin m)) ⟨i⟩ _ ≫ F ≫ g)
    (fun i => by
      rw [lift_zero_memberAt_assoc, reassoc_of% G₀, lift_snd_assoc, Category.id_comp])
    (fun i => by
      rw [lift_one_memberAt_assoc, reassoc_of% G₁, comp_const, hy])
    (fun i => by
      rw [whiskerLeft_memberAt_assoc, reassoc_of% hF, Category.assoc, Category.assoc, sq.w])
    (fun i => by
      rw [lift_one_memberAt_assoc, reassoc_of% hF₁, ← sq.w]
      exact (const_comp _ _).trans (hy _ (a ≫ p)).symm)
    (fun i => by
      rw [lift_zero_memberAt_assoc, reassoc_of% hF₀, lift_snd_assoc, Category.id_comp]) (by
      have hz : (e ≫ a).app _ (boundaryVertex k (Fin.last (k + 1))) = a.app _ x :=
        congrArg (a.app _) ex
      rw [hz]
      refine (congrArg (IsRelativeProduct p _) (funext fun i => ?_)).mpr hE
      rw [lift_id_memberAt_assoc, reassoc_of% Gz, ← Category.assoc]
      exact SSet.yonedaEquiv_comp _ _)
  obtain ⟨L, hL⟩ : ∃ L : (sset (ULift.{u} (Fin m)) ⊗ Δ[k + 1]) ⊗ Δ[1] ⟶ E,
      ∀ i : ULift.{u} (Fin m), memberAt i _ ≫ L = l i.down := ⟨_, memberAt_cylinder _⟩
  have hLp : L ≫ p = F ≫ g := hom_ext_memberAt fun i => by
    rw [reassoc_of% (hL i), (hl i.down).2.2.2]
    rfl
  refine ⟨sq.lift L F hLp, sq.lift ω w hωp, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_,
    sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst]
    refine hom_ext_memberAt fun i => ?_
    rw [← whiskerLeft_memberAt_assoc, hL, (hl i.down).1]
    rfl
  · rw [Category.assoc, sq.lift_snd, hF]
  · rw [Category.assoc, sq.lift_fst, hω]
  · rw [Category.assoc, sq.lift_snd, hw]
  · rw [Category.assoc, sq.lift_fst, Category.assoc, sq.lift_fst]
    refine cylinder_ext fun i => ?_
    rw [← lift_zero_memberAt_assoc, hL, (hl i.down).2.1, lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, sq.lift_snd, Category.assoc, sq.lift_snd, hF₀]
  · rw [Category.assoc, sq.lift_fst]
    refine cylinder_ext fun i => ?_
    rw [← lift_one_memberAt_assoc, hL, (hl i.down).2.2.1]
    simp only [Category.assoc]
    exact (hy i a).symm
  · rw [Category.assoc, sq.lift_snd, hF₁]
    simp only [Category.assoc]

/-- **Initial objects of a fibre product.**  An object of `E ×_S T` is initial if it is initial in
`T` and initial in `E` relative to `E ⟶ S`. -/
theorem isStronglyInitial_of_isPullback (sq : IsPullback a b p g) {x : D _⦋0⦌}
    (hE : IsInitialOver p (a.app _ x)) (hT : IsStronglyInitial (b.app _ x)) :
    IsStronglyInitial x := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hT n (σ ≫ b) (by rw [NatTrans.comp_app_apply, hσ])
  obtain ⟨l, hl, hlp⟩ := hE n (σ ≫ a) (τ ≫ g) (by rw [Category.assoc, sq.w, reassoc_of% hτ])
    (by rw [NatTrans.comp_app_apply, hσ])
  exact ⟨sq.lift l τ hlp, sq.hom_ext (by rw [Category.assoc, sq.lift_fst, hl])
    (by rw [Category.assoc, sq.lift_snd, hτ])⟩

end ComplementaryLemmas

end
