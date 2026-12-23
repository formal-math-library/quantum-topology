import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ColimitTransformation

/-!
# Cocones with cone point in a simplicial subset

For a simplicial subset `S` of a simplicial set `X` the cocones in `X` under a diagram whose cone
point lies in `S` form a simplicial subset of the slice.  This file restricts them along maps of the
indexing simplicial sets, and treats the restriction of the cocones under a transformation of
diagrams to the start of the transformation.

## Main definitions and results

* `ComparisonTheorems.CompositeAlgebra.restrictApex`: the restriction.
* `ComparisonTheorems.CompositeAlgebra.hasLiftingProperty_restrictApex_zero`: the restriction to the start
  of a transformation lifts boundaries of simplices when homotopies extend from their start.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat
open InfinityCat.HomInitial (endMap)

variable {K L L' L'' X : SSet.{u}}

/-- Restriction along `f` of the cocones with cone point in a simplicial subset. -/
noncomputable def restrictApex (S : X.Subcomplex) (f : L' ⟶ L) {F : L ⟶ X} {F' : L' ⟶ X}
    (hf : f ≫ F = F') :
    (S.preimage (altSlice.forget F) : SSet.{u}) ⟶ S.preimage (altSlice.forget F') :=
  Subcomplex.lift ((S.preimage (altSlice.forget F)).ι ≫ altSlice.precompOf f hf) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2)

/-- Restrictions along two factorisations of one map have the same composite. -/
theorem restrictApex_comp_comm (S : X.Subcomplex) {f : L' ⟶ L} {g : K ⟶ L'} {f' : L'' ⟶ L}
    {g' : K ⟶ L''} (w : g ≫ f = g' ≫ f') {F : L ⟶ X} {F₁ : L' ⟶ X} {F₂ : L'' ⟶ X} {F₃ : K ⟶ X}
    (hf : f ≫ F = F₁) (hg : g ≫ F₁ = F₃) (hf' : f' ≫ F = F₂) (hg' : g' ≫ F₂ = F₃) :
    restrictApex S f hf ≫ restrictApex S g hg = restrictApex S f' hf' ≫ restrictApex S g' hg' := by
  have h : ∀ (a b : K ⟶ L) (hab : a = b) (ha : a ≫ F = F₃) (hb : b ≫ F = F₃),
      restrictApex S a ha = restrictApex S b hb := by
    rintro a _ rfl _ _
    rfl
  exact h _ _ w (by rw [Category.assoc, hf, hg]) (by rw [Category.assoc, hf', hg'])

/-- A lifting property of the restriction of cocones passes to the cocones with cone point in a
simplicial subset. -/
theorem hasLiftingProperty_restrictApex {P Q : SSet.{u}} (i : P ⟶ Q) (S : X.Subcomplex)
    (f : L' ⟶ L) {F : L ⟶ X} {F' : L' ⟶ X} (hf : f ≫ F = F')
    [HasLiftingProperty i (altSlice.precompOf f hf)] :
    HasLiftingProperty i (restrictApex S f hf) where
  sq_hasLift {a b} sq := by
    have sq' : CommSq (a ≫ Subcomplex.ι _) i (altSlice.precompOf f hf) (b ≫ Subcomplex.ι _) :=
      ⟨by rw [← Category.assoc i, ← sq.w]; rfl⟩
    obtain ⟨l, hl₁, hl₂⟩ : ∃ l, i ≫ l = a ≫ Subcomplex.ι _ ∧
        l ≫ altSlice.precompOf f hf = b ≫ Subcomplex.ι _ :=
      ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
    have hl : Subcomplex.range l ≤ S.preimage (altSlice.forget F) := by
      have e : l ≫ altSlice.forget F = (b ≫ Subcomplex.ι _) ≫ altSlice.forget F' := by
        rw [← hl₂]
        rfl
      rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, e]
      rintro m _ ⟨x, rfl⟩
      exact (b.app m x).2
    refine ⟨⟨⟨Subcomplex.lift l hl, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hl₁]
    · rw [← cancel_mono (Subcomplex.ι _), ← hl₂]
      rfl

/-- Restriction of the cocones under a transformation, with cone point in a simplicial subset, to
the start of the transformation has the lifting property of a trivial fibration as soon as
homotopies extend from their start, over the simplicial subsets of `L ⊗ Δ[n] ⊗ Δ[1]` that come from
boundaries. -/
theorem hasLiftingProperty_restrictApex_zero (S : X.Subcomplex) (W : L ⊗ Δ[1] ⟶ X)
    (hext : ∀ (n : ℕ) (g : Δ[1] ⊗ (((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage
        (snd L Δ[n])).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X)
      (w : (L ⊗ Δ[n]) ⊗ Δ[1] ⟶ X) (v : Δ[n] ⟶ X), Subcomplex.range v ≤ S →
      ι₁ ≫ w = snd _ _ ≫ v →
      (∀ d s z, z.1.2 = endSimplex d 0 → g.app d (s, z) = W.app d (z.1.1.1, s)) →
      (∀ d s z, z.1.2 = endSimplex d 1 → g.app d (s, z) = v.app d z.1.1.2) →
      endMap 0 _ ≫ g = Subcomplex.ι _ ≫ w →
      ∃ l, Δ[1] ◁ Subcomplex.ι _ ≫ l = g ∧ endMap 0 _ ≫ l = w) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (restrictApex S ι₀ (rfl : ι₀ ≫ W = _)) where
  sq_hasLift {s w} sq := by
    obtain ⟨G, u, G₀, G₁, hs⟩ := altSlice.exists_lift_eq (s ≫ Subcomplex.ι _)
    obtain ⟨H, v, H₀, H₁, hw⟩ := altSlice.exists_lift_eq (w ≫ Subcomplex.ι _)
    have e : (s ≫ Subcomplex.ι _) ≫ altSlice.precompOf ι₀ rfl =
        ∂Δ[n].ι ≫ w ≫ Subcomplex.ι _ := by
      rw [← Category.assoc ∂Δ[n].ι, ← sq.w]
      rfl
    rw [← hs, ← hw, altSlice.lift_precompOf, altSlice.comp_lift] at e
    obtain ⟨hGH, rfl⟩ := altSlice.eq_of_lift_eq e
    have hv : Subcomplex.range v ≤ S := by
      rw [← altSlice.lift_forget' H v H₀ H₁, hw]
      rintro m _ ⟨x, rfl⟩
      exact (w.app m x).2
    obtain ⟨g, g₀, g₁, gA⟩ := altSlice.exists_glue_transformation W ∂Δ[n] G v G₀ G₁
    have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
        endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j =>
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
    obtain ⟨l, hl, hle⟩ := hext n g H v hv H₁ g₀ g₁ (by
      ext d ⟨⟨⟨k, b⟩, t⟩, hz⟩
      obtain ht | hb := (Subcomplex.mem_unionProd_iff _ _ _).1 hz
      · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
        · exact (g₀ d (endSimplex d 0) ⟨_, hz⟩ rfl).trans (ConcreteCategory.congr_hom
            (NatTrans.congr_app H₀ d) ((k, b) : (L ⊗ Δ[n] : SSet.{u}).obj d)).symm
        · exact (g₁ d (endSimplex d 0) ⟨_, hz⟩ rfl).trans (ConcreteCategory.congr_hom
            (NatTrans.congr_app H₁ d) ((k, b) : (L ⊗ Δ[n] : SSet.{u}).obj d)).symm
      · exact (gA d (endSimplex d 0) ⟨_, hz⟩ hb).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app hGH d)
          (((k, ⟨b, hb⟩), t) : ((L ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj d)))
    let σ : ((L ⊗ Δ[1]) ⊗ Δ[n]) ⊗ Δ[1] ⟶ Δ[1] ⊗ ((L ⊗ Δ[n]) ⊗ Δ[1]) :=
      CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ snd _ _)
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
          (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)) (snd _ _))
    have key : ∀ d k ε b t (hz : ((k, b), t) ∈
        (((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage (snd L Δ[n])).unionProd
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
        (σ ≫ l).app d (((k, ε), b), t) = g.app d (ε, ⟨((k, b), t), hz⟩) := fun d k ε b t hz =>
      congrArg (fun φ => φ.app d (ε, ⟨((k, b), t), hz⟩)) hl
    have t₀ : ι₀ ≫ σ ≫ l = fst _ _ ≫ W := by
      ext d ⟨⟨k, ε⟩, b⟩
      exact (key d k ε b _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 0)))).trans
        (g₀ d ε ⟨_, _⟩ rfl)
    have t₁ : ι₁ ≫ σ ≫ l = snd _ _ ≫ v := by
      ext d ⟨⟨k, ε⟩, b⟩
      exact (key d k ε b _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 1)))).trans
        (g₁ d ε ⟨_, _⟩ rfl)
    have hT : Subcomplex.range (altSlice.lift (σ ≫ l) v t₀ t₁) ≤
        S.preimage (altSlice.forget W) := by
      rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, altSlice.lift_forget']
      exact hv
    refine ⟨⟨⟨Subcomplex.lift _ hT, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, ← hs,
        altSlice.comp_lift]
      congr 1
      ext d ⟨⟨⟨k, ε⟩, ⟨b, hb⟩⟩, t⟩
      exact (key d k ε b t ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb))).trans
        (gA d ε ⟨_, _⟩ hb)
    · rw [← cancel_mono (Subcomplex.ι _), ← hw]
      refine (altSlice.lift_precompOf ι₀ rfl (σ ≫ l) v t₀ t₁).trans ?_
      congr 1

end ComparisonTheorems.CompositeAlgebra
