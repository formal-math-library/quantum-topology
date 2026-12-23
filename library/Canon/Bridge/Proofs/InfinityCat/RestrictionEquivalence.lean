/-
Restriction of maps over the nerve of a category, inverted by a parametrised extension.
-/
import Canon.Bridge.Proofs.InfinityCat.LocalizationOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.HomologyTheories.Proofs.Currying.Restriction

/-!
# Restriction inverted by a parametrised extension

Let `f : W ⟶ X` be a map over the nerve of a category and let `P` and `Q` be sets of maps over it
out of `X` and out of `W`, with `f` carrying `P` to `Q`.  If the maps in `Q` extend all at once to
maps in `P`, and families of maps in `P` are determined, up to equivalence over the base, by their
restrictions along `f`, then restriction along `f` is an equivalence from `P` to `Q`.

## Main results

* `InfinityCat.exists_isEquivalence_of_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {W X V S K : SSet.{u}}

/-- Families of maps that are equivalent over the base are naturally equivalent families in a
full simplicial subset of the maps over it. -/
theorem areNaturallyEquivalent_of_uncurry [Quasicategory V] {q : V ⟶ S} [InnerFibration q]
    {g : X ⟶ S} {Q : Set (((ihom X).obj V) _⦋0⦌)}
    {u v : K ⟶ ((fibre ((ihom X).map q) (homVertexEquiv X S g) ⊓
      fullSubcomplex ((ihom X).obj V) Q : ((ihom X).obj V).Subcomplex) : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (uncurry (u ≫ Subcomplex.ι _))
      (uncurry (v ≫ Subcomplex.ι _))) : AreNaturallyEquivalent u v := by
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have hu : uncurry (u ≫ Subcomplex.ι _) ≫ q = fst X K ≫ g := by
    rw [← uncurry_natural_right]
    refine curry_injective ?_
    rw [curry_uncurry, HomologyTheories.curry_fst_comp, Category.assoc]
    change u ≫ (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const]
  refine areNaturallyEquivalent_of_over (curry ((α_ X K Δ[1]).inv ≫ H)) ?_ ?_ ?_ ?_
  · rw [← curry_natural_left, ← curry_uncurry (u ≫ Subcomplex.ι _), ← h₀, ← Category.assoc]
    refine congrArg (fun z => curry (z ≫ H)) ?_
    ext m z <;> rfl
  · rw [← curry_natural_left, ← curry_uncurry (v ≫ Subcomplex.ι _), ← h₁, ← Category.assoc]
    refine congrArg (fun z => curry (z ≫ H)) ?_
    ext m z <;> rfl
  · rw [← curry_natural_right, Category.assoc, hq, hu, ← HomologyTheories.curry_fst_comp]
    refine congrArg curry ?_
    ext m z
    rfl
  · refine HomologyTheories.isInvertibleTransformation_ihom _ ?_
    rw [uncurry_curry, Iso.hom_inv_id_assoc]
    exact hH

variable {C : Type u} [Category.{0} C]

/-- **Restriction inverted by a parametrised extension.** -/
theorem exists_isEquivalence_of_extension {q : V ⟶ nerve C} [InnerFibration q] [Quasicategory V]
    (f : W ⟶ X) (p : X ⟶ nerve C) (P : Set (((ihom X).obj V) _⦋0⦌))
    (Q : Set (((ihom W).obj V) _⦋0⦌))
    (hPQ : ∀ φ : X ⟶ V, φ ≫ q = p → homVertexEquiv X V φ ∈ P →
      homVertexEquiv W V (f ≫ φ) ∈ Q)
    (G : X ⊗ ((fibre ((ihom W).map q) (homVertexEquiv W _ (f ≫ p)) ⊓
        fullSubcomplex ((ihom W).obj V) Q : ((ihom W).obj V).Subcomplex) : SSet.{u}) ⟶ V)
    (hG : G ≫ q = fst _ _ ≫ p)
    (hGP : ∀ t, homVertexEquiv X V (lift (𝟙 X) (SSet.const t) ≫ G) ∈ P)
    (hres : AreNaturallyEquivalentOver q (f ▷ _ ≫ G) (uncurry (Subcomplex.ι _)))
    (huniq : ∀ {K : SSet.{u}} [Quasicategory K] (G₁ G₂ : X ⊗ K ⟶ V),
      G₁ ≫ q = fst _ _ ≫ p → G₂ ≫ q = fst _ _ ≫ p →
      (∀ k, homVertexEquiv X V (lift (𝟙 X) (SSet.const k) ≫ G₁) ∈ P) →
      (∀ k, homVertexEquiv X V (lift (𝟙 X) (SSet.const k) ≫ G₂) ∈ P) →
      AreNaturallyEquivalentOver q (f ▷ K ≫ G₁) (f ▷ K ≫ G₂) →
      AreNaturallyEquivalentOver q G₁ G₂) :
    ∃ R : ((fibre ((ihom X).map q) (homVertexEquiv X _ p) ⊓
          fullSubcomplex ((ihom X).obj V) P : ((ihom X).obj V).Subcomplex) : SSet.{u}) ⟶
        ((fibre ((ihom W).map q) (homVertexEquiv W _ (f ≫ p)) ⊓
          fullSubcomplex ((ihom W).obj V) Q : ((ihom W).obj V).Subcomplex) : SSet.{u}),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre f).app V ∧ IsEquivalence R := by
  let M := fibre ((ihom X).map q) (homVertexEquiv X _ p) ⊓ fullSubcomplex ((ihom X).obj V) P
  let T := fibre ((ihom W).map q) (homVertexEquiv W _ (f ≫ p)) ⊓
    fullSubcomplex ((ihom W).obj V) Q
  have hMι : M.ι ≫ (ihom X).map q = SSet.const (homVertexEquiv X _ p) := by
    change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have hMq : uncurry M.ι ≫ q = fst _ _ ≫ p := by
    rw [← uncurry_natural_right, hMι, ← HomologyTheories.curry_fst_comp, uncurry_curry]
  have hMP : ∀ k, homVertexEquiv X V (lift (𝟙 X) (SSet.const k) ≫ uncurry M.ι) ∈ P := fun k => by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry, Equiv.apply_symm_apply]
    exact (vertex_mem_fullSubcomplex_iff _).1 k.2.2
  have hle : Subcomplex.range (M.ι ≫ (pre f).app V) ≤ T := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun k => ?_)
    · rw [Category.assoc, ← (pre f).naturality, reassoc_of% hMι, SSet.const_comp]
      rfl
    · have h := hPQ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMq).trans
        (lift_fst_assoc _ _ _ |>.trans (Category.id_comp p)))) (hMP k)
      rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry] at h
      change ((pre f).app V).app _ k.1 ∈ Q
      rw [← (homVertexEquiv X V).apply_symm_apply k.1]
      exact h
  let R : (M : SSet.{u}) ⟶ T := Subcomplex.lift _ hle
  have hR : R ≫ T.ι = M.ι ≫ (pre f).app V := Subcomplex.lift_ι _ _
  have hle' : Subcomplex.range (curry G) ≤ M :=
    le_inf (HomologyTheories.range_curry_le_fibre q p G hG) (range_le_fullSubcomplex _ fun t => by
      have h := hGP t
      rw [← uncurry_curry G, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
        Equiv.apply_symm_apply] at h
      exact h)
  let G' : (T : SSet.{u}) ⟶ M := Subcomplex.lift _ hle'
  have hG' : G' ≫ M.ι = curry G := Subcomplex.lift_ι _ _
  have hGR : AreNaturallyEquivalent (G' ≫ R) (𝟙 _) := areNaturallyEquivalent_of_uncurry (by
    rw [Category.id_comp, Category.assoc, hR, reassoc_of% hG', uncurry_natural_left, uncurry_pre,
      whisker_exchange_assoc, ← uncurry_eq, uncurry_curry]
    exact hres)
  have hRG : AreNaturallyEquivalent (R ≫ G') (𝟙 _) := areNaturallyEquivalent_of_uncurry (by
    rw [Category.id_comp, Category.assoc, hG', uncurry_natural_left, uncurry_curry]
    have : Quasicategory (M : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
    refine huniq _ _ ?_ hMq (fun k => ?_) hMP ?_
    · rw [Category.assoc, hG, whiskerLeft_fst_assoc]
    · rw [lift_whiskerLeft_assoc, SSet.const_comp]
      exact hGP _
    · have h := hres.precomp_of_quasicategory (W ◁ R)
      rw [← uncurry_natural_left, hR, uncurry_natural_left, uncurry_pre,
        whisker_exchange_assoc] at h
      rw [uncurry_eq M.ι]
      exact h)
  have : Quasicategory (M : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (T : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  exact ⟨R, hR, inferInstance, inferInstance, G', hRG.symm, hGR⟩

end InfinityCat

end
