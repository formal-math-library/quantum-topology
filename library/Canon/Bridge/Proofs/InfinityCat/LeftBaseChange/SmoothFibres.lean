import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnderSlice
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.Anodyne

/-!
# Fibres of smooth maps and left anodyne maps

Let a map to a quasicategory lift homotopies from the end `0`.  Its fibre over `s` is weakly
equivalent to its base change to the slice over `s`, which contracts onto the identity of `s`.
Since this base change preserves left anodyne maps, a left anodyne map from such a map to a left
fibration is a weak equivalence on every fibre.

## Main results

* `SSet.isWeakEquivalence_fibreMap_of_leftAnodyne`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

/-- A left anodyne map is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_leftAnodyne {X Y : SSet.{u}} {f : X ⟶ Y} (hf : leftAnodyne f) :
    HigherCat.IsWeakEquivalence f := by
  have h : anodyneExtensions f :=
    MorphismProperty.antitone_llp (MorphismProperty.antitone_rlp (by
      rintro _ _ _ ⟨i, -⟩
      exact modelCategoryQuillen.horn_ι_mem_J _ i)) _ hf
  exact fun W _ => HigherCat.HomotopyClass.precomp_bijective_of_anodyneExtensions h W

variable {Z S : SSet.{u}} [Quasicategory S]

/-- The slice over a vertex lifts homotopies from the end `1`. -/
theorem liftsHomotopiesFromOne_overVertex_forget (s : S _⦋0⦌) :
    InfinityCat.LiftsHomotopiesFromOne (overVertex.forget s) := fun B A H g f hg hf hgf => by
  obtain ⟨L, hL, hLA, hL₁⟩ := InfinityCat.exists_homotopy_lift
    (InfinityCat.altSliceOver.isRightFibration_overVertex s) A.ι H g f hg hf hgf.symm
  exact ⟨L, hLA, hL₁, hL⟩

/-- The fibre in the base change to the slice, over the identity of the vertex. -/
noncomputable def toSliceBaseChange (z : Z ⟶ S) (s : S _⦋0⦌) :
    pullback z (SSet.const (X := Δ[0]) s) ⟶
      (baseChange.complex (overVertex.forget s) z : SSet.{u}) :=
  Subcomplex.lift (lift (pullback.fst _ _) (SSet.const (overVertex.idVertex s))) (by
    rintro m _ ⟨x, rfl⟩
    have e : pullback.fst z (SSet.const (X := Δ[0]) s) ≫ z =
        (SSet.const (overVertex.idVertex s) : pullback z (SSet.const (X := Δ[0]) s) ⟶ _) ≫
          overVertex.forget s := by
      rw [pullback.condition, SSet.comp_const, SSet.const_comp, overVertex.forget_idVertex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) x)

omit [Quasicategory S] in
/-- The fibre of a map that lifts homotopies from the end `0` is weakly equivalent to the base
change to the slice. -/
theorem isWeakEquivalence_toSliceBaseChange {z : Z ⟶ S}
    (hz : ∀ {P : SSet.{u}} (φ : P ⟶ Z) (h : P ⊗ Δ[1] ⟶ S), ι₀ ≫ h = φ ≫ z →
      ∃ Φ : P ⊗ Δ[1] ⟶ Z, ι₀ ≫ Φ = φ ∧ Φ ≫ z = h) (s : S _⦋0⦌) :
    HigherCat.IsWeakEquivalence (toSliceBaseChange z s) := by
  let F := pullback z (SSet.const (X := Δ[0]) s)
  let E := baseChange.complex (overVertex.forget s) z
  let j : F ⟶ E := toSliceBaseChange z s
  have hj : j ≫ E.ι = lift (pullback.fst _ _) (SSet.const (overVertex.idVertex s)) :=
    Subcomplex.lift_ι _ _
  let c : (E : SSet.{u}) ⊗ Δ[1] ⟶ overVertex s :=
    (E.ι ≫ snd _ _) ▷ Δ[1] ≫ overVertex.collapse s
  have hc₀ : ι₀ ≫ c = E.ι ≫ snd _ _ := by
    rw [ι₀_comp_assoc, InfinityCat.altSliceOver.ι₀_collapse, Category.comp_id]
  have hc₁ : ι₁ ≫ c = SSet.const (overVertex.idVertex s) := by
    rw [ι₁_comp_assoc, InfinityCat.altSliceOver.ι₁_collapse, SSet.comp_const]
  have hjc : j ▷ Δ[1] ≫ c = SSet.const (overVertex.idVertex s) := by
    rw [← comp_whiskerRight_assoc, ← Category.assoc, hj, lift_snd,
      InfinityCat.KanExtensions.const_collapse]
  obtain ⟨Φ, hΦ₀, hΦ⟩ := hz (E.ι ≫ fst _ _) (c ≫ overVertex.forget s) (by
    rw [reassoc_of% hc₀]
    exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => x.2.symm)
  let p : ∀ X : SSet.{u}, X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from
  let back : (E : SSet.{u}) ⟶ F := pullback.lift (ι₁ ≫ Φ) (p _) (by
    rw [Category.assoc, hΦ, reassoc_of% hc₁, SSet.const_comp, overVertex.forget_idVertex,
      SSet.comp_const])
  let H : (E : SSet.{u}) ⊗ Δ[1] ⟶ E := Subcomplex.lift (lift Φ c) (by
    rintro m _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m) x)
  have hH : H ≫ E.ι = lift Φ c := Subcomplex.lift_ι _ _
  let H' : F ⊗ Δ[1] ⟶ F := pullback.lift (j ▷ Δ[1] ≫ Φ) (p _) (by
    rw [Category.assoc, hΦ, reassoc_of% hjc, SSet.const_comp, overVertex.forget_idVertex,
      SSet.comp_const])
  refine HigherCat.isWeakEquivalence_of_homotopyInverse j back ?_ ?_
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk H' ?_ ?_ (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))).symm
    · change ι₀ ≫ H' = 𝟙 F
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, hΦ₀, ← Category.assoc, hj, lift_fst,
        Category.id_comp]
    · change ι₁ ≫ H' = j ≫ back
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, ι₁_comp_assoc]
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk H ?_ ?_ (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))).symm
    · change ι₀ ≫ H = 𝟙 _
      rw [← cancel_mono E.ι, Category.assoc, hH, comp_lift, hΦ₀, hc₀, Category.id_comp]
      exact lift_comp_fst_snd _
    · change ι₁ ≫ H = back ≫ j
      rw [← cancel_mono E.ι, Category.assoc, Category.assoc, hH, hj, comp_lift, comp_lift, hc₁,
        pullback.lift_fst, SSet.comp_const]

/-- **A left anodyne map from a map that lifts homotopies from the end `0` to a left fibration is a
weak equivalence on the fibres.** -/
theorem isWeakEquivalence_fibreMap_of_leftAnodyne {L : SSet.{u}} {z : Z ⟶ S} {q : L ⟶ S}
    (hz : ∀ {P : SSet.{u}} (φ : P ⟶ Z) (h : P ⊗ Δ[1] ⟶ S), ι₀ ≫ h = φ ≫ z →
      ∃ Φ : P ⊗ Δ[1] ⟶ Z, ι₀ ≫ Φ = φ ∧ Φ ≫ z = h)
    (hq : leftFibrations q) {a : Z ⟶ L} (ha : leftAnodyne a) (h : a ≫ q = z) (s : S _⦋0⦌) :
    HigherCat.IsWeakEquivalence (pullbackFibreMap a h (SSet.const (X := Δ[0]) s)) := by
  have hq' : ∀ {P : SSet.{u}} (φ : P ⟶ L) (H : P ⊗ Δ[1] ⟶ S), ι₀ ≫ H = φ ≫ q →
      ∃ Φ : P ⊗ Δ[1] ⟶ L, ι₀ ≫ Φ = φ ∧ Φ ≫ q = H := fun {P} φ H hφ => by
    obtain ⟨Φ, h₁, -, h₂⟩ := hq.exists_homotopy_lift (⊥ : P.Subcomplex).ι H
      (fst _ _ ≫ (⊥ : P.Subcomplex).ι ≫ φ) φ
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) hφ.symm
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
    exact ⟨Φ, h₂, h₁⟩
  have hb := isWeakEquivalence_of_leftAnodyne
    (leftAnodyne_baseChange_map (liftsHomotopiesFromOne_overVertex_forget s) ha h)
  refine (isWeakEquivalence_toSliceBaseChange hq' s).of_comp_right ?_
  have e : pullbackFibreMap a h (SSet.const (X := Δ[0]) s) ≫ toSliceBaseChange q s =
      toSliceBaseChange z s ≫ baseChange.map (overVertex.forget s) a h := by
    rw [← cancel_mono (baseChange.complex (overVertex.forget s) q).ι]
    change pullbackFibreMap a h _ ≫ lift (pullback.fst _ _) (SSet.const (overVertex.idVertex s)) =
      lift (pullback.fst _ _) (SSet.const (overVertex.idVertex s)) ≫ a ▷ overVertex s
    rw [comp_lift, pullbackFibreMap_fst, SSet.comp_const, lift_whiskerRight]
  rw [e]
  exact (isWeakEquivalence_toSliceBaseChange hz s).comp hb

end SSet
