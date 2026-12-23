import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.InfinityCat.BimoduleCategory

/-!
# Maps over a base with a given restriction

For a map `i : A ⟶ C` and an inner fibration `q : D ⟶ S` of simplicial sets, the fibres of the map
`D ^ C ⟶ D ^ A ×_{S ^ A} S ^ C` that restricts along `i` and composes with `q` are
infinity-categories.

## Main result

* `ComparisonTheorems.EquivalentOver.quasicategory_relativeFibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace ComparisonTheorems.EquivalentOver

variable {A C D S K X Y : SSet.{u}}

/-- The fibre of a map as a pullback is its fibre as a subcomplex. -/
noncomputable def fiberIso (f : X ⟶ Y) (y : Y _⦋0⦌) : SSet.fiber f y ≅ (fibre f y : SSet.{u}) where
  hom := Subcomplex.lift (pullback.fst _ _) (range_le_fibre _ _ _ (by
    rw [pullback.condition, comp_const]))
  inv := pullback.lift (fibre f y).ι (stdSimplex.isTerminalObj₀.from _) (by
    rw [fibre_ι_comp, comp_const])
  hom_inv_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  inv_hom_id := by
    rw [← cancel_mono (fibre f y).ι, Category.assoc, Subcomplex.lift_ι, pullback.lift_fst,
      Category.id_comp]

/-- The fibres of the map `D ^ C ⟶ D ^ A ×_{S ^ A} S ^ C` given by a map `i : A ⟶ C` and an inner
fibration `q : D ⟶ S` are infinity-categories. -/
instance quasicategory_relativeFibre (i : A ⟶ C) (q : D ⟶ S) [InnerFibration q]
    (h : (MonoidalClosed.pre i).app D ≫ (ihom A).map q =
      (ihom C).map q ≫ (MonoidalClosed.pre i).app S)
    (v : (pullback ((ihom A).map q) ((MonoidalClosed.pre i).app S)) _⦋0⦌) :
    Quasicategory
      (SSet.fiber (pullback.lift ((MonoidalClosed.pre i).app D) ((ihom C).map q) h) v) := by
  set π := pullback.lift ((MonoidalClosed.pre i).app D) ((ihom C).map q) h
  have hv {T : SSet.{u}} (r : (ihom C).obj D ⟶ T) (s : _ ⟶ T) (h : π ≫ s = r) :
      fibre π v ≤ fibre r (s.app _ v) := by
    refine (Subfunctor.range_ι _).symm.trans_le (range_le_fibre _ _ _ ?_)
    exact (congrArg ((fibre π v).ι ≫ ·) h).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s) (fibre_ι_comp π v)).trans (const_comp _ _)))
  have hW {W : ((ihom C).obj D).Subcomplex} {T : SSet.{u}} {r : (ihom C).obj D ⟶ T} {t : T _⦋0⦌}
      (h : W ≤ fibre r t) : W.ι ≫ r = const t := by
    rw [← Subcomplex.homOfLE_ι h, Category.assoc, fibre_ι_comp]
    rfl
  have key : fibre π v = _ ⊓ _ ⊓ _ := le_antisymm (le_inf (le_inf (hv _ _ (pullback.lift_snd _ _ _))
    (hv _ _ (pullback.lift_fst _ _ _))) (hv _ _ (pullback.lift_fst _ _ _)))
    ((Subfunctor.range_ι _).symm.trans_le (range_le_fibre _ _ _ (pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, const_comp]; exact hW inf_le_right)
      (by
        rw [Category.assoc, pullback.lift_snd, const_comp]
        exact hW (inf_le_left.trans inf_le_left)))))
  exact @quasicategory_of_iso _ _ (fiberIso π v).symm
    (key ▸ quasicategory_fibre_inf_fibre_pre i i q _ _ _)

/-- A family of maps from `C` to `D`, parametrised by `K`, that has a constant restriction along `i`
and a constant composite with `q`, as a map from `K` to a fibre of
`D ^ C ⟶ D ^ A ×_{S ^ A} S ^ C`. -/
theorem exists_relativeFamily (i : A ⟶ C) (q : D ⟶ S)
    (h : (MonoidalClosed.pre i).app D ≫ (ihom A).map q =
      (ihom C).map q ≫ (MonoidalClosed.pre i).app S)
    (H : C ⊗ K ⟶ D) {u : A ⟶ D} {p : C ⟶ S} (w : u ≫ q = i ≫ p) (hu : i ▷ K ≫ H = fst A K ≫ u)
    (hp : H ≫ q = fst C K ≫ p) :
    ∃ (v : (pullback ((ihom A).map q) ((MonoidalClosed.pre i).app S)) _⦋0⦌)
      (g : K ⟶ SSet.fiber (pullback.lift ((MonoidalClosed.pre i).app D) ((ihom C).map q) h) v),
      ∀ k : K _⦋0⦌, (pullback.fst (pullback.lift _ _ h) _).app _ (g.app _ k) =
        diagramVertex (lift (𝟙 C) (SSet.const k) ≫ H) := by
  let t : Δ[0] ⟶ pullback ((ihom A).map q) ((MonoidalClosed.pre i).app S) :=
    pullback.lift (MonoidalClosed.curry (fst A Δ[0] ≫ u)) (MonoidalClosed.curry (fst C Δ[0] ≫ p))
      (by rw [← MonoidalClosed.curry_natural_right, MonoidalClosed.curry_pre_app, Category.assoc, w,
        whiskerRight_fst_assoc])
  refine ⟨SSet.yonedaEquiv t, pullback.lift (MonoidalClosed.curry H)
    (stdSimplex.isTerminalObj₀.from _) ?_, fun k => ?_⟩
  · rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        MonoidalClosed.curry_pre_app, hu, ← MonoidalClosed.curry_natural_left,
        whiskerLeft_fst_assoc]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        ← MonoidalClosed.curry_natural_right, hp, ← MonoidalClosed.curry_natural_left,
        whiskerLeft_fst_assoc]
  · have hk : C ◁ SSet.yonedaEquiv.symm k = fst C Δ[0] ≫ lift (𝟙 C) (SSet.const k) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by rw [whiskerLeft_snd, Category.assoc, lift_snd, yonedaEquiv_symm_zero, comp_const,
          comp_const])
    rw [← NatTrans.comp_app_apply, pullback.lift_fst, diagramVertex, ← Category.assoc, ← hk,
      MonoidalClosed.curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The constant sections of `S × K ⟶ S`, as a map from `K` to a fibre of
`(S × K) ^ S ⟶ (S × K) ^ ∅ ×_{S ^ ∅} S ^ S`. -/
theorem exists_constantSections {S : SSet.{u}} (K : SSet.{u}) {i : A ⟶ S} (hA : IsInitial A)
    (h : (MonoidalClosed.pre i).app (S ⊗ K) ≫ (ihom A).map (fst S K) =
      (ihom S).map (fst S K) ≫ (MonoidalClosed.pre i).app S) :
    ∃ (v : (pullback ((ihom A).map (fst S K)) ((MonoidalClosed.pre i).app S)) _⦋0⦌)
      (g : K ⟶ SSet.fiber (pullback.lift ((MonoidalClosed.pre i).app (S ⊗ K))
        ((ihom S).map (fst S K)) h) v),
      ∀ k : K _⦋0⦌, (pullback.fst (pullback.lift _ _ h) _).app _ (g.app _ k) =
        diagramVertex (lift (𝟙 S) (SSet.const k)) := by
  obtain ⟨v, g, hg⟩ := exists_relativeFamily i (fst S K) h (𝟙 _) (u := hA.to _) (p := 𝟙 S)
    (hA.hom_ext _ _) ((cancel_epi (β_ _ _).hom).1 (MonoidalClosed.curry_injective (hA.hom_ext _ _)))
    (by rw [Category.id_comp, Category.comp_id])
  exact ⟨v, g, fun k => (hg k).trans (by rw [Category.comp_id])⟩

end ComparisonTheorems.EquivalentOver
