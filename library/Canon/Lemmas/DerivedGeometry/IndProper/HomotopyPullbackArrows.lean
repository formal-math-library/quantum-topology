import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints

/-!
# Universal arrows along homotopy pullback squares

A commutative square of prestacks is a homotopy pullback when its comparison with the fibre
product by paths is a pointwise equivalence.  Its base changes to a point of a common base have
the sheaves of the iterated fibre products, so left adjointability of one side makes pullback
along the opposite side keep all universal arrows.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_sheafPullback_lift_mapLeft`: the comparison after base
  change.
* `DerivedGeometry.Prestack.IsLeftAdjointableAt.isKeptUniversal_mapLeft`: kept universal arrows.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U T W V S : Prestack k} {f : X ⟶ W} {a : U ⟶ W}
  {α : T ⟶ X} {β : T ⟶ U}

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- A commutative square gives one over each point of a base. -/
theorem fst_comp_square (w : α ≫ f = β ≫ a) (p : U ⟶ V) (t : S ⟶ V) :
    (fibreProduct.fst (β ≫ p) t ≫ α) ≫ f =
      fibreProduct.mapLeft (g := t) β rfl ≫ fibreProduct.fst p t ≫ a := by
  rw [fibreProduct.mapLeft_fst_assoc, Category.assoc, w]

/-- The base change of a homotopy pullback square to a point of a common base has the sheaves of
the fibre product. -/
theorem isEquivalence_sheafPullback_lift_mapLeft (w : α ≫ f = β ≫ a)
    (hκ : IsPointwiseEquivalence (fibreProduct.lift α β w)) (p : U ⟶ V) (t : S ⟶ V) :
    (sheafPullback (fibreProduct.lift (fibreProduct.fst (β ≫ p) t ≫ α)
      (fibreProduct.mapLeft β rfl) (fst_comp_square w p t))).IsEquivalence := by
  let κ := fibreProduct.lift α β w
  have hp : κ ≫ fibreProduct.snd f a ≫ p = β ≫ p := by
    rw [fibreProduct.lift_snd_assoc]
  let l := fibreProduct.mapLeft (g := t) κ hp
  have : (sheafPullback l).IsEquivalence := by
    have key : ∀ (q : T ⟶ V) (e : κ ≫ fibreProduct.snd f a ≫ p = q),
        (sheafPullback (fibreProduct.mapLeft (g := t) κ e)).IsEquivalence := by
      rintro q rfl
      exact hκ.isEquivalence_qcohHo_map_mapLeft _ t
    exact key _ hp
  have := isEquivalence_qcohHo_map_pasteFst (fibreProduct.snd f a) p t
  have := isEquivalence_qcohHo_map_pasteSnd f a (fibreProduct.fst p t)
  refine @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
    (sheafPullback (fibreProduct.pasteSnd f a (fibreProduct.fst p t))) _ ?_ ?_
  · infer_instance
  rw [← sheafPullback_comp]
  have hl : l ≫ fibreProduct.fst _ t = fibreProduct.fst (β ≫ p) t ≫ κ :=
    fibreProduct.mapLeft_fst κ hp
  rw [show _ ≫ fibreProduct.pasteSnd f a (fibreProduct.fst p t) =
    l ≫ fibreProduct.pasteFst (fibreProduct.snd f a) p t from ?_, sheafPullback_comp]
  · infer_instance
  have e : fibreProduct.lift (fibreProduct.fst (β ≫ p) t ≫ α) (fibreProduct.mapLeft β rfl)
      (fst_comp_square w p t) ≫ fibreProduct.mapRight f (fibreProduct.fst p t) rfl =
      fibreProduct.fst (β ≫ p) t ≫ κ := by
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · simp [κ, fibreProduct.mapRight_fst, fibreProduct.lift_fst]
    · simp [κ, fibreProduct.mapRight_snd, fibreProduct.lift_snd_assoc, fibreProduct.lift_snd,
        fibreProduct.mapLeft_fst]
    · simp [κ, fibreProduct.mapRight_path, fibreProduct.lift_path]
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · simp [fibreProduct.pasteSnd, fibreProduct.pasteFst, fibreProduct.lift_fst, e, hl]
  · simp only [fibreProduct.pasteSnd, fibreProduct.pasteFst, Category.assoc,
      fibreProduct.lift_snd]
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · simp [κ, fibreProduct.mapLeft_fst, reassoc_of% hl, fibreProduct.lift_snd]
    · simp [l, fibreProduct.mapLeft_snd]
    · simp [l, fibreProduct.mapLeft_path]
  · simp only [fibreProduct.pasteSnd, fibreProduct.pasteFst, ObjectProperty.FullSubcategory.comp_hom,
      Over.comp_left, Category.assoc, fibreProduct.lift_path]
    simp [← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom, e, hl]

/-- **Left adjointability along one side of a homotopy pullback square** makes pullback along the
other keep universal arrows, over each point of a common base. -/
theorem IsLeftAdjointableAt.isKeptUniversal_mapLeft {g : W ⟶ V} {t : S ⟶ V}
    (hf : IsLeftAdjointableAt f (fibreProduct.fst g t)) {w : α ≫ f = β ≫ a}
    (hκ : IsPointwiseEquivalence (fibreProduct.lift α β w)) {pX : X ⟶ V} {pU : U ⟶ V}
    {pT : T ⟶ V} {hX : f ≫ g = pX} {hU : a ≫ g = pU} {hT : β ≫ pU = pT} {hα : α ≫ pX = pT}
    (h : fibreProduct.mapLeft (g := t) α hα ≫ fibreProduct.mapLeft f hX =
      fibreProduct.mapLeft β hT ≫ fibreProduct.mapLeft a hU)
    {M : qcohHo.obj (op (fibreProduct pX t))} {P : qcohHo.obj (op (fibreProduct g t))}
    {σ : M ⟶ (sheafPullback (fibreProduct.mapLeft f hX)).obj P}
    (hσ : (sheafPullback (fibreProduct.mapLeft f hX)).IsUniversalArrowTo σ) :
    IsKeptUniversal h σ := by
  subst hX hU hT
  have := isEquivalence_qcohHo_map_pasteFst f g t
  have := isEquivalence_qcohHo_map_incl (fibreProduct.fst g t)
  let K := sheafPullback (fibreProduct.pasteFst f g t)
  obtain ⟨N, η, hη, hk⟩ := hf (K.objPreimage M)
  have sq := fibreProduct.pasteFst_toPathReplacement f g t
  refine Functor.IsUniversalArrowTo.map_of_unique (sheafPullback_square h)
    ((Functor.IsUniversalArrowTo.precomp_iff (K.objObjPreimageIso M).inv _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_congr_iff (sheafPullback_square sq) η).2 hη))
    hσ ?_
  refine (Functor.IsUniversalArrowTo.map_precomp_iff (sheafPullback_square h) _ _).2 ?_
  have hr : fibreProduct.mapLeft (g := t) a rfl ≫ fibreProduct.fst g t = (fibreProduct.fst (a ≫ g) t ≫ a) :=
    fibreProduct.mapLeft_fst a rfl
  have := isEquivalence_sheafPullback_lift_mapLeft w hκ (a ≫ g) t
  have := isEquivalence_qcohHo_map_incl (fibreProduct.fst (a ≫ g) t ≫ a)
  refine (isKeptUniversal_cube_iff
    (κ' := fibreProduct.lift (fibreProduct.fst (β ≫ a ≫ g) t ≫ α) (fibreProduct.mapLeft β rfl)
      (fst_comp_square w (a ≫ g) t))
    (toPathReplacement_mapRight f (fibreProduct.mapLeft a rfl) hr).symm h sq ?_ ?_
    (fibreProduct.incl_mapRight hr) η).2 (hk _ _ _ hr)
  · rw [show pathReplacement.incl (fibreProduct.fst (a ≫ g) t ≫ a) = fibreProduct.lift (fibreProduct.fst (a ≫ g) t ≫ a) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · simp [fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst,
        fibreProduct.lift_fst_assoc, fibreProduct.mapLeft_fst_assoc, w]
    · simp [fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd]
    · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
        fibreProduct.toPathReplacement_path, fibreProduct.lift_path]
      simp [← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
        fibreProduct.mapLeft_fst, w]
  · refine fibreProduct.hom_ext ?_ ?_ ?_
    · simp [fibreProduct.pasteFst, fibreProduct.mapRight_fst, fibreProduct.lift_fst,
        fibreProduct.mapLeft_fst]
    · simp only [fibreProduct.pasteFst, Category.assoc, fibreProduct.mapRight_snd,
        fibreProduct.lift_snd, fibreProduct.lift_snd_assoc]
      exact h.symm
    · simp only [fibreProduct.pasteFst, ObjectProperty.FullSubcategory.comp_hom, Over.comp_left,
        Category.assoc, fibreProduct.mapRight_path, fibreProduct.lift_path]
      simp [← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
        fibreProduct.mapLeft_fst, w]
      rw [Category.assoc, Category.assoc, w]

end DerivedGeometry.Prestack

end
