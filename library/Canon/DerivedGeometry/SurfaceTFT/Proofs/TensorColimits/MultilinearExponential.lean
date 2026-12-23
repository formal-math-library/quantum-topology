import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.HomotopyCoCartesian
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# Multilinear maps of two variables as maps to colimit preserving maps

For a family of two quasicategories and a cocomplete target the maps preserving small colimits in
each variable are, strictly, the maps in the first variable alone to the colimit preserving maps
out of the second (Lurie, *Higher algebra*, Remark 4.8.1.6).

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_iso_multilinearMaps_exponential`: the isomorphism of the full parts,
  with its values.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat
open SSet hiding fullSubcomplex
open CobordismGeneral.Localisation

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {P Q R : SSet.{u}}

/-- The values of a simplex of maps are those of the evaluation. -/
theorem evalSimplex_eq_ev {d : SimplexCategoryᵒᵖ} (t : ((ihom P).obj R).obj d)
    (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : P.obj c) :
    CatFamily.evalSimplex t c f x = ((ihom.ev P).app R).app c
      (show (P ⊗ (ihom P).obj R : SSet.{u}).obj c from (x, ((ihom P).obj R).map f t)) :=
  (congrArg (fun k => CatFamily.evalSimplex t c k x) (Category.comp_id f)).symm

/-- The values of an image simplex of maps are those of the uncurried map. -/
theorem evalSimplex_app {T : SSet.{u}} (g : T ⟶ (ihom P).obj R) {d : SimplexCategoryᵒᵖ}
    (t : T.obj d) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : P.obj c) :
    CatFamily.evalSimplex (g.app d t) c f x =
      (MonoidalClosed.uncurry g).app c (show (P ⊗ T : SSet.{u}).obj c from (x, T.map f t)) := by
  refine (evalSimplex_eq_ev (g.app d t) c f x).trans ?_
  rw [MonoidalClosed.uncurry_eq, NatTrans.comp_app, ← NatTrans.naturality_apply]
  rfl

/-- The values of an uncurried simplex of maps. -/
theorem evalSimplex_uncurryFunctors {d : SimplexCategoryᵒᵖ}
    (t : ((ihom P).obj ((ihom Q).obj R)).obj d) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : P.obj c) (y : Q.obj c) :
    CatFamily.evalSimplex ((uncurryFunctors P Q R).app d t) c f
        (show (P ⊗ Q : SSet.{u}).obj c from (x, y)) =
      CatFamily.evalSimplex (CatFamily.evalSimplex t c f x) c (𝟙 c) y := by
  refine (evalSimplex_app (uncurryFunctors P Q R) t c f _).trans ?_
  rw [uncurryFunctors, MonoidalClosed.uncurry_curry]
  refine Eq.trans ?_ (evalSimplex_eq_ev _ c (𝟙 c) y).symm
  rw [evalSimplex_eq_ev t c f x, Functor.map_id_apply, MonoidalClosed.uncurry_eq]
  rfl

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The constant family at one index is its member. -/
theorem isIso_piSSetLift_id (i₀ : ι) (hι : ∀ i : ι, i = i₀) (A : SSet.{u}) :
    IsIso (piSSetLift (X := fun _ : ι => A) fun _ => 𝟙 A) :=
  ⟨piSSetProj i₀, piSSetLift_proj _ _, piSSet_hom_ext fun i => by
    obtain rfl := hι i
    rw [Category.assoc, Category.id_comp, piSSetLift_proj]
    exact Category.comp_id _⟩

/-- In one variable multilinear maps are colimit preserving maps. -/
theorem multilinearMaps_eq_cocontinuousMaps (i₀ : ι) (hι : ∀ i : ι, i = i₀) (A E : SSet.{u})
    [Quasicategory A] [Quasicategory E] :
    multilinearMaps.{w} (fun _ : ι => A) E = cocontinuousMaps.{w} (piSSet fun _ : ι => A) E := by
  have := isIso_piSSetLift_id i₀ hι A
  let j : A ⟶ piSSet fun _ : ι => A := piSSetLift fun _ => 𝟙 A
  have kj : ∀ x, piSSetInsert (X := fun _ : ι => A) i₀ x = j := fun x => piSSet_hom_ext fun i => by
    obtain rfl := hι i
    exact (piSSetInsert_proj_self (X := fun _ : ι => A) i x).trans
      (piSSetLift_proj (X := fun _ : ι => A) (fun _ => 𝟙 A) i).symm
  have hj : ∀ q : piSSet (fun _ : ι => A) ⟶ E,
      PreservesSmallColimits.{w} (j ≫ q) ↔ PreservesSmallColimits.{w} q := by
    refine fun q => ⟨fun h => ?_, fun h => ?_⟩
    · have h' := PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso (inv j)).preservesSmallColimits h
      rwa [IsIso.inv_hom_id_assoc] at h'
    · exact PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso j).preservesSmallColimits h
  ext v
  refine ⟨fun h => ?_, fun h i x => ?_⟩
  · have h' := h i₀ fun i hi => (hi (hι i)).elim
    rw [kj] at h'
    exact (hj _).1 h'
  · obtain rfl := hι i
    rw [kj]
    exact (hj _).2 h

/-- The two variables of a family of two members: the constant family at the first, and the
second. -/
abbrev splitPair (W : κ → SSet.{u}) (a b : κ) :
    piSSet W ⟶ piSSet (fun _ : ι => W a) ⊗ W b :=
  lift (piSSetLift fun _ => piSSetProj (X := W) a) (piSSetProj b)

variable (i₀ : ι) (hι : ∀ i : ι, i = i₀) (W : κ → SSet.{u}) {a b : κ} (hab : a ≠ b)
  (hcases : ∀ k, k = a ∨ k = b)

include i₀ hι hab hcases

omit [DecidableEq ι] in
/-- A family of two members is split into the two. -/
theorem isIso_splitPair : IsIso (splitPair (ι := ι) W a b) := by
  let g : ∀ k, (piSSet (fun _ : ι => W a) ⊗ W b ⟶ W k) := fun k =>
    if h : k = a then fst _ _ ≫ piSSetProj i₀ ≫ eqToHom (congrArg W h.symm)
    else snd _ _ ≫ eqToHom (congrArg W ((hcases k).resolve_left h).symm)
  have ga : g a = fst _ _ ≫ piSSetProj i₀ := (dif_pos rfl).trans
    (congrArg (fst _ _ ≫ ·) (Category.comp_id _))
  have gb : g b = snd _ _ := (dif_neg hab.symm).trans (Category.comp_id _)
  refine ⟨piSSetLift g, piSSet_hom_ext fun k => ?_, ?_⟩
  · rw [Category.assoc, piSSetLift_proj, Category.id_comp]
    rcases hcases k with rfl | rfl
    · rw [ga, lift_fst_assoc]
      rfl
    · rw [gb, lift_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine piSSet_hom_ext fun i => ?_
      obtain rfl := hι i
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj, ga]
    · rw [Category.assoc, lift_snd, piSSetLift_proj, gb, Category.id_comp]

variable [∀ k, Quasicategory (W k)] (D : SSet.{u}) [Quasicategory D]

omit [DecidableEq ι] [Quasicategory D] in
/-- Maps separately cocontinuous in the two parts are the multilinear maps. -/
theorem mem_separatelyCocontinuousMaps_iff
    (v : ((ihom (piSSet (fun _ : ι => W a) ⊗ W b)).obj D) _⦋0⦌) :
    v ∈ separatelyCocontinuousMaps.{w} (piSSet fun _ : ι => W a) (W b) D ↔
      ((pre (splitPair W a b)).app D).app _ v ∈ multilinearMaps.{w} W D := by
  change _ ↔ PreservesColimitsSeparately.{w} (homOfVertex _)
  rw [homOfVertex_pre]
  have := isIso_piSSetLift_id i₀ hι (W a)
  let j : W a ⟶ piSSet fun _ : ι => W a := piSSetLift fun _ => 𝟙 (W a)
  have ka : ∀ x, piSSetInsert a x ≫ splitPair W a b =
      j ≫ lift (𝟙 _) (SSet.const (x b hab.symm)) := fun x => by
    rw [comp_lift, comp_lift, piSSetInsert_proj_of_ne a x hab.symm, SSet.comp_const,
      Category.comp_id]
    exact congrArg (lift · _) (piSSet_hom_ext fun i => by
      rw [Category.assoc, piSSetLift_proj, piSSetInsert_proj_self]
      rfl)
  have kb : ∀ x, piSSetInsert b x ≫ splitPair W a b =
      lift (SSet.const (j.app _ (x a hab))) (𝟙 (W b)) := fun x => by
    rw [comp_lift, piSSetInsert_proj_self]
    refine congrArg (lift · _) (piSSet_hom_ext fun i => ?_)
    rw [Category.assoc, piSSetLift_proj, piSSetInsert_proj_of_ne b x hab, SSet.const_comp]
    rfl
  constructor
  · rintro ⟨h₁, h₂⟩ k x
    rcases hcases k with rfl | rfl
    · rw [← Category.assoc, ka, Category.assoc]
      exact PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso j).preservesSmallColimits (h₁ _)
    · rw [← Category.assoc, kb]
      exact h₂ _
  · intro h
    refine ⟨fun y => ?_, fun z => ?_⟩
    · let x : ∀ k, k ≠ a → (W k) _⦋0⦌ := fun k hk =>
        (eqToHom (congrArg W ((hcases k).resolve_left hk).symm)).app _ y
      have h' := h a x
      rw [← Category.assoc, ka, show x b hab.symm = y from rfl, Category.assoc] at h'
      have h'' := PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso (inv j)).preservesSmallColimits h'
      rwa [IsIso.inv_hom_id_assoc] at h''
    · let x : ∀ k, k ≠ b → (W k) _⦋0⦌ := fun k hk =>
        (eqToHom (congrArg W ((hcases k).resolve_right hk).symm)).app _ (z i₀)
      have h' := h b x
      rw [← Category.assoc, kb, show x a hab = z i₀ from rfl] at h'
      rwa [show z = j.app _ (z i₀) from funext fun i => by
        obtain rfl := hι i
        rfl]

/-- The isomorphism, with its composite into all maps of the pair. -/
theorem exists_iso_multilinearMaps_uncurry
    (hD : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K D) :
    ∃ e : (fullSubcomplex _ (multilinearMaps.{w} (fun _ : ι => W a)
          (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) : SSet.{u})) : SSet.{u}) ≅
        (fullSubcomplex _ (multilinearMaps.{w} W D) : SSet.{u}),
      e.hom ≫ (fullSubcomplex _ _).ι =
        (fullSubcomplex _ _).ι ≫
          (ihom (piSSet fun _ : ι => W a)).map (fullSubcomplex _ _).ι ≫
            uncurryFunctors (piSSet fun _ : ι => W a) (W b) D ≫
              (pre (splitPair W a b)).app D := by
  let P : SSet.{u} := piSSet fun _ : ι => W a
  let ψ : piSSet W ⟶ P ⊗ W b := splitPair W a b
  have : IsIso ψ := isIso_splitPair i₀ hι W hab hcases
  obtain ⟨⟨c, hc⟩⟩ := nonempty_separatelyCocontinuousIso.{w} P (W b) D hD
  rw [multilinearMaps_eq_cocontinuousMaps i₀ hι (W a)
    (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) : SSet.{u})]
  let iψ : (ihom (P ⊗ W b)).obj D ≅ (ihom (piSSet W)).obj D :=
    { hom := (pre ψ).app D
      inv := (pre (inv ψ)).app D
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]
        rfl }
  obtain ⟨r, hr⟩ := exists_iso_fullSubcomplex iψ
    (mem_separatelyCocontinuousMaps_iff i₀ hι W hab hcases D)
  refine ⟨c.symm ≪≫ r, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hr, ← cancel_epi c.hom, c.hom_inv_id_assoc,
    reassoc_of% hc]
  exact congrArg ((fullSubcomplex _ _).ι ≫ ·)
    ((curryFunctorsIso P (W b) D).hom_inv_id_assoc ((pre ψ).app D)).symm

omit i₀ hι hab hcases [DecidableEq ι] [DecidableEq κ]
    [∀ k, Quasicategory (W k)] [Quasicategory D] in
/-- The values of a map to colimit preserving maps, as a map of the pair. -/
theorem evalSimplex_uncurry_splitPair {d : SimplexCategoryᵒᵖ}
    (t : ((ihom (piSSet fun _ : ι => W a)).obj
      (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) : SSet.{u})).obj d)
    (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : (piSSet W).obj c) :
    CatFamily.evalSimplex (((ihom (piSSet fun _ : ι => W a)).map
        (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D)).ι ≫
          uncurryFunctors (piSSet fun _ : ι => W a) (W b) D ≫
            (pre (splitPair W a b)).app D).app d t) c f x =
      CatFamily.evalSimplex (CatFamily.evalSimplex t c f fun _ => x a).1 c (𝟙 c) (x b) := by
  let P : SSet.{u} := piSSet fun _ : ι => W a
  let inc := (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D)).ι
  let t' : ((ihom P).obj ((ihom (W b)).obj D)).obj d := ((ihom P).map inc).app d t
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  refine (CatFamily.evalSimplex_pre (splitPair W a b)
    ((uncurryFunctors P (W b) D).app d t') c f x).trans ?_
  refine (evalSimplex_uncurryFunctors (P := P) (Q := W b) (R := D) t' c f
    (fun _ => x a) (x b)).trans ?_
  refine congrArg (fun v => CatFamily.evalSimplex v c (𝟙 c) (x b)) ?_
  refine (evalSimplex_app ((ihom P).map inc) t c f fun _ => x a).trans ?_
  rw [MonoidalClosed.uncurry_eq, evalSimplex_eq_ev t c f fun _ => x a]
  exact congrArg (fun m : (P ⊗ (ihom P).obj (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) :
      SSet.{u}) : SSet.{u}) ⟶ (ihom (W b)).obj D => m.app c
    (show (P ⊗ (ihom P).obj (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) : SSet.{u}) :
      SSet.{u}).obj c from (fun _ => x a,
        ((ihom P).obj (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) : SSet.{u})).map f t)))
    ((ihom.ev P).naturality inc)

/-- **Maps multilinear in two variables are maps to colimit preserving maps.** -/
theorem exists_iso_multilinearMaps_exponential
    (hD : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K D) :
    ∃ e : (fullSubcomplex _ (multilinearMaps.{w} (fun _ : ι => W a)
          (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) : SSet.{u})) : SSet.{u}) ≅
        (fullSubcomplex _ (multilinearMaps.{w} W D) : SSet.{u}),
      ∀ (d : SimplexCategoryᵒᵖ) (t : (fullSubcomplex _ (multilinearMaps.{w} (fun _ : ι => W a)
          (fullSubcomplex _ (cocontinuousMaps.{w} (W b) D) : SSet.{u})) : SSet.{u}).obj d)
        (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : (piSSet W).obj c),
        CatFamily.evalSimplex (e.hom.app d t).1 c f x =
          CatFamily.evalSimplex (CatFamily.evalSimplex t.1 c f fun _ => x a).1 c (𝟙 c) (x b) := by
  obtain ⟨e, he⟩ := exists_iso_multilinearMaps_uncurry i₀ hι W hab hcases D hD
  exact ⟨e, fun d t c f x => (congrArg (fun m => CatFamily.evalSimplex (m.app d t) c f x) he).trans
    (evalSimplex_uncurry_splitPair W D t.1 c f x)⟩

end FieldTheoryResults.SurfaceTFT
