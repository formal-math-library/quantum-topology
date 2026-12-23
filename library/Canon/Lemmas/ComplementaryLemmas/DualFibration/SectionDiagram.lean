import Canon.Lemmas.ComplementaryLemmas.DualFibration.Small
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The strict diagram of a coCartesian fibration

For a coCartesian fibration `q : X ⟶ N(J)` over the nerve of a category, the coCartesian sections
of `q` on the arrows out of an object `i` form an infinity-category that is strictly functorial in
`i` and equivalent to the fibre over `i`, by the value at the identity of `i`.  So `q` is classified
by a strict diagram (Lurie, *Higher topos theory*, Section 3.2.5).

## Main definitions and results

* `ComplementaryLemmas.sectionDiagram q`: the diagram of the coCartesian sections.
* `ComplementaryLemmas.exists_isClassifyingEquivalence_sectionDiagram`: it classifies `q`.
* `ComplementaryLemmas.small_sectionDiagram`: its values are small when `q` is.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open ComplementaryLemmas.SmallSimplicial

noncomputable section

namespace ComplementaryLemmas

variable {J : Type u} [Category.{0} J] {X : SSet.{u}} (q : X ⟶ (nerve J : SSet.{u}))

/-- The targets of the arrows out of an object. -/
abbrev outTarget (i : J) : (nerve (Under i) : SSet.{u}) ⊗ Δ[0] ⟶ nerve J :=
  fst _ _ ≫ nerveMap (Under.forget i)

/-- The coCartesian sections on the arrows out of an object, restricted along an arrow. -/
def outRestrict {i j : J} (f : i ⟶ j) :
    (coCartesianSections q (outTarget i) : SSet.{u}) ⟶ coCartesianSections q (outTarget j) :=
  coCartesianSectionsRestrict q (outTarget i) (nerveMap (Under.map f))

/-- The restriction, inside all families of maps. -/
theorem outRestrict_ι {i j : J} (f : i ⟶ j) :
    outRestrict q f ≫ (coCartesianSections q (outTarget j)).ι =
      (coCartesianSections q (outTarget i)).ι ≫
        (MonoidalClosed.pre (nerveMap (Under.map f))).app X ▷ Δ[0] :=
  Subcomplex.lift_ι _ (coCartesianSections_range_restrict_le q (outTarget i)
    (nerveMap (Under.map f)))

/-- The diagram of the coCartesian sections on the arrows out of the objects. -/
def sectionDiagram [InnerFibration q] : J ⥤ CatObj.{u} where
  obj i := ⟨(coCartesianSections q (outTarget i) : SSet.{u}),
    quasicategory_coCartesianSections_point q (outTarget i)⟩
  map f := outRestrict q f
  map_id i := by
    refine (cancel_mono (coCartesianSections q (outTarget i)).ι).1
      ((outRestrict_ι q (𝟙 i)).trans ?_)
    have h : nerveMap (Under.map (𝟙 i)) = 𝟙 (nerve (Under i) : SSet.{u}) :=
      congrArg nerveMap (Under.mapId_eq i)
    rw [h, MonoidalClosed.pre_id]
    rfl
  map_comp {i j k} f g := by
    refine (cancel_mono (coCartesianSections q (outTarget k)).ι).1
      ((outRestrict_ι q (f ≫ g)).trans ?_)
    have h : (nerveMap (Under.map (f ≫ g)) : (nerve (Under k) : SSet.{u}) ⟶ nerve (Under i)) =
        nerveMap (Under.map g) ≫ nerveMap (Under.map f) :=
      congrArg nerveMap (Under.mapComp_eq f g)
    rw [h, MonoidalClosed.pre_map, NatTrans.comp_app, comp_whiskerRight]
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (outRestrict q f ≫ ·) (outRestrict_ι q g)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (outRestrict_ι q f)).trans ?_
    exact Category.assoc _ _ _

/-- The values of the sections at the arrows out of an object. -/
def outValue (i : J) :
    (coCartesianSections q (outTarget i) : SSet.{u}) ⊗ nerve (Under i) ⟶ X :=
  lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry ((coCartesianSections q (outTarget i)).ι ≫
    fst _ _)

/-- The values lie over the targets of the arrows. -/
theorem outValue_comp (i : J) :
    outValue q i ≫ q = snd _ _ ≫ nerveMap (Under.forget i) := by
  have h := uncurry_coCartesianSections_comp (q := q) (g := outTarget i)
    (𝟙 (coCartesianSections q (outTarget i) : SSet.{u}))
  rw [Category.id_comp, Category.id_comp] at h
  rw [outValue, Category.assoc, h]
  simp [outTarget]

/-- The values are natural in the object. -/
theorem outValue_natural {i j : J} (f : i ⟶ j) :
    outRestrict q f ▷ nerve (Under j) ≫ outValue q j =
      (coCartesianSections q (outTarget i) : SSet.{u}) ◁ nerveMap (Under.map f) ≫
        outValue q i := by
  have h : outRestrict q f ≫ (coCartesianSections q (outTarget j)).ι ≫ fst _ _ =
      ((coCartesianSections q (outTarget i)).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (nerveMap (Under.map f))).app X := by
    rw [← Category.assoc, outRestrict_ι, Category.assoc, Category.assoc, whiskerRight_fst]
  have h₂ : nerve (Under j) ◁ outRestrict q f ≫
      MonoidalClosed.uncurry ((coCartesianSections q (outTarget j)).ι ≫ fst _ _) =
      nerveMap (Under.map f) ▷ _ ≫
        MonoidalClosed.uncurry ((coCartesianSections q (outTarget i)).ι ≫ fst _ _) := by
    rw [← MonoidalClosed.uncurry_natural_left, h, MonoidalClosed.uncurry_pre_app]
  have h₃ : outRestrict q f ▷ nerve (Under j) ≫ lift (snd _ _) (fst _ _) =
      lift (snd _ _) (fst _ _) ≫ nerve (Under j) ◁ outRestrict q f := by
    ext : 1 <;> simp
  have h₄ : (coCartesianSections q (outTarget i) : SSet.{u}) ◁ nerveMap (Under.map f) ≫
      lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ nerveMap (Under.map f) ▷ _ := by
    ext : 1 <;> simp
  rw [outValue, outValue, reassoc_of% h₃, h₂, reassoc_of% h₄]

variable {q} in
/-- The values at an edge of sections and an edge of arrows are coCartesian when the first edge is
invertible. -/
theorem isCoCartesianEdge_outValue [Quasicategory (nerve J : SSet.{u})] (hq : InnerFibration q)
    (i : J) (x : (coCartesianSections q (outTarget i) : SSet.{u}) _⦋1⦌)
    (v : (nerve (Under i) : SSet.{u}) _⦋1⦌)
    (hx : (coCartesianSections q (outTarget i) : SSet.{u}).IsInvertibleEdge x) :
    IsCoCartesianEdge q ((outValue q i).app _ (x, v)) := by
  let S : SSet.{u} := (coCartesianSections q (outTarget i) : SSet.{u})
  let t : (S ⊗ nerve (Under i) : SSet.{u}) _⦋2⦌ := (S.σ 1 x, (nerve (Under i)).σ 0 v)
  have ht₁ : (S ⊗ nerve (Under i) : SSet.{u}).δ 1 t = (x, v) :=
    Prod.ext (S.δ_comp_σ_self_apply (i := 1) x) ((nerve (Under i)).δ_comp_σ_succ_apply (i := 0) v)
  have ht₀ : (S ⊗ nerve (Under i) : SSet.{u}).δ 0 t = (S.σ 0 (S.δ 0 x), v) :=
    Prod.ext (S.δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) x)
      ((nerve (Under i)).δ_comp_σ_self_apply (i := 0) v)
  have ht₂ : (S ⊗ nerve (Under i) : SSet.{u}).δ 2 t =
      (x, (nerve (Under i)).σ 0 ((nerve (Under i)).δ 1 v)) :=
    Prod.ext (S.δ_comp_σ_succ_apply (i := 1) x)
      ((nerve (Under i)).δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) v)
  rw [← ht₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply, ht₂]
    have hF : (lift (𝟙 S) (SSet.const ((nerve (Under i)).δ 1 v)) ≫ outValue q i).app _ x =
        (outValue q i).app _ (x, (nerve (Under i)).σ 0 ((nerve (Under i)).δ 1 v)) := by
      rw [NatTrans.comp_app_apply, lift_id_const_app_one]
    obtain ⟨I⟩ := hx
    rw [← hF]
    exact isCoCartesianEdge_of_isInvertibleEdge hq ((Edge.mk x rfl rfl).map _)
      (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := (Edge.mk x rfl rfl).map _) rfl
        ⟨I.map (lift (𝟙 S) (SSet.const ((nerve (Under i)).δ 1 v)) ≫ outValue q i)⟩)
  · rw [← δ_naturality_apply, ht₀]
    have h := isCoCartesianEdge_uncurry_coCartesianSections (q := q) (g := outTarget i)
      (𝟙 (coCartesianSections q (outTarget i) : SSet.{u})) v (S.δ 0 x)
    rwa [Category.id_comp] at h

variable {q} in
/-- The sections on the arrows out of an object are equivalent to the fibre over it, by the value at
the identity. -/
theorem exists_isEquivalence_outValue (hq : IsCoCartesianFibration q) (i : J) :
    ∃ F : (coCartesianSections q (outTarget i) : SSet.{u}) ⟶
        (fibre q (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌) : SSet.{u}),
      IsEquivalence F ∧ F ≫ (fibre q (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌)).ι =
        lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ outValue q i := by
  have := hq.1
  have := quasicategory_coCartesianSections_point q (outTarget i)
  have := quasicategory_fibre q (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌)
  have hs : lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) (𝟙 (Δ[0] : SSet.{u})) ≫
      outTarget i = SSet.const (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌) := by
    rw [outTarget, lift_fst_assoc]
    exact (const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  obtain ⟨F, -, hF, hr⟩ := hq.exists_evaluation_trivialFibration (g := outTarget i)
    Under.mkIdInitial (hs ▸ isPullback_fibre_point q _)
  refine ⟨F, isEquivalence_of_trivialFibration F fun n => hr _
    (MorphismProperty.monomorphisms.infer_property _), hF.trans ?_⟩
  rw [outValue, ← Category.assoc, comp_lift, lift_snd, lift_fst]

variable {q} in
/-- **A coCartesian fibration over the nerve of a category is classified by a strict diagram**: that
of its coCartesian sections on the arrows out of the objects. -/
theorem exists_isClassifyingEquivalence_sectionDiagram [InnerFibration q]
    (hq : IsCoCartesianFibration q) :
    ∃ f : catElements (strictDiagram (sectionDiagram q)) ⟶ X,
      IsClassifyingEquivalence (strictDiagram (sectionDiagram q)) q f := by
  obtain ⟨f, hf, -⟩ := exists_isClassifyingEquivalence_strictDiagram (G := sectionDiagram q) hq
    (outValue q) (outValue_comp q) (outValue_natural q)
    (fun i x v hx => isCoCartesianEdge_outValue hq.1 i x v hx)
    (exists_isEquivalence_outValue hq)
  exact ⟨f, hf⟩

/-- The diagram of a small coCartesian fibration over a small category has small values. -/
theorem small_sectionDiagram [InnerFibration q] [Small.{w} J] (hX : ∀ n, Small.{w} (X.obj n))
    (i : J) (n : SimplexCategoryᵒᵖ) : Small.{w} (((sectionDiagram q).obj i).carrier.obj n) := by
  have : Small.{w} (Under i) := small_of_injective (β := Σ y : J, (i ⟶ y))
    (f := fun a => ⟨a.right, a.hom⟩) fun a b h => by
      obtain ⟨⟨⟨⟩⟩, y, f⟩ := a
      obtain ⟨⟨⟨⟩⟩, y', f'⟩ := b
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl : f = f' := eq_of_heq h
      rfl
  have : LocallySmall.{w} (Under i) := ⟨fun a b => small_of_injective (β := a.right ⟶ b.right)
    (f := fun g => g.right) fun g g' h => Under.UnderMorphism.ext h⟩
  have h := small_ihom (A := (nerve (Under i) : SSet.{u}))
    (fun m => small_functor (J := Fin (m.unop.len + 1))) hX n
  exact small_of_injective (β := ((ihom (nerve (Under i) : SSet.{u})).obj X).obj n)
    (f := fun x => x.1.1) fun x y h => Subtype.ext (Prod.ext h
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))

end ComplementaryLemmas

end
