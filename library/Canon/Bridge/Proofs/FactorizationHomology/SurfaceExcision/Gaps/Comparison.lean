/-
The bar construction of a cocone on configurations of gaps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Descent

/-!
# The comparison with the bar construction

A cocone on configurations of gaps and the pull-back along the gaps of the cocone of its family
on the collage are the ends of one family with a further parameter, which on the thick
configurations is the family of the arrows to the gaps.

## Main results

* `FactorizationHomology.Bridge.GapData.exists_comparison`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Limits Canon
open scoped Simplicial

universe u

namespace FactorizationHomology.Bridge.GapData

variable {X : SSet.{u}} [SSet.Quasicategory X]
  {k : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
  {g : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[1]) ⟶ X}

/-- An end of the interval, as a vertex. -/
abbrev endPoint (b : Bool) : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.const 1 (cond b 1 0) _

/-- The two cocones compared, on copies of small cylinders. -/
noncomputable abbrev compared
    (k : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⊗ Δ[1] ⟶ X)
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[1]) ⟶ X) (e : Bool) :
    SSet.uliftFunctor.{u, 0}.obj (nerve GapData ⊗ Δ[1]) ⟶ X :=
  cond e (SSet.uliftFunctor.{u, 0}.map (nerveMap gaps ▷ Δ[1]) ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap (FunctorCollage.inclRight thickGaps) ▷ Δ[1]) ≫ g)
    (ofUlift _ ≫ k)

omit [SSet.Quasicategory X] in
/-- Equal diagrams send inclusions with the same gaps to equivalences together. -/
theorem InvertsSameGaps.congr {f f' : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⟶ X}
    (h : f = f') (hf : InvertsSameGaps f) : InvertsSameGaps f' := by
  subst h
  exact hf

omit [SSet.Quasicategory X] in
/-- At each end, both cocones send inclusions with the same gaps to equivalences. -/
theorem invertsSameGaps_corner (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) (hg : IsBarFamily k z g) (b e : Bool) :
    InvertsSameGaps
      (SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const (endPoint b))) ≫ compared k g e) := by
  cases e <;> cases b
  · exact hinv.congr (start_ofUlift _ k).symm
  · exact InvertsSameGaps.congr ((end_ofUlift _ k).trans hk).symm (invertsSameGaps_const z)
  · exact invertsSameGaps_gaps
      (SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const (endPoint false))) ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (FunctorCollage.inclRight thickGaps) ▷ Δ[1]) ≫ g)
  · have h : SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const (endPoint true))) ≫
        compared k g true = SSet.const z :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        hg.app_last ((nerveMap (FunctorCollage.inclRight thickGaps)).app m
          ((nerveMap gaps).app m x.down)) _ fun _ ↦ rfl
    exact InvertsSameGaps.congr h.symm (invertsSameGaps_const z)

/-- The cylinder of the arrows from thick configurations to their gaps, with the parameters of a
cocone. -/
noncomputable def unitSquare : nerve Thick ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶
    nerve (FunctorCollage thickGaps) ⊗ Δ[1] :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      (SSet.NerveFunctor.nerveHomotopy (FunctorCollage.unit thickGaps)).h)
    (snd _ _ ≫ fst _ _)

/-- The cylinder starts at the inclusion in the collage. -/
theorem unitSquare_start {m : SimplexCategoryᵒᵖ} (x : (nerve Thick).obj m)
    (i : (Δ[1] : SSet.{0}).obj m) :
    unitSquare.app m (x, (i, NerveSection.intervalEnds.app m false)) =
      ((nerveMap (FunctorCollage.inclLeft thickGaps)).app m x, i) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.NerveFunctor.nerveHomotopy (FunctorCollage.unit thickGaps)).h₀ m) x
  refine Prod.ext (Eq.trans ?_ h) rfl
  refine congrArg ((SSet.NerveFunctor.nerveHomotopy (FunctorCollage.unit thickGaps)).h.app m)
    (Prod.ext rfl ?_)
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ ↦ rfl)))

/-- The cylinder ends at the gaps. -/
theorem unitSquare_end {m : SimplexCategoryᵒᵖ} (x : (nerve Thick).obj m)
    (i : (Δ[1] : SSet.{0}).obj m) :
    unitSquare.app m (x, (i, NerveSection.intervalEnds.app m true)) =
      ((nerveMap (FunctorCollage.inclRight thickGaps)).app m
        ((nerveMap thickGaps).app m x), i) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.NerveFunctor.nerveHomotopy (FunctorCollage.unit thickGaps)).h₁ m) x
  refine Prod.ext (Eq.trans ?_ h) rfl
  refine congrArg ((SSet.NerveFunctor.nerveHomotopy (FunctorCollage.unit thickGaps)).h.app m)
    (Prod.ext rfl ?_)
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ ↦ rfl)))

omit [SSet.Quasicategory X] in
/-- The family on the collage joins the two cocones on the thick configurations. -/
theorem app_unitSquare_end (hg : IsBarFamily k z g) {m : SimplexCategoryᵒᵖ}
    (x : (nerve Thick).obj m) (i : (Δ[1] : SSet.{0}).obj m) (e : Bool) :
    g.app m ⟨unitSquare.app m (x, (i, NerveSection.intervalEnds.app m e))⟩ =
      (compared k g e).app m ⟨((nerveMap thickIncl).app m x, i)⟩ := by
  cases e
  · rw [unitSquare_start]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hg.left m) ⟨(x, i)⟩
  · rw [unitSquare_end]
    rfl

/-- The parameters at which the two cocones are given. -/
noncomputable abbrev ends :
    (Δ[1] : SSet.{0}) ⊗ (Functor.const SimplexCategoryᵒᵖ).obj Bool ⟶ Δ[1] ⊗ Δ[1] :=
  (Δ[1] : SSet.{0}) ◁ NerveSection.intervalEnds

instance : Mono ends := by
  have : ∀ m, Mono (ends.app m) := fun m ↦ (mono_iff_injective _).2 fun p q h ↦
    Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (NerveSection.intervalEnds.app m)).1 inferInstance
        (congrArg Prod.snd h :))
  exact NatTrans.mono_of_mono_app _

/-- The two cocones, as one map. -/
noncomputable def comparedPair
    (k : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⊗ Δ[1] ⟶ X)
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[1]) ⟶ X) :
    SSet.uliftFunctor.{u, 0}.obj
      (nerve GapData ⊗ ((Δ[1] : SSet.{0}) ⊗ (Functor.const SimplexCategoryᵒᵖ).obj Bool)) ⟶ X where
  app m := ↾fun p ↦ (compared k g p.down.2.2).app m ⟨(p.down.1, p.down.2.1)⟩
  naturality m _ q := ConcreteCategory.hom_ext _ _ fun p ↦
    NatTrans.naturality_apply (compared k g p.down.2.2) q
      (⟨(p.down.1, p.down.2.1)⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve GapData ⊗ Δ[1])).obj m)

/-- Both cocones are extended from the thick configurations at both ends. -/
theorem isExtendedAlong_comparedPair (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) (hg : IsBarFamily k z g)
    (a : ((Δ[1] : SSet.{0}) ⊗ (Functor.const SimplexCategoryᵒᵖ).obj Bool) _⦋0⦌) :
    IsExtendedAlong thickIncl
      (SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const a)) ≫ comparedPair k g) := by
  obtain ⟨b, e⟩ := a
  obtain ⟨b, rfl⟩ := exists_eq_end b
  refine isExtendedAlong_thickIncl
    (InvertsSameGaps.congr ?_ (invertsSameGaps_corner hk hinv hg b e))
  exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

omit [SSet.Quasicategory X] in
/-- The pair of cocones and the family on the collage agree on the thick configurations. -/
theorem comparedPair_thick (hg : IsBarFamily k z g) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl ▷ _) ≫ comparedPair k g =
      SSet.uliftFunctor.{u, 0}.map (nerve Thick ◁ ends) ≫
        SSet.uliftFunctor.{u, 0}.map unitSquare ≫ g :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    (app_unitSquare_end hg p.down.1 p.down.2.1 p.down.2.2).symm

omit [SSet.Quasicategory X] in
/-- The pair of cocones at one parameter, on the thick configurations. -/
theorem comparedPair_thick_vertex (hg : IsBarFamily k z g)
    (a : ((Δ[1] : SSet.{0}) ⊗ (Functor.const SimplexCategoryᵒᵖ).obj Bool) _⦋0⦌) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl) ≫
        SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const a)) ≫ comparedPair k g =
      SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const (ends.app _ a))) ≫
        SSet.uliftFunctor.{u, 0}.map unitSquare ≫ g := by
  have e₁ : nerveMap thickIncl ≫ lift (𝟙 _) (SSet.const a) =
      lift (𝟙 _) (SSet.const a) ≫ nerveMap thickIncl ▷ _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, Category.assoc, lift_snd, whiskerRight_snd, lift_snd, SSet.comp_const]
  have e₂ : lift (𝟙 (nerve Thick)) (SSet.const a) ≫ nerve Thick ◁ ends =
      lift (𝟙 _) (SSet.const (ends.app _ a)) := by
    rw [lift_whiskerLeft, SSet.const_comp]
  rw [← Category.assoc, ← Functor.map_comp, e₁, Functor.map_comp, Category.assoc,
    comparedPair_thick hg, ← Category.assoc, ← Functor.map_comp, e₂]

/-- A family joining the two cocones on all configurations. -/
theorem exists_comparison (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) (hg : IsBarFamily k z g) :
    ∃ G : SSet.uliftFunctor.{u, 0}.obj (nerve GapData ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1])) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map (nerve GapData ◁ ends) ≫ G = comparedPair k g ∧
      SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl ▷ _) ≫ G =
        SSet.uliftFunctor.{u, 0}.map unitSquare ≫ g := by
  obtain ⟨G, hG₁, hG₂, -⟩ := exists_family_isExtendedAlong thickIncl
    (fun _ _ h ↦ Subtype.ext h) ends (comparedPair k g)
    (SSet.uliftFunctor.{u, 0}.map unitSquare ≫ g) (comparedPair_thick hg)
    (isExtendedAlong_comparedPair hk hinv hg) (fun b ↦ by
      obtain ⟨i, e⟩ := b
      obtain ⟨e, rfl⟩ := exists_eq_end e
      exact ⟨_, isExtendedAlong_comparedPair hk hinv hg (i, e),
        comparedPair_thick_vertex hg (i, e)⟩)
  exact ⟨G, hG₁, hG₂⟩

/-- The arrow from a thick configuration to its gaps is an equivalence at the start. -/
theorem isEquivalenceEdge_unit (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) (hg : IsBarFamily k z g)
    {b : ℕ} (a : Fibre b) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const (endPoint false))) ≫ g).app (op ⦋1⦌)
        ⟨ComposableArrows.mk₁ ((collageArrow b).obj a).hom⟩)) := by
  refine (hg.extended (endPoint false)).isEquivalenceEdge_hom _ (collageArrow b)
    (isWeakEquivalence_structuredArrow_collageArrow b)
    (isWeakEquivalence_terminalFrom_nerve_fibre b)
    (fun {I J} q ↦ ?_) a
  refine isEquivalenceEdge_mk'_congr ?_
    (hinv (thickIncl.map ((fibreArrow b).map q).left) (isIso_gaps_map_fibre b q))
  let w : (nerve Thick) _⦋1⦌ := ComposableArrows.mk₁ ((fibreArrow b).map q).left
  refine Eq.trans ?_ (Eq.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg.left (op ⦋1⦌))
      ⟨(w, (SSet.const (endPoint false) : nerve Thick ⟶ _).app _ w)⟩).symm ?_)
  · refine congrArg (k.app (op ⦋1⦌)) (Prod.ext (congrArg ULift.up ?_) ?_)
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
  · refine congrArg (g.app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext ?_ rfl))
    refine ComposableArrows.ext₁ rfl rfl ?_
    show ((fibreArrow b).map q).left = 𝟙 _ ≫ ((fibreArrow b).map q).left ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end FactorizationHomology.Bridge.GapData
