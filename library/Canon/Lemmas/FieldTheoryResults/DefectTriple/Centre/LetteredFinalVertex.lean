/-
A final vertex among the maps on the lettered families.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredSection

/-!
# A final vertex among the maps on the lettered families

The maps on the lettered families over the indices that are `b` at the module colour, keep the
inert morphisms of the fibres and whose restriction to the families with their own letters keeps
all inert morphisms have a final vertex: a map that is the final pointed action on the small
families of each fibre (Lurie, *Higher algebra*, 4.7.1.34).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.splitSectionsAt`, `FieldTheoryResults.DefectTriple.letteredSections`.
* `FieldTheoryResults.DefectTriple.IsCentreSection.vertex`, with `isStronglyFinal_vertex`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat MonoidalClosed ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (b : V _⦋0⦌)

/-- A map on split families sends inert morphisms to coCartesian edges. -/
abbrev IsSplitInert (g : nerve SplitFamily.{u} ⟶ V) : Prop :=
  ∀ e, IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion.{u}).app _ e) →
    IsCoCartesianEdge q (g.app _ e)

/-- The inert-preserving maps on split families that are `b` at the module colour: the actions of
algebras on `b`. -/
abbrev splitSectionsAt : ((ihom (nerve SplitFamily.{u})).obj V).Subcomplex :=
  relativeSections q (nerveMap splitInclusion ≫ moduleEnvelope) (IsSplitInert q)
    (SSet.const (nerveEquiv.symm moduleColour.{u}) : Δ[0] ⟶ nerve SplitFamily.{u}) (SSet.const b)

/-- The maps on lettered families that are `b` at the module colour, keep the inert morphisms of
the fibres, and keep all those of the families with their own letters. -/
abbrev letteredSections : ((ihom (nerve LetteredFamily.{u})).obj V).Subcomplex :=
  relativeSections q (nerveMap letteredIndex)
    (fun s => (∀ S, LetterFibre.KeepsInert q
        (nerveMap (Functor.Fiber.fiberInclusion : LetterFibre S ⥤ LetteredFamily.{u}) ≫ s)) ∧
      IsSplitInert q (nerveMap LetteredFamily.ownLetters ≫ s))
    (chainsInSome IsModuleLettered).ι (SSet.const b)

variable {q b}

/-- A single relative section. -/
theorem homVertexEquiv_mem_relativeSections {A W S : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S}
    {P : (W ⟶ V) → Prop} {m : A ⟶ W} {B : A ⟶ V} (f : W ⟶ V) (hv : f ≫ q = v)
    (hm : m ≫ f = B) (hP : P f) :
    homVertexEquiv W V f ∈ (relativeSections q v P m B).obj (op ⦋0⦌) := by
  refine ⟨⟨(vertex_mem_fibre_iff _ _ _).2 ?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩,
    (vertex_mem_fibre_iff _ _ _).2 ?_⟩
  · refine (homVertexEquiv W S).symm.injective ?_
    rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hv]
  · change P _
    rwa [Equiv.symm_apply_apply]
  · refine (homVertexEquiv A V).symm.injective ?_
    rw [homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hm]

/-- The map of a relative section. -/
theorem lift_uncurry_eq {A W S : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S}
    {P : (W ⟶ V) → Prop} {m : A ⟶ W} {B : A ⟶ V} (f : W ⟶ V)
    (h : homVertexEquiv W V f ∈ (relativeSections q v P m B).obj (op ⦋0⦌)) :
    lift (𝟙 W) (SSet.const (⟨_, h⟩ : (relativeSections q v P m B : SSet.{u}) _⦋0⦌)) ≫
      uncurry (relativeSections q v P m B).ι = f :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans (Equiv.symm_apply_apply _ f)

/-- The chains of module colours among the split families are constant. -/
theorem module_comp_toFamily :
    (chainsInSome IsModuleLettered.{u}).ι ≫ nerveMap LetteredFamily.toFamily =
      SSet.const (nerveEquiv.symm moduleColour.{u}) := by
  ext d ⟨x, hx⟩
  let c : ComposableArrows LetteredFamily.{u} d.unop.len := x
  refine CategoryTheory.Functor.ext (F := c ⋙ LetteredFamily.toFamily)
    (fun i => hx.choose_spec i) fun i j f => ?_
  exact (eq_eqToHom_of_moduleColour (hx.choose_spec i) (hx.choose_spec j) _).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

/-- The times of a chain, as a simplex. -/
abbrev timeMap (J : Type u) [Category.{0} J] (k : ℕ) : nerve (J × Fin (k + 1)) ⟶ Δ[k] where
  app d := ↾fun x => stdSimplex.objMk
    ⟨fun i => ((x : ComposableArrows (J × Fin (k + 1)) d.unop.len).obj i).2, fun _ _ h =>
      leOfHom ((x : ComposableArrows (J × Fin (k + 1)) d.unop.len).map (homOfLE h)).2⟩
  naturality _ _ _ := rfl

/-- A chain at given times. -/
abbrev withTimes (J : Type u) [Category.{0} J] (k : ℕ) :
    nerve J ⊗ Δ[k] ⟶ nerve (J × Fin (k + 1)) where
  app d := ↾fun y => Functor.prod' (y.1 : ComposableArrows J d.unop.len)
    (stdSimplex.asOrderHom y.2).monotone.functor
  naturality _ _ _ := rfl

namespace IsCentreSection

variable {z : (smallSections q b : SSet.{u}) _⦋0⦌} {G : nerve LetteredFamily.{u} ⟶ V}

/-- With their own letters inert morphisms go to coCartesian edges. -/
theorem isSplitInert_ownLetters [IsSymmetricMonoidal q] (hG : IsCentreSection q z G)
    (hz : IsStronglyFinal z) : IsSplitInert q (nerveMap LetteredFamily.ownLetters ≫ G) := by
  intro e he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (fun e => IsCoCartesianEdge q (G.app (op ⦋1⦌) e))
    (nerveMap_app_mk₁ LetteredFamily.ownLetters f)).mpr (hG.isCoCartesianEdge hz _ fun t => ?_)
  obtain ⟨ι, hι⟩ := exists_fibre_singleton _
    ((congrArg (IsCoCartesianEdge moduleEnvelope) (nerveMap_app_mk₁ splitInclusion f)).mp he)
  exact ⟨ι t, hι t⟩

variable [IsSymmetricMonoidal q]

/-- The section, as a vertex. -/
def vertex (hG : IsCentreSection q z G) (hz : IsStronglyFinal z) :
    (letteredSections q b : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv _ V G, homVertexEquiv_mem_relativeSections G hG.comp_eq hG.module_eq
    ⟨hG.keepsInert, hG.isSplitInert_ownLetters hz⟩⟩

/-- **The section is final.** -/
theorem isStronglyFinal_vertex (hG : IsCentreSection q z G) (hz : IsStronglyFinal z)
    {t : ∀ S : Letters.{u}, nerve (LetterFibre S) ⟶ V}
    (hd : IsFinalDatum q LetteredFamily.toLetters letteredIndex IsModuleLettered (SSet.const b)
      (fun _ => LetterFibre.KeepsInert q) t)
    (ht : ∀ S, nerveMap Functor.Fiber.fiberInclusion ≫ G = t S) :
    IsStronglyFinal (hG.vertex hz) := by
  intro k σ hσ
  let A : (nerve LetteredFamily.{u}).Subcomplex := chainsInSome IsModuleLettered
  let T : (Δ[k + 1] : SSet.{u}).Subcomplex := ∂Δ[k + 1]
  let g : nerve LetteredFamily.{u} ⊗ (T : SSet.{u}) ⟶ V :=
    nerve LetteredFamily.{u} ◁ σ ≫ uncurry (letteredSections q b).ι
  have hgA : A.ι ▷ (T : SSet.{u}) ≫ g = fst _ _ ≫ SSet.const b :=
    (whisker_exchange_assoc _ _ _).symm.trans ((congrArg ((A : SSet.{u}) ◁ σ ≫ ·)
      whiskerRight_uncurry_relativeSections).trans (whiskerLeft_fst_assoc _ _ _))
  obtain ⟨g', hg₁, hg₂⟩ : ∃ g' : (Subcomplex.unionProd A T : SSet.{u}) ⟶ V,
      Subcomplex.unionProd.ι₁ A T ≫ g' = g ∧
        Subcomplex.unionProd.ι₂ A T ≫ g' = fst _ _ ≫ SSet.const b := by
    refine ⟨(Subcomplex.unionProd.isPushout A T).desc g (fst _ _ ≫ SSet.const b) ?_,
      (Subcomplex.unionProd.isPushout A T).inl_desc _ _ _,
      (Subcomplex.unionProd.isPushout A T).inr_desc _ _ _⟩
    rw [hgA, whiskerLeft_fst_assoc]
  let U := chainsInSome (timeClasses (avoids (T := Fin (k + 2))) (IsModuleLettered.{u}))
  let split : nerve (LetteredFamily.{u} × Fin (k + 2)) ⟶ nerve LetteredFamily.{u} ⊗ Δ[k + 1] :=
    lift (nerveMap (CategoryTheory.Prod.fst _ _)) (timeMap LetteredFamily.{u} (k + 1))
  let Gd : (U : SSet.{u}) ⟶ V := Subcomplex.lift (U.ι ≫ split) (by
    rintro d _ ⟨⟨x, l | a, hx⟩, rfl⟩
    · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
      exact fun hs => (hs l).elim fun i hi => hx i hi
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨a, hx⟩)) ≫ g'
  have hslice : ∀ {i l : Fin (k + 2)} (h : avoids l i),
      timeSlice IsModuleLettered h ≫ Gd = lift (𝟙 _) (SSet.const (σ.app _
        (boundaryVertex k i))) ≫ uncurry (letteredSections q b).ι := fun {i l} h => by
    refine Eq.trans (b := lift (𝟙 _) (SSet.const (boundaryVertex k i)) ≫ g) ?_ ?_
    · rw [← hg₁]
      ext d x
      exact congrArg (g'.app d) (Subtype.ext (Prod.ext rfl rfl))
    · rw [lift_whiskerLeft_assoc, const_comp]
  obtain ⟨G', hG', hG'q⟩ := hd.exists_fill (IsSymmetricMonoidal.isCoCartesianFibration (p := q)) Gd
    (by
      have hg' : g' ≫ q = (Subcomplex.unionProd A T).ι ≫ fst _ _ ≫ nerveMap letteredIndex := by
        refine (Subcomplex.unionProd.isPushout A T).hom_ext ?_ ?_
        · rw [← Category.assoc, hg₁]
          refine (Category.assoc _ _ _).trans ((congrArg (nerve LetteredFamily.{u} ◁ σ ≫ ·)
            uncurry_relativeSections_comp).trans ((whiskerLeft_fst_assoc _ _ _).trans ?_))
          rfl
        · rw [← Category.assoc, hg₂, Category.assoc]
          exact congrArg (fst _ _ ≫ ·) hd.fA_comp
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg').trans rfl))
    (fun d x a h => by
      refine Eq.trans ?_ (congrArg (fun φ => φ.app d
        (⟨(nerveMap (CategoryTheory.Prod.fst _ _)).app d x, a, h⟩,
        (timeMap LetteredFamily.{u} (k + 1)).app d x)) hg₂)
      exact congrArg (g'.app d) (Subtype.ext rfl))
    (fun {i l} h S => by
      rw [hslice h]
      exact (relativeSections_vertex (σ.app _ (boundaryVertex k i))).1.1 S)
    (fun {l} h S => by
      rw [hslice h, hσ]
      exact (congrArg (_ ≫ ·) (lift_uncurry_eq G _)).trans (ht S))
  have hG'b : nerve LetteredFamily.{u} ◁ T.ι ≫ withTimes LetteredFamily.{u} (k + 1) ≫ G' = g := by
    ext d ⟨x, s, hs⟩
    obtain ⟨l, hl⟩ : ∃ l, ∀ i, stdSimplex.asOrderHom s i ≠ l := by
      by_contra h
      push Not at h
      exact hs h
    refine (congrArg (fun φ => φ.app d
      ⟨(withTimes LetteredFamily.{u} (k + 1)).app d (x, s), .inl l, hl⟩) hG').trans ?_
    refine Eq.trans ?_ (congrArg (fun φ => φ.app d (x, ⟨s, hs⟩)) hg₁)
    exact congrArg (g'.app d) (Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))))
  have hmem : Subcomplex.range (curry (withTimes LetteredFamily.{u} (k + 1) ≫ G')) ≤
      letteredSections q b := by
    refine range_curry_le_relativeSections _ ?_ ?_ fun s => ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG'q).trans rfl)
    · ext d ⟨⟨x, hx⟩, s⟩
      refine (congrArg (fun φ => φ.app d
        ⟨(withTimes LetteredFamily.{u} (k + 1)).app d (x, s), .inr hx.choose, hx.choose_spec⟩)
          hG').trans ?_
      refine Eq.trans ?_ (congrArg (fun φ => φ.app d (⟨x, hx⟩, s)) hg₂)
      exact congrArg (g'.app d) (Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))))
    · obtain ⟨s', rfl⟩ : ∃ s', T.ι.app _ s' = s :=
        ⟨⟨s, by simp [T, boundary_obj_eq_univ]⟩, rfl⟩
      have e : lift (𝟙 (nerve LetteredFamily.{u})) (SSet.const (T.ι.app _ s')) ≫
          withTimes LetteredFamily.{u} (k + 1) ≫ G' =
          lift (𝟙 _) (SSet.const s') ≫ g := by
        rw [← hG'b, lift_whiskerLeft_assoc, const_comp]
      rw [e, lift_whiskerLeft_assoc, const_comp]
      exact (relativeSections_vertex (σ.app _ s')).1
  refine ⟨Subcomplex.lift (curry (withTimes LetteredFamily.{u} (k + 1) ≫ G')) hmem, ?_⟩
  rw [← cancel_mono (letteredSections q b).ι, Category.assoc, Subcomplex.lift_ι]
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left]
  exact hG'b

end IsCentreSection

end FieldTheoryResults.DefectTriple

end
