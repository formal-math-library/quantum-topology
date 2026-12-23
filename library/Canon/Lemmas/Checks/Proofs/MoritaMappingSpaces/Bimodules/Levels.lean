import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.BimoduleChains
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Arrows

/-!
# Composite algebras in the bimodules as a strict fibre

The composite algebras of shape `I'` in the bimodules between `A` and `B` are the composite algebras
of shape `([1], I')` which are `A` and `B` at the two ends of the interval.  Their chains of maps
are the strict fibre of source and target in the uple space of composite algebras.

## Main results

* `Checks.MoritaMapping.isPullback_toLevels`: the composite algebras at a level
* `Checks.MoritaMapping.exists_isPullback_levels`: the chains of their maps
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat.NUpleSimplicialSpace hiding core
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C T : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  (hd : ∀ (k : Fin (m + 1) → SimplexCategory)
  (M : NDelta.over.{u} ((initFunctor m).obj k) ⟶ (deltaBimodules p A B : SSet.{u})),
  M ≫ deltaBimodules.proj p A B = NDelta.overProj.{u} _ →
    (DeltaAlg.IsComposite (deltaBimodules.proj p A B) _ M ↔
      DeltaAlg.IsComposite p _ (inv (arrowPair.{u} k) ≫ family M)))

variable (h : PredStable p (DeltaAlg.IsComposite p))

/-- Restriction of a family of composite algebras to an end of the interval is constant at an
algebra exactly when this is so for triples. -/
theorem comp_restrAlg_eq_iff {k : Fin (m + 1) → SimplexCategory} (v : Fin 2)
    {D : NDelta.{u} (m + 1) ⟶ C}
    {a : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k) : SSet.{u})}
    (ha : a ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ D)))
    (g : T ⟶ (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋1⦌ k) : SSet.{u}))
    (G : interval.{u} ⊗ NDelta.over.{u} ((initFunctor m).obj k) ⊗ T ⟶ C)
    (hG : MonoidalClosed.uncurry (g ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι) =
      arrowAssoc.{u} k T ≫ G) (t : T ⟶ Δ[0]) :
    g ≫ restrAlg h (levelEnd k v) = t ≫ a ↔
      NDelta.endpoint.{u} v ▷ _ ≫ G =
        NDelta.{u} 1 ◁ (fst _ T ≫ NDelta.overProj.{u} _) ≫ inv (NDelta.split.{u} m) ≫ D := by
  rw [← overMap_comp_eq_iff, ← hG, ← cancel_mono (predAlg p (DeltaAlg.IsComposite p) _).ι,
    Category.assoc t, ha, SSet.comp_const]
  have h₁ : (g ≫ restrAlg h (levelEnd k v)) ≫
      (predAlg p (DeltaAlg.IsComposite p) _).ι = (g ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι) ≫
        (MonoidalClosed.pre (overMap.{u} (levelEnd k v))).app C := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (g ≫ ·) (Subcomplex.lift_ι _ _)
  have h₂ : fst _ T ≫ NDelta.overProj.{u} _ ≫ D = MonoidalClosed.uncurry
      (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} (levelShape ⦋0⦌ k) ≫ D))) := by
    rw [uncurry_const_eq_fst_comp, Equiv.symm_apply_apply]
  rw [h₁, h₂, ← MonoidalClosed.uncurry_pre_app]
  exact MonoidalClosed.uncurry_injective.eq_iff.symm

/-- The composite algebras in the bimodules are the composite algebras of the longer shape with the
two given algebras at the ends. -/
theorem isPullback_toLevels (k : Fin (m + 1) → SimplexCategory)
    {a b : Δ[0] ⟶ (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k) : SSet.{u})}
    (ha : a ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ A)))
    (hb : b ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ B))) :
    IsPullback (toLevels hd k) (stdSimplex.isTerminalObj₀.from _)
      (lift (restrAlg h (levelEnd k 0))
        (restrAlg h (levelEnd k 1))) (lift a b) := by
  let r := deltaBimodules.proj p A B
  let Q := predAlg r (DeltaAlg.IsComposite r) ((initFunctor m).obj k)
  let Q' := predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋1⦌ k)
  have hu : ∀ {T : SSet.{u}} (g : T ⟶ (Q : SSet.{u})),
      MonoidalClosed.uncurry (g ≫ Q.ι) ≫ r = fst _ _ ≫ NDelta.overProj.{u} _ :=
    fun g => uncurry_predAlg_comp g
  refine IsPullback.mk' ?_ (fun T u v huv _ => ?_) fun T u v huv => ?_
  · have e := endpoint_family (MonoidalClosed.uncurry (𝟙 (Q : SSet.{u}) ≫ Q.ι))
    have e' := uncurry_comp_toLevels hd (𝟙 (Q : SSet.{u}))
    rw [hu] at e
    rw [Category.id_comp (toLevels hd k)] at e'
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
      (comp_restrAlg_eq_iff h 0 ha _ _ e' _).2 (e 0),
      (comp_restrAlg_eq_iff h 1 hb _ _ e' _).2 (e 1)]
  · have e := congrArg (fun t => MonoidalClosed.uncurry (t ≫ Q'.ι)) huv
    rw [uncurry_comp_toLevels, uncurry_comp_toLevels, cancel_epi] at e
    exact (cancel_mono Q.ι).1 (MonoidalClosed.uncurry_injective
      (hom_deltaBimodules_ext e ((hu u).trans (hu v).symm)))
  · let U := MonoidalClosed.uncurry (u ≫ Q'.ι)
    let G := inv (arrowAssoc.{u} k T) ≫ U
    have hG : U = arrowAssoc.{u} k T ≫ G := (IsIso.hom_inv_id_assoc _ _).symm
    have hUp : U ≫ p = fst _ _ ≫ NDelta.overProj.{u} _ := uncurry_predAlg_comp u
    have h₀ := (comp_restrAlg_eq_iff h 0 ha u G hG v).1 (by simpa using huv =≫ fst _ _)
    have h₁ := (comp_restrAlg_eq_iff h 1 hb u G hG v).1 (by simpa using huv =≫ snd _ _)
    obtain ⟨g, hg, hgr⟩ := exists_family (A := A) (B := B) G (fst _ T ≫ NDelta.overProj.{u} _)
      (by rw [Category.assoc, hUp, IsIso.inv_comp_eq, arrowAssoc_comp])
      (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (fun e t he => by
        have hi : NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _
            ((arrowPair.{u} k).app _ (e, (NDelta.over.{u} _).σ 0 t.1))) := by
          have e₁ := congrArg (fun z => z.app _ (e, (NDelta.over.{u} _).σ 0 t.1))
            (arrowPair_comp_overProj.{u} k)
          have e₂ : (NDelta.overProj.{u} ((initFunctor m).obj k)).app _
              ((NDelta.over.{u} _).σ 0 t.1) =
                (NDelta.{u} m).σ 0 ((NDelta.overProj.{u} _).app _ t.1) :=
            NatTrans.naturality_apply _ _ _
          refine (congrArg NDelta.IsInertEdge e₁).mpr ((congrArg (fun z =>
            NDelta.IsInertEdge ((intervalBase.{u} m).app _ (e, z))) e₂).mpr ?_)
          exact isInertEdge_intervalBase he _
        have e₃ : arrowPair.{u} k ≫ lift (𝟙 _) (SSet.const t.2) ≫ U =
            interval.{u} ◁ lift (𝟙 _) (SSet.const t.2) ≫ G := by
          rw [hG, ← Category.assoc (lift _ _), lift_comp_arrowAssoc, Category.assoc,
            IsIso.hom_inv_id_assoc]
        have e₄ := congrArg (fun z => z.app _ (e, (NDelta.over.{u} _).σ 0 t.1)) e₃
        have h₂ := DeltaAlg.IsComposite.isCoCartesianEdge (mem_predAlg u t.2) hi
        exact (congrArg (IsCoCartesianEdge p) (e₄.trans (congrArg (fun z => G.app (op ⦋1⦌) (e, z))
          (lift_id_const_app_one t.2 ((NDelta.over.{u} _).σ 0 t.1))))).mp h₂)
    obtain ⟨w, hw⟩ := exists_hom_predAlg (q := r) (P := DeltaAlg.IsComposite r) g hgr fun t => by
        refine (hd k _ ?_).2 ?_
        · rw [Category.assoc, hgr, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · rw [family_precomp, ← Category.assoc, ← lift_comp_arrowAssoc, Category.assoc, hg, ← hG]
          exact mem_predAlg u t
    refine ⟨w, (cancel_mono Q'.ι).1 (MonoidalClosed.uncurry_injective ?_),
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    rw [uncurry_comp_toLevels]
    exact (congrArg (fun t => arrowAssoc.{u} k T ≫ family t) hw).trans
      ((congrArg (arrowAssoc.{u} k T ≫ ·) hg).trans hG.symm)

include hd in
/-- The composite algebras in the bimodules between two algebras are the strict fibre of source and
target over these algebras. -/
theorem exists_isPullback_levels [InnerFibration p]
    (hr : PredStable (deltaBimodules.proj p A B) (DeltaAlg.IsComposite (deltaBimodules.proj p A B)))
    {x y : (predUple h).Obj} (hx : objMap (predUpleIncl h) x = algObj A)
    (hy : objMap (predUpleIncl h) y = algObj B) :
    ∃ e : predUple hr ⟶ (predUple h).curry _⦋1⦌, ∀ k, IsPullback (e.app k) ((toTerminal _).app k)
      (endsAt (predUple h).curry k)
      (lift (((predUple h).objPoint x).app k) (((predUple h).objPoint y).app k)) := by
  refine ⟨⟨fun k => coreMap ((ihom (stdSimplex.{u}.obj (k.unop (Fin.last m)))).map
    (toLevels hd k.unop)), fun k k' φ => ?_⟩, fun k => ?_⟩
  · let D := stdSimplex.{u}.obj (k.unop (Fin.last m))
    let D' := stdSimplex.{u}.obj (k'.unop (Fin.last m))
    let θ := MonoidalClosed.pre (stdSimplex.{u}.map (φ.unop (Fin.last m)))
    change coreMap ((ihom D).map (restrAlg hr ((initFunctor m).map φ.unop)) ≫ θ.app _) ≫
        coreMap ((ihom D').map (toLevels hd k'.unop)) =
      coreMap ((ihom D).map (toLevels hd k.unop)) ≫
        coreMap ((ihom D).map (restrAlg h (levelMap (𝟙 ⦋1⦌) φ.unop)) ≫ θ.app _)
    rw [← coreMap_comp, ← coreMap_comp, Category.assoc, ← θ.naturality, ← Category.assoc,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      toLevels_comp_restrAlg]
  · obtain ⟨a, ha, ha'⟩ := exists_objPoint_eq h hx k _ rfl
    obtain ⟨b, hb, hb'⟩ := exists_objPoint_eq h hy k _ rfl
    have := innerFibration_ends h k.unop
    have hQ : ∀ I : Fin (m + 1) → SimplexCategory,
        Quasicategory (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) := fun I =>
      quasicategory_inf_fullSubcomplex _ _
    have := hQ (levelShape ⦋0⦌ k.unop)
    have := hQ (levelShape ⦋1⦌ k.unop)
    rw [endsAt, vertexAt_predUple, vertexAt_predUple]
    exact isPullback_coreMap_ihom_map (liftsEquivalences_ends h k.unop)
      (isPullback_toLevels hd h k.unop ha hb) _ ha' hb' _

end Checks.MoritaMapping

end
