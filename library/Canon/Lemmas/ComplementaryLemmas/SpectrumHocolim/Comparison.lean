import Canon.AlgebraicTopology.HomotopyColimit.SimplicialReplacement
import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Basic

/-!
# Levels of homotopy colimits and the simplicial replacement

Level `n` of the homotopy colimit of a diagram `D` of orthogonal spectra is the realization of the
simplicial replacement of `j ↦ D(j)ₙ` with the realization for the base points collapsed.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace ComplementaryLemmas

namespace spectrumHocolim

variable {J : Type u} [SmallCategory J] (D : J ⥤ OrthogonalSpectrum.{u}) (n : ℕ)

/-- Level `n` of the terms of a diagram. -/
def levelDiagram : J ⥤ TopCat.{u} where
  obj j := TopCat.of ((D.obj j).X n)
  map f := TopCat.ofHom ⟨(D.map f).f n, (D.map f).continuous_f n⟩
  map_id j := by
    rw [D.map_id]
    rfl
  map_comp f g := by
    rw [D.map_comp]
    rfl

/-- The base points of the terms. -/
def basePoints : (Functor.const J).obj (TopCat.of PUnit.{u + 1}) ⟶ levelDiagram D n where
  app j := TopCat.ofHom ⟨fun _ => (D.obj j).base n, continuous_const⟩
  naturality _ _ f := TopCat.hom_ext (ContinuousMap.ext fun _ => ((D.map f).f_base n).symm)

/-- The map of simplicial replacements given by a map of diagrams. -/
noncomputable def replacementMap {F G : J ⥤ TopCat.{u}} (φ : F ⟶ G) :
    F.simplicialReplacement' ⟶ G.simplicialReplacement' :=
  SimplicialObject.twoSidedBarMap _ (𝟙 _) φ

section

variable (F : J ⥤ TopCat.{u})

/-- The summand of a chain. -/
noncomputable def summand {k : ℕ} (c : ComposableArrows J k) :
    F.obj (c.obj 0) ⟶ F.simplicialReplacement'.obj (op ⦋k⦌) :=
  Limits.Sigma.ι (fun c : ComposableArrows J k => F.obj (c.obj 0)) c

theorem summand_map {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (c : ComposableArrows J k) :
    summand F c ≫ F.simplicialReplacement'.map θ.op =
      F.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
        summand F (θ.toOrderHom.monotone.functor ⋙ c) := by
  refine (Limits.Sigma.ι_desc _ c).trans ?_
  refine congrArg (· ≫ summand F (θ.toOrderHom.monotone.functor ⋙ c)) ?_
  exact Category.id_comp _

/-- The chain of a point of the simplicial replacement, and its point in the diagram. -/
noncomputable def chainOf {k : ℕ} : F.simplicialReplacement'.obj (op ⦋k⦌) ⟶
    TopCat.of (Σ c : ComposableArrows J k, F.obj (c.obj 0)) :=
  (TopCat.sigmaIsoSigma fun c : ComposableArrows J k => F.obj (c.obj 0)).hom

theorem chainOf_summand {k : ℕ} (c : ComposableArrows J k) (x : F.obj (c.obj 0)) :
    chainOf F (summand F c x) = ⟨c, x⟩ :=
  TopCat.sigmaIsoSigma_hom_ι_apply (fun c : ComposableArrows J k => F.obj (c.obj 0)) c x

variable {F} in
theorem summand_replacementMap {G : J ⥤ TopCat.{u}} (φ : F ⟶ G) {k : ℕ}
    (c : ComposableArrows J k) : summand F c ≫ (replacementMap φ).app (op ⦋k⦌) =
      φ.app (c.obj 0) ≫ summand G c :=
  (Limits.Sigma.ι_map (f := fun c : ComposableArrows J k => F.obj (c.obj 0))
    (g := fun c : ComposableArrows J k => G.obj (c.obj 0))
    (fun c => 𝟙 (F.obj (c.obj 0)) ≫ φ.app (c.obj 0)) c).trans
    (congrArg (· ≫ summand G c) (Category.id_comp _))

theorem exists_summand {k : ℕ} (y : F.simplicialReplacement'.obj (op ⦋k⦌)) :
    ∃ (c : ComposableArrows J k) (x : F.obj (c.obj 0)), summand F c x = y := by
  let e := TopCat.sigmaIsoSigma fun c : ComposableArrows J k => F.obj (c.obj 0)
  refine ⟨(e.hom y).1, (e.hom y).2, ?_⟩
  exact (TopCat.sigmaIsoSigma_inv_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom e.hom_inv_id y)

end

/-- The map to level `n` on the `k`-simplices. -/
noncomputable def simplexMap (k : SimplexCategory) :
    (levelDiagram D n).simplicialReplacement'.obj (op k) ⊗ SimplexCategory.toTop.{u}.obj k ⟶
      TopCat.of ((spectrumHocolim D).X n) :=
  TopCat.ofHom
    { toFun := fun p => mk (D := D) (chainOf (k := k.len) (levelDiagram D n) p.1).1 p.2.down
        (chainOf (k := k.len) (levelDiagram D n) p.1).2
      continuous_toFun := by
        have h : Continuous fun p : (Σ c : ComposableArrows J k.len,
            (D.obj (c.obj 0)).X n) × ULift.{u} (stdSimplex ℝ (Fin (k.len + 1))) =>
            mk (D := D) p.1.1 p.2.down p.1.2 :=
          (Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff').1 (continuous_sigma fun c =>
            (continuous_mk (D := D) (n := n) c).comp
              ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst))
        exact h.comp (((chainOf (k := k.len) (levelDiagram D n)).hom.continuous.comp
          continuous_fst).prodMk continuous_snd) }

theorem simplexMap_summand {k : ℕ} (c : ComposableArrows J k) (x : (D.obj (c.obj 0)).X n)
    (t : SimplexCategory.toTop.{u}.obj ⦋k⦌) :
    simplexMap D n ⦋k⦌ (summand (levelDiagram D n) c x, t) = mk (D := D) c t.down x :=
  congrArg (fun q : Σ c : ComposableArrows J k, (levelDiagram D n).obj (c.obj 0) =>
    mk (D := D) q.1 t.down q.2) (chainOf_summand (levelDiagram D n) c x)

theorem simplexMap_condition {i j : SimplexCategory} (θ : i ⟶ j) :
    (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      (levelDiagram D n).simplicialReplacement').map θ.op).app i ≫ simplexMap D n i =
      (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
        (levelDiagram D n).simplicialReplacement').obj (op j)).map θ ≫ simplexMap D n j := by
  refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
  obtain ⟨y, t⟩ := p
  obtain ⟨c, x, rfl⟩ := exists_summand (k := j.len) (levelDiagram D n) y
  have h := ConcreteCategory.congr_hom (summand_map (levelDiagram D n) θ c) x
  refine (congrArg (fun y => simplexMap D n i (y, t)) h).trans ?_
  refine (simplexMap_summand D n _ _ t).trans (Eq.trans ?_
    (simplexMap_summand D n c x (SimplexCategory.toTop.{u}.map θ t)).symm)
  exact (mk_simplex (D := D) θ.toOrderHom c t.down x).symm

/-- The map from the realization of the simplicial replacement to level `n`. -/
noncomputable def comparison :
    SimplicialObject.geometricRealization.obj (levelDiagram D n).simplicialReplacement' ⟶
      TopCat.of ((spectrumHocolim D).X n) :=
  coend.desc (F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
    (levelDiagram D n).simplicialReplacement') (simplexMap D n)
      fun _ _ => simplexMap_condition D n

section

variable (F : J ⥤ TopCat.{u})

/-- The class of a point of the `k`-simplices in the realization. -/
noncomputable def realizationι (k : SimplexCategory) :
    F.simplicialReplacement'.obj (op k) ⊗ SimplexCategory.toTop.{u}.obj k ⟶
      SimplicialObject.geometricRealization.obj F.simplicialReplacement' :=
  coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
    F.simplicialReplacement') k

theorem realizationι_map {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (c : ComposableArrows J k)
    (t : SimplexCategory.toTop.{u}.obj ⦋m⦌) (x : F.obj (c.obj 0)) :
    realizationι F ⦋k⦌ (summand F c x, SimplexCategory.toTop.{u}.map θ t) =
      realizationι F ⦋m⦌ (summand F (θ.toOrderHom.monotone.functor ⋙ c)
        (F.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x), t) := by
  have h := ConcreteCategory.congr_hom (coend.condition ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj F.simplicialReplacement') θ) (summand F c x, t)
  refine h.symm.trans ?_
  exact congrArg (fun y => realizationι F ⦋m⦌ (y, t))
    (ConcreteCategory.congr_hom (summand_map F θ c) x)

theorem realization_hom_ext {Z : TopCat.{u}}
    {f g : SimplicialObject.geometricRealization.obj F.simplicialReplacement' ⟶ Z}
    (h : ∀ (k : ℕ) (c : ComposableArrows J k) (x : F.obj (c.obj 0))
      (t : SimplexCategory.toTop.{u}.obj ⦋k⦌),
      f (realizationι F ⦋k⦌ (summand F c x, t)) = g (realizationι F ⦋k⦌ (summand F c x, t))) :
    f = g := by
  refine coend.hom_ext fun k => TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
  obtain ⟨y, t⟩ := p
  obtain ⟨c, x, rfl⟩ := exists_summand (k := k.len) F y
  exact h k.len c x t

variable {F} in
theorem realization_replacementMap {G : J ⥤ TopCat.{u}} (φ : F ⟶ G) {k : ℕ}
    (c : ComposableArrows J k) (x : F.obj (c.obj 0)) (t : SimplexCategory.toTop.{u}.obj ⦋k⦌) :
    SimplicialObject.geometricRealization.map (replacementMap φ)
      (realizationι F ⦋k⦌ (summand F c x, t)) =
        realizationι G ⦋k⦌ (summand G c (φ.app (c.obj 0) x), t) := by
  have h := ConcreteCategory.congr_hom (coend.ι_map ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).map (replacementMap φ)) ⦋k⦌) (summand F c x, t)
  exact h.trans (congrArg (fun y => realizationι G ⦋k⦌ (y, t))
    (ConcreteCategory.congr_hom (summand_replacementMap φ c) x))

end

theorem comparison_ι {k : ℕ} (c : ComposableArrows J k) (x : (D.obj (c.obj 0)).X n)
    (t : SimplexCategory.toTop.{u}.obj ⦋k⦌) : comparison D n (realizationι (levelDiagram D n) ⦋k⦌
      (summand (levelDiagram D n) c x, t)) = mk (D := D) c t.down x :=
  (ConcreteCategory.congr_hom (coend.ι_desc (F := (SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj (levelDiagram D n).simplicialReplacement') (simplexMap D n)
    (fun _ _ => simplexMap_condition D n) ⦋k⦌) _).trans (simplexMap_summand D n c x t)

/-- The map out of level `n` given by a map out of the realization that is constant on the base
points. -/
noncomputable def fromRealization {Z : TopCat.{u}} (z : Z)
    (g : SimplicialObject.geometricRealization.obj (levelDiagram D n).simplicialReplacement' ⟶ Z)
    (h : ∀ p, g (SimplicialObject.geometricRealization.map (replacementMap (basePoints D n)) p) =
      z) : TopCat.of ((spectrumHocolim D).X n) ⟶ Z :=
  TopCat.ofHom
    { toFun := Level.lift (fun k c t x => g (realizationι (levelDiagram D n) ⦋k⦌
        (summand (levelDiagram D n) c x, ULift.up t))) z
        (fun _ _ θ c t x => congrArg g (realizationι_map (levelDiagram D n)
          (SimplexCategory.Hom.mk θ) c (ULift.up t) x))
        fun _ c t => (congrArg g (realization_replacementMap (basePoints D n) c PUnit.unit
          (ULift.up t)).symm).trans (h _)
      continuous_toFun := Level.continuous_of_mk fun _ c => g.hom.continuous.comp
        ((realizationι (levelDiagram D n) _).hom.continuous.comp
          (((summand (levelDiagram D n) c).hom.continuous.comp continuous_snd).prodMk
            (continuous_uliftUp.comp continuous_fst))) }

/-- Level `n` of the homotopy colimit is the realization of the simplicial replacement of level
`n` of the diagram, with the realization for the base points collapsed to a point. -/
theorem isPushout_comparison :
    IsPushout (SimplicialObject.geometricRealization.map (replacementMap (basePoints D n)))
      (TopCat.ofHom (Y := PUnit.{u + 1}) ⟨fun _ => PUnit.unit, continuous_const⟩) (comparison D n)
      (TopCat.ofHom ⟨fun _ => (spectrumHocolim D).base n, continuous_const⟩) := by
  have w : SimplicialObject.geometricRealization.map (replacementMap (basePoints D n)) ≫
      comparison D n = TopCat.ofHom (Y := PUnit.{u + 1}) ⟨fun _ => PUnit.unit, continuous_const⟩ ≫
        TopCat.ofHom ⟨fun _ => (spectrumHocolim D).base n, continuous_const⟩ :=
    realization_hom_ext _ fun k c x t =>
      (congrArg (comparison D n) (realization_replacementMap (basePoints D n) c x t)).trans
        ((comparison_ι D n c _ t).trans (mk_base (D := D) c t.down))
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk _
    (fun s => fromRealization D n (s.inr PUnit.unit) s.inl
      fun p => ConcreteCategory.congr_hom s.condition p)
    (fun s => realization_hom_ext _ fun k c x t =>
      congrArg (fromRealization D n (s.inr PUnit.unit) s.inl fun p =>
        ConcreteCategory.congr_hom s.condition p) (comparison_ι D n c x t)) (fun _ => rfl)
    fun s m h₁ h₂ => TopCat.hom_ext (ContinuousMap.ext fun z => ?_))
  induction z using ind with
  | h₀ => exact ConcreteCategory.congr_hom h₂ PUnit.unit
  | h k c t x =>
    exact (congrArg m (comparison_ι D n c x (ULift.up t))).symm.trans
      (ConcreteCategory.congr_hom h₁ _)

end spectrumHocolim

end ComplementaryLemmas
