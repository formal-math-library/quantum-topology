import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange.SphereLevels
import Canon.Lemmas.CobordismProgram.Assembly.SphereCoordinates

/-!
# The assembly map of the Γ-space of an infinite loop space

The `n`-th level of the spectrum of the Γ-space `⟨m⟩ ↦ Ω^∞ (E ∧ ⟨m⟩)` maps to `Ω^∞ (E ∧ S^n)`:
at each point of a simplex the copies of `E` are placed at the points of the sphere that the
elements of the simplicial sphere are there. This is a strict map of spectra, natural in `E`.

## Main definitions

* `CobordismProgram.assembly`: the map of spectra.

## Main results

* `CobordismProgram.assembly_naturality`: it is natural in the spectrum.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram.Assembly
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram

namespace assembly

variable (E : SequentialSpectrum.{0})

/-- The wedge of copies of `E` over the elements of the simplicial `n`-sphere in degree `k`. -/
abbrev wedge (n : ℕ) (k : SimplexCategoryᵒᵖ) : SequentialSpectrum.{0} :=
  (smashFiniteSet E).obj ((sphereIndex n).obj k)

open Classical in
/-- The point of `E ∧ S^n` of a point of a copy at a time. -/
def pointFun (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1)))
    (p : E.space q × Fin ((show ℕ from (sphereIndex n).obj k) + 1)) :
    (sphereSmash E n).space q :=
  if p.2 = 0 then (sphereSmash E n).base q else sphereMk E n q p.1 (sphereWeight n p.2 z)

/-- A collapsed point goes to the base point. -/
theorem pointFun_collapsed (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1)))
    {p : E.space q × Fin ((show ℕ from (sphereIndex n).obj k) + 1)}
    (hp : p.1 = E.base q ∨ p.2 = 0) : pointFun E n q k z p = (sphereSmash E n).base q := by
  rw [pointFun]
  split_ifs with h
  · rfl
  · rw [hp.resolve_right h]
    exact sphereLevels.sphereMk_base E _ _ _

/-- The assembly on a space. -/
def point (n q : ℕ) (k : SimplexCategoryᵒᵖ) :
    C(_root_.stdSimplex ℝ (Fin (k.unop.len + 1)) × (wedge E n k).space q,
      (sphereSmash E n).space q) :=
  ⟨fun p => Quot.lift (pointFun E n q k p.1)
      (fun a b h => (pointFun_collapsed E n q k p.1 h.1).trans
        (pointFun_collapsed E n q k p.1 h.2).symm) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (by
      refine (continuous_prod_of_discrete_right.2 fun a => ?_).comp
        (f := fun r : _root_.stdSimplex ℝ (Fin (k.unop.len + 1)) ×
          (E.space q × Fin ((show ℕ from (sphereIndex n).obj k) + 1)) => ((r.1, r.2.1), r.2.2))
        (g := fun r => pointFun E n q k r.1.1 (r.1.2, r.2)) (by fun_prop)
      by_cases ha : a = 0
      · simp only [pointFun, ha, if_true]
        exact continuous_const
      · simp only [pointFun, ha, if_false]
        exact (sphereLevels.continuous_sphereMk E n q).comp
          (continuous_snd.prodMk ((sphereWeight n a).continuous.comp continuous_fst)))⟩

/-- The base point goes to the base point. -/
theorem point_base (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    point E n q k (z, (wedge E n k).base q) = (sphereSmash E n).base q :=
  pointFun_collapsed E n q k z (p := (E.base q, 0)) (Or.inl rfl)

/-- A trivial element goes to the base point. -/
theorem pointFun_trivial (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) (x : E.space q)
    {a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)} (ha : IsTrivialWeight n a z) :
    pointFun E n q k z (x, a) = (sphereSmash E n).base q := by
  rw [pointFun]
  split_ifs with h
  · rfl
  · exact sphereLevels.sphereMk_boundary E _ _ _ (ha.resolve_left h)

/-- A non-trivial element goes to its point of the sphere. -/
theorem pointFun_of_not_trivial (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) (x : E.space q)
    {a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)} (ha : ¬ IsTrivialWeight n a z) :
    pointFun E n q k z (x, a) = sphereMk E n q x (sphereWeight n a z) :=
  if_neg fun h => ha (Or.inl h)

/-- The assembly is natural in the simplex. -/
theorem point_map (n q : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (z : _root_.stdSimplex ℝ (Fin (l.unop.len + 1))) (y : (wedge E n k).space q) :
    point E n q l (z, SequentialSpectrum.Hom.app
        ((smashFiniteSet E).map ((sphereIndex n).map θ)) q y) =
      point E n q k (_root_.stdSimplex.map θ.unop z, y) := by
  obtain ⟨⟨x, a⟩, rfl⟩ := Quot.exists_rep y
  obtain ⟨h, h'⟩ := sphereWeight_map n θ a z
  change pointFun E n q l z (x, ((sphereIndex n).map θ).hom.toFun a) =
    pointFun E n q k _ (x, a)
  by_cases ha : IsTrivialWeight n a (_root_.stdSimplex.map θ.unop z)
  · rw [pointFun_trivial E n q l z x (h.2 ha), pointFun_trivial E n q k _ x ha]
  · rw [pointFun_of_not_trivial E n q k _ x ha, ← h' ha]
    exact pointFun_of_not_trivial E n q l z x fun hb => ha (h.1 hb)

/-- A slice goes to an appended coordinate. -/
theorem point_sliceMap (n q : ℕ) {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) (y : (wedge E n k).space q) :
    point E (n + 1) q k (z, SequentialSpectrum.Hom.app
        ((smashFiniteSet E).map (sliceMap n e)) q y) =
      sphereLevels.appendPoint E n q (intervalWeight e z, point E n q k (z, y)) := by
  obtain ⟨⟨x, a⟩, rfl⟩ := Quot.exists_rep y
  obtain ⟨h, h'⟩ := sphereWeight_sliceMap n e a z
  change pointFun E (n + 1) q k z (x, (sliceMap n e).hom.toFun a) =
    sphereLevels.appendPoint E n q (intervalWeight e z, pointFun E n q k z (x, a))
  by_cases ha : IsTrivialWeight n a z ∨ IsEnd (intervalWeight e z)
  · refine (pointFun_trivial E (n + 1) q k z x (h.2 ha)).trans ?_
    rcases ha with ha | ha
    · rw [pointFun_trivial E n q k z x ha, sphereLevels.appendPoint_base]
    · rw [sphereLevels.appendPoint_end E n q ha]
  · rw [pointFun_of_not_trivial E n q k z x fun hb => ha (Or.inl hb),
      sphereLevels.appendPoint_mk, ← h' ha]
    exact pointFun_of_not_trivial E (n + 1) q k z x fun hb => ha (h.1 hb)

/-- The assembly commutes with the structure maps. -/
theorem point_structMap (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) (t : I) (y : (wedge E n k).space q) :
    point E n (q + 1) k (z, (wedge E n k).structMap q (t, y)) =
      (sphereSmash E n).structMap q (t, point E n q k (z, y)) := by
  obtain ⟨⟨x, a⟩, rfl⟩ := Quot.exists_rep y
  change pointFun E n (q + 1) k z (E.structMap q (t, x), a) =
    (sphereSmash E n).structMap q (t, pointFun E n q k z (x, a))
  by_cases ha : a = 0
  · rw [pointFun_collapsed E n (q + 1) k z (Or.inr ha), pointFun_collapsed E n q k z (Or.inr ha)]
    exact ((sphereSmash E n).structMap_base q t).symm
  · simp only [pointFun, ha, if_false]
    rfl

/-- The assembly on loops. -/
def loop (n q : ℕ) (k : SimplexCategoryᵒᵖ) :
    C(_root_.stdSimplex ℝ (Fin (k.unop.len + 1)) × loopStage (wedge E n k) q,
      loopStage (sphereSmash E n) q) where
  toFun p :=
    ⟨⟨fun v => point E n q k (p.1, p.2.1 v),
      (point E n q k).continuous.comp (continuous_const.prodMk p.2.1.continuous)⟩,
      fun v hv => (congrArg (fun y => point E n q k (p.1, y)) (p.2.2 v hv)).trans
        (point_base E n q k p.1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (point E n q k).continuous.comp
      (f := fun x : (_root_.stdSimplex ℝ (Fin (k.unop.len + 1)) × loopStage (wedge E n k) q) ×
        (Fin q → I) => (x.1.1, x.1.2.1 x.2))
      ((continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)))

/-- The assembly of a simplex of a stage. -/
def stageFun (n q : ℕ) (k : SimplexCategoryᵒᵖ) :
    ((loopSystem (wedge E n k)).obj q).obj k ⟶ ((loopSystem (sphereSmash E n)).obj q).obj k :=
  ↾fun x => (TopCat.toSSetObjEquiv _ k).symm ((loop E n q k).comp
    ((ContinuousMap.id _).prodMk (TopCat.toSSetObjEquiv _ k x)))

/-- The assembled representatives, in the infinite loop space, as a cocone. -/
def levelCocone (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Cocone (loopSystem (wedge E n k) ⋙ (evaluation _ (Type)).obj k) where
  pt := (infiniteLoop.obj (sphereSmash E n)).obj k
  ι := NatTrans.ofSequence
    (fun q => stageFun E n q k ≫ (colimit.ι (loopSystem (sphereSmash E n)) q).app k) fun q => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      change (colimit.ι (loopSystem (sphereSmash E n)) (q + 1)).app k
          (stageFun E n (q + 1) k (((loopSystem (wedge E n k)).map (homOfLE q.le_succ)).app k x)) =
        (colimit.ι (loopSystem (sphereSmash E n)) q).app k (stageFun E n q k x)
      refine ι_infiniteLoop_eq_iff.2 ⟨q + 1, le_rfl, q.le_succ, ?_⟩
      simp only [homOfLE_refl, CategoryTheory.Functor.map_id, NatTrans.id_app, loopSystem,
        Functor.ofSequence_map_homOfLE_succ]
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact GenLoop.ext _ _ fun v => point_structMap E n q k z (v 0) _

/-- The assembly of a simplex of the infinite loop space of a wedge. -/
def levelFun (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ((infiniteLoopGamma E).obj ((sphereIndex n).obj k)).obj k ⟶
      (infiniteLoop.obj (sphereSmash E n)).obj k :=
  (isColimitOfPreserves ((evaluation _ _).obj k)
    (colimit.isColimit (loopSystem (wedge E n k)))).desc (levelCocone E n k)

/-- The assembly of a representative. -/
theorem levelFun_ι (n q : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((loopSystem (wedge E n k)).obj q).obj k) :
    levelFun E n k ((colimit.ι (loopSystem (wedge E n k)) q).app k x) =
      (colimit.ι (loopSystem (sphereSmash E n)) q).app k (stageFun E n q k x) :=
  ConcreteCategory.congr_hom ((isColimitOfPreserves ((evaluation _ _).obj k)
    (colimit.isColimit (loopSystem (wedge E n k)))).fac (levelCocone E n k) q) x

/-- What comes from `⟨0⟩` is assembled to the base vertex. -/
theorem levelFun_fromZero (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (y : ((infiniteLoopGamma E).obj ((0 : ℕ) : SegalGamma)).obj k) :
    levelFun E n k (((infiniteLoopGamma E).map (fromZero _)).app k y) =
      (infiniteLoopBase (sphereSmash E n)).app k PUnit.unit := by
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
  refine (congrArg (levelFun E n k)
    (infiniteLoop_map_ι ((smashFiniteSet E).map (fromZero _)) x)).trans
    ((levelFun_ι E n q k _).trans ?_)
  rw [← constStage_ι (sphereSmash E n) q]
  refine congrArg ((colimit.ι (loopSystem (sphereSmash E n)) q).app k) ?_
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  refine GenLoop.ext _ _ fun v => ?_
  obtain ⟨⟨a, i⟩, h⟩ := Quot.exists_rep ((TopCat.toSSetObjEquiv _ k x z).1 v)
  change point E n q k (z, SequentialSpectrum.Hom.app ((smashFiniteSet E).map (fromZero _)) q
    ((TopCat.toSSetObjEquiv _ k x z).1 v)) = (sphereSmash E n).base q
  rw [← h]
  exact pointFun_collapsed E n q k z (p := (a, 0)) (Or.inr rfl)

/-- The assembly of a simplex of the level. -/
def levelApp (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (deloopingLevel (infiniteLoopGamma E) n).obj k ⟶
      (infiniteLoop.obj (sphereSmash E n)).obj k :=
  ↾Quot.lift
    (fun a : Option (((infiniteLoopGamma E).obj ((sphereIndex n).obj k)).obj k) =>
      a.elim ((infiniteLoopBase (sphereSmash E n)).app k PUnit.unit) (levelFun E n k))
    fun _ _ ⟨hb, x, ha⟩ => by
      rw [hb, ha]
      exact levelFun_fromZero E n k x

/-- The assembly of one level. -/
def level (n : ℕ) :
    deloopingLevel (infiniteLoopGamma E) n ⟶ infiniteLoop.obj (sphereSmash E n) where
  app := levelApp E n
  naturality k l θ := ConcreteCategory.hom_ext _ _ <| Quot.ind fun a => by
    cases a with
    | none => exact NatTrans.naturality_apply (infiniteLoopBase (sphereSmash E n)) θ PUnit.unit
    | some y =>
      obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      change levelFun E n l ((infiniteLoop.obj (wedge E n l)).map θ
          ((infiniteLoop.map ((smashFiniteSet E).map ((sphereIndex n).map θ))).app k
            ((colimit.ι (loopSystem (wedge E n k)) q).app k x))) =
        (infiniteLoop.obj (sphereSmash E n)).map θ
          (levelFun E n k ((colimit.ι (loopSystem (wedge E n k)) q).app k x))
      refine ((congrArg (levelFun E n l) ((congrArg ((infiniteLoop.obj (wedge E n l)).map θ)
        (infiniteLoop_map_ι _ x)).trans
          (NatTrans.naturality_apply (colimit.ι (loopSystem (wedge E n l)) q) θ _).symm)).trans
        (levelFun_ι E n q l _)).trans ?_
      refine Eq.trans ?_ ((congrArg ((infiniteLoop.obj (sphereSmash E n)).map θ)
        (levelFun_ι E n q k x)).trans
          (NatTrans.naturality_apply (colimit.ι (loopSystem (sphereSmash E n)) q) θ _).symm).symm
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E n)) q).app l) ?_
      apply (TopCat.toSSetObjEquiv _ l).injective
      ext z : 1
      exact GenLoop.ext _ _ fun v => point_map E n q θ z _

end assembly

/-- The **assembly map** from the spectrum of the Γ-space of an infinite loop space to the
spectrum of the infinite loop spaces of the smash products with spheres. -/
def assembly (E : SequentialSpectrum.{0}) :
    deloopingSpectrumSSet (infiniteLoopGamma E) ⟶ sphereLevels.obj E :=
  SSet.Spectrum.Hom.mk (assembly.level E) (fun _ => rfl) fun n => by
    ext k ⟨a, e⟩
    induction a using Quot.ind with
    | mk a =>
      cases a with
      | none =>
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((sphereLevels.obj E).σ_base n) k) ((PUnit.unit, e) :
            (𝟙_ SSet.{0} ⊗ Δ[1] : SSet.{0}).obj k)).symm
      | some y =>
        obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
        change assembly.levelFun E (n + 1) k
            ((infiniteLoop.obj (assembly.wedge E (n + 1) k)).map (𝟙 k)
              ((infiniteLoop.map ((smashFiniteSet E).map (sliceMap n e))).app k
                ((colimit.ι (loopSystem (assembly.wedge E n k)) q).app k x))) =
          (sphereLevels.structureMap E n).app k
            (assembly.levelFun E n k ((colimit.ι (loopSystem (assembly.wedge E n k)) q).app k x), e)
        rw [Functor.map_id_apply, infiniteLoop_map_ι, assembly.levelFun_ι, assembly.levelFun_ι,
          sphereLevels.structureMap_ι]
        refine congrArg ((colimit.ι (loopSystem (sphereSmash E (n + 1))) q).app k) ?_
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext z : 1
        exact GenLoop.ext _ _ fun v => assembly.point_sliceMap E n q e z _

/-- The assembly map is natural in the spectrum. -/
theorem assembly_naturality {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    deloopingSpectrumSSet.map (infiniteLoopGammaMap f) ≫ assembly E' =
      assembly E ≫ sphereLevels.map f := by
  refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
  ext k ⟨a⟩
  cases a with
  | none =>
    exact (congrArg (fun g => g.app k PUnit.unit)
      (infiniteLoopBase_map _ (sphereSmashMap f n))).symm
  | some y =>
    obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
    change assembly.levelFun E' n k
        ((infiniteLoop.map ((smashFiniteSetMap f).app ((sphereIndex n).obj k))).app k
          ((colimit.ι (loopSystem (assembly.wedge E n k)) q).app k x)) =
      (infiniteLoop.map (sphereSmashMap f n)).app k
        (assembly.levelFun E n k ((colimit.ι (loopSystem (assembly.wedge E n k)) q).app k x))
    rw [infiniteLoop_map_ι, assembly.levelFun_ι, assembly.levelFun_ι, infiniteLoop_map_ι]
    refine congrArg ((colimit.ι (loopSystem (sphereSmash E' n)) q).app k) ?_
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    refine GenLoop.ext _ _ fun v => ?_
    obtain ⟨⟨p, a⟩, h⟩ := Quot.exists_rep ((TopCat.toSSetObjEquiv _ k x z).1 v)
    change assembly.point E' n q k (z, SequentialSpectrum.Hom.app
        ((smashFiniteSetMap f).app ((sphereIndex n).obj k)) q
          ((TopCat.toSSetObjEquiv _ k x z).1 v)) =
      SequentialSpectrum.Hom.app (sphereSmashMap f n) q
        (assembly.point E n q k (z, (TopCat.toSSetObjEquiv _ k x z).1 v))
    rw [← h]
    change assembly.pointFun E' n q k z (SequentialSpectrum.Hom.app f q p, a) =
      SequentialSpectrum.Hom.app (sphereSmashMap f n) q (assembly.pointFun E n q k z (p, a))
    by_cases ha : a = 0
    · rw [assembly.pointFun_collapsed E' n q k z (Or.inr ha),
        assembly.pointFun_collapsed E n q k z (Or.inr ha)]
      exact ((sphereSmashMap f n).app_base q).symm
    · simp only [assembly.pointFun, ha, if_false]
      rfl

end CobordismProgram
