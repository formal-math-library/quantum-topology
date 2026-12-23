/-
Morphisms in the first plane of a family, the other planes holding points.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigMotion
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsRelabel
import Canon.Bridge.Proofs.SkeinHomology.Points.MotionForks
import Canon.Bridge.Proofs.SkeinHomology.Points.Ops

/-!
# The first plane of a family

The standard motions and the operations of discs change only what lies in the first plane of a
family; each other plane keeps a point at its centre. So their actions are images, under one
functor, of morphisms in the plane: forks, forks inside the planes of a pair, coupons and tracks.

## Main definitions

* `RibbonGraphB.firstPlane`: a morphism in the first plane, points in the others.

## Main statements

* `RibbonGraphB.arrow_mk_pointsOps_fuseAt_cons`, `arrow_mk_inPlanes_pre_pair`,
  `arrow_mk_inPlanes_pre_swap_pair`, `arrow_mk_mapIso_consIso`.
* `RibbonGraphB.arrow_mk_transportMotion`: motions that move the discs in the first one only.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace RibbonGraphB

universe w zM uS

/-- A motion time is a change of time from `0` to `1`. -/
theorem IsMotionTime.isLevelChange {τ : ℝ → ℝ} (hτ : IsMotionTime τ) :
    IsLevelChange τ id 0 1 where
  contDiff_time := hτ.contDiff
  contDiff_height := contDiff_id
  time_mem := hτ.mem
  deriv_height_pos _ := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := hτ.bottom
  time_top := hτ.top

/-- Framed points indexed twice over the same indices. -/
theorem framedPoints_comp_eq {C : Type w} {s n n' : ℕ} {f : Fin n → Fin s} {f' : Fin n' → Fin s}
    (h : range f = range f') (p : Fin s → (ℝ × ℝ) × (ℝ × ℝ)) (X : Fin s → C) :
    framedPoints (fun i => p (f i)) (fun i => X (f i)) =
      framedPoints (fun i => p (f' i)) fun i => X (f' i) := by
  let G : Fin s → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool := fun i =>
    (⟨(p i).1, (p i).2⟩, X i, true)
  show range (G ∘ f) = range (G ∘ f')
  rw [range_comp, range_comp, h]

/-- The numbering of the discs in one disc lists all of them. -/
theorem range_planeFibre {s r : ℕ} (t : Fin s → Fin r) (j : Fin r) :
    (range fun m => (planeFibre t j m).1) = {i | t i = j} :=
  Set.ext fun i => ⟨fun ⟨m, hm⟩ => hm ▸ (planeFibre t j m).2, fun hi =>
    ⟨(planeFibre t j).symm ⟨i, hi⟩, congrArg Subtype.val ((planeFibre t j).apply_symm_apply _)⟩⟩

/-- Transport along a motion is the action of its path. -/
theorem transportMotion_hom {D : DiscSystem} {A E : Type*} [Category A] [Category E]
    (V : DiscSystem.Value D A E) {s r : ℕ} (m : Canon.DiscMotion s r) (e : D.Y r) {x y : D.Y s}
    (hx : D.pre (m.config 0) e = x) (hy : D.pre (m.config 1) e = y) (X : Fin s → A) :
    (DiscSystem.Value.transportMotion V m e hx hy X).hom =
      ((V s).map (X := ⟨x⟩) (Y := ⟨y⟩)
        (Path.Homotopic.Quotient.mk (D.motionPath m e hx hy))).app X :=
  rfl

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Strands numbered again trace the same track. -/
theorem frameTrack_equiv {n n' : ℕ} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {a : Fin n → C}
    {y : Fin n' → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {b : Fin n' → C} (e : Fin n' ≃ Fin n)
    (hx : IsFramePath x) (hA : A.pts = framedPoints (x · 0) a)
    (hB : B.pts = framedPoints (x · 1) a) (hy : IsFramePath y)
    (hA' : A.pts = framedPoints (y · 0) b) (hB' : B.pts = framedPoints (y · 1) b)
    (h : ∀ i, y i = x (e i) ∧ b i = a (e i)) :
    SkeinCat.frameTrack k θ hx hA hB = SkeinCat.frameTrack k θ hy hA' hB' :=
  SkeinCat.homMk_eq_frameTrack k θ hy hA' hB' ((hx.exists_diagram hA hB).choose_spec.trans
    ((e.iSup_comp (g := fun i => frameStrand (x i) (a i))).symm.trans
      (iSup_congr fun i => by rw [(h i).1, (h i).2])))

variable (hθ : TensorCat.IsRibbon θ) {r : ℕ}

/-- An object of the plane, then points. -/
abbrev planesCons (T : Fin r → C) :
    SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤
      (Fin (r + 1) → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :=
  Functor.pi' (Fin.cases (motive := fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤
      SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) (𝟭 _)
    fun q => (Functor.const _).obj ((SkeinCat.pointCoupon k θ hθ).obj (T q)))

variable {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

/-- An object in the first plane of a family and points in the others. -/
def firstPlane (e : TamePlanes S (r + 1)) (T : Fin r → C) :
    SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ U :=
  planesCons k θ hθ T ⋙ SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
    (planesWithin_postcomp hι e)

/-- A morphism that changes the first plane only. -/
theorem arrow_mk_inPlanes_eq_firstPlane (e : TamePlanes S (r + 1)) (T : Fin r → C)
    {A B : Fin (r + 1) → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} {u : A ⟶ B}
    {P Q : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} {a : P ⟶ Q}
    (h0 : Arrow.mk (u 0) = Arrow.mk a)
    (hs : ∀ q : Fin r, Arrow.mk (u q.succ) =
      Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (T q)))) :
    Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
      (planesWithin_postcomp hι e)).map u) = Arrow.mk ((firstPlane k θ hθ hι e T).map a) :=
  SkeinCat.arrow_mk_map_congr _
    (SkeinCat.arrow_mk_pi (g := (planesCons k θ hθ T).map a) (Fin.cases h0 hs))

/-- Two points in the first disc fuse by the fork. -/
theorem arrow_mk_fusePlanes_zero (a b : C) (T : Fin r → C) :
    Arrow.mk ((fusePlanes k θ hθ r).hom.app (Fin.cons a (Fin.cons b T)) 0) =
      Arrow.mk (SkeinCat.fork k θ hθ a b).hom := by
  refine (arrow_mk_fusePlanes_hom_app_zero k θ hθ r _).trans ?_
  rw [SkeinCat.forkPlane_hom_app, SkeinCat.pairRows_eq_pairRows₂, Category.assoc]
  exact arrow_mk_eqToHom_left _ _

/-- No point in the first disc becomes one of the unit colour. -/
theorem arrow_mk_unitPlanes_zero (T : Fin r → C) :
    Arrow.mk ((unitPlanes k θ hθ r).hom.app T 0) = Arrow.mk (SkeinCat.unitFork k θ hθ).hom := by
  refine (arrow_mk_unitPlanes_hom_app_zero k θ hθ r _).trans ?_
  rw [SkeinCat.unitPlane_hom_app, SkeinCat.unitFork_hom]
  exact arrow_mk_eqToHom_left _ _

/-- **Fusing the first two colours** is the fork in the first plane. -/
theorem arrow_mk_pointsOps_fuseAt_cons (e : TamePlanes S (r + 1)) (a b : C) (T : Fin r → C) :
    Arrow.mk ((pointsOps k θ hθ hι).fuseAt e (Fin.cons a (Fin.cons b T))).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map (SkeinCat.fork k θ hθ a b).hom) :=
  (arrow_mk_pointsOps_fuseAt k θ hθ hι e _).trans
    (arrow_mk_inPlanes_eq_firstPlane k θ hθ hι e T (arrow_mk_fusePlanes_zero k θ hθ a b T)
      fun q => arrow_mk_fusePlanes_hom_app_succ k θ hθ r _ q)

/-- **A morphism of the colour of the first point** is its coupon in the first plane. -/
theorem arrow_mk_mapIso_consIso (e : TamePlanes S (r + 1)) {a b : C} (f : a ≅ b)
    (T : Fin r → C) :
    Arrow.mk (DiscSystem.Value.mapIso (pointsValue k θ hθ hι) e
        (Canon.DiscTuple.consIso f T)).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map ((SkeinCat.pointCoupon k θ hθ).map f.hom)) :=
  arrow_mk_inPlanes_eq_firstPlane k θ hθ hι e T
    (u := (Functor.pi fun _ : Fin (r + 1) => SkeinCat.pointCoupon k θ hθ).map
      (Canon.DiscTuple.consIso f T).hom)
    rfl fun q => congrArg Arrow.mk ((SkeinCat.pointCoupon k θ hθ).map_id (T q))

/-- A morphism that changes the two discs in the first one only. -/
theorem arrow_mk_inPlanes_pre_pair (e : TamePlanes S (r + 1)) (T : Fin r → C)
    {A B : Fin (r + 2) → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (u : A ⟶ B)
    {P Q P' Q' : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} {a : P ⟶ P'} {b : Q ⟶ Q'}
    (h0 : Arrow.mk (u 0) = Arrow.mk a) (h1 : Arrow.mk (u (Fin.succ 0)) = Arrow.mk b)
    (hs : ∀ q : Fin r, Arrow.mk (u q.succ.succ) =
      Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (T q)))) :
    Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily
        (((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e).postcomp ι))
        (planesWithin_postcomp hι
          ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e))).map u) =
      Arrow.mk ((firstPlane k θ hθ hι e T).map
        ((SkeinCat.pairJuxtapose k θ).map (SkeinCat.pairHom k θ a b))) := by
  refine (arrow_mk_map_of_eq (configPlanesIn_comp_inPlanes_postcomp k θ hι
    (Canon.DiscConfiguration.pair r) e).symm u).trans ?_
  refine arrow_mk_inPlanes_eq_firstPlane k θ hθ hι e T ?_ fun q => ?_
  · refine (arrow_mk_map_of_eq (configPlanesIn_pair_comp_eval k θ r) u).trans ?_
    refine SkeinCat.arrow_mk_map_congr (SkeinCat.pairJuxtapose k θ) (SkeinCat.arrow_mk_pi
      (D := fun _ : Fin 2 => SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) fun m => ?_)
    match m with
    | 0 => exact h0
    | 1 => exact h1
  · refine (arrow_mk_map_of_eq (configPlanesIn_comp_eval_eq k θ (Canon.DiscConfiguration.pair r)
      (i := q.succ.succ) (fun i => ?_) ?_ ?_) u).trans (hs q)
    · induction i using Fin.cases with
      | zero => simp [Canon.DiscConfiguration.pair, (Fin.succ_ne_zero _).symm]
      | succ i => simp [Canon.DiscConfiguration.pair]
    · simp [Canon.DiscConfiguration.pair]
    · simp [Canon.DiscConfiguration.pair]

/-- The same with the two discs exchanged. -/
theorem arrow_mk_inPlanes_pre_swap_pair (e : TamePlanes S (r + 1)) (T : Fin r → C)
    {A B : Fin (r + 2) → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : A ⟶ B)
    {P Q P' Q' : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} {a : P ⟶ P'} {b : Q ⟶ Q'}
    (h0 : Arrow.mk (f (Fin.succ 0)) = Arrow.mk a) (h1 : Arrow.mk (f 0) = Arrow.mk b)
    (hs : ∀ q : Fin r, Arrow.mk (f q.succ.succ) =
      Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (T q)))) :
    Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily
        (((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel (Canon.swapFirst r))
          ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e)).postcomp ι))
        (planesWithin_postcomp hι
          ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel (Canon.swapFirst r))
            ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e)))).map f) =
      Arrow.mk ((firstPlane k θ hθ hι e T).map
        ((SkeinCat.pairJuxtapose k θ).map (SkeinCat.pairHom k θ a b))) := by
  let u : (fun i => A (Canon.swapFirst r i)) ⟶ fun i => B (Canon.swapFirst r i) :=
    fun i => f (Canon.swapFirst r i)
  have h : Arrow.mk f = Arrow.mk ((Pi.comap _ (Canon.swapFirst r)).map u) :=
    SkeinCat.arrow_mk_pi (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  exact (arrow_mk_inPlanes_pre_relabel k θ hι (Canon.swapFirst r) _ h).trans
    (arrow_mk_inPlanes_pre_pair k θ hθ hι e T u h0 h1 hs)

/-- **Motions of the discs in the first one** act by their track in the first plane. -/
theorem arrow_mk_transportMotion {s n : ℕ} {m : Canon.DiscMotion s (r + 1)}
    (hm : IsSmoothMotion m) (e : TamePlanes S (r + 1)) {g h : TamePlanes S s}
    (hg : (DiscSystem.smooth S).pre (m.config 0) e = g)
    (hh : (DiscSystem.smooth S).pre (m.config 1) e = h) {τ : ℝ → ℝ} (hτ : IsMotionTime τ)
    (X : Fin s → C) {f : Fin n → Fin s} (hf : Function.Injective f)
    (hf0 : ∀ i, m.target i = 0 ↔ i ∈ range f) {o : Fin r → Fin s}
    (ho : ∀ q i, m.target i = q.succ ↔ i = o q)
    (hstill : ∀ q t, (m.config t).centre (o q) = 0 ∧ (m.config t).scale (o q) = 1)
    {P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (hp : IsFramePath (discFrames m f hτ.clock))
    (hP : P.pts = framedPoints (discFrames m f hτ.clock · 0) (X ∘ f))
    (hQ : Q.pts = framedPoints (discFrames m f hτ.clock · 1) (X ∘ f)) :
    Arrow.mk (DiscSystem.Value.transportMotion (pointsValue k θ hθ hι) m e hg hh X).hom =
      Arrow.mk ((firstPlane k θ hθ hι e (X ∘ o)).map
        (SkeinCat.frameTrack k θ hp hP hQ)) := by
  have hc := hτ.isLevelChange
  have hfr : ∀ i l, motionFrames m τ i l =
      configFrame ((m.config (hτ.clock l)).centre i) ((m.config (hτ.clock l)).scale i) :=
    fun i l => by rw [motionFrames, projIcc_of_mem _ (hτ.mem l)]
  have h0 : range f = range fun i => (planeFibre m.target 0 i).1 := by
    rw [range_planeFibre]
    exact Set.ext fun i => (hf0 i).symm
  have hq : ∀ q : Fin r,
      (range fun _ : Fin 1 => o q) = range fun i => (planeFibre m.target q.succ i).1 := fun q => by
    rw [range_planeFibre, range_const]
    exact Set.ext fun i => ((ho q i).symm :)
  have hpts : ∀ (R : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) (t : ℝ),
      R.pts = framedPoints (discFrames m f hτ.clock · t) (X ∘ f) →
      ∀ j : Fin (r + 1), (Fin.cases (motive := fun _ => SurfaceBoundary 𝓘(ℝ, ℝ × ℝ)
        (⊤ : Opens (ℝ × ℝ)) C) R
          (fun q => SkeinCat.rowBoundary (SkeinCat.pointRow (X (o q)))) j).pts =
      framedPoints (fun i => motionFrames m τ (planeFibre m.target j i).1 t)
        fun i => X (planeFibre m.target j i).1 := by
    intro R t hR j
    induction j using Fin.cases with
    | zero =>
      refine hR.trans (Eq.trans ?_ (framedPoints_comp_eq h0 (motionFrames m τ · t) X))
      exact congrArg (framedPoints · _) (funext fun i => (hfr (f i) t).symm)
    | succ q =>
      refine (SkeinCat.pts_rowBoundary_configFrame _).trans
        (Eq.trans ?_ (framedPoints_comp_eq (hq q) (motionFrames m τ · t) X))
      refine congrArg (framedPoints · _) (funext fun _ => ?_)
      rw [hfr, (hstill q _).1, (hstill q _).2]
  refine ((congrArg Arrow.mk (transportMotion_hom (pointsValue k θ hθ hι) m e hg hh X)).trans
    (arrow_mk_pointsValue_map_motionPath_app k θ hθ hι hm e hg hh hc X (hpts P 0 hP)
      (hpts Q 1 hQ))).trans (arrow_mk_inPlanes_eq_firstPlane k θ hθ hι e _ ?_ fun q => ?_)
  · let ε : Fin n ≃ {i // m.target i = 0} := Equiv.ofBijective
      (fun l => ⟨f l, (hf0 _).2 ⟨l, rfl⟩⟩) ⟨fun _ _ h' => hf (congrArg Subtype.val h'), fun i =>
        let ⟨l, hl⟩ := (hf0 _).1 i.2; ⟨l, Subtype.ext hl⟩⟩
    refine congrArg Arrow.mk (frameTrack_equiv k θ (ε.trans (planeFibre m.target 0).symm)
      _ _ _ hp hP hQ fun l => ?_)
    have he : (planeFibre m.target 0 ((ε.trans (planeFibre m.target 0).symm) l)).1 = f l :=
      congrArg Subtype.val ((planeFibre m.target 0).apply_symm_apply _)
    exact ⟨funext fun t => (hfr (f l) t).symm.trans (congrArg (motionFrames m τ · t) he.symm),
      congrArg X he.symm⟩
  · refine congrArg Arrow.mk (SkeinCat.frameTrack_eq_id k θ _ _ _ fun i t _ =>
      Eventually.of_forall fun l => ?_)
    have hi : (planeFibre m.target q.succ i).1 = o q :=
      (ho q _).1 (planeFibre m.target q.succ i).2
    show motionFrames m τ _ l = motionFrames m τ _ 0
    rw [hi, hfr, hfr, (hstill q _).1, (hstill q _).2, (hstill q _).1, (hstill q _).2]

end RibbonGraphB

end
