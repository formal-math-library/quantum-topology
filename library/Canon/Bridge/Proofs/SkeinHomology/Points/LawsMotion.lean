/-
The standard motions act on points as associator, unitors and braiding.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.FirstPlane
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsInterchange

/-!
# The laws of the standard motions

On points, the motion of associativity is the associator between the two ways of fusing three
points, growing a disc beside an empty one is a unitor, and the half turn of two discs is the
braiding. All of them are statements about the first plane of a family.

## Main statements

* `RibbonGraphB.pointsOps_fuse_assoc`, `pointsOps_fuse_unit_left`, `pointsOps_fuse_unit_right`,
  `pointsOps_fuse_braiding`: the laws, in the form of `DiscSystem.Ops.LawsOn`.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace RibbonGraphB

universe w zM uS

section Arrows

variable {D B : Type*} [Category D] [Category B]

/-- Composites of images are images of composites. -/
theorem arrow_mk_trans_map (F : B ⥤ D) {P Q R : D} {X Y Z : B} {i : P ≅ Q} {j : Q ≅ R}
    {a : X ⟶ Y} {b : Y ⟶ Z} (hi : Arrow.mk i.hom = Arrow.mk (F.map a))
    (hj : Arrow.mk j.hom = Arrow.mk (F.map b)) :
    Arrow.mk (i ≪≫ j).hom = Arrow.mk (F.map (a ≫ b)) := by
  rw [F.map_comp]
  exact arrow_mk_comp_congr hi hj

/-- Isomorphisms with the same arrow are equal. -/
theorem iso_ext_of_arrow_mk {P Q : D} {i j : P ≅ Q} (h : Arrow.mk i.hom = Arrow.mk j.hom) :
    i = j :=
  Iso.ext (Arrow.mk_injective _ _ h)

end Arrows

/-- A comparison of values at equal families and objects is an equality. -/
theorem exists_cast_hom_eq {D : DiscSystem} {A E : Type*} [Category A] [Category E]
    (V : DiscSystem.Value D A E) {r : ℕ} {e e' : D.Y r} {X X' : Fin r → A} (he : e = e')
    (hX : X = X') : ∃ h, (DiscSystem.Value.cast V he hX).hom = eqToHom h :=
  ⟨by rw [he, hX], rfl⟩

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U) {r : ℕ}
  (e : TamePlanes S (r + 1))

/-- The motion, with the colours named. -/
theorem arrow_mk_transportMotion_of_eq {s n : ℕ} {m : Canon.DiscMotion s (r + 1)}
    (hm : IsSmoothMotion m) {g h : TamePlanes S s}
    (hg : (DiscSystem.smooth S).pre (m.config 0) e = g)
    (hh : (DiscSystem.smooth S).pre (m.config 1) e = h) {τ : ℝ → ℝ} (hτ : IsMotionTime τ)
    (X : Fin s → C) {f : Fin n → Fin s} (hf : Function.Injective f)
    (hf0 : ∀ i, m.target i = 0 ↔ i ∈ range f) {o : Fin r → Fin s}
    (ho : ∀ q i, m.target i = q.succ ↔ i = o q)
    (hstill : ∀ q t, (m.config t).centre (o q) = 0 ∧ (m.config t).scale (o q) = 1)
    {a : Fin n → C} {T : Fin r → C} (ha : X ∘ f = a) (hT : X ∘ o = T)
    {P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (hp : IsFramePath (discFrames m f hτ.clock))
    (hP : P.pts = framedPoints (discFrames m f hτ.clock · 0) a)
    (hQ : Q.pts = framedPoints (discFrames m f hτ.clock · 1) a) :
    Arrow.mk (DiscSystem.Value.transportMotion (pointsValue k θ hθ hι) m e hg hh X).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map (SkeinCat.frameTrack k θ hp hP hQ)) := by
  subst ha hT
  exact arrow_mk_transportMotion k θ hθ hι hm e hg hh hτ X hf hf0 ho hstill hp hP hQ

/-! ### Operations at the planes of a pair -/

/-- Fusing the first two of three points. -/
theorem arrow_mk_pointsOps_fuseAt_pre_pair (a b c : C) (T : Fin r → C) :
    Arrow.mk ((pointsOps k θ hθ hι).fuseAt
        ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e)
        (Fin.cons a (Fin.cons b (Fin.cons c T)))).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map ((SkeinCat.pairJuxtapose k θ).map
        (SkeinCat.pairHom k θ (SkeinCat.fork k θ hθ a b).hom
          (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj c))))) :=
  (arrow_mk_pointsOps_fuseAt k θ hθ hι _ _).trans
    (arrow_mk_inPlanes_pre_pair k θ hθ hι e T _ (arrow_mk_fusePlanes_zero k θ hθ a b _)
      (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ 0)
      fun q => arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ q.succ)

/-- Fusing the last two of three points. -/
theorem arrow_mk_pointsOps_fuseAt_pre_swap_pair (a b c : C) (T : Fin r → C) :
    Arrow.mk ((pointsOps k θ hθ hι).fuseAt
        ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel (Canon.swapFirst r))
          ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e))
        (Fin.cons b (Fin.cons c (Fin.cons a T)))).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map ((SkeinCat.pairJuxtapose k θ).map
        (SkeinCat.pairHom k θ (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj a))
          (SkeinCat.fork k θ hθ b c).hom))) :=
  (arrow_mk_pointsOps_fuseAt k θ hθ hι _ _).trans
    (arrow_mk_inPlanes_pre_swap_pair k θ hθ hι e T _
      (arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ 0)
      (arrow_mk_fusePlanes_zero k θ hθ b c _)
      fun q => arrow_mk_fusePlanes_hom_app_succ k θ hθ (r + 1) _ q.succ)

/-- The unit colour in the first disc of a pair. -/
theorem arrow_mk_pointsOps_unitAt_pre_pair (a : C) (T : Fin r → C) :
    Arrow.mk ((pointsOps k θ hθ hι).unitAt
        ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e) (Fin.cons a T)).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map ((SkeinCat.pairJuxtapose k θ).map
        (SkeinCat.pairHom k θ (SkeinCat.unitFork k θ hθ).hom
          (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj a))))) :=
  (arrow_mk_pointsOps_unitAt k θ hθ hι _ _).trans
    (arrow_mk_inPlanes_pre_pair k θ hθ hι e T _ (arrow_mk_unitPlanes_zero k θ hθ _)
      (arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ 0)
      fun q => arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ q.succ)

/-- The unit colour in the second disc of a pair. -/
theorem arrow_mk_pointsOps_unitAt_pre_swap_pair (a : C) (T : Fin r → C) :
    Arrow.mk ((pointsOps k θ hθ hι).unitAt
        ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel (Canon.swapFirst r))
          ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e)) (Fin.cons a T)).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map ((SkeinCat.pairJuxtapose k θ).map
        (SkeinCat.pairHom k θ (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj a))
          (SkeinCat.unitFork k θ hθ).hom))) :=
  (arrow_mk_pointsOps_unitAt k θ hθ hι _ _).trans
    (arrow_mk_inPlanes_pre_swap_pair k θ hθ hι e T _
      (arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ 0)
      (arrow_mk_unitPlanes_zero k θ hθ _)
      fun q => arrow_mk_unitPlanes_hom_app_succ k θ hθ (r + 1) _ q.succ)

/-! ### The laws -/

/-- The time of the motions. -/
theorem isMotionTime_third : IsMotionTime (smoothStep (1 / 3) (2 / 3)) :=
  isMotionTime_smoothStep (by norm_num) (by norm_num) (by norm_num)

/-- **The motion of associativity acts as the associator.** -/
theorem pointsOps_fuse_assoc (a b c : C) (T : Fin r → C) :
    (pointsOps k θ hθ hι).fuseAt _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
        (pointsOps k θ hθ hι).fuseAt e (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
        DiscSystem.Value.mapIso (pointsValue k θ hθ hι) e (Canon.DiscTuple.consIso (α_ a b c) T) =
      DiscSystem.Value.transportMotion (pointsValue k θ hθ hι) (Canon.DiscMotion.assoc r) e
          ((DiscSystem.smooth S).assoc_zero e) ((DiscSystem.smooth S).assoc_one e) _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ Canon.rotateThree r)
          (Canon.DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.rotateThree r) _ _ ≪≫
        (pointsOps k θ hθ hι).fuseAt _ _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (X' := Fin.cons a (Fin.cons (b ⊗ c) T) ∘ Canon.swapFirst r)
          (Canon.DiscTuple.cons_swapFirst _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.swapFirst r) _ _ ≪≫
        (pointsOps k θ hθ hι).fuseAt e (Fin.cons a (Fin.cons (b ⊗ c) T)) := by
  refine iso_ext_of_arrow_mk ?_
  have hM := arrow_mk_transportMotion_of_eq k θ hθ hι e (isSmoothMotion_assoc r)
    ((DiscSystem.smooth S).assoc_zero e) ((DiscSystem.smooth S).assoc_one e) isMotionTime_third
    (Fin.cons a (Fin.cons b (Fin.cons c T))) (f := ![0, Fin.succ 0, Fin.succ (Fin.succ 0)])
    (Function.LeftInverse.injective (g := Fin.cases (0 : Fin 3) (Fin.cases 1 fun _ => 2))
      fun l => by fin_cases l <;> rfl)
    (Fin.cases (iff_of_true rfl ⟨0, rfl⟩) (Fin.cases (iff_of_true rfl ⟨1, rfl⟩) (Fin.cases
      (iff_of_true rfl ⟨2, rfl⟩) fun i => iff_of_false (Fin.succ_ne_zero i) fun ⟨l, hl⟩ =>
        match l with
        | 0 => (Fin.succ_ne_zero _).symm hl
        | 1 => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ hl)
        | 2 => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ (Fin.succ_injective _ hl)))))
    (o := fun q => q.succ.succ.succ)
    (fun q => Fin.cases (iff_of_false (Fin.succ_ne_zero q).symm (Fin.succ_ne_zero _).symm)
      (Fin.cases (iff_of_false (Fin.succ_ne_zero q).symm
          fun h => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ h))
        (Fin.cases (iff_of_false (Fin.succ_ne_zero q).symm fun h =>
            (Fin.succ_ne_zero _).symm (Fin.succ_injective _ (Fin.succ_injective _ h)))
          fun i => by simp [Canon.DiscMotion.assoc])))
    (fun q t => ⟨rfl, rfl⟩) (a := ![a, b, c]) (T := T)
    (funext fun l => by fin_cases l <;> rfl) rfl
    (isRowPath_assoc isMotionTime_third r).isFramePath
    (SkeinCat.pts_assoc_start k θ isMotionTime_third r a b c)
    (SkeinCat.pts_assoc_end k θ isMotionTime_third r a b c)
  refine (arrow_mk_trans_map (firstPlane k θ hθ hι e T)
    (arrow_mk_pointsOps_fuseAt_pre_pair k θ hθ hι e a b c T)
    (arrow_mk_trans_map _ (arrow_mk_pointsOps_fuseAt_cons k θ hθ hι e (a ⊗ b) c T)
      (arrow_mk_mapIso_consIso k θ hθ hι e (α_ a b c) T))).trans
    ((congrArg (fun f => Arrow.mk ((firstPlane k θ hθ hι e T).map f))
      (SkeinCat.fork_assoc_discFrames k θ isMotionTime_third r hθ a b c)).trans ?_)
  exact (arrow_mk_trans_map _ hM
    ((arrow_mk_trans_left (exists_cast_hom_eq _ _ _) _).trans
      ((arrow_mk_trans_left (exists_relabelAt_hom_eq k θ hθ hι _ _ _) _).trans
        (arrow_mk_trans_map _ (arrow_mk_pointsOps_fuseAt_pre_swap_pair k θ hθ hι e a b c T)
          ((arrow_mk_trans_left (exists_cast_hom_eq _ _ _) _).trans
            ((arrow_mk_trans_left (exists_relabelAt_hom_eq k θ hθ hι _ _ _) _).trans
              (arrow_mk_pointsOps_fuseAt_cons k θ hθ hι e a (b ⊗ c) T))))))).symm

/-- Growing a disc centred on the real axis, as a track in the first plane. -/
theorem arrow_mk_transportMotion_grow {ε : ℂ} (hε : ‖ε‖ = 1) {x : ℝ} (hx : ε = (x : ℂ))
    (hI : x ∈ Icc (-1 : ℝ) 1) {g h : TamePlanes S (r + 1)}
    (hg : (DiscSystem.smooth S).pre ((Canon.DiscMotion.grow r ε hε).config 0) e = g)
    (hh : (DiscSystem.smooth S).pre ((Canon.DiscMotion.grow r ε hε).config 1) e = h)
    (a : C) (T : Fin r → C) (hn : ‖(x : ℂ)‖ = 1)
    {P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (hP : P.pts = framedPoints (discFrames (Canon.DiscMotion.grow r (x : ℂ) hn)
      (fun _ : Fin 1 => 0) isMotionTime_third.clock · 0) fun _ => a)
    (hQ : Q.pts = framedPoints (discFrames (Canon.DiscMotion.grow r (x : ℂ) hn)
      (fun _ : Fin 1 => 0) isMotionTime_third.clock · 1) fun _ => a) :
    Arrow.mk (DiscSystem.Value.transportMotion (pointsValue k θ hθ hι)
        (Canon.DiscMotion.grow r ε hε) e hg hh (Fin.cons a T)).hom =
      Arrow.mk ((firstPlane k θ hθ hι e T).map (SkeinCat.frameTrack k θ
        (isRowPath_grow isMotionTime_third r hI hn).isFramePath hP hQ)) := by
  subst hx
  exact arrow_mk_transportMotion_of_eq k θ hθ hι e (isSmoothMotion_grow r _ _) hg hh
    isMotionTime_third (Fin.cons a T) (fun _ _ _ => Subsingleton.elim _ _)
    (fun i => ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, hl⟩ => hl.symm⟩) (o := Fin.succ)
    (fun q i => Iff.rfl) (fun q t => ⟨rfl, rfl⟩) rfl rfl _ hP hQ

/-- **Growing a disc beside an empty one acts as the left unitor.** -/
theorem pointsOps_fuse_unit_left (a : C) (T : Fin r → C) :
    (pointsOps k θ hθ hι).unitAt _ (Fin.cons a T) ≪≫
        (pointsOps k θ hθ hι).fuseAt e (Fin.cons (𝟙_ C) (Fin.cons a T)) ≪≫
        DiscSystem.Value.mapIso (pointsValue k θ hθ hι) e (Canon.DiscTuple.consIso (λ_ a) T) =
      DiscSystem.Value.transportMotion (pointsValue k θ hθ hι)
        (Canon.DiscMotion.grow r 1 norm_one) e ((DiscSystem.smooth S).grow_one_zero e)
        ((DiscSystem.smooth S).grow_one 1 norm_one e) _ := by
  refine iso_ext_of_arrow_mk ?_
  have hn : ‖((1 : ℝ) : ℂ)‖ = 1 := by simp
  refine (arrow_mk_trans_map (firstPlane k θ hθ hι e T)
    (arrow_mk_pointsOps_unitAt_pre_pair k θ hθ hι e a T)
    (arrow_mk_trans_map _ (arrow_mk_pointsOps_fuseAt_cons k θ hθ hι e (𝟙_ C) a T)
      (arrow_mk_mapIso_consIso k θ hθ hι e (λ_ a) T))).trans
    ((congrArg (fun f => Arrow.mk ((firstPlane k θ hθ hι e T).map f))
      (SkeinCat.fork_unit_left_discFrames k θ isMotionTime_third r hθ a hn)).trans ?_)
  exact (arrow_mk_transportMotion_grow k θ hθ hι e norm_one Complex.ofReal_one.symm
    (by norm_num) _ _ a T hn _ _).symm

/-- **Growing a disc before an empty one acts as the right unitor.** -/
theorem pointsOps_fuse_unit_right (a : C) (T : Fin r → C) :
    (pointsOps k θ hθ hι).unitAt _ (Fin.cons a T) ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (X' := Fin.cons a (Fin.cons (𝟙_ C) T) ∘ Canon.swapFirst r)
          (Canon.DiscTuple.cons_swapFirst _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.swapFirst r) _ _ ≪≫
        (pointsOps k θ hθ hι).fuseAt e (Fin.cons a (Fin.cons (𝟙_ C) T)) ≪≫
        DiscSystem.Value.mapIso (pointsValue k θ hθ hι) e (Canon.DiscTuple.consIso (ρ_ a) T) =
      DiscSystem.Value.transportMotion (pointsValue k θ hθ hι)
        (Canon.DiscMotion.grow r (-1) (by simp)) e ((DiscSystem.smooth S).grow_neg_one_zero e)
        ((DiscSystem.smooth S).grow_one (-1) (by simp) e) _ := by
  refine iso_ext_of_arrow_mk ?_
  have hn : ‖((-1 : ℝ) : ℂ)‖ = 1 := by simp
  refine (arrow_mk_trans_map (firstPlane k θ hθ hι e T)
    (arrow_mk_pointsOps_unitAt_pre_swap_pair k θ hθ hι e a T)
    ((arrow_mk_trans_left (exists_cast_hom_eq _ _ _) _).trans
      ((arrow_mk_trans_left (exists_relabelAt_hom_eq k θ hθ hι _ _ _) _).trans
        (arrow_mk_trans_map _ (arrow_mk_pointsOps_fuseAt_cons k θ hθ hι e a (𝟙_ C) T)
          (arrow_mk_mapIso_consIso k θ hθ hι e (ρ_ a) T))))).trans
    ((congrArg (fun f => Arrow.mk ((firstPlane k θ hθ hι e T).map f))
      (SkeinCat.fork_unit_right_discFrames k θ isMotionTime_third r hθ a hn)).trans ?_)
  exact (arrow_mk_transportMotion_grow k θ hθ hι e (by simp) (x := -1) (by simp)
    (by norm_num) _ _ a T hn _ _).symm

/-- **The half turn of two discs acts as the braiding.** -/
theorem pointsOps_fuse_braiding (a b : C) (T : Fin r → C) :
    (pointsOps k θ hθ hι).fuseAt e (Fin.cons a (Fin.cons b T)) ≪≫
        DiscSystem.Value.mapIso (pointsValue k θ hθ hι) e (Canon.DiscTuple.consIso (β_ a b) T) =
      DiscSystem.Value.transportMotion (pointsValue k θ hθ hι) (Canon.DiscMotion.halfTurn r) e
          ((DiscSystem.smooth S).halfTurn_zero e) ((DiscSystem.smooth S).halfTurn_one e) _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (X' := Fin.cons b (Fin.cons a T) ∘ Canon.swapFirst r)
          (Canon.DiscTuple.cons_swapFirst _ _ _) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.swapFirst r) _ _ ≪≫
        (pointsOps k θ hθ hι).fuseAt e (Fin.cons b (Fin.cons a T)) := by
  refine iso_ext_of_arrow_mk ?_
  refine (arrow_mk_trans_map (firstPlane k θ hθ hι e T)
    (arrow_mk_pointsOps_fuseAt_cons k θ hθ hι e a b T)
    (arrow_mk_mapIso_consIso k θ hθ hι e (β_ a b) T)).trans
    ((congrArg (fun f => Arrow.mk ((firstPlane k θ hθ hι e T).map f))
      (SkeinCat.fork_braiding_discFrames k θ isMotionTime_third r hθ a b)).trans ?_)
  refine (arrow_mk_trans_map _ (arrow_mk_transportMotion_of_eq k θ hθ hι e
    (isSmoothMotion_halfTurn r) ((DiscSystem.smooth S).halfTurn_zero e)
    ((DiscSystem.smooth S).halfTurn_one e) isMotionTime_third (Fin.cons a (Fin.cons b T))
    (f := ![0, Fin.succ 0])
    (Function.LeftInverse.injective (g := Fin.cases (0 : Fin 2) fun _ => 1)
      fun l => by fin_cases l <;> rfl)
    (Fin.cases (iff_of_true rfl ⟨0, rfl⟩) (Fin.cases (iff_of_true rfl ⟨1, rfl⟩)
      fun i => iff_of_false (Fin.succ_ne_zero i) fun ⟨l, hl⟩ => match l with
        | 0 => (Fin.succ_ne_zero _).symm hl
        | 1 => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ hl)))
    (o := fun q => q.succ.succ)
    (fun q => Fin.cases (iff_of_false (Fin.succ_ne_zero q).symm (Fin.succ_ne_zero _).symm)
      (Fin.cases (iff_of_false (Fin.succ_ne_zero q).symm
          fun h => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ h))
        fun i => by simp [Canon.DiscMotion.halfTurn]))
    (fun q t => ⟨rfl, rfl⟩) (funext fun l => by fin_cases l <;> rfl) rfl
    (isCrossPath_halfTurn isMotionTime_third r).isFramePath _ _)
    ((arrow_mk_trans_left (exists_cast_hom_eq _ _ _) _).trans
      ((arrow_mk_trans_left (exists_relabelAt_hom_eq k θ hθ hι _ _ _) _).trans
        (arrow_mk_pointsOps_fuseAt_cons k θ hθ hι e b a T)))).symm

end RibbonGraphB

end
