import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange.Comparison
import Canon.CobordismProgram.SphereGamma.Proofs.SuspensionShift
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The stabilisation is levelwise the infinite loop spaces of smash products with spheres

The coherent map from the stabilisation to the spectrum `m ↦ Ω^∞ (E ∧ S^m)` is a weak homotopy
equivalence at every level, for every spectrum.  By induction on the level: one circle splits off
by the suspension isomorphism, the other coordinates by the level before for `E ∧ S¹`.

## Main results

* `CobordismProgram.interchange.isWeakEquivalence_level`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram.stabilisation CobordismProgram.SphereGamma
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram.interchange

variable (E : SequentialSpectrum.{0})

/-! ### The level zero -/

/-- The smash product with the zero sphere is the spectrum. -/
def zeroHom : spectrumShift E 0 ⟶ sphereSmash E 0 where
  app q := ⟨fun x => sphereMk E 0 q (castSpace E (Nat.zero_add q) x) 0,
    (sphereLevels.continuous_sphereMk E 0 q).comp
      ((castSpace E (Nat.zero_add q)).continuous.prodMk continuous_const)⟩
  app_base q := (congrArg (fun x => sphereMk E 0 q x 0) (castSpace_base E _)).trans
    (sphereLevels.sphereMk_base E 0 q 0)
  app_structMap q t x :=
    congrArg (fun w => sphereMk E 0 (q + 1) w 0) (structMap_castSpace E (Nat.zero_add q) _ t x).symm

/-- Its inverse. -/
def zeroInv : sphereSmash E 0 ⟶ spectrumShift E 0 where
  app q := ⟨Quot.lift (fun p : E.space q × (Fin 0 → I) => castSpace E (Nat.zero_add q).symm p.1)
      (fun p p' h => by
        have key : ∀ r, E.IsCollapsed (Fin 0 → I) (Cube.boundary (Fin 0)) q r →
            r.1 = E.base q := fun r hr => hr.resolve_right fun ⟨i, _⟩ => i.elim0
        exact congrArg (castSpace E _) ((key p h.1).trans (key p' h.2).symm)),
    continuous_quot_lift _ ((castSpace E _).continuous.comp continuous_fst)⟩
  app_base q := castSpace_base E _
  app_structMap q t := Quot.ind fun p =>
    (structMap_castSpace E (Nat.zero_add q).symm _ t p.1).symm

/-- Moving there and back. -/
theorem castSpace_castSpace {a b : ℕ} (h : a = b) (x : E.space a) :
    castSpace E h.symm (castSpace E h x) = x := by
  subst h
  rfl

/-- The comparison at level `0` is an isomorphism. -/
theorem isIso_zeroHom : IsIso (zeroHom E) :=
  ⟨zeroInv E, SequentialSpectrum.hom_ext fun _ x => castSpace_castSpace E _ x,
    SequentialSpectrum.hom_ext fun q => Quot.ind fun p =>
      congrArg (Quot.mk _) (Prod.ext (castSpace_castSpace E (Nat.zero_add q).symm p.1)
        (Subsingleton.elim _ _))⟩

/-- The map of the level `0` is that of this isomorphism. -/
theorem level_zero : level E 0 = infiniteLoop.map (zeroHom E) := by
  ext k y
  obtain ⟨r, x, rfl⟩ := exists_eq_ι_infiniteLoop y
  refine (level_ι E 0 r r (Nat.zero_add r) x).trans
    (Eq.trans ?_ (infiniteLoop_map_ι _ _).symm)
  refine congrArg ((colimit.ι (loopSystem (sphereSmash E 0)) r).app k) ?_
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact GenLoop.ext _ _ fun v => congrArg (Quot.mk _) (Prod.ext rfl (Subsingleton.elim _ _))

/-! ### One circle split off -/

/-- The last coordinate reflected. -/
def flipLast {r : ℕ} (z : Fin (r + 1) → I) : Fin (r + 1) → I :=
  Fin.snoc (Fin.init z) (σ (z (Fin.last r)))

/-- The reflection of the last coordinate is continuous. -/
theorem continuous_flipLast {r : ℕ} : Continuous (flipLast (r := r)) :=
  Continuous.finSnoc (continuous_pi fun _ => continuous_apply _)
    (unitInterval.continuous_symm.comp (continuous_apply _))

/-- Reflecting twice is the identity. -/
theorem flipLast_flipLast {r : ℕ} (z : Fin (r + 1) → I) : flipLast (flipLast z) = z := by
  simp [flipLast, unitInterval.symm_symm]

/-- The reflection keeps the boundary of the cube. -/
theorem flipLast_mem_boundary {r : ℕ} {z : Fin (r + 1) → I}
    (h : z ∈ Cube.boundary (Fin (r + 1))) : flipLast z ∈ Cube.boundary (Fin (r + 1)) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  cases i using Fin.lastCases with
  | last => simpa [flipLast, or_comm] using hi
  | cast j => simpa [flipLast, Fin.init] using hi

/-- The tail of the flipped is the flipped tail. -/
theorem flipLast_succ {r : ℕ} (z : Fin (r + 2) → I) :
    (fun i => flipLast z i.succ) = flipLast fun i => z i.succ := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [flipLast, Fin.succ_last]
  | cast j => simp [flipLast, Fin.succ_castSucc, Fin.init, -Fin.castSucc_succ]

/-- A space of one index of `E ∧ S¹`, as that of an equal index, on loops with the last
coordinate reflected. -/
def flipStage {a b r : ℕ} (h : a = b) :
    C(GenLoop (Fin (r + 1)) ((suspended E).space a) ((suspended E).base a),
      GenLoop (Fin (r + 1)) ((suspended E).space b) ((suspended E).base b)) where
  toFun β :=
    ⟨⟨fun z => castSpace (suspended E) h (β.1 (flipLast z)),
      (castSpace (suspended E) h).continuous.comp (β.1.continuous.comp continuous_flipLast)⟩,
      fun z hz => (congrArg (castSpace (suspended E) h) (β.2 _ (flipLast_mem_boundary hz))).trans
        (castSpace_base (suspended E) h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (castSpace (suspended E) h).continuous.comp (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_flipLast.comp continuous_snd)))

/-- Flipping twice is the identity. -/
theorem flipStage_flipStage {a b r : ℕ} (h : a = b)
    (β : GenLoop (Fin (r + 1)) ((suspended E).space a) ((suspended E).base a)) :
    flipStage E h.symm (flipStage E h β) = β := by
  subst h
  exact GenLoop.ext _ _ fun z => congrArg β.1 (flipLast_flipLast z)

variable (m : ℕ)

/-- The loops of one more coordinate of `E_(m+1+r) ∧ S¹`, as the stage `r + 1` of the level `m`
for `E ∧ S¹`. -/
def reindex (r : ℕ) :
    (shiftedSequence (spectrumShift E (m + 1 : ℕ))).obj r ≅
      (loopSystem (spectrumShift (suspended E) m)).obj (r + 1) :=
  TopCat.toSSet.mapIso (TopCat.isoOfHomeo
    { toFun := flipStage E (show m + 1 + r = m + (r + 1) by omega)
      invFun := flipStage E (show m + (r + 1) = m + 1 + r by omega)
      left_inv := flipStage_flipStage E _
      right_inv := flipStage_flipStage E _
      continuous_toFun := map_continuous _
      continuous_invFun := map_continuous _ })

/-- Reindexing commutes with the suspensions. -/
theorem reindex_succ (r : ℕ) :
    (shiftedSequence (spectrumShift E (m + 1 : ℕ))).map (homOfLE r.le_succ) ≫
        (reindex E m (r + 1)).hom =
      (reindex E m r).hom ≫
        (loopSystem (spectrumShift (suspended E) m)).map (homOfLE (r + 1).le_succ) := by
  rw [shiftedSequence_map_succ]
  simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
  refine (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
    (TopCat.hom_ext (ContinuousMap.ext fun β => GenLoop.ext _ _ fun z => ?_))).trans
      (TopCat.toSSet.map_comp _ _))
  exact ((congrArg (castSpace (suspended E) _) (congrArg ((suspended E).structMap (m + 1 + r))
    (Prod.ext (Fin.snoc_castSucc (α := fun _ => I) (σ (z (Fin.last (r + 1)))) (Fin.init z)
      (0 : Fin (r + 1)))
      (congrArg β.1 (flipLast_succ z))))).trans
        (structMap_castSpace (suspended E) _ _ (z 0) _).symm)

/-- The shifted sequence has the colimit of the level `m` for `E ∧ S¹`. -/
def reindexCocone : Cocone (shiftedSequence (spectrumShift E (m + 1 : ℕ))) where
  pt := infiniteLoop.obj (spectrumShift (suspended E) m)
  ι := NatTrans.ofSequence
    (fun r => (reindex E m r).hom ≫ colimit.ι (loopSystem (spectrumShift (suspended E) m)) (r + 1))
    fun r => by
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (reindex_succ E m r)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (colimit.w (loopSystem (spectrumShift (suspended E) m)) _))))

/-- Going back from a stage. -/
def backCocone (s : Cocone (shiftedSequence (spectrumShift E (m + 1 : ℕ)))) :
    Cocone (loopSystem (spectrumShift (suspended E) m)) where
  pt := s.pt
  ι := NatTrans.ofSequence
    (fun p => (loopSystem (spectrumShift (suspended E) m)).map (homOfLE p.le_succ) ≫
      (reindex E m p).inv ≫ s.ι.app p)
    fun p => by
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine congrArg (_ ≫ ·) ?_
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (s.w (homOfLE p.le_succ)))
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      rw [Iso.comp_inv_eq, Category.assoc, reindex_succ, Iso.inv_hom_id_assoc]

/-- It is a colimit. -/
def isColimitReindexCocone : IsColimit (reindexCocone E m) where
  desc s := colimit.desc _ (backCocone E m s)
  fac s r := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (colimit.ι_desc (backCocone E m s) (r + 1))).trans ?_)
    refine Eq.trans ?_ (s.w (homOfLE r.le_succ))
    refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
    refine congrArg (· ≫ _) ?_
    rw [Iso.comp_inv_eq]
    exact (reindex_succ E m r).symm
  uniq s g hg := by
    refine colimit.hom_ext (F := loopSystem (spectrumShift (suspended E) m)) fun p => ?_
    refine Eq.trans ?_ (colimit.ι_desc (backCocone E m s) p).symm
    refine (congrArg (· ≫ g)
      (colimit.w (loopSystem (spectrumShift (suspended E) m)) (homOfLE p.le_succ)).symm).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    rw [Iso.eq_inv_comp, ← hg p]
    exact (Category.assoc _ _ _).symm

/-- The suspension isomorphism, reindexed. -/
def splitCircle :
    infiniteLoop.obj (spectrumShift E (m + 1 : ℕ)) ⟶
      infiniteLoop.obj (spectrumShift (suspended E) m) :=
  colimit.desc (loopSystem (spectrumShift E (m + 1 : ℕ)))
    ((Cocone.precompose (smashCircle (spectrumShift E (m + 1 : ℕ)))).obj (reindexCocone E m))

/-- It is a weak equivalence. -/
theorem isWeakEquivalence_splitCircle : HigherCat.IsWeakEquivalence (splitCircle E m) :=
  isWeakEquivalence_smashCircle (spectrumShift E (m + 1 : ℕ)) (colimit.isColimit _)
    (isColimitReindexCocone E m) (splitCircle E m) fun q => colimit.ι_desc _ q

/-! ### The spheres regrouped -/

/-- The pair of the iterated classes, as a class of the higher sphere, at a point. -/
def regroupPoint (q : ℕ) :
    C((sphereSmash (suspended E) m).space q, (sphereSmash E (m + 1)).space q) :=
  let Φ : (suspended E).space q × (Fin m → I) → (sphereSmash E (m + 1)).space q :=
    fun p => Quot.lift (fun r : E.space q × I => sphereMk E (m + 1) q r.1 (Fin.snoc p.2 r.2))
      (fun r r' h => by
        have key : ∀ r : E.space q × I, E.IsCollapsed I ({0, 1} : Set I) q r →
            sphereMk E (m + 1) q r.1 (Fin.snoc p.2 r.2) = (sphereSmash E (m + 1)).base q := by
          rintro ⟨x, u⟩ (rfl | hu)
          · exact sphereLevels.sphereMk_base E _ _ _
          · exact sphereLevels.sphereMk_boundary E _ _ _
              (sphereLevels.snoc_end_mem_boundary _ hu)
        exact (key r h.1).trans (key r' h.2).symm) p.1
  ⟨Quot.lift Φ fun p p' h => by
      have key : ∀ p, (suspended E).IsCollapsed (Fin m → I) (Cube.boundary (Fin m)) q p →
          Φ p = (sphereSmash E (m + 1)).base q := by
        rintro ⟨w, v⟩ hp
        obtain ⟨⟨x, u⟩, rfl⟩ := Quot.exists_rep w
        rcases hp with hp | hp
        · exact (congrArg (fun w => Φ (w, v)) hp).trans (sphereLevels.sphereMk_base E _ _ _)
        · exact sphereLevels.sphereMk_boundary E _ _ _ (sphereLevels.snoc_mem_boundary hp _)
      exact (key p h.1).trans (key p' h.2).symm,
    continuous_quot_lift _ (isQuotientMap_quot_mk.continuous_lift_prod_left
      ((sphereLevels.continuous_sphereMk E (m + 1) q).comp
        (f := fun r : (E.space q × I) × (Fin m → I) =>
          (r.1.1, Fin.snoc (α := fun _ => I) r.2 r.1.2))
        ((continuous_fst.comp continuous_fst).prodMk
          (Continuous.finSnoc continuous_snd (continuous_snd.comp continuous_fst)))))⟩

/-- A class of the higher sphere, as an iterated class. -/
def ungroupPoint (q : ℕ) :
    C((sphereSmash E (m + 1)).space q, (sphereSmash (suspended E) m).space q) :=
  ⟨Quot.lift (fun p : E.space q × (Fin (m + 1) → I) =>
      sphereMk (suspended E) m q (suspendedMk E q p.1 (p.2 (Fin.last m))) (Fin.init p.2))
      fun p p' h => by
        have key : ∀ p, E.IsCollapsed (Fin (m + 1) → I) (Cube.boundary (Fin (m + 1))) q p →
            sphereMk (suspended E) m q (suspendedMk E q p.1 (p.2 (Fin.last m))) (Fin.init p.2) =
              (sphereSmash (suspended E) m).base q := by
          rintro ⟨x, w⟩ (rfl | ⟨i, hi⟩)
          · rw [suspendedMk_base]
            exact sphereLevels.sphereMk_base (suspended E) _ _ _
          · cases i using Fin.lastCases with
            | last =>
              rw [suspendedMk_end E q x hi]
              exact sphereLevels.sphereMk_base (suspended E) _ _ _
            | cast j => exact sphereLevels.sphereMk_boundary (suspended E) _ _ _ ⟨j, hi⟩
        exact (key p h.1).trans (key p' h.2).symm,
    continuous_quot_lift _ ((sphereLevels.continuous_sphereMk (suspended E) m q).comp
      (f := fun p : E.space q × (Fin (m + 1) → I) =>
        (suspendedMk E q p.1 (p.2 (Fin.last m)), Fin.init p.2))
      (((continuous_suspendedMk E q).comp (continuous_fst.prodMk
          ((continuous_apply (Fin.last m)).comp continuous_snd))).prodMk
        (continuous_pi fun j : Fin m => (continuous_apply j.castSucc).comp continuous_snd)))⟩

/-- The spheres regrouped. -/
def regroup : sphereSmash (suspended E) m ⟶ sphereSmash E (m + 1) where
  app := regroupPoint E m
  app_base _ := sphereLevels.sphereMk_base E _ _ _
  app_structMap q t := Quot.ind fun p => by
    obtain ⟨w, v⟩ := p
    obtain ⟨⟨x, u⟩, rfl⟩ := Quot.exists_rep w
    rfl

/-- The spheres ungrouped. -/
def ungroup : sphereSmash E (m + 1) ⟶ sphereSmash (suspended E) m where
  app := ungroupPoint E m
  app_base q := (congrArg (fun w => sphereMk (suspended E) m q w _)
    (suspendedMk_base E q _)).trans (sphereLevels.sphereMk_base (suspended E) _ _ _)
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- Regrouping is an isomorphism. -/
theorem isIso_regroup : IsIso (regroup E m) :=
  ⟨ungroup E m, SequentialSpectrum.hom_ext fun q => Quot.ind fun p => by
    obtain ⟨w, v⟩ := p
    obtain ⟨⟨x, u⟩, rfl⟩ := Quot.exists_rep w
    change sphereMk (suspended E) m q (suspendedMk E q x ((Fin.snoc v u : Fin (m + 1) → I) _))
      (Fin.init (Fin.snoc v u : Fin (m + 1) → I)) = _
    rw [Fin.snoc_last, Fin.init_snoc]
    rfl,
    SequentialSpectrum.hom_ext fun q => Quot.ind fun p => by
      change sphereMk E (m + 1) q p.1 (Fin.snoc (Fin.init p.2) (p.2 (Fin.last m))) = _
      rw [Fin.snoc_init_self]
      rfl⟩

/-- The map of a level from that of the level before. -/
theorem level_succ_eq :
    level E (m + 1) = splitCircle E m ≫ level (suspended E) m ≫ infiniteLoop.map (regroup E m) := by
  ext k y
  obtain ⟨r, x, rfl⟩ := exists_eq_ι_infiniteLoop y
  have hs : (splitCircle E m).app k
      ((colimit.ι (loopSystem (spectrumShift E (m + 1 : ℕ))) r).app k x) =
        (colimit.ι (loopSystem (spectrumShift (suspended E) m)) (r + 1)).app k
          ((reindex E m r).hom.app k
            (((smashCircle (spectrumShift E (m + 1 : ℕ))).app r).app k x)) :=
    congrArg (fun g : (loopSystem (spectrumShift E (m + 1 : ℕ))).obj r ⟶
        infiniteLoop.obj (spectrumShift (suspended E) m) => g.app k x)
      (colimit.ι_desc ((Cocone.precompose (smashCircle (spectrumShift E (m + 1 : ℕ)))).obj
        (reindexCocone E m)) r)
  refine (level_ι E (m + 1) r (m + (r + 1)) (by omega) x).trans
    (Eq.trans ?_ ((congrArg (fun w => (infiniteLoop.map (regroup E m)).app k
      ((level (suspended E) m).app k w)) hs).trans
        ((congrArg ((infiniteLoop.map (regroup E m)).app k)
          (level_ι (suspended E) m (r + 1) (m + (r + 1)) rfl _)).trans
            (infiniteLoop_map_ι _ _))).symm)
  refine congrArg ((colimit.ι (loopSystem (sphereSmash E (m + 1))) (m + (r + 1))).app k) ?_
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  refine GenLoop.ext _ _ fun v => ?_
  have hc : ∀ {a b : ℕ} (h : a = b) (w : E.space a) (u : I),
      castSpace (suspended E) h (suspendedMk E a w u) = suspendedMk E b (castSpace E h w) u := by
    rintro a _ rfl w u
    rfl
  refine Eq.trans ?_ (congrArg (fun w => regroupPoint E m (m + (r + 1))
    (sphereMk (suspended E) m _ w _)) (hc _ _ _)).symm
  change sphereMk E (m + 1) _ _ _ = sphereMk E (m + 1) _ _ _
  congr 1
  · refine congrArg (fun w => castSpace E _ (((TopCat.toSSetObjEquiv _ k x) z).1 w)) ?_
    funext i
    simp [flipLast, headPart, Fin.init]
  · funext i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, tailPart, flipLast]
      exact congrArg (fun j => σ (v j)) (Fin.ext (by simp; omega))
    | cast j =>
      simp only [Fin.snoc_castSucc, tailPart]
      exact congrArg (fun i => σ (v i)) (Fin.ext (by simp))

/-- **Every level of the coherent map is a weak equivalence.** -/
theorem isWeakEquivalence_level : HigherCat.IsWeakEquivalence (level E m) := by
  induction m generalizing E with
  | zero =>
    have := isIso_zeroHom E
    rw [level_zero]
    exact HigherCat.isWeakEquivalence_of_isIso _
  | succ m ih =>
    have := isIso_regroup E m
    rw [level_succ_eq]
    exact (isWeakEquivalence_splitCircle E m).comp
      ((ih (suspended E)).comp (HigherCat.isWeakEquivalence_of_isIso _))

end CobordismProgram.interchange
