import Canon.Lemmas.CobordismProgram.SpectrumMaps.Family
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange.SphereLevels
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.LoopSpaces
import Canon.CobordismProgram.SphereGamma.Proofs.Turn

/-!
# The stabilisation maps coherently to the infinite loop spaces of smash products with spheres

A loop of the stage `r` of the level `m` of the stabilisation is smashed with the last `m`
coordinates, read backwards and reflected.  These maps commute strictly with suspensions; with the
structure maps they commute up to a quarter turn of the coordinate that is evaluated and the one
that is appended, and together with the turns they form a coherent map, natural in the spectrum.

## Main definitions

* `CobordismProgram.interchange.level`: the maps of the levels.
* `CobordismProgram.interchange`: the coherent map.

## Main results

* `CobordismProgram.interchange_natural`: naturality.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram.stabilisation CobordismProgram.SphereGamma
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram

namespace interchange

variable (E : SequentialSpectrum.{0})

/-- The first `r` of `q` coordinates. -/
def headPart {r q : ℕ} (h : r ≤ q) (z : Fin q → I) : Fin r → I :=
  fun i => z (Fin.castLE h i)

/-- The last `m` of `q` coordinates, read backwards and reflected. -/
def tailPart {m q : ℕ} (h : m ≤ q) (z : Fin q → I) : Fin m → I :=
  fun i => σ (z (Fin.rev (Fin.castLE h i)))

/-- The second part of a sum is at most the sum. -/
theorem right_le {m r q : ℕ} (hq : m + r = q) : r ≤ q := hq ▸ Nat.le_add_left r m

/-- The first part of a sum is at most the sum. -/
theorem left_le {m r q : ℕ} (hq : m + r = q) : m ≤ q := hq ▸ Nat.le_add_right m r

/-- The head has at most as many coordinates as the whole. -/
theorem head_le {m r q : ℕ} (hq : m + (r + 1) = q) : r ≤ q := Nat.le_of_succ_le (right_le hq)

/-- The evaluated coordinate is one of the coordinates. -/
theorem right_lt {m r q : ℕ} (hq : m + (r + 1) = q) : r < q := right_le hq

/-- Taking the first coordinates is continuous. -/
theorem continuous_headPart {r q : ℕ} (h : r ≤ q) : Continuous (headPart h) :=
  continuous_pi fun _ => continuous_apply _

/-- Taking the last coordinates is continuous. -/
theorem continuous_tailPart {m q : ℕ} (h : m ≤ q) : Continuous (tailPart h) :=
  continuous_pi fun _ => unitInterval.continuous_symm.comp (continuous_apply _)

/-- A boundary point has its first or its last coordinates on the boundary. -/
theorem headPart_or_tailPart_mem_boundary {m r q : ℕ} (hq : m + r = q) (hr : r ≤ q) (hm : m ≤ q)
    {z : Fin q → I} (hz : z ∈ Cube.boundary (Fin q)) :
    headPart hr z ∈ Cube.boundary (Fin r) ∨ tailPart hm z ∈ Cube.boundary (Fin m) := by
  obtain ⟨i, hi⟩ := hz
  by_cases h : i.1 < r
  · exact Or.inl ⟨⟨i, h⟩, by simpa [headPart] using hi⟩
  · refine Or.inr ⟨⟨q - 1 - i, by omega⟩, ?_⟩
    have e : Fin.rev (Fin.castLE hm ⟨q - 1 - i, by omega⟩) = i := Fin.ext (by simp; omega)
    simp only [tailPart, e, unitInterval.symm_eq_zero, unitInterval.symm_eq_one]
    exact hi.symm

/-- The first coordinates after the new one. -/
theorem headPart_succ {r q : ℕ} (h : r ≤ q) (z : Fin (q + 1) → I) :
    (fun i => headPart (Nat.succ_le_succ h) z i.succ) = headPart h fun i => z i.succ :=
  funext fun _ => congrArg z (Fin.ext rfl)

/-- The last coordinates after the new one. -/
theorem tailPart_succ {m q : ℕ} (h : m ≤ q) (z : Fin (q + 1) → I) :
    tailPart (h.trans q.le_succ) z = tailPart h fun i => z i.succ :=
  funext fun i => congrArg (fun j => σ (z j)) (Fin.ext (by simp; omega))

/-- A loop smashed with the last coordinates. -/
def smashLoop (m r q : ℕ) (hq : m + r = q) :
    C(loopStage (spectrumShift E m) r, loopStage (sphereSmash E m) q) where
  toFun γ :=
    ⟨⟨fun z => sphereMk E m q (castSpace E hq (γ.1 (headPart (right_le hq) z)))
        (tailPart (left_le hq) z),
      (sphereLevels.continuous_sphereMk E m q).comp
        (((castSpace E hq).continuous.comp
          (γ.1.continuous.comp (continuous_headPart (right_le hq)))).prodMk
          (continuous_tailPart (left_le hq)))⟩,
      fun z hz => by
        rcases headPart_or_tailPart_mem_boundary hq (right_le hq) (left_le hq) hz with h | h
        · change sphereMk E m q (castSpace E hq (γ.1 _)) _ = _
          rw [γ.2 _ h]
          exact (congrArg (fun x => sphereMk E m q x _) (castSpace_base E hq)).trans
            (sphereLevels.sphereMk_base E m q _)
        · exact sphereLevels.sphereMk_boundary E m q _ h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (sphereLevels.continuous_sphereMk E m q).comp
      (f := fun x : loopStage (spectrumShift E m) r × (Fin q → I) =>
        (castSpace E hq (x.1.1 (headPart (right_le hq) x.2)), tailPart (left_le hq) x.2))
      (((castSpace E hq).continuous.comp (continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_headPart (right_le hq)).comp continuous_snd)))).prodMk
        ((continuous_tailPart (left_le hq)).comp continuous_snd))

/-- Smashing with the last coordinates commutes with suspension. -/
theorem smashLoop_suspend (m r q : ℕ) (hq : m + r = q) (γ : loopStage (spectrumShift E m) r) :
    smashLoop E m (r + 1) (q + 1) (congrArg (· + 1) hq) (loopStageSucc _ r γ) =
      loopStageSucc (sphereSmash E m) q (smashLoop E m r q hq γ) :=
  GenLoop.ext _ _ fun z => by
    change sphereMk E m (q + 1) (castSpace E _
        (E.structMap (m + r) (z 0, γ.1 fun i => headPart (by omega) z i.succ))) _ =
      sphereMk E m (q + 1) (E.structMap q (z 0, castSpace E hq (γ.1 _))) _
    exact congrArg₂ (sphereMk E m (q + 1))
      ((structMap_castSpace E hq (congrArg (· + 1) hq) (z 0) _).symm.trans
        (congrArg (fun w => E.structMap q (z 0, castSpace E hq (γ.1 w)))
          (headPart_succ (right_le hq) z)))
      (tailPart_succ (left_le hq) z)

/-- The representatives of a stage, at any equal index. -/
theorem ι_smashLoop (m r q : ℕ) (hq : m + r = q) :
    TopCat.toSSet.map (TopCat.ofHom (smashLoop E m r q hq)) ≫
        colimit.ι (loopSystem (sphereSmash E m)) q =
      TopCat.toSSet.map (TopCat.ofHom (smashLoop E m r (m + r) rfl)) ≫
        colimit.ι (loopSystem (sphereSmash E m)) (m + r) := by
  subst hq
  rfl

/-- The maps of the stages, as a cocone. -/
def levelCocone (m : ℕ) : Cocone (loopSystem (spectrumShift E m)) where
  pt := infiniteLoop.obj (sphereSmash E m)
  ι := NatTrans.ofSequence
    (fun r => TopCat.toSSet.map (TopCat.ofHom (smashLoop E m r (m + r) rfl)) ≫
      colimit.ι (loopSystem (sphereSmash E m)) (m + r))
    fun r => by
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·)
        (colimit.w (loopSystem (sphereSmash E m)) (homOfLE (m + r).le_succ)))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
      simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
      refine (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
        (TopCat.hom_ext (ContinuousMap.ext fun γ => ?_))).trans (TopCat.toSSet.map_comp _ _))
      exact smashLoop_suspend E m r (m + r) rfl γ

/-- The map of a level. -/
def level (m : ℕ) :
    infiniteLoop.obj (spectrumShift E m) ⟶ infiniteLoop.obj (sphereSmash E m) :=
  colimit.desc (loopSystem (spectrumShift E m)) (levelCocone E m)

/-- The map of a level on representatives, at any equal index. -/
theorem level_ι (m r q : ℕ) (hq : m + r = q) {k : SimplexCategoryᵒᵖ}
    (x : ((loopSystem (spectrumShift E m)).obj r).obj k) :
    (level E m).app k ((colimit.ι (loopSystem (spectrumShift E m)) r).app k x) =
      (colimit.ι (loopSystem (sphereSmash E m)) q).app k
        ((TopCat.toSSet.map (TopCat.ofHom (smashLoop E m r q hq))).app k x) :=
  congrArg (fun g : (loopSystem (spectrumShift E m)).obj r ⟶
      infiniteLoop.obj (sphereSmash E m) => g.app k x)
    ((colimit.ι_desc (levelCocone E m) r).trans (ι_smashLoop E m r q hq).symm)

/-- The comparison keeps the base points. -/
theorem level_base (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    (level E m).app k ((stabilisation.base E m).app k PUnit.unit) =
      (infiniteLoopBase (sphereSmash E m)).app k PUnit.unit := by
  refine (level_ι E m 0 m (Nat.add_zero m) ((baseStage E m 0).app k PUnit.unit)).trans ?_
  rw [← constStage_ι (sphereSmash E m) m]
  refine congrArg ((colimit.ι (loopSystem (sphereSmash E m)) m).app k) ?_
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact GenLoop.ext _ _ fun v =>
    (congrArg (fun x => sphereMk E m m x _) (castSpace_base E _)).trans
      (sphereLevels.sphereMk_base E m m _)

/-! ### The turn -/

/-- The evaluated coordinate and the appended one, turned: at the parameter `0` they have changed
places, one of them reflected; at `1` they are themselves. -/
def turnedPair : C(I × (I × I), I × I) :=
  turnBack.comp ⟨fun p => (σ p.1, p.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩

/-- At time `0` the pair is exchanged, with one coordinate reflected. -/
theorem turnedPair_zero (a t : I) : turnedPair (0, (a, t)) = (t, σ a) := by
  change turnBack (σ 0, (a, t)) = _
  rw [unitInterval.symm_zero, turnBack_one]

/-- At time `1` the pair is unchanged. -/
theorem turnedPair_one (p : I × I) : turnedPair (1, p) = p := by
  change turnBack (σ 1, p) = _
  rw [unitInterval.symm_one, turnBack_zero]

/-- The turned smash of a loop of one stage up with the last coordinates and one more. -/
def turnFun (m r q : ℕ) (hq : m + (r + 1) = q) (p : (I × I) × loopStage (spectrumShift E m) (r + 1))
    (z : Fin q → I) : (sphereSmash E (m + 1)).space q :=
  let P := turnedPair (p.1.2, (z ⟨r, right_lt hq⟩, p.1.1))
  sphereMk E (m + 1) q (castSpace E hq (p.2.1 (Fin.snoc (headPart (head_le hq) z) P.1)))
    (Fin.snoc (tailPart (left_le hq) z) P.2)

/-- The turn sends the edges of the two coordinates to the base point. -/
theorem turnFun_edge (m r q : ℕ) (hq : m + (r + 1) = q)
    (p : (I × I) × loopStage (spectrumShift E m) (r + 1)) (z : Fin q → I)
    (h : OnEdge (z ⟨r, right_lt hq⟩, p.1.1)) :
    turnFun E m r q hq p z = (sphereSmash E (m + 1)).base q := by
  have h' : OnEdge (turnedPair (p.1.2, (z ⟨r, right_lt hq⟩, p.1.1))) :=
    onEdge_turnBack (σ p.1.2) h
  rcases h' with h | h
  · refine (congrArg (fun x => sphereMk E (m + 1) q (castSpace E hq x) _)
      (p.2.2 _ ⟨Fin.last r, by simpa using h⟩)).trans ?_
    exact (congrArg (fun x => sphereMk E (m + 1) q x _) (castSpace_base E hq)).trans
      (sphereLevels.sphereMk_base E _ _ _)
  · exact sphereLevels.sphereMk_boundary E _ _ _ (sphereLevels.snoc_end_mem_boundary _ h)

/-- The turn sends the boundary of the cube to the base point. -/
theorem turnFun_boundary (m r q : ℕ) (hq : m + (r + 1) = q)
    (p : (I × I) × loopStage (spectrumShift E m) (r + 1)) {z : Fin q → I}
    (hz : z ∈ Cube.boundary (Fin q)) :
    turnFun E m r q hq p z = (sphereSmash E (m + 1)).base q := by
  obtain ⟨i, hi⟩ := hz
  rcases lt_trichotomy i.1 r with h | h | h
  · refine (congrArg (fun x => sphereMk E (m + 1) q (castSpace E hq x) _)
      (p.2.2 _ ⟨Fin.castSucc ⟨i, h⟩, by rw [Fin.snoc_castSucc]; exact hi⟩)).trans ?_
    exact (congrArg (fun x => sphereMk E (m + 1) q x _) (castSpace_base E hq)).trans
      (sphereLevels.sphereMk_base E _ _ _)
  · exact turnFun_edge E m r q hq p z
      (Or.inl (by rwa [show (⟨r, _⟩ : Fin q) = i from Fin.ext h.symm]))
  · refine sphereLevels.sphereMk_boundary E _ _ _
      (sphereLevels.snoc_mem_boundary ⟨⟨q - 1 - i, by omega⟩, ?_⟩ _)
    have e : Fin.rev (Fin.castLE (show m ≤ q by omega) ⟨q - 1 - i, by omega⟩) = i :=
      Fin.ext (by simp; omega)
    simp only [tailPart, e, unitInterval.symm_eq_zero, unitInterval.symm_eq_one]
    exact hi.symm

/-- The turn is jointly continuous. -/
theorem continuous_turnFun (m r q : ℕ) (hq : m + (r + 1) = q) :
    Continuous fun x : ((I × I) × loopStage (spectrumShift E m) (r + 1)) × (Fin q → I) =>
      turnFun E m r q hq x.1 x.2 := by
  have hP : Continuous fun x : ((I × I) × loopStage (spectrumShift E m) (r + 1)) × (Fin q → I) =>
      turnedPair (x.1.1.2, (x.2 ⟨r, right_lt hq⟩, x.1.1.1)) :=
    turnedPair.continuous.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
      (((continuous_apply _).comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_fst.comp continuous_fst))))
  refine (sphereLevels.continuous_sphereMk E (m + 1) q).comp (.prodMk ?_ ?_)
  · exact (castSpace E hq).continuous.comp (continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (Continuous.finSnoc ((continuous_headPart (head_le hq)).comp continuous_snd)
          hP.fst)))
  · exact Continuous.finSnoc (A := fun _ => I)
      ((continuous_tailPart (left_le hq)).comp continuous_snd) hP.snd

/-- The turn, as a family of loops over the square of the time and the parameter. -/
def turnLoop (m r q : ℕ) (hq : m + (r + 1) = q) :
    C((I × I) × loopStage (spectrumShift E m) (r + 1), loopStage (sphereSmash E (m + 1)) q) where
  toFun p :=
    ⟨⟨turnFun E m r q hq p,
      (continuous_turnFun E m r q hq).comp (continuous_const.prodMk continuous_id)⟩,
      fun _ hz => turnFun_boundary E m r q hq p hz⟩
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_turnFun E m r q hq)).subtype_mk _

/-- The turn commutes with suspension. -/
theorem turnLoop_suspend (m r q : ℕ) (hq : m + (r + 1) = q) (a : I × I)
    (γ : loopStage (spectrumShift E m) (r + 1)) :
    turnLoop E m (r + 1) (q + 1) (congrArg (· + 1) hq) (a, loopStageSucc _ (r + 1) γ) =
      loopStageSucc (sphereSmash E (m + 1)) q (turnLoop E m r q hq (a, γ)) :=
  GenLoop.ext _ _ fun z => by
    change sphereMk E (m + 1) (q + 1) (castSpace E _ (E.structMap (m + (r + 1))
        (Fin.snoc (α := fun _ => I) (headPart _ z) _ 0,
          γ.1 fun i => Fin.snoc (α := fun _ => I) (headPart _ z) _ i.succ))) _ =
      sphereMk E (m + 1) (q + 1) (E.structMap q (z 0, castSpace E hq (γ.1 _))) _
    refine congrArg₂ (sphereMk E (m + 1) (q + 1))
      ((structMap_castSpace E hq (congrArg (· + 1) hq) _ _).symm.trans
        (congrArg (fun w => E.structMap q w) (Prod.ext ?_
          (congrArg (fun w => castSpace E hq (γ.1 w)) (funext fun i => ?_)))))
      (congrArg₂ (fun (v : Fin m → I) w => Fin.snoc (α := fun _ => I) v w)
        (tailPart_succ (left_le hq) z) rfl)
    · exact (Fin.snoc_castSucc (α := fun _ => I)
        (turnedPair (a.2, (z ⟨r + 1, Nat.succ_lt_succ (right_lt hq)⟩, a.1))).1
        (headPart (Nat.succ_le_succ (head_le hq)) z) (0 : Fin (r + 1))).trans rfl
    · cases i using Fin.lastCases with
      | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]; rfl
      | cast j => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

/-- At the parameter `0` the evaluated loop is smashed. -/
theorem turnLoop_zero (m r q : ℕ) (hq : m + (r + 1) = q) (t : I)
    (γ : loopStage (spectrumShift E m) (r + 1)) :
    turnLoop E m r q hq ((t, 0), γ) =
      smashLoop E (m + 1) r q (by omega) (evalLast E m r (t, γ)) :=
  GenLoop.ext _ _ fun z => by
    change sphereMk E (m + 1) q _ _ = sphereMk E (m + 1) q (castSpace E _ (castSpace E _ _)) _
    rw [turnedPair_zero]
    congr 1
    · have hc : ∀ {a b c : ℕ} (h : a = b) (h' : b = c) (x : E.space a),
          castSpace E h' (castSpace E h x) = castSpace E (h.trans h') x := by
        rintro a _ _ rfl rfl x
        rfl
      exact (hc _ _ _).symm
    · funext i
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, tailPart]
        exact congrArg (fun j => σ (z j)) (Fin.ext (by simp; omega))
      | cast j =>
        simp only [Fin.snoc_castSucc, tailPart]
        exact congrArg (fun j => σ (z j)) (Fin.ext (by simp))

/-- At the parameter `1` the smashed loop has the time appended. -/
theorem turnLoop_one (m r q : ℕ) (hq : m + (r + 1) = q) (t : I)
    (γ : loopStage (spectrumShift E m) (r + 1)) :
    turnLoop E m r q hq ((t, 1), γ) =
      sphereLevels.appendLoop E m q (t, smashLoop E m (r + 1) q hq γ) :=
  GenLoop.ext _ _ fun z => by
    change sphereMk E (m + 1) q _ _ =
      sphereMk E (m + 1) q (castSpace E hq (γ.1 _)) (Fin.snoc (tailPart _ z) t)
    rw [turnedPair_one]
    refine congrArg (fun w => sphereMk E (m + 1) q (castSpace E hq (γ.1 w)) _) (funext fun i => ?_)
    cases i using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ => I) _ _
    | cast j => simp [headPart]

/-- The turns of a stage, one stage up, in the next level. -/
def turnRung (m r : ℕ) :
    (loopSystem (spectrumShift E m)).obj r ⊗ (Δ[1] ⊗ Δ[1]) ⟶
      infiniteLoop.obj (sphereSmash E (m + 1)) :=
  ((loopSystem (spectrumShift E m)).map (homOfLE r.le_succ) ▷ (Δ[1] ⊗ Δ[1])) ≫
    timeMap₂ (turnLoop E m r (m + (r + 1)) rfl) ≫
      colimit.ι (loopSystem (sphereSmash E (m + 1))) (m + (r + 1))

/-- The turns are compatible with the steps of the loop system. -/
theorem turnRung_succ (m r : ℕ) :
    ((loopSystem (spectrumShift E m)).map (homOfLE r.le_succ) ▷ (Δ[1] ⊗ Δ[1])) ≫
        turnRung E m (r + 1) = turnRung E m r := by
  have hw : timeMap₂ (turnLoop E m r (m + (r + 1)) rfl) ≫
      (loopSystem (sphereSmash E (m + 1))).map (homOfLE (m + (r + 1)).le_succ) =
        ((loopSystem (spectrumShift E m)).map (homOfLE (r + 1).le_succ) ▷ (Δ[1] ⊗ Δ[1])) ≫
          timeMap₂ (turnLoop E m (r + 1) (m + (r + 1) + 1) rfl) := by
    simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
    ext k p
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    exact (turnLoop_suspend E m r (m + (r + 1)) rfl _ _).symm
  simp only [turnRung]
  refine congrArg (_ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (colimit.w (loopSystem (sphereSmash E (m + 1))) _))))

/-- The homotopy of the two composites with the structure maps. -/
def homotopy (m : ℕ) :
    ((infiniteLoop.obj (spectrumShift E m) ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] ⟶
      infiniteLoop.obj (sphereSmash E (m + 1)) :=
  lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫
    stageDesc (spectrumShift E m) (turnRung E m) (turnRung_succ E m)

/-- The homotopy on representatives. -/
theorem homotopy_ι (m r : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : ((loopSystem (spectrumShift E m)).obj r).obj k) (κ : (Δ[0] : SSet.{0}).obj k)
    (e h : (Δ[1] : SSet.{0}).obj k) :
    (homotopy E m).app k ((((colimit.ι (loopSystem (spectrumShift E m)) r).app k x, κ), e), h) =
      (turnRung E m r).app k (x, (e, h)) :=
  stageDesc_apply (spectrumShift E m) (turnRung E m) (turnRung_succ E m) r x (e, h)

/-- The weight of an end is the end. -/
theorem intervalWeight_intervalEnd (i : Fin 2) (k : SimplexCategoryᵒᵖ)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    intervalWeight (intervalEnd i k) z = if i = 0 then 0 else 1 := by
  have hne : ∀ a, SSet.stdSimplex.asOrderHom (intervalEnd.{0} i k) a = i := fun _ => rfl
  have h0 : (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom (intervalEnd.{0} i k)) z) i.rev =
      0 :=
    Realization.map_apply_eq_zero (SSet.stdSimplex.asOrderHom (intervalEnd i k)) z fun a ha =>
      absurd ((hne a).symm.trans ha) (by clear * -; revert i; decide)
  have hsum := _root_.stdSimplex.sum_eq_one
    (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom (intervalEnd.{0} i k)) z)
  rw [Fin.sum_univ_two] at hsum
  refine Subtype.ext ?_
  change (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom (intervalEnd.{0} i k)) z) 1 = _
  fin_cases i
  · exact h0
  · change (_root_.stdSimplex.map _ z) 0 = 0 at h0
    rw [h0, zero_add] at hsum
    exact hsum

/-- A representative evaluated one stage up, in the next level. -/
theorem structureMap_ι_apply (m r : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : ((loopSystem (spectrumShift E m)).obj r).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    ((stabilisation.spectrum E).σ m).app k
        ((colimit.ι (loopSystem (spectrumShift E m)) r).app k x, e) =
      (colimit.ι (loopSystem (spectrumShift E (m + 1 : ℕ))) r).app k
        ((evalSimplices E m r).app k
          (((loopSystem (spectrumShift E m)).map (homOfLE r.le_succ)).app k x, e)) :=
  structureFun_ι m r k x e

/-- The comparison on a representative, one stage further. -/
theorem level_succ (m r : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : ((loopSystem (spectrumShift E m)).obj r).obj k) :
    (level E m).app k ((colimit.ι (loopSystem (spectrumShift E m)) r).app k x) =
      (colimit.ι (loopSystem (sphereSmash E m)) (m + (r + 1))).app k
        ((TopCat.toSSet.map (TopCat.ofHom (smashLoop E m (r + 1) (m + (r + 1)) rfl))).app k
          (((loopSystem (spectrumShift E m)).map (homOfLE r.le_succ)).app k x)) :=
  (congrArg ((level E m).app k) (congrArg (fun g : (loopSystem (spectrumShift E m)).obj r ⟶
      infiniteLoop.obj (spectrumShift E m) => g.app k x)
    (colimit.w (loopSystem (spectrumShift E m)) (homOfLE r.le_succ))).symm).trans
      (level_ι E m (r + 1) (m + (r + 1)) rfl _)

end interchange

open interchange in
/-- The coherent map from the stabilisation to the infinite loop spaces of the smash products
with spheres. -/
def interchange (E : SequentialSpectrum.{0}) :
    CoherentSpectrumMap (stabilisation.obj E) (sphereLevels.obj E) (Δ[0] : SSet.{0}) :=
  CoherentSpectrumMap.ofApply (E := stabilisation.spectrum E) (F := sphereLevels.spectrum E)
    (fun m => fst _ _ ≫ level E m) (homotopy E) (fun m k _ => level_base E m k)
    (fun m k y κ e => by
      obtain ⟨r, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      refine (homotopy_ι E m r x κ e _).trans (Eq.trans ?_ ((congrArg ((level E (m + 1)).app k)
        (structureMap_ι_apply E m r x e)).trans
          (level_ι E (m + 1) r (m + (r + 1)) (by omega) _)).symm)
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E (m + 1))) (m + (r + 1))).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact (congrArg (fun s => turnLoop E m r (m + (r + 1)) rfl ((intervalWeight e z, s), _))
        (intervalWeight_intervalEnd 0 k z)).trans (turnLoop_zero E m r _ rfl _ _))
    (fun m k y κ e => by
      obtain ⟨r, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      refine (homotopy_ι E m r x κ e _).trans (Eq.trans ?_
        ((congrArg (fun w => (sphereLevels.structureMap E m).app k (w, e))
          (level_succ E m r x)).trans (sphereLevels.structureMap_ι E m _ _ e)).symm)
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E (m + 1))) (m + (r + 1))).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact (congrArg (fun s => turnLoop E m r (m + (r + 1)) rfl ((intervalWeight e z, s), _))
        (intervalWeight_intervalEnd 1 k z)).trans (turnLoop_one E m r _ rfl _ _))
    (fun m k κ e h => by
      refine (homotopy_ι E m 0 ((baseStage E m 0).app k PUnit.unit) κ e h).trans ?_
      rw [show CoherentSpectrumMap.baseAt (sphereLevels.spectrum E) (m + 1) k =
        (infiniteLoopBase (sphereSmash E (m + 1))).app k PUnit.unit from rfl,
        ← constStage_ι (sphereSmash E (m + 1)) (m + (0 + 1))]
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E (m + 1))) (m + (0 + 1))).app k) ?_
      simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      refine (congrArg (fun γ => turnLoop E m 0 (m + (0 + 1)) rfl
        ((intervalWeight e z, intervalWeight h z), γ))
          ((spectrumShift E m).suspendLoop_const 0 0)).trans (GenLoop.ext _ _ fun v => ?_)
      exact (congrArg (fun w => sphereMk E (m + 1) _ w _) (castSpace_base E _)).trans
        (sphereLevels.sphereMk_base E _ _ _))
    fun m k y κ e h he => by
      obtain ⟨r, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      refine (homotopy_ι E m r x κ e h).trans ?_
      rw [show CoherentSpectrumMap.baseAt (sphereLevels.spectrum E) (m + 1) k =
        (infiniteLoopBase (sphereSmash E (m + 1))).app k PUnit.unit from rfl,
        ← constStage_ι (sphereSmash E (m + 1)) (m + (r + 1))]
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E (m + 1))) (m + (r + 1))).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact GenLoop.ext _ _ fun v => turnFun_edge E m r _ rfl _ v
        (Or.inr (intervalWeight_boundary e he z))

open interchange in
/-- The coherent map is natural in the spectrum. -/
theorem interchange_natural {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    CoherentSpectrumMap.source (stabilisation.map f) (interchange E') =
      (interchange E).postcomp (sphereLevels.map f) := by
  have hc : ∀ {a b : ℕ} (h : a = b) (w : E.space a),
      SequentialSpectrum.Hom.app f b (castSpace E h w) =
        castSpace E' h (SequentialSpectrum.Hom.app f a w) := by
    rintro a _ rfl w
    rfl
  refine CoherentSpectrumMap.ext (funext fun m => ?_) (funext fun m => ?_)
  · ext k ⟨y, κ⟩
    obtain ⟨r, x, rfl⟩ := exists_eq_ι_infiniteLoop y
    refine ((congrArg ((level E' m).app k) (infiniteLoop_map_ι (spectrumShiftMap f m) x)).trans
      (level_ι E' m r (m + r) rfl _)).trans ?_
    refine Eq.trans ?_ ((congrArg ((infiniteLoop.map (sphereSmashMap f m)).app k)
      (level_ι E m r (m + r) rfl x)).trans (infiniteLoop_map_ι _ _)).symm
    refine congrArg ((colimit.ι (loopSystem (sphereSmash E' m)) (m + r)).app k) ?_
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    exact GenLoop.ext _ _ fun v =>
      congrArg (fun w => sphereMk E' m (m + r) w _) (hc rfl _).symm
  · ext k ⟨⟨⟨y, κ⟩, e⟩, h⟩
    obtain ⟨r, x, rfl⟩ := exists_eq_ι_infiniteLoop y
    refine ((congrArg (fun w => (homotopy E' m).app k (((w, κ), e), h))
      (infiniteLoop_map_ι (spectrumShiftMap f m) x)).trans (homotopy_ι E' m r _ κ e h)).trans ?_
    refine Eq.trans ?_ ((congrArg ((infiniteLoop.map (sphereSmashMap f (m + 1))).app k)
      (homotopy_ι E m r x κ e h)).trans (infiniteLoop_map_ι _ _)).symm
    refine congrArg ((colimit.ι (loopSystem (sphereSmash E' (m + 1))) (m + (r + 1))).app k) ?_
    simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    refine GenLoop.ext _ _ fun v => ?_
    exact congrArg (fun w => sphereMk E' (m + 1) (m + (r + 1)) w _)
      (((congrArg (castSpace E' _) (f.app_structMap _ _ _)).symm).trans (hc rfl _).symm)

end CobordismProgram
