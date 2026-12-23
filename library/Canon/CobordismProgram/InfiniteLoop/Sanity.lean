import Canon.CobordismProgram.InfiniteLoop
import Canon.Lemmas.CobordismProgram.SphereGamma.SegalWedge
import Canon.Lemmas.CobordismProgram.SphereGamma.WedgeLoops
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.StableHomotopy.Basic
import Canon.Lemmas.StableHomotopy.NegativeStems
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Topology.Order

/-!
# Tests of the infinite loop space, the shift and the Γ-space of a spectrum

* Every simplex of `Ω^∞ E` comes from a loop space, and suspending does not change it.
* A spectrum with trivial structure maps has a point as infinite loop space, whatever its spaces.
* The components of `Ω^∞ E` are the stable group `π_0 E`, so the loops in `E_q` are `q`-fold,
  neither more nor fewer.
* The infinite loop space of the sphere spectrum has more than one component, that of each positive
  shift of it only one.
* The spectrum `pulse`, whose structure maps send a marked point to a marked point inside the
  interval, has at least two points in its infinite loop space.
* The shift moves the index up and the homotopy groups up in degree, a negative one moves both
  down, adds points below the index `0` and is undone by the positive one; the Γ-space is a point at
  `⟨0⟩` and `Ω^∞ E` at `⟨1⟩`, and a map of pointed sets carries the copy of `Ω^∞ E` with the
  label `j` to the copy with the image of `j`, so that each Segal map keeps one copy and forgets
  the others, and the Segal maps lose nothing.
* In the Γ-space of `pulse` the copies of a marked point with different labels are different.
* The Γ-space is special: each Segal map is a weak homotopy equivalence to the product of the
  copies of `Ω^∞ E`, for every spectrum `E`.
* The infinite loop space of a spectrum of contractible spaces is connected.
* The infinite loop space is a Kan complex.
-/

namespace CobordismProgram

namespace InfiniteLoopSanity

open CategoryTheory Limits HigherCat Opposite
open scoped unitInterval Topology Simplicial

/-- Every simplex of the infinite loop space is a simplex of one of the loop spaces. -/
theorem exists_stage (E : SequentialSpectrum.{0}) (k : SimplexCategoryᵒᵖ)
    (z : (infiniteLoop.obj E).obj k) :
    ∃ (q : ℕ) (x : ((loopSystem E).obj q).obj k), (colimit.ι (loopSystem E) q).app k x = z :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (loopSystem E))) z

/-- A simplex and its suspension give the same simplex of the infinite loop space. -/
theorem stage_succ (E : SequentialSpectrum.{0}) (q : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((loopSystem E).obj q).obj k) :
    (colimit.ι (loopSystem E) (q + 1)).app k ((TopCat.toSSet.map (loopStageSucc E q)).app k x) =
      (colimit.ι (loopSystem E) q).app k x := by
  have h := colimit.w (loopSystem E) (homOfLE (Nat.le_succ q))
  rw [show (loopSystem E).map (homOfLE (Nat.le_succ q)) = TopCat.toSSet.map (loopStageSucc E q)
    from Functor.ofSequence_map_homOfLE_succ _ q] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h k) x

/-- The simplex at the constant loop. -/
noncomputable def constSimplex (E : SequentialSpectrum.{0}) (q : ℕ) (k : SimplexCategoryᵒᵖ) :
    ((loopSystem E).obj q).obj k :=
  (TopCat.toSSetObjEquiv (loopStage E q) k).symm
    (ContinuousMap.const _ (GenLoop.const (N := Fin q) (x := E.base q)))

/-- If the structure maps are constant then the infinite loop space is a point, so neither a
single loop space nor their disjoint union will do. -/
theorem subsingleton_of_structMap_eq_base (E : SequentialSpectrum.{0})
    (h : ∀ n t x, E.structMap n (t, x) = E.base (n + 1)) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((infiniteLoop.obj E).obj k) := by
  have hs : ∀ (q : ℕ) (x : ((loopSystem E).obj q).obj k),
      (TopCat.toSSet.map (loopStageSucc E q)).app k x = constSimplex E (q + 1) k := by
    intro q x
    apply (TopCat.toSSetObjEquiv (loopStage E (q + 1)) k).injective
    refine ContinuousMap.ext fun u => Subtype.ext (ContinuousMap.ext fun y => ?_)
    exact h q _ _
  have step : ∀ (q : ℕ) (x y : ((loopSystem E).obj q).obj k),
      (colimit.ι (loopSystem E) q).app k x = (colimit.ι (loopSystem E) q).app k y := fun q x y =>
    (stage_succ E q k x).symm.trans
      ((congrArg _ ((hs q x).trans (hs q y).symm)).trans (stage_succ E q k y))
  have hall : ∀ (q : ℕ) (x : ((loopSystem E).obj q).obj k),
      (colimit.ι (loopSystem E) q).app k x =
        (colimit.ι (loopSystem E) 0).app k (constSimplex E 0 k) := by
    intro q
    induction q with
    | zero => exact fun x => step 0 x _
    | succ q ih =>
      exact fun x => (step (q + 1) x _).trans
        ((stage_succ E q k (constSimplex E q k)).trans (ih _))
  refine ⟨fun a b => ?_⟩
  obtain ⟨q, x, rfl⟩ := exists_stage E k a
  obtain ⟨r, y, rfl⟩ := exists_stage E k b
  rw [hall q x, hall r y]

section Components

/-! ### The components of the infinite loop space -/

variable {E : SequentialSpectrum.{0}} {q : ℕ}

/-- A based loop is a vertex of the singular set of the loop space. -/
noncomputable def loopVertex (γ : loopStage E q) : ((loopSystem E).obj q) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm γ

/-- Two loops lie in one component of the singular set exactly if they are homotopic relative to
the boundary of the cube. -/
theorem loopVertex_component_iff (γ δ : loopStage E q) :
    SSet.π₀.mk (loopVertex γ) = SSet.π₀.mk (loopVertex δ) ↔ GenLoop.Homotopic γ δ := by
  have h : SSet.π₀.mk (loopVertex γ) = SSet.π₀.mk (loopVertex δ) ↔ Joined γ δ :=
    ((TopCat.zerothHomotopyEquiv (X := loopStage E q)).injective.eq_iff (a := .mk γ)
      (b := .mk δ)).trans Quotient.eq
  refine h.trans ⟨fun ⟨p⟩ => ⟨{
      toFun := fun sy => (p sy.1).1 sy.2
      continuous_toFun := continuous_eval.comp
        ((continuous_subtype_val.comp (p.continuous.comp continuous_fst)).prodMk continuous_snd)
      map_zero_left := fun y => congrArg (fun w => w.1 y) p.source
      map_one_left := fun y => congrArg (fun w => w.1 y) p.target
      prop' := fun s y hy => ((p s).2 y hy).trans (γ.2 y hy).symm }⟩, fun ⟨H⟩ => ⟨{
      toFun := fun s => ⟨H.toHomotopy.curry s, fun y hy => (H.eq_fst s hy).trans (γ.2 y hy)⟩
      continuous_toFun := Continuous.subtype_mk H.toHomotopy.curry.continuous _
      source' := Subtype.ext (ContinuousMap.ext fun y => H.apply_zero y)
      target' := Subtype.ext (ContinuousMap.ext fun y => H.apply_one y) }⟩⟩

/-- Restriction along `i ≤ j` of a simplex of the sequence of loop spaces composes. -/
theorem push_push {k : SimplexCategoryᵒᵖ} {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (x : ((loopSystem E).obj i).obj k) :
    ((loopSystem E).map (homOfLE hjl)).app k (((loopSystem E).map (homOfLE hij)).app k x) =
      ((loopSystem E).map (homOfLE (hij.trans hjl))).app k x := by
  rw [← homOfLE_comp hij hjl, Functor.map_comp]
  rfl

/-- A simplex and its image at a later stage give the same simplex of the colimit. -/
theorem ι_push {k : SimplexCategoryᵒᵖ} {i j : ℕ} (h : i ≤ j)
    (x : ((loopSystem E).obj i).obj k) :
    (colimit.ι (loopSystem E) j).app k (((loopSystem E).map (homOfLE h)).app k x) =
      (colimit.ι (loopSystem E) i).app k x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w (loopSystem E) (homOfLE h)) k) x

/-- Representatives of one simplex of the colimit agree at a later stage. -/
theorem exists_push_eq {k : SimplexCategoryᵒᵖ} {i j : ℕ} {x : ((loopSystem E).obj i).obj k}
    {y : ((loopSystem E).obj j).obj k}
    (h : (colimit.ι (loopSystem E) i).app k x = (colimit.ι (loopSystem E) j).app k y) :
    ∃ (l : ℕ) (hi : i ≤ l) (hj : j ≤ l), ((loopSystem E).map (homOfLE hi)).app k x =
      ((loopSystem E).map (homOfLE hj)).app k y := by
  obtain ⟨l, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (loopSystem E)))).1 h
  exact ⟨l, leOfHom f, leOfHom g, e⟩

/-- The component of a vertex of a loop space, at a later stage. -/
noncomputable def laterComponent {i l : ℕ} (h : i ≤ l) (x : ((loopSystem E).obj i) _⦋0⦌) :
    ((loopSystem E).obj l).π₀ :=
  SSet.π₀.mk (((loopSystem E).map (homOfLE h)).app _ x)

/-- Equal components at a stage stay equal later. -/
theorem laterComponent_congr {i j l m : ℕ} {x : ((loopSystem E).obj i) _⦋0⦌}
    {y : ((loopSystem E).obj j) _⦋0⦌} {hi : i ≤ l} {hj : j ≤ l}
    (e : laterComponent hi x = laterComponent hj y) (h : l ≤ m) :
    laterComponent (hi.trans h) x = laterComponent (hj.trans h) y := by
  have e' := congrArg (SSet.mapπ₀ ((loopSystem E).map (homOfLE h))) e
  simp only [laterComponent, SSet.mapπ₀_mk, push_push] at e' ⊢
  exact e'

/-- Vertices in one component of the colimit lie in one component of a stage. -/
theorem exists_laterComponent_eq {i j : ℕ} {x : ((loopSystem E).obj i) _⦋0⦌}
    {y : ((loopSystem E).obj j) _⦋0⦌}
    (h : SSet.π₀.mk (X := colimit (loopSystem E)) ((colimit.ι (loopSystem E) i).app _ x) =
      SSet.π₀.mk ((colimit.ι (loopSystem E) j).app _ y)) :
    ∃ (l : ℕ) (hi : i ≤ l) (hj : j ≤ l), laterComponent hi x = laterComponent hj y := by
  have of_eq : ∀ {i j : ℕ} (x : ((loopSystem E).obj i) _⦋0⦌) (y : ((loopSystem E).obj j) _⦋0⦌),
      (colimit.ι (loopSystem E) i).app _ x = (colimit.ι (loopSystem E) j).app _ y →
      ∃ (l : ℕ) (hi : i ≤ l) (hj : j ≤ l), laterComponent hi x = laterComponent hj y := by
    intro i j x y e
    obtain ⟨l, hi, hj, e⟩ := exists_push_eq e
    exact ⟨l, hi, hj, congrArg SSet.π₀.mk e⟩
  have step : ∀ {i j r : ℕ} {x : ((loopSystem E).obj i) _⦋0⦌} {y : ((loopSystem E).obj j) _⦋0⦌}
      {z : ((loopSystem E).obj r) _⦋0⦌},
      (∃ (l : ℕ) (hi : i ≤ l) (hj : j ≤ l), laterComponent hi x = laterComponent hj y) →
      (∃ (l : ℕ) (hj : j ≤ l) (hr : r ≤ l), laterComponent hj y = laterComponent hr z) →
      ∃ (l : ℕ) (hi : i ≤ l) (hr : r ≤ l), laterComponent hi x = laterComponent hr z := by
    rintro i j r x y z ⟨l, _, _, e⟩ ⟨m, _, _, e'⟩
    exact ⟨max l m, _, _, (laterComponent_congr e (le_max_left l m)).trans
      (laterComponent_congr e' (le_max_right l m))⟩
  rw [SSet.π₀.mk_eq_mk_iff] at h
  generalize hx : (colimit.ι (loopSystem E) i).app _ x = a at h
  generalize hy : (colimit.ι (loopSystem E) j).app _ y = b at h
  induction h generalizing i j x y with
  | rel a b e =>
    obtain ⟨e⟩ := e
    obtain ⟨t, z, hz⟩ := exists_stage E _ e.edge
    have h₁ : (colimit.ι (loopSystem E) t).app _ (((loopSystem E).obj t).δ 1 z) = a :=
      ((NatTrans.naturality_apply (colimit.ι (loopSystem E) t) _ z).trans
        (congrArg _ hz)).trans e.src_eq
    have h₀ : (colimit.ι (loopSystem E) t).app _ (((loopSystem E).obj t).δ 0 z) = b :=
      ((NatTrans.naturality_apply (colimit.ι (loopSystem E) t) _ z).trans
        (congrArg _ hz)).trans e.tgt_eq
    refine step (of_eq x _ (hx.trans h₁.symm)) (step ⟨t, le_rfl, le_rfl, ?_⟩
      (of_eq _ y (h₀.trans hy.symm)))
    exact congrArg (SSet.mapπ₀ ((loopSystem E).map (homOfLE le_rfl)))
      (SSet.π₀.sound (SSet.Edge.mk' z))
  | refl a => exact of_eq x y (hx.trans hy.symm)
  | symm a b _ ih =>
    obtain ⟨l, hj, hi, e⟩ := ih hy hx
    exact ⟨l, hi, hj, e.symm⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨t, z, hz⟩ := exists_stage E _ b
    exact step (ih hx hz) (ih' hz hy)

/-- The component of the infinite loop space of an element of `π_{2+j} (E_{2+j})`. -/
noncomputable def stageComponent (E : SequentialSpectrum.{0}) (j : ℕ) :
    E.Stage 0 2 j → ((loopSystem E).obj (2 + j)).π₀ :=
  Quotient.lift (fun γ => SSet.π₀.mk (loopVertex γ))
    fun γ δ h => (loopVertex_component_iff γ δ).2 h

theorem stageComponent_injective (j : ℕ) : Function.Injective (stageComponent E j) := by
  refine Quotient.ind₂ fun γ δ h => Quotient.sound ?_
  exact (loopVertex_component_iff γ δ).1 h

/-- Suspending an element of a homotopy group suspends its component. -/
theorem stageComponent_bonding {i j : ℕ} (h : i ≤ j) (x : E.Stage 0 2 i) :
    stageComponent E j (E.bonding 0 2 i j h x) =
      SSet.mapπ₀ ((loopSystem E).map (homOfLE (Nat.add_le_add_left h 2)))
        (stageComponent E i x) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hs : (loopSystem E).map (homOfLE (Nat.le_succ (2 + j))) =
        TopCat.toSSet.map (loopStageSucc E (2 + j)) := Functor.ofSequence_map_homOfLE_succ _ _
    rw [E.bonding_succ 0 2 h, ← homOfLE_comp (Nat.add_le_add_left h 2) (Nat.le_succ (2 + j)),
      Functor.map_comp, SSet.mapπ₀_comp_apply, ← ih, hs]
    generalize E.bonding 0 2 i j h x = w
    induction w using Quotient.inductionOn with
    | _ γ => rfl

/-- **The components of the infinite loop space are the zeroth stable homotopy group.** -/
theorem nonempty_π₀_infiniteLoop_equiv_homotopyGroup_zero (E : SequentialSpectrum.{0}) :
    Nonempty ((infiniteLoop.obj E).π₀ ≃ E.homotopyGroup 0) := by
  let G : DirectLimit (E.Stage 0 2) (E.bonding 0 2) → (infiniteLoop.obj E).π₀ :=
    DirectLimit.lift _ (fun j x => SSet.mapπ₀ (colimit.ι (loopSystem E) (2 + j))
      (stageComponent E j x)) fun i j h x => by
        rw [stageComponent_bonding]
        exact (congrArg (fun f => SSet.mapπ₀ f (stageComponent E i x))
          (colimit.w (loopSystem E) _)).symm.trans (SSet.mapπ₀_comp_apply _ _ _)
  refine ⟨(Equiv.ofBijective G ⟨?_, fun a => ?_⟩).symm⟩
  · refine DirectLimit.induction₂ _ fun j x y e => ?_
    induction x, y using Quotient.inductionOn₂ with
    | _ γ δ =>
    obtain ⟨l, hi, _, e'⟩ := exists_laterComponent_eq (x := loopVertex γ) (y := loopVertex δ) e
    have hj : j ≤ l := by omega
    refine (DirectLimit.mk_apply (f := E.bonding 0 2) j l _ hj).symm.trans
      (Eq.trans (congrArg (fun w => (⟦⟨l, w⟩⟧ : DirectLimit (E.Stage 0 2) (E.bonding 0 2)))
        (stageComponent_injective l ?_)) (DirectLimit.mk_apply (f := E.bonding 0 2) j l _ hj))
    exact (stageComponent_bonding hj ⟦γ⟧).trans
      ((laterComponent_congr e' (Nat.le_add_left l 2)).trans (stageComponent_bonding hj ⟦δ⟧).symm)
  · induction a with
    | _ v =>
    obtain ⟨r, z, rfl⟩ := exists_stage E _ v
    refine ⟨⟦⟨r, ⟦TopCat.toSSetObj₀Equiv
      (((loopSystem E).map (homOfLE (Nat.le_add_left r 2))).app _ z)⟧⟩⟧, ?_⟩
    exact congrArg SSet.π₀.mk ((congrArg _ (Equiv.symm_apply_apply _ _)).trans (ι_push _ z))

end Components

/-- **The infinite loop space of the sphere spectrum.** The colimit of the spaces `Ω^q S^q` is not
connected: its components form the group `π_0` of the sphere spectrum, which is not trivial. -/
theorem nontrivial_π₀_infiniteLoop_sphereSpectrum :
    Nontrivial (infiniteLoop.obj SequentialSpectrum.sphereSpectrum.{0}).π₀ :=
  (nonempty_π₀_infiniteLoop_equiv_homotopyGroup_zero _).some.nontrivial

/-- For `k ≥ 1` the colimit of the spaces `Ω^q S^{k+q}` is connected. -/
theorem subsingleton_π₀_infiniteLoop_shift_sphereSpectrum {k : ℕ} (hk : 0 < k) :
    Subsingleton (infiniteLoop.obj (spectrumShift SequentialSpectrum.sphereSpectrum.{0} k)).π₀ := by
  refine (nonempty_π₀_infiniteLoop_equiv_homotopyGroup_zero _).some.subsingleton_congr.2 ?_
  have key : ∀ z, z = (1 : (spectrumShift SequentialSpectrum.sphereSpectrum.{0} k).homotopyGroup 0) :=
    fun z => by
      obtain ⟨j, x, rfl⟩ := SequentialSpectrum.homotopyGroupOf_surjective _ 0 z
      have h := SequentialSpectrum.subsingleton_homotopyGroup_sphereSpectrum_space.{0}
        (i := 2 + j) (k := k + (2 + j)) (by omega) (by omega)
      exact (congrArg _ (h.elim x 1)).trans (map_one _)
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The spectrum with the spaces `Fin (n + 2)` and trivial structure maps. -/
def levels : SequentialSpectrum.{0} where
  space n := Fin (n + 2)
  base _ := 0
  structMap _ := ContinuousMap.const _ 0
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- Its zeroth space has two points, but its infinite loop space only one in each degree. -/
theorem subsingleton_levels (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((infiniteLoop.obj levels).obj k) :=
  subsingleton_of_structMap_eq_base levels (fun _ _ _ => rfl) k

/-- The shift moves the index up. -/
theorem card_space_spectrumShift_levels (k q : ℕ) :
    Nat.card ((spectrumShift levels k).space q) = k + q + 2 :=
  Nat.card_fin (k + q + 2)

/-- The spaces of a negative shift below the index `0` are points. -/
theorem subsingleton_space_spectrumShift_neg (E : SequentialSpectrum.{0}) :
    ∀ (j q : ℕ), q < j → Subsingleton ((spectrumShift E (-(j : ℤ))).space q) := by
  intro j q h
  cases j with
  | zero => omega
  | succ j =>
    change Subsingleton ((desuspend^[j + 1] E).space q)
    induction j generalizing q with
    | zero =>
      obtain rfl : q = 0 := by omega
      exact inferInstanceAs (Subsingleton Unit)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      cases q with
      | zero => exact inferInstanceAs (Subsingleton Unit)
      | succ q => exact ih q (by omega)

/-- The spaces of a negative shift from the index `j` on are those of the spectrum, moved down. -/
theorem space_spectrumShift_neg (E : SequentialSpectrum.{0}) :
    ∀ j q : ℕ, (spectrumShift E (-(j : ℤ))).space (q + j) = E.space q := by
  intro j q
  cases j with
  | zero => exact congrArg E.space (Nat.zero_add q)
  | succ j =>
    change (desuspend^[j + 1] E).space (q + (j + 1)) = E.space q
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih

/-- The shift by `-2` of a spectrum with `q + 2` points in the index `q` has the sizes
`1, 1, 2, 3, …`: two points are added below and none of the spaces is lost. -/
theorem card_space_spectrumShift_levels_neg :
    Nat.card ((spectrumShift levels (-2)).space 0) = 1 ∧
      Nat.card ((spectrumShift levels (-2)).space 1) = 1 ∧
        ∀ q : ℕ, Nat.card ((spectrumShift levels (-2)).space (q + 2)) = q + 2 := by
  refine ⟨?_, ?_, fun q => Nat.card_fin (q + 2)⟩ <;>
    exact (Nat.card_congr (Equiv.refl Unit)).trans Nat.card_unique

/-- Transport of the spaces of a spectrum along an equality of indices. -/
def castLevel (E : SequentialSpectrum.{0}) {a b : ℕ} (h : a = b) : C(E.space a, E.space b) :=
  h ▸ ContinuousMap.id _

/-- Shifting a desuspension by one more is shifting the spectrum. -/
def shiftDesuspendIso (E : SequentialSpectrum.{0}) (j : ℕ) :
    spectrumShift (desuspend E) ((j + 1 : ℕ) : ℤ) ≅ spectrumShift E (j : ℤ) where
  hom :=
    { app := fun q => castLevel (desuspend E) (Nat.succ_add j q)
      app_base := fun q => by
        have key : ∀ {a b : ℕ} (h : a = b),
            castLevel (desuspend E) h ((desuspend E).base a) = (desuspend E).base b := by
          rintro a _ rfl; rfl
        exact key (Nat.succ_add j q)
      app_structMap := fun q t x => by
        have key : ∀ {a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (x : (desuspend E).space a),
            castLevel (desuspend E) h' ((desuspend E).structMap a (t, x)) =
              (desuspend E).structMap b (t, castLevel (desuspend E) h x) := by
          rintro a _ rfl _ x; rfl
        exact key (Nat.succ_add j q) _ x }
  inv :=
    { app := fun q => castLevel (desuspend E) (Nat.succ_add j q).symm
      app_base := fun q => by
        have key : ∀ {a b : ℕ} (h : a = b),
            castLevel (desuspend E) h ((desuspend E).base a) = (desuspend E).base b := by
          rintro a _ rfl; rfl
        exact key (Nat.succ_add j q).symm
      app_structMap := fun q t x => by
        have key : ∀ {a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (x : (desuspend E).space a),
            castLevel (desuspend E) h' ((desuspend E).structMap a (t, x)) =
              (desuspend E).structMap b (t, castLevel (desuspend E) h x) := by
          rintro a _ rfl _ x; rfl
        exact key (Nat.succ_add j q).symm _ x }
  hom_inv_id := SequentialSpectrum.hom_ext fun q x => by
    have key : ∀ {a b : ℕ} (h : a = b) (x : (desuspend E).space a),
        castLevel (desuspend E) h.symm (castLevel (desuspend E) h x) = x := by
      rintro a _ rfl x; rfl
    exact key (Nat.succ_add j q) x
  inv_hom_id := SequentialSpectrum.hom_ext fun q x => by
    have key : ∀ {a b : ℕ} (h : a = b) (x : (desuspend E).space b),
        castLevel (desuspend E) h (castLevel (desuspend E) h.symm x) = x := by
      rintro a _ rfl x; rfl
    exact key (Nat.succ_add j q) x

/-- Shifting by zero changes nothing. -/
def shiftZeroIso (E : SequentialSpectrum.{0}) : spectrumShift E 0 ≅ E where
  hom :=
    { app := fun q => castLevel E (Nat.zero_add q)
      app_base := fun q => by
        have key : ∀ {a b : ℕ} (h : a = b), castLevel E h (E.base a) = E.base b := by
          rintro a _ rfl; rfl
        exact key (Nat.zero_add q)
      app_structMap := fun q t x => by
        have key : ∀ {a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (x : E.space a),
            castLevel E h' (E.structMap a (t, x)) = E.structMap b (t, castLevel E h x) := by
          rintro a _ rfl _ x; rfl
        exact key (Nat.zero_add q) _ x }
  inv :=
    { app := fun q => castLevel E (Nat.zero_add q).symm
      app_base := fun q => by
        have key : ∀ {a b : ℕ} (h : a = b), castLevel E h (E.base a) = E.base b := by
          rintro a _ rfl; rfl
        exact key (Nat.zero_add q).symm
      app_structMap := fun q t x => by
        have key : ∀ {a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (x : E.space a),
            castLevel E h' (E.structMap a (t, x)) = E.structMap b (t, castLevel E h x) := by
          rintro a _ rfl _ x; rfl
        exact key (Nat.zero_add q).symm _ x }
  hom_inv_id := SequentialSpectrum.hom_ext fun q x => by
    have key : ∀ {a b : ℕ} (h : a = b) (x : E.space a),
        castLevel E h.symm (castLevel E h x) = x := by
      rintro a _ rfl x; rfl
    exact key (Nat.zero_add q) x
  inv_hom_id := SequentialSpectrum.hom_ext fun q x => by
    have key : ∀ {a b : ℕ} (h : a = b) (x : E.space b),
        castLevel E h (castLevel E h.symm x) = x := by
      rintro a _ rfl x; rfl
    exact key (Nat.zero_add q) x

/-- The negative shifts undo the positive ones: `Σ^j Σ^{-j} E ≅ E`. -/
theorem nonempty_spectrumShift_neg_iso (E : SequentialSpectrum.{0}) (j : ℕ) :
    Nonempty (spectrumShift (spectrumShift E (-(j : ℤ))) (j : ℤ) ≅ E) := by
  have gen : ∀ i : ℕ, Nonempty (spectrumShift (desuspend^[i] E) (i : ℤ) ≅ E) := by
    intro i
    induction i with
    | zero => exact ⟨shiftZeroIso E⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.map fun e => shiftDesuspendIso _ i ≪≫ e
  cases j with
  | zero => exact ⟨shiftZeroIso _ ≪≫ shiftZeroIso E⟩
  | succ j => exact gen (j + 1)

/-- The spectrum with all spaces the Sierpiński space, whose structure maps send the open point
to the open point inside the interval. -/
def pulse : SequentialSpectrum.{0} where
  space _ := Prop
  base _ := False
  structMap _ := ⟨fun p => p.2 ∧ 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1, continuous_Prop.2 <|
    ((continuous_Prop.1 continuous_id).preimage continuous_snd).inter
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const))⟩
  structMap_zero _ _ := by simp
  structMap_one _ _ := by simp
  structMap_base _ _ := by simp

/-- The middle of the interval. -/
noncomputable def half : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The value of a loop at the middle of the cube. -/
noncomputable def middle (q : ℕ) : loopStage pulse q ⟶ TopCat.of Prop :=
  TopCat.ofHom ⟨fun γ => γ.1 fun _ => half, (continuous_eval_const _).comp continuous_subtype_val⟩

/-- Suspending keeps the value at the middle. -/
theorem middle_succ (q : ℕ) : loopStageSucc pulse q ≫ middle (q + 1) = middle q := by
  refine ConcreteCategory.hom_ext _ _ fun γ => ?_
  exact propext (and_iff_left ⟨by norm_num [half], by norm_num [half]⟩)

/-- The cocone of the values at the middle. -/
noncomputable def middleCocone : Cocone (loopSystem pulse) where
  pt := TopCat.toSSet.obj (TopCat.of Prop)
  ι := NatTrans.ofSequence (fun q => TopCat.toSSet.map (middle q)) fun q => by
    simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact (Functor.map_comp _ _ _).symm.trans (congrArg _ (middle_succ q))

/-- The loop of length zero at the open point. -/
def openPoint : GenLoop (Fin 0) Prop False :=
  ⟨ContinuousMap.const _ True, fun _ ⟨i, _⟩ => i.elim0⟩

/-- The vertex of the infinite loop space of `pulse` at the open point. -/
noncomputable def openClass : (infiniteLoop.obj pulse) _⦋0⦌ :=
  (colimit.ι (loopSystem pulse) 0).app _
    ((TopCat.toSSetObjEquiv (loopStage pulse 0) (op ⦋0⦌)).symm (ContinuousMap.const _ openPoint))

/-- The open point and the base point stay apart in the infinite loop space of `pulse`. -/
theorem openClass_ne :
    openClass ≠ (colimit.ι (loopSystem pulse) 0).app _ (constSimplex pulse 0 _) := by
  intro e
  have e' := congrArg ((colimit.desc _ middleCocone).app (op ⦋0⦌)) e
  have key : ∀ y, (colimit.desc _ middleCocone).app (op ⦋0⦌)
      ((colimit.ι (loopSystem pulse) 0).app _ y) = (TopCat.toSSet.map (middle 0)).app _ y :=
    fun y => ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.ι_desc middleCocone 0) (op ⦋0⦌)) y
  have e'' := (key _).symm.trans (e'.trans (key _))
  have h := ContinuousMap.congr_fun (congrArg (TopCat.toSSetObjEquiv _ (op ⦋0⦌)) e'')
    (stdSimplex.vertex (0 : Fin 1))
  exact (iff_of_eq h).1 trivial

/-- The infinite loop space of `pulse` is not a point. -/
theorem nontrivial_pulse : Nontrivial ((infiniteLoop.obj pulse) _⦋0⦌) :=
  ⟨⟨_, _, openClass_ne⟩⟩

/-- The spectrum with all spaces the real line, whose structure maps are products with a
function of the interval that vanishes at its ends and is `1` in the middle. -/
noncomputable def line : SequentialSpectrum.{0} where
  space _ := ℝ
  base _ := 0
  structMap _ := ⟨fun p => 4 * (p.1 : ℝ) * (1 - p.1) * p.2, by fun_prop⟩
  structMap_zero _ _ := by simp
  structMap_one _ _ := by simp
  structMap_base _ _ := by simp

/-- Every based loop in the real line is homotopic to the constant one. -/
theorem homotopic_const_real {N : Type} (γ : GenLoop N ℝ 0) :
    GenLoop.Homotopic γ GenLoop.const :=
  ⟨{  toFun := fun sy => (1 - (sy.1 : ℝ)) * γ.1 sy.2
      continuous_toFun := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (γ.1.continuous.comp continuous_snd)
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp
      prop' := fun s y hy =>
        (mul_eq_zero_of_right _ (γ.2 y hy)).trans (γ.2 y hy).symm }⟩

/-- **A spectrum of contractible spaces.** The infinite loop space of `line` is connected, though
the values of the loops at the middle of the cubes take every real number: the loops are deformed
inside the loop spaces. -/
theorem subsingleton_π₀_infiniteLoop_line : Subsingleton (infiniteLoop.obj line).π₀ := by
  refine (nonempty_π₀_infiniteLoop_equiv_homotopyGroup_zero _).some.subsingleton_congr.2 ?_
  have key : ∀ z, z = (1 : line.homotopyGroup 0) := fun z => by
    obtain ⟨j, x, rfl⟩ := SequentialSpectrum.homotopyGroupOf_surjective _ 0 z
    refine (congrArg _ ?_).trans (map_one _)
    induction x using Quotient.inductionOn with
    | _ γ =>
      exact Quotient.sound (homotopic_const_real γ)
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The Γ-space is a point at `⟨0⟩`. -/
theorem subsingleton_infiniteLoopGamma_zero (E : SequentialSpectrum.{0}) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((infiniteLoopGamma E).obj (0 : ℕ)).obj k) := by
  refine subsingleton_of_structMap_eq_base _ (fun n t z => ?_) k
  have hall : ∀ w : (E.smash (Fin 1) 0).space (n + 1), w = (E.smash (Fin 1) 0).base (n + 1) :=
    Quot.ind fun p => E.smashSpace_eq_base 0 (Or.inr (Subsingleton.elim p.2 0))
  exact hall _

/-- The map `E ∧ ⟨1⟩ → E` that forgets the label. -/
noncomputable def oneHom (E : SequentialSpectrum.{0}) : E.smash (Fin 2) 0 ⟶ E where
  app n := ⟨Quot.lift (fun p : E.space n × Fin 2 => if p.2 = 0 then E.base n else p.1) (by
      have key (r : E.space n × Fin 2) (hr : E.IsCollapsed (Fin 2) {0} n r) :
          (if r.2 = 0 then E.base n else r.1) = E.base n := by
        split_ifs with h
        · rfl
        · exact hr.resolve_right h
      exact fun p q h => (key p h.1).trans (key q h.2).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun b => by
      by_cases hb : b = 0
      · subst hb
        exact continuous_const
      · simp only [hb, if_false]
        exact continuous_id)⟩
  app_base n := rfl
  app_structMap n t := Quot.ind fun ⟨x, b⟩ => by
    change (if b = 0 then E.base (n + 1) else E.structMap n (t, x)) =
      E.structMap n (t, if b = 0 then E.base n else x)
    split_ifs
    · exact (E.structMap_base n t).symm
    · rfl

/-- The copy of `E` with the label `1`. -/
noncomputable def oneInv (E : SequentialSpectrum.{0}) : E ⟶ E.smash (Fin 2) 0 where
  app n := ⟨fun x => E.smashMk (Fin 2) 0 n (x, 1),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩
  app_base _ := E.smashSpace_eq_base 0 (Or.inl rfl)
  app_structMap _ _ _ := rfl

/-- At `⟨1⟩` the Γ-space is the infinite loop space. -/
theorem nonempty_infiniteLoopGamma_one_iso (E : SequentialSpectrum.{0}) :
    Nonempty ((infiniteLoopGamma E).obj (1 : ℕ) ≅ infiniteLoop.obj E) := by
  refine ⟨infiniteLoop.mapIso (⟨oneHom E, oneInv E, ?_, ?_⟩ : E.smash (Fin 2) 0 ≅ E)⟩
  · refine SequentialSpectrum.hom_ext fun n => Quot.ind fun ⟨x, b⟩ => ?_
    change Quot.mk _ ((if b = 0 then E.base n else x), (1 : Fin 2)) = Quot.mk _ (x, b)
    fin_cases b
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
    · rfl
  · exact SequentialSpectrum.hom_ext fun n x => rfl

/-- The copy of `E` with a given label in `E ∧ ⟨m⟩`. -/
noncomputable def copyHom (E : SequentialSpectrum.{0}) (m : ℕ) (j : Fin (m + 1)) :
    E ⟶ E.smash (Fin (m + 1)) 0 where
  app n := ⟨fun x => E.smashMk (Fin (m + 1)) 0 n (x, j),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩
  app_base _ := E.smashSpace_eq_base 0 (Or.inl rfl)
  app_structMap _ _ _ := rfl

/-- A map of pointed sets carries the copy with the label `j` to the copy with its image. -/
theorem infiniteLoop_map_copyHom (E : SequentialSpectrum.{0}) {m k : ℕ}
    (f : @Quiver.Hom SegalGamma _ m k) (j : Fin (m + 1)) :
    infiniteLoop.map (copyHom E m j) ≫ (infiniteLoopGamma E).map f =
      infiniteLoop.map (copyHom E k (f.hom.toFun j)) := by
  refine (infiniteLoop.map_comp _ _).symm.trans (congrArg _ ?_)
  exact SequentialSpectrum.hom_ext fun _ _ => rfl

/-- The Segal map of `β` forgets the other copies. -/
theorem copyHom_segalMorphism_of_ne (E : SequentialSpectrum.{0}) {m : ℕ} (β γ : Fin m)
    (h : γ ≠ β) :
    infiniteLoop.map (copyHom E m γ.succ) ≫
        (infiniteLoopGamma E).map (SegalGamma.segalMorphism m β) =
      infiniteLoop.map (copyHom E 1 0) := by
  refine (infiniteLoop_map_copyHom E _ γ.succ).trans ?_
  have e : (SegalGamma.segalMorphism m β).hom.toFun γ.succ = (0 : Fin 2) :=
    if_neg fun e => h (Fin.succ_injective _ (Fin.ext e))
  exact congrArg (fun j => infiniteLoop.map (copyHom E 1 j)) e

/-- **The Γ-space of a concrete spectrum.** In the Γ-space of `pulse` the copies of the open
point with the `m + 1` labels are `m + 1` different points at `⟨m⟩`, the label `0` giving the
base point. -/
theorem injective_pulse_copies (m : ℕ) :
    Function.Injective fun j : Fin (m + 1) =>
      (infiniteLoop.map (copyHom pulse m j)).app (op ⦋0⦌) openClass := by
  intro i j e
  let g : Fin m → Fin (m + 1) → (pulse ⟶ pulse) := fun β l =>
    copyHom pulse m l ≫ (smashFiniteSet pulse).map (SegalGamma.segalMorphism m β) ≫ oneHom pulse
  have hcomp : ∀ β l, (infiniteLoop.map (g β l)).app (op ⦋0⦌) openClass =
      (infiniteLoop.map (oneHom pulse)).app _
        (((infiniteLoopGamma pulse).map (SegalGamma.segalMorphism m β)).app _
          ((infiniteLoop.map (copyHom pulse m l)).app (op ⦋0⦌) openClass)) := fun β l =>
    ConcreteCategory.congr_hom (NatTrans.congr_app ((infiniteLoop.map_comp _ _).trans
      (congrArg (infiniteLoop.map (copyHom pulse m l) ≫ ·) (infiniteLoop.map_comp
        ((smashFiniteSet pulse).map (SegalGamma.segalMorphism m β)) (oneHom pulse))))
      (op ⦋0⦌)) openClass
  have happ : ∀ β l (n : ℕ) (x : pulse.space n), SequentialSpectrum.Hom.app (g β l) n x =
      if (SegalGamma.segalMorphism m β).hom.toFun l = (0 : Fin 2) then pulse.base n else x :=
    fun _ _ _ _ => rfl
  have hval : ∀ β l, (infiniteLoop.map (g β l)).app (op ⦋0⦌) openClass = openClass ↔
      l = β.succ := by
    intro β l
    have hf : (SegalGamma.segalMorphism m β).hom.toFun l =
        if l = β.succ then (1 : Fin 2) else 0 := if_congr (Fin.ext_iff).symm rfl rfl
    by_cases hl : l = β.succ
    · refine iff_of_true ?_ hl
      have hg : g β l = 𝟙 pulse := SequentialSpectrum.hom_ext fun n x => by
        rw [happ, hf, if_pos hl, if_neg (by decide)]
        rfl
      rw [hg, CategoryTheory.Functor.map_id]
      rfl
    · refine iff_of_false (fun h => openClass_ne ?_) hl
      refine h.symm.trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (ι_colimMap (loopSystemMap (g β l)) 0) (op ⦋0⦌)) _).trans
        (congrArg ((colimit.ι (loopSystem pulse) 0).app (op ⦋0⦌)) ?_ :))
      apply (TopCat.toSSetObjEquiv _ (op ⦋0⦌)).injective
      refine ContinuousMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun y => ?_)
      refine (happ β l 0 _).trans ?_
      rw [hf, if_neg hl, if_pos rfl]
      rfl
  have key : ∀ β : Fin m, i = β.succ ↔ j = β.succ := fun β => by
    rw [← hval β i, ← hval β j, hcomp, hcomp]
    exact iff_of_eq (congrArg (fun z => (infiniteLoop.map (oneHom pulse)).app _
      (((infiniteLoopGamma pulse).map (SegalGamma.segalMorphism m β)).app _ z) = openClass) e)
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ β => exact absurd ((key β).2 rfl) (Fin.succ_ne_zero β).symm
  | succ β => exact ((key β).1 rfl).symm

/-- A point of a wedge of copies is determined by its projections to the copies. -/
theorem smashFiniteSet_space_ext (E : SequentialSpectrum.{0}) {m q : ℕ}
    (u v : ((smashFiniteSet E).obj m).space q)
    (h : ∀ β : Fin m, (((smashFiniteSet E).map (SegalGamma.segalMorphism m β)).app q) u =
      (((smashFiniteSet E).map (SegalGamma.segalMorphism m β)).app q) v) : u = v := by
  induction u using Quot.ind with
  | _ a =>
  induction v using Quot.ind with
  | _ b =>
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  have hf : ∀ (β : Fin m) (l : Fin (m + 1)),
      (SegalGamma.segalMorphism m β).hom.toFun l = if l = β.succ then (1 : Fin 2) else 0 :=
    fun β l => if_congr (Fin.ext_iff).symm rfl rfl
  have key : ∀ (z z' : E.space q) (k k' : Fin 2),
      (Quot.mk _ (z, k) : (E.smash (Fin 2) 0).space q) = Quot.mk _ (z', k') →
        (if k = 0 then E.base q else z) = (if k' = 0 then E.base q else z') :=
    fun z z' k k' e => congrArg ((oneHom E).app q) e
  by_cases hx : x = E.base q ∨ i = 0
  · by_cases hy : y = E.base q ∨ j = 0
    · exact Quot.sound ⟨hx, hy⟩
    · push Not at hy
      obtain ⟨β, rfl⟩ := Fin.exists_succ_eq.2 hy.2
      have e := key _ _ _ _ (h β)
      simp only [hf] at e
      exfalso
      rcases hx with rfl | rfl
      · simp [hy.1.symm] at e
      · simp [hy.1.symm, (Fin.succ_ne_zero β).symm] at e
  · push Not at hx
    obtain ⟨β, rfl⟩ := Fin.exists_succ_eq.2 hx.2
    have e := key _ _ _ _ (h β)
    simp only [hf] at e
    by_cases hj : j = β.succ
    · subst hj
      simp at e
      rw [e]
    · simp [hj, hx.1] at e

/-- The Segal maps of the Γ-space are jointly injective: no information is lost at `⟨m⟩`. -/
theorem injective_segalMaps (E : SequentialSpectrum.{0}) (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective fun (z : ((infiniteLoopGamma E).obj m).obj k) (β : Fin m) =>
      ((infiniteLoopGamma E).map (SegalGamma.segalMorphism m β)).app k z := by
  intro z w e
  obtain ⟨i, x, rfl⟩ := exists_stage _ k z
  obtain ⟨j, y, rfl⟩ := exists_stage _ k w
  let f := fun β : Fin m => loopSystemMap ((smashFiniteSet E).map (SegalGamma.segalMorphism m β))
  have hf : ∀ (β : Fin m) (q : ℕ) (t : ((loopSystem ((smashFiniteSet E).obj m)).obj q).obj k),
      ((infiniteLoopGamma E).map (SegalGamma.segalMorphism m β)).app k
        ((colimit.ι (loopSystem ((smashFiniteSet E).obj m)) q).app k t) =
      (colimit.ι (loopSystem ((smashFiniteSet E).obj (1 : ℕ))) q).app k
        (((f β).app q).app k t) :=
    fun β q t => ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap (f β) q) k) t
  have h : ∀ β, ∃ (l : ℕ) (hi : i ≤ l) (hj : j ≤ l),
      ((loopSystem _).map (homOfLE hi)).app k (((f β).app i).app k x) =
        ((loopSystem _).map (homOfLE hj)).app k (((f β).app j).app k y) :=
    fun β => exists_push_eq ((hf β i x).symm.trans ((congrFun e β).trans (hf β j y)))
  choose l hi hj hl using h
  let q := max (max i j) (Finset.univ.sup l)
  have hiq : i ≤ q := (le_max_left i j).trans (le_max_left _ _)
  have hjq : j ≤ q := (le_max_right i j).trans (le_max_left _ _)
  rw [← ι_push hiq x, ← ι_push hjq y]
  refine congrArg _ ?_
  apply (TopCat.toSSetObjEquiv _ k).injective
  refine ContinuousMap.ext fun u => Subtype.ext (ContinuousMap.ext fun c => ?_)
  refine smashFiniteSet_space_ext E _ _ fun β => ?_
  have hlq : l β ≤ q := (Finset.le_sup (Finset.mem_univ β)).trans (le_max_right _ _)
  have e₁ := congrArg (((loopSystem _).map (homOfLE hlq)).app k) (hl β)
  rw [push_push, push_push] at e₁
  have n₁ := ConcreteCategory.congr_hom (NatTrans.congr_app ((f β).naturality (homOfLE hiq)) k) x
  have n₂ := ConcreteCategory.congr_hom (NatTrans.congr_app ((f β).naturality (homOfLE hjq)) k) y
  exact congrArg
    (fun w : (TopCat.toSSet.obj (loopStage ((smashFiniteSet E).obj (1 : ℕ)) q)).obj k =>
      ((TopCat.toSSetObjEquiv _ k w) u).1 c) (n₁.trans (e₁.trans n₂.symm))

open SSet.modelCategoryQuillen in
/-- The infinite loop space is a Kan complex. -/
theorem kanComplex_infiniteLoop (E : SequentialSpectrum.{0}) :
    SSet.KanComplex (infiniteLoop.obj E) := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {σ₀ _} _ => ?_⟩
  obtain ⟨q, s, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit (loopSystem E)) σ₀
  have : SSet.KanComplex ((loopSystem E).obj q) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (loopStage E q)))
  obtain ⟨t, ht⟩ := SSet.KanComplex.hornFilling s
  exact ⟨⟨{
    l := t ≫ colimit.ι (loopSystem E) q
    fac_left := by rw [reassoc_of% ht]; rfl
    fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

open SphereGamma MonoidalCategory CartesianMonoidalCategory in
/-- **The Segal condition.** For every spectrum and every `m` the value at `⟨m⟩` is, by the Segal
maps, weakly equivalent to the product of `m` copies of the value at `⟨1⟩`, so that
`Ω^∞ (E ∨ … ∨ E) ≃ Ω^∞ E × … × Ω^∞ E`: this is what makes an E∞ structure. -/
theorem isWeakEquivalence_segalMaps (E : SequentialSpectrum.{0}) (m : ℕ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => (infiniteLoopGamma E).map (SegalGamma.segalMorphism m β)) := by
  have : ∀ j, SSet.KanComplex ((infiniteLoopGamma E).obj j) :=
    fun _ => kanComplex_infiniteLoop _
  refine isWeakEquivalence_pi_lift_segalMorphism (infiniteLoopGamma E)
    ((colimit.ι (loopSystem ((smashFiniteSet E).obj (0 : ℕ))) 0).app _ (constSimplex _ 0 _))
    (subsingleton_infiniteLoopGamma_zero E) (fun n => ?_) m
  have h := isWedge_smash E n ((smashFiniteSet E).map (headIncl n))
    ((smashFiniteSet E).map (tailIncl n))
    ((smashFiniteSet E).map (SegalGamma.segalMorphism (n + 1) 0))
    ((smashFiniteSet E).map (tailProj n)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  exact h.isWeakEquivalence_lift_colimMap
    (su := loopStageSucc _) (sv := loopStageSucc _) (sw := loopStageSucc _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (loopSystemMap _) (loopSystemMap _) (fun _ => rfl) fun _ => rfl

/-- The homotopy groups of the spaces of a spectrum at equal indices. -/
noncomputable def castStage (E : SequentialSpectrum.{0}) {m m' p p' : ℕ} [Nonempty (Fin m)]
    [Nonempty (Fin m')] (hm : m = m') (hp : p = p') :
    HomotopyGroup (Fin m) (E.space p) (E.base p) ≃*
      HomotopyGroup (Fin m') (E.space p') (E.base p') := by
  subst hm hp
  exact MulEquiv.refl _

/-- Suspension commutes with the identifications of equal indices. -/
theorem castStage_suspensionHom (E : SequentialSpectrum.{0}) {m m' p p' : ℕ}
    [Nonempty (Fin m)] [Nonempty (Fin m')] (hm : m = m') (hp : p = p')
    (hm' : m + 1 = m' + 1) (hp' : p + 1 = p' + 1)
    (x : HomotopyGroup (Fin m) (E.space p) (E.base p)) :
    castStage E hm' hp' (E.suspensionHom p m x) = E.suspensionHom p' m' (castStage E hm hp x) := by
  subst hm hp
  rfl

/-- The stage `j` of the shift by `k` is the stage `j + k` of the spectrum. -/
noncomputable def shiftStage (E : SequentialSpectrum.{0}) (k a b j : ℕ) :
    (spectrumShift E k).Stage (a + k) b j ≃* E.Stage a b (j + k) :=
  castStage E (show a + k + 2 + j = a + 2 + (j + k) by omega)
    (show k + (b + j) = b + (j + k) by omega)

/-- The identifications of stages commute with the bonding maps. -/
theorem shiftStage_bonding (E : SequentialSpectrum.{0}) (k a b : ℕ) {i j : ℕ} (h : i ≤ j)
    (x : (spectrumShift E k).Stage (a + k) b i) :
    shiftStage E k a b j ((spectrumShift E k).bonding (a + k) b i j h x) =
      E.bonding a b (i + k) (j + k) (Nat.add_le_add_right h k) (shiftStage E k a b i x) := by
  induction j, h using Nat.le_induction with
  | base => simp only [SequentialSpectrum.bonding_self]
  | succ j h ih =>
    have e : ∀ (r : ℕ) (hr : i + k ≤ r) (j' : ℕ) (hj : j' = r + 1)
        (y : E.Stage a b (i + k)),
        E.bonding a b (i + k) j' (by omega) y =
          castStage E (show a + 2 + r + 1 = a + 2 + j' by omega)
            (show b + r + 1 = b + j' by omega)
            (E.suspensionHom (b + r) (a + 2 + r) (E.bonding a b (i + k) r hr y)) := by
      intro r hr j' hj y
      subst hj
      exact E.bonding_succ a b hr y
    rw [(spectrumShift E k).bonding_succ (a + k) b h, e (j + k) (by omega) (j + 1 + k) (by omega),
      ← ih]
    generalize (spectrumShift E k).bonding (a + k) b i j h x = z
    have key : ∀ {m m' p p' : ℕ} [Nonempty (Fin m)] [Nonempty (Fin m')] (hm : m = m')
        (hp : p = p') {m'' p'' : ℕ} [Nonempty (Fin m'')] (h1 : m + 1 = m'') (h2 : p + 1 = p'')
        (h3 : m' + 1 = m'') (h4 : p' + 1 = p'') (w : HomotopyGroup (Fin m) (E.space p) (E.base p)),
        castStage E h1 h2 (E.suspensionHom p m w) =
          castStage E h3 h4 (E.suspensionHom p' m' (castStage E hm hp w)) := by
      intro m m' p p' _ _ hm hp m'' p'' _ h1 h2 h3 h4 w
      subst hm hp
      rfl
    exact key (show a + k + 2 + j = a + 2 + (j + k) by omega)
      (show k + (b + j) = b + (j + k) by omega)
      (show a + k + 2 + j + 1 = a + 2 + (j + 1 + k) by omega)
      (show k + (b + j) + 1 = b + (j + 1 + k) by omega) _ _ z

/-- The colimit of the stages of the shift is that of the spectrum, in a degree lower by `k`. -/
theorem nonempty_directLimit_shift (E : SequentialSpectrum.{0}) (k a b : ℕ) :
    Nonempty (DirectLimit ((spectrumShift E k).Stage (a + k) b)
        ((spectrumShift E k).bonding (a + k) b) ≃*
      DirectLimit (E.Stage a b) (E.bonding a b)) := by
  let F : DirectLimit ((spectrumShift E k).Stage (a + k) b)
      ((spectrumShift E k).bonding (a + k) b) → DirectLimit (E.Stage a b) (E.bonding a b) :=
    DirectLimit.lift _ (fun j x => ⟦⟨j + k, shiftStage E k a b j x⟩⟧) fun i j h x => by
      rw [shiftStage_bonding]
      exact (DirectLimit.mk_apply (f := E.bonding a b) (i + k) (j + k) _ _).symm
  have hmul : ∀ x y, F (x * y) = F x * F y := DirectLimit.induction₂ _ fun j x y => by
    rw [DirectLimit.mul_def]
    change (⟦⟨j + k, shiftStage E k a b j (x * y)⟩⟧ :
      DirectLimit (E.Stage a b) (E.bonding a b)) = _
    rw [map_mul]
    exact (DirectLimit.mul_def (f := E.bonding a b) _ _ _).symm
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' F hmul) ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_one (MonoidHom.mk' F hmul)).2
      (DirectLimit.induction _ fun j x hx => ?_)
    obtain ⟨i, hi, e⟩ := (DirectLimit.exists_eq_one (f := E.bonding a b) _).1 hx
    replace hi : j + k ≤ i := hi
    refine (DirectLimit.exists_eq_one (f := (spectrumShift E k).bonding (a + k) b) _).2
      ⟨i, show j ≤ i by omega, (shiftStage E k a b i).injective ?_⟩
    rw [shiftStage_bonding, map_one]
    have h := DirectedSystem.map_map (f := fun i j h => ⇑(E.bonding a b i j h)) hi
      (Nat.le_add_right i k) (shiftStage E k a b j x)
    rw [e, map_one] at h
    exact h.symm
  · refine DirectLimit.induction _ fun j y => ?_
    obtain ⟨x, hx⟩ := (shiftStage E k a b j).surjective
      (E.bonding a b j (j + k) (Nat.le_add_right j k) y)
    refine ⟨⟦⟨j, x⟩⟧, ?_⟩
    change (⟦⟨j + k, shiftStage E k a b j x⟩⟧ :
      DirectLimit (E.Stage a b) (E.bonding a b)) = ⟦⟨j, y⟩⟧
    rw [hx]
    exact DirectLimit.mk_apply (f := E.bonding a b) j (j + k) y _

/-- The homotopy groups of the shift by `k` are those of the spectrum moved up by `k`. -/
theorem nonempty_homotopyGroup_spectrumShift (E : SequentialSpectrum.{0}) (k n : ℕ) :
    Nonempty ((spectrumShift E k).homotopyGroup ((n + k : ℕ) : ℤ) ≃* E.homotopyGroup n) := by
  have h0 : ∀ r : ℕ, (-(r : ℤ)).toNat + 2 = 2 := fun r => by omega
  have gen : ∀ c c' : ℕ, c = 2 → c' = 2 → Nonempty
      (DirectLimit ((spectrumShift E k).Stage (n + k) c) ((spectrumShift E k).bonding (n + k) c) ≃*
        DirectLimit (E.Stage n c') (E.bonding n c')) := by
    rintro c c' rfl rfl
    exact nonempty_directLimit_shift E k n 2
  exact gen _ _ (h0 _) (h0 _)

/-- The homotopy groups of a negative shift are those of the spectrum moved down: in each degree
`n` those of `E` in the degree `n + j`. -/
theorem nonempty_homotopyGroup_spectrumShift_neg (E : SequentialSpectrum.{0}) (j n : ℕ) :
    Nonempty ((spectrumShift E (-(j : ℤ))).homotopyGroup n ≃*
      E.homotopyGroup ((n + j : ℕ) : ℤ)) := by
  obtain ⟨e⟩ := nonempty_spectrumShift_neg_iso E j
  obtain ⟨h⟩ := nonempty_homotopyGroup_spectrumShift (spectrumShift E (-(j : ℤ))) j n
  exact ⟨h.symm.trans (MulEquiv.ofBijective
    (SequentialSpectrum.Hom.homotopyGroupMap e.hom ((n + j : ℕ) : ℤ))
    (Function.bijective_iff_has_inverse.2
      ⟨SequentialSpectrum.Hom.homotopyGroupMap e.inv _, fun z => by
        rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, e.hom_inv_id,
          SequentialSpectrum.Hom.homotopyGroupMap_id], fun z => by
        rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, e.inv_hom_id,
          SequentialSpectrum.Hom.homotopyGroupMap_id]⟩))⟩

end InfiniteLoopSanity

end CobordismProgram
