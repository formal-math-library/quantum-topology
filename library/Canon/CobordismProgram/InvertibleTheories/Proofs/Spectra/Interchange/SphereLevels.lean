import Canon.AlgebraicTopology.StableHomotopy.Smash
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange.StageFamilies
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The spectrum of the infinite loop spaces of the smash products with spheres

For a spectrum `E` the infinite loop spaces of `E ∧ S^m`, the sphere being the cube with its
boundary collapsed, form a spectrum of simplicial sets: a simplex of the interval appends a
coordinate to the cube, on every stage.

## Main definitions

* `CobordismProgram.sphereSmash E m`: the spectrum `E ∧ S^m`.
* `CobordismProgram.sphereLevels`: the spectrum `m ↦ Ω^∞ (E ∧ S^m)`, functorially in `E`.

## Main results

* `CobordismProgram.sphereLevels.σ_ι`: the structure maps on representatives.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram

/-- The spectrum `E ∧ S^m`. -/
abbrev sphereSmash (E : SequentialSpectrum.{0}) (m : ℕ) : SequentialSpectrum.{0} :=
  E.smashPair (Fin m → I) (Cube.boundary (Fin m)) 0

/-- The map of smash products with a sphere of a map of spectra. -/
abbrev sphereSmashMap {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (m : ℕ) :
    sphereSmash E m ⟶ sphereSmash E' m :=
  SequentialSpectrum.smashPairMap (Fin m → I) (Cube.boundary (Fin m)) f 0

/-- The class of a point and a point of the cube. -/
abbrev sphereMk (E : SequentialSpectrum.{0}) (m n : ℕ) (x : E.space n) (v : Fin m → I) :
    (sphereSmash E m).space n :=
  Quot.mk _ (x, v)

namespace sphereLevels

variable (E : SequentialSpectrum.{0})

/-- The class is continuous in both points. -/
theorem continuous_sphereMk (m n : ℕ) :
    Continuous fun p : E.space n × (Fin m → I) => sphereMk E m n p.1 p.2 :=
  continuous_quot_mk

/-- The base point with any point of the cube gives the base point. -/
theorem sphereMk_base (m n : ℕ) (v : Fin m → I) :
    sphereMk E m n (E.base n) v = (sphereSmash E m).base n :=
  E.smashSpace_eq_base 0 (Or.inl rfl)

/-- A point of the boundary of the cube gives the base point. -/
theorem sphereMk_boundary (m n : ℕ) (x : E.space n) {v : Fin m → I}
    (h : v ∈ Cube.boundary (Fin m)) : sphereMk E m n x v = (sphereSmash E m).base n :=
  E.smashSpace_eq_base 0 (Or.inr h)

/-- A boundary point stays one with a coordinate appended. -/
theorem snoc_mem_boundary {m : ℕ} {v : Fin m → I} (h : v ∈ Cube.boundary (Fin m)) (t : I) :
    Fin.snoc (α := fun _ => I) v t ∈ Cube.boundary (Fin (m + 1)) :=
  let ⟨i, hi⟩ := h
  ⟨i.castSucc, by simpa using hi⟩

/-- An end appended gives a boundary point. -/
theorem snoc_end_mem_boundary {m : ℕ} (v : Fin m → I) {t : I} (h : t = 0 ∨ t = 1) :
    Fin.snoc (α := fun _ => I) v t ∈ Cube.boundary (Fin (m + 1)) :=
  ⟨Fin.last m, by simpa using h⟩

/-- A coordinate appended to the cube, on a space. -/
def appendPoint (m n : ℕ) :
    C(I × (sphereSmash E m).space n, (sphereSmash E (m + 1)).space n) :=
  ⟨fun p => Quot.lift (fun q : E.space n × (Fin m → I) =>
      sphereMk E (m + 1) n q.1 (Fin.snoc q.2 p.1))
      (fun q q' h => by
        have key : ∀ r, E.IsCollapsed (Fin m → I) (Cube.boundary (Fin m)) n r →
            sphereMk E (m + 1) n r.1 (Fin.snoc r.2 p.1) = (sphereSmash E (m + 1)).base n := by
          rintro ⟨x, v⟩ (rfl | hv)
          · exact sphereMk_base E _ _ _
          · exact sphereMk_boundary E _ _ _ (snoc_mem_boundary hv _)
        exact (key q h.1).trans (key q' h.2).symm) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right ((continuous_sphereMk E (m + 1) n).comp
      (f := fun r : I × (E.space n × (Fin m → I)) =>
        (r.2.1, Fin.snoc (α := fun _ => I) r.2.2 r.1))
      ((continuous_fst.comp continuous_snd).prodMk
        (Continuous.finSnoc (continuous_snd.comp continuous_snd) continuous_fst)))⟩

/-- Appending a coordinate to a point of the smash product. -/
theorem appendPoint_mk (m n : ℕ) (t : I) (x : E.space n) (v : Fin m → I) :
    appendPoint E m n (t, sphereMk E m n x v) = sphereMk E (m + 1) n x (Fin.snoc v t) :=
  rfl

/-- Appending keeps the base point. -/
theorem appendPoint_base (m n : ℕ) (t : I) :
    appendPoint E m n (t, (sphereSmash E m).base n) = (sphereSmash E (m + 1)).base n :=
  (appendPoint_mk E m n t _ 0).trans (sphereMk_base E _ _ _)

/-- An end appended gives the base point. -/
theorem appendPoint_end (m n : ℕ) {t : I} (ht : t = 0 ∨ t = 1)
    (z : (sphereSmash E m).space n) :
    appendPoint E m n (t, z) = (sphereSmash E (m + 1)).base n := by
  obtain ⟨⟨x, v⟩, rfl⟩ := Quot.exists_rep z
  exact sphereMk_boundary E _ _ _ (snoc_end_mem_boundary v ht)

/-- A coordinate appended to the cube, on loops. -/
def appendLoop (m q : ℕ) :
    C(I × loopStage (sphereSmash E m) q, loopStage (sphereSmash E (m + 1)) q) where
  toFun p :=
    ⟨⟨fun z => appendPoint E m q (p.1, p.2.1 z),
      (appendPoint E m q).continuous.comp (continuous_const.prodMk p.2.1.continuous)⟩,
      fun z hz => (congrArg (fun y => appendPoint E m q (p.1, y)) (p.2.2 z hz)).trans
        (appendPoint_base E m q p.1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (appendPoint E m q).continuous.comp
      (f := fun x : (I × loopStage (sphereSmash E m) q) × (Fin q → I) => (x.1.1, x.1.2.1 x.2))
      ((continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)))

/-- Appending commutes with suspension. -/
theorem appendLoop_suspend (m q : ℕ) (t : I) (γ : loopStage (sphereSmash E m) q) :
    appendLoop E m (q + 1) (t, loopStageSucc _ q γ) =
      loopStageSucc (sphereSmash E (m + 1)) q (appendLoop E m q (t, γ)) :=
  GenLoop.ext _ _ fun z => by
    change appendPoint E m (q + 1) (t, (sphereSmash E m).structMap q (z 0, γ.1 fun i => z i.succ)) =
      (sphereSmash E (m + 1)).structMap q (z 0, appendPoint E m q (t, γ.1 fun i => z i.succ))
    obtain ⟨⟨x, v⟩, e⟩ := Quot.exists_rep (γ.1 fun i => z i.succ)
    rw [← e]
    rfl

/-- The appended representatives, in the next level. -/
def rung (m q : ℕ) :
    (loopSystem (sphereSmash E m)).obj q ⊗ Δ[1] ⟶ infiniteLoop.obj (sphereSmash E (m + 1)) :=
  timeMap (appendLoop E m q) ≫ colimit.ι (loopSystem (sphereSmash E (m + 1))) q

/-- The structure maps on stages are compatible with the steps. -/
theorem rung_succ (m q : ℕ) :
    ((loopSystem (sphereSmash E m)).map (homOfLE q.le_succ) ▷ Δ[1]) ≫ rung E m (q + 1) =
      rung E m q := by
  have hw : timeMap (appendLoop E m q) ≫
      (loopSystem (sphereSmash E (m + 1))).map (homOfLE q.le_succ) =
        ((loopSystem (sphereSmash E m)).map (homOfLE q.le_succ) ▷ Δ[1]) ≫
          timeMap (appendLoop E m (q + 1)) := by
    simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ]
    ext k p
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    exact (appendLoop_suspend E m q _ _).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw.symm).trans
    ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (colimit.w (loopSystem (sphereSmash E (m + 1))) _))))

/-- The structure map. -/
def structureMap (m : ℕ) : infiniteLoop.obj (sphereSmash E m) ⊗ Δ[1] ⟶
    infiniteLoop.obj (sphereSmash E (m + 1)) :=
  stageDesc (sphereSmash E m) (rung E m) (rung_succ E m)

/-- The structure maps on representatives. -/
theorem structureMap_ι (m q : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : ((loopSystem (sphereSmash E m)).obj q).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    (structureMap E m).app k ((colimit.ι (loopSystem (sphereSmash E m)) q).app k x, e) =
      (colimit.ι (loopSystem (sphereSmash E (m + 1))) q).app k
        ((timeMap (appendLoop E m q)).app k (x, e)) :=
  stageDesc_apply (sphereSmash E m) (rung E m) (rung_succ E m) q x e

/-- The spectrum of the infinite loop spaces of `E ∧ S^m`. -/
def spectrum : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (fun m => infiniteLoop.obj (sphereSmash E m))
    (fun m => infiniteLoopBase (sphereSmash E m)) (structureMap E)
    (fun m => by
      ext k ⟨u, e⟩
      refine (structureMap_ι E m 0 ((constStage (sphereSmash E m) 0).app k u) e).trans ?_
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E (m + 1))) 0).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact GenLoop.ext _ _ fun v => appendPoint_base E m 0 _)
    (fun m => by
      ext k ⟨y, e, he⟩
      obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      refine (structureMap_ι E m q x e).trans ?_
      rw [← constStage_ι (sphereSmash E (m + 1)) q]
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E (m + 1))) q).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      exact GenLoop.ext _ _ fun v => appendPoint_end E m q (intervalWeight_boundary e he z) _)

variable {E} {E' : SequentialSpectrum.{0}}

/-- The map of a map of spectra. -/
def map (f : E ⟶ E') : spectrum E ⟶ spectrum E' :=
  SSet.Spectrum.Hom.mk
    (fun m => infiniteLoop.map (sphereSmashMap f m))
    (fun _ => infiniteLoopBase_map _ _)
    (fun m => by
      ext k ⟨y, e⟩
      obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      refine ((congrArg ((infiniteLoop.map (sphereSmashMap f (m + 1))).app k)
        (structureMap_ι E m q x e)).trans (infiniteLoop_map_ι _ _)).trans ?_
      refine Eq.trans ?_ ((congrArg (fun w => (structureMap E' m).app k (w, e))
        (infiniteLoop_map_ι _ x)).trans (structureMap_ι E' m q _ e)).symm
      refine congrArg ((colimit.ι (loopSystem (sphereSmash E' (m + 1))) q).app k) ?_
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      refine GenLoop.ext _ _ fun v => ?_
      obtain ⟨⟨a, b⟩, hab⟩ :=
        Quot.exists_rep ((TopCat.toSSetObjEquiv _ k x z).1 v)
      change SequentialSpectrum.Hom.app (sphereSmashMap f (m + 1)) q
          (appendPoint E m q (intervalWeight e z, (TopCat.toSSetObjEquiv _ k x z).1 v)) =
        appendPoint E' m q (intervalWeight e z, SequentialSpectrum.Hom.app (sphereSmashMap f m) q
          ((TopCat.toSSetObjEquiv _ k x z).1 v))
      rw [← hab]
      rfl)

end sphereLevels

/-- The spectrum `m ↦ Ω^∞ (E ∧ S^m)`, functorially. -/
def sphereLevels : SequentialSpectrum.{0} ⥤ SSet.Spectrum.{0} where
  obj := sphereLevels.spectrum
  map := sphereLevels.map
  map_id E := SSet.Spectrum.Hom.ext (funext fun m =>
    (congrArg infiniteLoop.map (SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl :
      sphereSmashMap (𝟙 E) m =
        𝟙 (sphereSmash E m))).trans (infiniteLoop.map_id _))
  map_comp f g := SSet.Spectrum.Hom.ext (funext fun m =>
    (congrArg infiniteLoop.map (SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl :
      sphereSmashMap (f ≫ g) m =
        sphereSmashMap f m ≫ sphereSmashMap g m)).trans
      (infiniteLoop.map_comp _ _))

end CobordismProgram
