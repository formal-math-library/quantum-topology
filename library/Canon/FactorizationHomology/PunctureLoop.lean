/-
The puncture of a surface and the monodromy of a disc around it.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.PunctureLoop
import Canon.PrTensor.ModuleCells
import Canon.PrTensor.OperadTriangles

/-!
# The monodromy around a puncture

For a chart `e` of a surface `S` at a point `x`, the surface `S∘ = S ∖ {x}` has a collar of
the puncture, and an algebra over surfaces makes its value on `S∘` a module category by
attaching discs there.  Carrying an attached disc once around `x` gives an automorphism of the
action, the monodromy around the puncture, from which the quantum moment map is made.

## Main definitions

* `FactorizationHomology.Surface.IsPlaneBesidePuncture e j c`: `j` is the inclusion of the
  complement of the centre of `e`, and `c` is the standard plane beside the puncture.
* `FactorizationHomology.Mfld2Op.twoNearLoop e`: the loop of the nearer of two discs.
* `FactorizationHomology.Mfld2Op.IsPunctureTurn e j c hc γ`: `γ` carries an attached disc once
  around the puncture.
* `FactorizationHomology.Mfld2Op.IsPunctureTurnCell e j c x`: `x` is the 2-simplex of the turn.
* `FactorizationHomology.IsPunctureMonodromyOf 𝔽 e j c A M Γ`: the value on this turn of
  factorization homology `𝔽` with coefficients in the balanced braided category `A` gives the
  automorphisms `Γ m a` of the action on `M = ∫_{S∘} A`.
-/

universe u w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))

open MonoidalRightAction in
/-- The automorphism of the action `(m, a) ↦ m ⊙ᵣ a` with the components `Γ m a`, which are
natural in both. -/
def actionAutomorphism (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a)
    (hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)) :
    actionHom A M hM ⟶ actionHom A M hM :=
  Hom.homOfMultiIso rfl
    (NatIso.ofComponents (fun x => Γ ((pairFst M A).obj x) ((pairSnd M A).obj x))
      fun {x y} f => by
        have h := hΓ ((pairFst M A).map f) ((pairSnd M A).map f)
        simp only [actionHom_def] at h
        exact h)

end PrTensor.PrOp.Fam

namespace FactorizationHomology

namespace Surface

/-- For a chart `e` of the surface `S`, the embedding `j` identifies `S∘` with the complement
in `S` of the centre `e 0` of the chart, and `c` is the plane beside the puncture: in the chart
it is `(x, y) ↦ exp (-x - y²) • (-1, arctan y)`, which lies to the left of the centre and
tends to it when `x` tends to `+∞`.

See more: standard textbooks
Convention: the punctured surface is given up to isomorphism, by an embedding onto the complement of the point; the plane is an open sector to the left of the centre in the chart and reaches the puncture at the end `x = +∞`, where discs are attached. -/
def IsPlaneBesidePuncture {S S' : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S)
    (j : S' ⟶ S) (c : Surface.plane.{u} false ⟶ S') : Prop :=
  Set.range ((Surface.forget false).map j) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ ∧
    c ≫ j = punctureMap ≫ e

end Surface

namespace Mfld2Op

open IncreasingMap Surface

/-- The morphism from two planes to a surface and two planes, the surface being left empty: it inserts the two discs beside the empty surface in `S`.

See more: bzbj-quantum-character-varieties p.30
Convention: `twoPlanes` lists the disc that is attached first, then the one attached second. -/
def discsHom (S : Surface.{u} false) : twoPlanes.{u} ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed ![1, 2] (discsComponent S) (fun _ => Surface.injective_forget_false_map _)
    fun i i' hii' x x' => by
      obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
      exact Fam.sigma_mk_ne_of_fst (show (1 : Fin 3) ≠ 2 by decide) _ _

/-- The loop of two discs near the centre of a chart `e`, at the time `t`: both start attached
along the collar of the puncture, shrink to boxes, the second one, nearer to the centre, runs
once around it counterclockwise in the chart without being turned, and they grow back; the
first one stays beside the centre and farther from it.

See more: bzbj-quantum-character-varieties p.30
Convention: the puncture is the centre of the chart; the loop is counterclockwise in the oriented chart, the moving disc keeping its frame in it; three equal stages on `[0, 1]`, and `t` is any real: for `t ≤ 0` and `t ≥ 1` the value is by default the start, the two attached discs. -/
def twoNearLoop {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) (t : ℝ) : twoPlanes.{u} ⟶ single S :=
  twoNearHom e farMap (mix (LoopTime.shrink t) IncreasingMap.id bounded)
    (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) (nearDisjoint_loop t)

theorem continuous_twoNearLoop {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    Continuous fun t : unitInterval => twoNearLoop e t := by
  unfold twoNearLoop twoNearHom
  refine Fam.Hom.continuous_ofIndexed (X := twoPlanes) (Y := single S) (fun _ => 0)
    (fun t : unitInterval => nearComponent e farMap
      (mix (LoopTime.shrink t) IncreasingMap.id bounded)
      (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t)) _ _ fun i => ?_
  have hs : Continuous fun t : unitInterval => LoopTime.shrink t :=
    LoopTime.continuous_shrink.comp continuous_subtype_val
  have ha : Continuous fun t : unitInterval => LoopTime.angle t :=
    LoopTime.continuous_angle.comp continuous_subtype_val
  have hm : ∀ a b : IncreasingMap,
      Continuous fun q : unitInterval × ℝ => mix (LoopTime.shrink (q.1 : ℝ)) a b q.2 :=
    fun a b => (continuous_mix a b).comp ((hs.comp continuous_fst).prodMk continuous_snd)
  fin_cases i
  · exact (Surface.continuous_comp false _ _ _).comp ((continuous_planeProd (fun _ => farMap) _
      (farMap.contDiff.continuous.comp continuous_snd) (hm _ _)).prodMk continuous_const)
  · exact (Surface.continuous_comp false _ _ _).comp ((continuous_planeRot.comp ha.neg).prodMk
      ((Surface.continuous_comp false _ _ _).comp
        ((continuous_planeProd _ _ (hm _ _) (hm _ _)).prodMk
          ((Surface.continuous_comp false _ _ _).comp (continuous_const.prodMk
            ((Surface.continuous_comp false _ _ _).comp
              ((continuous_planeRot.comp ha).prodMk continuous_const)))))))

theorem twoNearLoop_one {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    twoNearLoop e 1 = twoNearLoop e 0 := by
  have hs : LoopTime.shrink 1 = LoopTime.shrink 0 := by
    rw [LoopTime.shrink_of_ge le_rfl, LoopTime.shrink_of_le le_rfl]
  refine twoNearHom_congr e (by rw [hs]) (by rw [hs]) ?_ ?_ _ _ <;>
    rw [LoopTime.angle_of_ge (by norm_num), LoopTime.angle_of_le (by norm_num)] <;>
    exact (planeRot_eq_id (by simp) (by simp)).trans (planeRot_eq_id (by simp) (by simp)).symm

/-- The components of `turnDiscHom S θ`. -/
def turnDiscComponent (S : Surface.{u} false) (θ : ℝ) :
    ∀ i : Fin 2, (withDisk S).2 i ⟶ (withDisk S).2 i :=
  fun i => match i with
    | 0 => 𝟙 S
    | 1 => planeRot θ

/-- The morphism of the family of a surface and a plane to itself that turns the plane about its
origin by the angle `θ`, counterclockwise for positive `θ`, and leaves the surface fixed. -/
def turnDiscHom (S : Surface.{u} false) (θ : ℝ) : withDisk S ⟶ withDisk S :=
  Fam.Hom.ofIndexed id (turnDiscComponent S θ) (fun _ => Surface.injective_forget_false_map _)
    fun _ _ hii' _ _ => Fam.sigma_mk_ne_of_fst hii'.ne _ _

/-- `γ` is the turn around the puncture: at the time `t` it attaches a disc along the plane
beside the puncture in the chart turned counterclockwise by `2πt`, the disc being turned back by
the same angle, so that it goes once round the puncture without being turned in the chart.

See more: standard notion (the loop of disc embeddings that carries a disc attached at a puncture once round it)
Convention: counterclockwise in the oriented chart at constant speed; the disc keeps its frame in the chart rather than turning with the collar; the loop is based at the attaching along `c`. -/
def IsPunctureTurn {S S' : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) (j : S' ⟶ S)
    (c : Surface.plane.{u} false ⟶ S') (hc : Surface.IsProperAtEnd c)
    (γ : Path (attachHom c hc) (attachHom c hc)) : Prop :=
  ∀ t : unitInterval, ∃ (c' : Surface.plane.{u} false ⟶ S') (hc' : Surface.IsProperAtEnd c'),
    IsPlaneBesidePuncture (planeRot (2 * Real.pi * t) ≫ e) j c' ∧
      γ t = turnDiscHom S' (-(2 * Real.pi * t)) ≫ attachHom c' hc'

/-- `x` is the 2-simplex of surfaces of the turn around the puncture: the homotopy from the
attaching of a disc along `c` to itself that the turn gives.

See more: standard notion (the 2-simplex of the nerve of surfaces given by the loop of disc embeddings that carries a disc attached at a puncture once round it)
Convention: as for the turn: counterclockwise in the oriented chart, the disc keeping its frame in it. -/
def IsPunctureTurnCell {S S' : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) (j : S' ⟶ S)
    (c : Surface.plane.{u} false ⟶ S') (x : (Mfld2Op.{u} false).1 _⦋2⦌) : Prop :=
  ∃ (hc : Surface.IsProperAtEnd c) (γ : Path (attachHom c hc) (attachHom c hc)),
    IsPunctureTurn e j c hc γ ∧ x = OperadicNerve.homotopy γ

end Mfld2Op

variable {k : Type w} [CommRing k]

open MonoidalRightAction in
/-- Let `𝔽` be factorization homology with coefficients in the braided category `A`, balanced by
some twist `θ`, and let `M` be the module category `∫_{S∘} A` of `S∘ = S ∖ {x}` on which `A`
acts by attaching discs along the plane `c` beside the puncture (`IsIntervalModuleOf`).  The
automorphisms `Γ m a` of `m ⊙ᵣ a` are the monodromy around the puncture: they are natural in
`m` and `a` and are the value of `𝔽` on the turn, which carries the attached disc once
counterclockwise round `x`.

No law of a braided module category is asked of `Γ`: later discs lie nearer the puncture, the
side opposite to that of a module at a marked point, and the quantum moment map of `∫_{S∘} A`
is made from the conjugate of `Γ` along duality (`IsConjugateAt`).

See more: bzbj-quantum-character-varieties p.29 ; bzbj-quantum-character-varieties p.20 ; bzbj-quantum-character-varieties p.5
Convention: `x` is the centre of the chart `e`; the loop is counterclockwise in it and the disc keeps its frame in it (the framing of the plane, Remark 3.6), not turning with the collar (these loops differ by the disc's twist); the braiding is the given one, `θ` the one that `𝔽` gives. -/
def IsPunctureMonodromyOf (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrTensor.PrOp.{w} k)
    {S S' : Surface.{w + 1} false} (e : Surface.plane.{w + 1} false ⟶ S) (j : S' ⟶ S)
    (c : Surface.plane.{w + 1} false ⟶ S')
    (A M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a) : Prop :=
  (∃ θ, IsIntervalModuleOf 𝔽 c A θ M) ∧
    Surface.IsPlaneBesidePuncture e j c ∧
    ∃ x, Mfld2Op.IsPunctureTurnCell e j c x ∧
      ∃ (hM : PrTensor.IsCocontinuousMultilinear k (PrTensor.PrOp.Fam.uncurry₂
          (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
        (hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
          (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)),
        𝔽.app _ x = PrTensor.PrOp.homotopy (PrTensor.PrOp.Fam.actionAutomorphism A M hM Γ hΓ)

end FactorizationHomology
