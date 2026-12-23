import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction

/-!
# Walker's disk and annulus in the gauge theory of `ℤ/n`

We compute the untwisted gauge theory `dwPre n` on the two simplest standard surfaces.  A disk
with the trivial label has a one-dimensional space.  An annulus has a one-dimensional space when
its two labels are dual to each other, and the zero space for all other labels.

We also compute the action of the Dehn twist of the annulus.  Turning each circle of radius `r`
through a fraction of its twist angle, and letting the fraction grow from `0` to `1`, gives a
homotopy from the identity to the twist.  Under it the base point of the inner circle stays put,
while the base point of the outer circle travels once around.  Hence on the annulus with outer
label `(a, b)` the twist is multiplication by `exp (2πi a b / n)`, which is not the identity
when `n = 3` and `a = b = 1`.

Finally, when a surface is capped by the disk, the glued pairs are represented by the last circle
by itself.
-/

open scoped Classical

noncomputable section

namespace DijkgraafWitten
namespace OnWalkerSurfaces

open scoped DijkgraafWitten Real
open _root_.ModularFunctor _root_.ModularFunctor.LabelSet
open _root_.ExtendedSurface
open StandardSurfaceConstruction (CapData Q annData capData A_isAnnulus D_isDisk capping_sep)

/-- What is needed to cap the `m`-th standard surface, with labels in the theory of `ℤ/3`. -/
abbrev Cap (m : ℕ) : CapData (Lab 3) Q m :=
  capData (Lab 3) m

/-- The space of the standard disk with trivial label is one-dimensional in the gauge theory of
`ℤ/m`. -/
theorem disk_one (m : ℕ) [NeZero m] :
    Module.finrank ℂ ((dwPre m).space ((Q 0).labeled fun _ => (one : Lab m))) = 1 := by
  refine (dwDisk m _ D_isDisk ((Q 0).numbering 0)).1 ?_
  rfl

/-- The space of the standard annulus in the gauge theory of `ℤ/m` has dimension one for dual
labels and dimension zero for all others. -/
theorem annulus_dim (m : ℕ) [NeZero m] (u v : Lab m) :
    (u = dual v →
        Module.finrank ℂ ((dwPre m).space ((Q 1).labeled ![u, v])) = 1) ∧
      (u ≠ dual v →
        Module.finrank ℂ ((dwPre m).space ((Q 1).labeled ![u, v])) = 0) := by
  have distinct : (Q 1).numbering 0 ≠ (Q 1).numbering 1 := fun same =>
    absurd ((Q 1).numbering.injective same) (by decide)
  have dims := dwAnnulus m ((Q 1).labeled ![u, v]) A_isAnnulus _ _ distinct
  simpa [StandardSurface.labeled] using dims

/-- The set consisting of the last circle alone meets every pair glued in capping in exactly one
circle, and contains none of the circles that are not glued. -/
theorem capC (m : ℕ) :
    (∀ c, Equiv.swap (Cap m).last (Cap m).cap c ≠ c →
      (c ∈ ({(Cap m).last} : Set _) ↔
        Equiv.swap (Cap m).last (Cap m).cap c ∉ ({(Cap m).last} : Set _))) ∧
    ∀ c ∈ ({(Cap m).last} : Set _),
      Equiv.swap (Cap m).last (Cap m).cap c ≠ c := by
  have sep := (capping_sep (Lab 3) m).1
  constructor
  · intro c moved
    obtain rfl | rfl := (Equiv.swap_apply_ne_self_iff.1 moved).2
    · simp [sep.symm]
    · simp [sep.symm]
  · intro c mem
    subst mem
    simpa using sep.symm

section Twist

open StandardSurfaceConstruction (CircLaws_h ang circ)
open StandardSurfaceConstruction.Annulus (mc21 mem_of_norm mt_eq th th_cont th_one th_q)

/-- The change of time from `stdLoop` to the loop of constant speed.  It is needed because
`stdLoop` spends a quarter, a quarter and a half of its time on the three edges of the standard
triangle. -/
def loopTime (r : unitInterval) : unitInterval :=
  ⟨min (4 * (r : ℝ) / 3) ((2 * r + 1) / 3), by
    have lower := r.2.1
    have upper := r.2.2
    constructor
    · exact le_min (by linarith) (by linarith)
    · exact min_le_iff.2 (Or.inr (by linarith))⟩

/-- The change of time `loopTime` is continuous. -/
theorem continuous_loopTime : Continuous loopTime := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- After the change of time `loopTime`, the circle run at constant speed is `stdLoop`. -/
theorem circ_stdLoop (r : unitInterval) :
    circ (stdLoop r) = Circle.exp (2 * π * loopTime r) := by
  have lower := r.2.1
  have upper := r.2.2
  have early : (r : ℝ) ≤ 1 / 2 →
      min (4 * (r : ℝ) / 3) ((2 * (r : ℝ) + 1) / 3) = 4 * (r : ℝ) / 3 :=
    fun hr => min_eq_left (by linarith)
  have angle : ang (stdLoop r) = 3 * loopTime r ∨
      ang (stdLoop r) = 0 ∧ (loopTime r : ℝ) = 1 := by
    simp only [loopTime, ang, Vertices.lc, Vertices.stdLoop_val]
    rcases le_or_gt (r : ℝ) (1 / 4) with first | later
    · left
      rw [if_pos first, early (by linarith)]
      simp [AffineMap.lineMap_apply_module] <;> ring
    have past : ¬ (r : ℝ) ≤ 1 / 4 := not_le.2 later
    rw [if_neg past]
    rcases le_or_gt (r : ℝ) (1 / 2) with second | third
    · left
      rw [if_pos second, early second]
      simp [AffineMap.lineMap_apply_module] <;> split_ifs <;> linarith
    · rw [if_neg (by linarith : ¬ (r : ℝ) ≤ 1 / 2),
        min_eq_right (show (2 * (r : ℝ) + 1) / 3 ≤ 4 * r / 3 by linarith)]
      rcases eq_or_lt_of_le upper with final | inside
      · right
        norm_num [final, AffineMap.lineMap_apply_module, Finsupp.single_apply, Fin.ext_iff]
      · left
        simp [AffineMap.lineMap_apply_module] <;> split_ifs <;> linarith
  obtain generic | ⟨closed, full⟩ := angle
  · rw [circ, generic]
    congr 1
    ring
  · simp [circ, closed, full, Circle.exp_two_pi]

/-- The standard circle has its base point at the complex number `1`. -/
theorem circ_vtx_zero :
    circ (vtx 0) = 1 := by
  have angle := CircLaws_h.2.2.1 (vtx 0) 0 rfl
  rw [circ, angle]
  simp

/-- A chosen homeomorphism in the class of the Dehn twist of the standard annulus. -/
def twistHomeo :
    Homeo (Q 1).toExtendedSurface (Q 1).toExtendedSurface :=
  annData.isTwist.choose

/-- Read in the chart, the twist rotates a point at radius `r` by the angle `th r`. -/
theorem chart_twistHomeo (z : (Q 1).carrier) :
    ((Q 1).chart (twistHomeo.toHomeomorph z) : ℂ) =
      (Q 1).chart z * (Circle.exp (th ‖((Q 1).chart z : ℂ)‖) : ℂ) := by
  have formula := annData.isTwist.choose_spec.2 z
  exact formula.trans (mt_eq _)

/-- In the model annulus the outer boundary circle has radius `1` and the inner one `1 / 4`. -/
theorem norm_modelParam (i : Fin 2) (z : Circle) :
    ‖modelParam 2 i z‖ = if i = 0 then 1 else 1 / 4 := by
  fin_cases i
  · simp [Circle.norm_coe, modelParam]
  · norm_num [modelParam, modelRadius, mc21, Circle.norm_coe]

/-- The chart takes the parametrization of a boundary circle to that of the model. -/
theorem chart_param (i : Fin 2) (z : stdPLCircle) :
    ((Q 1).chart ((Q 1).param ((Q 1).numbering i) z) : ℂ) = modelParam 2 i (circ z) := by
  rewrite [(Q 1).chart_param, StandardSurfaceConstruction.Q_circle]
  rfl

/-- Every boundary point of the annulus is a fixed point of the twist. -/
theorem twistHomeo_param (i : Fin 2) (z : stdPLCircle) :
    twistHomeo.toHomeomorph ((Q 1).param ((Q 1).numbering i) z) =
      (Q 1).param ((Q 1).numbering i) z := by
  have read :
      ((Q 1).chart (twistHomeo.toHomeomorph ((Q 1).param ((Q 1).numbering i) z)) : ℂ) =
        ((Q 1).chart ((Q 1).param ((Q 1).numbering i) z) : ℂ) := by
    rw [chart_twistHomeo, chart_param i z, norm_modelParam]
    by_cases outer : i = 0
    · subst outer
      simp [th_one]
    · rw [if_neg outer, th_q]
      simp
  exact (Q 1).chart.injective (Subtype.ext read)

/-- The annulus is preserved when the circle of radius `r` turns by `c * th r`. -/
theorem rotation_mem (z : (Q 1).carrier) (c : ℝ) :
    ((Q 1).chart z : ℂ) * (Circle.exp (c * th ‖((Q 1).chart z : ℂ)‖) : ℂ) ∈ modelSurface 2 := by
  have mem : ((Q 1).chart z : ℂ) ∈ modelSurface 2 := ((Q 1).chart z).2
  have outside := mem.2 1 (by simp)
  norm_num [mc21, modelRadius] at outside
  have size (θ : ℝ) :
      ‖((Q 1).chart z : ℂ) * (Circle.exp θ : ℂ)‖ = ‖((Q 1).chart z : ℂ)‖ := by
    rw [norm_mul, Circle.norm_coe, mul_one]
  apply mem_of_norm <;> rw [size]
  · exact mem.1
  · linarith

/-- The homotopy from the identity to the twist through partial rotations. -/
def rotation :
    (ContinuousMap.id (Q 1).carrier).Homotopy
      (homC twistHomeo.toHomeomorph) where
  toFun y := (Q 1).chart.symm ⟨_, rotation_mem y.2 y.1⟩
  continuous_toFun := by
    have point : Continuous fun y : unitInterval × (Q 1).carrier => ((Q 1).chart y.2 : ℂ) := by
      fun_prop
    have angle : Continuous fun y : unitInterval × (Q 1).carrier =>
        (y.1 : ℝ) * th ‖((Q 1).chart y.2 : ℂ)‖ :=
      (continuous_subtype_val.comp continuous_fst).mul (th_cont.comp point.norm)
    refine (Q 1).chart.symm.continuous.comp <| Continuous.subtype_mk ?_ _
    exact point.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp angle))
  map_zero_left z := by simp
  map_one_left z := by
    refine (Q 1).chart.injective ?_
    refine Subtype.ext ?_
    simp [homC, chart_twistHomeo]

/-- Points of the inner circle are at rest during the homotopy `rotation`. -/
theorem rotation_inner (z : stdPLCircle) (c : unitInterval) :
    rotation (c, (Q 1).param ((Q 1).numbering 1) z) = (Q 1).param ((Q 1).numbering 1) z := by
  refine (Q 1).chart.injective ?_
  refine Subtype.ext ?_
  change ((Q 1).chart ((Q 1).chart.symm _) : ℂ) = _
  rw [Homeomorph.apply_symm_apply]
  change ((Q 1).chart ((Q 1).param ((Q 1).numbering 1) z) : ℂ) *
    (Circle.exp ((c : ℝ) * th ‖((Q 1).chart ((Q 1).param ((Q 1).numbering 1) z) : ℂ)‖) : ℂ) = _
  rw [chart_param, norm_modelParam]
  rw [if_neg (by decide), th_q]
  simp

variable {m : ℕ}

/-- The track of the outer base point under `rotation` has the holonomy of the outer circle. -/
theorem ev_rotation_outer (cyc : Coc (ZMod m) (Q 1).carrier) :
    ev cyc (rotation.evalAt (bp (Q 1).toExtendedSurface ((Q 1).numbering 0))) =
      hol (Q 1).toExtendedSurface ((Q 1).numbering 0) cyc := by
  have start : loopTime 0 = 0 := by
    refine Subtype.ext ?_
    change min (4 * (0 : ℝ) / 3) ((2 * 0 + 1) / 3) = 0
    norm_num
  have finish : loopTime 1 = 1 := by
    refine Subtype.ext ?_
    change min (4 * (1 : ℝ) / 3) ((2 * 1 + 1) / 3) = 1
    norm_num
  set track := rotation.evalAt (bp (Q 1).toExtendedSurface ((Q 1).numbering 0))
  set edge := paramC (Q 1).toExtendedSurface ((Q 1).numbering 0)
  have edge_apply : ∀ z, edge z = (Q 1).param ((Q 1).numbering 0) z :=
    fun z => paramC_apply surfTop _ _ z
  have same : track.reparam loopTime continuous_loopTime start finish =
      (stdLoop.map edge.continuous).cast (edge_apply _).symm
        ((twistHomeo_param 0 _).trans (edge_apply _).symm) := by
    ext r
    change rotation (loopTime r, _) = edge (stdLoop r)
    rw [edge_apply]
    refine (Q 1).chart.injective ?_
    refine Subtype.ext ?_
    change ((Q 1).chart ((Q 1).chart.symm _) : ℂ) = _
    rw [Homeomorph.apply_symm_apply, chart_param, circ_stdLoop r]
    simp [modelParam, bp, mul_comm, th_one, chart_param, circ_vtx_zero]
  rw [ev_homotopic cyc ⟨Path.Homotopy.reparam track loopTime continuous_loopTime start finish⟩,
    same]
  exact ev_cast cyc _ _ _

/-- On the space of the annulus labelled by `c` and `dual c`, the twist acts as the scalar
`exp (2πi c₁ c₂ / m)`. -/
theorem apply_pull_twistHomeo [NeZero m] (c : Lab m)
    {f : Coc (ZMod m) (Q 1).carrier → ℂ} (hf : IsV m ((Q 1).labeled ![c, dual c]) f)
    (cyc : Coc (ZMod m) (Q 1).carrier) :
    f (pull (homC twistHomeo.toHomeomorph) cyc) = chi m c.2 c.1 * f cyc := by
  have labels (i : Fin 2) :
      ((Q 1).labeled ![c, dual c]).label ((Q 1).numbering i) = ![c, dual c] i := by
    simp [StandardSurface.labeled]
  rw [← homotopyInv (ZMod m) _ _ _ _ rotation cyc, pull_id]
  refine (hf.equiv cyc _).trans ?_
  rcases eq_or_ne (hol (Q 1).toExtendedSurface ((Q 1).numbering 0) cyc) c.1 with flux | flux
  · congr 1
    change ∏ᶠ e : (Q 1).boundaryIndex, chi m (((Q 1).labeled ![c, dual c]).label e).2
      (ev cyc (rotation.evalAt (bp (Q 1).toExtendedSurface e))) = _
    rw [← finprod_comp_equiv (Q 1).numbering,
      finprod_eq_prod_of_fintype, Fin.prod_univ_two,
      labels, labels, ev_rotation_outer, flux,
      ev_const cyc (rotation.evalAt (bp _ ((Q 1).numbering 1))) fun r => rotation_inner _ r,
      chi_zero, mul_one]
    rfl
  · -- a cocycle with the wrong holonomy lies outside the support, so both sides vanish
    rw [hf.supp cyc ((Q 1).numbering 0) fun h => flux (h.trans (congrArg Prod.fst (labels 0))),
      mul_zero, mul_zero]

/-- The standard annulus labelled by `(1, 1)` outside and the dual label inside, for `ℤ/3`. -/
def labeledSurface :
    LabeledExtendedSurface (Lab 3) :=
  (Q 1).labeled
    ![(1, 1), dual (1, 1)]

/-- The Dehn twist, regarded as a morphism from `labeledSurface` to itself. -/
def twistMorphism :
    labeledSurface.Hom labeledSurface :=
  (Q 1).labeledHom
    (MappingClass.toMappingClassGroup annData.twist) 1
    ⟨twistHomeo,
      annData.isTwist.choose_spec.1, twistHomeo_param⟩
    (fun _ => rfl)

/-- This Dehn twist acts nontrivially in the gauge theory of `ℤ/3`: on the line of the annulus it
is multiplication by a primitive cube root of unity. -/
theorem twist_ne_id :
    (dwPre 3).map twistMorphism ≠ LinearEquiv.refl ℂ _ := by
  intro trivial_action
  have scalar : chi 3 1 1 ≠ 1 := by
    intro h1
    exact absurd (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))
      (by decide)
  have inhabited_line : Nontrivial
      ((dwPre 3).space ((Q 1).labeled ![((1, 1) : Lab 3), dual (1, 1)])) := by
    have dim_one := (annulus_dim 3 (1, 1) (dual (1, 1))).1 rfl
    exact Module.nontrivial_of_finrank_eq_succ (n := 0) dim_one
  obtain ⟨u, nonzero⟩ := exists_ne (0 :
    (dwPre 3).space ((Q 1).labeled ![((1, 1) : Lab 3), dual (1, 1)]))
  have fixed : (dwPre 3).map twistMorphism u = u := by
    rw [trivial_action]
    rfl
  refine nonzero (Subtype.ext (funext fun cyc => ?_))
  have pulled := congrFun
    (PreFunctor.map_coe 3 (mapMem 3) (isoInv 3) (vspFinite 3) twistMorphism u twistHomeo
      annData.isTwist.choose_spec.1) cyc
  have scaled : u.1 cyc = chi 3 1 1 * u.1 cyc :=
    ((congrFun (congrArg Subtype.val fixed) cyc).symm.trans pulled).trans
      (apply_pull_twistHomeo (1, 1) u.2 cyc)
  exact by_contra fun value => scalar ((mul_eq_right₀ value).1 scaled.symm)

end Twist

end OnWalkerSurfaces
end DijkgraafWitten
