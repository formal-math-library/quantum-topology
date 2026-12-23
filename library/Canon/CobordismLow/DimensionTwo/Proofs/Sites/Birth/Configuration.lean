import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepParts
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoxes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Exchange
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Evaluation
import Canon.CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence

/-!
# The configurations of the two pair steps

The standard cubic `(X ^ 3 - 3 X) / 2` on the intervals of a pair configuration gives a map out of
the configuration in families of aligned frames and labels: the lower critical point lies in the
right box of the lower slab and the upper one in the left box of the upper slab.  Over the data
outside the upper left box only the lower point is left.  The long box extends over the interval
of parameters through one birth to boxes without critical points, and its boundary has none
throughout.  With the rotated frames over the directions these are the configurations of the
births of indices zero and one, and with four frames those of the births of indices one and two.

## Main definitions

* `CobordismLow.Sites.PairData P ε`: frames and labels aligned with every fold; `rotatedFrames`,
  `signFrames`.
* `CobordismLow.Sites.PairData.pairMap`, `bendCylinder`: the configuration and the path of long
  boxes.
* `CobordismLow.Sites.birthZeroOnePair`, `birthZeroOneOld`, `birthOneTwoPair`, `birthOneTwoOld`.

## Main results

* `CobordismLow.Sites.PairData.pairMap_mem_criticalSub`, `pairOld_mem_criticalSub`: the classes
  of the configuration.
* `CobordismLow.Sites.PairData.bendCylinder_mem_singleSub`, `bendEnd_mem_noCriticalSub`,
  `bendBoundary_mem_noCriticalSub`: those of the path.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (pairIndex unitIndex vertexMap labelMap)
open scoped ContDiff

noncomputable section

namespace CobordismLow.Sites

/-- The simplices of a space on extended simplices, read on topological simplices. -/
def stdReading (X : Type) [TopologicalSpace X] :
    DimensionOne.SimplexReading (ContinuousMap.yonedaPresheaf extSimplexTop X) X where
  read _ u := stdRestrict u
  read_map _ _ f u := stdRestrict_map u f.unop

/-! ### Maps out of indices into fold models -/

section Fold

variable {k : Fin 2 → SimplexCategory}

/-- The colour of a map out of an index with one label. -/
def colour {d : Local.Index 2} (z : Local.Index.mk 1 k ⟶ d) :
    Option (Fin (Bridge.toCanonGamma.obj d.1).card) :=
  finSuccEquiv d.1 (labelMap (m := d.1) (a := d.2) z (Fin.succ (0 : Fin 1)))

/-- A map has a colour exactly when it keeps the label. -/
theorem isSome_colour_iff {d : Local.Index 2} (z : Local.Index.mk 1 k ⟶ d) :
    (colour z).isSome ↔ (0 : Fin 1) ∈ (Local.face z).2 := by
  refine Iff.trans ?_ (Local.mem_labels (f := z)).symm
  show (finSuccEquiv d.1 (labelMap (m := d.1) (a := d.2) z (Fin.succ (0 : Fin 1)))).isSome ↔ _
  generalize labelMap (m := d.1) (a := d.2) z (Fin.succ (0 : Fin 1)) = x
  cases x using Fin.cases with
  | zero =>
    rw [finSuccEquiv_zero]
    exact iff_of_false Bool.false_ne_true fun h ↦ h rfl
  | succ j =>
    rw [finSuccEquiv_succ]
    exact iff_of_true rfl (Fin.succ_ne_zero j)

/-- The colour of a composite. -/
theorem colour_comp {d d' : Local.Index 2} (z : Local.Index.mk 1 k ⟶ d) (g : d ⟶ d') :
    colour (z ≫ g) = (colour z).bind (Bridge.toCanonGamma.map g.1).toFun := by
  change finSuccEquiv _ (g.1.hom.toFun (labelMap (m := d.1) (a := d.2) z (Fin.succ (0 : Fin 1)))) =
    (finSuccEquiv _ (labelMap (m := d.1) (a := d.2) z (Fin.succ (0 : Fin 1)))).bind
      (fun j ↦ finSuccEquiv _ (g.1.hom.toFun j.succ))
  generalize labelMap (m := d.1) (a := d.2) z (Fin.succ (0 : Fin 1)) = x
  cases x using Fin.cases with
  | zero =>
    rw [finSuccEquiv_zero]
    exact (congrArg (finSuccEquiv _) g.1.hom.map_point).trans finSuccEquiv_zero
  | succ j =>
    rw [finSuccEquiv_succ]
    rfl

/-- An inert map keeping the label keeps the colour. -/
theorem colour_faceHom_comp {q : Fin 2 → SimplexCategory} {d : Local.Index 2}
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1)) (z : Local.Index.mk 1 q ⟶ d) :
    colour (Local.faceHom v (Function.Embedding.refl (Fin 1)) ≫ z) = colour z :=
  congrArg (finSuccEquiv _) (Local.labelMap_faceHom_comp v (Function.Embedding.refl (Fin 1)) z 0)

variable {P : Type} [TopologicalSpace P]

/-- The intervals of the image of a grid under a map out of its index. -/
abbrev faceGrid (D : MovingGrid P fun r ↦ (k r).len) {d : Local.Index 2}
    (z : Local.Index.mk 1 k ⟶ d) : MovingGrid P fun r ↦ (d.2.unop r).len :=
  D.reindex fun r ↦ vertexMap z r

variable {D : MovingGrid P fun r ↦ (k r).len} {μ : ℝ × P → ℝ} {ε : ℝ}
  {F : C((Fin 2 → ℝ) × P, Fin 2 → Fin 2 → ℝ)} {tag : C((Fin 2 → ℝ) × P, ℝ × ℝ)}

variable [T2Space P] {X : Local.Diagram 2} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    IsFoldModel (faceGrid (k := k) D ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) μ ε F
      (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) (tag)

omit [T2Space P] in
/-- Equal maps give equal intervals and colours, so equal families. -/
theorem labelled_eq_of_eq [T2Space P] {d : Local.Index 2} {z z' : Local.Index.mk 1 k ⟶ d}
    (h : IsFoldModel (faceGrid D z) μ ε F (colour z))
    (h' : IsFoldModel (faceGrid D z') μ ε F (colour z')) (e : z = z') {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    h.labelled tag.continuous.continuousOn g = h'.labelled tag.continuous.continuousOn g := by
  subst e
  rfl

/-- The families of composites are the images of the families. -/
theorem reindex_labelled_eq {d d' : Local.Index 2} (z : Local.Index.mk 1 k ⟶ d) (g : d ⟶ d')
    (h : IsFoldModel (faceGrid D z) μ ε F (colour z))
    (h' : IsFoldModel (faceGrid D (z ≫ g)) μ ε F (colour (z ≫ g))) {a : SimplexCategory}
    (w : C(Canon.TopologicalSimplex a.len, P)) :
    (h.labelled tag.continuous.continuousOn w).reindex (Bridge.toCanonGamma.map g.1).toFun
        (fun i ↦ (g.2.unop i).toOrderHom) (𝟙 a) =
      h'.labelled tag.continuous.continuousOn w :=
  (h.reindex_labelled tag.continuous.continuousOn w _ _ (colour_comp z g ▸ h')).trans
    (IsFoldModel.labelled_congr _ _ w h' _ w (colour_comp z g).symm rfl (fun _ _ ↦ rfl)
      fun _ _ _ ↦ ⟨rfl, rfl⟩)

/-- The map of diagrams given by a fold model on a grid, over the maps out of the index with
valid intervals. -/
def foldMap : X ⋙ tensorRight S ⟶ Opens.fieldBord labelType where
  app d :=
    { app := fun l ↦ ↾fun y ↦
        ((hρ y.1).labelled tag.continuous.continuousOn (Rd.read y.2) (a := l.unop) :)
      naturality := fun l l' f ↦ by
        ext y
        refine Eq.trans ?_
          ((hρ y.1).isPlaced.labelled_comp_map (tag := fun _ ↦ tag)
            (fun _ ↦ tag.continuous.continuousOn) (Rd.read y.2) f.unop)
        refine (labelled_eq_of_eq tag (hρ ((X.obj d).map f y.1)) (hρ y.1) ?_ _).trans ?_
        · exact NatTrans.naturality_apply (ρ.app d) f y.1
        · exact congrArg (fun g ↦ (hρ y.1).labelled tag.continuous.continuousOn g)
            (Rd.read_map f y.2) }
  naturality d d' g := by
    ext l y
    refine Eq.trans ?_ (Opens.fieldBord_map_apply g _).symm
    have e : ((ρ.app d').app l ((X.map g).app l y.1) : Local.Index.mk 1 k ⟶ d') =
        ((ρ.app d).app l y.1 : Local.Index.mk 1 k ⟶ d) ≫ g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality g) l) y.1
    exact (labelled_eq_of_eq tag (hρ ((X.map g).app l y.1)) (e ▸ hρ ((X.map g).app l y.1))
      e _).trans
      (reindex_labelled_eq tag _ g (hρ y.1) _ _).symm

/-- A member of the map of a fold model is the labelled family. -/
theorem foldMap_app {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((X ⋙ tensorRight S).obj d).obj l) :
    (((foldMap tag ρ hρ Rd).app d).app l y :
      StructuredFamily (fieldStructure labelType) _ _ _) =
      (hρ y.1).labelled tag.continuous.continuousOn (Rd.read y.2) (a := l.unop) :=
  rfl

end Fold

section Numbers

/-- The critical values along the fold of the configuration: the standard cubic at `t = 0`, a birth
at `t = 1 / 2`, without critical points afterwards. -/
def pairProfile (t X : ℝ) : ℝ := X ^ 3 / 2 - 3 * (1 - 2 * t) * X / 2

/-- The first derivative of the profile. -/
theorem hasDerivAt_pairProfile (t X : ℝ) :
    HasDerivAt (pairProfile t) (3 * X ^ 2 / 2 - 3 * (1 - 2 * t) / 2) X :=
  (((hasDerivAt_pow 3 X).div_const 2).sub
    (((hasDerivAt_id X).const_mul (3 * (1 - 2 * t))).div_const 2)).congr_deriv (by norm_num)

/-- The derivatives of the profile. -/
theorem iteratedDeriv_pairProfile (t X : ℝ) :
    deriv (pairProfile t) X = 3 * X ^ 2 / 2 - 3 * (1 - 2 * t) / 2 ∧
      iteratedDeriv 2 (pairProfile t) X = 3 * X ∧ iteratedDeriv 3 (pairProfile t) X = 3 := by
  have h₁ : deriv (pairProfile t) = fun X ↦ 3 * X ^ 2 / 2 - 3 * (1 - 2 * t) / 2 :=
    funext fun X ↦ (hasDerivAt_pairProfile t X).deriv
  have h₂ : deriv (fun X : ℝ ↦ 3 * X ^ 2 / 2 - 3 * (1 - 2 * t) / 2) = fun X ↦ 3 * X :=
    funext fun X ↦ ((((hasDerivAt_pow 2 X).const_mul 3).div_const 2).sub_const
      (3 * (1 - 2 * t) / 2)).deriv.trans (by norm_num; ring)
  have h₃ : deriv (fun X : ℝ ↦ 3 * X) X = 3 := by
    simp
  refine ⟨congrFun h₁ X, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h₁, h₂]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₁, h₂]
    exact h₃

variable {t X : ℝ}

/-- The critical values lie between minus one and one. -/
theorem pairProfile_critical (h0 : 0 ≤ t) (h : deriv (pairProfile t) X = 0) :
    |pairProfile t X| ≤ 1 ∧ |X| ≤ 1 := by
  rw [(iteratedDeriv_pairProfile t X).1] at h
  have hX : |X| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨h₁, h₂⟩ := abs_le.1 hX
  refine ⟨?_, hX⟩
  rw [show pairProfile t X = -X ^ 3 by rw [pairProfile]; linear_combination X * h, abs_neg, abs_pow]
  exact pow_le_one₀ (abs_nonneg X) hX

/-- The standard cubic is critical at one and at minus one. -/
theorem pairProfile_zero_critical (h : deriv (pairProfile 0) X = 0) :
    (X = 1 ∧ pairProfile 0 X = -1) ∨ (X = -1 ∧ pairProfile 0 X = 1) := by
  rw [(iteratedDeriv_pairProfile 0 X).1] at h
  have hX : X ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.1 hX with rfl | rfl <;> norm_num [pairProfile]

/-- Over the left outer interval the profile lies below the intervals. -/
theorem pairProfile_left (h0 : 0 ≤ t) (h2 : X ≤ -3) : pairProfile t X ≤ -3 := by
  rw [pairProfile]
  nlinarith [mul_nonneg h0 (neg_nonneg.2 (h2.trans (by norm_num : (-3 : ℝ) ≤ 0))),
    mul_nonneg (sub_nonneg.2 h2) (sq_nonneg X), mul_self_nonneg (X + 3)]

/-- Over the right outer interval the profile lies above the intervals. -/
theorem pairProfile_right (h0 : 0 ≤ t) (h1 : 3 ≤ X) : 3 ≤ pairProfile t X := by
  rw [pairProfile]
  nlinarith [mul_nonneg h0 (le_trans (by norm_num : (0 : ℝ) ≤ 3) h1),
    mul_nonneg (sub_nonneg.2 h1) (sq_nonneg X), mul_self_nonneg (X - 3)]

/-- Over the first cut the standard cubic lies above the middle level, below the upper one. -/
theorem pairProfile_cut_left (h1 : -5 / 8 ≤ X) (h2 : X ≤ -3 / 8) :
    1 / 8 < pairProfile 0 X ∧ pairProfile 0 X < 2 := by
  rw [pairProfile]
  constructor <;> nlinarith [mul_self_nonneg X, mul_self_nonneg (X + 1)]

/-- Over the second cut the standard cubic lies below the middle level, above the lower one. -/
theorem pairProfile_cut_right (h1 : -1 / 32 ≤ X) (h2 : X ≤ -1 / 64) :
    -2 < pairProfile 0 X ∧ pairProfile 0 X < 1 / 16 := by
  rw [pairProfile]
  constructor <;> nlinarith [mul_self_nonneg X, mul_self_nonneg (X + 1)]

end Numbers

/-! ### The grids and the data -/

variable {P : Type} [TopologicalSpace P]

/-- Four numbers in increasing order are monotone. -/
theorem monotone_quad {u v w x : ℝ} (h : u ≤ v) (h' : v ≤ w) (h'' : w ≤ x) :
    Monotone ![u, v, w, x] :=
  monotone_vecCons.2 ⟨h, Exchange.monotone_triple h' h''⟩

/-- The intervals of the configuration. -/
def pairGrid (P : Type) [TopologicalSpace P] : MovingGrid P fun r ↦ (pairIndex r).len :=
  Exchange.boxGrid P
    (fun d ↦ match d with
      | 0 => (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ)
      | 1 => (![-3, 1 / 16, 2] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ)
      | 1 => (![-2, 1 / 8, 3] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => fun j : Fin 4 ↦ by fin_cases j <;> norm_num
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Exchange.monotone_triple (by norm_num) (by norm_num))

/-- The intervals of the long box. -/
def longGrid (P : Type) [TopologicalSpace P] : MovingGrid P fun r ↦ (unitIndex r).len :=
  (pairGrid P).reindex fun r ↦ (Local.longVertices r).toOrderHom

/-- A continuous family of frames and labels aligned with every fold of sign `ε`. -/
structure PairData (P : Type) [TopologicalSpace P] (ε : ℝ) where
  /-- The sign does not vanish. -/
  ne_zero : ε ≠ 0
  /-- The frame, constant on each member. -/
  frame : C(P, Fin 2 → Fin 2 → ℝ)
  /-- The label. -/
  label : C(P, ℝ × ℝ)
  /-- They are aligned with every fold. -/
  aligned : ∀ p c, IsAligned ε c (frame p) (label p)

namespace PairData

variable {ε : ℝ} (A : PairData P ε)

/-- The frames on the points of the members. -/
def frameAt : C((Fin 2 → ℝ) × P, Fin 2 → Fin 2 → ℝ) :=
  A.frame.comp ⟨Prod.snd, continuous_snd⟩

/-- The labels on the points of the members. -/
def labelAt : C((Fin 2 → ℝ) × P, ℝ × ℝ) :=
  A.label.comp ⟨Prod.snd, continuous_snd⟩

/-- The frames on the points of the path of long boxes. -/
def bendFrameAt : C((Fin 2 → ℝ) × (P × unitInterval), Fin 2 → Fin 2 → ℝ) :=
  A.frame.comp ⟨fun q ↦ q.2.1, continuous_fst.comp continuous_snd⟩

/-- The labels on the points of the path of long boxes. -/
def bendLabelAt : C((Fin 2 → ℝ) × (P × unitInterval), ℝ × ℝ) :=
  A.label.comp ⟨fun q ↦ q.2.1, continuous_fst.comp continuous_snd⟩

/-- The standard cubic gives fold models on all faces of the configuration. -/
theorem isFoldModel_pair {d : Local.Index 2} (z : Local.Index.mk 1 pairIndex ⟶ d)
    (hz : Local.face z ∈ Local.pairRegion) :
    IsFoldModel (faceGrid (pairGrid P) z) (fun q ↦ pairProfile 0 q.1) ε A.frameAt (colour z) where
  ne_zero := A.ne_zero
  smooth := IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)
  continuousOn_frame := A.frameAt.continuous.continuousOn
  frame_indep q _ := linearIndependent_of_frameDet (A.aligned q.2 0).1
  first hsome s X j ht hX := by
    obtain ⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩ := hz
    have hl := (isSome_colour_iff z).1 hsome
    have hμ : pairProfile 0 X ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (vertexMap z 1 0))
        ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (vertexMap z 1 (Fin.last _))) := ht 1
    have hX' : X ∈ Icc ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (vertexMap z 0 j))
        ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (vertexMap z 0 j)) := hX
    have hc : vertexMap z 0 j ∈ (Local.face z).1 0 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have ha : vertexMap z 1 0 ∈ (Local.face z).1 1 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hb : vertexMap z 1 (Fin.last _) ∈ (Local.face z).1 1 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hab := (vertexMap z 1).monotone (Fin.zero_le (Fin.last _))
    generalize vertexMap z 0 j = c at hX' hc
    generalize vertexMap z 1 0 = a at hμ ha hab
    generalize vertexMap z 1 (Fin.last _) = b at hμ hb hab
    have no : ∀ {u : Fin 4} {v w : Fin 3}, c = u → a = v → b = w →
        Local.face z ∈ Local.avoiding (k := pairIndex) ({u} : Finset (Fin 4))
          ({v, w} : Finset (Fin 3)) → False := by
      rintro u v w rfl rfl rfl h
      exact h ⟨hl, Finset.singleton_subset_iff.2 hc,
        Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)⟩
    change Fin 4 at c
    change Fin 3 at a b
    fin_cases c
    · have := pairProfile_left le_rfl hX'.2
      fin_cases a <;> simp at hμ <;> linarith [hμ.1]
    · have := pairProfile_cut_left hX'.1 hX'.2
      fin_cases a <;> fin_cases b <;> simp at hμ <;>
        first
          | linarith [hμ.1, hμ.2, this.1, this.2]
          | exact absurd hab (by decide)
          | exact no rfl rfl rfl g₃
          | exact no rfl rfl rfl g₄
    · have := pairProfile_cut_right hX'.1 hX'.2
      fin_cases a <;> fin_cases b <;> simp at hμ <;>
        first
          | linarith [hμ.1, hμ.2, this.1, this.2]
          | exact absurd hab (by decide)
          | exact no rfl rfl rfl g₁
          | exact no rfl rfl rfl g₂
    · have := pairProfile_right le_rfl hX'.1
      fin_cases b <;> simp at hμ <;> linarith [hμ.2]
  last _ s X j _ hd hI := by
    have hI' : pairProfile 0 X ∈ Icc ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (vertexMap z 1 j))
        ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (vertexMap z 1 j)) := hI
    generalize vertexMap z 1 j = a at hI'
    change Fin 3 at a
    rcases pairProfile_zero_critical hd with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hI' <;>
      fin_cases a <;> simp at hI' <;> linarith [hI'.1, hI'.2]

/-- The profiles give fold models on all faces of the long box, through the birth. -/
theorem isFoldModel_bend {d : Local.Index 2} (z : Local.Index.mk 1 unitIndex ⟶ d) :
    IsFoldModel (faceGrid (longGrid (P × unitInterval)) z) (fun q ↦ pairProfile q.2.2 q.1) ε
      A.bendFrameAt (colour z) where
  ne_zero := A.ne_zero
  smooth := IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 z.1)
    (by unfold pairProfile; fun_prop) (φ := fun p : P × unitInterval ↦ (p.2 : ℝ))
    (continuous_subtype_val.comp continuous_snd) univ
  continuousOn_frame := A.bendFrameAt.continuous.continuousOn
  frame_indep q _ := linearIndependent_of_frameDet (A.aligned q.2.1 0).1
  first _ s X j ht hX := by
    have hμ : pairProfile s.2 X ∈
        Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) (vertexMap z 1 0)))
          ((![-2, 1 / 8, 3] : Fin 3 → ℝ)
            ((![0, 2] : Fin 2 → Fin 3) (vertexMap z 1 (Fin.last _)))) := ht 1
    have hX' : X ∈
        Icc ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) ((![0, 3] : Fin 2 → Fin 4) (vertexMap z 0 j)))
          ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) ((![0, 3] : Fin 2 → Fin 4) (vertexMap z 0 j))) :=
      hX
    generalize vertexMap z 0 j = c at hX'
    generalize vertexMap z 1 0 = a at hμ
    generalize vertexMap z 1 (Fin.last _) = b at hμ
    change Fin 2 at c a b
    fin_cases c
    · have := pairProfile_left s.2.2.1 hX'.2
      fin_cases a <;>
        simp at hμ <;>
        linarith [hμ.1]
    · have := pairProfile_right s.2.2.1 hX'.1
      fin_cases b <;>
        simp at hμ <;>
        linarith [hμ.2]
  last _ s X j _ hd hI := by
    have hI' : pairProfile s.2 X ∈
        Icc ((![-3, 1 / 16, 2] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) (vertexMap z 1 j)))
          ((![-2, 1 / 8, 3] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) (vertexMap z 1 j))) := hI
    generalize vertexMap z 1 j = a at hI'
    change Fin 2 at a
    obtain ⟨h₁, h₂⟩ := abs_le.1 (pairProfile_critical s.2.2.1 hd).1
    fin_cases a <;>
      simp at hI' <;>
      linarith [hI'.1, hI'.2]

variable [T2Space P] {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The configuration of a pair step.** -/
def pairMap : (Local.part Local.pairRegion).toDiagram ⋙ tensorRight S ⟶
    Opens.fieldBord labelType :=
  foldMap A.labelAt (Local.part Local.pairRegion).ι (fun x ↦ A.isFoldModel_pair x.1 x.2) Rd

/-- **The long boxes along the interval through one birth.** -/
def bendCylinder : (Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
    Opens.fieldBord labelType :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (tensorRightTensor S Δ[1]).inv ≫
    foldMap A.bendLabelAt (𝟙 _) (fun x ↦ A.isFoldModel_bend x) Rd.cylinder

/-- A member of the path of long boxes. -/
theorem bendCylinder_app {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙
      tensorRight Δ[1]).obj d).obj l) :
    (((A.bendCylinder Rd).app d).app l z : StructuredFamily (fieldStructure labelType) _ _ _) =
      (A.isFoldModel_bend z.1.1).labelled A.bendLabelAt.continuous.continuousOn
        ((Rd.read z.1.2).prodMk (edgeParam z.2)) (a := l.unop) :=
  rfl

/-- The profiles have positive third derivative. -/
theorem hasPositiveThird_pairProfile (t : ℝ) : HasPositiveThird (pairProfile t) := fun X ↦ by
  rw [(iteratedDeriv_pairProfile t X).2.2]
  norm_num

/-! ### The ends and the classes -/

section Classes

open CobordismLow.DimensionTwo.Generation (noCriticalSub)

variable {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} {Q : CriticalData → Prop}

/-- The members of the path have the form of a birth. -/
theorem isBirthForm_bendCylinder
    (z : (((Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙
      tensorRight Δ[1]).obj d).obj l) :
    IsBirthForm ε
      (((A.bendCylinder Rd).app d).app l z :
        StructuredFamily (fieldStructure labelType) _ _ _) univ :=
  (A.isFoldModel_bend z.1.1).isBirthForm
    A.bendLabelAt.continuous.continuousOn ((Rd.read z.1.2).prodMk (edgeParam z.2))
     (fun s ↦ hasPositiveThird_pairProfile s.2)
    fun q _ ↦ A.aligned q.2.1 _

/-- The path of long boxes lies in the step of its births. -/
theorem bendCylinder_mem_singleSub {Q₀ : CriticalData → Prop}
    (hG : Tower.IsPartProperty (stepPart Q Q₀ (IsBirthForm ε))) (hQ : IsKernelDetermined Q)
    (h : ∀ c κ M a J, IsAligned ε c M a → 0 < κ → IsFoldData ε c κ M a J → Q J)
    (z : (((Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙
      tensorRight Δ[1]).obj d).obj l) :
    (Tower.singleSub hG).Mem (((A.bendCylinder Rd).app d).app l z) :=
  ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun _ ↦ ⟨mem_univ _,
    fun _ hp ↦ (A.isBirthForm_bendCylinder Rd z).isCriticalIn hQ h hp,
    Or.inr (A.isBirthForm_bendCylinder Rd z)⟩⟩

/-- **The end of the path has no critical points.** -/
theorem bendEnd_mem_noCriticalSub
    (t : ((Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l) :
    noCriticalSub.Mem (((Local.DiagonalCylinder.finish _ ≫ A.bendCylinder Rd).app d).app l t) := by
  refine (A.isFoldModel_bend t.1).hasCriticalPointsIn A.bendLabelAt.continuous.continuousOn
    ((Rd.read t.2).prodMk (edgeParam ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app l t).2))
    (isKernelDetermined_of_forall (Q := fun _ ↦ False) fun _ _ _ _ _ h ↦ h)
    (fun q _ ↦ (A.aligned q.2.1 0).1) fun _ s X _ hd ↦ absurd hd ?_
  show deriv (pairProfile (edgeParam ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app l t).2 s : ℝ)) X ≠ 0
  rw [(iteratedDeriv_pairProfile _ X).1, edgeParam_ι₁]
  nlinarith

/-- **The boundary of the path has no critical points.** -/
theorem bendBoundary_mem_noCriticalSub
    {z : (((Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S) ⋙
      tensorRight Δ[1]).obj d).obj l}
    (hz : (Local.part (Local.boundary 1 unitIndex)).Mem z.1.1) :
    noCriticalSub.Mem (((A.bendCylinder Rd).app d).app l z) := by
  refine (A.isFoldModel_bend z.1.1).hasCriticalPointsIn
    A.bendLabelAt.continuous.continuousOn ((Rd.read z.1.2).prodMk (edgeParam z.2))
    (isKernelDetermined_of_forall (Q := fun _ ↦ False) fun _ _ _ _ _ h ↦ h)
    (fun q _ ↦ (A.aligned q.2.1 0).1) fun hs s X ht hd ↦ absurd hd fun hd ↦ ?_
  have hl := (isSome_colour_iff z.1.1).1 hs
  obtain ⟨r, hr⟩ : ∃ r, vertexMap (d := d) z.1.1 r 0 = vertexMap z.1.1 r (Fin.last _) := by
    by_contra hne
    simp only [not_exists] at hne
    refine hz (Prod.ext (funext fun r ↦ Finset.eq_univ_of_forall fun x ↦ ?_)
      (Finset.eq_univ_of_forall fun β ↦ Subsingleton.elim 0 β ▸ hl))
    have hlt := lt_of_le_of_ne ((vertexMap (d := d) z.1.1 r).monotone (Fin.zero_le (Fin.last _)))
      (hne r)
    change Fin 2 at x
    have e : (unitIndex r).len = 1 := rfl
    have hx : x = vertexMap z.1.1 r 0 ∨ x = vertexMap z.1.1 r (Fin.last _) := by omega
    rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨h₀, h₁⟩ := pairProfile_critical (edgeParam z.2 s).2.1 hd
  match r, hr with
  | 0, hr =>
    have ht₀ : X ∈
        Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ)
            ((![0, 3] : Fin 2 → Fin 4) (vertexMap z.1.1 0 0)))
          ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ)
            ((![0, 3] : Fin 2 → Fin 4) (vertexMap z.1.1 0 (Fin.last _)))) := ht 0
    obtain ⟨e₁, e₂⟩ := abs_le.1 h₁
    rw [← hr] at ht₀
    generalize vertexMap (d := d) z.1.1 0 0 = a at ht₀
    change Fin 2 at a
    fin_cases a <;> simp at ht₀ <;> linarith [ht₀.1, ht₀.2]
  | 1, hr =>
    have ht₁ : pairProfile (edgeParam z.2 s) X ∈
        Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) (vertexMap z.1.1 1 0)))
          ((![-2, 1 / 8, 3] : Fin 3 → ℝ)
            ((![0, 2] : Fin 2 → Fin 3) (vertexMap z.1.1 1 (Fin.last _)))) := ht 1
    obtain ⟨e₁, e₂⟩ := abs_le.1 h₀
    rw [← hr] at ht₁
    generalize vertexMap (d := d) z.1.1 1 0 = a at ht₁
    change Fin 2 at a
    fin_cases a <;> simp at ht₁ <;> linarith [ht₁.1, ht₁.2]

/-- **The configuration has folds away from births.** -/
theorem pairMap_mem_criticalSub (hQ : IsKernelDetermined Q)
    (h : ∀ c κ M a J, IsAligned ε c M a → c ≠ 0 → IsFoldData ε c κ M a J → Q J)
    (x : (((Local.part Local.pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l) :
    (criticalSub Q).Mem (((A.pairMap Rd).app d).app l x) :=
  (A.isFoldModel_pair x.1.1 x.1.2).hasCriticalPointsIn
    A.labelAt.continuous.continuousOn (Rd.read x.2) hQ (fun q _ ↦ (A.aligned q.2 0).1)
    fun _ s X _ hd J hJ ↦ h _ _ _ _ J (A.aligned _ _)
      ((iteratedDeriv_pairProfile 0 X).2.1.trans_ne (by
        rcases pairProfile_zero_critical hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num)) hJ

/-- **Outside the upper left box only the lower critical point is left.** -/
theorem pairOld_mem_criticalSub (hQ : IsKernelDetermined Q)
    (h : ∀ c κ M a J, IsAligned ε c M a → 0 < c → IsFoldData ε c κ M a J → Q J)
    {x : (((Local.part Local.pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l}
    (hx : (Local.part Local.pairOld).Mem x.1.1) :
    (criticalSub Q).Mem (((A.pairMap Rd).app d).app l x) := by
  refine (A.isFoldModel_pair x.1.1 x.1.2).hasCriticalPointsIn
    A.labelAt.continuous.continuousOn (Rd.read x.2) hQ
    (fun q _ ↦ (A.aligned q.2 0).1) fun hs s X ht hd J hJ ↦ h _ _ _ _ J (A.aligned _ _) ?_ hJ
  refine ((iteratedDeriv_pairProfile 0 X).2.1.symm ▸ ?_ : 0 < iteratedDeriv 2 (pairProfile 0) X)
  rcases pairProfile_zero_critical hd with ⟨rfl, -⟩ | ⟨rfl, e⟩
  · norm_num
  exfalso
  obtain ⟨⟨⟨⟨⟨⟨-, g₂⟩, g₃⟩, g₄⟩, g₅⟩, g₆⟩, g₇⟩ := hx
  have hl := (isSome_colour_iff (d := d) x.1.1).1 hs
  have ht₀ : (-1 : ℝ) ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (vertexMap x.1.1 0 0))
      ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (vertexMap x.1.1 0 (Fin.last _))) := ht 0
  have ht₁ : pairProfile 0 (-1) ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (vertexMap x.1.1 1 0))
      ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (vertexMap x.1.1 1 (Fin.last _))) := ht 1
  rw [e] at ht₁
  have ha : ∀ r j, vertexMap (d := d) x.1.1 r j ∈ (Local.face (d := d) x.1.1).1 r := fun r j ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have h₀ := ha 0 0
  have h₀' := ha 0 (Fin.last _)
  have h₁ := ha 1 0
  have h₁' := ha 1 (Fin.last _)
  generalize vertexMap (d := d) x.1.1 0 0 = a at ht₀ h₀
  generalize vertexMap (d := d) x.1.1 0 (Fin.last _) = b at ht₀ h₀'
  generalize vertexMap (d := d) x.1.1 1 0 = a' at ht₁ h₁
  generalize vertexMap (d := d) x.1.1 1 (Fin.last _) = b' at ht₁ h₁'
  change Fin 4 at a b
  change Fin 3 at a' b'
  obtain rfl : a = 0 := by
    fin_cases a <;> first | rfl | (simp at ht₀; linarith [ht₀.1])
  obtain rfl : b' = 2 := by
    fin_cases b' <;> first | rfl | (simp at ht₁; linarith [ht₁.2])
  have one : ∀ {u : Fin 4} {v : Fin 3}, b = u → a' = v → Local.face (d := d) x.1.1 ∈
      Local.avoiding (k := pairIndex) ({u} : Finset (Fin 4)) ({v, 2} : Finset (Fin 3)) → False := by
    rintro u v rfl rfl g
    exact g ⟨hl, Finset.singleton_subset_iff.2 h₀',
      Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₁')⟩
  have two : ∀ {u : Fin 4} {v : Fin 3}, b = u → a' = v → Local.face (d := d) x.1.1 ∈
      Local.avoiding (k := pairIndex) ({0, u} : Finset (Fin 4)) ({v, 2} : Finset (Fin 3)) →
      False := by
    rintro u v rfl rfl g
    exact g ⟨hl, Finset.insert_subset h₀ (Finset.singleton_subset_iff.2 h₀'),
      Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₁')⟩
  fin_cases b <;> fin_cases a' <;> first
    | exact one rfl rfl g₄
    | exact one rfl rfl g₃
    | exact one rfl rfl g₂
    | exact two rfl rfl g₇
    | exact two rfl rfl g₅
    | exact two rfl rfl g₆
    | (simp at ht₀ ht₁)

end Classes

end PairData

/-! ### The two instances -/

section Instances

open CobordismLow.DimensionTwo.Generation (minimumSub saddleSub birthSub maximumSub)
open CobordismLow.Slices (Directions directionSimplices)

/-- The frames with rows `(b₀, -b₁)` and `(b₁, b₀)` and the label `b` over the directions. -/
def rotatedFrames : PairData Directions 1 where
  ne_zero := one_ne_zero
  frame := ⟨fun b ↦ ![![b.1 0, -b.1 1], ![b.1 1, b.1 0]], by
    have h : ∀ i, Continuous fun b : Directions ↦ b.1 i := fun i ↦
      (continuous_apply i).comp continuous_subtype_val
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ by
      fin_cases i <;> fin_cases j <;> simp <;> first
        | exact h _
        | exact (h _).neg⟩
  label := ⟨fun b ↦ (b.1 0, b.1 1), ((continuous_apply 0).comp continuous_subtype_val).prodMk
    ((continuous_apply 1).comp continuous_subtype_val)⟩
  aligned b c := by
    have hne : b.1 0 * b.1 0 + b.1 1 * b.1 1 ≠ 0 := fun h ↦ by
      obtain ⟨h₀, h₁⟩ := mul_self_add_mul_self_eq_zero.1 h
      exact b.2 (funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))
    refine ⟨by simpa [frameDet] using hne, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · simp [labelX, frameDet, hne]
    · simp [labelX, labelY, frameDet, hne, mul_comm]

/-- The value of a sign. -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

/-- The four frames `(σ, 0)`, `(0, 1)` with the label `(σ, τ)` over the pairs of signs. -/
def signFrames : PairData (Bool × Bool) (-1) where
  ne_zero := by norm_num
  frame := ⟨fun p ↦ ![![signValue p.1, 0], ![0, 1]], continuous_of_discreteTopology⟩
  label := ⟨fun p ↦ (signValue p.1, signValue p.2), continuous_of_discreteTopology⟩
  aligned p c := by
    obtain ⟨σ, τ⟩ := p
    cases σ <;> cases τ <;>
      simp [IsAligned, frameDet, labelX, labelY, signValue]

/-- The simplices of the four signs. -/
abbrev signSimplices : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop (Bool × Bool)

/-- The configuration of the births of indices zero and one over the directions. -/
def birthZeroOnePair : (Local.part Local.pairRegion).toDiagram ⋙ tensorRight directionSimplices ⟶
    saddleSub.toDiagram :=
  Local.Sub.lift (rotatedFrames.pairMap (stdReading Directions)) saddleSub fun x ↦
    rotatedFrames.pairMap_mem_criticalSub _
      (isKernelDetermined_isMinimum.or isKernelDetermined_isSaddle)
      (fun _ _ _ _ _ hA hc hJ ↦ hJ.isMinimum_or_isSaddle hA hc) x

/-- Its data outside the upper left box have minima only. -/
def birthZeroOneOld : (Local.part Local.pairOld).toDiagram ⋙ tensorRight directionSimplices ⟶
    minimumSub.toDiagram :=
  Local.Sub.lift
    (Functor.whiskerRight
        (Local.Sub.homOfLE (Local.part_mono (Local.pairOld_le.trans Local.pairCell_le)))
        (tensorRight _) ≫ rotatedFrames.pairMap (stdReading Directions)) minimumSub fun x ↦
    rotatedFrames.pairOld_mem_criticalSub _ isKernelDetermined_isMinimum
      (fun _ _ _ _ _ hA hc hJ ↦ hA.isMinimum hJ.hessian hc) x.1.2

/-- The configuration of the births of indices one and two over the four signs. -/
def birthOneTwoPair : (Local.part Local.pairRegion).toDiagram ⋙ tensorRight signSimplices ⟶
    maximumSub.toDiagram :=
  Local.Sub.lift (signFrames.pairMap (stdReading (Bool × Bool))) maximumSub fun x ↦
    signFrames.pairMap_mem_criticalSub _
      (isKernelDetermined_isMinimum.or (isKernelDetermined_isSaddle.or
        (isKernelDetermined_isBirthZeroOne.or isKernelDetermined_isMaximum)))
      (fun _ _ _ _ _ hA hc hJ ↦ Or.inr ((hJ.isSaddle_or_isMaximum hA hc).imp_right
        fun h ↦ Or.inr h)) x

/-- Its data outside the upper left box have saddles only. -/
def birthOneTwoOld : (Local.part Local.pairOld).toDiagram ⋙ tensorRight signSimplices ⟶
    birthSub.toDiagram :=
  Local.Sub.lift
    (Functor.whiskerRight
        (Local.Sub.homOfLE (Local.part_mono (Local.pairOld_le.trans Local.pairCell_le)))
        (tensorRight _) ≫ signFrames.pairMap (stdReading (Bool × Bool))) birthSub fun x ↦
    signFrames.pairOld_mem_criticalSub _
      (isKernelDetermined_isMinimum.or
        (isKernelDetermined_isSaddle.or isKernelDetermined_isBirthZeroOne))
      (fun _ _ _ _ _ hA hc hJ ↦ Or.inr (Or.inl (hA.isSaddle_neg hJ.label hJ.hessian hc))) x.1.2

end Instances

end CobordismLow.Sites
