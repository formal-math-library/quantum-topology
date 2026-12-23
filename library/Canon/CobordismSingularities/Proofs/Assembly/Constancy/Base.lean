import Canon.Bordism.Higher.Postcompose
import Canon.CobordismSingularities.Datum
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Radial
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Regular
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Objects with one label come from framed objects

The inclusion of the framed bordisms in those of a datum puts the label on every point and the
value one in all radial coordinates. An object without singular points and with one label is
moved to this position along the straight path, on which the radial coordinates stay positive.

## Main results

* `CobordismSingularities.Constancy.baseInclusion_app`: the graphs of the inclusion.
* `CobordismSingularities.Constancy.exists_π₀_mk_eq_baseInclusion`: the path.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Constancy

variable {n k l : ℕ}

/-- A framed graph with every point given the label `x`. -/
def labelMap (X : SingularityShape n k) (x : X.Label 0)
    (z : GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) : X.Graph 0 l :=
  (z.1, ⟨WithTopology.toTopology ⊥ x, z.2.snd⟩)

/-- Forgetting the label is continuous and linear on the fibres. -/
theorem isFibrewiseIso_forgetLabel (d : ℕ) {L : Type} {S : Type} [TopologicalSpace S] :
    IsFibrewiseIso fun p : S × TotalSpace (EuclideanSpace ℝ (Fin d))
        (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin d))) =>
      (⟨PUnit.unit, p.2.snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin d))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d)))) :=
  ⟨(Bundle.Trivial.homeomorphProd _ _).symm.continuous.comp (continuous_const.prodMk
      (continuous_snd.comp ((Bundle.Trivial.homeomorphProd _ _).continuous.comp continuous_snd))),
    fun _ _ => PUnit.unit, fun _ _ => LinearEquiv.refl ℝ _, continuous_const, fun _ => rfl⟩

/-- One more shift adds a copy of the constant in front. -/
theorem shiftInf_frontShift (k : ℕ) (a : ℝ) (v : ℕ → ℝ) :
    shiftInf a (frontShift k a v) = frontShift (k + 1) a v := by
  funext i
  cases i with
  | zero => simp [shiftInf, frontShift]
  | succ i => simp [shiftInf, frontShift, Nat.succ_sub_succ]

/-- At the weight one the move is the shift by the radial coordinates. -/
theorem radialGraph_one {F : Type} {Y : Type} {E : Y → Type} {d : ℕ} (k : ℕ)
    (z : GraphInf F E d l) :
    radialGraph k (fun _ => 1) z =
      (((frontShift k 1 z.1.1.1, z.1.1.2), (frontShift k 0 z.1.2.1, z.1.2.2)), z.2) := by
  simp [radialGraph, ExtSimplex.stepTime_one, radialShift_one]

/-- A shift after the move to the radial coordinates one is that move in the next length. -/
theorem shift_radialGraph_one {F : Type} {Y : Type} {E : Y → Type} {d : ℕ} (k : ℕ)
    (z : GraphInf F E d l) :
    GraphInf.shift 1 (radialGraph k (fun _ => 1) z) = radialGraph (k + 1) (fun _ => 1) z := by
  simp [radialGraph_one, GraphInf.shift, shiftInf_frontShift]

/-- **The graphs of the inclusion of the framed bordisms.** -/
theorem baseInclusion_app {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} : ∀ {k : ℕ} (X : SingularityDatum n k) (x : X.Label 0)
    (q : StableStrTuple (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n n m (fun i => (K.unop i).len) L.unop.len),
    ((((X.baseInclusion x).app m).app K).app L q :
      X.toShape.Tuple m (fun i => (K.unop i).len) L.unop.len).1 =
      (q.1.1, Fin.cases (motive := fun j => Fin m → Set (X.toShape.Graph j L.unop.len))
        (fun β => radialGraph k (fun _ => 1) '' (labelMap X.toShape x '' q.1.2 β))
        fun _ _ => ∅)
  | 0, X, x, q => by
    refine Prod.ext rfl (funext fun j => funext fun β => ?_)
    induction j using Fin.cases with
    | succ i => exact i.elim0
    | zero =>
      show X.labelGraph x '' q.1.2 β = _
      simp only [Fin.cases_zero]
      rw [Set.image_image]
      refine Set.image_congr fun z _ => ?_
      rw [radialGraph_one]
      simp [labelMap, SingularityDatum.labelGraph]
      rfl
  | k + 1, X, x, q => by
    have ih := baseInclusion_app X.below x q
    refine Eq.trans (congrArg (fun P : (∀ i : Fin n, IntSimplex (K.unop i).len L.unop.len) ×
      (∀ j : Fin (k + 1), Fin m → Set (X.below.toShape.Graph j L.unop.len)) =>
        (P.1, X.toShape.shiftGraphs P.2)) ih) ?_
    refine Prod.ext rfl (funext fun j => funext fun β => ?_)
    induction j using Fin.cases with
    | zero =>
      show X.toShape.shiftGraphs _ (Fin.castSucc 0) β = _
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc, Fin.cases_zero]
      refine (Set.image_image _ _ _).trans ?_
      exact Set.image_congr fun z _ => shift_radialGraph_one k z
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        show X.toShape.shiftGraphs _ (Fin.last k).succ β = ∅
        rw [Fin.succ_last]
        simp [SingularityShape.shiftGraphs]
      | cast i =>
        show X.toShape.shiftGraphs _ i.castSucc.succ β = ∅
        rw [← Fin.castSucc_succ]
        simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc, Fin.cases_succ]
        exact Set.image_empty _

/-- **An object without singular points and with one label is, up to a path, a framed object
with that label.** -/
theorem exists_π₀_mk_eq_baseInclusion (X : SingularityDatum n k)
    (y : X.toShape.Tuple 1 (fun _ => 0) 0) (hs : ∀ (i : Fin k) β, y.1.2 i.succ β = ∅)
    (x : X.Label 0) (hx : ∀ z ∈ y.1.2 0 0, z.2.proj = WithTopology.toTopology ⊥ x) :
    ∃ q : ((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n)) _⦋0⦌,
      SSet.π₀.mk (y : ((X.bord.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌) = SSet.π₀.mk
        ((((X.baseInclusion x).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) q) := by
  obtain ⟨q₁, hq₁⟩ := exists_regularTuple y hs
  let q := q₁.postcomp _ (isFibrewiseIso_forgetLabel (n - ((0 : Fin (k + 1)) : ℕ))
    (S := ExtSimplex 0))
  refine ⟨q, ?_⟩
  have hG : ∀ β, labelMap X.toShape x '' q.1.2 β = y.1.2 0 β := fun β => by
    obtain rfl := Subsingleton.elim β 0
    show labelMap X.toShape x '' (GraphInf.post _ '' q₁.1.2 0) = _
    rw [Set.image_image, show q₁.1.2 = y.1.2 0 from congrArg Prod.snd hq₁]
    refine (Set.image_congr fun z hz => ?_).trans (Set.image_id _)
    show (z.1, (⟨WithTopology.toTopology ⊥ x, z.2.snd⟩ : TotalSpace _ _)) = z
    refine Prod.ext rfl ?_
    show (⟨WithTopology.toTopology ⊥ x, z.2.snd⟩ : TotalSpace _ _) = ⟨z.2.proj, z.2.snd⟩
    rw [hx z hz]
  let c : Fin (1 + 1) → Fin (0 + 1) := fun _ => 0
  let w : Fin (1 + 1) → ℝ := fun v => ((v : ℕ) : ℝ)
  obtain ⟨p, hpI, hpG⟩ := exists_radialMove k w (q₁.spatial c)
  obtain ⟨ε, hc, hpos, hε⟩ := exists_radial_bound y 0 fun i => hs i 0
  have hI₁ : q₁.1.1 = y.1.1 := congrArg Prod.fst hq₁
  have hG₁ : q₁.1.2 = y.1.2 0 := congrArg Prod.snd hq₁
  have hbound : ∀ β, ∃ δ : (Fin n → ℝ) × ExtSimplex 1 → ℝ, ContinuousOn δ (boxFamily p.1.1) ∧
      (∀ t ∈ boxFamily p.1.1, 0 < δ t) ∧
      ∀ z ∈ p.1.2 β, ∀ a < k, δ z.1.1.2 ≤ z.1.1.1 a := fun β => by
    obtain rfl := Subsingleton.elim β 0
    have hmap : ∀ t ∈ boxFamily p.1.1, (t.1, ExtSimplex.map c t.2) ∈ boxFamily y.1.1 := by
      rw [hpI, ← hI₁]
      exact fun t ht => ht
    refine ⟨fun t => min (ε (t.1, ExtSimplex.map c t.2)) 1, ?_,
      fun t ht => lt_min (hpos _ (hmap t ht)) one_pos, fun z hz a ha => ?_⟩
    · exact (hc.comp (continuous_fst.prodMk ((ExtSimplex.continuous_map c).comp
        continuous_snd)).continuousOn hmap).inf continuousOn_const
    · rw [hpG] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      have hv' : GraphInf.map c v ∈ y.1.2 0 0 := hG₁ ▸ hv
      exact radialShift_pos ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ha
        (hε _ hv' a ha)
  let e : X.toShape.Tuple 1 (fun _ => 0) 1 := ofRegular X.length_le X.isLink p hbound
  have hface : ∀ v : Fin (0 + 1) → Fin (1 + 1), (e.spatial v).1 =
      (y.1.1, Fin.cases (motive := fun j => Fin 1 → Set (X.toShape.Graph j 0))
        (fun β => radialGraph k (w ∘ v) '' y.1.2 0 β) fun _ _ => ∅) := fun v => by
    have hcv : c ∘ v = id := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    refine Prod.ext (funext fun d => ?_) (funext fun j => funext fun β => ?_)
    · show (p.1.1 d).spatial v = y.1.1 d
      rw [hpI]
      show ((q₁.1.1 d).spatial c).spatial v = _
      rw [← IntSimplex.spatial_comp, hcv, IntSimplex.spatial_id, hI₁]
    · induction j using Fin.cases with
      | succ i => exact Set.preimage_empty
      | zero =>
        show GraphInf.map v ⁻¹' p.1.2 β = _
        rw [hpG, preimage_map_radialGraph]
        refine congrArg (radialGraph k (w ∘ v) '' ·) ?_
        show GraphInf.map v ⁻¹' (GraphInf.map c ⁻¹' q₁.1.2 β) = _
        ext z
        rw [Set.mem_preimage, Set.mem_preimage, ← GraphInf.map_comp, hcv, GraphInf.map_id, hG₁]
  refine SSet.π₀.sound (SSet.Edge.mk
    (e : ((X.bord.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋1⦌) (Subtype.ext ?_) (Subtype.ext ?_))
  · refine (hface _).trans (Prod.ext rfl (funext fun j => funext fun β => ?_))
    rw [show w ∘ (SimplexCategory.δ (1 : Fin 2)).op.unop.toOrderHom = fun _ => 0 from
      funext fun i => by
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      simp [w, SimplexCategory.δ, Fin.succAbove]]
    induction j using Fin.cases with
    | succ i => exact (hs i β).symm
    | zero =>
      show radialGraph k (fun _ => 0) '' y.1.2 0 β = y.1.2 0 β
      exact (Set.image_congr fun z _ => radialGraph_zero k z).trans (Set.image_id _)
  · refine (hface _).trans (Eq.trans ?_ (baseInclusion_app (m := (1 : ℕ)) (K := op (zeroIndex n))
      (L := op ⦋0⦌) X x q).symm)
    rw [show w ∘ (SimplexCategory.δ (0 : Fin 2)).op.unop.toOrderHom = fun _ => 1 from
      funext fun i => by
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      simp [w, SimplexCategory.δ, Fin.succAbove]]
    refine Prod.ext hI₁.symm (funext fun j => ?_)
    induction j using Fin.cases with
    | succ i => rfl
    | zero => exact funext fun β => congrArg (radialGraph k _ '' ·) (hG β).symm

end CobordismSingularities.Constancy
