import Canon.Bordism.Higher.FramedAction
import Canon.CobordismSingularities.LinkEvaluation
import Canon.LinearAlgebra.StableOrthogonalGroup
import Canon.Lemmas.HigherCat.SingularGroup

/-!
# The orthogonal group acting on framed bordisms with free boundary

The bordisms of the datum of the end of the half-interval in dimension `d + 1` are the framed
manifolds with a free boundary, the stratum of codimension `1`, which has a framing of rank `d`;
near it the framing of the manifold is this one followed by the inward direction.  So an orthogonal
matrix `g` of size `d` changes both framings at once, the one of the boundary by `g` and the one of
the manifold by `diag(g, 1)`.  On bordisms without boundary this is the action of `O(d + 1)`
restricted to `O(d)`.

## Main definitions

* `CobordismSingularities.framedBlockMod d`: the framed bordisms of dimension `d + 1` with the
  action of `O(d)` through `g ↦ diag(g, 1)`.
* `CobordismSingularities.halfIntervalEndMod d`: the bordisms with free boundary with the action of
  `O(d)`.
* `CobordismSingularities.halfIntervalEndModInclusion d`: the inclusion of the former in the
  latter, which commutes with the actions.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n j c d l l' m m' : ℕ} {L : Type} {K : Fin n → ℕ}

/-- A triple of a stratum with its value multiplied by the orthogonal matrix that a family gives
at its parameter. -/
noncomputable def rotateStratumGraph (δ : ExtSimplex l → Matrix.orthogonalGroup (Fin (n - j)) ℝ)
    (z : StratumGraph n j L l) : StratumGraph n j L l :=
  (z.1, ⟨z.2.proj, orthogonalLinearEquiv (δ z.1.1.2.2) z.2.snd⟩)

/-- The constant family at the unit matrix changes nothing. -/
theorem rotateStratumGraph_one (z : StratumGraph n j L l) :
    rotateStratumGraph (fun _ => 1) z = z := by
  unfold rotateStratumGraph
  rw [orthogonalLinearEquiv_one]

/-- A pointwise product rotates twice. -/
theorem rotateStratumGraph_mul (δ δ' : ExtSimplex l → Matrix.orthogonalGroup (Fin (n - j)) ℝ)
    (z : StratumGraph n j L l) :
    rotateStratumGraph (fun s => δ s * δ' s) z =
      rotateStratumGraph δ (rotateStratumGraph δ' z) := by
  unfold rotateStratumGraph
  rw [orthogonalLinearEquiv_mul]

/-- Rotating commutes with restriction along maps of extended simplices. -/
theorem image_rotateStratumGraph_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (δ : ExtSimplex l → Matrix.orthogonalGroup (Fin (n - j)) ℝ)
    (G : Set (StratumGraph n j L l)) :
    rotateStratumGraph (fun s => δ (ExtSimplex.map f s)) '' (GraphInf.map f ⁻¹' G) =
      GraphInf.map f ⁻¹' (rotateStratumGraph δ '' G) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨GraphInf.map f w, hw, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    have h1 : (GraphInf.map f z).1 = w.1 := (congrArg Prod.fst hwz).symm
    have he : GraphInf.map f (z.1, w.2) = w := Prod.ext h1 rfl
    refine ⟨(z.1, w.2), he.symm ▸ hw, Prod.ext rfl ?_⟩
    refine Eq.trans ?_ (congrArg Prod.snd hwz :)
    simp only [rotateStratumGraph, ← h1]
    rfl

/-- A continuous family of orthogonal matrices rotates the framings of a stratum to those of a
stratum. -/
theorem IsStratum.rotate {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G)
    (δ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin (n - j)) ℝ)) :
    IsStratum c I fun β => rotateStratumGraph δ '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r, σ, hdisj, fun β => ?_⟩
  obtain ⟨hI, hsym, F, hF, hlin, hG⟩ := hσ β
  refine ⟨hI, hsym, fun q => ⟨(F q).proj, orthogonalLinearEquiv (δ q.1.1.2.2) (F q).snd⟩, ?_,
    fun x hx hpos => ?_, ?_⟩
  · rw [(Bundle.Trivial.isInducing_toProd (WithDiscreteTopology L)
      (EuclideanSpace ℝ (Fin (n - j)))).continuous_iff]
    have hF' := (Bundle.Trivial.isInducing_toProd (WithDiscreteTopology L)
      (EuclideanSpace ℝ (Fin (n - j)))).continuous.comp hF
    refine (continuous_fst.comp hF').prodMk ?_
    have h1 : Continuous fun q : cornerBundle (σ β).M c =>
        (δ q.1.1.2.2 : Matrix (Fin (n - j)) (Fin (n - j)) ℝ) :=
      continuous_subtype_val.comp (δ.continuous.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))
    exact (PiLp.continuous_toLp 2 _).comp
      (h1.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hF')))
  · obtain ⟨a, e, he⟩ := hlin x hx hpos
    refine ⟨a, e.trans (orthogonalLinearEquiv (δ x.2.2)), fun q hq => ?_⟩
    subst hq
    have h := he q rfl
    beta_reduce
    revert h
    generalize F q = t
    rintro rfl
    rfl
  · simp only [hG, ← Set.range_comp]
    rfl

/-- The inclusion of `O(d)` in `O(d + 1)` as the matrices that fix the last vector, continuous. -/
noncomputable def blockInclusion (d : ℕ) :
    Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin (d + 1)) ℝ where
  toMonoidHom := Matrix.orthogonalGroup.stabilization (Nat.le_succ d)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun p q => ?_) _
    show Continuous fun A : Matrix.orthogonalGroup (Fin d) ℝ =>
      Matrix.blockOne (Nat.le_succ d) (A : Matrix (Fin d) (Fin d) ℝ) p q
    simp only [Matrix.blockOne_apply]
    split
    · exact (continuous_apply_apply _ _).comp continuous_subtype_val
    · exact continuous_const

/-- `diag(g, 1)` applies `g` to the first `d` coordinates and keeps the last one. -/
theorem orthogonalLinearEquiv_blockInclusion (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    (∀ q : Fin d, orthogonalLinearEquiv (blockInclusion d g) w q.castSucc =
      orthogonalLinearEquiv g (WithLp.toLp 2 fun p : Fin d => w p.castSucc) q) ∧
      orthogonalLinearEquiv (blockInclusion d g) w (Fin.last d) = w (Fin.last d) := by
  refine ⟨fun q => ?_, ?_⟩ <;>
  · show Matrix.mulVec (Matrix.blockOne (Nat.le_succ d) (g : Matrix (Fin d) (Fin d) ℝ))
      (WithLp.ofLp w) _ = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.blockOne_apply,
      orthogonalLinearEquiv_apply, Fin.castSucc_ne_last]

/-- What a matrix of size `d` does to the framings of the two strata of a manifold with free
boundary: `diag(g, 1)` to the one of the manifold and `g` to the one of the boundary. -/
noncomputable def strataMatrix (d : ℕ) : ∀ j : Fin 2,
    Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin (d + 1 - (j : ℕ))) ℝ :=
  Fin.cases (blockInclusion d)
    (Fin.cases (ContinuousMonoidHom.id _) fun i => i.elim0)

/-- The strata of a tuple of manifolds with free boundary with their framings rotated by a family
of matrices of size `d`. -/
noncomputable def rotateStrata (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (G : ∀ j : Fin 2, Fin m → Set ((halfIntervalEnd d).datum.toShape.Graph j l)) :
    ∀ j : Fin 2, Fin m → Set ((halfIntervalEnd d).datum.toShape.Graph j l) :=
  fun j β => rotateStratumGraph (fun s => strataMatrix d j (γ s)) '' G j β

/-- A collar of the boundary rotates to a collar of the rotated boundary: the value of the link at
the radial component `b` and the vector `v` of the boundary is `(v, b)`. -/
theorem rotate_mem_coneGraph (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (i : Fin 1) (j : Fin ((i : ℕ) + 1))
    {G : Set ((halfIntervalEnd d).datum.toShape.Graph i.succ l)}
    {z : (halfIntervalEnd d).datum.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ (halfIntervalEnd d).datum.toShape.coneGraph i j G) :
    rotateStratumGraph (fun s => strataMatrix d (j.castLE (Nat.succ_le_succ i.isLt.le)) (γ s)) z ∈
      (halfIntervalEnd d).datum.toShape.coneGraph i j
        (rotateStratumGraph (fun s => strataMatrix d i.succ (γ s)) '' G) := by
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  obtain ⟨zS, hS, zE, ⟨w, hw, rfl⟩, a, b, ha, h1, h2, h3, h4⟩ := hz
  obtain ⟨e1, e2, e3, e4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
  let v : EuclideanSpace ℝ (Fin d) := zS.2.snd
  let g : Matrix.orthogonalGroup (Fin d) ℝ := γ zS.1.1.2.2
  let u : Fin (d + 1) → ℝ := linkDirection (d + 1) 0 b (orthogonalLinearEquiv g v)
  have hu : w.1.2.2 = linkDirection (d + 1) 0 b v := h3
  have hg : (CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 u) =
      orthogonalLinearEquiv (blockInclusion d g)
        ((CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 w.1.2.2)) := by
    have key : ∀ (x : Fin (d + 1) → ℝ) (p : Fin (d + 1)),
        (CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 x) p =
          x (finRotate (d + 1) p) := fun x p => by
      simp [CobordismProgram.halfIntervalFrame, OrthonormalBasis.reindex, finRotate_apply,
        EuclideanSpace.basisFun, Equiv.piCongrLeft'_apply]
    obtain ⟨hc, hl⟩ := orthogonalLinearEquiv_blockInclusion g
      ((CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 w.1.2.2))
    ext p
    induction p using Fin.lastCases with
    | last =>
      rw [hl, key, key, finRotate_last, hu]
      simp [u, linkDirection]
    | cast q =>
      rw [hc, key]
      simp only [key, finRotate_apply, Fin.coeSucc_eq_succ, hu]
      simp [u, linkDirection]
  refine ⟨_, ⟨zS, hS, rfl⟩, _, ⟨((w.1.1, (w.1.2.1, u)),
    ⟨PUnit.unit, (CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 u)⟩),
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨e1, e2, e3, rfl⟩, rfl⟩, a, b, ha, h1, h2, rfl, ?_⟩
  refine TotalSpace.ext (congrArg TotalSpace.proj h4 :) (heq_of_eq ?_)
  show orthogonalLinearEquiv (blockInclusion d (γ z.1.1.2.2)) z.2.snd = _
  rw [show z.1.1.2 = zS.1.1.2 from (congrArg Prod.snd h1 :)]
  refine Eq.trans (congrArg _ ?_) hg.symm
  rw [h4]
  exact (congrArg (fun y => y.snd) e4 :)

/-- The rotated strata of a tuple form a tuple. -/
theorem isTuple_rotateStrata (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    {K : Fin (d + 1) → ℕ} (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) :
    (halfIntervalEnd d).datum.toShape.IsTuple p.1.1 (rotateStrata γ p.1.2) := by
  refine ⟨fun j => (p.2.1 j).rotate ((strataMatrix d j).toContinuousMap.comp γ), ⟨?_, ?_⟩,
    p.2.links, p.2.length_le⟩
  · rintro j β _ ⟨z, hz, rfl⟩
    exact p.2.2.1 j β z hz
  intro i j β
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i j β
  refine ⟨ε, hc, hpos, fun z hz => ?_⟩
  let γ' : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) :=
    ⟨fun s => (γ s)⁻¹, γ.continuous.inv⟩
  have hinv : ∀ (δ δ' : ExtSimplex l → Matrix.orthogonalGroup (Fin d) ℝ)
      (_ : ∀ s, δ s * δ' s = 1) (j : Fin 2) (w : (halfIntervalEnd d).datum.toShape.Graph j l),
      rotateStratumGraph (fun s => strataMatrix d j (δ s))
        (rotateStratumGraph (fun s => strataMatrix d j (δ' s)) w) = w := fun δ δ' hδ j w => by
    rw [← rotateStratumGraph_mul]
    simp only [← map_mul, hδ, map_one]
    exact rotateStratumGraph_one w
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact rotate_mem_coneGraph γ i j ((hε w hz).1 hw)
  · intro h
    have he : rotateStratumGraph (fun s => strataMatrix d i.succ (γ' s)) ''
        (rotateStrata γ p.1.2 i.succ β) = p.1.2 i.succ β :=
      (Set.image_image _ _ _).trans
        ((Set.image_congr fun w _ => hinv γ' γ (fun s => inv_mul_cancel (γ s)) i.succ w).trans
          (Set.image_id' _))
    exact ⟨_, (hε (rotateStratumGraph _ z) hz).2 (he ▸ rotate_mem_coneGraph γ' i j h),
      hinv γ γ' (fun s => mul_inv_cancel (γ s)) _ z⟩

/-- A tuple of manifolds with free boundary with its framings rotated. -/
noncomputable def rotateTuple (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    {K : Fin (d + 1) → ℕ} (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) :
    (halfIntervalEnd d).datum.toShape.Tuple m K l :=
  ⟨(p.1.1, rotateStrata γ p.1.2), isTuple_rotateStrata γ p⟩

/-- Rotating commutes with the spatial structure maps. -/
theorem rotateTuple_spatial (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    {K : Fin (d + 1) → ℕ} (f : Fin (l' + 1) →o Fin (l + 1))
    (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) :
    rotateTuple (γ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩)
        (SingularityShape.Tuple.spatial f p) =
      SingularityShape.Tuple.spatial f (rotateTuple γ p) :=
  Subtype.ext (Prod.ext rfl (funext fun j => funext fun β =>
    image_rotateStratumGraph_preimage f (fun s => strataMatrix d j (γ s)) (p.1.2 j β)))

/-- The constant simplex at the unit matrix changes nothing. -/
theorem rotateTuple_one {K : Fin (d + 1) → ℕ}
    (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) :
    rotateTuple (ContinuousMap.const (ExtSimplex l) 1) p = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  refine (Set.image_congr fun z _ => ?_).trans (Set.image_id' _)
  show rotateStratumGraph (fun _ => strataMatrix d j 1) z = z
  rw [map_one]
  exact rotateStratumGraph_one z

/-- A pointwise product rotates a tuple twice. -/
theorem rotateTuple_mul (γ γ' : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    {K : Fin (d + 1) → ℕ} (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) :
    rotateTuple (extSing.mulSimplex (n := op (SimplexCategory.mk l)) _ γ γ') p =
      rotateTuple γ (rotateTuple γ' p) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  refine Eq.trans (Set.image_congr fun z _ => ?_) (Set.image_image _ _ _).symm
  refine Eq.trans ?_ (rotateStratumGraph_mul _ _ z)
  exact congrArg (fun δ => rotateStratumGraph δ z)
    (funext fun s => map_mul (strataMatrix d j) _ _)

/-- Rotating commutes with the simplicial structure maps. -/
theorem rotateTuple_reindex (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    {K K' : Fin (d + 1) → ℕ} (g : ∀ i : Fin (d + 1), Fin (K' i + 1) →o Fin (K i + 1))
    (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) :
    SingularityShape.Tuple.reindex g (rotateTuple γ p) =
      rotateTuple γ (SingularityShape.Tuple.reindex g p) :=
  Subtype.ext (Prod.ext rfl (funext fun j => funext fun β =>
    (Set.image_inter_preimage (rotateStratumGraph fun s => strataMatrix d j (γ s)) (p.1.2 j β)
      {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}).symm))

/-- Rotating commutes with the action of pointed maps. -/
theorem rotateTuple_gamma (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    {K : Fin (d + 1) → ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (p : (halfIntervalEnd d).datum.toShape.Tuple m K l) :
    SingularityShape.Tuple.gamma f (rotateTuple γ p) =
      rotateTuple γ (SingularityShape.Tuple.gamma f p) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => funext fun _ => (Set.image_iUnion₂ _ _).symm))

/-- A framed bordism rotated by `diag(γ, 1)` is the manifold with empty free boundary rotated by
`γ`. -/
theorem toLonger_rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    {K : Fin (d + 1) → ℕ} (p : StableStrTuple (EuclideanSpace ℝ (Fin (d + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (d + 1)))) (d + 1) (d + 1) m K l) :
    (halfIntervalEnd d).datum.toLonger ((halfIntervalEnd d).datum.below.ofFramedTuple
        (Link.regularLabel 0) (p.rotate ((blockInclusion d).toContinuousMap.comp γ))) =
      rotateTuple γ ((halfIntervalEnd d).datum.toLonger
        ((halfIntervalEnd d).datum.below.ofFramedTuple (Link.regularLabel 0) p)) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  induction j using Fin.lastCases with
  | last => exact (Set.image_empty _).symm
  | cast j =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    let δ : ExtSimplex l → Matrix.orthogonalGroup (Fin (d + 1)) ℝ := fun s =>
      blockInclusion d (γ s)
    show GraphInf.shift 1 '' ((halfIntervalEnd d).datum.below.labelGraph (Link.regularLabel 0) ''
        (GraphInf.post (rotateTotal δ) '' p.1.2 β)) =
      rotateStratumGraph δ '' (GraphInf.shift 1 ''
        ((halfIntervalEnd d).datum.below.labelGraph (Link.regularLabel 0) '' p.1.2 β))
    simp only [Set.image_image]
    rfl

/-- The `(d + 1)`-framed bordisms with the change of framings by `O(d)`: the action of `O(d + 1)`
on framings, restricted to the subgroup of the matrices `diag(g, 1)` that fix the last vector, the
inward one along a free boundary.  It acts on the bordisms of every degree; the actions on objects
and on 1-morphisms of a target with duals come from it through the theories out of these bordisms.

See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: O(n − 1) ⊆ O(n), n = d + 1, fixes the last frame vector, which is the inward one of `halfIntervalEnd`; the action is restricted from `HigherBord.PBordFrGamma.mod`. -/
noncomputable def framedBlockMod (d : ℕ) :
    SegalGamma ⥤ (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤
      Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin d) ℝ)) :=
  PBordFrGamma.mod (d + 1) (d + 1) ⋙
    (Functor.whiskeringRight _ _ _).obj (Mod.comap (extSing.map (blockInclusion d)))

/-- The change of framings by `O(d)` on the bordisms of `(d + 1)`-framed manifolds with `d`-framed
free boundary, the bordisms of the datum of the end of the half-interval, as a functor to module
objects over the simplicial group of `O(d)`.  An orthogonal matrix acts on a framing by following
it, and here on the two strata at once: an `l`-simplex `γ` of the group keeps the manifolds and,
over the parameter `s`, follows the framing of the boundary by `γ s` and the framing of the
manifold by `diag(γ s, 1)`; these agree near the boundary, where the last frame vector is the
inward one.  Through this action the half-interval, and the link at its end, depend equivariantly
on a frame of the boundary.  No manifold or theory is required to be fixed by it.

See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: p.104's variation, a point for BO(n), BO(n − 1): n-framed manifolds, n = d + 1, with (n − 1)-framed free boundary; O(d) ⊆ O(d + 1) fixing the last vector, the inward one, changes framings as on p.44, compatibly as on p.100: g follows the boundary's by g, the manifold's by diag(g, 1). -/
noncomputable def halfIntervalEndMod (d : ℕ) :
    SegalGamma ⥤ (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤
      Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin d) ℝ)) where
  obj m :=
    { obj := fun K =>
        { X := ((halfIntervalEnd d).datum.bord.obj m).obj K
          mod :=
            { smul :=
                { app := fun L => ↾fun p => rotateTuple p.1 p.2
                  naturality := fun L L' θ => by
                    ext p
                    exact rotateTuple_spatial p.1 θ.unop.toOrderHom p.2 }
              one_smul := by
                ext L p
                exact rotateTuple_one p.2
              mul_smul := by
                ext L p
                exact rotateTuple_mul p.1.1 p.1.2 p.2 } }
      map := fun g => Mod.Hom.mk' (((halfIntervalEnd d).datum.bord.obj m).map g) (by
        ext L p
        exact rotateTuple_reindex p.1 (fun i => (g.unop i).toOrderHom) p.2)
      map_id := fun K => Mod.hom_ext _ _ (((halfIntervalEnd d).datum.bord.obj m).map_id K)
      map_comp := fun g h =>
        Mod.hom_ext _ _ (((halfIntervalEnd d).datum.bord.obj m).map_comp g h) }
  map f :=
    { app := fun K => Mod.Hom.mk' (((halfIntervalEnd d).datum.bord.map f).app K) (by
        ext L p
        exact rotateTuple_gamma p.1 f.hom.toFun p.2)
      naturality := fun K K' g =>
        Mod.hom_ext _ _ (((halfIntervalEnd d).datum.bord.map f).naturality g) }
  map_id m := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((halfIntervalEnd d).datum.bord.map_id m)
  map_comp f g := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((halfIntervalEnd d).datum.bord.map_comp f g)

/-- The inclusion of the framed bordisms as the manifolds with empty free boundary, as a map that
commutes with the changes of framings by `O(d)`: by `diag(g, 1)` on the one side and by `g` and
`diag(g, 1)` on the two strata on the other.

See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the p.104 variation with a point for BO(n), BO(n − 1): framed bordisms put in as those with empty free boundary by `Link.frInclusion`; along it the action of O(n − k) is compatible with that of O(n + 1 − k), as on p.100, here k = 1, both changing framings as on p.44. -/
noncomputable def halfIntervalEndModInclusion (d : ℕ) :
    framedBlockMod d ⟶ halfIntervalEndMod d where
  app m :=
    { app := fun K => Mod.Hom.mk' (((halfIntervalEnd d).frInclusion.app m).app K) (by
        ext L p
        exact toLonger_rotate p.1 p.2)
      naturality := fun K K' g =>
        Mod.hom_ext _ _ (((halfIntervalEnd d).frInclusion.app m).naturality g) }
  naturality m m' f := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) ((halfIntervalEnd d).frInclusion.naturality f)

end CobordismSingularities
