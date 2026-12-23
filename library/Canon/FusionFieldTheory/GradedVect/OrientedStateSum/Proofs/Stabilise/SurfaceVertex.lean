/-
Oriented surfaces in two dimensions, stabilised to products with the unit interval.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Canon.FusionFieldTheory.GradedVect.Proofs.Stabilisation.Group
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.FusionFieldTheory.Closed.Manifold
import Canon.Lemmas.FusionFieldTheory.Closed.PositiveFrames
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation

/-!
# Stabilised surfaces

Let a vertex of two-dimensional structured bordisms have as points an immersed surface, with the
structure given on each tangent plane by linear maps `A`.  Its stabilisation is the product of the
surface with the unit interval in a third direction, with the structure given on each tangent
plane and the line by `Φ` after `A`.  When `A` depends continuously on the point and sends
positive bases to positive frames, these maps do so with the upward unit vector appended.  Every
embedded oriented surface is such a vertex.

## Main results

* `FusionFieldTheory.Stabilise.stabiliseTuple_graph_eq`: the graph of the stabilised vertex.
* `FusionFieldTheory.Stabilise.exists_positiveFrame`: the stabilised positive frame.
* `FusionFieldTheory.Stabilise.exists_framing_stabilise`: the framing of the product.
* `FusionFieldTheory.Stabilise.exists_surfaceVertex`: every embedded oriented surface is such a
  vertex of a classifying pair of the inclusion of `SO(2)`.
-/

open Bundle Module Set Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Stabilise

section Frames

variable {n : ℕ} {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E']
  {φ : Q → OrthonormalFrameB n E} {φ' : Q' → OrthonormalFrameB (n + 1) E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
    TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E'}

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E'] in
/-- When `Φ` carries the frames of one family to those of another, it carries a positive frame,
followed by the unit of the line, to a positive frame. -/
theorem exists_positiveFrame [NeZero n] (hΦ : IsStabilisingIso Φ)
    (hframe : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (u q))) (y : PositiveFrame φ) :
    ∃ y' : PositiveFrame φ', ∀ i : Fin (n + 1),
      (⟨y'.proj, y'.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E') =
        Fin.lastCases (Φ (⟨y.proj, 0⟩, 1)) (fun j => Φ (⟨y.proj, y.vec j⟩, 0)) i := by
  obtain ⟨-, ψ, Ψ, -, hΨ⟩ := hΦ
  obtain ⟨x, b, q, C, hC, hb⟩ := y
  have hs := hframe q
  simp only [IsStabilisedFrame] at hs
  obtain rfl : x = (φ q).proj := congrArg TotalSpace.proj (hb 0)
  have hb' : ∀ i, b i = ∑ j, C i j • (φ q).basis j := fun i => TotalSpace.mk_injective _ (hb i)
  refine ⟨.ofCoord (u q) (CobordismGeneral.Slices.borderOne C)
      ((Stabilisation.det_borderOne C).symm ▸ hC),
    fun i => ?_⟩
  change (⟨(φ' (u q)).proj,
    ∑ j, CobordismGeneral.Slices.borderOne C i j • (φ' (u q)).basis j⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E') = _
  revert hs
  generalize φ' (u q) = F
  obtain ⟨x', c⟩ := F
  intro hs
  have hl := (hs (Fin.last n)).trans (by rw [Fin.lastCases_last, hΨ])
  obtain rfl : x' = ψ (φ q).proj := congrArg TotalSpace.proj hl
  have hlast : c (Fin.last n) = Ψ (φ q).proj (0, 1) := TotalSpace.mk_injective _ hl
  have hcast : ∀ j : Fin n, c j.castSucc = Ψ (φ q).proj ((φ q).basis j, 0) := fun j =>
    TotalSpace.mk_injective _ ((hs j.castSucc).trans (by rw [Fin.lastCases_castSucc, hΨ]))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.lastCases_last, hΨ]
    refine congrArg (TotalSpace.mk _) ?_
    rw [Fin.sum_univ_castSucc]
    simp [OrthonormalFrameB.basis]
    exact hlast
  · rw [Fin.lastCases_castSucc, hΨ]
    refine congrArg (TotalSpace.mk _) ?_
    rw [Fin.sum_univ_castSucc]
    have h : ((b i, (0 : ℝ)) : E (φ q).proj × ℝ) =
        ∑ j, C i j • (((φ q).basis j, 0) : E (φ q).proj × ℝ) :=
      Prod.ext (by simp [Prod.fst_sum, hb']) (by simp [Prod.snd_sum])
    simp only [h, map_sum, map_smul, ← hcast]
    simp
    rfl

end Frames

section Surface

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {r : ℕ}
  {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- The graph of a tuple whose points are an immersed surface is determined by linear maps that
give it on the tangent planes. -/
theorem graph_eq_of_immersion {k : Fin 2 → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k 0)
    (hd : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) =
      range fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)))
    {g : S → X} (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x))
    (hA : ∀ x v, ((Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)),
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0) :
    p.1.2 0 = range fun z : S × EuclideanSpace ℝ (Fin 2) =>
      ((Total.toInf ((e z.1).1, (e z.1).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e z.1 z.2)),
      (⟨g z.1, A z.1 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e z.1 z.2)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) := by
  refine Set.Subset.antisymm ?_ (range_subset_iff.2 fun z => hA z.1 z.2)
  rintro ⟨⟨y, w⟩, a⟩ hz
  have hy : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) := ⟨_, hz, rfl⟩
  obtain ⟨x, rfl⟩ := hsupp.le hy
  obtain ⟨x', V, T, hG⟩ := p.exists_linearEquiv_graph 0 hy
  have hfin : finrank ℝ (E x') = 2 := by
    rw [LinearEquiv.finrank_eq ((trivializationAt (EuclideanSpace ℝ (Fin 2)) E x'
      ).continuousLinearEquivAt ℝ x' (mem_baseSet_trivializationAt _ E x')).toLinearEquiv]
    exact finrank_euclideanSpace_fin
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ → ℝ) × (Fin 2 → ℝ) :=
    (extendZeroProd r 2).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap
  have hD : Injective D := (extendZeroProd_injective r 2).comp (hd x)
  have : Module.Finite ℝ (E x') :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have : FiniteDimensional ℝ V := T.symm.finiteDimensional
  have hV : LinearMap.range D = V := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ((hG _ _).1 (hA x v)).1
    · rw [LinearMap.finrank_range_of_inj hD, T.finrank_eq, hfin, finrank_euclideanSpace_fin]
  obtain ⟨hw, ha⟩ := (hG _ _).1 hz
  obtain ⟨v, hv⟩ := hV.ge hw
  refine ⟨(x, v), Prod.ext (Prod.ext rfl hv) ?_⟩
  obtain ⟨_, h⟩ := (hG _ _).1 (hA x v)
  exact (h.trans (congrArg (fun t : V => TotalSpace.mk' _ x' (T t)) (Subtype.ext hv))).trans ha.symm

/-- **The stabilised surface.** The graph of the stabilisation is the graph of the product of
the surface with the unit interval, with the structure `A'` given by `Φ` after `A`. -/
theorem stabiliseTuple_graph_eq (hΦ : IsStabilisingIso Φ)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
      (fun i : Fin 2 => surfaceSteps i.castSucc) 0)
    (hd : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) =
      range fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)))
    {g : S → X} (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x))
    (hA : ∀ x v, ((Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)),
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0)
    {g' : S → X'} (A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' x))
    (hval : ∀ x v c, (⟨g' x, A' x (v, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      Φ (⟨g x, A x v⟩, c)) :
    (stabiliseTuple (k := surfaceSteps) Φ hΦ p).1.2 0 =
      productGraph (fun _ : Fin 0 → ℝ => e) (prodIntervals p.1.1) (fun q => g' q.2.1)
        (fun q => A' q.2.1) := by
  have hsnoc : ∀ (w : Fin 2 → ℝ) (c : ℝ), Fin.snoc (α := fun _ => ℝ) w c = ![w 0, w 1, c] :=
    fun w c => funext fun i => by fin_cases i <;> rfl
  have hpt : ∀ q : (Fin 0 → ℝ) × S × ℝ, (productPoint (fun _ : Fin 0 → ℝ => e) q).toInf =
      ((extendZero r (e q.2.1).1, Fin.snoc (α := fun _ => ℝ) (e q.2.1).2 q.2.2,
        ExtSimplex.vertex (0 : Fin 1)) : TotalInf 3 0) := fun q =>
    Prod.ext rfl (Prod.ext ((withHeight_snd (e q.2.1) q.2.2).trans (hsnoc _ _).symm)
      (Subsingleton.elim _ _))
  have hvec : ∀ (w : (Fin r → ℝ) × (Fin 2 → ℝ)) (c : ℝ), extendZeroProd r 3 (withHeight r (w, c)) =
      ((extendZero r w.1, Fin.snoc (α := fun _ => ℝ) w.2 c) : (ℕ → ℝ) × (Fin 3 → ℝ)) :=
    fun w c => Prod.ext rfl ((withHeight_snd w c).trans (hsnoc _ _).symm)
  have hdom : ∀ q : (Fin 0 → ℝ) × S × ℝ,
      q ∈ productDomain (prodIntervals (k := surfaceSteps) p.1.1) ↔ q.2.2 ∈ Ioo (0 : ℝ) 1 := by
    intro q
    have h := prodIntervals_last (k := surfaceSteps) p.1.1
    rw [show Fin.last 2 = (2 : Fin 3) from rfl] at h
    simp [productDomain, h, IntSimplex.unit]
  change stabiliseGraph Φ (p.1.2 0) = _
  rw [graph_eq_of_immersion p hd hsupp A hA]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨x, v⟩, rfl⟩, h, hh, c, rfl⟩
    exact ⟨(0, x, h), (hdom _).2 hh, v, c,
      Prod.ext (Prod.ext (hpt (0, x, h)) (hvec _ c)) (hval x _ c)⟩
  · rintro ⟨q, hq, v, c, rfl⟩
    exact ⟨_, ⟨(q.2.1, v), rfl⟩, q.2.2, (hdom q).1 hq, c,
      Prod.ext (Prod.ext (hpt q) (hvec _ c)) (hval _ _ c)⟩

omit [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **The framing of the product.** Linear maps that give positive frames on the positive bases of
the tangent planes give, through `Φ`, continuous linear maps on the horizontal vectors and the line
that send a positive basis followed by the unit of the line to a positive frame. -/
theorem exists_framing_stabilise [IsManifold (𝓡 2) ∞ S] (hΦ : IsStabilisingIso Φ)
    (hframe : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (u q))) (o : Manifold.Orientation (𝓡 2) S)
    {g : S → X} (hg : Continuous g) (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x))
    (hAc : Continuous fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
    (hA : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
          (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) :
    ∃ (g' : S → X') (A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' x)),
      Continuous g' ∧
      Continuous (fun z : S × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g' z.1) (A' z.1 z.2)) ∧
      (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = o.toFun x → ∃ y : PositiveFrame φ', ∀ i,
          (⟨g' x, A' x (![
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
              (b (Fin.cast finrank_euclideanSpace_fin.symm 0)), 0),
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
              (b (Fin.cast finrank_euclideanSpace_fin.symm 1)), 0),
            (0, 1)] i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec i⟩) ∧
      ∀ x v c, (⟨g' x, A' x (v, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        Φ (⟨g x, A x v⟩, c) := by
  obtain ⟨hc, ψ, Ψ, hψ, hΨ⟩ := id hΦ
  let A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (ψ (g x)) := fun x =>
    (Ψ (g x)).toLinearMap.comp ((A x).prodMap LinearMap.id)
  have hval : ∀ x v c, (⟨ψ (g x), A' x (v, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      Φ (⟨g x, A x v⟩, c) := fun x v c => (hΨ (⟨g x, A x v⟩, c)).symm
  refine ⟨fun x => ψ (g x), A', hψ.comp hg, ?_, fun x b hb => ?_, hval⟩
  · exact (hc.comp ((hAc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))).congr fun z => (hval z.1 z.2.1 z.2.2).symm
  obtain ⟨y, hy⟩ := hA x b hb
  obtain ⟨y', hy'⟩ := exists_positiveFrame hΦ hframe y
  have hzero : (⟨g x, A x 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, 0⟩ := by
    rw [map_zero]
    exact congrArg (fun z : X => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) z (0 : E z))
      (congrArg TotalSpace.proj (hy 0))
  refine ⟨y', fun i => (hval x _ _).trans ?_⟩
  fin_cases i
  · exact (congrArg (fun z => Φ (z, (0 : ℝ))) (hy 0)).trans (hy' (Fin.castSucc 0)).symm
  · exact (congrArg (fun z => Φ (z, (0 : ℝ))) (hy 1)).trans (hy' (Fin.castSucc 1)).symm
  · exact (congrArg (fun z => Φ (z, (1 : ℝ))) hzero).trans (hy' (Fin.last 2)).symm

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S] {pr : Q → X}

/-- **Surfaces as vertices.** An oriented surface embedded between two intervals in either
direction is a vertex of the bordisms of every classifying pair of the inclusion of `SO(2)`, with
the structure given by linear maps sending positive bases to positive frames. -/
theorem exists_surfaceVertex
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡 2) S)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hinj : Injective e)
    (hd : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    {k : Fin 2 → ℕ} (hk : k = fun _ => 1) (I : ∀ i, IntSimplex (k i) 0)
    (hbtw : ∀ x i, (I i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
      (e x).2 i < (I i).a (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k 0) (g : S → X)
      (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x)),
      p.1.1 = I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) =
        range (fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1))) ∧
      Continuous g ∧
      Continuous (fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
      (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
          (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
            (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
      ∀ x v, ((Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)),
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0 := by
  subst hk
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨g, A₀, hg, hA₀, hfr⟩ := exists_classifyingMap (o := o)
    (L := fun x => (euclid r 2).toLinearEquiv.toLinearMap.comp
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap) hφ
    (fun x => (euclid r 2).injective.comp (hd x))
    ((euclid r 2).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))).continuous).comp (he.continuous_tangentMap (by simp))))
  let A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x) := fun x =>
    (A₀ x).comp (euclid r 2).toLinearEquiv.toLinearMap
  obtain ⟨τ, hτI, hτM⟩ := exists_pBordSimplex_range_of_cuts he hinj hd I
    (fun x i => ⟨((I i).lt 0 _).trans (hbtw x i).1,
      (hbtw x i).2.trans ((I i).lt (Fin.last 1) _)⟩) fun x i t h1 h2 => by
    exfalso
    fin_cases t
    · exact not_le.2 (hbtw x i).1 h2
    · exact not_le.2 (hbtw x i).2 h1
  obtain ⟨σ, hσI, hσS, hσG⟩ := exists_strSimplex_of_linearMaps he hinj hd τ hτM A hg
    (hA₀.comp (continuous_fst.prodMk ((euclid r 2).continuous.comp continuous_snd)))
    fun x v hv => by
      obtain ⟨b, q, -, hb⟩ := hfr x
      exact eq_zero_of_map_eq_zero b ((A x).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap)
        (OrthonormalFrameB.basis (φ q)).toBasis (fun i => hb i) hv
  refine ⟨⟨(I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, hσI.trans hτI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, g, A, rfl, hσS, hg,
    hA₀.comp (continuous_fst.prodMk ((euclid r 2).continuous.comp continuous_snd)),
    fun x c hc => ?_, hσG⟩
  obtain ⟨b, q, hbo, hb⟩ := hfr x
  let c₂ := c.reindex (finCongr finrank_euclideanSpace_fin)
  have hco : (c₂.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
    rw [← hc]
    congr 1
    ext i
    simp [c₂]
  let R := (A x).comp (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap
  refine ⟨.ofCoord q (b.toMatrix c₂).transpose ?_, fun i => ?_⟩
  · rw [Matrix.det_transpose, ← Basis.det_apply]
    exact EmbeddedFrames.det_pos_of_orientation_eq hbo hco
  · have hi : c (Fin.cast finrank_euclideanSpace_fin.symm i) = c₂ i := by simp [c₂]
    change (⟨g x, R (c (Fin.cast finrank_euclideanSpace_fin.symm i))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
      ⟨(φ q).proj, ∑ j, b.toMatrix c₂ j i • (φ q).basis j⟩
    rw [hi, ← b.sum_repr (c₂ i), map_sum]
    simp only [map_smul, Basis.toMatrix_apply]
    have hb' : ∀ j, (⟨g x, R (b j)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
        ⟨(φ q).proj, (φ q).basis j⟩ := hb
    revert hb'
    generalize (φ q) = F
    obtain ⟨x', d⟩ := F
    intro hb'
    obtain rfl : g x = x' := congrArg TotalSpace.proj (hb' 0)
    refine congrArg (TotalSpace.mk _) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (b.repr (c₂ i) j • ·) (TotalSpace.mk_injective _ (hb' j))

end Surface

end FusionFieldTheory.Stabilise
