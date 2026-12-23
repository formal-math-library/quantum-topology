/-
Paths of structured surfaces along orientation-preserving diffeomorphisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceEdge

/-!
# Moving structured surfaces

An orientation-preserving diffeomorphism between two surfaces that are vertices of the planar
bordisms, structured by linear maps sending positive bases to positive frames, gives a path of
closed cells between them: the intervals move to those of the second vertex with the embeddings,
which move linearly through a further block of coordinates, and the path moves each point to its
image.  The structures along the path send positive bases to positive frames at every time, so
the stabilised path is a product with framings.  Up to the time one third and from two thirds on
the path rests at its ends.

## Main results

* `FusionFieldTheory.Stabilise.plateauIntervals`: intervals that rest at the ends.
* `FusionFieldTheory.Stabilise.exists_surfaceMotion`: the path.
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Stabilise

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {φ : Q → OrthonormalFrameB 2 E}
  {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {o : Manifold.Orientation (𝓡 2) S}
  {o' : Manifold.Orientation (𝓡 2) S'} {r R : ℕ} {e : S' → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {f : S → S'}

/-- Filling up with zeros is undone by forgetting them. -/
theorem padProd_padProd {r R : ℕ} (hr : r ≤ R) (u : (Fin r → ℝ) × (Fin 2 → ℝ)) :
    padProd R r 2 (padProd r R 2 u) = u := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [padProd, padCLM, lt_of_lt_of_le k.2 hr]

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- Linear maps positive on positive bases pull back along an orientation-preserving map to such
linear maps of the surface in a larger space. -/
theorem positive_comp (hr : r ≤ R) (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (ho : o.Preserves o' f)
    {g : S' → X} (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x))
    (h : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o'.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    (x : S) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x))
    (hb : b.orientation = o.toFun x) : ∃ y : PositiveFrame φ, ∀ i,
      (⟨g (f x), A (f x) (padProd R r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ))
        (fun x => padProd r R 2 (e (f x))) x (b (Fin.cast finrank_euclideanSpace_fin.symm i))))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩ := by
  obtain ⟨T, hT, hTo⟩ := (Manifold.Orientation.preserves_iff o o' f).1 ho x
  obtain ⟨y, hy⟩ := h (f x) (b.map T) (by rw [Basis.orientation_map, hb, hTo])
  refine ⟨y, fun i => Eq.trans (congrArg (fun u => TotalSpace.mk' _ _ (A (f x) u)) ?_) (hy i)⟩
  refine (congrArg (padProd R r 2) (mfderiv_clm_comp_comp (padProd r R 2) he hf x _)).trans ?_
  exact (padProd_padProd hr _).trans (congrArg _ ((hT _).symm.trans (b.map_apply T _).symm))

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S'] in
/-- The graph of a structured surface does not change when the surface is reparametrised and the
ambient space enlarged. -/
theorem surfaceGraph_comp (hr : r ≤ R) (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hsurj : Surjective f)
    (hdf : ∀ x, Surjective (mfderiv (𝓡 2) (𝓡 2) f x))
    {g : (Fin 0 → ℝ) × S → X} {A : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q)}
    {g' : S' → X} {A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g' x)}
    (hA : ∀ x u, (⟨g (0, x), A (0, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ))
        (fun x => padProd r R 2 (e (f x))) x u)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
      ⟨g' (f x), A' (f x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f x)
        (mfderiv (𝓡 2) (𝓡 2) f x u))⟩) :
    surfaceGraph (fun _ x => padProd r R 2 (e (f x))) g A =
      range fun z : S' × EuclideanSpace ℝ (Fin 2) =>
        ((Total.toInf ((e z.1).1, (e z.1).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e z.1 z.2)),
        (⟨g' z.1, A' z.1 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e z.1 z.2)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) := by
  have key : ∀ (x : S) (u : EuclideanSpace ℝ (Fin 2)) (t : Fin 0 → ℝ),
      ((((familyPoint (fun _ x => padProd r R 2 (e (f x))) (t, x)).toInf : TotalInf 2 0),
        extendZeroProd R 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ))
          (fun x => padProd r R 2 (e (f x))) x u)),
        (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ))
          (fun x => padProd r R 2 (e (f x))) x u)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) =
      ((Total.toInf ((e (f x)).1, (e (f x)).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f x)
            (mfderiv (𝓡 2) (𝓡 2) f x u))),
        (⟨g' (f x), A' (f x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f x)
            (mfderiv (𝓡 2) (𝓡 2) f x u))⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) := by
    intro x u t
    obtain rfl : t = 0 := Subsingleton.elim _ _
    refine Prod.ext (Prod.ext ((toInf_padProd hr 2 (e (f x)) _).trans ?_) ?_) (hA x u)
    · exact congrArg (fun s => Total.toInf ((e (f x)).1, (e (f x)).2, s))
        (ExtSimplex.eq_vertex_zero _)
    · exact (congrArg (extendZeroProd R 2) (mfderiv_clm_comp_comp (padProd r R 2) he hf x u)).trans
        (extendZeroProd_padProd hr 2 _)
  ext z
  constructor
  · rintro ⟨⟨⟨t, x⟩, u⟩, rfl⟩
    exact ⟨(f x, mfderiv (𝓡 2) (𝓡 2) f x u), (key x u t).symm⟩
  · rintro ⟨⟨x', v⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hsurj x'
    obtain ⟨u, rfl⟩ := hdf x v
    exact ⟨((0, x), u), key x u 0⟩

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [CompactSpace S] [T2Space S]
  {pr : Q → X} {r' : ℕ} {e₀ : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {e₁ : S' → (Fin r' → ℝ) × (Fin 2 → ℝ)}

omit [TopologicalSpace Q] [CompactSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- Linear maps that are positive on positive bases are injective on the tangent planes. -/
theorem eq_zero_of_positive {g : S' → X} (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x))
    {x : S'} (h : ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x), b.orientation = o'.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    {v : TangentSpace (𝓡 2) x}
    (hv : A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v) = 0) : v = 0 := by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).nonempty
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b := Orientation.someBasis (o'.toFun x) (Fintype.card_fin _)
  obtain ⟨y, hy⟩ := h b (Orientation.someBasis_orientation _ _)
  let b₂ := b.reindex (finCongr finrank_euclideanSpace_fin)
  let c := basisOfLinearIndependentOfCardEqFinrank y.linearIndependent_vec
    ((((trivializationAt (EuclideanSpace ℝ (Fin 2)) E y.proj).linearEquivAt ℝ y.proj
      (mem_baseSet_trivializationAt _ _ _)).finrank_eq.trans finrank_euclideanSpace_fin).symm ▸
        Fintype.card_fin 2)
  refine eq_zero_of_map_eq_zero b₂ ((A x).comp
    (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap) c (fun i => ?_) hv
  have hi : b₂ i = b (Fin.cast finrank_euclideanSpace_fin.symm i) := by simp [b₂]
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, hi]
  exact hy i

/-- Two tuples of intervals mixed by the weight that rests at zero up to the time one third and
at one from two thirds on. -/
def plateauIntervals {k : ℕ} (I I' : IntSimplex k 0) : IntSimplex k 1 where
  a j s := (1 - Real.smoothTransition (3 * s.1 1 - 1)) * I.a j (ExtSimplex.vertex 0) +
    Real.smoothTransition (3 * s.1 1 - 1) * I'.a j (ExtSimplex.vertex 0)
  b j s := (1 - Real.smoothTransition (3 * s.1 1 - 1)) * I.b j (ExtSimplex.vertex 0) +
    Real.smoothTransition (3 * s.1 1 - 1) * I'.b j (ExtSimplex.vertex 0)
  smooth_a j := ⟨fun x => (1 - Real.smoothTransition (3 * x 1 - 1)) * I.a j (ExtSimplex.vertex 0) +
      Real.smoothTransition (3 * x 1 - 1) * I'.a j (ExtSimplex.vertex 0), by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop, fun _ => rfl⟩
  smooth_b j := ⟨fun x => (1 - Real.smoothTransition (3 * x 1 - 1)) * I.b j (ExtSimplex.vertex 0) +
      Real.smoothTransition (3 * x 1 - 1) * I'.b j (ExtSimplex.vertex 0), by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop, fun _ => rfl⟩
  lt j s := by
    have h0 := Real.smoothTransition.nonneg (3 * s.1 1 - 1)
    have h1 := Real.smoothTransition.le_one (3 * s.1 1 - 1)
    have := I.lt j (ExtSimplex.vertex 0)
    have := I'.lt j (ExtSimplex.vertex 0)
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith
  a_mono i j h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.a_mono i j h _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (I'.a_mono i j h _) (Real.smoothTransition.nonneg _))
  b_mono i j h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.b_mono i j h _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (I'.b_mono i j h _) (Real.smoothTransition.nonneg _))

/-- Equal intervals rest. -/
theorem plateauIntervals_self {k : ℕ} (I : IntSimplex k 0) :
    plateauIntervals I I = I.spatial fun _ : Fin 2 => (0 : Fin 1) := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_)
    (funext fun j => funext fun s => ?_) <;>
  · simp only [plateauIntervals, IntSimplex.spatial_a, IntSimplex.spatial_b,
      ExtSimplex.eq_vertex_zero (ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) s)]
    ring

/-- The intervals at the start and at the end. -/
theorem spatial_plateauIntervals {k : ℕ} (I I' : IntSimplex k 0) (i : Fin 2) :
    (plateauIntervals I I').spatial (fun _ : Fin (0 + 1) => i) = ![I, I'] i := by
  have v0 : (ExtSimplex.vertex (l := 1) 0).1 1 = (0 : ℝ) := by simp [ExtSimplex.vertex]
  have v1 : (ExtSimplex.vertex (l := 1) 1).1 1 = (1 : ℝ) := by simp [ExtSimplex.vertex]
  refine IntSimplex.ext (funext fun j => funext fun s => ?_)
    (funext fun j => funext fun s => ?_) <;>
  · obtain rfl := ExtSimplex.eq_vertex_zero s
    show _ + _ = _
    rw [show ExtSimplex.map (fun _ : Fin (0 + 1) => i) (ExtSimplex.vertex 0) =
      ExtSimplex.vertex i from ExtSimplex.map_vertex _ _]
    have w0 : Real.smoothTransition (3 * (0 : ℝ) - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    have w1 : Real.smoothTransition (3 * (1 : ℝ) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, v0, w0]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, v1, w1]
      ring

/-- **The path of structured surfaces of a diffeomorphism.** -/
theorem exists_surfaceMotion
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e₀)
    (hinj : Function.Injective e₀)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e₀ x))
    (he' : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) ∞ e₁)
    (hinj' : Function.Injective e₁)
    (hd' : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e₁ x))
    {p p' : (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hI : ∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (e₀ x).2 i ∧
      (e₀ x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
    (hI' : ∀ x i, (p'.1.1 i).b 0 (ExtSimplex.vertex 0) < (e₁ x).2 i ∧
      (e₁ x).2 i < (p'.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) =
      range fun x => Total.toInf ((e₀ x).1, (e₀ x).2, ExtSimplex.vertex (0 : Fin 1)))
    (hsupp' : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p'.1.2 0) =
      range fun x => Total.toInf ((e₁ x).1, (e₁ x).2, ExtSimplex.vertex (0 : Fin 1)))
    {g₀ : S → X} (hg₀ : Continuous g₀) (A₀ : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g₀ x))
    (hA₀ : Continuous fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g₀ z.1) (A₀ z.1 z.2))
    (hpos₀ : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e₀ x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    (hmem₀ : ∀ x v, ((Total.toInf ((e₀ x).1, (e₀ x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e₀ x v)),
      (⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e₀ x v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0)
    {g₁ : S' → X} (hg₁ : Continuous g₁)
    (A₁ : ∀ x, ((Fin r' → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g₁ x))
    (hA₁ : Continuous fun z : S' × ((Fin r' → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g₁ z.1) (A₁ z.1 z.2))
    (hpos₁ : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o'.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₁ x, A₁ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e₁ x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    (hmem₁ : ∀ x v, ((Total.toInf ((e₁ x).1, (e₁ x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r' 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e₁ x v)),
      (⟨g₁ x, A₁ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e₁ x v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p'.1.2 0)
    (h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') (ho : o.Preserves o' h) :
    ∃ (σ : Δ[1] ⟶ ((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)).obj (1 : ℕ)).obj
        (op (loopIndex 2 (zeroIndex 0)))) (R : ℕ)
      (H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ)) (g : (Fin 1 → ℝ) × S → X)
      (A : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q)),
      HasUnitFaceFamily 2 (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)) (zeroIndex 0) σ ∧
      StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p ∧
      StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p' ∧
      (SSet.yonedaEquiv σ).1.2 0 = surfaceGraph H g A ∧
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
        (fun q : (Fin 1 → ℝ) × S => H q.1 q.2) ∧
      (∀ t, Function.Injective (H t)) ∧
      Bornology.IsBounded (range fun q : (Fin 1 → ℝ) × S => (H q.1 q.2).1) ∧
      (SSet.yonedaEquiv σ).1.1 = (fun i => plateauIntervals (p.1.1 i) (p'.1.1 i)) ∧
      (∀ t x i, ((SSet.yonedaEquiv σ).1.1 i).b 0 (timePoint t) < (H t x).2 i ∧
        (H t x).2 i < ((SSet.yonedaEquiv σ).1.1 i).a (Fin.last _) (timePoint t)) ∧
      (∀ t x, ∃ a ∈ Icc (0 : ℝ) 1, (H t x).2 = (1 - a) • (e₀ x).2 + a • (e₁ (h x)).2) ∧
      (∀ t : Fin 1 → ℝ, t 0 ≤ 1 / 3 → ∀ x,
        extendZeroProd R 2 (H t x) = extendZeroProd r 2 (e₀ x) ∧ ∀ u,
        (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) x u)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
          ⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e₀ x u)⟩) ∧
      (∀ t : Fin 1 → ℝ, 2 / 3 ≤ t 0 → ∀ x,
        extendZeroProd R 2 (H t x) = extendZeroProd r' 2 (e₁ (h x)) ∧ ∀ u,
        (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) x u)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
          ⟨g₁ (h x), A₁ (h x)
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) (e₁ ∘ h) x u)⟩) ∧
      Continuous g ∧
      Continuous (fun z : ((Fin 1 → ℝ) × S) × ((Fin R → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
      (∀ t x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
          (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) x
            (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
      ∃ Φ : C(ℝ × S, TotalInf 2 1), Function.Injective Φ ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ ∧
        (∀ t x, (Φ (t, x)).2.2.1 1 = t) ∧
        (∀ x, ((Φ (0, x)).1, (Φ (0, x)).2.1, ExtSimplex.vertex (0 : Fin 1)) =
          Total.toInf ((e₀ x).1, (e₀ x).2, ExtSimplex.vertex (0 : Fin 1))) ∧
        ∀ x, ((Φ (1, x)).1, (Φ (1, x)).2.1, ExtSimplex.vertex (0 : Fin 1)) =
          Total.toInf ((e₁ (h x)).1, (e₁ (h x)).2, ExtSimplex.vertex (0 : Fin 1)) := by
  have hdh : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) h x) := fun x => by
    obtain ⟨T, hT, -⟩ := (Manifold.Orientation.preserves_iff o o' h).1 ho x
    rw [show (⇑(mfderiv (𝓡 2) (𝓡 2) h x)) = T from funext fun v => (hT v).symm]
    exact T.bijective
  obtain ⟨N, R, K, P, P', L, hr, hr', hK, hdK, hP, hP', hL, hL0, hL1, hL2, hinjL, hkill⟩ :=
    exists_interpolation he hinj hd (he'.comp h.contMDiff) (hinj'.comp h.injective)
      fun x u u' huu => (hdh x).1 (hd' _ ((mfderiv_comp_apply x (he'.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)) u).symm.trans (huu.trans
          (mfderiv_comp_apply x (he'.mdifferentiableAt (by simp))
            (h.contMDiff.mdifferentiableAt (by simp)) u'))))
  let H' : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ) := fun t x => L (t 0) (K x)
  have hdH : ∀ t x u, mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H' t) x u =
      L (t 0) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x u) := fun t x u =>
    mfderiv_continuousLinearMap_comp (L (t 0)) (hK.mdifferentiableAt (by simp)) u
  have hdi : ∀ t x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H' t) x) :=
    fun t x => (injective_iff_map_eq_zero _).2 fun u hu =>
      hkill (t 0) x u ((hdH t x u).symm.trans hu)
  have hH0 : H' (fun _ => 0) = fun x => padProd r R 2 (e₀ (id x)) := funext fun x =>
    (hL0 _).trans (congrArg _ (hP x))
  have hH1 : H' (fun _ => 1) = fun x => padProd r' R 2 (e₁ (h x)) := funext fun x =>
    (hL1 _).trans (congrArg _ (hP' x))
  obtain ⟨g', A', hg', hA', hpos', hends⟩ := exists_linearMaps_isotopy (o := o) hφ
    (D := euclidDeriv K) (fun x => (euclid N 2).injective.comp (hdK x)) (continuous_euclidDeriv hK)
    (H := H') hdi (Λ := fun t => (L (t 0)).comp (euclid N 2).symm.toContinuousLinearMap)
    ((hL.continuous.comp (continuous_apply 0)).clm_comp continuous_const)
    (fun t x v => (hdH t x v).trans (congrArg (L (t 0)) ((euclid N 2).symm_apply_apply _).symm))
    (g₀ := g₀) (g₁ := g₁ ∘ h) hg₀ (hg₁.comp h.continuous)
    (fun x => (A₀ x).comp (padProd R r 2).toLinearMap)
    (fun x => (A₁ (h x)).comp (padProd R r' 2).toLinearMap)
    (hA₀.comp (continuous_fst.prodMk ((padProd R r 2).continuous.comp continuous_snd)))
    (hA₁.comp ((h.continuous.comp continuous_fst).prodMk
      ((padProd R r' 2).continuous.comp continuous_snd)))
    (fun x b hb => by
      rw [hH0]
      exact positive_comp hr he contMDiff_id (Manifold.Orientation.Preserves.id o) A₀ hpos₀ x b hb)
    (fun x b hb => by
      rw [hH1]
      exact positive_comp hr' he' h.contMDiff ho A₁ hpos₁ x b hb)
  -- the motion rests at the ends
  let s : (Fin 1 → ℝ) → ℝ := fun t => Real.smoothTransition (3 * t 0 - 1)
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hs0 : ∀ t : Fin 1 → ℝ, t 0 ≤ 1 / 3 → (fun _ : Fin 1 => s t) = fun _ => 0 := fun t ht =>
    funext fun _ => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs1 : ∀ t : Fin 1 → ℝ, 2 / 3 ≤ t 0 → (fun _ : Fin 1 => s t) = fun _ => 1 := fun t ht =>
    funext fun _ => Real.smoothTransition.one_of_one_le (by linarith)
  let H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ) := fun t => H' fun _ => s t
  let g : (Fin 1 → ℝ) × S → X := fun q => g' (fun _ => s q.1, q.2)
  let A : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q) := fun q => A' (fun _ => s q.1, q.2)
  have hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
      (fun z : (Fin 1 → ℝ) × S => H z.1 z.2) :=
    ((hL.comp hs).contMDiff.comp contMDiff_fst).clm_apply (hK.comp contMDiff_snd)
  have htime : Continuous fun q : (Fin 1 → ℝ) × S => ((fun _ : Fin 1 => s q.1), q.2) :=
    (continuous_pi fun _ => hs.continuous.comp continuous_fst).prodMk continuous_snd
  have hg : Continuous g := hg'.comp htime
  have hA : Continuous fun z : ((Fin 1 → ℝ) × S) × ((Fin R → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2) :=
    hA'.comp ((htime.comp continuous_fst).prodMk continuous_snd)
  have hpos := fun t => hpos' fun _ : Fin 1 => s t
  have hval : ∀ {c t : Fin 1 → ℝ}, (fun _ : Fin 1 => s t) = c → ∀ x u,
      (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) x u)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
      ⟨g' (c, x), A' (c, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H' c) x u)⟩ := by
    rintro c t rfl x u
    rfl
  -- the values at the ends
  have hv₀ : ∀ x u, (⟨g' (fun _ => 0, x), A' (fun _ => 0, x)
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H' fun _ => 0) x u)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
      ⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e₀ x u)⟩ := fun x u => by
    refine (hends x u).1.trans ?_
    change (⟨g₀ x, A₀ x (padProd R r 2 _)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = _
    rw [hH0, mfderiv_clm_comp_comp (padProd _ R 2) he contMDiff_id x u]
    refine congrArg (fun w => TotalSpace.mk' _ (g₀ x) (A₀ x w)) ((padProd_padProd hr _).trans ?_)
    rw [mfderiv_id]
    rfl
  have hv₁ : ∀ x u, (⟨g' (fun _ => 1, x), A' (fun _ => 1, x)
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H' fun _ => 1) x u)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
      ⟨g₁ (h x), A₁ (h x)
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) (e₁ ∘ h) x u)⟩ := fun x u => by
    refine (hends x u).2.trans ?_
    change (⟨g₁ (h x), A₁ (h x) (padProd R r' 2 _)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = _
    rw [hH1, mfderiv_clm_comp_comp (padProd _ R 2) he' h.contMDiff x u]
    exact congrArg (fun w => TotalSpace.mk' _ (g₁ (h x)) (A₁ (h x) w))
      ((padProd_padProd hr' _).trans (mfderiv_comp_apply x (he'.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)) u).symm)
  have hbdd : Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × S => (H z.1 z.2).1) := by
    refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
      (continuous_fst.comp ((hL.continuous.comp continuous_fst).clm_apply
        (hK.continuous.comp continuous_snd)))).isBounded.subset ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    exact ⟨(s t, x), ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩,
      rfl⟩
  let I : ∀ i : Fin (0 + 2), IntSimplex (loopIndex 2 (zeroIndex 0) i).len 1 := fun i =>
    plateauIntervals (p.1.1 i) (p'.1.1 i)
  have hbtw : ∀ t x i, (I i).b 0 (timePoint t) < (H t x).2 i ∧
      (H t x).2 i < (I i).a (Fin.last _) (timePoint t) := fun t x i => by
    have hv : (H t x).2 i = (1 - s t) * (e₀ x).2 i + s t * (e₁ (h x)).2 i := by
      change (L (s t) (K x)).2 i = _
      rw [hL2, hP, hP']
      rfl
    have hb := Real.smoothTransition.nonneg (3 * t 0 - 1)
    have hb' := Real.smoothTransition.le_one (3 * t 0 - 1)
    obtain ⟨h1, h2⟩ := hI x i
    obtain ⟨h1', h2'⟩ := hI' (h x) i
    rw [hv]
    simp only [I, plateauIntervals, s, show (timePoint t).1 1 = t 0 from rfl]
    rcases hb.eq_or_lt with h4 | h4
    · rw [← h4]
      constructor <;> simpa
    · constructor <;> nlinarith
  have hIv : ∀ (i : Fin 2) j, (I j).spatial (fun _ : Fin (0 + 1) => i) =
      ![p.1.1 j, p'.1.1 j] i := fun i j => spatial_plateauIntervals _ _ i
  have hpad : ∀ {k : ℕ} (hk : k ≤ R) (u : (Fin k → ℝ) × (Fin 2 → ℝ)),
      extendZeroProd R 2 (padProd k R 2 u) = extendZeroProd k 2 u := fun hk u =>
    extendZeroProd_padProd hk 2 u
  obtain ⟨σ, hσI, hσG, hσf, hσe, Φ, hΦi, hΦr, hΦt, hΦ⟩ := exists_surfaceEdge hH
    (fun t => hinjL (s t)) (fun t => hdi fun _ => s t) hbdd I hbtw hg A hA
    fun q v hv => eq_zero_of_positive (e := H q.1) (g := fun x => g (q.1, x))
      (fun x => A (q.1, x)) (hpos q.1 q.2) hv
  refine ⟨σ, R, H, g, A, hσf, hσe 0 p (hIv 0) ?_,
    hσe 1 p' (hIv 1) ?_,
    hσG, hH, fun t => hinjL (s t), hbdd, hσI, hσI ▸ hbtw, fun t x => ⟨s t,
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩,
    fun t ht x => ?_, fun t ht x => ?_, hg, hA, hpos, Φ, hΦi, hΦr, hΦt, fun x => ?_, fun x => ?_⟩
  · rw [graph_eq_of_immersion p hd hsupp A₀ hmem₀]
    simp only [Fin.val_zero, Nat.cast_zero]
    have eH : H (fun _ => 0) = fun x => padProd r R 2 (e₀ (id x)) :=
      (congrArg H' (hs0 (fun _ => 0) (by norm_num))).trans hH0
    rw [eH]
    refine (surfaceGraph_comp hr he contMDiff_id Function.surjective_id
      (fun x v => ⟨v, by rw [mfderiv_id]; rfl⟩) fun x u => ?_).symm
    have e := (hval (t := fun _ => 0) (hs0 (fun _ => 0) (by norm_num)) x u).trans (hv₀ x u)
    rw [eH] at e
    refine (congrArg (fun a : ℝ => TotalSpace.mk' _ (g (fun _ => a, x)) (A (fun _ => a, x) _))
      Nat.cast_zero).trans (e.trans ?_)
    rw [mfderiv_id]
    rfl
  · rw [graph_eq_of_immersion p' hd' hsupp' A₁ hmem₁]
    simp only [Fin.val_one, Nat.cast_one]
    have eH : H (fun _ => 1) = fun x => padProd r' R 2 (e₁ (h x)) :=
      (congrArg H' (hs1 (fun _ => 1) (by norm_num))).trans hH1
    rw [eH]
    refine (surfaceGraph_comp hr' he' h.contMDiff h.surjective (fun x => (hdh x).2)
      fun x u => ?_).symm
    have e := (hval (t := fun _ => 1) (hs1 (fun _ => 1) (by norm_num)) x u).trans (hv₁ x u)
    rw [eH] at e
    refine (congrArg (fun a : ℝ => TotalSpace.mk' _ (g (fun _ => a, x)) (A (fun _ => a, x) _))
      Nat.cast_one).trans (e.trans ?_)
    exact congrArg (fun w => TotalSpace.mk' _ (g₁ (h x)) (A₁ (h x) w))
      (mfderiv_comp_apply x (he'.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)) u)
  · refine (hL2 _ _).trans ?_
    rw [hP, hP']
    rfl
  · exact ⟨(congrArg (extendZeroProd R 2) ((congrFun (congrArg H' (hs0 t ht)) x).trans
      (congrFun hH0 x))).trans (hpad hr _),
        fun u => (hval (hs0 t ht) x u).trans (hv₀ x u)⟩
  · exact ⟨(congrArg (extendZeroProd R 2) ((congrFun (congrArg H' (hs1 t ht)) x).trans
      (congrFun hH1 x))).trans (hpad hr' _),
        fun u => (hval (hs1 t ht) x u).trans (hv₁ x u)⟩
  · rw [hΦ]
    exact (congrArg (fun u => Total.toInf (u.1, u.2, ExtSimplex.vertex (0 : Fin 1)))
      ((congrFun (congrArg H' (hs0 (fun _ => 0) (by norm_num))) x).trans (congrFun hH0 x))).trans
        (toInf_padProd hr 2 _ _)
  · rw [hΦ]
    exact (congrArg (fun u => Total.toInf (u.1, u.2, ExtSimplex.vertex (0 : Fin 1)))
      ((congrFun (congrArg H' (hs1 (fun _ => 1) (by norm_num))) x).trans (congrFun hH1 x))).trans
        (toInf_padProd hr' 2 _ _)

end FusionFieldTheory.Stabilise
