/-
The graphs of bounded loops on windows and the ambient varieties in which they are points.
-/
import Canon.LanglandsStatement.Satake.LoopPoint
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Band
import Canon.Lemmas.LanglandsSatake.GraphMinors
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints

/-!
# Graphs of bounded loops

Write `W_M = t⁻ᴹ Λ₀ / tᴹ Λ₀` for a window.  A loop `g` of level `N` maps `t⁻ᴹ Λ₀` into
`t⁻ᴹ⁻ᴺ Λ₀`, and the pairs of classes `([P], [ρ(g) P])` form a subspace `Γ_g` of `W_M × W_{M+N}`
that maps onto `W_M` and meets `W_M × 0` in zero.  These two properties cut an open subscheme, the
graph ambient, out of the Grassmannians of `W_M × W_L`.  For `M = N` the graph fixes `g` up to an
arc congruent to `1` modulo `t^{2N}`, so the closure of these points stands for the torsor under
the jets of order `2N` over the part `Gr^{(N)}` of the affine Grassmannian.

## Main definitions

* `LanglandsSatake.graphAmbient ρ M L`: the open subscheme of graphs.
* `LanglandsSatake.graphWindow`, `LanglandsSatake.graphPoint`: the graph of a loop and its point.
* `LanglandsSatake.loopGraphLocus ρ M N`: the closure of the points of the loops of level `N`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake

section Factor

variable (K : Type u) [CommRing K] (ι κ : Type u) [Fintype ι] [Fintype κ]

/-- In the Grassmannian of dimension `d` of `K^ι × K^κ`, the row spans `Γ` mapping onto `K^ι`
(some minor contains all columns of `ι`) and injectively to `K^κ` (some minor lies in `κ`). -/
def graphOpensOfDim (d : ℕ) : (Grassmannian.scheme K (ι ⊕ κ) d).Opens :=
  (⨆ J : Fin d → κ, Proj.basicOpen (Grassmannian.grading K (ι ⊕ κ) d)
      (Grassmannian.coordinate (Sum.inr ∘ J))) ⊓
    ⨆ J : {J : Fin d → ι ⊕ κ // ∀ a, Sum.inl a ∈ Set.range J},
      Proj.basicOpen (Grassmannian.grading K (ι ⊕ κ) d) (Grassmannian.coordinate J.1)

/-- The open set of graphs in the disjoint union of the Grassmannians of `K^ι × K^κ`. -/
def graphOpens : (latticeFactor K (ι ⊕ κ)).left.Opens :=
  ⨆ d : Fin (Fintype.card (ι ⊕ κ) + 1),
    latticeFactorι K (ι ⊕ κ) d ''ᵁ graphOpensOfDim K ι κ d

/-- The scheme of graphs from `K^ι` to `K^κ`. -/
def graphFactor : Over (Spec (CommRingCat.of K)) :=
  Over.mk ((graphOpens K ι κ).ι ≫ (latticeFactor K (ι ⊕ κ)).hom)

/-- The graphs as subspaces of `K^ι × K^κ`. -/
def graphFactorι : graphFactor K ι κ ⟶ latticeFactor K (ι ⊕ κ) :=
  Over.homMk (graphOpens K ι κ).ι rfl

/-- The graphs form an open subscheme of the Grassmannians. -/
theorem isOpenImmersion_graphFactorι : IsOpenImmersion (graphFactorι K ι κ).left :=
  inferInstanceAs (IsOpenImmersion (graphOpens K ι κ).ι)

variable {K ι κ} in
/-- A map to the Grassmannians whose image consists of graphs, as a map to the graphs. -/
def liftGraphFactor {T : Over (Spec (CommRingCat.of K))} (p : T ⟶ latticeFactor K (ι ⊕ κ))
    (h : ∀ x, p.left.base x ∈ graphOpens K ι κ) : T ⟶ graphFactor K ι κ :=
  haveI := isOpenImmersion_graphFactorι K ι κ
  Over.homMk
    (IsOpenImmersion.lift (graphFactorι K ι κ).left p.left (by
      rintro _ ⟨x, rfl⟩
      exact (Scheme.Opens.range_ι _).ge (h x)))
    ((congrArg (_ ≫ ·) (Over.w (graphFactorι K ι κ)).symm).trans
      ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w p)))

variable {K ι κ} in
/-- The lift is the given map. -/
theorem liftGraphFactor_comp {T : Over (Spec (CommRingCat.of K))}
    (p : T ⟶ latticeFactor K (ι ⊕ κ)) (h : ∀ x, p.left.base x ∈ graphOpens K ι κ) :
    liftGraphFactor p h ≫ graphFactorι K ι κ = p :=
  haveI := isOpenImmersion_graphFactorι K ι κ
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

end Factor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The graph ambient of levels `M` and `L`: over the representations of the realisation, the
product of the open subschemes of the Grassmannians of `W_M × W_L`, `W_M = t⁻ᴹ Λ₀ / tᴹ Λ₀`,
formed by the subspaces that map onto `W_M` and meet `W_M × 0` only in zero, a point standing for
the span of the rows of its matrix (the functor of points records the kernel).  These are the
graphs of the injective linear maps `W_M → W_L / U`, `U` a subspace of `W_L`.  A loop `g` of
level `N` gives a point for `L = M + N`, the pairs `([P], [ρ(g) P])`, so this is to bounded loops
what the lattice ambient is to lattices.

See more: standard notion (the open subscheme of the Grassmannians of a direct sum formed by the graphs of injective linear maps into quotients of the second summand, here for two windows)
Convention: a point stands for the row span of its matrix, not for the kernel; one factor for each representation of the realisation; defined for all levels `M`, `L`, and a point need not come from a loop. -/
def graphAmbient (M L : ℕ) : Over (Spec (CommRingCat.of k)) :=
  ∏ᶜ fun j : Fin ρ.count => graphFactor k (ρ.Slots j M) (ρ.Slots j L)

/-- The graph ambient is smooth. -/
theorem smooth_graphAmbient (M L : ℕ) : Smooth (graphAmbient ρ M L).hom := by
  have := isMultiplicative_smooth.{u}
  have := isZariskiLocalAtSource_smooth.{u}
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  refine ObjectProperty.prop_product (P := MorphismProperty.overObj @Smooth.{u}) fun j => ?_
  have h : Smooth (latticeFactor k (ρ.Slots j M ⊕ ρ.Slots j L)).hom :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) fun d =>
      Grassmannian.smooth_toBase k (ρ.Slots j M ⊕ ρ.Slots j L) d
  exact inferInstanceAs (Smooth ((graphOpens k (ρ.Slots j M) (ρ.Slots j L)).ι ≫
    (latticeFactor k (ρ.Slots j M ⊕ ρ.Slots j L)).hom))

/-- The graph ambient is smooth, as an instance. -/
instance instSmoothGraphAmbient (M L : ℕ) : Smooth (graphAmbient ρ M L).hom :=
  smooth_graphAmbient ρ M L

section Loop

variable {K : Type u} [Field K] [Algebra k K]

/-- The classes in `W_M` and `W_L` of a vector `P` and of `ρ(g) P`; the slot `(a, s)` of level
`M` is the coefficient of `t^{s - M} e_a`. -/
def graphMap (M L : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count) :
    (Fin (ρ.size j) → LaurentSeries K) →ₗ[K] (ρ.Slots j M ⊕ ρ.Slots j L → K) where
  toFun P := Sum.elim (fun p => (P p.down.1).coeff ((p.down.2.1 : ℤ) - M))
    (fun p => (LaurentSeries.mulVecLinear (ρ.matrix g j) P p.down.1).coeff
      ((p.down.2.1 : ℤ) - L))
  map_add' P Q := funext fun p => by cases p <;> simp
  map_smul' c P := funext fun p => by cases p <;> simp

/-- The graph of a loop on windows: the pairs `([P], [ρ(g) P])` in `W_M × W_L`, for `P` in
`t⁻ᴹ Λ₀`.  For `L ≥ M + N`, `g` of level `N`, these are the pairs `(v, w)` with
`w ≡ ρ(g) v` modulo `ρ(g) tᴹ Λ₀`.  It is only used for such `L`; otherwise the lower
coefficients are dropped. -/
def graphWindow (M L : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count) :
    Submodule K (ρ.Slots j M ⊕ ρ.Slots j L → K) :=
  Submodule.map (graphMap ρ M L g j) (LaurentSeries.bound (-M : ℤ))

variable {M N : ℕ} {g : LoopGroup k H K}

/-- The graph of a loop maps onto the first window. -/
theorem exists_mem_graphWindow (L : ℕ) (j : Fin ρ.count) (f : ρ.Slots j M → K) :
    ∃ v ∈ graphWindow ρ M L g j, v ∘ Sum.inl = f := by
  refine ⟨_, Submodule.mem_map_of_mem
    (LaurentSeries.windowVec_mem_bound fun p => f ⟨p⟩), funext fun p => ?_⟩
  exact congr_fun (LaurentSeries.truncate_windowVec fun p => f ⟨p⟩) p.down

/-- The graph of a loop of level `N` meets `W_M × 0` only in zero. -/
theorem eq_zero_of_mem_graphWindow (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    {v : ρ.Slots j M ⊕ ρ.Slots j (M + N) → K} (hv : v ∈ graphWindow ρ M (M + N) g j)
    (h : v ∘ Sum.inr = 0) : v = 0 := by
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hv
  have hinv : ∀ a b, ρ.matrix g⁻¹ j a b =
      g.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b)) := fun a b => by
    have e : g = HopfAlgebra.pointsMap k H g.val.ofConv (HopfAlgebra.universalPoint k H) :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
    conv_lhs => rw [e, ← map_inv]
    rfl
  have hone : ρ.matrix g⁻¹ j * ρ.matrix g j = 1 := by
    refine (HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) (g⁻¹).val g.val).symm.trans ?_
    refine (congrArg (fun x : LoopGroup k H K => ρ.matrix x j) (inv_mul_cancel g)).trans ?_
    exact HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  have hQ : Matrix.mulVec (ρ.matrix g j) P ∈ LaurentSeries.bound ((M + N : ℕ) : ℤ) := by
    intro a m hm
    rcases lt_or_ge m (-((M + N : ℕ) : ℤ)) with h' | h'
    · exact LaurentSeries.mulVec_mem_bound (fun a b e he => (hg j a b e he).1)
        (by omega) hP a m h'
    · have := congr_fun h ⟨a, ⟨(m + (M + N : ℕ)).toNat, by omega⟩⟩
      simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Sum.elim_inr,
        LaurentSeries.mulVecLinear_apply, Pi.zero_apply] at this
      rwa [show (((m + (M + N : ℕ)).toNat : ℕ) : ℤ) - (M + N : ℕ) = m by omega] at this
  have hP' : P ∈ LaurentSeries.bound (M : ℤ) := by
    have := LaurentSeries.mulVec_mem_bound (A := ρ.matrix g⁻¹ j) (m := -(N : ℤ)) (q := (M : ℤ))
      (fun a b e he => (congrArg (HahnSeries.coeff · e) (hinv a b)).trans (hg j a b e he).2)
      (by omega) hQ
    rwa [Matrix.mulVec_mulVec, hone, Matrix.one_mulVec] at this
  funext p
  rcases p with p | p
  · exact hP' p.down.1 _ (by omega)
  · exact congr_fun h p

theorem finrank_graphWindow_lt (M L : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count) :
    Module.finrank K (graphWindow ρ M L g j) <
      Fintype.card (ρ.Slots j M ⊕ ρ.Slots j L) + 1 := by
  refine Nat.lt_succ_of_le ((Submodule.finrank_le _).trans ?_)
  simp

theorem mem_graphOpens_subspacePoint (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    (x : PrimeSpectrum K) :
    (MatrixRealisation.subspacePoint (k := k) (graphWindow ρ M (M + N) g j)
      (finrank_graphWindow_lt ρ M (M + N) g j)).left.base x ∈
        graphOpens k (ρ.Slots j M) (ρ.Slots j (M + N)) := by
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨_, finrank_graphWindow_lt ρ M (M + N) g j⟩, ?_⟩
  have hframe := (Grassmannian.exists_frame (graphWindow ρ M (M + N) g j)).choose_spec.choose_spec
  set F := (Grassmannian.exists_frame (graphWindow ρ M (M + N) g j)).choose
  have hli : LinearIndependent K F.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, hframe.2]
  have hmem : ∀ J : Fin (Module.finrank K (graphWindow ρ M (M + N) g j)) →
      ρ.Slots j M ⊕ ρ.Slots j (M + N), IsUnit (F.submatrix id J).det →
        Grassmannian.chartPoint (k := k) F _ hframe.1 x ∈
          Proj.basicOpen (Grassmannian.grading k _ _) (Grassmannian.coordinate J) := by
    intro J hJ
    have e := Grassmannian.chartPoint_preimage_basicOpen (k := k) F hframe.1 J
    have hx : x ∈ PrimeSpectrum.basicOpen (F.submatrix id J).det :=
      fun hx => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hJ)
    rw [← e] at hx
    exact hx
  refine ⟨Grassmannian.chartPoint (k := k) F _ hframe.1 x, ⟨?_, ?_⟩, rfl⟩
  · obtain ⟨J, hJ⟩ := exists_minor_inr hli fun v hv =>
      eq_zero_of_mem_graphWindow ρ hg j (hframe.2 ▸ hv)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨J, hmem _ hJ⟩
  · obtain ⟨J, hsub, hJ⟩ := exists_minor_inl hli fun f => by
      rw [hframe.2]
      exact exists_mem_graphWindow ρ (M + N) j f
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨J, hsub⟩, hmem _ hJ⟩

/-- The point of the graph ambient given by a loop of level `N`: in each representation its graph
on the windows of levels `M` and `M + N`. -/
def graphPoint (M N : ℕ) (g : LoopGroup k H K) (hg : ρ.IsBounded N g) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ graphAmbient ρ M (M + N) :=
  Pi.lift fun j =>
    liftGraphFactor (MatrixRealisation.subspacePoint (k := k) (graphWindow ρ M (M + N) g j)
      (finrank_graphWindow_lt ρ M (M + N) g j)) (mem_graphOpens_subspacePoint ρ hg j)

end Loop

/-- The **locus of loop graphs**: the closure in the graph ambient of levels `M`, `M + N` of the
closed points given by the graphs of the loops of level `N`.  Two such loops give one graph exactly
when they differ on the right by a loop congruent to `1` modulo `t^{2M}`, so for `M = N` this is
the part of level `N` of the congruence quotient `LG / L⁺G^{(2N)}`, a torsor under the jets of
order `2N` over the part of level `N` of the affine Grassmannian, inside a smooth variety. -/
def loopGraphLocus (M N : ℕ) : Set (graphAmbient ρ M (M + N)).left :=
  closure (Set.range fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
    (graphPoint ρ M N g.1 g.2).left.base (IsLocalRing.closedPoint k))

/-- The locus of loop graphs is closed. -/
theorem isClosed_loopGraphLocus (M N : ℕ) : IsClosed (loopGraphLocus ρ M N) :=
  isClosed_closure

end LanglandsSatake

end
