/-
Families of surfaces with one area form whose symmetric products are identified near one of them.
-/
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea

/-!
# Trivialised families of surfaces

The setting of the change of complex structure in Ozsváth and Szabó, Holomorphic disks, p.50:
surfaces `T a` with the area form of the fixed one, and diffeomorphisms `Φ a` of the symmetric
products that are induced by those of the surfaces off a closed set `W`.

## Main definitions

* `FloerAnalysis.tupleMap`: a tuple of the surface, read at the parameter `a`.
* `FloerAnalysis.comparisonMap`: the continuous self map of `Sym^d(S)` given by `Φ a`.
* `FloerAnalysis.IsTrivialisedFamily`: the hypotheses on the family.

## Main results

* `FloerAnalysis.IsTrivialisedFamily.mk_comp_mem_image`: the neighbourhood of the diagonal at
  the parameter `a`.
* `FloerAnalysis.mfderiv_tupleMap_eq_pullbackPath`, `FloerAnalysis.eq_I_mul_of_mfderiv_tupleMap`:
  the complex structure of `T a` on the factors, read by the pulled back one.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  SymmetricProductSpace

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  (h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a)
  (Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d)

/-- The tuple `p` of points of `S`, carried to `T a` and read back in `Sym^d(S)` by `Φ a`. -/
def tupleMap (a : P) (p : Fin d → S) : SymmetricProductSpace S d :=
  (Φ a).symm (mk fun k => h a (p k))

/-- The self map of `Sym^d(S)` that follows `Φ a` by the inverse of the map of the surfaces. -/
def comparisonMap (a : P) (x : SymmetricProductSpace S d) : SymmetricProductSpace S d :=
  SymmetricProductSpace.map (h a).symm (Φ a x)

/-- On the open set `U` of parameters the surfaces `T a` have the area form of `g`, and the
diffeomorphisms `Φ a` are induced by the maps of the surfaces off the closed set `W`, everywhere
at `a₀`, and depend smoothly on the parameter, as do the complex structures pulled back by
them. -/
structure IsTrivialisedFamily
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    (g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x)
    (U : Set P) (a₀ : P) (W : Set (SymmetricProductSpace S d)) : Prop where
  isOpen_params : IsOpen U
  base_mem : a₀ ∈ U
  isClosed_support : IsClosed W
  apply_of_notMem : ∀ a ∈ U, ∀ p : Fin d → S, mk p ∉ W → Φ a (mk p) = mk fun k => h a (p k)
  apply_base : ∀ p : Fin d → S, Φ a₀ (mk p) = mk fun k => h a₀ (p k)
  invariant : ∀ a ∈ U, IsInvariantI (g' a)
  area_eq : ∀ a ∈ U, ∀ (x : S) (v w : ℂ),
    (g' a).inner (h a x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x w) =
      g.inner x (Complex.I * v) w
  contMDiffOn_tupleMap : ContMDiffOn
    (𝓘(ℝ, P).prod (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))) 𝓘(ℝ, Fin d → ℂ) 1
    (fun q : P × (Fin d → S) => tupleMap h Φ q.1 q.2) (U ×ˢ univ)
  contDiffOn_pullback : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
    (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients
      (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (T b.1) d))) x₀ b.2)
    (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [Nonempty S] [∀ a, Nonempty (T a)]
  [∀ a, RiemannSurface (T a)] in
/-- A diffeomorphism of the surfaces gives a smooth map of the products. -/
theorem contMDiff_comp_tuple (a : P) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) ∞
      (fun p : Fin d → S => fun k => h a (p k)) := fun p => by
  refine (contMDiffAt_iff_target
    (I' := ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))).2 ⟨(continuous_pi fun k =>
      (h a).continuous.comp (continuous_apply k)).continuousAt, ?_⟩
  refine contMDiffAt_pi_space.2 fun k => ?_
  exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := h a (p k))).comp p
    (((h a).contMDiff (p k)).comp p (Manifold.contMDiff_pi_apply (n := ∞)
      (fun _ : Fin d => 𝓘(ℝ, ℂ)) (M := fun _ : Fin d => S) k p))

variable {h Φ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The tuples with given comparison value. -/
theorem map_comparisonMap (a : P) (x : SymmetricProductSpace S d) :
    SymmetricProductSpace.map (h a) (comparisonMap h Φ a x) = Φ a x := by
  rw [comparisonMap, SymmetricProductSpace.map_map]
  exact (SymmetricProductSpace.map_congr fun y _ => (h a).apply_symm_apply y).trans
    (SymmetricProductSpace.map_id' _)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A tuple read at the parameter `a` is carried back to itself. -/
theorem comparisonMap_tupleMap (a : P) (p : Fin d → S) :
    comparisonMap h Φ a (tupleMap h Φ a p) = mk p := by
  rw [comparisonMap, tupleMap, Diffeomorph.apply_symm_apply, SymmetricProductSpace.map_mk]
  exact congrArg mk (funext fun k => (h a).symm_apply_apply (p k))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The tuples that a point of `Sym^d(S)` comes from at the parameter `a`. -/
theorem tupleMap_eq_of_comparisonMap {a : P} {x : SymmetricProductSpace S d} {p : Fin d → S}
    (hx : comparisonMap h Φ a x = mk p) : tupleMap h Φ a p = x := by
  rw [tupleMap, show (mk fun k => h a (p k)) = Φ a x from ?_, Diffeomorph.symm_apply_apply]
  rw [← map_comparisonMap (h := h) a x, hx, SymmetricProductSpace.map_mk]
  rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The derivative of a tuple read at the parameter `a`, carried to `T a`. -/
theorem mfderiv_apply_tupleMap (a : P) (p : Fin d → S) (v : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) (tupleMap h Φ a p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (tupleMap h Φ a) p v) =
      mkDeriv (fun k => h a (p k)) fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (v k) := by
  have hH := ((contMDiff_comp_tuple h a) p).mdifferentiableAt (n := ∞) (by simp)
  have hmk' : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin d → ℂ) (mk : (Fin d → T a) → SymmetricProductSpace (T a) d)
      (fun k => h a (p k)) := (contMDiff_mk_real _).mdifferentiableAt one_ne_zero
  have hd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (tupleMap h Φ a) p :=
    ((Φ a).symm.mdifferentiable (by simp) _).comp p (hmk'.comp p hH)
  have h1 := ContinuousLinearMap.ext_iff.1
    (mfderiv_comp p ((Φ a).mdifferentiable (by simp) _) hd) v
  have hfun : (Φ a ∘ tupleMap h Φ a) =
      ((mk : (Fin d → T a) → SymmetricProductSpace (T a) d) ∘
        fun p : Fin d → S => fun k => h a (p k)) :=
    funext fun q => (Φ a).apply_symm_apply _
  rw [hfun] at h1
  refine h1.symm.trans ((ContinuousLinearMap.ext_iff.1 (mfderiv_comp p hmk' hH) v).trans ?_)
  exact congrArg (mkDeriv _) (funext fun k => mfderiv_comp_tuple_apply (h a).contMDiff p v k)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The pulled back complex structure acts on the image of a tuple of tangent vectors as `i` on
the tuple of their images in `T a`. -/
theorem mfderiv_apply_pullbackPath_tupleMap (a : P) (p : Fin d → S) (v : Fin d → ℂ) (s : ℝ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) (tupleMap h Φ a p)
        (pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) s
          (tupleMap h Φ a p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            (tupleMap h Φ a) p v)) =
      mkDeriv (fun k => h a (p k)) (Complex.I •
        (show Fin d → ℂ from fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (v k))) := by
  rw [intertwines_pullbackPath (Φ a) _ s, mfderiv_apply_tupleMap, mkDeriv_smul_I]
  rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `dh` carries `w` to `i` times the image of `v` on every factor, then the pulled back
complex structure carries the image of `v` to that of `w`. -/
theorem mfderiv_tupleMap_eq_pullbackPath {a : P} {p : Fin d → S} {v w : Fin d → ℂ}
    (hvw : ∀ k, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (w k)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (v k))) (s : ℝ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (tupleMap h Φ a) p w =
      pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) s
        (tupleMap h Φ a p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (tupleMap h Φ a) p v) := by
  refine mfderiv_injective (Φ a) _ ?_
  rw [mfderiv_apply_pullbackPath_tupleMap, mfderiv_apply_tupleMap]
  exact congrArg (mkDeriv _) (funext fun k => hvw k)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- At a tuple of distinct points the pulled back complex structure is `i` on every factor. -/
theorem eq_I_mul_of_mfderiv_tupleMap {a : P} {p : Fin d → S} (hp : Injective p)
    {v w : Fin d → ℂ} {s : ℝ}
    (hvw : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (tupleMap h Φ a) p w =
      pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) s
        (tupleMap h Φ a p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (tupleMap h Φ a) p v)) (k : Fin d) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (w k)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (v k)) := by
  have h1 := congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) (tupleMap h Φ a p)) hvw
  rw [mfderiv_apply_pullbackPath_tupleMap, mfderiv_apply_tupleMap] at h1
  exact congrFun ((bijective_mkDeriv ((h a).injective.comp hp)).1 h1) k

namespace IsTrivialisedFamily

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)

include hF

/-- Off `W` the comparison map is the identity. -/
theorem comparisonMap_of_notMem (ha : a ∈ U) {x : SymmetricProductSpace S d} (hx : x ∉ W) :
    comparisonMap h Φ a x = x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [comparisonMap, hF.apply_of_notMem a ha p hx, SymmetricProductSpace.map_mk]
  exact congrArg SymmetricProductSpace.mk (funext fun k => (h a).symm_apply_apply (p k))

/-- At the base parameter the comparison map is the identity. -/
theorem comparisonMap_base (x : SymmetricProductSpace S d) : comparisonMap h Φ a₀ x = x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [comparisonMap, hF.apply_base p, SymmetricProductSpace.map_mk]
  exact congrArg SymmetricProductSpace.mk (funext fun k => (h a₀).symm_apply_apply (p k))

/-- Off `W` a tuple read at the parameter `a` is its image in `Sym^d(S)`. -/
theorem tupleMap_of_notMem (ha : a ∈ U) {p : Fin d → S} (hp : SymmetricProductSpace.mk p ∉ W) :
    tupleMap h Φ a p = SymmetricProductSpace.mk p :=
  tupleMap_eq_of_comparisonMap (hF.comparisonMap_of_notMem ha hp)

/-- Off `W` the derivative of a tuple read at the parameter `a` is that of the quotient map. -/
theorem mfderiv_tupleMap_of_notMem (ha : a ∈ U) {p : Fin d → S}
    (hp : SymmetricProductSpace.mk p ∉ W) (v : Fin d → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (tupleMap h Φ a) p v = mkDeriv p v := by
  have hev : tupleMap h Φ a =ᶠ[𝓝 p] SymmetricProductSpace.mk := ?_
  · exact ContinuousLinearMap.ext_iff.1 hev.mfderiv_eq v
  filter_upwards [(hF.isClosed_support.isOpen_compl.preimage
    SymmetricProductSpace.mk.continuous).mem_nhds hp] with q hq
  exact hF.tupleMap_of_notMem ha hq

/-- The image of `V` by `Φ a` contains the tuples of `T a` that come from `V`. -/
theorem mk_comp_mem_image (ha : a ∈ U) (hWV : W ⊆ V) {p : Fin d → S}
    (hp : SymmetricProductSpace.mk p ∈ V) :
    (SymmetricProductSpace.mk fun k => h a (p k)) ∈ Φ a '' V := by
  refine ⟨tupleMap h Φ a p, ?_, (Φ a).apply_symm_apply _⟩
  by_contra hn
  have hW : tupleMap h Φ a p ∉ W := fun hW => hn (hWV hW)
  rw [← hF.comparisonMap_of_notMem ha hW, comparisonMap_tupleMap] at hn
  exact hn hp

/-- On a factor the area of `v` and `j_a v` is the squared length of `v` at the parameter `a`. -/
theorem inner_I_mul_eq_of_mfderiv (ha : a ∈ U) {x : S} {v w : ℂ}
    (hvw : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x w) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v)) :
    g.inner x (Complex.I * v) w = (g' a).inner (h a x)
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v)
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v) := by
  rw [← hF.area_eq a ha x v w, hvw]
  exact hF.invariant a ha _ _ _

end IsTrivialisedFamily

end FloerAnalysis
