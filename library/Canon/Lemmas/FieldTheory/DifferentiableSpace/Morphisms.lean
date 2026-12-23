/-
Maps of the differentiable vector spaces that convenient vector spaces give.
-/
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Connection
import Canon.Lemmas.FieldTheory.SmoothFamilies
import Canon.Lemmas.Manifold.StructuredSubmersionSurjective

/-!
# Maps of convenient vector spaces as differentiable vector spaces

A convenient vector space gives a differentiable vector space, the sheaf of smooth maps from
manifolds to it.  The maps between these sheaves are the bounded linear maps, and they commute with
the derivatives.  So convenient vector spaces are a full subcategory of the differentiable ones.

## Main results

* `DifferentiableSpace.contMDiff_of_curves`: functions on manifolds that are smooth on curves.
* `DifferentiableSpace.existsUnique_linearMap`: maps of the sheaves come from linear maps.
* `DifferentiableSpace.isScalarlyBoundedMap_iff_exists_hom`: **bounded linear maps are the maps of
  differentiable vector spaces**, and `DifferentiableSpace.onSections_derivative`: these commute
  with the derivatives.
* `DifferentiableSpace.isScalarlyBounded_image2_iff_exists`: **bounded bilinear maps are the
  bilinear maps of differentiable vector spaces**, and `DifferentiableSpace.derivative_bilinear`:
  their Leibniz rule.
-/

open CategoryTheory Opposite Set SmallSmoothManifoldCat.Sanity
open scoped Manifold ContDiff

noncomputable section

namespace DifferentiableSpace

universe v

/-- A function on a manifold is smooth when it is smooth on every smooth curve. -/
theorem contMDiff_of_curves {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {g : M → ℝ}
    (h : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c → ContDiff ℝ ∞ fun t => g (c t)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := by
  intro p
  let e := chartAt (EuclideanSpace ℝ (Fin n)) p
  have h1 : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target :=
    LowDimensionalTopology.Boman.contDiffOn_of_curves e.open_target fun c hc hce => h _
      ((contMDiffOn_chart_symm (I := 𝓡 n) (x := p)).comp_contMDiff hc.contMDiff hce)
  have h2 : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ((g ∘ e.symm) ∘ e) e.source :=
    h1.contMDiffOn.comp contMDiffOn_chart e.mapsTo
  refine ((h2.congr fun q hq => ?_).contMDiffAt (chart_source_mem_nhds _ p))
  simp [e.left_inv hq]

variable {ι κ : Type*} {E F : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {l : ι → Module.Dual ℝ E} {m : κ → Module.Dual ℝ F} {N M : SmallSmoothManifoldCat}

/-- A map of sheaves of modules, on the sections over a manifold. -/
def onSections {F₁ F₂ : SheafOfModules.{v} smoothFunctions} (G : F₁ ⟶ F₂)
    (M : SmallSmoothManifoldCat) : Sections F₁ M →ₗ[Functions M] Sections F₂ M :=
  (G.val.app (op M)).hom

theorem onSections_restrict {F₁ F₂ : SheafOfModules.{v} smoothFunctions} (G : F₁ ⟶ F₂)
    (f : N ⟶ M) (s : Sections F₁ M) :
    onSections G N (restrict f s) = restrict f (onSections G M s) :=
  PresheafOfModules.naturality_apply G.val f.op s

/-- The constant map of the point. -/
def const (x : E) : Sections (smoothMaps l) point :=
  ofValue (fun _ => x) fun _ => contMDiff_const

/-- **Maps of the sheaves of smooth maps come from linear maps**: they are given by the values at
points. -/
theorem existsUnique_linearMap (G : smoothMaps l ⟶ smoothMaps m) :
    ∃! f : E →ₗ[ℝ] F, ∀ (M : SmallSmoothManifoldCat) (s : Sections (smoothMaps l) M) (p : M),
      value (onSections G M s) p = f (value s p) := by
  refine ⟨
    { toFun x := value (onSections G point (const x)) default
      map_add' x y := by
        rw [← value_add, ← map_add]
        rfl
      map_smul' r x := by
        have h := map_smul (onSections G point) (algebraMap ℝ (Functions point) r) (const x)
        exact congrArg (value · default) h }, fun M s p => ?_, fun f hf => ?_⟩
  · exact congrArg (value · default) (onSections_restrict G (pt p) s).symm
  · exact LinearMap.ext fun x => (hf point (const x) default).symm

section Bounded

variable (hE : IsConvenientOn (fun i (x : E) => l i x) univ) (f : E →ₗ[ℝ] F)
include hE

/-- A bounded linear map takes smooth maps to smooth maps. -/
theorem contMDiff_of_isScalarlyBoundedMap
    (hf : IsScalarlyBoundedMap (fun i (x : E) => l i x) (fun k (y : F) => m k y) univ f)
    (s : Sections (smoothMaps l) M) (k : κ) :
    ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ fun p => m k (f (value s p)) := by
  refine contMDiff_of_curves fun c hc => ?_
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 1) => p 0 := by fun_prop
  have h1 := (ConvenientCurves.isScalarlyBoundedMap_iff_contDiff hE (f := f)
    (ζ := fun k (y : F) => m k y) fun k r x _ x' _ => by simp).1 hf 1 (fun p => value s (c (p 0)))
      (fun _ => trivial) (fun i => ((component i s).contMDiff.comp hc).contDiff.comp h0) k
  have h2 : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by fun_prop
  simpa [Function.comp_def] using h1.comp h2

/-- **Bounded linear maps are the maps of differentiable vector spaces**: a linear map of a
convenient vector space is bounded exactly when it gives a map of the sheaves of smooth maps. -/
theorem isScalarlyBoundedMap_iff_exists_hom :
    IsScalarlyBoundedMap (fun i (x : E) => l i x) (fun k (y : F) => m k y) univ f ↔
      ∃ G : smoothMaps l ⟶ smoothMaps m, ∀ (M : SmallSmoothManifoldCat)
        (s : Sections (smoothMaps l) M) (p : M),
          value (onSections G M s) p = f (value s p) := by
  constructor
  · intro hf
    let g (M : SmallSmoothManifoldCat) : Sections (smoothMaps l) M →+ Sections (smoothMaps m) M :=
      AddMonoidHom.mk' (fun s => ofValue (fun p => f (value s p))
        (contMDiff_of_isScalarlyBoundedMap hE f hf s)) fun s t => value_ext fun p => by simp
    let φ : mapsPresheaf l ⟶ mapsPresheaf m :=
      { app M := AddCommGrpCat.ofHom (g M.unop)
        naturality _ _ _ := rfl }
    exact ⟨⟨PresheafOfModules.homMk φ fun M (a : Functions M.unop)
      (s : Sections (smoothMaps l) M.unop) => value_ext fun p => map_smul f (a p) (value s p)⟩,
        fun M s p => rfl⟩
  · rintro ⟨G, hG⟩
    refine (ConvenientCurves.isScalarlyBoundedMap_iff_contDiff hE fun k r x _ x' _ => by simp).2
      fun n u _ hu k => ?_
    obtain ⟨N, -, ⟨e⟩⟩ := StructuredManifoldSite.Sanity.exists_dim_eq_diffeomorph n
    let s : Sections (smoothMaps l) N := ofValue (fun p => u (e p)) fun i =>
      (hu i).contMDiff.comp e.contMDiff
    have h := ((component k (onSections G N s)).contMDiff.comp e.symm.contMDiff).contDiff
    convert h using 2 with x
    simp [hG, s]

/-- **Maps of the sheaves commute with the derivatives.** -/
theorem onSections_derivative (hF : IsConvenientOn (fun k (y : F) => m k y) univ)
    (G : smoothMaps l ⟶ smoothMaps m) (X : Derivation ℝ (Functions M) (Functions M))
    (s : Sections (smoothMaps l) M) :
    onSections G M (derivative hE X s) = derivative hF X (onSections G M s) := by
  obtain ⟨f, hf, -⟩ := existsUnique_linearMap G
  have hb := (isScalarlyBoundedMap_iff_exists_hom (m := m) hE f).2 ⟨G, hf⟩
  refine eq_of_component hF fun k => ContMDiffMap.ext fun p => ?_
  rw [component_derivative, component_apply, hf]
  obtain ⟨γ, hγ, rfl, hX⟩ := Manifold.exists_curve_of_derivation X p
  rw [hX]
  have hR : IsConvenientOn (fun φ : ({id} : Set (ℝ → ℝ)) => φ.1) univ :=
    FurtherNotions.ConvenientFinite.isConvenientOn (by simp) (by simp)
  have h := ConvenientCurves.hasDerivAt_bilinear hE hR (b := fun x r => r * m k (f x))
    (fun r x _ x' _ y _ => by simp; ring) (fun r x _ y _ y' _ => by simp; ring) ?_
    (u := fun t => value s (γ t)) (v := fun _ => 1) (fun _ => trivial) (fun _ => trivial)
    (fun i => ((component i s).contMDiff.comp hγ).contDiff) (fun _ => contDiff_const) (t := 0)
    (a := value (derivative hE X s) (γ 0)) trivial (fun i => ?_) (a' := 0) trivial (fun φ => ?_)
  · simpa [Function.comp_def, hf] using h.deriv.symm
  · intro A hA hAb B _ hBb
    obtain ⟨C, hC⟩ := hb A hA hAb k
    obtain ⟨C', hC'⟩ := hBb ⟨id, rfl⟩
    refine ⟨|C'| * |C|, fun x hx r hr => ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hC' r hr).trans (le_abs_self _))
      ((hC _ (mem_image_of_mem f hx)).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · rw [← component_apply, component_derivative, hX]
    rfl
  · obtain ⟨_, rfl⟩ := φ
    simp

end Bounded

section Bilinear

variable {μ : Type*} {Z : Type v} [AddCommGroup Z] [Module ℝ Z] {q : μ → Module.Dual ℝ Z}
  (hE : IsConvenientOn (fun i (x : E) => l i x) univ)
  (hF : IsConvenientOn (fun k (y : F) => m k y) univ) (b : E →ₗ[ℝ] F →ₗ[ℝ] Z)
include hE hF

/-- A bounded bilinear map takes smooth maps to smooth maps. -/
theorem contMDiff_of_bounded₂
    (hb : ∀ A, IsScalarlyBounded (fun i (x : E) => l i x) A →
      ∀ B, IsScalarlyBounded (fun k (y : F) => m k y) B →
        IsScalarlyBounded (fun j (z : Z) => q j z) (image2 (fun x y => b x y) A B))
    (s : Sections (smoothMaps l) M) (t : Sections (smoothMaps m) M) (j : μ) :
    ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ fun p => q j (b (value s p) (value t p)) := by
  refine contMDiff_of_curves fun c hc => ?_
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 1) => p 0 := by fun_prop
  have h1 := (ConvenientCurves.forall_image2_iff_contDiff hE hF (m := fun x y => b x y)
    (ζ := fun j (z : Z) => q j z) (fun j r x _ x' _ y _ => by simp)
      fun j r x _ y _ y' _ => by simp).1 (fun A _ hA B _ hB => hb A hA B hB) 1
        (fun p => value s (c (p 0))) (fun p => value t (c (p 0))) (fun _ => trivial)
          (fun i => ((component i s).contMDiff.comp hc).contDiff.comp h0) (fun _ => trivial)
            (fun k => ((component k t).contMDiff.comp hc).contDiff.comp h0) j
  have h2 : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by fun_prop
  simpa [Function.comp_def] using h1.comp h2

/-- **Bounded bilinear maps are the bilinear maps of differentiable vector spaces**: a bilinear map
of convenient vector spaces is bounded exactly when it gives bilinear maps of the smooth maps from
each manifold. -/
theorem isScalarlyBounded_image2_iff_exists :
    (∀ A, IsScalarlyBounded (fun i (x : E) => l i x) A →
      ∀ B, IsScalarlyBounded (fun k (y : F) => m k y) B →
        IsScalarlyBounded (fun j (z : Z) => q j z) (image2 (fun x y => b x y) A B)) ↔
      ∀ M : SmallSmoothManifoldCat, ∃ g : Sections (smoothMaps l) M →ₗ[Functions M]
        Sections (smoothMaps m) M →ₗ[Functions M] Sections (smoothMaps q) M,
          ∀ s t p, value (g s t) p = b (value s p) (value t p) := by
  constructor
  · intro hb M
    refine ⟨LinearMap.mk₂ (Functions M) (fun s t => ofValue (fun p => b (value s p) (value t p))
      (contMDiff_of_bounded₂ hE hF b hb s t)) (fun s s' t => value_ext fun p => ?_)
        (fun a s t => value_ext fun p => ?_) (fun s t t' => value_ext fun p => ?_)
          fun a s t => value_ext fun p => ?_, fun s t p => rfl⟩
    all_goals simp
  · intro h A hA B hB
    refine (ConvenientCurves.forall_image2_iff_contDiff hE hF (m := fun x y => b x y)
      (ζ := fun j (z : Z) => q j z) (fun j r x _ x' _ y _ => by simp)
        fun j r x _ y _ y' _ => by simp).2 (fun n u w _ hu _ hw j => ?_) A (subset_univ _) hA B
          (subset_univ _) hB
    obtain ⟨N, -, ⟨e⟩⟩ := StructuredManifoldSite.Sanity.exists_dim_eq_diffeomorph n
    obtain ⟨g, hg⟩ := h N
    let s : Sections (smoothMaps l) N := ofValue (fun p => u (e p)) fun i =>
      (hu i).contMDiff.comp e.contMDiff
    let t : Sections (smoothMaps m) N := ofValue (fun p => w (e p)) fun k =>
      (hw k).contMDiff.comp e.contMDiff
    have h := ((component j (g s t)).contMDiff.comp e.symm.contMDiff).contDiff
    convert h using 2 with x
    simp [hg, s, t]

/-- **The Leibniz rule for bounded bilinear maps.** -/
theorem derivative_bilinear (hZ : IsConvenientOn (fun j (z : Z) => q j z) univ)
    (hb : ∀ A, IsScalarlyBounded (fun i (x : E) => l i x) A →
      ∀ B, IsScalarlyBounded (fun k (y : F) => m k y) B →
        IsScalarlyBounded (fun j (z : Z) => q j z) (image2 (fun x y => b x y) A B))
    {g : Sections (smoothMaps l) M →ₗ[Functions M]
      Sections (smoothMaps m) M →ₗ[Functions M] Sections (smoothMaps q) M}
    (hg : ∀ s t p, value (g s t) p = b (value s p) (value t p))
    (X : Derivation ℝ (Functions M) (Functions M)) (s : Sections (smoothMaps l) M)
    (t : Sections (smoothMaps m) M) :
    derivative hZ X (g s t) = g (derivative hE X s) t + g s (derivative hF X t) := by
  refine eq_of_component hZ fun j => ContMDiffMap.ext fun p => ?_
  rw [component_derivative, component_apply, value_add, hg, hg, map_add]
  obtain ⟨γ, hγ, rfl, hX⟩ := Manifold.exists_curve_of_derivation X p
  rw [hX]
  have h := ConvenientCurves.hasDerivAt_bilinear hE hF (b := fun x y => q j (b x y))
    (fun r x _ x' _ y _ => by simp) (fun r x _ y _ y' _ => by simp)
    (fun A _ hA B _ hB => (hb A hA B hB j).imp fun C hC x hx y hy => hC _ (mem_image2_of_mem hx hy))
    (u := fun r => value s (γ r)) (v := fun r => value t (γ r)) (fun _ => trivial)
    (fun _ => trivial) (fun i => ((component i s).contMDiff.comp hγ).contDiff)
    (fun k => ((component k t).contMDiff.comp hγ).contDiff) (t := 0)
    (a := value (derivative hE X s) (γ 0)) trivial (fun i => ?_)
    (a' := value (derivative hF X t) (γ 0)) trivial (fun k => ?_)
  · simpa [Function.comp_def, hg] using h.deriv
  · rw [← component_apply, component_derivative, hX]
    rfl
  · rw [← component_apply, component_derivative, hX]
    rfl

end Bilinear

end DifferentiableSpace
