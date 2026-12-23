import Canon.Lemmas.Bordism.Torus.StructuredSubset
import Canon.Lemmas.Bordism.Higher.CircleBordism

/-!
# Cells of families of structures and of embeddings

A manifold with a family of structures over `[0, 1]`, placed in `ℝ^r` by a family of maps that
are injective and immersive along it, gives a path between cells: homotopic structures give cells
in one path component, and so do homotopic functions.  At a time at which the placement is linear
coordinates followed by zeros, the vertex is the cell of the manifold with the structure of that
time.

## Main definitions

* `HigherBord.StructuredFamily F E n V`: a submanifold with a family of structures.
* `HigherBord.StructuredFamily.modelWith`: the model given by placements and functions.

## Main results

* `HigherBord.StructuredFamily.cell_modelWith_eq`: the vertex at a time of linear coordinates.
* `HigherBord.StructuredFamily.piZero_mk_cell_at_eq_of_homotopy`: invariance under homotopies of
  structures, functions and intervals.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

/-- A submanifold of dimension `n` of a vector space `V` with a family of tangential structures
over `[0, 1]`. -/
structure StructuredFamily {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (n : ℕ) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  /-- The manifold. -/
  carrier : Set V
  isSubmanifold : IsSubmanifold n carrier
  /-- The maps to `X` of the structures. -/
  base : carrier × Icc (0 : ℝ) 1 → X
  continuous_base : Continuous base
  /-- The isomorphisms from the tangent spaces of the structures. -/
  triv : ∀ z : carrier × Icc (0 : ℝ) 1, tangentSpace carrier (z.1 : V) ≃ₗ[ℝ] E (base z)
  continuous_triv : Continuous fun q :
      {w : V × V // w.1 ∈ carrier ∧ w.2 ∈ tangentSpace carrier w.1} ×
      Icc (0 : ℝ) 1 =>
    TotalSpace.mk' F (base (⟨q.1.1.1, q.1.2.1⟩, q.2))
      (triv (⟨q.1.1.1, q.1.2.1⟩, q.2) ⟨q.1.1.2, q.1.2.2⟩)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n r a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The constant family of one structure. -/
def StructuredSubset.toFamily (N : StructuredSubset F E n V) : StructuredFamily F E n V where
  carrier := N.carrier
  isSubmanifold := N.isSubmanifold
  base z := N.base z.1
  continuous_base := N.continuous_base.comp continuous_fst
  triv z := N.triv z.1
  continuous_triv := N.continuous_triv.comp continuous_fst

namespace StructuredFamily

variable (S : StructuredFamily F E n V)

/-- The manifold with the structure at time `p`. -/
def at' (p : Icc (0 : ℝ) 1) : StructuredSubset F E n V where
  carrier := S.carrier
  isSubmanifold := S.isSubmanifold
  base v := S.base (v, p)
  continuous_base := S.continuous_base.comp (continuous_id.prodMk continuous_const)
  triv v := S.triv (v, p)
  continuous_triv := S.continuous_triv.comp (continuous_id.prodMk continuous_const)

/-- The model given by a family of placements in `ℝ^r`, injective and immersive along the
manifold, and a family of functions. -/
noncomputable def modelWith (e : V × ℝ → Fin r → ℝ) (he : ContDiff ℝ ∞ e)
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1, InjOn (fun w => e (w, p)) S.carrier)
    (himm : ∀ v ∈ S.carrier, ∀ p ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (fun w => e (w, p)) v))
    (f : V × ℝ → Fin (1 + 1) → ℝ) (hf : ContDiff ℝ ∞ f) : Model F E n r (1 + 1) V where
  M := S.carrier
  isSubmanifold := S.isSubmanifold
  map z := (e z, f z)
  contDiff := he.prodMk hf
  immersive v hv p hp := by
    have h1 : ContDiff ℝ ∞ fun w => e (w, p) := he.comp (contDiff_id.prodMk contDiff_const)
    have h2 : ContDiff ℝ ∞ fun w => f (w, p) := hf.comp (contDiff_id.prodMk contDiff_const)
    have h3 : HasFDerivAt (fun w => (e (w, p), f (w, p)))
        ((fderiv ℝ (fun w => e (w, p)) v).prod (fderiv ℝ (fun w => f (w, p)) v)) v :=
      (h1.differentiable (by simp) v).hasFDerivAt.prodMk
        (h2.differentiable (by simp) v).hasFDerivAt
    rw [h3.fderiv]
    intro x y hxy
    exact himm v hv p hp (congrArg Prod.fst hxy)
  injOn p hp _ hx _ hy h := hinj p hp hx hy (congrArg Prod.fst h)
  base := S.base
  continuous_base := S.continuous_base
  triv := S.triv
  continuous_triv := S.continuous_triv

variable {e : V × ℝ → Fin r → ℝ} {he : ContDiff ℝ ∞ e}
  {hinj : ∀ p ∈ Icc (0 : ℝ) 1, InjOn (fun w => e (w, p)) S.carrier}
  {himm : ∀ v ∈ S.carrier, ∀ p ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (fun w => e (w, p)) v)}
  {f : V × ℝ → Fin (1 + 1) → ℝ} {hf : ContDiff ℝ ∞ f}

theorem fderiv_modelWith_map (v : V) (p : ℝ) :
    fderiv ℝ (fun w => (S.modelWith e he hinj himm f hf).map (w, p)) v =
      (fderiv ℝ (fun w => e (w, p)) v).prod (fderiv ℝ (fun w => f (w, p)) v) := by
  have h1 : ContDiff ℝ ∞ fun w => e (w, p) := he.comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ fun w => f (w, p) := hf.comp (contDiff_id.prodMk contDiff_const)
  exact ((h1.differentiable (by simp) v).hasFDerivAt.prodMk
    (h2.differentiable (by simp) v).hasFDerivAt).fderiv

/-- A homotopy of functions and intervals that fits gives a model that fits along the edge. -/
theorem fits_modelWith_edgeParam {I₀ I₁ : Cuts a b}
    (h : (S.at' 0).FitsHomotopy f I₀ I₁) :
    (S.modelWith e he hinj himm f hf).Fits (fun i => IntSimplex.segment (I₀ i) (I₁ i))
      Model.edgeParam := by
  obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h
  refine ⟨⟨C, hCM, hC, fun v hv s hs =>
      hbox ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩ v hv hs⟩,
    fun i j v hv s hs ha hb w => ?_⟩
  obtain ⟨u, hu, hui⟩ := ht ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩ i j v hv hs ha hb w
  exact ⟨u, hu, fun i' hi' => by rw [S.fderiv_modelWith_map]; exact hui i' hi'⟩

/-- A model fits at a time when the functions of that time fit. -/
theorem fits_modelWith {p : Icc (0 : ℝ) 1} {I : Cuts a b}
    (h : (S.at' p).Fits (fun v => f (v, p.1)) I) :
    (S.modelWith e he hinj himm f hf).Fits I fun _ => p.1 := by
  obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h
  refine ⟨⟨C, hCM, hC, fun v hv s hs => hbox v hv ((I.mem_boxFamily_iff _ s).1 hs)⟩,
    fun i j v hv s hs ha hb w => ?_⟩
  obtain ⟨u, hu, hui⟩ := ht i j v hv ((I.mem_boxFamily_iff _ s).1 hs)
    (by simpa [Cuts.left, ExtSimplex.eq_vertex_zero s] using! ha)
    (by simpa [Cuts.right, ExtSimplex.eq_vertex_zero s] using! hb) w
  exact ⟨u, hu, fun i' hi' => by rw [S.fderiv_modelWith_map]; exact hui i' hi'⟩

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V]

/-- At a time at which the placement is linear coordinates followed by zeros, the vertex of the
model is the cell of the manifold with the structure of that time. -/
theorem cell_modelWith_eq (hr : Module.finrank ℝ V ≤ r) {p : Icc (0 : ℝ) 1}
    (hp : ∀ w, e (w, p.1) = padCLM (Module.finrank ℝ V) r (StructuredSubset.coords V w))
    {I : Cuts a b} (hI : (S.modelWith e he hinj himm f hf).Fits I fun _ => p.1)
    (hI' : (S.at' p).Fits (fun v => f (v, p.1)) I) :
    (S.modelWith e he hinj himm f hf).cell I p hI =
      (S.at' p).cell (fun v => f (v, p.1)) (hf.comp (contDiff_id.prodMk contDiff_const)) I hI' := by
  have he' : ∀ v u : V, fderiv ℝ (fun w => e (w, p.1)) v u =
      padCLM (Module.finrank ℝ V) r (StructuredSubset.coords V u) := by
    intro v u
    rw [funext hp]
    exact congrArg (fun L : V →L[ℝ] Fin r → ℝ => L u) (((padCLM (Module.finrank ℝ V) r).comp
      (StructuredSubset.coords V : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ)).fderiv)
  refine Subtype.ext (Prod.ext rfl (funext fun _ => ?_))
  ext z
  constructor
  · rintro ⟨v, s, u, hbox, rfl⟩
    refine ⟨v, s, u, hbox, Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)) rfl⟩
    · change extendZero r (e ((v : V), p.1)) = extendZero _ (StructuredSubset.coords V (v : V))
      rw [hp, extendZero_padCLM hr]
    · change extendZero r (fderiv ℝ (fun w => (S.modelWith e he hinj himm f hf).map (w, p.1))
        (v : V) u).1 = extendZero _ (fderiv ℝ (fun w => ((S.at' p).model (fun z => f (z.1, p.1))
          _).map (w, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).1
      rw [S.fderiv_modelWith_map, StructuredSubset.fderiv_model_map_fst]
      exact (congrArg (extendZero r) (he' v u)).trans (extendZero_padCLM hr _)
    · change (fderiv ℝ (fun w => (S.modelWith e he hinj himm f hf).map (w, p.1)) (v : V) u).2 =
        (fderiv ℝ (fun w => ((S.at' p).model (fun z => f (z.1, p.1)) _).map
          (w, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).2
      rw [S.fderiv_modelWith_map, StructuredSubset.fderiv_model_map_snd]
      rfl
  · rintro ⟨v, s, u, hbox, rfl⟩
    refine ⟨v, s, u, hbox, Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)) rfl⟩
    · change extendZero _ (StructuredSubset.coords V (v : V)) = extendZero r (e ((v : V), p.1))
      rw [hp, extendZero_padCLM hr]
    · change extendZero _ (fderiv ℝ (fun w => ((S.at' p).model (fun z => f (z.1, p.1))
          _).map (w, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).1 =
        extendZero r
            (fderiv ℝ (fun w => (S.modelWith e he hinj himm f hf).map (w, p.1)) (v : V) u).1
      rw [S.fderiv_modelWith_map, StructuredSubset.fderiv_model_map_fst]
      exact ((congrArg (extendZero r) (he' v u)).trans (extendZero_padCLM hr _)).symm
    · change (fderiv ℝ (fun w => ((S.at' p).model (fun z => f (z.1, p.1)) _).map
          (w, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).2 =
        (fderiv ℝ (fun w => (S.modelWith e he hinj himm f hf).map (w, p.1)) (v : V) u).2
      rw [S.fderiv_modelWith_map, StructuredSubset.fderiv_model_map_snd]
      rfl

/-- **Invariance under homotopies of structures, functions and intervals.** -/
theorem piZero_mk_cell_at_eq_of_homotopy {f : V × ℝ → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I₀ I₁ : Cuts a b} (h : (S.at' 0).FitsHomotopy f I₀ I₁) :
    SSet.π₀.mk ((S.at' 0).cell (fun v => f (v, 0)) (hf.comp (contDiff_id.prodMk contDiff_const))
        I₀ h.left) =
      SSet.π₀.mk ((S.at' 1).cell (fun v => f (v, 1)) (hf.comp (contDiff_id.prodMk contDiff_const))
        I₁ h.right) := by
  let c := padCLM (Module.finrank ℝ V) (Module.finrank ℝ V)
  have hc : Injective c := fun x y hxy => extendZero_injective _ (by
    rw [← extendZero_padCLM le_rfl x, ← extendZero_padCLM le_rfl y, show c x = c y from hxy])
  let L : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ :=
    c.comp (StructuredSubset.coords V : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ)
  have hL : Injective L := hc.comp (StructuredSubset.coords V).injective
  let m := S.modelWith (fun z => L z.1) (L.contDiff.comp contDiff_fst) (fun _ _ => hL.injOn)
    (fun v _ p _ => by rw [show (fun w => L (w, p).1) = L from rfl, L.fderiv]; exact hL) f hf
  have := m.piZero_mk_cell_zero_eq (S.fits_modelWith_edgeParam h)
    (S.fits_modelWith (p := 0) h.left) (S.fits_modelWith (p := 1) h.right)
  rwa [S.cell_modelWith_eq le_rfl (fun _ => rfl) _ h.left,
    S.cell_modelWith_eq le_rfl (fun _ => rfl) _ h.right] at this

end StructuredFamily

end HigherBord
