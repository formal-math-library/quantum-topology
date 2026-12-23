import Canon.Lemmas.Bordism.Torus.ModelCell
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cells given by a manifold with a structure and two functions

A submanifold of a finite-dimensional vector space with a tangential structure, two smooth
functions on the space and intervals on the two lines give a cell of the bordisms, as soon as the
part of the manifold over the box is compact and the functions are transversal over the
intervals: the manifold is placed in `ℝ^r` by linear coordinates and the functions are the box
coordinates.  A homotopy of the functions and of the intervals that keeps these conditions gives
cells in one path component.

## Main definitions

* `HigherBord.StructuredSubset F E n V`: a submanifold with a tangential structure.
* `HigherBord.Cuts.mk`, `HigherBord.Cuts.lerp`: intervals in the two directions, and the straight
  path between two choices of them.
* `HigherBord.StructuredSubset.Transversal`, `HigherBord.StructuredSubset.Fits`: the two conditions.
* `HigherBord.StructuredSubset.cell`: the cell.

## Main results

* `HigherBord.StructuredSubset.reindex_cell`: the maps of levels select intervals.
* `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_homotopy`: invariance under homotopies.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

/-- A submanifold of dimension `n` of a vector space `V` with a tangential structure. -/
structure StructuredSubset {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (n : ℕ) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  /-- The manifold. -/
  carrier : Set V
  isSubmanifold : IsSubmanifold n carrier
  /-- The map to `X` of the structure. -/
  base : carrier → X
  continuous_base : Continuous base
  /-- The isomorphisms from the tangent spaces of the structure. -/
  triv : ∀ v : carrier, tangentSpace carrier (v : V) ≃ₗ[ℝ] E (base v)
  continuous_triv : Continuous fun q :
      {w : V × V // w.1 ∈ carrier ∧ w.2 ∈ tangentSpace carrier w.1} =>
    TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)

namespace Cuts

variable {a b a' b' : ℕ}

/-- Intervals in the two directions given separately. -/
def mk (I : IntSimplex a 0) (J : IntSimplex b 0) : Cuts a b :=
  Fin.cases I fun i => Fin.cases J (fun i => i.elim0) i

/-- The left end of an interval. -/
def left (I : Cuts a b) (i : Fin (1 + 1)) (j : Fin ((index a b i).len + 1)) : ℝ :=
  (I i).a j (ExtSimplex.vertex 0)

/-- The right end of an interval. -/
def right (I : Cuts a b) (i : Fin (1 + 1)) (j : Fin ((index a b i).len + 1)) : ℝ :=
  (I i).b j (ExtSimplex.vertex 0)

/-- A point of the plane lies in the open box spanned by the intervals. -/
def InBox (I : Cuts a b) (y : Fin (1 + 1) → ℝ) : Prop :=
  ∀ i, I.left i 0 < y i ∧ y i < I.right i (Fin.last _)

/-- The intervals selected by a map of levels. -/
def select (I : Cuts a b) (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) : Cuts a' b' :=
  fun i => (I i).reindex (((cellIndexFunctor 1 (1 + 1)).map (f, g)) i).toOrderHom

/-- The intervals at time `p` of the straight path from `I₀` to `I₁`. -/
noncomputable def lerp (I₀ I₁ : Cuts a b) (p : Icc (0 : ℝ) 1) : Cuts a b := fun i =>
  { a := fun j _ => (1 - p.1) * I₀.left i j + p.1 * I₁.left i j
    b := fun j _ => (1 - p.1) * I₀.right i j + p.1 * I₁.right i j
    smooth_a := fun _ => ExtSimplex.isSmooth_const _
    smooth_b := fun _ => ExtSimplex.isSmooth_const _
    lt := fun j _ => lerp_lt_lerp p.2.1 p.2.2 ((I₀ i).lt j _) ((I₁ i).lt j _)
    a_mono := fun j j' h _ => add_le_add
      (mul_le_mul_of_nonneg_left ((I₀ i).a_mono j j' h _) (sub_nonneg.2 p.2.2))
      (mul_le_mul_of_nonneg_left ((I₁ i).a_mono j j' h _) p.2.1)
    b_mono := fun j j' h _ => add_le_add
      (mul_le_mul_of_nonneg_left ((I₀ i).b_mono j j' h _) (sub_nonneg.2 p.2.2))
      (mul_le_mul_of_nonneg_left ((I₁ i).b_mono j j' h _) p.2.1) }

theorem lerp_zero (I₀ I₁ : Cuts a b) : lerp I₀ I₁ 0 = I₀ := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals simp [lerp, left, right, ExtSimplex.eq_vertex_zero s]

theorem lerp_one (I₀ I₁ : Cuts a b) : lerp I₀ I₁ 1 = I₁ := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals simp [lerp, left, right, ExtSimplex.eq_vertex_zero s]

theorem lerp_self (I : Cuts a b) (p : Icc (0 : ℝ) 1) : lerp I I p = I := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals
    simp only [lerp, left, right, ExtSimplex.eq_vertex_zero s]
    ring

theorem mem_boxFamily_iff (I : Cuts a b) (y : Fin (1 + 1) → ℝ) (s : ExtSimplex 0) :
    (y, s) ∈ boxFamily I ↔ I.InBox y := by
  rw [ExtSimplex.eq_vertex_zero s]
  exact Iff.rfl

end Cuts

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n a b a' b' : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace StructuredSubset

/-- Over an interval of the direction `i`, the functions with index at least `i` are submersive
on the manifold. -/
def Transversal (N : StructuredSubset F E n V) (f : V → Fin (1 + 1) → ℝ) (I : Cuts a b) : Prop :=
  ∀ i j, ∀ v ∈ N.carrier, I.InBox (f v) → I.left i j ≤ f v i → f v i ≤ I.right i j →
    ∀ w : Fin (1 + 1) → ℝ, ∃ u ∈ tangentSpace N.carrier v, ∀ i', i ≤ i' →
      fderiv ℝ f v u i' = w i'

/-- The part over the box is compact and the functions are transversal over the intervals. -/
def Fits (N : StructuredSubset F E n V) (f : V → Fin (1 + 1) → ℝ) (I : Cuts a b) : Prop :=
  (∃ C ⊆ N.carrier, IsCompact C ∧ ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ C) ∧ N.Transversal f I

/-- A homotopy of the functions and the straight path of intervals keep the parts over the boxes
in one compact set and keep the transversality. -/
def FitsHomotopy (N : StructuredSubset F E n V) (f : V × ℝ → Fin (1 + 1) → ℝ)
    (I₀ I₁ : Cuts a b) : Prop :=
  (∃ C ⊆ N.carrier, IsCompact C ∧ ∀ p : Icc (0 : ℝ) 1, ∀ v ∈ N.carrier,
    (Cuts.lerp I₀ I₁ p).InBox (f (v, p)) → v ∈ C) ∧
  ∀ p : Icc (0 : ℝ) 1, N.Transversal (fun v => f (v, p)) (Cuts.lerp I₀ I₁ p)

theorem FitsHomotopy.left {N : StructuredSubset F E n V} {f : V × ℝ → Fin (1 + 1) → ℝ}
    {I₀ I₁ : Cuts a b} (h : N.FitsHomotopy f I₀ I₁) : N.Fits (fun v => f (v, 0)) I₀ := by
  have h' := h.2 0
  obtain ⟨C, hCM, hC, hbox⟩ := h.1
  rw [Cuts.lerp_zero] at h'
  exact ⟨⟨C, hCM, hC, fun v hv hvbox => hbox 0 v hv (by rwa [Cuts.lerp_zero])⟩, h'⟩

theorem FitsHomotopy.right {N : StructuredSubset F E n V} {f : V × ℝ → Fin (1 + 1) → ℝ}
    {I₀ I₁ : Cuts a b} (h : N.FitsHomotopy f I₀ I₁) : N.Fits (fun v => f (v, 1)) I₁ := by
  have h' := h.2 1
  obtain ⟨C, hCM, hC, hbox⟩ := h.1
  rw [Cuts.lerp_one] at h'
  exact ⟨⟨C, hCM, hC, fun v hv hvbox => hbox 1 v hv (by rwa [Cuts.lerp_one])⟩, h'⟩

variable [FiniteDimensional ℝ V] (N : StructuredSubset F E n V)

/-- Linear coordinates on the vector space. -/
noncomputable def coords (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
  (Module.finBasis ℝ V).equivFunL

/-- The model with constant structure given by a family of functions. -/
noncomputable def model (f : V × ℝ → Fin (1 + 1) → ℝ) (hf : ContDiff ℝ ∞ f) :
    Model F E n (Module.finrank ℝ V) (1 + 1) V where
  M := N.carrier
  isSubmanifold := N.isSubmanifold
  map z := (coords V z.1, f z)
  contDiff := ((coords V).contDiff.comp contDiff_fst).prodMk hf
  immersive v _ p _ := by
    have h1 : ContDiff ℝ ∞ fun w => f (w, p) := hf.comp (contDiff_id.prodMk contDiff_const)
    have h2 : HasFDerivAt (fun w => (coords V w, f (w, p)))
        ((coords V : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ).prod
          (fderiv ℝ (fun w => f (w, p)) v)) v :=
      (coords V).hasFDerivAt.prodMk (h1.differentiable (by simp) v).hasFDerivAt
    rw [h2.fderiv]
    intro x y hxy
    exact (coords V).injective (congrArg Prod.fst hxy)
  injOn _ _ _ _ _ _ h := (coords V).injective (congrArg Prod.fst h)
  base z := N.base z.1
  continuous_base := N.continuous_base.comp continuous_fst
  triv z := N.triv z.1
  continuous_triv := N.continuous_triv.comp continuous_fst

theorem fderiv_model_map_snd {f : V × ℝ → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) (v u : V)
    (p : ℝ) : (fderiv ℝ (fun w => (N.model f hf).map (w, p)) v u).2 =
      fderiv ℝ (fun w => f (w, p)) v u := by
  have h1 : ContDiff ℝ ∞ fun w => f (w, p) := hf.comp (contDiff_id.prodMk contDiff_const)
  have h2 : HasFDerivAt (fun w => (coords V w, f (w, p)))
      ((coords V : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ).prod
        (fderiv ℝ (fun w => f (w, p)) v)) v :=
    (coords V).hasFDerivAt.prodMk (h1.differentiable (by simp) v).hasFDerivAt
  change (fderiv ℝ (fun w => (coords V w, f (w, p))) v u).2 = _
  rw [h2.fderiv]
  rfl

theorem fderiv_model_map_fst {f : V × ℝ → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) (v u : V)
    (p : ℝ) : (fderiv ℝ (fun w => (N.model f hf).map (w, p)) v u).1 = coords V u := by
  have h1 : ContDiff ℝ ∞ fun w => f (w, p) := hf.comp (contDiff_id.prodMk contDiff_const)
  have h2 : HasFDerivAt (fun w => (coords V w, f (w, p)))
      ((coords V : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ).prod
        (fderiv ℝ (fun w => f (w, p)) v)) v :=
    (coords V).hasFDerivAt.prodMk (h1.differentiable (by simp) v).hasFDerivAt
  change (fderiv ℝ (fun w => (coords V w, f (w, p))) v u).1 = _
  rw [h2.fderiv]
  rfl

variable {f : V → Fin (1 + 1) → ℝ}

theorem fits_model (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : N.Fits f I) :
    (N.model (fun z => f z.1) (hf.comp contDiff_fst)).Fits I fun _ => (0 : Icc (0 : ℝ) 1).1 := by
  obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h
  refine ⟨⟨C, hCM, hC, fun v hv s hs => hbox v hv ((I.mem_boxFamily_iff _ s).1 hs)⟩,
    fun i j v hv s hs ha hb w => ?_⟩
  obtain ⟨u, hu, hui⟩ := ht i j v hv ((I.mem_boxFamily_iff _ s).1 hs)
    (by simpa [Cuts.left, ExtSimplex.eq_vertex_zero s] using! ha)
    (by simpa [Cuts.right, ExtSimplex.eq_vertex_zero s] using! hb) w
  exact ⟨u, hu, fun i' hi' => by rw [N.fderiv_model_map_snd]; exact hui i' hi'⟩

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The cell of a manifold with a structure, two functions and intervals that fit. -/
noncomputable def cell (f : V → Fin (1 + 1) → ℝ) (hf : ContDiff ℝ ∞ f) (I : Cuts a b)
    (h : N.Fits f I) : Cell (PBordStrGamma F E n (1 + 1)) 1 a b :=
  (N.model (fun z => f z.1) (hf.comp contDiff_fst)).cell I 0 (N.fits_model hf h)

/-- Equal functions and equal intervals give equal cells. -/
theorem cell_congr {hf : ContDiff ℝ ∞ f} {f' : V → Fin (1 + 1) → ℝ} {hf' : ContDiff ℝ ∞ f'}
    {I I' : Cuts a b} (h : N.Fits f I) (h' : N.Fits f' I') (hff' : f = f') (hI : I = I') :
    N.cell f hf I h = N.cell f' hf' I' h' := by
  subst hff' hI
  rfl

omit [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
theorem Fits.select {N : StructuredSubset F E n V} {I : Cuts a b} (h : N.Fits f I)
    (φ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (ψ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    N.Fits f (I.select φ ψ) := by
  have hsub : ∀ y, (I.select φ ψ).InBox y → I.InBox y := fun y hy => (I.mem_boxFamily_iff y
    (ExtSimplex.vertex 0)).1 (boxFamily_reindex_subset I _
      (((I.select φ ψ).mem_boxFamily_iff y (ExtSimplex.vertex 0)).2 hy))
  obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h
  exact ⟨⟨C, hCM, hC, fun v hv hv' => hbox v hv (hsub _ hv')⟩,
    fun i j v hv hv' => ht i _ v hv (hsub _ hv')⟩

/-- The maps of levels select intervals of a cell. -/
theorem reindex_cell (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : N.Fits f I)
    (φ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (ψ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    (N.cell f hf I h).reindex φ ψ = N.cell f hf (I.select φ ψ) (h.select φ ψ) :=
  (N.model _ _).reindex_cell _ φ ψ

/-- **Invariance under homotopy**: the cells at the two ends of a homotopy of the functions and
intervals that fits lie in one path component. -/
theorem piZero_mk_cell_eq_of_homotopy {f : V × ℝ → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I₀ I₁ : Cuts a b} (h : N.FitsHomotopy f I₀ I₁) :
    SSet.π₀.mk (N.cell (fun v => f (v, 0)) (hf.comp (contDiff_id.prodMk contDiff_const)) I₀
        h.left) =
      SSet.π₀.mk (N.cell (fun v => f (v, 1)) (hf.comp (contDiff_id.prodMk contDiff_const)) I₁
        h.right) := by
  let m := N.model f hf
  have hmem : ∀ (s : ExtSimplex 1) (y : Fin (1 + 1) → ℝ),
      (y, s) ∈ boxFamily (fun i => IntSimplex.segment (I₀ i) (I₁ i)) ↔
        (Cuts.lerp I₀ I₁ ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩).InBox y :=
    fun s y => Iff.rfl
  have hfit : m.Fits (fun i => IntSimplex.segment (I₀ i) (I₁ i)) Model.edgeParam := by
    obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h
    refine ⟨⟨C, hCM, hC, fun v hv s hs => hbox _ v hv ((hmem s _).1 hs)⟩,
      fun i j v hv s hs ha hb w => ?_⟩
    obtain ⟨u, hu, hui⟩ := ht ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩ i j v hv
      ((hmem s _).1 hs) ha hb w
    exact ⟨u, hu, fun i' hi' => (congrFun (N.fderiv_model_map_snd hf v u _) i').trans (hui i' hi')⟩
  have h₀ : m.Fits I₀ fun _ => (0 : Icc (0 : ℝ) 1).1 := by
    obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h.left
    refine ⟨⟨C, hCM, hC, fun v hv s hs => hbox v hv ((I₀.mem_boxFamily_iff _ s).1 hs)⟩,
      fun i j v hv s hs ha hb w => ?_⟩
    obtain ⟨u, hu, hui⟩ := ht i j v hv ((I₀.mem_boxFamily_iff _ s).1 hs)
      (by simpa [Cuts.left, ExtSimplex.eq_vertex_zero s] using! ha)
      (by simpa [Cuts.right, ExtSimplex.eq_vertex_zero s] using! hb) w
    exact ⟨u, hu, fun i' hi' => by rw [N.fderiv_model_map_snd]; exact hui i' hi'⟩
  have h₁ : m.Fits I₁ fun _ => (1 : Icc (0 : ℝ) 1).1 := by
    obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h.right
    refine ⟨⟨C, hCM, hC, fun v hv s hs => hbox v hv ((I₁.mem_boxFamily_iff _ s).1 hs)⟩,
      fun i j v hv s hs ha hb w => ?_⟩
    obtain ⟨u, hu, hui⟩ := ht i j v hv ((I₁.mem_boxFamily_iff _ s).1 hs)
      (by simpa [Cuts.left, ExtSimplex.eq_vertex_zero s] using! ha)
      (by simpa [Cuts.right, ExtSimplex.eq_vertex_zero s] using! hb) w
    exact ⟨u, hu, fun i' hi' => by rw [N.fderiv_model_map_snd]; exact hui i' hi'⟩
  have e : ∀ (p : Icc (0 : ℝ) 1) (I : Cuts a b) (hI : m.Fits I fun _ => p.1)
      (hI' : N.Fits (fun v => f (v, p.1)) I),
      m.cell I p hI = N.cell (fun v => f (v, p.1)) (hf.comp (contDiff_id.prodMk contDiff_const)) I
        hI' := by
    intro p I hI hI'
    refine Subtype.ext (Prod.ext rfl (funext fun _ => ?_))
    ext z
    constructor <;> rintro ⟨v, s, u, hbox, rfl⟩ <;> exact ⟨v, s, u, hbox, rfl⟩
  have := m.piZero_mk_cell_zero_eq hfit h₀ h₁
  rwa [e 0 I₀ h₀ h.left, e 1 I₁ h₁ h.right] at this

end StructuredSubset

end HigherBord
