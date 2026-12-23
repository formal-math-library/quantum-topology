/-
The fans of smooth toric Calabi-Yau threefolds.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold
import Canon.Lemmas.ComplementaryLemmas.SimplicialFan
import Mathlib.LinearAlgebra.Determinant

/-!
# The fans of smooth toric Calabi-Yau threefolds

A smooth quasi-projective toric Calabi-Yau threefold all of whose cones lie in cones of dimension
three has the cones over the triangles of a `ToricTriangulation` for its maximal cones, in suitable
coordinates of the lattice, and each `ToricTriangulation` gives such a threefold.

## Main definitions

* `GromovWitten.IsCalabiYauFan F`: the toric variety of the fan `F` is such a threefold.
* `GromovWitten.IsFanOf X e F`: `F` is the fan of the triangles of `X` in the coordinates `e`.

## Main results

* `GromovWitten.isCalabiYauFan_iff`: these fans are those of triangles.
* `GromovWitten.IsFanOf.exists_range_eq`: the fan determines the triangles.
-/

open Set TensorProduct PointedCone ComplementaryLemmas.SimplicialFan

namespace GromovWitten

/-- Lattice points of a plane at height one are a basis of the lattice exactly when they are the
vertices of a triangle of area one half. -/
theorem exists_basis_iff (v : Fin 3 → ℤ × ℤ) :
    (∃ b : Module.Basis (Fin 3) ℤ ((ℤ × ℤ) × ℤ), ∀ i, b i = (v i, 1)) ↔
      IsUnit (planeDet (v 1 - v 0) (v 2 - v 0)) := by
  obtain ⟨E, hE⟩ : ∃ E : ((ℤ × ℤ) × ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ), ∀ x, E x = ![x.1.1, x.1.2, x.2] :=
    ⟨{ toFun := fun x => ![x.1.1, x.1.2, x.2]
       invFun := fun y => ((y 0, y 1), y 2)
       map_add' := fun x y => by ext i; fin_cases i <;> rfl
       map_smul' := fun c x => by ext i; fin_cases i <;> rfl
       left_inv := fun x => rfl
       right_inv := fun y => by ext i; fin_cases i <;> rfl }, fun _ => rfl⟩
  have hd : (Module.Basis.ofEquivFun E).det (fun i => (v i, (1 : ℤ))) =
      planeDet (v 1 - v 0) (v 2 - v 0) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, hE, planeDet]
    ring
  rw [← hd, ← Module.Basis.is_basis_iff_det]
  constructor
  · rintro ⟨b, hb⟩
    rw [show (fun i => (v i, (1 : ℤ))) = b from funext fun i => (hb i).symm]
    exact ⟨b.linearIndependent, b.span_eq⟩
  · exact fun ⟨h1, h2⟩ => ⟨.mk h1 h2.ge, fun i => by rw [Module.Basis.mk_apply]⟩

universe u

variable {N : Type u} [AddCommGroup N]

/-- The vertices of a triangle, placed at height one, are a basis of the lattice. -/
theorem ToricTriangulation.exists_basis (X : ToricTriangulation) (e : ((ℤ × ℤ) × ℤ) ≃ₗ[ℤ] N) (σ) :
    ∃ b : Module.Basis (Fin 3) ℤ N, (∀ i, b i = e (X.vertex σ i, 1)) ∧
      range b = (fun p => e (p, (1 : ℤ))) '' range (X.vertex σ) := by
  obtain ⟨b, hb⟩ := (exists_basis_iff (X.vertex σ)).2 (by rw [X.det_eq_one]; exact isUnit_one)
  have h (i) : b.map e i = e (X.vertex σ i, 1) := by rw [Module.Basis.map_apply, hb]
  exact ⟨b.map e, h, by rw [← range_comp]; exact congrArg range (funext h)⟩

/-- The cone spanned by a set of lattice points. -/
def latticeCone (s : Set N) : PointedCone ℝ (ℝ ⊗[ℤ] N) :=
  hull ℝ ((fun x : N => (1 : ℝ) ⊗ₜ[ℤ] x) '' s)

variable [Module.Free ℤ N] [Module.Finite ℤ N]

/-- The vectors of a subset of a basis span a face of the cone over the basis. -/
theorem isFaceOf_latticeCone (b : Module.Basis (Fin 3) ℤ N) {s : Set N} (hs : s ⊆ range b) :
    (latticeCone s).IsFaceOf (latticeCone (range b)) := by
  classical
  have hm (i : Fin 3) : dualPairing (∑ j ∈ {j | b j ∉ s}, b.coord j) ((1 : ℝ) ⊗ₜ[ℤ] b i) =
      if b i ∈ s then 0 else 1 := by
    rw [dualPairing_one_tmul]
    simp only [LinearMap.sum_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  have h := isFaceOf_hull (dualPairing (∑ j ∈ {j | b j ∉ s}, b.coord j))
    (S := (fun x : N => (1 : ℝ) ⊗ₜ[ℤ] x) '' range b) (by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hm]
      split_ifs <;> norm_num)
  rwa [show {v ∈ (fun x : N => (1 : ℝ) ⊗ₜ[ℤ] x) '' range b |
    dualPairing (∑ j ∈ {j | b j ∉ s}, b.coord j) v = 0} = (fun x : N => (1 : ℝ) ⊗ₜ[ℤ] x) '' s from
    ext fun x => ⟨?_, ?_⟩] at h
  · rintro ⟨⟨_, ⟨i, rfl⟩, rfl⟩, h⟩
    refine ⟨_, ?_, rfl⟩
    by_contra hi
    rw [hm, if_neg hi] at h
    exact one_ne_zero h
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, rfl⟩ := hs hy
    exact ⟨⟨_, ⟨i, rfl⟩, rfl⟩, (hm i).trans (if_pos hy)⟩

/-- A cone of a fan that lies in one over a basis is spanned by vectors of the basis. -/
theorem exists_subset_of_le {F : Fan N} {b : Module.Basis (Fin 3) ℤ N}
    {c : PointedCone ℝ (ℝ ⊗[ℤ] N)} (hc : c ∈ F.cones) (hb : latticeCone (range b) ∈ F.cones)
    (h : c ≤ latticeCone (range b)) : ∃ s ⊆ range b, c = latticeCone s := by
  have hf := (F.inf_isFaceOf c hc _ hb).2
  rw [inf_eq_left.2 h] at hf
  refine ⟨{x ∈ range b | (1 : ℝ) ⊗ₜ[ℤ] x ∈ c}, sep_subset _ _, (eq_hull_of_isFaceOf hf).trans ?_⟩
  refine congrArg (hull ℝ) (ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, h⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, h⟩

/-- The lattice point `v` is the primitive generator of a ray of the fan `F`. -/
def IsRayGenerator (F : Fan N) (v : N) : Prop :=
  latticeCone {v} ∈ F.cones ∧ ∀ (k : ℤ) (w : N), v = k • w → IsUnit k

/-- The vectors of a basis whose cone lies in a fan generate rays of the fan. -/
theorem isRayGenerator_basis {F : Fan N} {b : Module.Basis (Fin 3) ℤ N}
    (hb : latticeCone (range b) ∈ F.cones) (i : Fin 3) : IsRayGenerator F (b i) := by
  refine ⟨F.isFaceOf_mem _ hb _ (isFaceOf_latticeCone b (singleton_subset_iff.2 ⟨i, rfl⟩)),
    fun k w h => ?_⟩
  have h1 := congrArg (b.coord i) h
  rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul] at h1
  exact .of_mul_eq_one _ h1.symm

/-- The primitive generators of the rays of a cone over a basis are the vectors of the basis. -/
theorem mem_range_of_isFaceOf {b : Module.Basis (Fin 3) ℤ N} {v : N}
    (hv : ∀ (k : ℤ) (w : N), v = k • w → IsUnit k)
    (h : (latticeCone {v}).IsFaceOf (latticeCone (range b))) : v ∈ range b := by
  have hmem {x : ℝ ⊗[ℤ] N} : x ∈ latticeCone {v} ↔ ∃ r : ℝ, 0 ≤ r ∧ r • ((1 : ℝ) ⊗ₜ[ℤ] v) = x := by
    rw [latticeCone, image_singleton]
    exact Submodule.mem_span_singleton.trans
      ⟨fun ⟨r, hr⟩ => ⟨r, r.2, hr⟩, fun ⟨r, h0, hr⟩ => ⟨⟨r, h0⟩, hr⟩⟩
  have hcoord (i : Fin 3) (r : ℝ) :
      dualPairing (b.coord i) (r • ((1 : ℝ) ⊗ₜ[ℤ] v)) = r * b.coord i v := by
    rw [map_smul, dualPairing_one_tmul, smul_eq_mul]
  obtain ⟨j, hj⟩ : ∃ j, (1 : ℝ) ⊗ₜ[ℤ] b j ∈ latticeCone {v} := by
    by_contra! hn
    have hface := eq_hull_of_isFaceOf h
    rw [show {x ∈ (fun x : N => (1 : ℝ) ⊗ₜ[ℤ] x) '' range b | x ∈ latticeCone {v}} = ∅ from
      eq_empty_iff_forall_notMem.2 (by rintro _ ⟨⟨_, ⟨j, rfl⟩, rfl⟩, hj⟩; exact hn j hj)] at hface
    have hm : (1 : ℝ) ⊗ₜ[ℤ] v = 0 := by
      have := hmem.2 ⟨1, zero_le_one, one_smul _ _⟩
      rw [hface] at this
      simpa using this
    refine not_isUnit_zero (hv 0 0 ?_)
    rw [smul_zero]
    refine b.ext_elem fun i => ?_
    have := hcoord i 1
    rw [hm, smul_zero, map_zero, one_mul] at this
    simpa using this.symm
  obtain ⟨r, hr, hrj⟩ := hmem.1 hj
  have hij (i : Fin 3) : r * b.coord i v = if j = i then 1 else 0 := by
    rw [← hcoord, hrj, dualPairing_one_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs <;> simp
  have hv' : v = b.coord j v • b j := by
    refine b.ext_elem fun i => ?_
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    split_ifs with h
    · rw [h, Module.Basis.coord_apply]
    · have h1 := hij j
      have h2 := hij i
      rw [if_pos rfl] at h1
      rw [if_neg h] at h2
      exact_mod_cast (mul_eq_zero.1 h2).resolve_left fun h0 => by simp [h0] at h1
  have h1 := hij j
  rw [if_pos rfl] at h1
  have hpos : 0 < b.coord j v := by
    have : (0 : ℝ) < b.coord j v := by
      by_contra! h0
      linarith [mul_nonpos_of_nonneg_of_nonpos hr h0]
    exact_mod_cast this
  rcases Int.isUnit_iff.1 (hv _ _ hv') with h | h
  · exact ⟨j, by rw [hv', h, one_smul]⟩
  · omega

/-- A cone over a basis that is a face of a cone over another basis is that cone. -/
theorem range_eq_of_latticeCone_eq {F : Fan N} {b b' : Module.Basis (Fin 3) ℤ N}
    (hb' : latticeCone (range b') ∈ F.cones) {s : Set N} (hs : s ⊆ range b)
    (h : latticeCone (range b') = latticeCone s) : range b' = range b := by
  refine eq_of_subset_of_ncard_le ?_ ?_ (finite_range _)
  · rintro _ ⟨i, rfl⟩
    exact mem_range_of_isFaceOf (isRayGenerator_basis hb' i).2
      ((isFaceOf_latticeCone b' (singleton_subset_iff.2 ⟨i, rfl⟩)).trans
        (h ▸ isFaceOf_latticeCone b hs))
  · rw [← image_univ, ← image_univ, ncard_image_of_injective _ b.injective,
      ncard_image_of_injective _ b'.injective]

/-- The toric variety of the fan `F` is a **smooth quasi-projective Calabi-Yau threefold** all of
whose cones lie in cones of dimension three:

* smooth, with cones of dimension three: every cone lies in one over a basis of the lattice;
* the canonical bundle is trivial: a linear form is one at the primitive generators of the rays;
* quasi-projective: there is a divisor, with the coefficient `φ v` at the ray of `v`, that is ample:
  on each maximal cone `φ` is a linear form, which lies strictly below `φ` at the other rays.

Original citation: Cox, Little, Schenck, Toric Varieties.
See more: García Barroso, González Pérez, Popescu-Pampu, The combinatorics of plane curve singularities,
arXiv:1909.06974, Proposition 3.17; Ginzburg, Lectures on Noncommutative Geometry,
arXiv:math/0506603 -/
structure IsCalabiYauFan (F : Fan N) : Prop where
  exists_basis : ∀ c ∈ F.cones, ∃ b : Module.Basis (Fin 3) ℤ N,
    c ≤ latticeCone (range b) ∧ latticeCone (range b) ∈ F.cones
  exists_dual : ∃ m : Module.Dual ℤ N, ∀ v, IsRayGenerator F v → m v = 1
  exists_support : ∃ φ : N → ℤ, ∀ b : Module.Basis (Fin 3) ℤ N, latticeCone (range b) ∈ F.cones →
    ∃ l : Module.Dual ℤ N, (∀ i, l (b i) = φ (b i)) ∧
      ∀ v, IsRayGenerator F v → v ∉ range b → l v < φ v

/-- The cones of the fan `F` are those over the faces of the triangles of `X`, placed at height one,
in the coordinates `e` of the lattice. -/
def IsFanOf (X : ToricTriangulation) (e : ((ℤ × ℤ) × ℤ) ≃ₗ[ℤ] N) (F : Fan N) : Prop :=
  ∀ c, c ∈ F.cones ↔
    ∃ σ, ∃ s ⊆ range (X.vertex σ), c = latticeCone ((fun p => e (p, (1 : ℤ))) '' s)

/-- The maximal cones of such a threefold are the cones over triangles of area one half. -/
theorem IsCalabiYauFan.exists_toricTriangulation {F : Fan N} (hF : IsCalabiYauFan F) :
    ∃ (X : ToricTriangulation) (e : ((ℤ × ℤ) × ℤ) ≃ₗ[ℤ] N), IsFanOf X e F := by
  classical
  obtain ⟨m, hm⟩ := hF.exists_dual
  obtain ⟨φ, hφ⟩ := hF.exists_support
  obtain ⟨c₀, hc₀⟩ := F.nonempty
  obtain ⟨b₀, -, hb₀⟩ := hF.exists_basis c₀ hc₀
  obtain ⟨b₁, hb₁⟩ := (exists_basis_iff ![(0, 0), (1, 0), (0, 1)]).2 (by simp [planeDet])
  set e := b₁.equiv b₀ (Equiv.refl _)
  have he (i : Fin 3) : e (b₁ i) = b₀ i := Module.Basis.equiv_apply ..
  have hme (x : (ℤ × ℤ) × ℤ) : m (e x) = x.2 := by
    have : m ∘ₗ e.toLinearMap = LinearMap.snd ℤ (ℤ × ℤ) ℤ := b₁.ext fun i => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hm _ (isRayGenerator_basis hb₀ i), hb₁]
      rfl
    exact LinearMap.congr_fun this x
  let ι := {c // c ∈ F.cones ∧ ∃ b : Module.Basis (Fin 3) ℤ N, c = latticeCone (range b)}
  have key (c : ι) :
      ∃ v : Fin 3 → ℤ × ℤ, planeDet (v 1 - v 0) (v 2 - v 0) = 1 ∧
        ∃ b : Module.Basis (Fin 3) ℤ N, c.1 = latticeCone (range b) ∧ ∀ i, b i = e (v i, 1) := by
    obtain ⟨c, hc, b, rfl⟩ := c
    have hv (i : Fin 3) : e.symm (b i) = ((e.symm (b i)).1, 1) := by
      refine Prod.ext rfl ?_
      rw [← hme, e.apply_symm_apply, hm _ (isRayGenerator_basis hc i)]
    rcases Int.isUnit_iff.1 ((exists_basis_iff fun i => (e.symm (b i)).1).1
      ⟨b.map e.symm, fun i => by rw [Module.Basis.map_apply, hv]⟩) with h | h
    · exact ⟨_, h, b, rfl, fun i => by rw [← hv, e.apply_symm_apply]⟩
    · refine ⟨fun i => (e.symm (b (Equiv.swap 1 2 i))).1, ?_, b.reindex (Equiv.swap 1 2), ?_,
        fun i => ?_⟩
      · beta_reduce
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        simp only [planeDet] at h ⊢
        linarith
      · rw [Module.Basis.range_reindex]
      · rw [Module.Basis.reindex_apply, Equiv.symm_swap, ← hv, e.apply_symm_apply]
  choose v hdet b hb hbv using key
  have : Finite ι := .of_injective (fun c : ι => (⟨c.1, c.2.1⟩ : F.cones)) fun _ _ h =>
    Subtype.ext (congrArg (fun x : F.cones => x.1) h)
  have : Nonempty ι := ⟨⟨_, hb₀, b₀, rfl⟩⟩
  have hmem (c : ι) : latticeCone (range (b c)) ∈ F.cones := hb c ▸ c.2.1
  have hG (c : ι) : range (b c) = (fun p => e (p, (1 : ℤ))) '' range (v c) := by
    rw [← range_comp]
    exact congrArg range (funext (hbv c))
  let ε := (Finite.equivFin ι).symm
  refine ⟨{ numTriangles := Nat.card ι
            numTriangles_pos := Nat.card_pos
            vertex := fun σ => v (ε σ)
            det_eq_one := fun σ => hdet _
            range_injective := fun σ τ h => ε.injective (Subtype.ext ?_)
            exists_height := ⟨fun p => φ (e (p, 1)), fun σ => ?_⟩ }, e, fun c => ⟨fun hc => ?_, ?_⟩⟩
  · rw [hb, hb, hG, hG]
    exact congrArg (fun s => latticeCone (_ '' s)) h
  · obtain ⟨l, hl, hl'⟩ := hφ _ (hmem (ε σ))
    have hlin (p : ℤ × ℤ) :
        l (e ((1, 0), 0)) * p.1 + l (e ((0, 1), 0)) * p.2 + l (e (0, 1)) = l (e (p, 1)) := by
      have : (p, (1 : ℤ)) = p.1 • ((1, 0), 0) + p.2 • ((0, 1), 0) + (0, 1) := by
        ext <;> simp
      rw [this]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    refine ⟨_, _, _, fun i => (hlin _).trans ?_, fun τ j h => (hlin _).trans_lt ?_⟩
    · rw [← hbv, hl, hbv]
    · refine hl' _ (hbv _ _ ▸ isRayGenerator_basis (hmem _) j) fun h' => h ?_
      rw [hG] at h'
      obtain ⟨p, hp, hpe⟩ := h'
      obtain rfl : p = v (ε τ) j := congrArg Prod.fst (e.injective hpe)
      exact hp
  · obtain ⟨b', hle, hb'⟩ := hF.exists_basis c hc
    set d : ι := ⟨_, hb', b', rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_subset_of_le hc (hmem d) (hb d ▸ hle)
    rw [hG] at hs
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.1 hs
    exact ⟨ε.symm d, t, ht.trans_eq (congrArg (fun d => range (v d)) (ε.apply_symm_apply d).symm),
      rfl⟩
  · rintro ⟨σ, s, hs, rfl⟩
    exact F.isFaceOf_mem _ (hmem (ε σ)) _ (isFaceOf_latticeCone _ (hG _ ▸ image_mono hs))

variable {X Y : ToricTriangulation} {e : ((ℤ × ℤ) × ℤ) ≃ₗ[ℤ] N} {F : Fan N}

/-- The fan of triangles is that of a smooth quasi-projective toric Calabi-Yau threefold. -/
theorem IsFanOf.isCalabiYauFan (hF : IsFanOf X e F) : IsCalabiYauFan F := by
  choose b hb hG using X.exists_basis e
  have hray {v : N} (hv : IsRayGenerator F v) : ∃ σ i, v = e (X.vertex σ i, 1) := by
    obtain ⟨σ, s, hs, h⟩ := (hF _).1 hv.1
    obtain ⟨i, hi⟩ := mem_range_of_isFaceOf hv.2
      (h ▸ isFaceOf_latticeCone (b σ) (hG σ ▸ image_mono hs))
    exact ⟨σ, i, by rw [← hb, hi]⟩
  obtain ⟨h, hh⟩ := X.exists_height
  refine ⟨fun c hc => ?_, ⟨LinearMap.snd ℤ (ℤ × ℤ) ℤ ∘ₗ e.symm.toLinearMap, fun v hv => ?_⟩,
    fun v => h (e.symm v).1, fun b' hb' => ?_⟩
  · obtain ⟨σ, s, hs, rfl⟩ := (hF c).1 hc
    exact ⟨b σ, (isFaceOf_latticeCone (b σ) (hG σ ▸ image_mono hs)).le,
      (hF _).2 ⟨σ, _, subset_rfl, by rw [hG]⟩⟩
  · obtain ⟨σ, i, rfl⟩ := hray hv
    simp
  · obtain ⟨σ, s, hs, hc⟩ := (hF _).1 hb'
    have heq := range_eq_of_latticeCone_eq hb' (hG σ ▸ image_mono hs) hc
    obtain ⟨x, y, z, on, off⟩ := hh σ
    refine ⟨(x • LinearMap.fst ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ (ℤ × ℤ) ℤ + y • LinearMap.snd ℤ ℤ ℤ ∘ₗ
      LinearMap.fst ℤ (ℤ × ℤ) ℤ + z • LinearMap.snd ℤ (ℤ × ℤ) ℤ) ∘ₗ e.symm.toLinearMap,
      fun i => ?_, fun v hv hvb => ?_⟩
    · obtain ⟨j, hj⟩ := heq.subset ⟨i, rfl⟩
      rw [← hj, hb]
      simpa using on j
    · obtain ⟨τ, j, rfl⟩ := hray hv
      have := off τ j fun ⟨i, hi⟩ => hvb (heq ▸ ⟨i, by rw [hb, hi]⟩)
      simpa using this

/-- **The fans of smooth quasi-projective toric Calabi-Yau threefolds** all of whose cones lie in
cones of dimension three are the fans of the `ToricTriangulation`s. -/
theorem isCalabiYauFan_iff : IsCalabiYauFan F ↔ ∃ X e, IsFanOf X e F :=
  ⟨fun h => h.exists_toricTriangulation, fun ⟨_, _, h⟩ => h.isCalabiYauFan⟩

/-- The fan determines the triangles, up to their numbering. -/
theorem IsFanOf.exists_range_eq (hX : IsFanOf X e F) (hY : IsFanOf Y e F) (σ) :
    ∃ τ, range (X.vertex σ) = range (Y.vertex τ) := by
  obtain ⟨b, -, hb⟩ := X.exists_basis e σ
  have hc : latticeCone (range b) ∈ F.cones := (hX _).2 ⟨σ, _, subset_rfl, by rw [hb]⟩
  obtain ⟨τ, s, hs, h⟩ := (hY _).1 hc
  obtain ⟨b', -, hb'⟩ := Y.exists_basis e τ
  have := range_eq_of_latticeCone_eq hc (hb' ▸ image_mono hs) h
  rw [hb, hb'] at this
  exact ⟨τ, image_injective.2 (fun p q h => congrArg Prod.fst (e.injective h)) this⟩

end GromovWitten
