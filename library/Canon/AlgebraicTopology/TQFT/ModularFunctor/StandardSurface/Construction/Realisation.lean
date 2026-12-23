import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Canon.Lemmas.ExtendedSurface.CrossingVanishing
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Realisation

variable {V V' ι : Type}

/-- the weights on V of the combination with weights a on the corners f i -/
def W (f : Fin 3 → V) (a : Fin 3 → ℝ) (v : V) : ℝ := ∑ i, if f i = v then a i else 0

lemma W_smul [Fintype V] {E : Type} [AddCommGroup E] [Module ℝ E] (f : Fin 3 → V) (a : Fin 3 → ℝ)
    (x : V → E) : ∑ v, W f a v • x v = ∑ i, a i • x (f i) := by
  simp only [W, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]; simp

lemma W_sum [Fintype V] (f : Fin 3 → V) (a : Fin 3 → ℝ) : ∑ v, W f a v = ∑ i, a i := by
  simpa using W_smul f a (fun _ => (1 : ℝ))

lemma W_nonneg (f : Fin 3 → V) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (v : V) : 0 ≤ W f a v :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [ha i]

lemma W_supp (f : Fin 3 → V) (a : Fin 3 → ℝ) (v : V) (hv : v ∉ range f) : W f a v = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [if_neg]; exact fun h => hv ⟨i, h⟩

lemma W_comp (g : V ≃ V') (f : Fin 3 → V) (a : Fin 3 → ℝ) : W f a ∘ g.symm = W (g ∘ f) a := by
  funext v
  simp only [W, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.eq_symm_apply]

lemma W_of_supp (f : Fin 3 → V) (hf : Function.Injective f) (w : V → ℝ)
    (hw : ∀ v, v ∉ range f → w v = 0) : W f (w ∘ f) = w := by
  funext v
  by_cases hv : v ∈ range f
  · obtain ⟨j, rfl⟩ := hv
    simp only [W, Function.comp_apply, hf.eq_iff]
    rw [Finset.sum_ite_eq']; simp
  · rw [W_supp f _ v hv, hw v hv]

lemma pt_mem {K : Tri V ι} {Y : ExtendedSurface} (R : Rz K Y) {f : Fin 3 → V} (hf : K.pos f)
    (a : stdPLTriangle) :
    ∑ i, (a : Fin (2 + 1) → ℝ) i • R.vtx (f i) ∈ Y.pl.complex.space := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨Finset.univ.image (R.vtx ∘ f), (R.faces _).2 ⟨by simp, f, hf, le_rfl⟩, ?_⟩
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => a.2.1 i) a.2.2 fun i _ => ?_
  exact subset_convexHull ℝ _ (by simp)

/-- the affine chart of the triangle f -/
def cf {K : Tri V ι} {Y : ExtendedSurface} (R : Rz K Y) {f : Fin 3 → V} (hf : K.pos f) :
    C(stdPLTriangle, Y.carrier) :=
  ⟨fun a => Y.pl.homeo ⟨_, pt_mem R hf a⟩, Y.pl.homeo.continuous.comp
    (Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _)⟩

lemma cf_spec {K : Tri V ι} {Y : ExtendedSurface} (R : Rz K Y) {f : Fin 3 → V} (hf : K.pos f)
    (a : stdPLTriangle) : (Y.pl.homeo.symm (cf R hf a) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (a : Fin (2 + 1) → ℝ) i • R.vtx (f i) := by
  simp [cf]

lemma isPt_of [Fintype V] {K : Tri V ι} {Y : ExtendedSurface} (R : Rz K Y) (f : Fin 3 → V)
    (y : Y.carrier)
    (a : stdPLTriangle) (hy : (Y.pl.homeo.symm y : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (a : Fin (2 + 1) → ℝ) i • R.vtx (f i)) : R.IsPt y (W f a) :=
  ⟨W_nonneg f a a.2.1, by rw [W_sum]; exact a.2.2, by rw [W_smul]; exact hy⟩

lemma cover {K : Tri V ι} {Y : ExtendedSurface} (R : Rz K Y) (x : Y.carrier) :
    ∃ f, K.pos f ∧ ∃ a : stdPLTriangle, (Y.pl.homeo.symm x : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (a : Fin (2 + 1) → ℝ) i • R.vtx (f i) := by
  have hx := (Y.pl.homeo.symm x).2
  rw [Geometry.SimplicialComplex.mem_space_iff] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨-, f, hf, hsf⟩ := (R.faces s).1 hs
  refine ⟨f, hf, ?_⟩
  have h1 := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hsf) hxs
  let L : (Fin (2 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Y.pl.N) :=
    ∑ i, (LinearMap.proj i).smulRight (R.vtx (f i))
  have hL : ∀ a, L a = ∑ i, a i • R.vtx (f i) := fun a => by simp [L]
  have h2 : convexHull ℝ ((Finset.univ.image (R.vtx ∘ f) : Finset _) : Set _) =
      L '' stdSimplex ℝ (Fin (2 + 1)) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
    congr 1
    ext p; simp [hL, Pi.single_apply]
  rw [h2] at h1
  obtain ⟨a, ha, hax⟩ := h1
  exact ⟨⟨a, ha⟩, by rw [← hax, hL]; rfl⟩

lemma even_fin3 (σp : Equiv.Perm (Fin 3)) (h : Equiv.Perm.sign σp = 1) :
    σp = 1 ∨ σp = finRotate 3 ∨ σp = finRotate 3 * finRotate 3 := by
  revert σp; decide

lemma t2 (Y : ExtendedSurface) : T2Space Y.carrier := Y.pl.homeo.symm.isEmbedding.t2Space

end Realisation

open StandardSurfaceConstruction.Realisation in
theorem realFacts : RealFacts := by
  intro V ι _ K Y R hK
  have vinj : Function.Injective R.vtx := R.indep.injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨f, hf, a, ha⟩ := cover R x
    exact ⟨W f a, f, isPt_of R f x a ha, hf, fun v hv => W_supp f a v hv⟩
  · intro w f h0 h1 hf hs
    have hw := W_of_supp f (hK.inj f hf) w hs
    let a : stdPLTriangle := ⟨w ∘ f, fun i => h0 _, by
      rw [← W_sum f (w ∘ f), hw, h1]⟩
    refine ⟨cf R hf a, ?_⟩
    have := isPt_of R f _ a (cf_spec R hf a)
    rwa [show W f a = w from hw] at this
  · intro x y w hx hy
    apply Y.pl.homeo.symm.injective
    exact Subtype.ext (hx.2.2.trans hy.2.2.symm)
  · intro x w w' hw hw'
    have hsum : ∑ v, (w - w') v = 0 := by simp [Finset.sum_sub_distrib, hw.2.1, hw'.2.1]
    have hv : Finset.univ.weightedVSub R.vtx (w - w') = (0 : EuclideanSpace ℝ (Fin Y.pl.N)) := by
      rw [Finset.weightedVSub_eq_linear_combination _ hsum]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hw.2.2, ← hw'.2.2, sub_self]
    funext v
    have := R.indep Finset.univ (w - w') hsum hv v (Finset.mem_univ v)
    simpa [sub_eq_zero] using this
  · intro c
    constructor
    · rintro ⟨v, hv, hc⟩
      have hof : Y.pl.complex.IsOrderedFace v := by
        by_contra h; rw [Y.orientation.toFun_eq_zero v h] at hv; exact absurd hv (by decide)
      obtain ⟨-, f', hf', hsub⟩ := (R.faces _).1 hof.2
      have hmem : ∀ i, ∃ j, v i = R.vtx (f' j) := fun i => by
        have := hsub (Finset.mem_image_of_mem v (Finset.mem_univ i))
        simpa [eq_comm] using this
      choose σp hσp using hmem
      have σpinj : Function.Injective σp := fun i j h => hof.1 (by rw [hσp, hσp, h])
      let e : Equiv.Perm (Fin (2 + 1)) := Equiv.ofBijective σp σpinj.bijective_of_finite
      have hve : v = (R.vtx ∘ f') ∘ e := funext fun i => hσp i
      have hs : Equiv.Perm.sign e = 1 := by
        have h1 := Y.orientation.toFun_comp_perm (R.vtx ∘ f') e
        rw [← hve, hv, R.orient f' hf', mul_one] at h1
        rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h
        · exact h
        · rw [h] at h1; norm_num at h1
      have hpos : K.pos (f' ∘ e) := by
        rcases even_fin3 e hs with h | h | h <;> rw [h]
        · exact hf'
        · exact hK.cyc _ hf'
        · rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
          exact hK.cyc _ (hK.cyc _ hf')
      refine ⟨f' ∘ e, hpos, fun x => ?_⟩
      rw [hc x, hve]; rfl
    · rintro ⟨f, hf, hc⟩
      exact ⟨R.vtx ∘ f, R.orient f hf, hc⟩
  · intro X _ F hF
    have := t2 Y
    have hcov : ∀ x, ∃ f, ∃ hf : K.pos f, ∃ a, x = cf R hf a := fun x => by
      obtain ⟨f, hf, a, ha⟩ := cover R x
      refine ⟨f, hf, a, Y.pl.homeo.symm.injective (Subtype.ext ?_)⟩
      rw [ha, cf_spec]
    have : CompactSpace stdPLTriangle :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (2 + 1)))
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have heq : F ⁻¹' C = ⋃ f, ⋃ hf : K.pos f, cf R hf '' ((F ∘ cf R hf) ⁻¹' C) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_image, Function.comp_apply]
      constructor
      · intro hx
        obtain ⟨f, hf, a, rfl⟩ := hcov x
        exact ⟨f, hf, a, hx, rfl⟩
      · rintro ⟨f, hf, a, ha, rfl⟩; exact ha
    rw [heq]
    refine isClosed_iUnion_of_finite fun f => isClosed_iUnion_of_finite fun hf => ?_
    exact ((hC.preimage (hF f hf _ (cf_spec R hf))).isCompact.image (cf R hf).continuous).isClosed

namespace Realisation

variable {V V' ι ι' : Type}

lemma coord (x : stdPLCircle) (j : Fin (2 + 1)) :
    0 ≤ (x : Fin (2 + 1) →₀ ℝ) j ∧ (x : Fin (2 + 1) →₀ ℝ) j ≤ 1 := by
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 x.2
  have hsub : (s : Set (Fin (2 + 1) →₀ ℝ)) ⊆
      (Finsupp.lapply (R := ℝ) (M := ℝ) j) ⁻¹' Icc 0 1 := by
    simp only [Geometry.SimplicialComplex.stdSimplexBoundary,
      Geometry.SimplicialComplex.onFinsupp, Geometry.SimplicialComplex.ofAffineIndependent,
      PreAbstractSimplicialComplex.map] at hs
    obtain ⟨s', -, rfl⟩ := hs
    intro y hy
    simp only [Finset.coe_image, mem_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    simp only [mem_preimage, Finsupp.lapply_apply, Finsupp.single_apply, mem_Icc]
    split_ifs <;> norm_num
  have := convexHull_min hsub ((convex_Icc (0 : ℝ) 1).linear_preimage _) hx
  simpa using this

lemma ang_mem (x : stdPLCircle) : 0 ≤ ang x ∧ ang x ≤ 3 := by
  have h0 := coord x 0
  have h1 := coord x 1
  have h2 := coord x 2
  unfold ang
  split_ifs <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

lemma quarter (x : stdPLCircle) : ∃ m : Fin 4, ((m : ℕ) : ℝ) ≤ 4 * ang x / 3 ∧
    4 * ang x / 3 ≤ (m : ℕ) + 1 := by
  obtain ⟨h0, h3⟩ := ang_mem x
  set r := 4 * ang x / 3 with hr
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r4 : r ≤ 4 := by rw [hr]; linarith
  refine ⟨⟨min ⌊r⌋₊ 3, by omega⟩, ?_, ?_⟩
  · exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le r0)
  · show r ≤ ((min ⌊r⌋₊ 3 : ℕ) : ℝ) + 1
    rcases le_or_gt ⌊r⌋₊ 3 with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one r).le
    · rw [min_eq_right h.le]; push_cast; linarith

/-- the weights α, β on two vertices p, q -/
def W2 (p q : V) (α β : ℝ) (v : V) : ℝ := (if v = p then α else 0) + (if v = q then β else 0)

lemma W2_pt [Fintype V] {K : Tri V ι} {Y : ExtendedSurface} (R : Rz K Y) (x : Y.carrier)
    (p q : V) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : α + β = 1)
    (hx : (Y.pl.homeo.symm x : EuclideanSpace ℝ (Fin Y.pl.N)) = α • R.vtx p + β • R.vtx q) :
    R.IsPt x (W2 p q α β) :=
  ⟨fun v => by unfold W2; split_ifs <;> linarith, by simp [W2, Finset.sum_add_distrib, h1],
    by simp [W2, add_smul, Finset.sum_add_distrib, ite_smul, hx]⟩

lemma W2_comp (g : V ≃ V') (p q : V) (α β : ℝ) : W2 p q α β ∘ g.symm = W2 (g p) (g q) α β := by
  funext v; simp [W2, Equiv.symm_apply_eq]

lemma transport (hRF : RealFacts) [Fintype V] [Fintype V'] {K : Tri V ι} {K' : Tri V' ι'}
    {Y Y' : ExtendedSurface} (R : Rz K Y) (R' : Rz K' Y') (hK : K.Good) (hK' : K'.Good)
    (g : V ≃ V') (hg : ∀ f, K.pos f → K'.pos (g ∘ f)) :
    ∃ h : Y.carrier → Y'.carrier, ∀ x w, R.IsPt x w → R'.IsPt (h x) (w ∘ g.symm) := by
  have F := hRF V ι K Y R hK
  have F' := hRF V' ι' K' Y' R' hK'
  have : ∀ x, ∃ y, ∀ w, R.IsPt x w → R'.IsPt y (w ∘ g.symm) := by
    intro x
    obtain ⟨w, f, hw, hf, hs⟩ := F.1 x
    obtain ⟨y, hy⟩ := F'.2.1 (w ∘ g.symm) (g ∘ f) (fun v => hw.1 _)
      (by rw [← hw.2.1]; exact Equiv.sum_comp g.symm w) (hg f hf)
      (fun v hv => hs _ fun ⟨i, hi⟩ => hv ⟨i, by simp [hi]⟩)
    exact ⟨y, fun w' hw' => by rwa [F.2.2.2.1 x w w' hw hw'] at hy⟩
  choose h hh using this
  exact ⟨h, hh⟩

end Realisation

open StandardSurfaceConstruction.Realisation in
theorem simpPos : RealFacts → SimpPos := by
  intro hRF V ι V' ι' _ _ K K' Y Y' R R' g σi hK hK' hpos hbd hY hY'
  have F := hRF V ι K Y R hK
  have F' := hRF V' ι' K' Y' R' hK'
  have hg' : ∀ f, K'.pos f → K.pos (g.symm ∘ f) := fun f hf => by
    rw [hpos]; convert hf using 1; funext i; simp
  obtain ⟨h, hh⟩ := transport hRF R R' hK hK' g fun f hf => (hpos f).1 hf
  obtain ⟨k, hk⟩ := transport hRF R' R hK' hK g.symm hg'
  have hkh : ∀ x, k (h x) = x := fun x => by
    obtain ⟨w, -, hw, -⟩ := F.1 x
    have := hk _ _ (hh x w hw)
    have e : (w ∘ g.symm) ∘ g.symm.symm = w := by funext v; simp
    rw [e] at this
    exact F.2.2.1 _ _ w this hw
  have hhk : ∀ x, h (k x) = x := fun x => by
    obtain ⟨w, -, hw, -⟩ := F'.1 x
    have := hh _ _ (hk x w hw)
    have e : (w ∘ g.symm.symm) ∘ g.symm = w := by funext v; simp
    rw [e] at this
    exact F'.2.2.1 _ _ w this hw
  have hcont : Continuous h := F.2.2.2.2.2 _ h fun f hf c hc => by
    have : h ∘ c = cf R' ((hpos f).1 hf) := by
      funext a
      have h1 := hh _ _ (isPt_of R f (c a) a (hc a))
      rw [W_comp] at h1
      exact F'.2.2.1 _ _ _ h1 (isPt_of R' _ _ a (cf_spec R' _ a))
    rw [this]; exact (cf R' _).continuous
  have hcont' : Continuous k := F'.2.2.2.2.2 _ k fun f hf c hc => by
    have : k ∘ c = cf R (hg' f hf) := by
      funext a
      have h1 := hk _ _ (isPt_of R' f (c a) a (hc a))
      rw [W_comp] at h1
      exact F.2.2.1 _ _ _ h1 (isPt_of R _ _ a (cf_spec R _ a))
    rw [this]; exact (cf R _).continuous
  let e : Y.carrier ≃ₜ Y'.carrier := ⟨⟨h, k, hkh, hhk⟩, hcont, hcont'⟩
  have hparam : ∀ i t, h (Y.param (R.idx i) t) = Y'.param (R'.idx (σi i)) t := by
    intro i t
    obtain ⟨m, hm1, hm2⟩ := quarter t
    have a0 : 0 ≤ ((m : ℕ) : ℝ) + 1 - 4 * ang t / 3 := by linarith
    have a1 : 0 ≤ 4 * ang t / 3 - (m : ℕ) := by linarith
    have hs : ((m : ℕ) : ℝ) + 1 - 4 * ang t / 3 + (4 * ang t / 3 - (m : ℕ)) = 1 := by ring
    have p1 := W2_pt R _ _ _ _ _ a0 a1 hs (R.param i t m hm1 hm2)
    have p2 := W2_pt R' _ _ _ _ _ a0 a1 hs (R'.param (σi i) t m hm1 hm2)
    have p3 := hh _ _ p1
    rw [W2_comp, hbd, hbd] at p3
    exact F'.2.2.1 _ _ _ p3 p2
  refine ⟨⟨e, fun i => ⟨R'.idx (σi (R.idx.symm i)), fun t => ?_⟩, ?_, ?_⟩, hh, hparam⟩
  · have := hparam (R.idx.symm i) t
    rwa [Equiv.apply_symm_apply] at this
  · intro c hc
    obtain ⟨f, hf, hcf⟩ := (F.2.2.2.2.1 c).1 hc
    refine ⟨(⟨e, e.continuous⟩ : C(Y.carrier, Y'.carrier)).comp c,
      (F'.2.2.2.2.1 _).2 ⟨g ∘ f, (hpos f).1 hf, fun a => ?_⟩, Relation.ReflTransGen.refl⟩
    have h1 := hh _ _ (isPt_of R f (c a) a (hcf a))
    rw [W_comp] at h1
    exact h1.2.2.trans (W_smul _ _ _)
  · intro x y; simp [hY, hY']

namespace Existence

open Geometry Geometry.SimplicialComplex

/-- the vertex `e j` of ∂Δ² -/
abbrev e (j : Fin (2 + 1)) : Fin (2 + 1) →₀ ℝ := Finsupp.single j 1

lemma edge_mem_faces (j : Fin (2 + 1)) :
    ({e j, e (j + 1)} : Finset (Fin (2 + 1) →₀ ℝ)) ∈ (stdSimplexBoundary 2).faces := by
  refine ⟨{j, j + 1}, ?_, ?_⟩
  · exact (by decide : ∀ j : Fin 3, ({j, j + 1} : Finset (Fin 3)).Nonempty ∧
      ({j, j + 1} : Finset (Fin 3)) ≠ Finset.univ) j
  · show Finset.image e {j, j + 1} = _
    rw [Finset.image_insert, Finset.image_singleton]

lemma lineMap_mem (j : Fin (2 + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (e j) (e (j + 1)) s ∈ (stdSimplexBoundary 2).space := by
  rw [mem_space_iff]
  refine ⟨_, edge_mem_faces j, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

/-- the point at parameter s of the edge e j → e (j + 1) -/
def cpt (j : Fin (2 + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : stdPLCircle :=
  ⟨_, lineMap_mem j hs⟩

lemma cpt_apply (j : Fin (2 + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin (2 + 1)) :
    (cpt j s hs : Fin (2 + 1) →₀ ℝ) k =
      (1 - s) * (if j = k then 1 else 0) + s * (if j + 1 = k then 1 else 0) := by
  simp only [cpt, AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]

lemma ang_cpt (j : Fin (2 + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (h : ¬ (j = 2 ∧ s = 1)) :
    ang (cpt j s hs) = (j : ℕ) + s := by
  have h0 := hs.1
  unfold ang
  simp only [cpt_apply]
  fin_cases j
  · simp
  · by_cases hs0 : s = 0
    · subst hs0; simp
    · simp [hs0]
  · have hs1 : s ≠ 1 := fun h' => h ⟨rfl, h'⟩
    have : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
    by_cases hs0 : s = 0
    · subst hs0; simp (config := { decide := true }); norm_num
    · simp [hs0, this]

lemma ang_cpt_two_one (hs : (1 : ℝ) ∈ Icc (0 : ℝ) 1) : ang (cpt 2 1 hs) = 0 := by
  unfold ang; simp only [cpt_apply]; simp (config := { decide := true })

/-- every point of ∂Δ² lies on an edge -/
lemma exists_mem_segment (z : stdPLCircle) :
    ∃ j : Fin (2 + 1), (z : Fin (2 + 1) →₀ ℝ) ∈ segment ℝ (e j) (e (j + 1)) := by
  obtain ⟨s, hs, hz⟩ := mem_space_iff.1 z.2
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨j, hj⟩ := (by decide : ∀ u : Finset (Fin 3), u.Nonempty → u ≠ Finset.univ →
    ∃ j : Fin 3, u ⊆ {j, j + 1}) u hu.1 hu.2
  refine ⟨j, ?_⟩
  rw [← convexHull_pair]
  refine convexHull_mono ?_ hz
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  have hk' := hj hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  rcases hk' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- the quarter-turn position 4 * ang / 3 -/
def al (x : stdPLCircle) : ℝ := 4 * ang x / 3

lemma al_mem (hC : CircLaws) (x : stdPLCircle) : al x ∈ Ico (0 : ℝ) 4 := by
  obtain ⟨h0, h1⟩ := hC.2.1 x
  unfold al; constructor <;> linarith

lemma al_injective (hC : CircLaws) : Function.Injective al := by
  intro x y h
  obtain ⟨⟨κ, hκ⟩, -⟩ := hC
  have h' : ang x = ang y := by unfold al at h; linarith
  apply κ.injective
  rw [hκ, hκ, circ, circ, h']

lemma al_surj (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 4) : ∃ x, al x = t := by
  obtain ⟨h0, h1⟩ := ht
  have key : ∀ (j : Fin (2 + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), ¬ (j = 2 ∧ s = 1) →
      ((j : ℕ) : ℝ) + s = 3 * t / 4 → ∃ x, al x = t := fun j s hs hj hjs =>
    ⟨cpt j s hs, by unfold al; rw [ang_cpt j s hs hj, hjs]; ring⟩
  by_cases ha : 3 * t / 4 ≤ 1
  · exact key 0 (3 * t / 4) ⟨by linarith, ha⟩ (by simp) (by simp)
  by_cases hb : 3 * t / 4 ≤ 2
  · exact key 1 (3 * t / 4 - 1) ⟨by linarith, by linarith⟩ (by simp) (by simp)
  · exact key 2 (3 * t / 4 - 2) ⟨by linarith, by linarith⟩ (fun h => by linarith [h.2])
      (by simp)

/-- the quarter containing x -/
def qm (x : stdPLCircle) : Fin 4 := ⟨⌊al x⌋₊ % 4, Nat.mod_lt _ (by norm_num)⟩

lemma qm_val (hC : CircLaws) (x : stdPLCircle) :
    (((qm x : ℕ) : ℝ) ≤ al x) ∧ al x < ((qm x : ℕ) : ℝ) + 1 := by
  obtain ⟨h0, h1⟩ := al_mem hC x
  have hlt : ⌊al x⌋₊ < 4 := (Nat.floor_lt h0).2 (by exact_mod_cast h1)
  have hq : (qm x : ℕ) = ⌊al x⌋₊ := Nat.mod_eq_of_lt hlt
  rw [hq]
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩

variable {V ι : Type} [Fintype V]

/-- the point of the boundary circle i at x -/
def pt (K : Tri V ι) (i : ι) (x : stdPLCircle) : EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  (((qm x : ℕ) : ℝ) + 1 - al x) • bv (K.bd i (qm x)) +
    (al x - ((qm x : ℕ) : ℝ)) • bv (K.bd i (qm x + 1))

lemma pt_eq (hC : CircLaws) (K : Tri V ι) (i : ι) (x : stdPLCircle) (m : Fin 4)
    (h1 : ((m : ℕ) : ℝ) ≤ al x) (h2 : al x ≤ (m : ℕ) + 1) :
    pt K i x = (((m : ℕ) : ℝ) + 1 - al x) • bv (K.bd i m) +
      (al x - ((m : ℕ) : ℝ)) • bv (K.bd i (m + 1)) := by
  obtain ⟨hq1, hq2⟩ := qm_val hC x
  by_cases hm : m = qm x
  · subst hm; rfl
  have hlt : (m : ℕ) < (qm x : ℕ) + 1 := by exact_mod_cast (h1.trans_lt hq2)
  have hle : (qm x : ℕ) ≤ (m : ℕ) + 1 := by exact_mod_cast (hq1.trans h2)
  have hne : (m : ℕ) ≠ qm x := fun h => hm (Fin.ext h)
  have hq : (qm x : ℕ) = m + 1 := by omega
  have hm1 : m + 1 = qm x := Fin.ext (by simp [Fin.val_add]; omega)
  have hv : (((m + 1 : Fin 4) : ℕ) : ℝ) = (m : ℕ) + 1 := by rw [hm1, hq]; push_cast; ring
  have hal : al x = (m : ℕ) + 1 := by
    have : ((qm x : ℕ) : ℝ) = (m : ℕ) + 1 := by rw [hq]; push_cast; ring
    linarith
  unfold pt
  rw [← hm1, hv, hal]
  module

lemma pt_eq_lineMap (hC : CircLaws) (K : Tri V ι) (i : ι) (x : stdPLCircle) (m : Fin 4)
    (h1 : ((m : ℕ) : ℝ) ≤ al x) (h2 : al x ≤ (m : ℕ) + 1) :
    pt K i x = AffineMap.lineMap (bv (K.bd i m)) (bv (K.bd i (m + 1))) (al x - (m : ℕ)) := by
  rw [pt_eq hC K i x m h1 h2, AffineMap.lineMap_apply_module]
  module

lemma bv_apply (v w : V) :
    (bv v : EuclideanSpace ℝ (Fin (Fintype.card V))) (Fintype.equivFin V w) =
      if v = w then 1 else 0 := by
  unfold bv
  rw [PiLp.single_apply]
  simp [(Fintype.equivFin V).injective.eq_iff, eq_comm]

lemma bv_injective : Function.Injective (bv (V := V)) := by
  intro v w h
  have h1 := congrArg (fun z : EuclideanSpace ℝ _ => z (Fintype.equivFin V w)) h
  simp only [bv_apply] at h1
  by_contra hne
  simp [hne] at h1

omit [Fintype V] in
lemma vec3 (g : Fin 3 → V) : g = ![g 0, g 1, g 2] := by
  funext r; fin_cases r <;> rfl

omit [Fintype V] in
lemma rot {K : Tri V ι} (hK : K.Good) {f : Fin 3 → V} (hf : K.pos f) (k : Fin 3) :
    K.pos fun r => f (r + k) := by
  have h1 : ∀ g, K.pos g → K.pos fun r => g (r + 1) := fun g hg => by
    have := hK.cyc g hg
    convert this using 2 with r
    simp
  fin_cases k
  · simpa using hf
  · exact h1 f hf
  · have := h1 _ (h1 f hf)
    convert this using 2 with r
    simp only [add_assoc]
    rfl

lemma image_three (g : Fin 3 → V) :
    Finset.univ.image (bv ∘ g) = {bv (g 0), bv (g 1), bv (g 2)} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero]
  constructor
  · rintro (h | h | h | h) <;> simp_all
  · rintro (h | h | h) <;> simp_all

lemma image_vec (a p q : V) :
    Finset.univ.image (bv ∘ ![a, p, q]) = {bv a, bv p, bv q} := image_three _

lemma image_rot (f : Fin 3 → V) (k : Fin 3) :
    Finset.univ.image (bv ∘ fun r => f (r + k)) = Finset.univ.image (bv ∘ f) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨r, h⟩; exact ⟨r + k, h⟩
  · rintro ⟨r, h⟩; exact ⟨r - k, by simpa using h⟩

omit [Fintype V] in
lemma ne3 {K : Tri V ι} (hK : K.Good) {a p q : V} (h : K.pos ![a, p, q]) :
    a ≠ p ∧ a ≠ q ∧ p ≠ q := by
  have hi := hK.inj _ h
  exact ⟨fun e => absurd (hi (a₁ := 0) (a₂ := 1) e) (by decide),
    fun e => absurd (hi (a₁ := 0) (a₂ := 2) e) (by decide),
    fun e => absurd (hi (a₁ := 1) (a₂ := 2) e) (by decide)⟩

lemma card3 {K : Tri V ι} (hK : K.Good) {a p q : V} (h : K.pos ![a, p, q]) :
    ({bv a, bv p, bv q} : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := ne3 hK h
  exact Finset.card_eq_three.2 ⟨_, _, _, bv_injective.ne h1, bv_injective.ne h2,
    bv_injective.ne h3, rfl⟩

/-- a positive triangle through two distinct vertices p, q is (c, p, q) or (c, q, p) -/
lemma classify {K : Tri V ι} (hK : K.Good) {f : Fin 3 → V} (hf : K.pos f) {p q : V}
    (hp : p ∈ range f) (hq : q ∈ range f) (hpq : p ≠ q) :
    ∃ c, (K.pos ![c, p, q] ∨ K.pos ![c, q, p]) ∧
      Finset.univ.image (bv ∘ f) = {bv c, bv p, bv q} := by
  obtain ⟨j, rfl⟩ := hp
  have hg := rot hK hf (j - 1)
  set g : Fin 3 → V := fun r => f (r + (j - 1)) with hgdef
  have hg1 : g 1 = f j := by simp [hgdef]
  have himg : Finset.univ.image (bv ∘ f) = Finset.univ.image (bv ∘ g) :=
    (image_rot f (j - 1)).symm
  obtain ⟨r, rfl⟩ := hq
  have hr : f r = g (r - (j - 1)) := by simp [hgdef]
  rw [hr] at hpq ⊢
  rw [← hg1] at hpq ⊢
  rw [himg, image_three]
  generalize r - (j - 1) = r' at hpq ⊢
  fin_cases r'
  · refine ⟨g 2, Or.inr ?_, ?_⟩
    · have := rot hK hg 2
      convert this using 1
      funext r; fin_cases r <;> rfl
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [Finset.insert_comm, Finset.pair_comm]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd rfl hpq
  · refine ⟨g 0, Or.inl ?_, rfl⟩
    convert hg using 1
    exact (vec3 g).symm

lemma tri_mem {K : Tri V ι} {T} (hT : IsCx K T) {f : Fin 3 → V} (hf : K.pos f) :
    Finset.univ.image (bv ∘ f) ∈ T.faces :=
  (hT _).2 ⟨Finset.univ_nonempty.image _, f, hf, subset_rfl⟩

lemma three {K : Tri V ι} {T} (hT : IsCx K T) {w} (hw : w ∈ T.faces) (hc : w.card = 3) :
    ∃ f, K.pos f ∧ w = Finset.univ.image (bv ∘ f) := by
  obtain ⟨-, f, hf, hsub⟩ := (hT w).1 hw
  refine ⟨f, hf, Finset.eq_of_subset_of_card_le hsub ?_⟩
  refine Finset.card_image_le.trans ?_
  simp [hc]

lemma mem_range_of {f : Fin 3 → V} {p : V} {w : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))}
    (hw : w = Finset.univ.image (bv ∘ f)) (h : bv p ∈ w) : p ∈ range f := by
  rw [hw] at h
  obtain ⟨r, -, hr⟩ := Finset.mem_image.1 h
  exact ⟨r, bv_injective hr⟩

/-- the only triangle on a one-sided edge -/
lemma uniq {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) {a p q : V}
    (h : K.pos ![a, p, q]) (hn : ∀ b, ¬ K.pos ![b, q, p]) {w} (hw : w ∈ T.faces)
    (hpq : {bv p, bv q} ⊆ w) (hc : w.card = 3) : w = {bv a, bv p, bv q} := by
  obtain ⟨f, hf, rfl⟩ := three hT hw hc
  obtain ⟨c, hc' | hc', himg⟩ := classify hK hf
    (mem_range_of rfl (hpq (by simp))) (mem_range_of rfl (hpq (by simp))) (ne3 hK h).2.2
  · rw [himg, hK.opp a c p q h hc']
  · exact absurd hc' (hn c)

lemma bd_face {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) (i : ι) (m : Fin 4) :
    ({bv (K.bd i m), bv (K.bd i (m + 1))} : Finset _) ∈ (T.boundary 2).faces := by
  obtain ⟨a, ha⟩ := (hK.bd_edge i m).1
  have hn := (hK.bd_edge i m).2
  have h3 := tri_mem hT ha
  rw [image_vec] at h3
  have hsub : ({bv (K.bd i m), bv (K.bd i (m + 1))} : Finset _) ⊆
      {bv a, bv (K.bd i m), bv (K.bd i (m + 1))} := Finset.subset_insert _ _
  have ht : ({bv (K.bd i m), bv (K.bd i (m + 1))} : Finset _) ∈ T.faces :=
    T.down_closed h3 hsub (Finset.insert_nonempty _ _)
  refine ⟨ht, _, ht, subset_rfl, Finset.card_pair (bv_injective.ne (ne3 hK ha).2.2), _,
    ⟨h3, hsub, card3 hK ha⟩, fun w hw => uniq hK hT ha hn hw.1 hw.2.1 hw.2.2⟩

lemma bd_of_pos {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) {c p q : V}
    (h : K.pos ![c, p, q]) {W}
    (huniq : ∀ w, w ∈ T.faces ∧ {bv p, bv q} ⊆ w ∧ w.card = 3 → w = W) :
    ∃ i m, p = K.bd i m ∧ q = K.bd i (m + 1) := by
  refine hK.bd_all c p q h fun b hb => ?_
  have h1 := tri_mem hT h
  have h2 := tri_mem hT hb
  rw [image_vec] at h1 h2
  have e1 := huniq _ ⟨h1, Finset.subset_insert _ _, card3 hK h⟩
  have e2 := huniq _ ⟨h2, by rw [Finset.pair_comm]; exact Finset.subset_insert _ _,
    card3 hK hb⟩
  have hbm : bv b ∈ ({bv c, bv p, bv q} : Finset _) := by
    rw [e1, ← e2]; simp
  obtain ⟨hbq, hbp, -⟩ := ne3 hK hb
  simp only [Finset.mem_insert, Finset.mem_singleton, bv_injective.eq_iff] at hbm
  rcases hbm with rfl | rfl | rfl
  · have hr1 := rot hK h 1
    have hr2 := rot hK hb 1
    apply hK.asym _ hr1
    convert hr2 using 1
    funext r; fin_cases r <;> rfl
  · exact hbp rfl
  · exact hbq rfl

lemma bd_of_face {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) {t}
    (ht : t ∈ (T.boundary 2).faces) : ∃ i m, t ⊆ {bv (K.bd i m), bv (K.bd i (m + 1))} := by
  obtain ⟨-, u, hu, htu, hcard, W, -, huniq⟩ := ht
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨-, f, hf, hsub⟩ := (hT _).1 hu
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hsub (Finset.mem_insert_self _ _))
  obtain ⟨q, -, rfl⟩ :=
    Finset.mem_image.1 (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  simp only [Function.comp_apply] at hxy htu huniq ⊢
  have hpq : f p ≠ f q := fun e => hxy (by rw [e])
  obtain ⟨c, hc | hc, -⟩ := classify hK hf ⟨p, rfl⟩ ⟨q, rfl⟩ hpq
  · obtain ⟨i, m, h1, h2⟩ := bd_of_pos hK hT hc fun w hw => huniq w hw
    exact ⟨i, m, by rw [← h1, ← h2]; exact htu⟩
  · obtain ⟨i, m, h1, h2⟩ := bd_of_pos hK hT hc fun w hw =>
      huniq w ⟨hw.1, by rw [Finset.pair_comm]; exact hw.2.1, hw.2.2⟩
    exact ⟨i, m, by rw [← h1, ← h2, Finset.pair_comm]; exact htu⟩

/-- The crossing sign of the edge from `p` to `q` with a dual edge `(t, t')`, read on vertices. -/
def edgeSign {T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card V)))}
    (o : T.Orientation 2) (p q : V)
    (t t' : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) : ℝ :=
  if t ∩ t' = {bv p, bv q} then ∑ x ∈ t' \ {bv p, bv q}, (o.toFun ![bv p, bv q, x] : ℝ) else 0

lemma edgeSign_swap {T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card V)))}
    (o : T.Orientation 2) (p q : V) (t t' : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) :
    edgeSign o q p t t' = -edgeSign o p q t t' := by
  unfold edgeSign
  rw [Finset.pair_comm (bv q) (bv p)]
  split_ifs
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : (![bv q, bv p, x] : Fin (2 + 1) → _) = ![bv p, bv q, x] ∘ Equiv.swap 0 1 := by
      funext k; fin_cases k <;> rfl
    rw [h, o.toFun_comp_perm, Equiv.Perm.sign_swap (by decide)]
    simp
  · simp

/-- at a positive triangle, an edge is crossed with sign `1` on the way in, `-1` on the way out -/
lemma edgeSign_of_inter {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) (o : T.Orientation 2)
    (ho : ∀ f, K.pos f → o.toFun (bv ∘ f) = 1) {p q r : V} (hp : K.pos ![r, p, q]) {t t'}
    (ht : t ∈ T.faces) (ht' : t' ∈ T.faces) (hc : t.card = 3) (hc' : t'.card = 3)
    (h2 : (t ∩ t').card = 2) (hi : t ∩ t' = {bv p, bv q}) :
    edgeSign o p q t t' = (if t' = ({bv r, bv p, bv q} : Finset _) then (1 : ℝ) else 0) -
      if t = ({bv r, bv p, bv q} : Finset _) then 1 else 0 := by
  have hne : t ≠ t' := fun e => by rw [e, Finset.inter_self] at h2; omega
  have side : ∀ u ∈ T.faces, u.card = 3 → {bv p, bv q} ⊆ u →
      u = {bv r, bv p, bv q} ∨ ∃ b, K.pos ![b, q, p] ∧ u = {bv b, bv p, bv q} := by
    intro u hu huc hsub
    obtain ⟨f, hf, rfl⟩ := three hT hu huc
    obtain ⟨c, hcp | hcp, himg⟩ := classify hK hf (mem_range_of rfl (hsub (by simp)))
      (mem_range_of rfl (hsub (by simp))) (ne3 hK hp).2.2
    · exact Or.inl (by rw [himg, hK.opp c r p q hcp hp])
    · exact Or.inr ⟨c, hcp, himg⟩
  have val : ∀ c : V, c ≠ p → c ≠ q → ({bv c, bv p, bv q} : Finset _) \ {bv p, bv q} = {bv c} :=
    fun c h1 h2 => by
    rw [Finset.insert_sdiff_of_notMem _ (by simp [bv_injective.eq_iff, h1, h2]),
      Finset.sdiff_self, insert_empty_eq]
  have hs : {bv p, bv q} ⊆ t := hi ▸ Finset.inter_subset_left
  have hs' : {bv p, bv q} ⊆ t' := hi ▸ Finset.inter_subset_right
  rw [edgeSign, if_pos hi]
  rcases side t' ht' hc' hs' with e | ⟨b, hb, e⟩
  · obtain ⟨h1, h3, -⟩ := ne3 hK hp
    rw [if_pos e, if_neg fun e' => hne (e'.trans e.symm), e, val r h1 h3, Finset.sum_singleton]
    have h : (![bv p, bv q, bv r] : Fin (2 + 1) → _) = bv ∘ fun k => ![r, p, q] (k + 1) := by
      funext k; fin_cases k <;> rfl
    rw [h, ho _ (rot hK hp 1)]
    simp
  · obtain ⟨h1, h3, -⟩ := ne3 hK hb
    have e1 : t = {bv r, bv p, bv q} := by
      rcases side t ht hc hs with e1 | ⟨b', hb', e1⟩
      · exact e1
      · exact absurd (e1.trans (by rw [hK.opp b' b q p hb' hb, ← e])) hne
    rw [if_neg fun e' => hne (e1.trans e'.symm), if_pos e1, e, val b h3 h1, Finset.sum_singleton]
    have h : (![bv p, bv q, bv b] : Fin (2 + 1) → _) =
        (bv ∘ fun k => ![b, q, p] (k + 1)) ∘ Equiv.swap 0 1 := by
      funext k; fin_cases k <;> rfl
    rw [h, o.toFun_comp_perm, ho _ (rot hK hb 1), Equiv.Perm.sign_swap (by decide)]
    simp

/-- the flux into a positive triangle through its three edges -/
lemma edgeSign_triangle {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) (o : T.Orientation 2)
    (ho : ∀ f, K.pos f → o.toFun (bv ∘ f) = 1) {p q r : V} (hp : K.pos ![p, q, r]) {t t'}
    (ht : t ∈ T.faces) (ht' : t' ∈ T.faces) (hc : t.card = 3) (hc' : t'.card = 3)
    (h2 : (t ∩ t').card = 2) :
    edgeSign o p q t t' + edgeSign o q r t t' + edgeSign o r p t t' =
      (if t' = ({bv p, bv q, bv r} : Finset _) then (1 : ℝ) else 0) -
        if t = ({bv p, bv q, bv r} : Finset _) then 1 else 0 := by
  obtain ⟨hpq, hpr, hqr⟩ := ne3 hK hp
  have hpos1 : K.pos ![q, r, p] := by
    convert rot hK hp 1 using 1
    funext k; fin_cases k <;> rfl
  have hpos2 : K.pos ![r, p, q] := by
    convert rot hK hp 2 using 1
    funext k; fin_cases k <;> rfl
  have i1 : ({bv q, bv r, bv p} : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) =
      {bv p, bv q, bv r} := by
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have i2 : ({bv r, bv p, bv q} : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) =
      {bv p, bv q, bv r} := by
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have ne_pair : ∀ {a b c : V}, a ≠ b → a ≠ c →
      ({bv b, bv c} : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) ≠ {bv a, bv b} ∧
      ({bv b, bv c} : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) ≠ {bv c, bv a} := by
    intro a b c hab hac
    constructor <;> intro e <;>
    · have : bv a ∈ ({bv b, bv c} : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) := by
        rw [e]; simp
      simp [bv_injective.eq_iff, hab, hac] at this
  by_cases h1 : t ∩ t' = {bv p, bv q}
  · have e := edgeSign_of_inter hK hT o ho hpos2 ht ht' hc hc' h2 h1
    rw [i2] at e
    rw [e, edgeSign, edgeSign, if_neg fun h => (ne_pair hpr.symm hqr.symm).2 (h1.symm.trans h),
      if_neg fun h => (ne_pair hpr.symm hqr.symm).1 (h1.symm.trans h)]
    simp
  by_cases h3 : t ∩ t' = {bv q, bv r}
  · have e := edgeSign_of_inter hK hT o ho hp ht ht' hc hc' h2 h3
    rw [e, edgeSign, edgeSign, if_neg h1, if_neg fun h => (ne_pair hpq hpr).2 (h3.symm.trans h)]
    simp
  by_cases h4 : t ∩ t' = {bv r, bv p}
  · have e := edgeSign_of_inter hK hT o ho hpos1 ht ht' hc hc' h2 h4
    rw [i1] at e
    rw [e, edgeSign, edgeSign, if_neg h1, if_neg h3]
    simp
  have hnot : ∀ u : Finset (EuclideanSpace ℝ (Fin (Fintype.card V))), u = {bv p, bv q, bv r} →
      ¬ t ∩ t' ⊆ u := by
    intro u hu hsub
    obtain ⟨x, y, hxy, hi⟩ := Finset.card_eq_two.1 h2
    have hx : x ∈ u := hsub (hi ▸ by simp)
    have hy : y ∈ u := hsub (hi ▸ by simp)
    rw [hu] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [Finset.pair_comm]
  rw [edgeSign, edgeSign, edgeSign, if_neg h1, if_neg h3, if_neg h4,
    if_neg fun e => hnot t' e Finset.inter_subset_right,
    if_neg fun e => hnot t e Finset.inter_subset_left]
  simp

/-- a flux-free triangulation has vanishing crossing numbers, so the zero form is its
intersection form -/
lemma isPLIntersectionForm_zero {K : Tri V ι} (hK : K.Good) (hF : K.CrossFree) {T} (hT : IsCx K T)
    (hM : T.IsCombinatorialManifoldWithBoundary 2) (o : T.Orientation 2)
    (ho : ∀ f, K.pos f → o.toFun (bv ∘ f) = 1) :
    PLIntersection.IsPLIntersectionForm
      (⟨Fintype.card V, T, hM, Homeomorph.refl _⟩ : PLManifold 2 T.space) o 0 := by
  set P : PLManifold 2 T.space := ⟨Fintype.card V, T, hM, Homeomorph.refl _⟩
  refine (PLIntersection.isPLIntersectionForm_zero_iff P o).2 fun c hc d hd => ?_
  suffices h : ∃ φ : V → ℝ, ∀ a p q, K.pos ![a, p, q] →
      (d.sum fun f s => s * edgeSign o p q f.1.1 f.1.2) = φ q - φ p by
    obtain ⟨φ, hφ⟩ := h
    refine PLIntersection.crossing_eq_zero_of_flux P o hc
      (fun x => if h : ∃ v, bv v = x then φ h.choose else 0) fun e => ?_
    obtain ⟨s, hs, -, h1, h2, hne⟩ := e.2
    obtain ⟨-, f, hf, hsub⟩ := (hT s).1 hs
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hsub h1)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hsub h2)
    simp only [Function.comp_apply] at hi hj
    have hpq : f i ≠ f j := fun e' => hne (by rw [← hi, ← hj, e'])
    have hval : ∀ v, (if h : ∃ w, bv w = bv v then φ h.choose else 0) = φ v := fun v => by
      have hex : ∃ w, bv w = bv v := ⟨v, rfl⟩
      rw [dif_pos hex, bv_injective hex.choose_spec]
    refine Eq.trans (b := d.sum fun g s => s * edgeSign o (f i) (f j) g.1.1 g.1.2) ?_ ?_
    · refine Finsupp.sum_congr fun g _ => ?_
      show _ * PLIntersection.crossSign P o e g = _
      rw [PLIntersection.crossSign, edgeSign, ← hi, ← hj]
    · simp only [← hi, ← hj, hval]
      obtain ⟨a, ha | ha, -⟩ := classify hK hf ⟨i, rfl⟩ ⟨j, rfl⟩ hpq
      · exact hφ a _ _ ha
      · have h := hφ a _ _ ha
        simp only [edgeSign_swap o (f i) (f j), mul_neg, Finsupp.sum_neg] at h
        linarith
  refine hF (fun p q => d.sum fun f s => s * edgeSign o p q f.1.1 f.1.2)
    (fun p q => ?_) (fun p q r hp => ?_) (fun i m => ?_)
  · rw [← Finsupp.sum_neg]
    exact Finsupp.sum_congr fun f _ => by rw [edgeSign_swap o p q]; ring
  · rw [← Finsupp.sum_add, ← Finsupp.sum_add]
    refine Eq.trans (Finsupp.sum_congr fun f _ => ?_) (PLIntersection.sum_dual_coboundary P hd
      fun u => if u = ({bv p, bv q, bv r} : Finset _) then 1 else 0)
    rw [← mul_add, ← mul_add,
      edgeSign_triangle hK hT o ho hp f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2]
  · refine Finset.sum_eq_zero fun f _ => mul_eq_zero_of_right _ (if_neg fun h => ?_)
    obtain ⟨a, ha⟩ := (hK.bd_edge i m).1
    have hn := (hK.bd_edge i m).2
    have e : f.1.1 = f.1.2 := (uniq hK hT ha hn f.2.1 (h ▸ Finset.inter_subset_left) f.2.2.2.1).trans
      (uniq hK hT ha hn f.2.2.1 (h ▸ Finset.inter_subset_right) f.2.2.2.2.1).symm
    have h2 := f.2.2.2.2.2
    rw [e, Finset.inter_self, f.2.2.2.2.1] at h2
    omega

lemma pt_mem_hull (hC : CircLaws) (K : Tri V ι) (i : ι) (x : stdPLCircle) :
    pt K i x ∈ convexHull ℝ (({bv (K.bd i (qm x)), bv (K.bd i (qm x + 1))} :
      Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) : Set _) := by
  obtain ⟨h1, h2⟩ := qm_val hC x
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
  exact ⟨_, _, by linarith, by linarith, by ring, rfl⟩

lemma pt_mem_bd (hC : CircLaws) {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) (i : ι)
    (x : stdPLCircle) : pt K i x ∈ (T.boundary 2).space :=
  mem_space_iff.2 ⟨_, bd_face hK hT i (qm x), pt_mem_hull hC K i x⟩

lemma pt_mem (hC : CircLaws) {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T) (i : ι)
    (x : stdPLCircle) : pt K i x ∈ T.space := by
  obtain ⟨s, hs, hx⟩ := mem_space_iff.1 (pt_mem_bd hC hK hT i x)
  exact mem_space_iff.2 ⟨s, hs.1, hx⟩

lemma pt_apply (K : Tri V ι) (i : ι) (x : stdPLCircle) (w : V) :
    pt K i x (Fintype.equivFin V w) =
      (((qm x : ℕ) : ℝ) + 1 - al x) * (if K.bd i (qm x) = w then 1 else 0) +
        (al x - ((qm x : ℕ) : ℝ)) * (if K.bd i (qm x + 1) = w then 1 else 0) := by
  simp [pt, bv_apply]

omit [Fintype V] in
lemma bd_inj' {K : Tri V ι} (hK : K.Good) {i j : ι} {m m' : Fin 4}
    (h : K.bd i m = K.bd j m') : i = j ∧ m = m' :=
  Prod.mk_inj.1 (hK.bd_inj (a₁ := (i, m)) (a₂ := (j, m')) h)

lemma pt_inj (hC : CircLaws) {K : Tri V ι} (hK : K.Good) {i j : ι} {x y : stdPLCircle}
    (h : pt K i x = pt K j y) : i = j ∧ x = y := by
  have hw := fun w => congrArg (fun z : EuclideanSpace ℝ _ => z (Fintype.equivFin V w)) h
  simp only [pt_apply] at hw
  have hne : ∀ m : Fin 4, m ≠ m + 1 := by decide
  have hpq : ∀ (i : ι) (m : Fin 4), K.bd i m ≠ K.bd i (m + 1) := fun i m e =>
    hne m (bd_inj' hK e).2
  obtain ⟨hx1, hx2⟩ := qm_val hC x
  obtain ⟨hy1, hy2⟩ := qm_val hC y
  have h1 := hw (K.bd i (qm x))
  rw [if_pos rfl, if_neg (hpq _ _).symm] at h1
  by_cases hp : K.bd j (qm y) = K.bd i (qm x)
  · obtain ⟨rfl, hm⟩ := bd_inj' hK hp
    have h2 := hw (K.bd j (qm x + 1))
    rw [hm, if_neg (hpq _ _), if_pos rfl] at h2
    exact ⟨rfl, al_injective hC (by linarith)⟩
  · rw [if_neg hp] at h1
    by_cases hq : K.bd j (qm y + 1) = K.bd i (qm x)
    · have h3 := hw (K.bd j (qm y))
      rw [if_neg (Ne.symm hp), if_pos rfl, if_neg (hpq _ _).symm] at h3
      by_cases hq' : K.bd i (qm x + 1) = K.bd j (qm y)
      · obtain ⟨rfl, hm1⟩ := bd_inj' hK hq
        obtain ⟨-, hm2⟩ := bd_inj' hK hq'
        exfalso
        rw [← hm2, add_assoc] at hm1
        exact absurd hm1 (by generalize qm x = m; revert m; decide)
      · rw [if_neg hq'] at h3; linarith
    · rw [if_neg hq] at h1; linarith

/-- the finiteness of ∂Δ² -/
lemma bd_finite : (stdSimplexBoundary 2).faces.Finite := (Set.toFinite _).image _

lemma pt_isPLMap (hC : CircLaws) (hH : HexEx) (K : Tri V ι) (i : ι) :
    (stdSimplexBoundary 2).IsPLMap fun x => pt K i x := by
  obtain ⟨T', hT'f, hT's, hT'⟩ := hH
  refine ⟨bd_finite, T', hT'f, hT's, fun s hs => ?_⟩
  obtain ⟨m, A, hA⟩ := hT' s hs
  refine ⟨(AffineMap.lineMap (bv (K.bd i m)) (bv (K.bd i (m + 1)))).comp
    (A - AffineMap.const ℝ _ ((m : ℕ) : ℝ)), fun x hx => ?_⟩
  show pt K i x = _
  rw [AffineMap.comp_apply, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply]
  obtain ⟨⟨h1, h2⟩, h3 | ⟨h0, h4⟩⟩ := hA x hx
  · have h3' : al x = A x := h3
    rw [← h3']
    rw [← h3'] at h1 h2
    exact pt_eq_lineMap hC K i x m h1 h2
  · have hal : al x = 0 := by unfold al; rw [h0]; ring
    have hm : m = 3 := by
      rw [h4] at h2
      have : (3 : ℕ) ≤ (m : ℕ) := by exact_mod_cast (show ((3 : ℕ) : ℝ) ≤ (m : ℕ) by
        push_cast; linarith)
      exact Fin.ext (by have := m.isLt; omega)
    subst hm
    rw [pt_eq_lineMap hC K i x 0 (by simp [hal]) (by simp [hal]), hal, h4]
    norm_num
    rfl

lemma exists_pt (hC : CircLaws) (K : Tri V ι) (i : ι) (m : Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ x, pt K i x = AffineMap.lineMap (bv (K.bd i m)) (bv (K.bd i (m + 1))) s := by
  obtain ⟨h0, h1⟩ := hs
  by_cases hm : m = 3 ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨x, hx⟩ := al_surj 0 ⟨le_rfl, by norm_num⟩
    refine ⟨x, ?_⟩
    rw [pt_eq_lineMap hC K i x 0 (by simp [hx]) (by simp [hx]), hx,
      show (0 : ℝ) - (((0 : Fin 4) : ℕ) : ℝ) = 0 by simp, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one]
    rfl
  · have hlt : ((m : ℕ) : ℝ) + s < 4 := by
      have hm3 : (m : ℕ) ≤ 3 := by have := m.isLt; omega
      by_cases h3 : (m : ℕ) = 3
      · have hs1 : s ≠ 1 := fun e => hm ⟨Fin.ext h3, e⟩
        have : s < 1 := lt_of_le_of_ne h1 hs1
        rw [h3]; push_cast; linarith
      · have : (m : ℕ) ≤ 2 := by omega
        have : ((m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
    obtain ⟨x, hx⟩ := al_surj ((m : ℕ) + s) ⟨by positivity, hlt⟩
    refine ⟨x, ?_⟩
    rw [pt_eq_lineMap hC K i x m (by rw [hx]; linarith) (by rw [hx]; linarith), hx]
    ring_nf

/-- the breakpoints on the three edges (positions 3/4, 3/2, 9/4) -/
def brk : Fin (2 + 1) → ℝ := ![3 / 4, 1 / 2, 1 / 4]

/-- the ends of the six pieces of ∂Δ² -/
def lo (jh : Fin (2 + 1) × Bool) : ℝ := if jh.2 then brk jh.1 else 0
def hi (jh : Fin (2 + 1) × Bool) : ℝ := if jh.2 then 1 else brk jh.1

/-- the quarter of each piece -/
def mq (jh : Fin (2 + 1) × Bool) : Fin 4 := if jh.2 then ![1, 2, 3] jh.1 else ![0, 1, 2] jh.1

lemma lo_mem (jh : Fin (2 + 1) × Bool) : lo jh ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨j, h⟩ := jh
  fin_cases j <;> cases h <;> norm_num [lo, brk]

lemma hi_mem (jh : Fin (2 + 1) × Bool) : hi jh ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨j, h⟩ := jh
  fin_cases j <;> cases h <;> norm_num [hi, brk]

lemma lo_lt_hi (jh : Fin (2 + 1) × Bool) : lo jh < hi jh := by
  obtain ⟨j, h⟩ := jh
  fin_cases j <;> cases h <;> norm_num [lo, hi, brk]

lemma num (jh : Fin (2 + 1) × Bool) :
    ((mq jh : ℕ) : ℝ) ≤ 4 * (((jh.1 : ℕ) : ℝ) + lo jh) / 3 ∧
      4 * (((jh.1 : ℕ) : ℝ) + lo jh) / 3 < 4 * (((jh.1 : ℕ) : ℝ) + hi jh) / 3 ∧
      4 * (((jh.1 : ℕ) : ℝ) + hi jh) / 3 ≤ ((mq jh : ℕ) : ℝ) + 1 := by
  obtain ⟨j, h⟩ := jh
  fin_cases j <;> cases h <;> norm_num [lo, hi, brk, mq]

/-- the piece jh of ∂Δ² -/
def pr (jh : Fin (2 + 1) × Bool) : stdPLCircle × stdPLCircle :=
  (cpt jh.1 (lo jh) (lo_mem jh), cpt jh.1 (hi jh) (hi_mem jh))

lemma pt_cpt (hC : CircLaws) (K : Tri V ι) (i : ι) (j : Fin (2 + 1)) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (m : Fin 4) (h1 : ((m : ℕ) : ℝ) ≤ 4 * (((j : ℕ) : ℝ) + s) / 3)
    (h2 : 4 * (((j : ℕ) : ℝ) + s) / 3 ≤ (m : ℕ) + 1) :
    pt K i (cpt j s hs) = AffineMap.lineMap (bv (K.bd i m)) (bv (K.bd i (m + 1)))
      (4 * (((j : ℕ) : ℝ) + s) / 3 - (m : ℕ)) := by
  by_cases hj : j = 2 ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := hj
    have hv : 4 * ((((2 : Fin (2 + 1)) : ℕ) : ℝ) + 1) / 3 = 4 := by norm_num
    rw [hv] at h1 h2 ⊢
    have hm : m = 3 := by
      have : (3 : ℕ) ≤ (m : ℕ) := by exact_mod_cast (show ((3 : ℕ) : ℝ) ≤ (m : ℕ) by
        push_cast; linarith)
      exact Fin.ext (by have := m.isLt; omega)
    subst hm
    have hal : al (cpt 2 1 hs) = 0 := by unfold al; rw [ang_cpt_two_one]; ring
    rw [pt_eq_lineMap hC K i _ 0 (by simp [hal]) (by simp [hal]), hal,
      show (0 : ℝ) - (((0 : Fin 4) : ℕ) : ℝ) = 0 by simp, AffineMap.lineMap_apply_zero,
      show (4 : ℝ) - (((3 : Fin 4) : ℕ) : ℝ) = 1 by norm_num, AffineMap.lineMap_apply_one]
    rfl
  · have hal : al (cpt j s hs) = 4 * (((j : ℕ) : ℝ) + s) / 3 := by
      unfold al; rw [ang_cpt j s hs hj]
    rw [← hal] at h1 h2 ⊢
    exact pt_eq_lineMap hC K i _ m h1 h2

lemma pt_orient (hC : CircLaws) {K : Tri V ι} (hK : K.Good) {T} (hT : IsCx K T)
    (o : T.Orientation 2) (ho : ∀ f, K.pos f → o.toFun (bv ∘ f) = 1) (i : ι) :
    ∃ S : Finset (stdPLCircle × stdPLCircle),
      (∀ z : stdPLCircle, ∃ xy ∈ S,
        (z : Fin (2 + 1) →₀ ℝ) ∈ segment ℝ (xy.1 : Fin (2 + 1) →₀ ℝ) xy.2) ∧
      ∀ xy ∈ S, stdPLCircle.IsForward xy.1 xy.2 ∧ ∃ a p q, o.toFun ![a, p, q] = 1 ∧
        ({p, q} : Finset _) ∈ (T.boundary 2).faces ∧
        IsForwardOnSegment p q (pt K i xy.1) (pt K i xy.2) := by
  refine ⟨Finset.univ.image pr, fun z => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_mem_segment z
    rw [segment_eq_image_lineMap] at hj
    obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := hj
    have key : ∀ h : Bool, t ∈ Icc (lo (j, h)) (hi (j, h)) → ∃ xy ∈ Finset.univ.image pr,
        (z : Fin (2 + 1) →₀ ℝ) ∈ segment ℝ (xy.1 : Fin (2 + 1) →₀ ℝ) xy.2 := fun h ht =>
      ⟨pr (j, h), Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        rw [← htz]
        show AffineMap.lineMap (e j) (e (j + 1)) t ∈ segment ℝ
          (AffineMap.lineMap (e j) (e (j + 1)) (lo (j, h)))
          (AffineMap.lineMap (e j) (e (j + 1)) (hi (j, h)))
        rw [← image_segment, segment_eq_Icc (lo_lt_hi _).le]
        exact ⟨t, ht, rfl⟩⟩
    by_cases hb : t ≤ brk j
    · exact key false ⟨by simp [lo]; exact ht0, by simpa [hi] using hb⟩
    · exact key true ⟨by simp [lo]; linarith, by simp [hi]; exact ht1⟩
  · intro xy hxy
    obtain ⟨⟨j, h⟩, -, rfl⟩ := Finset.mem_image.1 hxy
    refine ⟨⟨j, lo (j, h), hi (j, h), (lo_mem _).1, lo_lt_hi _, (hi_mem _).2, rfl, rfl⟩, ?_⟩
    obtain ⟨a, ha⟩ := (hK.bd_edge i (mq (j, h))).1
    refine ⟨bv a, bv (K.bd i (mq (j, h))), bv (K.bd i (mq (j, h) + 1)), ?_,
      bd_face hK hT i _, ?_⟩
    · have hv : (![bv a, bv (K.bd i (mq (j, h))), bv (K.bd i (mq (j, h) + 1))] :
          Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card V))) =
          bv ∘ ![a, K.bd i (mq (j, h)), K.bd i (mq (j, h) + 1)] := by
        funext r; fin_cases r <;> rfl
      rw [hv]
      exact ho _ ha
    · obtain ⟨n1, n2, n3⟩ := num (j, h)
      refine ⟨_, _, by linarith, by linarith, by linarith,
        pt_cpt hC K i j _ (lo_mem _) _ n1 (by linarith),
        pt_cpt hC K i j _ (hi_mem _) _ (by linarith) n3⟩

/-- the realisation of K on the standard vertices -/
def surf {K : Tri V ι} (hK : K.Good) (hF : K.CrossFree) {T} (hT : IsCx K T)
    (hM : T.IsCombinatorialManifoldWithBoundary 2) (o : T.Orientation 2)
    (ho : ∀ f, K.pos f → o.toFun (bv ∘ f) = 1) (hC : CircLaws) (hH : HexEx) :
    ExtendedSurface where
  carrier := T.space
  pl := ⟨Fintype.card V, T, hM, Homeomorph.refl _⟩
  orientation := o
  boundaryIndex := ι
  param i x := ⟨pt K i x, pt_mem hC hK hT i x⟩
  param_injective i x y h := (pt_inj hC hK (congrArg Subtype.val h)).2
  param_isPLMap i := pt_isPLMap hC hH K i
  param_disjoint i j hij := Set.disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ =>
    hij (pt_inj hC hK (congrArg Subtype.val (hx.trans hy.symm))).1
  iUnion_range_param := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, x, rfl⟩
      exact ⟨_, pt_mem_bd hC hK hT i x, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
      obtain ⟨i, m, hsub⟩ := bd_of_face hK hT ht
      have hy' := convexHull_mono (Finset.coe_subset.2 hsub) hyt
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
        segment_eq_image_lineMap] at hy'
      obtain ⟨s, hs, hsy⟩ := hy'
      obtain ⟨x, hx⟩ := exists_pt hC K i m hs
      exact ⟨i, x, Subtype.ext (hx.trans hsy)⟩
  param_orientation i := pt_orient hC hK hT o ho i
  form := 0
  form_isAlt _ := rfl
  form_isPLIntersectionForm := isPLIntersectionForm_zero hK hF hT hM o ho
  lagrangian := ⊤
  maximal_isotropic := ⟨fun _ _ _ _ => rfl, fun _ _ _ => le_top⟩

/-- the realisation data -/
def rz {K : Tri V ι} (hK : K.Good) (hF : K.CrossFree) {T} (hT : IsCx K T)
    (hM : T.IsCombinatorialManifoldWithBoundary 2) (o : T.Orientation 2)
    (ho : ∀ f, K.pos f → o.toFun (bv ∘ f) = 1) (hC : CircLaws) (hH : HexEx)
    (hind : AffineIndependent ℝ (bv (V := V))) : Rz K (surf hK hF hT hM o ho hC hH) where
  vtx := bv
  indep := hind
  faces := hT
  orient := ho
  idx := Equiv.refl ι
  param i x m h1 h2 := pt_eq hC K i x m h1 h2

end Existence

/-- every good triangulated surface is realised as an extended surface -/
theorem realEx : CxEx → CxMfd → CircLaws → HexEx → RealEx := by
  intro hCx hMf hC hH V ι _ K hK hF
  obtain ⟨hind, T, hT, o, ho⟩ := hCx V ι K hK
  exact ⟨Existence.surf hK hF hT (hMf V ι K T hK hT) o ho hC hH,
    ⟨Existence.rz hK hF hT (hMf V ι K T hK hT) o ho hC hH hind⟩, rfl, rfl⟩

end StandardSurfaceConstruction

end
