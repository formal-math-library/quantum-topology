/-
The orientation of a realised complex of tetrahedra is fundamental where the maps are positive.
-/
import Canon.Bordism.FundamentalChain
import Canon.Bridge.Proofs.RelativeModular.ComplexTriangulation
import Canon.Lemmas.Manifold.LocalSignCycle

/-!
# Positive realisations give fundamental orientations

A map of the standard tetrahedron is read in the coordinates at the last three vertices. When in
these coordinates the maps of a realisation have local sign one at the barycentres, the signed
tetrahedra represent the orientation of the manifold at their inner points.

## Main definitions

* `RelativeModular.simplexChart`: a map of the standard tetrahedron in coordinates.

## Main results

* `RelativeModular.TetComplex.IsRealization.isFundamental`
-/

open Set Function Filter Topology Module AlgebraicTopology
open Ptolemy (simplexPoint openTetrahedron permuteThrough simplexPoint_permuteThrough
  hasLocalSign_comp_permuteThrough)
open scoped Manifold

noncomputable section

namespace RelativeModular

variable {M : Type*} [TopologicalSpace M]

open Classical in
/-- A map of the standard tetrahedron in the coordinates at the last three vertices. -/
def simplexChart (q : C(stdSimplex ℝ (Fin 4), M)) (y : EuclideanSpace ℝ (Fin 3)) : M :=
  if h : simplexPoint y ∈ stdSimplex ℝ (Fin 4) then q ⟨_, h⟩ else q stdSimplex.barycenter

theorem simplexChart_of_mem (q : C(stdSimplex ℝ (Fin 4), M)) {y : EuclideanSpace ℝ (Fin 3)}
    (h : simplexPoint y ∈ stdSimplex ℝ (Fin 4)) : simplexChart q y = q ⟨_, h⟩ :=
  dif_pos h

theorem continuousOn_simplexChart (q : C(stdSimplex ℝ (Fin 4), M)) :
    ContinuousOn (simplexChart q) {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (q.continuous.comp ((Ptolemy.continuous_simplexPoint.comp continuous_subtype_val).subtype_mk
    fun y => y.2)).congr fun y => (simplexChart_of_mem q y.2).symm

theorem injOn_simplexChart {q : C(stdSimplex ℝ (Fin 4), M)} (hq : Injective q) :
    InjOn (simplexChart q) {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)} := fun y hy z hz e => by
  rw [simplexChart_of_mem q hy, simplexChart_of_mem q hz] at e
  exact Ptolemy.simplexPoint_injective (congrArg Subtype.val (hq e))

/-- A renumbering carries a point to the point with the renumbered coordinates. -/
theorem coe_map_perm (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    (stdSimplex.map π x : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ π.symm := funext fun i => by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single (π.symm i)
    (fun b hb hne => absurd (by simp at hb; rw [← hb, Equiv.symm_apply_apply]) hne)
    fun hn => absurd (by simp) hn]
  rfl

open TuraevViro.HTriangulation in
/-- Renumbering changes the coordinates by an affine map. -/
theorem simplexChart_comp_map (q : C(stdSimplex ℝ (Fin 4), M)) (π : Equiv.Perm (Fin 4))
    {y : EuclideanSpace ℝ (Fin 3)} (h : simplexPoint y ∈ stdSimplex ℝ (Fin 4)) :
    simplexChart (q.comp ⟨stdSimplex.map π, stdSimplex.continuous_map π⟩) y =
      simplexChart q (permuteThrough π y) := by
  have h' : simplexPoint (permuteThrough π y) ∈ stdSimplex ℝ (Fin 4) := by
    rw [simplexPoint_permuteThrough]
    exact comp_symm_mem_stdSimplex π h
  rw [simplexChart_of_mem _ h, simplexChart_of_mem _ h']
  exact congrArg q (Subtype.ext ((coe_map_perm π ⟨_, h⟩).trans
    (simplexPoint_permuteThrough π y).symm))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

open TuraevViro.HTriangulation in
/-- Renumbering by `π` multiplies the sign by that of `π`. -/
theorem hasLocalSign_simplexChart_comp_map {q : C(stdSimplex ℝ (Fin 4), M)} (hq : Injective q)
    (h : o.HasLocalSign (simplexChart q) barycentre 1) (π : Equiv.Perm (Fin 4))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ openTetrahedron) :
    o.HasLocalSign (simplexChart (q.comp ⟨stdSimplex.map π, stdSimplex.continuous_map π⟩)) y
      (Equiv.Perm.sign π : ℤ) := by
  have hy' : permuteThrough π y ∈ openTetrahedron := fun i => by
    rw [simplexPoint_permuteThrough]
    exact hy _
  have hs : o.HasLocalSign (simplexChart q) (permuteThrough π y) 1 :=
    h.of_isPreconnected (by norm_num) Ptolemy.isOpen_openTetrahedron
      ((continuousOn_simplexChart q).mono openTetrahedron_subset)
      ((injOn_simplexChart hq).mono openTetrahedron_subset)
      Ptolemy.convex_openTetrahedron.isPreconnected subset_rfl barycentre_mem_openTetrahedron hy'
  refine (mul_one (Equiv.Perm.sign π : ℤ) ▸ hasLocalSign_comp_permuteThrough π hs).congr ?_
  filter_upwards [Ptolemy.isOpen_openTetrahedron.mem_nhds hy] with z hz
  exact (simplexChart_comp_map q π (openTetrahedron_subset hz)).symm

/-- A tetrahedron whose map has sign `s` at its inner points represents `s` times the orientation
there. -/
theorem isLocalCycleAt_ofMap {g : C(stdSimplex ℝ (Fin 4), M)} (hg : Injective g) {s : ℤ}
    (b : stdSimplex ℝ (Fin 4)) (hb : ∀ i, 0 < b i)
    (h : o.HasLocalSign (simplexChart g) (WithLp.toLp 2 fun i => b i.succ) s) :
    Manifold.IsLocalCycleAt o (Finsupp.single (SingularSimplex.ofMap g) s) (g b) := by
  classical
  set D := openTetrahedron
  have hDsub : D ⊆ {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)} :=
    TuraevViro.HTriangulation.openTetrahedron_subset
  let P : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k =>
    WithLp.toLp 2 fun i => (b i.succ + if i.succ = k then 1 else 0) / 2
  let mid : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun x =>
    ⟨fun i => (b i + x i) / 2, fun i => by have := b.2.1 i; have := x.2.1 i; positivity,
      by rw [← Finset.sum_div, Finset.sum_add_distrib]; simp⟩
  have hP : ∀ x, SingularSimplex.affine P x = WithLp.toLp 2 fun i => mid x i.succ := fun x => by
    ext i
    simp only [SingularSimplex.affine_apply, P, mid, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, ← mul_div_assoc, ← Finset.sum_div, mul_add, mul_ite, mul_one,
      mul_zero, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    show _ = (b i.succ + x i.succ) / 2
    rw [stdSimplex.sum_eq_one, one_mul]
  have hsp : ∀ x, simplexPoint (SingularSimplex.affine P x) = mid x := fun x => by
    rw [hP]
    exact Ptolemy.simplexPoint_toLp (mid x).2.2
  have hPD : ∀ x, SingularSimplex.affine P x ∈ D := fun x i => by
    rw [hsp]
    have := hb i
    have := stdSimplex.zero_le x i
    show (0 : ℝ) < (b i + x i) / 2
    linarith
  let w : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (LinearEquiv.smulOfNeZero ℝ _ (1 / 2 : ℝ)
      (by norm_num))
  have hw : ∀ i, w i = P i.succ - P 0 := fun i => by
    ext j
    simp [w, P, EuclideanSpace.single, Fin.succ_ne_zero]
    split_ifs <;> ring
  have hω : w.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Basis.orientation_map, _root_.Orientation.map_eq_iff_det_pos _ _ (by simp)]
    rw [show (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ)
      (by norm_num)).toLinearMap = (1 / 2 : ℝ) • LinearMap.id from LinearMap.ext fun v => rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have hyb : WithLp.toLp 2 (fun i : Fin 3 => b i.succ) = SingularSimplex.affine P b := by
    rw [hP]
    ext i
    show b i.succ = (b i.succ + b i.succ) / 2
    ring
  have hloc := h.isLocalCycleAt Ptolemy.isOpen_openTetrahedron
    ((continuousOn_simplexChart g).mono hDsub) ((injOn_simplexChart hg).mono hDsub) P hPD b hb
    hyb.symm w hw hω
  have hgb : simplexChart g (WithLp.toLp 2 fun i => b i.succ) = g b := by
    have e : simplexPoint (WithLp.toLp 2 fun i : Fin 3 => b i.succ) = b :=
      Ptolemy.simplexPoint_toLp b.2.2
    rw [simplexChart_of_mem g (e.symm ▸ b.2)]
    exact congrArg g (Subtype.ext e)
  rw [hgb] at hloc
  refine hloc.of_homologousRel ?_
  -- the shrunk simplex is homologous to the simplex
  let K : stdSimplex ℝ (Fin 4) × unitInterval → stdSimplex ℝ (Fin 4) := fun p =>
    ⟨fun i => (1 - (p.2 : ℝ)) * mid p.1 i + (p.2 : ℝ) * p.1 i, fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.2 p.2.2.2) ((mid p.1).2.1 i))
        (mul_nonneg p.2.2.1 (p.1.2.1 i)),
      by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, stdSimplex.sum_eq_one,
          stdSimplex.sum_eq_one]
         ring⟩
  have hmid : Continuous mid := Continuous.subtype_mk (continuous_pi fun i =>
    ((continuous_const.add ((continuous_apply i).comp continuous_subtype_val)).div_const 2)) _
  have hK : Continuous K := Continuous.subtype_mk (continuous_pi fun i =>
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp (hmid.comp continuous_fst)))).add
    ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))) _
  have h1 : HomologousRel {g b}ᶜ
      (Finsupp.single (SingularSimplex.ofMap ⟨fun x => simplexChart g (SingularSimplex.affine P x),
        ((continuousOn_simplexChart g).mono hDsub).comp_continuous
          (SingularSimplex.affine P).continuous hPD⟩) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap g) 1) := by
    refine Manifold.homologousRel_single_ofMap_of_homotopy ({g b}ᶜ : Set M) ⟨g ∘ K,
      g.continuous.comp hK⟩ (fun x ⟨i, hi⟩ u e => ?_) (fun x => ?_) fun x => ?_
    · have h2 : (1 - (u : ℝ)) * ((b i + x i) / 2) + (u : ℝ) * x i = b i :=
        congrFun (congrArg Subtype.val (hg e)) i
      rw [hi] at h2
      nlinarith [hb i, u.2.1, u.2.2]
    · show simplexChart g _ = g (K (x, 0))
      rw [simplexChart_of_mem g (hDsub (hPD x))]
      refine congrArg g (Subtype.ext ?_)
      simp only [hsp]
      funext i
      simp [K]
    · show g x = g (K (x, 1))
      refine congrArg g (Subtype.ext ?_)
      funext i
      simp [K]
      rfl
  have h2 := h1.zsmul s
  rwa [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one] at h2

namespace TetComplex.IsRealization

variable {V : Type} [DecidableEq V] [Fintype V] [T2Space M]
  {C : TetComplex V} {q : C.Tet → C(stdSimplex ℝ (Fin 4), M)}

/-- **Positive realisations are fundamental.** -/
theorem isFundamental (h : C.IsRealization q)
    (hsign : ∀ t, o.HasLocalSign (simplexChart (q t)) TuraevViro.HTriangulation.barycentre 1) :
    h.orientation.IsFundamental o := by
  refine ⟨finrank_euclideanSpace_fin, fun s b hb => ?_⟩
  obtain ⟨t, π, e⟩ := h.exists_vertex_eq s
  set g := (q t).comp ⟨stdSimplex.map π, stdSimplex.continuous_map π⟩ with hg
  have hs : s.toSingular = g := ContinuousMap.ext fun x => by
    show h.triangulation.toHomeomorph _ = q t (stdSimplex.map π x)
    rw [← h.toHomeomorph_map t (stdSimplex.map π x)]
    refine congrArg _ (Subtype.ext ?_)
    exact (congrArg (fun f => (stdSimplex.map f x : _ → ℝ)) e).trans
      (congrArg Subtype.val (stdSimplex.map_comp_apply π (numbered C t) x)).symm
  have hginj : Injective g := (h.injective t).comp fun x y hxy => by
    have := congrArg (stdSimplex.map π.symm) hxy
    simpa [stdSimplex.map_comp_apply] using this
  have key := isLocalCycleAt_ofMap hginj b hb
    (hasLocalSign_simplexChart_comp_map (h.injective t) (hsign t) π (fun i => by
      rw [Ptolemy.simplexPoint_toLp (x := ⇑b) (stdSimplex.sum_eq_one b)]
      exact hb i))
  rw [show h.orientation.sign s = Equiv.Perm.sign π from h.sign_eq e]
  rw [← hs] at key
  exact key

end TetComplex.IsRealization

end RelativeModular
