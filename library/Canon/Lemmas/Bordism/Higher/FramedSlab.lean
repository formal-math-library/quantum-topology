/-
The part of a framed three-dimensional bordism in a slab.
-/
import Canon.Lemmas.Bordism.Higher.CircleSlice
import Canon.Lemmas.Bordism.Higher.FrameCovector
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.FramedFamilies
import Canon.Lemmas.StableMappingClass.HomSpaces.SlabCharts
import Canon.Lemmas.Surface.FrameParity.Parity

/-!
# Slabs of framed three-dimensional bordisms

The points of a framed three-dimensional bordism at a height `m` in the last direction and between
two heights in the direction before form a surface with boundary.  The frame gives it a formal
immersion into `ℝ³`, with the last coordinate read in the frame as transverse field.  The parity of
the frames along the boundary of such a surface compares its two ends.

## Main definitions

* `HigherBord.StrSimplex.slab σ a b m`: the points of the bordism at the height `m` and between the
  heights `a` and `b`.
* `HigherBord.StrSimplex.levelImmersion`: the formal immersion of a surface in a level.

## Main results

* `HigherBord.StrSimplex.exists_formalImmersion_slab`, `HigherBord.StrSimplex.isCompact_slab`: the
  slab is a compact surface with boundary and a formal immersion.
* `HigherBord.StrSimplex.exists_circles_slice`: the ends of a slab consist of circles.
* `HigherBord.StrSimplex.prod_neg_loopSign_eq_of_slab`: the frames along the two ends of a slab.
-/

open Set Function Topology Bundle Manifold Matrix Skein.FrameSign
open scoped ContDiff

noncomputable section

namespace HigherBord

/-- A tangent vector of a set on which a linear functional vanishes is tangent to the level of the
functional. -/
theorem IsLocalEquation.mem_tangentSpace_inter_level {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M x F) (hx : x ∈ M) (φ : E →L[ℝ] ℝ) {u v : E} (hu : fderiv ℝ F x u = 0)
    (hφu : φ u ≠ 0) (hv : fderiv ℝ F x v = 0) (hφv : φ v = 0) :
    v ∈ tangentSpace (M ∩ {e | φ e = φ x}) x := by
  rw [tangentSpace_eq_ker (h.inter_level φ hu hφu) ⟨hx, rfl⟩]
  show fderiv ℝ _ x v = 0
  rw [(HasFDerivAt.finCons (φ.hasFDerivAt.sub_const (φ x))
    (h.1.differentiable (by simp) _).hasFDerivAt).fderiv]
  refine funext fun i => Fin.cases ?_ (fun i => ?_) i
  · simpa using hφv
  · simpa using congrFun hv i

namespace StrSimplex

variable {r : ℕ} {k : Fin 3 → ℕ}
  (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k 0)

/-- The points of a framed bordism at the height `m` in the last direction and at heights from `a`
to `b` in the direction before. -/
def slab (a b m : ℝ) : Set (Ambient r 3 0) :=
  {e | e ∈ Total.toAmbient '' σ.M ∧ e.2.1 2 = m ∧ e.2.1 1 ∈ Icc a b}

variable {σ} {a b m : ℝ}

/-- The slab has charts in the half-plane, in which the points of its ends have vanishing first
coordinate. -/
theorem exists_slabChart (hab : a < b) {i j : Fin (k 1 + 1)} {i' : Fin (k 2 + 1)}
    (ha : a ∈ Ioo ((σ.I 1).a i (ExtSimplex.vertex 0)) ((σ.I 1).b i (ExtSimplex.vertex 0)))
    (hb : b ∈ Ioo ((σ.I 1).a j (ExtSimplex.vertex 0)) ((σ.I 1).b j (ExtSimplex.vertex 0)))
    (hm : m ∈ Ioo ((σ.I 2).a i' (ExtSimplex.vertex 0)) ((σ.I 2).b i' (ExtSimplex.vertex 0)))
    (x : σ.slab a b m) :
    ∃ C : DomainChart (𝓡∂ (1 + 1)) (σ.slab a b m), (x : Ambient r 3 0) ∈ C.source ∧
      (0 < C.coord x 0 ↔ coordT r 3 0 1 x ∈ Ioo a b) := by
  have hs : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero
  have hN : ∀ y ∈ σ.M, y.2.1 2 = m →
      Total.toAmbient '' σ.M ∩ {e | coordT r 3 0 2 e = coordT r 3 0 2 y.toAmbient} =
        Total.toAmbient '' σ.M ∩ {e | coordT r 3 0 2 e = m} := fun y _ hy => by
    rw [show coordT r 3 0 2 y.toAmbient = m from hy]
  refine StableMappingClass.HomSpaces.exists_domainChart_slab (H := coordT r 3 0 1)
    (N := Total.toAmbient '' σ.M ∩ {e | coordT r 3 0 2 e = m}) hab
    (fun y => and_assoc.symm) ?_ ?_ x
  · rintro _ ⟨⟨y, hy, rfl⟩, hym, -⟩
    have hym' : y.2.1 2 = m := hym
    obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.cut_submersive 2 i' y hy
      (by rw [hs y.2.2, hym']; exact hm.1.le) (by rw [hs y.2.2, hym']; exact hm.2.le)
    obtain ⟨u, hu, hpu⟩ := hT (Pi.single ⟨2, le_rfl⟩ 1, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have h1 : coordT r 3 0 2 u = 1 := by
      have := congrFun (congrArg Prod.fst hpu) ⟨2, le_rfl⟩
      simpa [cutProj] using this
    exact ⟨c + 1, _, by omega, hN y hy hym ▸ hF.inter_level (coordT r 3 0 2) hu (by simp [h1])⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hym, -⟩ hyab
    obtain ⟨l, hl₁, hl₂⟩ : ∃ l, (σ.I 1).a l y.2.2 ≤ y.2.1 1 ∧ y.2.1 1 ≤ (σ.I 1).b l y.2.2 := by
      rw [hs y.2.2]
      obtain h | h := hyab
      · exact ⟨i, (show y.2.1 1 = a from h) ▸ ⟨ha.1.le, ha.2.le⟩⟩
      · exact ⟨j, (show y.2.1 1 = b from h) ▸ ⟨hb.1.le, hb.2.le⟩⟩
    obtain ⟨-, c, F, -, hF, -, hT⟩ := σ.cut_submersive 1 l y hy hl₁ hl₂
    choose u hu hpu using fun w : {w : Fin 3 // 1 ≤ w} → ℝ =>
      hT (w, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have h0 : ∀ w q, (u w).2.1 q.1 = w q := fun w q => congrFun (congrArg Prod.fst (hpu w)) q
    let e₁ : {w : Fin 3 // 1 ≤ w} := ⟨1, le_rfl⟩
    let e₂ : {w : Fin 3 // 1 ≤ w} := ⟨2, by decide⟩
    refine ⟨u (Pi.single e₁ 1), hN y hy hym ▸ hF.mem_tangentSpace_inter_level ⟨y, hy, rfl⟩
      (coordT r 3 0 2) (hu (Pi.single e₂ 1)) ?_ (hu _) ?_, ?_⟩
    · simpa [e₂] using (h0 (Pi.single e₂ 1) e₂).trans_ne (by simp)
    · simpa [e₁, e₂] using h0 (Pi.single e₁ 1) e₂
    · simpa [e₁, e₂] using h0 (Pi.single e₁ 1) e₁

/-- The slab is compact when the bordism has no points over the ends of the first direction. -/
theorem isCompact_slab {i j : Fin (k 1 + 1)} {i' : Fin (k 2 + 1)}
    (hends : ∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2)
    (ha : a ∈ Ioo ((σ.I 1).a i (ExtSimplex.vertex 0)) ((σ.I 1).b i (ExtSimplex.vertex 0)))
    (hb : b ∈ Ioo ((σ.I 1).a j (ExtSimplex.vertex 0)) ((σ.I 1).b j (ExtSimplex.vertex 0)))
    (hm : m ∈ Ioo ((σ.I 2).a i' (ExtSimplex.vertex 0)) ((σ.I 2).b i' (ExtSimplex.vertex 0))) :
    IsCompact (σ.slab a b m) := by
  have hs : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  let B : Set ((Fin 3 → ℝ) × ExtSimplex 0) := (fun t : ℝ × ℝ => (![t.1, t.2, m], s₀)) ''
    (Icc ((σ.I 0).b 0 s₀) ((σ.I 0).a (Fin.last _) s₀) ×ˢ Icc a b)
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_Icc).image (by
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    fin_cases i <;> simp <;> fun_prop)
  have h := (σ.proper B (by
    rintro _ ⟨t, ⟨⟨h3, h4⟩, h5, h6⟩, rfl⟩ i
    fin_cases i
    · exact ⟨((σ.I 0).lt 0 s₀).trans_le h3, h4.trans_lt ((σ.I 0).lt _ s₀)⟩
    · exact ⟨(((σ.I 1).a_mono 0 i (Fin.zero_le _) s₀).trans_lt ha.1).trans_le h5,
        h6.trans_lt (hb.2.trans_le ((σ.I 1).b_mono j _ (Fin.le_last _) s₀))⟩
    · exact ⟨((σ.I 2).a_mono 0 i' (Fin.zero_le _) s₀).trans_lt hm.1,
        hm.2.trans_le ((σ.I 2).b_mono i' _ (Fin.le_last _) s₀)⟩)
    hB).image Total.continuous_toAmbient
  convert h using 1
  ext e
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hym, hyab⟩
    have h0 := hends y hy
    rw [hs y.2.2] at h0
    refine ⟨y, ⟨hy, (y.2.1 0, y.2.1 1), ⟨h0, hyab⟩, ?_⟩, rfl⟩
    refine Prod.ext (funext fun i => ?_) (hs _).symm
    fin_cases i
    · rfl
    · rfl
    · exact hym.symm
  · rintro ⟨y, ⟨hy, t, ⟨-, ht⟩, hty⟩, rfl⟩
    have h1 : y.2.1 = ![t.1, t.2, m] := congrArg Prod.fst hty.symm
    exact ⟨⟨y, hy, rfl⟩, congrFun h1 2, (congrFun h1 1 : y.2.1 1 = t.2) ▸ ht⟩

/-! ### Surfaces in a level -/

/-- A tangent vector of a family over the point has no component along the simplex. -/
theorem snd_snd_eq_zero (x : σ.M) {e : Ambient r 3 0}
    (he : e ∈ tangentSpace (Total.toAmbient '' σ.M) x.1.toAmbient) : e.2.2 = 0 := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion x x.2
  have h := hF.simplexProj_mem x.2 (tangentSpace_le_ker hF he)
  refine funext fun i => ?_
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  simpa [simplexDirection, simplexProj] using h

section Level

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {p : S → σ.M}
  (hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient r 3 0) ∞ fun x => (p x).1.toAmbient)

omit [IsManifold (𝓡∂ 2) ∞ S] in
include hp in
/-- The differential of a smooth map to a framed bordism has tangent values. -/
theorem mfderiv_toAmbient_mem (x : S) (v : TangentSpace (𝓡∂ 2) x) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient r 3 0) (fun x => (p x).1.toAmbient) x v : Ambient r 3 0) ∈
      tangentSpace (Total.toAmbient '' σ.M) (p x).1.toAmbient :=
  FurtherTheory.FramedMarking.mfderiv_mem_tangentSpace hp
    (fun y => mem_image_of_mem Total.toAmbient (p y).2) x v

/-- The differential of a smooth map to a framed bordism, as a vertical vector. -/
def verticalDeriv (x : S) : TangentSpace (𝓡∂ 2) x →ₗ[ℝ] verticalSpace σ.M (p x) :=
  LinearMap.codRestrict _ ((LinearMap.prodMap LinearMap.id (LinearMap.fst ℝ _ _)).comp
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient r 3 0) (fun x => (p x).1.toAmbient) x).toLinearMap) fun v => by
      have h := mfderiv_toAmbient_mem hp x v
      have h0 : ∀ e : Ambient r 3 0, e.2.2 = 0 → e = (e.1, e.2.1, 0) := fun e he => by rw [← he]
      rw [h0 _ (snd_snd_eq_zero (p x) h)] at h
      exact h

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The components along the box of the vertical differential. -/
theorem verticalDeriv_apply (x : S) (v : TangentSpace (𝓡∂ 2) x) (i : Fin 3) :
    (verticalDeriv hp x v).1.2 i =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun x => (p x).1.2.1 i) x v := by
  have h := ((coordT r 3 0 i).hasFDerivAt.hasMFDerivAt.comp x
    (hp.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv
  exact (congrArg (fun T => T v) h).symm

omit [IsManifold (𝓡∂ 2) ∞ S] in
include hp in
/-- A map to a framed bordism that is smooth in the ambient space is continuous. -/
theorem continuous_of_contMDiff_toAmbient : Continuous p :=
  Topology.IsInducing.subtypeVal.continuous_iff.2
    (Total.isInducing_toAmbient.continuous_iff.2 hp.continuous)

/-- A smooth surface in a level of the last direction of a framed bordism, at a height in one of the
intervals, has a formal immersion: the differential read in the frame.  The transverse field is the
last coordinate read in the frame. -/
def levelImmersion (hi : ∀ x, Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient r 3 0) (fun x => (p x).1.toAmbient) x)) {m : ℝ}
    {i : Fin (k 2 + 1)}
    (hm : m ∈ Ioo ((σ.I 2).a i (ExtSimplex.vertex 0)) ((σ.I 2).b i (ExtSimplex.vertex 0)))
    (hpm : ∀ x, (p x).1.2.1 2 = m) : Surface.FormalImmersion (𝓡∂ 2) S where
  map x := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap.comp
    ((σ.triv (p x)).toLinearMap.comp (verticalDeriv hp x))
  normal x := σ.frameCovec 2 (p x)
  continuous_map := by
    have hd : Continuous fun v : TangentBundle (𝓡∂ 2) S =>
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient r 3 0) (fun x => (p x).1.toAmbient) v.1 v.2 :
          Ambient r 3 0) :=
      continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, Ambient r 3 0)).continuous.comp (hp.continuous_tangentMap (by simp)))
    have h : Continuous fun v : TangentBundle (𝓡∂ 2) S => σ.total
        ⟨((p v.1).1, (verticalDeriv hp v.1 v.2).1), (p v.1).2, (verticalDeriv hp v.1 v.2).2⟩ :=
      σ.continuous_total.comp (Continuous.subtype_mk (Continuous.prodMk
        (continuous_subtype_val.comp ((continuous_of_contMDiff_toAmbient hp).comp
          (FiberBundle.continuous_proj _ (TangentSpace (𝓡∂ 2) : S → Type _))))
        (hd.fst.prodMk hd.snd.fst)) _)
    exact (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
      ((Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin 3))).continuous.comp h))
  continuous_normal := (σ.continuous_frameCovec 2).comp (continuous_of_contMDiff_toAmbient hp)
  injective x := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective.comp
    ((σ.triv (p x)).injective.comp fun v w h => hi x (by
      have h0 := fun v => snd_snd_eq_zero (p x) (mfderiv_toAmbient_mem hp x v)
      have h1 : ∀ e e' : Ambient r 3 0, (e.1, e.2.1) = (e'.1, e'.2.1) → e.2.2 = e'.2.2 → e = e' :=
        fun e e' h h' => Prod.ext (Prod.ext_iff.1 h).1 (Prod.ext (Prod.ext_iff.1 h).2 h')
      exact h1 _ _ (congrArg Subtype.val h) ((h0 v).trans (h0 w).symm)))
  notMem_range x := by
    rintro ⟨v, hv⟩
    have h := σ.frameCovec_dotProduct 2 (p x) (verticalDeriv hp x v)
    rw [verticalDeriv_apply, show (fun x => (p x).1.2.1 2) = fun _ => m from funext hpm,
      mfderiv_const] at h
    have h1 : σ.frameCovec 2 (p x) ⬝ᵥ σ.frameCovec 2 (p x) = 0 := by
      conv_lhs => rhs; rw [← hv]
      exact h
    exact frameCovec_ne_zero (m := i)
      (by rw [hpm, ExtSimplex.eq_vertex_zero (p x).1.2.2]; exact hm.1.le)
      (by rw [hpm, ExtSimplex.eq_vertex_zero (p x).1.2.2]; exact hm.2.le)
      (dotProduct_self_eq_zero.1 h1)

end Level

/-- The slab is a surface with a formal immersion.  Its boundary consists of the points of its ends,
and the second coordinate, read in the frame, is independent along the boundary of the velocity and
of the transverse field. -/
theorem exists_formalImmersion_slab {i j : Fin (k 1 + 1)} {i' : Fin (k 2 + 1)}
    (hab : a < b)
    (ha : a ∈ Ioo ((σ.I 1).a i (ExtSimplex.vertex 0)) ((σ.I 1).b i (ExtSimplex.vertex 0)))
    (hb : b ∈ Ioo ((σ.I 1).a j (ExtSimplex.vertex 0)) ((σ.I 1).b j (ExtSimplex.vertex 0)))
    (hm : m ∈ Ioo ((σ.I 2).a i' (ExtSimplex.vertex 0)) ((σ.I 2).b i' (ExtSimplex.vertex 0))) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) (σ.slab a b m))
      (_ : IsManifold (𝓡∂ 2) ∞ (σ.slab a b m)) (T : Surface.FormalImmersion (𝓡∂ 2) (σ.slab a b m))
      (p : C(σ.slab a b m, σ.M)), (∀ x, (p x).1.toAmbient = x) ∧
      (𝓡∂ 2).boundary (σ.slab a b m) = {x | x.1.2.1 1 = a ∨ x.1.2.1 1 = b} ∧
      (∀ x, T.normal x = σ.frameCovec 2 (p x)) ∧
      ∀ γ : ℝ → σ.slab a b m, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ →
        (∀ t, γ t ∈ (𝓡∂ 2).boundary (σ.slab a b m)) →
        ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) ≠ 0 →
          LinearIndependent ℝ ![T.map (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)),
            σ.frameCovec 1 (p (γ t)), T.normal (γ t)] := by
  have hch := exists_slabChart (σ := σ) (m := m) hab ha hb hm
  let _ := DomainChart.chartedSpace fun x => (hch x).imp fun _ h => h.1
  have : IsManifold (𝓡∂ 2) ∞ (σ.slab a b m) := DomainChart.isManifold _
  have hbd := StableMappingClass.HomSpaces.boundary_eq_of_slabChart (H := coordT r 3 0 1)
    (fun y hy => hy.2.2) hch
  let p : σ.slab a b m → σ.M := fun x => ⟨x.2.1.choose, x.2.1.choose_spec.1⟩
  have hpx : ∀ x, (p x).1.toAmbient = x := fun x => x.2.1.choose_spec.2
  have hp : (fun x => (p x).1.toAmbient) = Subtype.val := funext hpx
  have hps : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient r 3 0) ∞ fun x => (p x).1.toAmbient := by
    rw [hp]
    exact DomainChart.contMDiff_val _
  have hpi : ∀ x, Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient r 3 0) (fun x => (p x).1.toAmbient) x) := by
    rw [hp]
    exact DomainChart.injective_mfderiv_val _
  have hpt : ∀ x i, (p x).1.2.1 i = x.1.2.1 i := fun x i =>
    congrArg (fun e : Ambient r 3 0 => e.2.1 i) (hpx x)
  let T := levelImmersion hps hpi hm fun x => (hpt x 2).trans x.2.2.1
  refine ⟨_, this, T, ⟨p, continuous_of_contMDiff_toAmbient hps⟩, hpx, hbd, fun _ => rfl,
    fun γ hγ hγb t ht => ?_⟩
  let v : TangentSpace (𝓡∂ 2) (γ t) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)
  have hγab : ∀ s, (p (γ s)).1.2.1 1 ∈ ({a, b} : Set ℝ) := fun s => by
    have := hγb s
    rw [hbd] at this
    rw [hpt]
    exact this
  have hpc1 : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (p x).1.2.1 i := fun i =>
    (coordT r 3 0 i).contDiff.contMDiff.comp hps
  have h0 : ∀ i, (∀ s, (p (γ s)).1.2.1 i = (p (γ t)).1.2.1 i) →
      σ.frameCovec i (p (γ t)) ⬝ᵥ T.map (γ t) v = 0 := fun i hi => by
    refine (σ.frameCovec_dotProduct i (p (γ t)) (verticalDeriv hps (γ t) v)).trans ?_
    rw [verticalDeriv_apply]
    have h1 := mfderiv_comp t ((hpc1 i).mdifferentiableAt (by simp) (x := γ t))
      (hγ.mdifferentiableAt (by simp))
    rw [show (fun x => (p x).1.2.1 i) ∘ γ = fun _ => (p (γ t)).1.2.1 i from funext hi,
      mfderiv_const] at h1
    exact (congrArg (fun T => T (1 : ℝ)) h1).symm
  have h1 := h0 1 fun s => isPreconnected_univ.constant_of_mapsTo (toFinite {a, b}).isDiscrete
    ((hpc1 1).continuous.comp hγ.continuous).continuousOn (fun s _ => hγab s) (mem_univ s)
    (mem_univ t)
  have h2 := h0 2 fun s => by rw [hpt, hpt, (γ s).2.2.1, (γ t).2.2.1]
  have h3 : T.map (γ t) v ≠ 0 := fun h => ht (T.injective _ (h.trans (map_zero _).symm))
  have h4 : LinearIndependent ℝ ![σ.frameCovec 1 (p (γ t)), σ.frameCovec 2 (p (γ t))] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent]
    have hs := ExtSimplex.eq_vertex_zero (p (γ t)).1.2.2
    obtain h | h : _ = a ∨ _ = b := hγab t
    · exact cross_frameCovec_ne_zero (m := i) (by rw [h, hs]; exact ha.1.le)
        (by rw [h, hs]; exact ha.2.le)
    · exact cross_frameCovec_ne_zero (m := j) (by rw [h, hs]; exact hb.1.le)
        (by rw [h, hs]; exact hb.2.le)
  refine linearIndependent_finCons.2 ⟨h4, fun h5 => h3 (dotProduct_self_eq_zero.1 ?_)⟩
  obtain ⟨s, u, h6⟩ := Submodule.mem_span_pair.1 (by simpa using h5)
  conv_lhs => lhs; rw [← h6]
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h1,
    show T.normal (γ t) ⬝ᵥ T.map (γ t) v = 0 from h2, smul_zero, smul_zero, add_zero]

section Circles

variable {i j : Fin (k 1 + 1)} {i' : Fin (k 2 + 1)}
  (hends : ∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2)
  (hm : m ∈ Ioo ((σ.I 2).a i' (ExtSimplex.vertex 0)) ((σ.I 2).b i' (ExtSimplex.vertex 0)))

include hends hm

/-- The slices of a framed bordism without points over the ends of the first direction consist of
finitely many disjoint circles. -/
theorem exists_circles_slice
    (ha : a ∈ Ioo ((σ.I 1).a i (ExtSimplex.vertex 0)) ((σ.I 1).b i (ExtSimplex.vertex 0))) :
    ∃ (n : ℕ) (c : C(Fin n × Circle, σ.M)), Injective c ∧
      ∀ x, x ∈ range c ↔ x.1.2.1 1 = a ∧ x.1.2.1 2 = m := by
  obtain ⟨b, hab, hb⟩ := exists_between ha.2
  have hb' : b ∈ Ioo ((σ.I 1).a i (ExtSimplex.vertex 0)) ((σ.I 1).b i (ExtSimplex.vertex 0)) :=
    ⟨ha.1.trans hab, hb⟩
  obtain ⟨_, _, T, p, hp, hbd, -, -⟩ := exists_formalImmersion_slab (σ := σ) hab ha hb' hm
  have : CompactSpace (σ.slab a b m) :=
    isCompact_iff_compactSpace.1 (isCompact_slab hends ha hb' hm)
  obtain ⟨ι, _, c, hc, hd, hr⟩ := T.exists_circles_boundary
  have hpt : ∀ x i, (p x).1.2.1 i = x.1.2.1 i := fun x i =>
    congrArg (fun e : Ambient r 3 0 => e.2.1 i) (hp x)
  have hca : ∀ i z w, (p (c i z)).1.2.1 1 = (p (c i w)).1.2.1 1 := fun i z w => by
    refine isPreconnected_univ.constant_of_mapsTo (toFinite {a, b}).isDiscrete
      (f := fun z => (p (c i z)).1.2.1 1) (Continuous.continuousOn ?_) (fun z _ => ?_) (mem_univ z)
      (mem_univ w)
    · exact (continuous_apply 1).comp (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp (p.continuous.comp (c i).continuous))))
    · have h : c i z ∈ (𝓡∂ 2).boundary (σ.slab a b m) := hr ▸ mem_iUnion_of_mem i (mem_range_self z)
      rw [hbd] at h
      show (p (c i z)).1.2.1 1 = a ∨ (p (c i z)).1.2.1 1 = b
      rw [hpt]
      exact h
  classical
  let e := (Fintype.equivFin {i // (p (c i 1)).1.2.1 1 = a}).symm
  have hpi : Injective p := fun x y h => Subtype.ext (by rw [← hp, ← hp, h])
  refine ⟨_, ⟨fun x => p (c (e x.1) x.2), continuous_prod_of_discrete_left.2 fun i =>
    p.continuous.comp (c (e i)).continuous⟩, fun x y h => ?_, fun x => ⟨?_, fun hx => ?_⟩⟩
  · have h := hpi h
    obtain h1 | h1 := eq_or_ne x.1 y.1
    · rw [h1] at h
      exact Prod.ext h1 (hc _ h)
    · exact absurd ⟨y.2, h.symm⟩ (disjoint_left.1
        (hd fun h2 => h1 (e.injective (Subtype.ext h2))) ⟨x.2, rfl⟩)
  · rintro ⟨z, rfl⟩
    exact ⟨(hca _ _ 1).trans (e z.1).2, (hpt _ 2).trans (c _ _).2.2.1⟩
  · let y : σ.slab a b m := ⟨x.1.toAmbient, ⟨x.1, x.2, rfl⟩, hx.2,
      show x.1.2.1 1 ∈ Icc a b from hx.1.symm ▸ ⟨le_rfl, hab.le⟩⟩
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 (show y ∈ ⋃ i, range (c i) by
      rw [hr, hbd]
      exact .inl hx.1)
    have hpz : p (c i z) = x := Subtype.ext (Total.toAmbient_injective (by rw [hp, hz]))
    refine ⟨(e.symm ⟨i, (hca i 1 z).trans (hpz ▸ hx.1)⟩, z), ?_⟩
    show p (c (e (e.symm _)) z) = x
    rw [e.apply_symm_apply]
    exact hpz

/-- **The frames along the two ends of a framed surface.**  Let a framed bordism have no points over
the ends of the first direction, and let its slices at two heights `a < b` in the second direction
consist of disjoint circles.  Then the products of the opposites of the signs of the frames of the
last two coordinates along the circles agree. -/
theorem prod_neg_loopSign_eq_of_slab (hab : a < b)
    (ha : a ∈ Ioo ((σ.I 1).a i (ExtSimplex.vertex 0)) ((σ.I 1).b i (ExtSimplex.vertex 0)))
    (hb : b ∈ Ioo ((σ.I 1).a j (ExtSimplex.vertex 0)) ((σ.I 1).b j (ExtSimplex.vertex 0)))
    {n n' : ℕ} {c : C(Fin n × Circle, σ.M)} {c' : C(Fin n' × Circle, σ.M)} (hc : Injective c)
    (hc' : Injective c') (hr : ∀ x, x ∈ range c ↔ x.1.2.1 1 = a ∧ x.1.2.1 2 = m)
    (hr' : ∀ x, x ∈ range c' ↔ x.1.2.1 1 = b ∧ x.1.2.1 2 = m) {κ : C(Fin n × Circle, Frame)}
    {κ' : C(Fin n' × Circle, Frame)}
    (hκ : ∀ z, κ z = flagFrame (σ.frameCovec 1 (c z)) (σ.frameCovec 2 (c z)))
    (hκ' : ∀ z, κ' z = flagFrame (σ.frameCovec 1 (c' z)) (σ.frameCovec 2 (c' z))) :
    ∏ i, -loopSign (κ.curry i) = ∏ i, -loopSign (κ'.curry i) := by
  obtain ⟨_, _, T, p, hp, hbd, hN, hli⟩ := exists_formalImmersion_slab (σ := σ) hab ha hb hm
  have : CompactSpace (σ.slab a b m) :=
    isCompact_iff_compactSpace.1 (isCompact_slab hends ha hb hm)
  have hcm : ∀ x : σ.M, (x.1.2.1 1 = a ∨ x.1.2.1 1 = b) → x.1.2.1 2 = m →
      x.1.toAmbient ∈ σ.slab a b m := fun x h1 h2 => by
    refine ⟨⟨_, x.2, rfl⟩, h2, ?_⟩
    show x.1.2.1 1 ∈ Icc a b
    obtain h | h := h1 <;> rw [h]
    exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩]
  have h1 := fun z => (hr _).1 (mem_range_self z)
  have h1' := fun z => (hr' _).1 (mem_range_self z)
  have hcont : ∀ {n : ℕ} (c : C(Fin n × Circle, σ.M)) (i : Fin n),
      Continuous fun z => (c (i, z)).1.toAmbient := fun c i => Total.continuous_toAmbient.comp
    (continuous_subtype_val.comp (c.continuous.comp (Continuous.prodMk_right i)))
  let γ : Fin n ⊕ Fin n' → C(Circle, σ.slab a b m) := Sum.elim
    (fun i => ⟨fun z => ⟨(c (i, z)).1.toAmbient, hcm _ (.inl (h1 (i, z)).1) (h1 (i, z)).2⟩,
      (hcont c i).subtype_mk _⟩)
    (fun i => ⟨fun z => ⟨(c' (i, z)).1.toAmbient, hcm _ (.inr (h1' (i, z)).1) (h1' (i, z)).2⟩,
      (hcont c' i).subtype_mk _⟩)
  let q : Fin n ⊕ Fin n' → Circle → σ.M := Sum.elim (fun i z => c (i, z)) fun i z => c' (i, z)
  have hq : ∀ i z, p (γ i z) = q i z := fun i z => Subtype.ext (Total.toAmbient_injective (by
    rw [hp]
    cases i <;> rfl))
  have hqi : ∀ i j z w, q i z = q j w → i = j ∧ z = w := by
    rintro (i | i) (j | j) z w h
    · exact ⟨congrArg _ (Prod.ext_iff.1 (hc h)).1, (Prod.ext_iff.1 (hc h)).2⟩
    · exact absurd ((h1 (i, z)).1.symm.trans ((congrArg (fun x : σ.M => x.1.2.1 1) h).trans
        (h1' (j, w)).1)) hab.ne
    · exact absurd ((h1' (i, z)).1.symm.trans ((congrArg (fun x : σ.M => x.1.2.1 1) h).trans
        (h1 (j, w)).1)) hab.ne'
    · exact ⟨congrArg _ (Prod.ext_iff.1 (hc' h)).1, (Prod.ext_iff.1 (hc' h)).2⟩
  have h := T.prod_neg_loopSign_eq_one (V := fun x => σ.frameCovec 1 (p x))
    ((σ.continuous_frameCovec 1).comp p.continuous) hli (c := γ)
    (fun i z w h => (hqi i i z w (by rw [← hq, ← hq, h])).2) (fun i j hij => disjoint_left.2 ?_) ?_
    (κ := Sum.elim κ.curry κ'.curry) fun i z => ?_
  · rw [Fintype.prod_sum_type] at h
    exact (eq_inv_of_mul_eq_one_left h).trans (Int.units_inv_eq_self _)
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hij (hqi i j z w (by rw [← hq, ← hq, hw])).1
  · ext x
    rw [hbd, mem_iUnion]
    have hpt : ∀ i, (p x).1.2.1 i = x.1.2.1 i := fun i =>
      congrArg (fun e : Ambient r 3 0 => e.2.1 i) (hp x)
    constructor
    · rintro ⟨i | i, z, rfl⟩
      exacts [.inl (h1 (i, z)).1, .inr (h1' (i, z)).1]
    · rintro (h | h)
      · obtain ⟨z, hz⟩ := (hr (p x)).2 ⟨(hpt 1).trans h, (hpt 2).trans x.2.2.1⟩
        exact ⟨.inl z.1, z.2, Subtype.ext ((congrArg (fun x : σ.M => x.1.toAmbient) hz).trans
          (hp x))⟩
      · obtain ⟨z, hz⟩ := (hr' (p x)).2 ⟨(hpt 1).trans h, (hpt 2).trans x.2.2.1⟩
        exact ⟨.inr z.1, z.2, Subtype.ext ((congrArg (fun x : σ.M => x.1.toAmbient) hz).trans
          (hp x))⟩
  · rw [hN, hq]
    cases i
    exacts [hκ _, hκ' _]

end Circles

end HigherBord.StrSimplex
