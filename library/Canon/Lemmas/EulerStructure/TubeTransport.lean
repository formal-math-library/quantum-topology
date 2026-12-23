/-
The degree of a distinguished field of any solid torus on a meridian disc.
-/
import Canon.Lemmas.EulerStructure.DiscDegree
import Canon.Lemmas.EulerStructure.TubeCoordinates
import Canon.Lemmas.EulerStructure.TubeDistinguished
import Canon.Lemmas.Manifold.TangentPullback

/-!
# Fields of a tube in the coordinates of the tube

A field at the points of a tube is read in the coordinates of the tube.  Carried by these
coordinates to the standard tube of the great circle, a distinguished field of a solid torus is
distinguished, so its degree on a meridian disc is `-1`.

## Main results

* `Knot.Tube.coords`: the coordinates of a field.
* `Knot.Tube.hasPoleDegree_coords_of_isDistinguishedField`: the degree of a distinguished field.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ComplexConjugate

noncomputable section

namespace Knot.Tube

open Manifold3.IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n)
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-! ### Carried to the standard tube -/

open Classical in
/-- The field with the coordinates of `u` carried to the standard tube of the great circle. -/
def toStandard (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : TangentSpace (𝓡 3) y :=
  if h : ∃ p, SphereTube.tube 0 0 p = y then
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (SphereTube.tube 0 0) h.choose (T.coords i u h.choose)
  else 0

/-- The vector of another tube with the coordinates of `u` depends on the point of that tube
alone. -/
theorem mfderiv_coords_congr {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {m : ℕ} {l : Link (𝓡 3) N m} (S : Tube l)
    (j : Fin m) {p q : ℝ × ℂ} (h : S j p = S j q) :
    @Eq (EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S j) p (T.coords i u p))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S j) q (T.coords i u q)) := by
  obtain ⟨t, w⟩ := q
  obtain ⟨t', w'⟩ := p
  obtain ⟨-, hw, k, hk⟩ := S.apply_eq_iff.1 h
  subst w'
  obtain rfl : t' = t + k * (2 * Real.pi) := by linarith
  rw [T.coords_add_int_mul, S.mfderiv_add_int_mul j t k w]

/-- The value at a point of the standard tube. -/
theorem toStandard_apply (p : ℝ × ℂ) :
    (T.toStandard i u (SphereTube.tube 0 0 p) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (SphereTube.tube 0 0) p (T.coords i u p) := by
  classical
  have h : ∃ q, SphereTube.tube 0 0 q = SphereTube.tube 0 0 p := ⟨p, rfl⟩
  exact (dif_pos (α := EuclideanSpace ℝ (Fin 3)) h).trans
    (T.mfderiv_coords_congr i (SphereTube.tube 0) 0 h.choose_spec)

/-- The disc field of the carried field is the field in the coordinates of the tube. -/
theorem discField_toStandard (ζ : ℂ) :
    SphereTube.discField (T.toStandard i u) ζ = T.coords i u (0, ζ) :=
  SphereTube.discField_eq (T.toStandard_apply i (0, ζ))

/-- The carried field vanishes exactly where the field does. -/
theorem toStandard_eq_zero_iff {q : ℝ × ℂ} :
    T.toStandard i u (SphereTube.tube 0 0 q) = 0 ↔ u (T i q) = 0 := by
  rw [← T.coords_eq_zero_iff i]
  have h1 := T.toStandard_apply i (u := u) q
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  exact ⟨fun h0 => ((SphereTube.tube 0).derivEquiv 0 q).map_eq_zero_iff.1 (h1.symm.trans h0),
    fun h0 => h1.trans (((SphereTube.tube 0).derivEquiv 0 q).map_eq_zero_iff.2 h0)⟩

/-- The carried field is continuous on the solid torus. -/
theorem continuousOn_toStandard [IsManifold (𝓡 3) ∞ M] {Z : Type*} [TopologicalSpace Z]
    {S : Set (Z × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {F : Z → ∀ x : M, TangentSpace (𝓡 3) x} {A : Set (Z × M)}
    (hF : ContinuousOn (fun a => (⟨a.2, F a.1 a.2⟩ : TangentBundle (𝓡 3) M)) A)
    (hS : ∀ a ∈ S, ∃ p, SphereTube.tube 0 0 p = a.2)
    (hSA : ∀ z p, (z, SphereTube.tube 0 0 p) ∈ S → (z, T i p) ∈ A) :
    ContinuousOn (fun a => (⟨a.2, T.toStandard i (F a.1) a.2⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) S := by
  set P : Z × ℝ × ℂ → Z × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun a => (a.1, SphereTube.tube 0 0 a.2)
  have hc : ContinuousOn (fun a : Z × ℝ × ℂ => T.coords i (F a.1) a.2) (P ⁻¹' S) :=
    T.continuousOn_coords i continuous_snd.continuousOn
      (hF.comp (continuous_fst.prodMk ((T.continuous i).comp continuous_snd)).continuousOn
        fun a ha => hSA a.1 a.2 ha)
  have hlift : ContinuousOn (fun a : Z × ℝ × ℂ => (⟨(P a).2, T.toStandard i (F a.1) (P a).2⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (P ⁻¹' S) := by
    have h := ((SphereTube.tube 0).continuous_tangent_apply 0
      (Z := (ℝ × ℂ) × ℝ × ℂ) continuous_fst continuous_snd).comp_continuousOn
        (continuous_snd.continuousOn.prodMk hc)
    exact h.congr fun a _ => Bundle.TotalSpace.ext rfl (heq_of_eq (T.toStandard_apply i a.2))
  intro a ha
  obtain ⟨p, hp⟩ := hS a ha
  obtain ⟨z, y⟩ := a
  dsimp only at hp
  subst hp
  have hle : 𝓝[S] (z, SphereTube.tube 0 0 p) ≤ Filter.map P (𝓝[P ⁻¹' S] (z, p)) := by
    have ho : IsOpenMap P := IsOpenMap.id.prodMap ((SphereTube.tube 0).isOpenMap 0)
    rw [nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull]
    exact inf_le_inf_right _ (ho.nhds_le (z, p))
  refine Tendsto.mono_left ?_ hle
  exact tendsto_map'_iff.2 (hlift (z, p) ha)

/-- The solid torus of a tube is preconnected. -/
theorem isPreconnected_solidTorus : IsPreconnected (solidTorus T i) :=
  (isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected).image _
    (T.continuous i).continuousOn

/-- The preimage of the interior of a solid torus is the open solid torus. -/
theorem mem_interior_solidTorus_iff {p : ℝ × ℂ} :
    T i p ∈ interior (solidTorus T i) ↔ ‖p.2‖ < 1 := by
  have hpre : T i ⁻¹' solidTorus T i = univ ×ˢ closedBall (0 : ℂ) 1 := by
    refine Subset.antisymm (fun q hq => ?_) (subset_preimage_image _ _)
    obtain ⟨q', hq', e⟩ := hq
    obtain ⟨-, hw, -⟩ := T.apply_eq_iff.1 e
    exact ⟨mem_univ _, hw ▸ hq'.2⟩
  rw [← mem_preimage, (T.isOpenMap i).preimage_interior_eq_interior_preimage (T.continuous i),
    hpre, interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero]
  simp

variable [IsManifold (𝓡 3) ∞ M]

/-- A relative field of the solid torus is carried to one. -/
theorem isRelativeOn_toStandard (h : IsRelativeOn {innerCollar T i} (solidTorus T i) u) :
    IsRelativeOn {innerCollar (SphereTube.tube 0) 0} (solidTorus (SphereTube.tube 0) 0)
      (T.toStandard i u) := by
  refine ⟨?_, fun y hy h0 => ?_, fun c hc p hp hcp => ?_⟩
  · have h1 := T.continuousOn_toStandard i (Z := Unit) (F := fun _ => u)
      (S := univ ×ˢ solidTorus (SphereTube.tube 0) 0) (A := univ ×ˢ solidTorus T i)
      (h.1.comp continuous_snd.continuousOn fun a ha => ha.2)
      (fun a ha => ha.2.imp fun _ h => h.2) fun z p hp => by
        obtain ⟨-, q, hq, e⟩ := hp
        change SphereTube.tube 0 0 q = SphereTube.tube 0 0 p at e
        obtain ⟨-, hw, -⟩ := (SphereTube.tube 0).apply_eq_iff.1 e
        exact ⟨trivial, p, ⟨mem_univ _, hw ▸ hq.2⟩, rfl⟩
    exact h1.comp (continuous_const.prodMk continuous_id (f := fun _ => ())).continuousOn
      fun y hy => ⟨trivial, hy⟩
  · obtain ⟨q, hq, rfl⟩ := hy
    exact h.2.1 _ ⟨q, hq, rfl⟩ ((T.toStandard_eq_zero_iff i).1 h0)
  · rw [mem_singleton_iff] at hc
    subst hc
    unfold innerCollar
    rw [SphereTube.collar_eq_polar]
    dsimp only
    have hmem : innerCollar T i p ∈ solidTorus T i := by
      refine ⟨Tube.polarMap 1 (-1 / 2) p, ⟨mem_univ _, ?_⟩,
        (congrFun (SphereTube.collar_eq_polar T i (-1)) p).symm⟩
      rw [Tube.polarMap, mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, hp]
      norm_num
    obtain ⟨w, hw, hneg⟩ := h.2.2 _ (mem_singleton _) p hp hmem
    refine ⟨w, ?_, hneg⟩
    rw [T.toStandard_apply i, Tube.mfderiv_comp_polarMap]
    congr 1
    refine T.coords_of_eq i ?_
    unfold innerCollar at hw
    rw [SphereTube.collar_eq_polar] at hw
    exact hw.trans (T.mfderiv_comp_polarMap i _ _ p w)

/-- Homologous fields of the solid torus are carried to homologous fields. -/
theorem homologousOn_toStandard (h : HomologousOn {innerCollar T i} (solidTorus T i) u v) :
    HomologousOn {innerCollar (SphereTube.tube 0) 0} (solidTorus (SphereTube.tube 0) 0)
      (T.toStandard i u) (T.toStandard i v) := by
  refine ⟨T.isRelativeOn_toStandard i h.1, T.isRelativeOn_toStandard i h.2.1, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨F, hF, hout, h01⟩ := h.2.2 (T i p) ⟨p, hp, rfl⟩
  set R := solidTorus (SphereTube.tube 0) 0
  have hR : connectedComponentIn R (SphereTube.tube 0 0 p) = R :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (((SphereTube.tube 0).isPreconnected_solidTorus 0).subset_connectedComponentIn
        ⟨p, hp, rfl⟩ subset_rfl)
  have hR' : connectedComponentIn (solidTorus T i) (T i p) = solidTorus T i :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      ((T.isPreconnected_solidTorus i).subset_connectedComponentIn ⟨p, hp, rfl⟩ subset_rfl)
  rw [hR'] at hF hout h01
  have hmap : ∀ q, SphereTube.tube 0 0 q ∈ R \ {SphereTube.tube 0 0 p} →
      T i q ∈ solidTorus T i \ {T i p} := by
    rintro q ⟨⟨q', hq', e⟩, hne⟩
    obtain ⟨-, hw, -⟩ := (SphereTube.tube 0).apply_eq_iff.1 e
    refine ⟨⟨q, ⟨mem_univ _, hw ▸ hq'.2⟩, rfl⟩, fun e' => hne ?_⟩
    obtain ⟨-, hw', k, hk⟩ := T.apply_eq_iff.1 (mem_singleton_iff.1 e')
    exact mem_singleton_iff.2 ((SphereTube.tube 0).apply_eq_iff.2 ⟨rfl, hw', k, hk⟩)
  refine ⟨fun t => T.toStandard i (F t), ?_, fun t ht => ⟨?_, fun c hc q hq hcq => ?_⟩,
    fun y hy => ?_⟩
  · rw [hR]
    exact T.continuousOn_toStandard i hF (fun a ha => ha.2.1.imp fun _ h => h.2)
      fun z q hq => ⟨hq.1, hmap q hq.2⟩
  · rw [hR]
    rintro _ ⟨⟨q, hq, rfl⟩, hne⟩ h0
    exact (hout t ht).1 _ (hmap q ⟨⟨q, hq, rfl⟩, hne⟩) ((T.toStandard_eq_zero_iff i).1 h0)
  · rw [hR] at hcq
    rw [mem_singleton_iff] at hc
    subst hc
    unfold innerCollar at hcq ⊢
    rw [SphereTube.collar_eq_polar] at hcq ⊢
    dsimp only at hcq ⊢
    have hmem : innerCollar T i q ∈ solidTorus T i \ {T i p} := by
      rw [innerCollar, SphereTube.collar_eq_polar]
      exact hmap _ hcq
    obtain ⟨w, hw, hneg⟩ := (hout t ht).2 _ (mem_singleton _) q hq hmem
    refine ⟨w, ?_, hneg⟩
    rw [T.toStandard_apply i, Tube.mfderiv_comp_polarMap]
    congr 1
    refine T.coords_of_eq i ?_
    unfold innerCollar at hw
    rw [SphereTube.collar_eq_polar] at hw
    exact hw.trans (T.mfderiv_comp_polarMap i _ _ q w)
  · rw [hR] at hy
    obtain ⟨q, -, rfl⟩ := hy.1
    obtain ⟨e0, e1⟩ := h01 _ (hmap q hy)
    refine ⟨?_, ?_⟩ <;> dsimp only <;> rw [T.toStandard_apply i, T.toStandard_apply i] <;> congr 1 <;>
      (simp only [coords, e0, e1]; rfl)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates are linear in the field. -/
theorem coords_add_smul {p : ℝ × ℂ} {a b : ℝ} {w : TangentSpace (𝓡 3) (T i p)} {z : ℝ × ℂ}
    (hw : w = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p z)
    (h : v (T i p) = a • u (T i p) + b • w) :
    T.coords i v p = a • T.coords i u p + b • z := by
  refine T.coords_of_eq i ?_
  rw [h, hw]
  conv_lhs => rw [← T.mfderiv_coords i (u := u) p]
  exact ((congrArg₂ (· + ·) ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p :
    (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_smul a _).symm
    ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p :
    (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_smul b _).symm).trans
    ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p :
    (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_add _ _).symm)

omit [IsManifold (𝓡 3) ∞ M] in
/-- An opposite on the solid torus is carried to an opposite. -/
theorem isOppositeOn_toStandard (h : IsOppositeOn {innerCollar T i} (solidTorus T i) u v) :
    IsOppositeOn {innerCollar (SphereTube.tube 0) 0} (solidTorus (SphereTube.tube 0) 0)
      (T.toStandard i u) (T.toStandard i v) := by
  let P : ∀ q : ℝ × ℂ, (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (SphereTube.tube 0 0) q
  refine ⟨fun c hc p hp => ?_, fun x hx hnot => ?_⟩
  · rw [mem_singleton_iff] at hc
    subst hc
    obtain ⟨hu, hv⟩ := h.1 _ (mem_singleton _) p hp
    unfold innerCollar at hu hv ⊢
    rw [SphereTube.collar_eq_polar] at hu hv ⊢
    dsimp only at hu hv ⊢
    rw [T.mfderiv_comp_polarMap] at hu hv
    have cu := T.coords_of_eq i hu
    have cv := T.coords_add_smul i rfl hv
    rw [T.toStandard_apply i, T.toStandard_apply i, Tube.mfderiv_comp_polarMap,
      Tube.mfderiv_comp_polarMap, cv, cu]
    refine ⟨rfl, ?_⟩
    show P _ (_ • _ + _ • _) = _ • P _ _ + _ • P _ _
    rw [map_add, map_smul, map_smul]
    rfl
  · obtain ⟨q, hq, rfl⟩ := hx
    have h1 := h.2 (T i q) ⟨q, hq, rfl⟩ fun c hc p hp e => by
      rw [mem_singleton_iff] at hc
      subst hc
      refine hnot _ (mem_singleton _) p hp ?_
      unfold innerCollar at e ⊢
      rw [SphereTube.collar_eq_polar] at e ⊢
      obtain ⟨-, hw, k, hk⟩ := T.apply_eq_iff.1 e
      exact (SphereTube.tube 0).apply_eq_iff.2 ⟨rfl, hw, k, hk⟩
    have h2 : T.coords i v q = -T.coords i u q := by
      rw [T.coords_eq_symm i q, T.coords_eq_symm i q, h1]
      exact map_neg _ _
    rw [T.toStandard_apply i, T.toStandard_apply i, h2]
    exact map_neg (P q) _

omit [IsManifold (𝓡 3) ∞ M] in
/-- A twist along the core run backwards is carried to one. -/
theorem exists_isTwistOn_toStandard {l : Link (𝓡 3) M 1} {V : Tube l} {c : ℝ}
    (hV : ∀ (t : ℝ) (w : ℂ), V 0 (t, w) = T i (-t, (c : ℂ) * conj w))
    (h : IsTwistOn (solidTorus T i) V u v) :
    ∃ (l' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (V' : Tube l'),
      (∀ (t : ℝ) (w : ℂ), V' 0 (t, w) = SphereTube.tube 0 0 (-t, (c : ℂ) * conj w)) ∧
      IsTwistOn (solidTorus (SphereTube.tube 0) 0) V' (T.toStandard i u) (T.toStandard i v) := by
  have hc : c ≠ 0 := fun e => by
    have := (V.injective (i := 0) (j := 0) (s := 0) (t := 0) (w := 0) (w' := 1)
      (by rw [hV, hV, e]; simp)).2.1
    simp at this
  refine ⟨_, ((SphereTube.tube 0).scale c hc).rev, fun t w => rfl, ?_, fun t w hw => ?_,
    fun x hx hnot => ?_⟩
  · intro x hx
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim j 0
    have h1 := h.1 (mem_iUnion.2 ⟨0, (t, w), ⟨mem_univ _, hw⟩, rfl⟩)
    rw [hV, T.mem_interior_solidTorus_iff] at h1
    exact ((SphereTube.tube 0).mem_interior_solidTorus_iff 0 (p := (-t, (c : ℂ) * conj w))).2 h1
  · have hd : ∀ z : ℝ × ℂ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w) z :
        EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i)
          (-t, (c : ℂ) * conj w) (-z.1, (c : ℂ) * conj z.2) := by
      intro z
      have e : V 0 = ((T.componentTube i).scale c hc).rev 0 := funext fun p => by
        rw [← Prod.mk.eta (p := p), hV]
        rfl
      rw [e]
      exact (SphereTube.mfderiv_rev _ 0 (t, w) z).trans (Tube.mfderiv_scale _ _ _ 0 _ _)
    obtain ⟨hu, hv⟩ := h.2.1 t w hw
    rw [hd, hV] at hu hv
    constructor
    · refine (T.toStandard_apply i (-t, (c : ℂ) * conj w)).trans ?_
      rw [T.coords_of_eq i hu]
      exact ((SphereTube.mfderiv_rev _ 0 (t, w) _).trans
        (Tube.mfderiv_scale _ _ _ 0 _ _)).symm
    · refine (T.toStandard_apply i (-t, (c : ℂ) * conj w)).trans ?_
      rw [T.coords_of_eq i hv]
      exact ((SphereTube.mfderiv_rev _ 0 (t, w) _).trans
        (Tube.mfderiv_scale _ _ _ 0 _ _)).symm
  · obtain ⟨q, hq, rfl⟩ := hx
    have h1 : v (T i q) = u (T i q) := by
      refine h.2.2 _ ⟨q, hq, rfl⟩ fun hm => hnot ?_
      obtain ⟨j, ⟨t, w⟩, htw, e⟩ := mem_iUnion.1 hm
      obtain rfl := Subsingleton.elim j 0
      rw [hV] at e
      obtain ⟨-, hw, k, hk⟩ := T.apply_eq_iff.1 e
      exact mem_iUnion.2 ⟨0, (t, w), htw,
        (SphereTube.tube 0).apply_eq_iff.2 ⟨rfl, hw, k, hk⟩⟩
    rw [T.toStandard_apply i, T.toStandard_apply i]
    simp only [coords, h1]

/-- **The degree of a distinguished field.**  In the coordinates of the tube a field which
represents the distinguished Euler structure has the degree `-1` on a meridian disc. -/
theorem hasPoleDegree_coords_of_isDistinguishedField {z : ∀ x : M, TangentSpace (𝓡 3) x}
    (h : IsDistinguishedField T i z) :
    PoleDegree.HasPoleDegree (fun ζ => T.coords i z (0, ζ)) (-1) := by
  obtain ⟨c, l, V, hV, ū, ⟨u', hu', hop⟩, uo, tw, huo, htw, hv⟩ := h
  obtain ⟨l', V', hV', htw'⟩ := T.exists_isTwistOn_toStandard i hV htw
  have key := SphereTube.hasPoleDegree_of_isDistinguishedField
    (z := T.toStandard i z) ⟨c, l', V', hV', _, ⟨_, T.homologousOn_toStandard i hu',
      T.isOppositeOn_toStandard i hop⟩, _, _, T.homologousOn_toStandard i huo, htw',
      T.homologousOn_toStandard i hv⟩
  rwa [show SphereTube.discField (T.toStandard i z) = fun ζ => T.coords i z (0, ζ) from
    funext (T.discField_toStandard i)] at key

end Knot.Tube
