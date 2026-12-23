/-
Two complexes that triangulate one manifold.
-/
import Canon.Lemmas.DefectTQFT.Bord.Gluing
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalProducts
import Canon.Lemmas.DefectTQFT.SmoothBord.SameComplex
import Canon.Lemmas.DefectTQFT.SmoothBord.Triangulation

/-!
# Two triangulations of one manifold

Two labelled complexes with signs that triangulate one stratified manifold are homeomorphic by a map
that keeps labels and orientations.  For two bordisms of complexes that triangulate one decorated
bordism, with the same triangulations of the ends, it is the identity of the ends.

## Main results

* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation.isTopIso`
* `DefectTQFT.Prebordism.IsTriangulation.isTopIso`
-/

open Set Filter Topology SignedModel OrientedStratified

universe u v

namespace DefectTQFT.StratifiedComplex.IsLabelledTriangulation

open Stratification

variable {n c d : ℕ} {L : Fin (n + 1) → Type v} {X : Type u} [TopologicalSpace X]
  {C : ∀ j, Set (Fin j → ℝ)} {K K' : StratifiedComplex L c} {S : Stratification C d X}
  {k : X → Σ i, L i} {h : K.Space ≃ₜ X} {h' : K'.Space ≃ₜ X}

/-- **Two complexes that triangulate one manifold** are homeomorphic by a map that keeps labels and
orientations. -/
theorem isTopIso (hh : K.IsLabelledTriangulation S k h)
    (hh' : K'.IsLabelledTriangulation S k h')
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j)
    (hi : ∀ x, K.IsTop (K.support x.1) → ∀ j (hx : h x ∈ S.stratum j),
      ⟨h x, hx⟩ ∈ interiorPoints (S.strataAtlas j)) : IsTopIso (h.trans h'.symm) where
  labelAt_eq x := (hh'.labelAt_eq _).trans ((congrArg (some ∘ k) (h'.apply_symm_apply (h x))).trans
    (hh.labelAt_eq x).symm)
  orientation {m s t} hs ht hT hT' x hxs hxt := by
    obtain ⟨hp, -⟩ := hh.hasTopCoordinates hs hT hxs
    have hf := hh.isPart hk m
    have hf' := hh'.isPart hk m
    let z : S.stratum m := ⟨h x, hp⟩
    have hz : h.symm z = x := h.symm_apply_apply x
    obtain ⟨e, he, hze⟩ := (S.strataAtlas m).exists_mem_source z
    have hei := (mem_interiorPoints_iff keepsInterior_smoothGroupoid he hze).1
      (hi x (hxs ▸ hT) m hp)
    have hev : ∀ᶠ y : S.stratum m in 𝓝 z, K.support (h.symm y).1 = s := by
      have := hf.eventually_support_eq (z := z) (by rw [hz, hxs]; exact hT)
      rwa [hz, hxs] at this
    have hev' : ∀ᶠ y : S.stratum m in 𝓝 z, K'.support (h'.symm y).1 = t := by
      have := hf'.eventually_support_eq (z := z) (hxt.symm ▸ hT')
      rwa [show K'.support (h'.symm z).1 = t from hxt] at this
    obtain ⟨U, q, hU, hzU, hqc, hqi, hq⟩ := hf.exists_injOn_simplexCoords hze hei hs hev
    obtain ⟨U', q', hU', hzU', hqc', hqi', hq'⟩ := hf'.exists_injOn_simplexCoords hze hei ht hev'
    have hd := (hh.isOriented he).hasLocalDegree hs hT hze hei (by rw [hz, hxs]) hq
    have hd' := (hh'.isOriented he).hasLocalDegree ht hT' hze hei hxt hq'
    obtain ⟨Λ, hΛs, hΛ⟩ := exists_openPartialHomeomorph hU hqc hqi
    have hzΛ : ((e z).2 : Fin m → ℝ) ∈ Λ.source := hΛs ▸ hzU
    have hxq : simplexCoords hs x.1 = Λ (e z).2 := by
      rw [hΛ, ← hq.self_of_nhds, hz]
    have hinv : HasLocalDegree (K.orient s * (e z).1) Λ.symm (simplexCoords hs x.1) := by
      rw [hxq]
      exact (hΛ ▸ hd).of_leftInverse (Λ.left_inv hzΛ)
        (by filter_upwards [Λ.open_target.mem_nhds (Λ.map_source hzΛ)] with w hw using
          Λ.continuousAt_symm hw)
        (by filter_upwards [Λ.open_target.mem_nhds (Λ.map_source hzΛ)] with w hw using
          Λ.right_inv hw)
    refine ⟨q' ∘ Λ.symm, ?_, ?_⟩
    · have h1 := hinv.comp (g' := q') (τ := K'.orient t * (e z).1) (by
        rwa [hxq, Λ.left_inv hzΛ])
      rwa [mul_mul_mul_comm, Int.units_mul_self, mul_one] at h1
    · have hez : ∀ᶠ y : S.stratum m in 𝓝 z, ((e y).2 : Fin m → ℝ) ∈ Λ.source :=
        ((continuous_subtype_val.comp continuous_snd).continuousAt.comp
          (e.continuousAt hze)).eventually (Λ.open_source.mem_nhds hzΛ)
      have h1 : ∀ᶠ y : S.stratum m in 𝓝 z, simplexCoords ht (h'.symm y).1 =
          (q' ∘ Λ.symm) (simplexCoords hs (h.symm y).1) := by
        filter_upwards [hq, hq', hez] with y h1 h2 h3
        rw [h1, h2, Function.comp_apply, ← hΛ, Λ.left_inv h3]
      have h2 := eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ z fun y =>
        simplexCoords ht (h'.symm y).1 = (q' ∘ Λ.symm) (simplexCoords hs (h.symm y).1)).1 h1)
      filter_upwards [h.continuous.continuousAt.eventually h2] with y hy hys
      rw [h.symm_apply_apply] at hy
      refine hy ?_
      obtain ⟨j, hj, hyj⟩ := hk (h y)
      obtain ⟨j', hj', hxj'⟩ := hk (h x)
      have h3 : k (h y) = k (h x) := Option.some_inj.1 ((hh.labelAt_eq y).symm.trans
        ((congrArg K.label (hys.trans hxs.symm)).trans (hh.labelAt_eq x)))
      rw [h3, ← hj'] at hj
      obtain rfl : m = j' := S.stratum_unique hp hxj'
      rwa [show m = j by omega]

end DefectTQFT.StratifiedComplex.IsLabelledTriangulation

namespace DefectTQFT

open StratifiedComplex

/-- The support of a marked point is the image of its support. -/
theorem StratifiedComplex.support_eq_image {n c c' : ℕ} {L : Fin (n + 1) → Type v}
    {P : StratifiedComplex L c} {Q : StratifiedComplex L c'} {f : ℕ → ℕ} (hf : InjOn f P.vertices)
    {x : Q.Space} {y : P.Space} (h : x.1 = markPoint f P.vertexFinset y.1) :
    Q.support x.1 = (P.support y.1).image f := by
  have hmem : ∀ {u}, u ∈ P.support y.1 → u ∈ P.vertexFinset := fun hu => (Finset.mem_filter.1 hu).1
  ext v
  rw [← ne_zero_iff_mem_support, h]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (by_contra fun hn => hv (markPoint_eq_zero hn y.1))
    rw [markPoint_apply hf hu] at hv
    exact Finset.mem_image_of_mem f ((ne_zero_iff_mem_support y u).1 hv)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [markPoint_apply hf (hmem hu)]
    exact (ne_zero_iff_mem_support y u).2 hu

/-- Simplices of an end are not top. -/
theorem StratifiedComplex.not_isTop_of_label {n : ℕ} {L : Fin (n + 1) → Type v}
    {P : StratifiedComplex L 1} {Q : StratifiedComplex L 0} {f : ℕ → ℕ} (hf : InjOn f P.vertices)
    {s : Finset ℕ} (hs : s ∈ P.faces) (h : Q.label (s.image f) = P.label s) :
    ¬Q.IsTop (s.image f) := by
  rintro ⟨x, hx, hc⟩
  rw [h] at hx
  have h1 := P.card_le hx
  rw [Finset.card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem hs hv)] at hc
  omega

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F}

/-- The points inside top simplices are interior points of the bordism. -/
theorem Prebordism.IsTriangulation.mem_interior {W : Prebordism M N} (hW : W.HasEnds)
    {B : DecoratedBord X Y} {a : M.complex.Space ≃ₜ X.carrier} {b : N.complex.Space ≃ₜ Y.carrier}
    {h : W.complex.Space ≃ₜ B.carrier} (hh : W.IsTriangulation B.toLabelledBord a b h)
    {x : W.complex.Space} (hx : W.complex.IsTop (W.complex.support x.1)) :
    h x ∈ B.strat.interior := by
  by_contra hn
  rcases B.boundary_eq.subset hn with ⟨y, hy⟩ | ⟨y, hy⟩
  · have h1 := hh.symm_in (a.symm y)
    rw [a.apply_symm_apply, show B.inCollar.toFun (y, halfLineZero) = h x from hy,
      h.symm_apply_apply] at h1
    rw [support_eq_image hW.injOn_in h1] at hx
    exact not_isTop_of_label hW.injOn_in (a.symm y).2.2.2.1
      (hW.label_in _ (a.symm y).2.2.2.1) hx
  · have h1 := hh.symm_out (b.symm y)
    rw [b.apply_symm_apply, show B.outCollar.toFun (y, halfLineZero) = h x from hy,
      h.symm_apply_apply] at h1
    rw [support_eq_image hW.injOn_out h1] at hx
    exact not_isTop_of_label hW.injOn_out (b.symm y).2.2.2.1
      (hW.label_out _ (b.symm y).2.2.2.1) hx

variable {W W' : Prebordism M N} {B : DecoratedBord X Y} {a : M.complex.Space ≃ₜ X.carrier}
  {b : N.complex.Space ≃ₜ Y.carrier} {h : W.complex.Space ≃ₜ B.carrier}
  {h' : W'.complex.Space ≃ₜ B.carrier}

/-- **Two bordisms of complexes that triangulate one decorated bordism** are homeomorphic with
labels and orientations. -/
theorem Prebordism.IsTriangulation.isTopIso (hW : W.HasEnds)
    (hh : W.IsTriangulation B.toLabelledBord a b h)
    (hh' : W'.IsTriangulation B.toLabelledBord a b h') : IsTopIso (h.trans h'.symm) :=
  hh.toIsLabelledTriangulation.isTopIso hh'.toIsLabelledTriangulation
    (fun x => ⟨_, rfl, B.mem_stratum x⟩) fun _ hx j hj =>
      (B.neat j ⟨_, hj⟩).2 (hh.mem_interior hW hx)

/-- On the incoming end the homeomorphism is the identity. -/
theorem Prebordism.IsTriangulation.apply_in (hh : W.IsTriangulation B.toLabelledBord a b h)
    (hh' : W'.IsTriangulation B.toLabelledBord a b h') {x : W.complex.Space} {y : M.complex.Space}
    (hx : x.1 = markPoint W.inMap M.complex.vertexFinset y.1) :
    (h'.symm (h x)).1 = markPoint W'.inMap M.complex.vertexFinset y.1 := by
  rw [← hh'.symm_in, h.symm_apply_eq.1 (Subtype.ext ((hh.symm_in y).trans hx.symm))]

/-- On the outgoing end the homeomorphism is the identity. -/
theorem Prebordism.IsTriangulation.apply_out (hh : W.IsTriangulation B.toLabelledBord a b h)
    (hh' : W'.IsTriangulation B.toLabelledBord a b h') {x : W.complex.Space} {y : N.complex.Space}
    (hx : x.1 = markPoint W.outMap N.complex.vertexFinset y.1) :
    (h'.symm (h x)).1 = markPoint W'.outMap N.complex.vertexFinset y.1 := by
  rw [← hh'.symm_out, h.symm_apply_eq.1 (Subtype.ext ((hh.symm_out y).trans hx.symm))]

end DefectTQFT
