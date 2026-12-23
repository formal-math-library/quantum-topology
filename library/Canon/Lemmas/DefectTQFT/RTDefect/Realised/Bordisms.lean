/-
Defect cobordisms from triangulated manifolds.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Boundary
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.EndOrientation
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Facets
import Canon.Lemmas.FurtherTheory.RTDefect.Retriangulated
import Canon.Lemmas.Manifold.SumCollar

/-!
# Defect cobordisms from triangulated manifolds

A smooth compact manifold with collars of two defect surfaces that is triangulated by a decorated
bordism, on the ends as the surfaces are, is a defect cobordism.

## Main results

* `DefectTQFT.RTDefect.exists_isRealisation_bordism`: the orientation.
* `DefectTQFT.RTDefect.exists_defectCobordism`.
-/

open Set Module DefectTQFT DefectTQFT.StratifiedComplex Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.RTDefect (realise realise_eq surfaceSpace)
open FurtherTheory.RTDefect

universe u

namespace DefectTQFT.RTDefect

/-- **The orientation of a triangulated bordism.**  A smooth manifold triangulated by a decorated
bordism has an orientation with the signs of the bordism. -/
theorem exists_isRealisation_bordism {D : DefectData.{u} 3} {M N : DefectObj D}
    (W : DefectBordism M N) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) 1 X] {T : TriangulationB X}
    {v : Fin T.numVertices → ℕ} (hT : TriangulationB.IsOfClass (𝓡∂ 3) 1 T) (hv : StrictMono v)
    (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ W.complex.faces)
    (hr : ∀ t ∈ W.complex.faces, (t : Set ℕ) ⊆ Set.range v) (θ : W.complex.Space ≃ₜ X)
    (hθ : ∀ x (z : T.complex.stdRealization), (∀ i, z.1 i = x.1 (v i)) →
      T.toHomeomorph z = θ x) :
    ∃ o : Manifold.Orientation (𝓡∂ 3) X, IsRealisation W.complex T v o 3 := by
  refine exists_orientation_isRealisation (P := W.complex) (d := 2) rfl (by simp) hT hv hf hr
    fun t => ?_
  have htW := (hf _).1 t.2.1
  refine (W.hasTwoCofaces_or_mem_ends (by norm_num) htW (by
    rw [Finset.card_image_of_injective _ hv.injective, t.2.2])).imp_right fun he => ?_
  rintro _ ⟨q, rfl⟩
  let w : ℕ → ℝ := fun p => ∑ k with v (t.vertex k) = p, q k
  have hw : ∀ i, stdSimplex.map t.vertex q i = w (v i) := fun i => by
    simp [w, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hv.injective.eq_iff]
  have hmem : ∀ k, v (t.vertex k) ∈ t.1.image v := fun k =>
    Finset.mem_image_of_mem v (Finset.orderEmbOfFin_mem _ _ k)
  have h0 : ∀ p ∉ t.1.image v, w p = 0 := fun p hp =>
    Finset.sum_eq_zero fun k hk => absurd ((Finset.mem_filter.1 hk).2 ▸ hmem k) hp
  let x : W.complex.Space := ⟨w, mem_points_of_mem_faces htW
    (fun p => Finset.sum_nonneg fun k _ => q.2.1 k) h0
    ((Finset.sum_fiberwise_of_maps_to (fun k _ => hmem k) q).trans q.2.2)⟩
  rw [← TopManifold.boundary_eq_modelBoundary, show t.toSingular q = θ x from hθ x _ hw,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding θ.isOpenEmbedding, W.boundary_eq_ends]
  exact he x fun p hp => by_contra fun hp' => (ne_zero_iff_mem_support x p).2 hp (h0 p hp')

/-- **Defect cobordisms from triangulated manifolds.**  Let a compact smooth manifold `X`, with a
collar `c` of two defect surfaces, be triangulated by a decorated bordism `W` between them, on the
ends as the surfaces are.  Then `W` is the decorated bordism of a defect cobordism. -/
theorem exists_defectCobordism {D : DefectData.{u} 3} {S K : DefectSurface D}
    (W : DefectBordism S.shape K.shape) {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {c : EuclideanHalfSpace 1 × (S.surface.carrier ⊕ K.surface.carrier) → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hci : Function.Injective c)
    {T : TriangulationB X} {v : Fin T.numVertices → ℕ} (hT : TriangulationB.IsOfClass (𝓡∂ 3) 1 T)
    (hv : StrictMono v) (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ W.complex.faces)
    (hr : ∀ t ∈ W.complex.faces, (t : Set ℕ) ⊆ Set.range v) (θ : W.complex.Space ≃ₜ X)
    (hθ : ∀ x (z : T.complex.stdRealization), (∀ i, z.1 i = x.1 (v i)) → T.toHomeomorph z = θ x)
    (hin : ∀ (x : S.shape.complex.Space) (q : W.complex.Space),
      q.1 = markPoint W.inMap S.shape.complex.vertexFinset x.1 →
        θ q = c (halfLineMk 0, .inl (surfaceSpace S x)))
    (hout : ∀ (x : K.shape.complex.Space) (q : W.complex.Space),
      q.1 = markPoint W.outMap K.shape.complex.vertexFinset x.1 →
        θ q = c (halfLineMk 0, .inr (surfaceSpace K x))) :
    ∃ M : DefectCobordism S K, M.shape = W := by
  obtain ⟨o, h⟩ := exists_isRealisation_bordism W hT hv hf hr θ hθ
  have hθ' : ∀ x, realise h x = θ x := fun x =>
    (realise_eq h x ⟨_, FieldTheoryResults.RTDefect.mem_stdRealization_of_realisation h x⟩ fun _ => rfl).trans
      (hθ x _ fun _ => rfl)
  let i₁ : EuclideanHalfSpace 1 × S.surface.carrier → X := fun p => c (p.1, .inl p.2)
  let i₂ : EuclideanHalfSpace 1 × K.surface.carrier → X := fun p => c (p.1, .inr p.2)
  have hdist := (Diffeomorph.prodSumDistrib (𝓡 2) (𝓡∂ 1) S.surface.carrier K.surface.carrier
    (EuclideanHalfSpace 1) ∞).symm.isLocalDiffeomorph
  have h₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ i₁ := fun p =>
    (isLocalDiffeomorphAt_inl p).comp _ _ ((hdist _).comp _ _ (hc _))
  have h₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ i₂ := fun p =>
    (isLocalDiffeomorphAt_inr p).comp _ _ ((hdist _).comp _ _ (hc _))
  obtain ⟨o₁, ho₁⟩ := BordismB.exists_orientation_preserves o h₁
  obtain ⟨o₂, ho₂⟩ := BordismB.exists_orientation_preserves (-o) h₂
  have hzero : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t ht =>
    Subtype.ext (PiLp.ext fun i => by rw [Subsingleton.elim i 0]; simp [halfLineMk, ht])
  have hb : (𝓡∂ 3).boundary X = i₁ '' {p | p.1.1 0 = 0} ∪ i₂ '' {p | p.1.1 0 = 0} := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    ext p
    obtain ⟨q, rfl⟩ := θ.surjective p
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding θ.isOpenEmbedding, W.boundary_eq_ends,
      W.mem_ends_iff]
    refine or_congr ⟨fun ⟨y, hy⟩ => ⟨(halfLineMk 0, surfaceSpace S y), by simp [halfLineMk],
        (hin y q hy).symm⟩, ?_⟩ ⟨fun ⟨y, hy⟩ => ⟨(halfLineMk 0, surfaceSpace K y),
          by simp [halfLineMk], (hout y q hy).symm⟩, ?_⟩
    · rintro ⟨⟨t, x⟩, ht, hx⟩
      obtain rfl := hzero t ht
      obtain ⟨y, rfl⟩ := (surfaceSpace S).surjective x
      obtain ⟨q', hq'⟩ := (marks_in W.hasEnds).exists_point y
      exact ⟨y, θ.injective ((hin y q' hq').trans hx) ▸ hq'⟩
    · rintro ⟨⟨t, x⟩, ht, hx⟩
      obtain rfl := hzero t ht
      obtain ⟨y, rfl⟩ := (surfaceSpace K).surjective x
      obtain ⟨q', hq'⟩ := (marks_out W.hasEnds).exists_point y
      exact ⟨y, θ.injective ((hout y q' hq').trans hx) ▸ hq'⟩
  have hi₁ : Function.Injective i₁ := fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hci hpq)
    exact Prod.ext h1 (Sum.inl_injective h2)
  have hi₂ : Function.Injective i₂ := fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hci hpq)
    exact Prod.ext h1 (Sum.inr_injective h2)
  have hi : ∀ p q, i₁ p ≠ i₂ q := fun p q hpq => Sum.inl_ne_inr (Prod.mk.inj (hci hpq)).2
  let B : BordismB { S.surface with orientation := o₁ } { K.surface with orientation := o₂ } :=
    { carrier := X
      orientation := o
      inCollar := i₁
      outCollar := i₂
      isLocalDiffeomorph_inCollar := h₁
      injective_inCollar := hi₁
      preserves_inCollar := ho₁
      isLocalDiffeomorph_outCollar := h₂
      injective_outCollar := hi₂
      reverses_outCollar := ho₂
      disjoint_range := Set.disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => hi p q (hp.trans hq.symm)
      boundary_eq := hb }
  have hp := h.underlying rfl
  obtain ⟨y, y', hy, hy', hbd⟩ :=
    B.exists_isFundamentalCycle_ends (hp.isFundamentalCycle hv (by simp))
  have htop : ∀ {M : DefectObj D} {s : Finset ℕ}, s ∈ M.complex.underlying.faces → s.card = 3 →
      (M.plain (by norm_num)).complex.IsTop s := fun {M s} hs hc => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
    exact ⟨x, hx, by rw [hc, x.2.2, Fin.val_last]⟩
  have hpt : ∀ {c : ℕ} {P : StratifiedComplex D.Label c} (x : P.underlying.Space),
      x.1 ∈ P.points := fun {c P} x =>
    FurtherTheory.PointDefects.points_eq_of_faces (faces_underlying P) ▸ x.2
  have hvf : ∀ {c : ℕ} (P : StratifiedComplex D.Label c), P.underlying.vertexFinset =
      P.vertexFinset := fun P =>
    FurtherTheory.PointDefects.vertexFinset_eq_of_faces (faces_underlying P)
  have e₁ : S.surface.orientation = o₁ := by
    refine orientation_eq_of_end (e := -1) (marks_in (W.plain (by norm_num)).hasEnds)
      (fun s hs hc => ((W.plain (by norm_num)).exists_isCoface_in (htop hs hc)).imp fun a ha =>
        ⟨ha.1, ha.2.trans (by simp; rfl)⟩) hp hv (j := B.inEnd) ?_ (j' := B.outEnd) ?_ hy
      (y' := y') (hbd.trans (by simp; abel)) (S.isRealisation.underlying rfl) fun x q hq => ?_
    · exact fun x y h => (Prod.mk.inj (hi₁ h)).2
    · exact fun x y => hi _ _
    · refine (realise_underlying h rfl q ⟨q.1, hpt q⟩ rfl).trans ?_
      exact ((hθ' _).trans (hin ⟨x.1, hpt x⟩ ⟨q.1, hpt q⟩ (hvf S.shape.complex ▸ hq))).trans
        (congrArg B.inEnd (realise_underlying S.isRealisation rfl x ⟨x.1, hpt x⟩ rfl).symm)
  have e₂ : K.surface.orientation = o₂ := by
    refine orientation_eq_of_end (e := 1) (marks_out (W.plain (by norm_num)).hasEnds)
      (fun s hs hc => ((W.plain (by norm_num)).exists_isCoface_out (htop hs hc)).imp fun a ha =>
        ⟨ha.1, ha.2.trans (by simp; rfl)⟩) hp hv (j := B.outEnd) ?_ (j' := B.inEnd) ?_ hy'
      (y' := -y) (hbd.trans (by simp; abel)) (K.isRealisation.underlying rfl) fun x q hq => ?_
    · exact fun x y h => (Prod.mk.inj (hi₂ h)).2
    · exact fun x y h => hi _ _ h.symm
    · refine (realise_underlying h rfl q ⟨q.1, hpt q⟩ rfl).trans ?_
      exact ((hθ' _).trans (hout ⟨x.1, hpt x⟩ ⟨q.1, hpt q⟩ (hvf K.shape.complex ▸ hq))).trans
        (congrArg B.outEnd (realise_underlying K.isRealisation rfl x ⟨x.1, hpt x⟩ rfl).symm)
  subst e₁
  subst e₂
  exact ⟨{
    toBordismB := B
    weight := 0
    shape := W
    triangulation := T
    vertex := v
    isRealisation := h
    in_compat := toHomeomorph_eq_of_realise S.isRealisation h (marks_in W.hasEnds)
      fun x q hq => (hθ' q).trans (hin x q hq)
    out_compat := toHomeomorph_eq_of_realise K.isRealisation h (marks_out W.hasEnds)
      fun x q hq => (hθ' q).trans (hout x q hq) }, rfl⟩

end DefectTQFT.RTDefect
