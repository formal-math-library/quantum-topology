/-
The orientations of the ends of a triangulated bordism.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Renaming
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.FurtherTheory.PointDefects.EndSign
import Canon.Lemmas.FurtherTheory.PointDefects.StartSign
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedPieces
import Canon.Lemmas.FurtherTheory.RTDefect.Retriangulated
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation

/-!
# The orientations of the ends

A triangulation of an oriented bordism orients its ends: the sign of a triangle of an end is, up to
a sign for the end, that of the tetrahedron over it.

## Main results

* `BordismB.exists_orientation_preserves`: the orientation of an end with a collar.
* `DefectTQFT.DefectBordism.exists_isCoface_in`, `DefectTQFT.DefectBordism.exists_isCoface_out`: the
  tetrahedron over a triangle of an end.
* `DefectTQFT.RTDefect.orientation_eq_of_end`: the signs of the triangles of an end are those of its
  orientation.
-/

open Set Module DefectTQFT DefectTQFT.StratifiedComplex Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.RTDefect (realise)
open FurtherTheory.RTDefect FurtherTheory.SurfaceDual

universe u

/-- An orientation of a collar is the product of the half line with one of the end. -/
theorem BordismB.exists_orientation_preserves {m : ℕ} {F X : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) F] [IsManifold (𝓡 m) ∞ F] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (o : Manifold.Orientation (𝓡∂ (m + 1)) X) {c : EuclideanHalfSpace 1 × F → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) :
    ∃ oF : Manifold.Orientation (𝓡 m) F, (BordismB.halfLine.prod oF).Preserves o c := by
  have hbij : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c p) := fun p =>
    ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨oF, hF⟩ := Manifold.Orientation.exists_eq_prod_right BordismB.halfLine (halfLineMk 0)
    (o.comap c (hc.contMDiff.of_le (by simp)) hbij)
  refine ⟨oF, fun ⟨t, x⟩ => ?_⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (isPreconnected_range (f := fun q : EuclideanHalfSpace 1 => (q, x))
      (Continuous.prodMk_left x)) (fun p _ => hc p) ⟨halfLineMk 0, rfl⟩ ?_ ⟨t, rfl⟩
  obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap o c _ hbij (halfLineMk 0, x)
  exact ⟨A, hA, by rw [← hF x]; exact hAo⟩

namespace DefectTQFT.DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- A simplex of top dimension of the incoming end has one coface, on its inner side. -/
theorem exists_isCoface_in (W : DefectBordism M N) {s : Finset ℕ} (hs : M.complex.IsTop s) :
    ∃ a, (∀ b, W.complex.IsCoface (s.image W.inMap) b ↔ b = a) ∧
      W.complex.cofaceSign (s.image W.inMap) a =
        M.complex.orient s * relabelSign W.inMap s := by
  obtain ⟨x, hx, hxc⟩ := id hs
  obtain ⟨a, ha⟩ := (Prebordism.isDecorated_toPrebordism W).hasFacets.exists_one _
    (.inl ⟨s, hs.mem_faces, rfl⟩) x ((W.label_in s hs.mem_faces).trans hx) (by
      show (s.image W.inMap).card = _
      rw [Finset.card_image_of_injOn
        (W.injOn_in.mono fun v hv => mem_vertices_of_mem hs.mem_faces hv)]
      omega)
  exact ⟨a, ha, FurtherTheory.cofaceSign_inMap W hs ((ha a).2 rfl)⟩

/-- A simplex of top dimension of the outgoing end has one coface, on its inner side. -/
theorem exists_isCoface_out (W : DefectBordism M N) {s : Finset ℕ} (hs : N.complex.IsTop s) :
    ∃ a, (∀ b, W.complex.IsCoface (s.image W.outMap) b ↔ b = a) ∧
      W.complex.cofaceSign (s.image W.outMap) a =
        -(N.complex.orient s * relabelSign W.outMap s) := by
  obtain ⟨x, hx, hxc⟩ := id hs
  obtain ⟨a, ha⟩ := (Prebordism.isDecorated_toPrebordism W).hasFacets.exists_one _
    (.inr ⟨s, hs.mem_faces, rfl⟩) x ((W.label_out s hs.mem_faces).trans hx) (by
      show (s.image W.outMap).card = _
      rw [Finset.card_image_of_injOn
        (W.injOn_out.mono fun v hv => mem_vertices_of_mem hs.mem_faces hv)]
      omega)
  exact ⟨a, ha, FurtherTheory.cofaceSign_outMap W hs ((ha a).2 rfl)⟩

end DefectTQFT.DefectBordism

namespace DefectTQFT.RTDefect

/-- **The orientation of an end.**  Let a plain complex `K` triangulate an oriented manifold `X`,
and let `j` be the inclusion of an oriented closed surface `S`, one of the two parts of the boundary
of `X`, with the sign `e`.  If a complex `P` triangulates `S`, lies in `K` along `m` and has there
the sign `e` as a boundary, then the signs of its triangles are those of the orientation of `S`. -/
theorem orientation_eq_of_end {K : StratifiedComplex (bulkLabels.{u} 3) 0}
    {P : StratifiedComplex (bulkLabels.{u} 3) 1} {m : ℕ → ℕ} (hm : Marks P K m) {e : ℤˣ}
    (hco : ∀ s ∈ P.faces, s.card = 3 → ∃ a, (∀ b, K.IsCoface (s.image m) b ↔ b = a) ∧
      K.cofaceSign (s.image m) a = -e * (P.orient s * relabelSign m s))
    {S S' : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) 1 X] {T : TriangulationB X}
    {v : Fin T.numVertices → ℕ} {o : Manifold.Orientation (𝓡∂ 3) X}
    (h : IsRealisation K T v o 3) (hv : StrictMono v) {j : C(S.carrier, X)}
    (hj : Function.Injective j) {j' : C(S'.carrier, X)} (hdisj : ∀ a b, j a ≠ j' b)
    {y : AlgebraicTopology.singularChain S.carrier 2} (hy : IsFundamentalCycle S.orientation y)
    {y' : AlgebraicTopology.singularChain S'.carrier 2}
    (hbd : AlgebraicTopology.singularChainBoundary X 3
        (T.signedChain fun s : T.Simplex 3 => K.orient (s.1.image v)) =
      (e : ℤ) • AlgebraicTopology.singularChainPush 2 j y +
        AlgebraicTopology.singularChainPush 2 j' y')
    {T₁ : TriangulationB S.carrier} {v₁ : Fin T₁.numVertices → ℕ}
    {o₁ : Manifold.Orientation (𝓡 2) S.carrier} (h₁ : IsRealisation P T₁ v₁ o₁ 2)
    (hι : ∀ (x : P.Space) (q : K.Space), q.1 = markPoint m P.vertexFinset x.1 →
      realise h q = j (realise h₁ x)) : o₁ = S.orientation := by
  obtain ⟨U, w, h₂, hw, hx⟩ := exists_isRealisation_map h₁ rfl hm.injOn
  obtain ⟨σ, hσ⟩ := h₂.1.exists_signedChain_isFundamentalCycle S.orientation
    (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1)
  have hσ' : σ = fun r : U.Simplex 2 => (P.map m).orient (r.1.image w) := by
    obtain ⟨i, hi⟩ := exists_iso_map P hm.injOn
    funext r
    obtain ⟨s, hs, hsr⟩ := (mem_faces_map hm.injOn).1 ((h₂.2.2.1 r.1).1 r.2.1)
    have hsK := hm.image_mem s hs
    have hrc : (r.1.image w).card = 3 := by
      rw [Finset.card_image_of_injective _ hw.injective, r.2.2]
    have hsc : s.card = 3 := by
      rw [← hrc, ← hsr, Finset.card_image_of_injOn
        (hm.injOn.mono fun u hu => mem_vertices_of_mem hs hu)]
    obtain ⟨t₀, -, ht₀⟩ := Finset.subset_image_iff.1 (show s.image m ⊆ Finset.univ.image v from
      fun p hp => by simpa using h.2.2.2.1 _ hsK hp)
    let t : T.Simplex 2 := ⟨t₀, (h.2.2.1 _).2 (ht₀ ▸ hsK), by
      rw [← Finset.card_image_of_injective _ hv.injective, ht₀, hsr, hrc]⟩
    have hvw : ∀ k, v (t.vertex k) = w (r.vertex k) := congrFun
      ((Finset.orderEmbOfFin_unique hrc (f := v ∘ t.vertex) (fun k => by
        rw [← hsr, ← ht₀]
        exact Finset.mem_image_of_mem v (Finset.orderEmbOfFin_mem _ _ k))
          (hv.comp t.vertex.strictMono)).trans
      (Finset.orderEmbOfFin_unique hrc (f := w ∘ r.vertex) (fun k =>
        Finset.mem_image_of_mem w (Finset.orderEmbOfFin_mem _ _ k))
          (hw.comp r.vertex.strictMono)).symm)
    have ht : ∀ q, t.toSingular q = j (r.toSingular q) := fun q =>
      toHomeomorph_eq_of_realise h₂ h (m := id) ⟨Set.injOn_id _, fun s' hs' => by
        obtain ⟨s'', hs'', rfl⟩ := (mem_faces_map hm.injOn).1 hs'
        rw [Finset.image_id]
        exact hm.image_mem s'' hs''⟩ (fun x q hq => by
          obtain ⟨x, rfl⟩ := i.toHomeomorph.surjective x
          rw [hx x _ (hi x)]
          exact hι x q (hq.trans ((FurtherTheory.markPoint_id_point _).trans (hi x)))) _ _
        fun a b hab => by
          show stdSimplex.map t.vertex q b = stdSimplex.map r.vertex q a
          simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
          refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
          rw [← hv.injective.eq_iff, hvw, hab, id, hw.injective.eq_iff]
    obtain ⟨a, ha, has⟩ := hco s hs hsc
    have h1 := faceCoefficient_end ⟨U, h₂.1, σ, hσ⟩ hj hdisj hy e hbd r t ht
    have h2 := faceCoefficient_eq hv h.2.2.1 h.2.2.2.1 (t := t) (a := a) (by
      rw [show t.1.image v = s.image m from ht₀]; exact ha)
    rw [show t.1.image v = s.image m from ht₀, has] at h2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
    rw [← hsr, (orient_map_image hm.injOn ⟨x, hx, by rw [hsc, x.2.2, Fin.val_last]⟩).2]
    refine Units.ext (mul_left_cancel₀ e.ne_zero ((h1.symm.trans h2).trans ?_))
    push_cast
    ring
  have hF := h₂.isFundamentalCycle hw (by simp)
  rw [← hσ'] at hF
  have key : ∀ x, o₁.toFun x = S.orientation.toFun x := fun x =>
    Manifold.Orientation.toFun_eq_of_isLocalCycleAt (n := 2) (by simp) (by norm_num)
      (hF.2.2 x BoundarylessManifold.isInteriorPoint)
      (hσ.2.2 x BoundarylessManifold.isInteriorPoint)
  exact Manifold.Orientation.ext key

end DefectTQFT.RTDefect
