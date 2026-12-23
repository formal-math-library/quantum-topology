/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Value
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.StateSum.Graded.Positional

/-!
# The state sum of the system of a triangulation

When the tetrahedra of a glued system are those of a triangulation, its edges, faces and vertices
are those of the triangulation, so its state sum is the positional sum of the triangulation with
the degrees of paths on the edges.

## Main results

* `DefectTQFT.SurgeryHQFT.faceCentre_eq_iff`: middles of faces agree exactly for equal faces.
* `DefectTQFT.SurgeryHQFT.systemSum_eq_positionalSum`: the state sum.
-/

open Function Set StateSum PreAbstractSimplicialComplex
open scoped Classical

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {S : TriangulationB W}
  {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)

include hσ in
/-- Middles of faces agree exactly for equal faces. -/
theorem faceCentre_eq_iff {t t' : Fin T.card} {j j' : Fin 4} :
    T.faceCentre t j = T.faceCentre t' j' ↔
      ∀ i, (σ t).vertex (j.succAbove i) = (σ t').vertex (j'.succAbove i) := by
  rw [faceCentre, faceCentre, cell_eq_iff_map hσ, faceMiddle, faceMiddle,
    stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  refine ⟨fun e => ?_, fun e => by rw [show (⇑(σ t).vertex ∘ j.succAbove) =
    ⇑(σ t').vertex ∘ j'.succAbove from funext e]⟩
  have hrange : ∀ f : Fin 3 → Fin S.numVertices, StrictMono f → ∀ i,
      (stdSimplex.map f stdSimplex.barycenter : Fin S.numVertices → ℝ) i ≠ 0 ↔ i ∈ range f := by
    intro f hf i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    constructor
    · intro hne
      obtain ⟨l, hl, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨l, (Finset.mem_filter.1 hl).2⟩
    · rintro ⟨l, rfl⟩
      rw [Finset.sum_eq_single l
        (fun q hq hne => absurd (hf.injective (Finset.mem_filter.1 hq).2) hne) (by simp)]
      exact show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 l ≠ 0 by simp
  have h₁ := (σ t).vertex.strictMono.comp (Fin.strictMono_succAbove j)
  have h₂ := (σ t').vertex.strictMono.comp (Fin.strictMono_succAbove j')
  exact congrFun ((h₁.range_inj h₂).1 (Set.ext fun i => by
    rw [← hrange _ h₁, e, hrange _ h₂]))

variable {G : Type w'} [Group G] (ρ : PathDegree W G) {k : Type*} [Field k] {J I₀ : Type*}
  [Nonempty J] [Nonempty I₀] {gp gn : TetWeights k J I₀} (col : G → Finset J)
  {st : J → J → J → Finset I₀} (d : J → k) (c₀ : k)

include hσ in
/-- **The state sum of the system of a triangulation is its positional sum.** -/
theorem systemSum_eq_positionalSum (hT : T.IsGlued)
    (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1)
    (hgp : ∀ a b c d e f i₀ i₁ i₂ i₃,
      i₀ ∉ st d e c ∨ i₁ ∉ st d f b ∨ i₂ ∉ st e f a ∨ i₃ ∉ st c b a →
        gp a b c d e f i₀ i₁ i₂ i₃ = 0)
    (hgn : ∀ a b c d e f i₀ i₁ i₂ i₃,
      i₀ ∉ st d e c ∨ i₁ ∉ st d f b ∨ i₂ ∉ st e f a ∨ i₃ ∉ st c b a →
        gn a b c d e f i₀ i₁ i₂ i₃ = 0) :
    systemSum ρ T gp gn col st d c₀ = c₀⁻¹ ^ S.numVertices *
      positionalSum gp gn ∅ (fun u v j => if j ∈ col (ρ.onEdges S u v) then d j else 0)
        (fun _ _ _ _ => 1) S.complex.toPreAbstractSimplicialComplex
        (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1)) := by
  let K := S.complex.toPreAbstractSimplicialComplex
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite K.OrdTetrahedron := Subtype.finite
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K.OrdTriangle
  let := Fintype.ofFinite K.OrdTetrahedron
  have hmem : ∀ {t : Fin T.card} {x : Fin S.numVertices}, x ∈ (σ t).1 →
      ∃ a, (σ t).vertex a = x := fun {t x} hx => by
    have : x ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  -- the vertices
  have hV : T.vertexPoints.card = S.numVertices := by
    choose τ hτ using fun v : Fin S.numVertices => hcover _ (S.singleton_mem v)
    choose A hA using fun v => hmem (hτ v (Finset.mem_singleton_self v))
    rw [← Finset.card_fin S.numVertices]
    refine (Finset.card_bij (fun v _ => T.cell (τ v) (stdSimplex.vertex (A v)))
      (fun v _ => T.mem_vertexPoints.2 ⟨_, _, rfl⟩) (fun v _ w _ e => ?_) fun x hx => ?_).symm
    · rw [cell_eq_iff_map hσ, stdSimplex.map_vertex, stdSimplex.map_vertex, hA, hA] at e
      by_contra hne
      have := DFunLike.congr_fun e v
      simp [stdSimplex.vertex_coe, hne] at this
    · obtain ⟨t, i, rfl⟩ := T.mem_vertexPoints.1 hx
      exact ⟨(σ t).vertex i, Finset.mem_univ _, (cell_eq_iff_map hσ).2
        (by rw [stdSimplex.map_vertex, stdSimplex.map_vertex, hA])⟩
  -- the edges
  have hE : ∀ e : K.OrdEdge, ∃ t a b, a < b ∧ (σ t).vertex a = e.1.1 ∧
      (σ t).vertex b = e.1.2 := fun e => by
    obtain ⟨t, ht⟩ := hcover _ e.2.2
    obtain ⟨a, ha⟩ := hmem (ht (Finset.mem_insert_self _ _))
    obtain ⟨b, hb⟩ := hmem (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨t, a, b, (σ t).vertex.lt_iff_lt.1 (ha ▸ hb ▸ e.2.1), ha, hb⟩
  choose τ A A' hA hA₀ hA₁ using hE
  let mid : K.OrdEdge → W := fun e => T.edgeCentre (τ e) (A e) (A' e)
  have hmid : ∀ (e : K.OrdEdge) t a b, a < b → e.1 = ((σ t).vertex a, (σ t).vertex b) →
      mid e = T.edgeCentre t a b := fun e t a b hab he =>
    (edgeCentre_eq_iff hσ (hA e) hab).2 ⟨(hA₀ e).trans (by rw [he]), (hA₁ e).trans (by rw [he])⟩
  have hpair : ∀ t a b, a < b → ∃ e : K.OrdEdge, e.1 = ((σ t).vertex a, (σ t).vertex b) :=
    fun t a b hab => ⟨⟨_, (σ t).vertex.strictMono hab, pair_mem_faces t a b⟩, rfl⟩
  have hmid_inj : Injective mid := fun e e' he => by
    obtain ⟨h₁, h₂⟩ := (edgeCentre_eq_iff hσ (hA e) (hA e')).1 he
    rw [hA₀, hA₀] at h₁
    rw [hA₁, hA₁] at h₂
    exact Subtype.ext (Prod.ext h₁ h₂)
  have hmid_img : (Finset.univ : Finset K.OrdEdge).image mid = T.edgeCentres := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeCentres]
    exact ⟨fun ⟨e, he⟩ => ⟨_, _, _, hA e, he⟩, fun ⟨t, a, b, hab, he⟩ =>
      (hpair t a b hab).imp fun e he' => (hmid e t a b hab he').trans he⟩
  -- the faces
  have hF : ∀ f : K.OrdTriangle, ∃ t j, ∀ i, (σ t).vertex ((j : Fin 4).succAbove i) =
      ![f.1.1, f.1.2.1, f.1.2.2] i := fun f => by
    obtain ⟨t, ht⟩ := hcover _ f.2.2.2
    obtain ⟨a, ha⟩ := hmem (ht (Finset.mem_insert_self _ _))
    obtain ⟨b, hb⟩ := hmem (ht (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    obtain ⟨c, hc⟩ := hmem (ht (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    obtain ⟨j, h₀, h₁, h₂⟩ := exists_succAbove_eq_of_lt
      ((σ t).vertex.lt_iff_lt.1 (ha ▸ hb ▸ f.2.1))
      ((σ t).vertex.lt_iff_lt.1 (hb ▸ hc ▸ f.2.2.1))
    exact ⟨t, j, fun i => by fin_cases i <;> simp [h₀, h₁, h₂, ha, hb, hc]⟩
  choose τ' P hP using hF
  let fmid : K.OrdTriangle → W := fun f => T.faceCentre (τ' f) (P f)
  have hfmid : ∀ (f : K.OrdTriangle) t j,
      f.1 = ((σ t).vertex (Fin.succAbove j 0), (σ t).vertex (Fin.succAbove j 1),
        (σ t).vertex (Fin.succAbove j 2)) → fmid f = T.faceCentre t j := fun f t j hf =>
    (faceCentre_eq_iff hσ).2 fun i => by
      rw [hP, hf]
      fin_cases i <;> rfl
  have htri : ∀ t (j : Fin 4), ∃ f : K.OrdTriangle, f.1 = ((σ t).vertex (j.succAbove 0),
      (σ t).vertex (j.succAbove 1), (σ t).vertex (j.succAbove 2)) := fun t j =>
    ⟨⟨_, (σ t).vertex.strictMono (Fin.strictMono_succAbove j (by decide)),
      (σ t).vertex.strictMono (Fin.strictMono_succAbove j (by decide)),
      S.down_closed _ (σ t).2.1 _ (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
          (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))))
        (Finset.insert_nonempty _ _)⟩, rfl⟩
  have hfmid_inj : Injective fmid := fun f f' he => by
    have h := (faceCentre_eq_iff hσ).1 he
    simp only [hP] at h
    exact Subtype.ext (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))
  have hfmid_img : (Finset.univ : Finset K.OrdTriangle).image fmid = T.faceCentres := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_faceCentres]
    exact ⟨fun ⟨f, hf⟩ => ⟨_, _, hf⟩, fun ⟨t, j, hj⟩ =>
      (htri t j).imp fun f hf => (hfmid f t j hf).trans hj⟩
  -- the tetrahedra
  let tet : Fin T.card → K.OrdTetrahedron := fun t =>
    ⟨((σ t).vertex 0, (σ t).vertex 1, (σ t).vertex 2, (σ t).vertex 3),
      (σ t).vertex.strictMono (by decide), (σ t).vertex.strictMono (by decide),
      (σ t).vertex.strictMono (by decide),
      S.down_closed _ (σ t).2.1 _ (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
          (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
            (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)))))
        (Finset.insert_nonempty _ _)⟩
  have htoFun : ∀ t, (tet t).toFun = ⇑(σ t).vertex := fun t => by
    funext i
    fin_cases i <;> rfl
  have htet_img : ∀ t, (σ t).1 = Finset.univ.image (tet t).toFun := fun t => by
    rw [htoFun]
    exact (Finset.image_orderEmbOfFin_univ _ _).symm
  have htet : Bijective tet := by
    refine ⟨fun t t' e => σ.injective (Subtype.ext ?_), fun x => ?_⟩
    · rw [htet_img, htet_img, e]
    · obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun x
      obtain ⟨t, rfl⟩ := σ.surjective s
      refine ⟨t, ?_⟩
      have hx : StrictMono x.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        exacts [x.2.1, x.2.2.1, x.2.2.2.1]
      have hv : x.toFun = ⇑(σ t).vertex :=
        Finset.orderEmbOfFin_unique (σ t).2.2 (fun i => by simp [hs]) hx
      exact Subtype.ext (Prod.ext (congrFun hv 0).symm (Prod.ext (congrFun hv 1).symm
        (Prod.ext (congrFun hv 2).symm (congrFun hv 3).symm)))
  have hpos : ∀ t, (tet t).toFun ∈ S.signedOrderings
      (fun s => -(if T.positive (σ.symm s) then -1 else 1)) ↔ T.positive t = true := fun t => by
    rw [TriangulationB.toFun_mem_signedOrderings_iff _ _ (σ t) (htet_img t),
      Equiv.symm_apply_apply]
    cases T.positive t <;> simp [Units.ext_iff]
  -- the sums
  let ℓ₀ : K.OrdEdge → J := fun _ => Classical.arbitrary J
  let s₀ : K.OrdTriangle → I₀ := fun _ => Classical.arbitrary I₀
  have hweight : ∀ χ (l : K.OrdEdge → J), (∀ e, χ (mid e) = l e) →
      ∀ (r : W → I₀) (s : K.OrdTriangle → I₀), (∀ f, r (fmid f) = s f) → ∀ t,
      cellWeight T gp gn t χ r = tetScalar gp gn
        (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1)) l s (tet t) := by
    intro χ l hl r s hs t
    have he : ∀ (e : K.OrdEdge) a b, a < b → e.1 = ((σ t).vertex a, (σ t).vertex b) →
        χ (T.edgeCentre t a b) = l e := fun e a b hab he => by rw [← hmid e t a b hab he, hl]
    have hf : ∀ (f : K.OrdTriangle) j, f.1 = ((σ t).vertex (Fin.succAbove j 0),
        (σ t).vertex (Fin.succAbove j 1), (σ t).vertex (Fin.succAbove j 2)) →
        r (T.faceCentre t j) = s f := fun f j hf => by rw [← hfmid f t j hf, hs]
    rw [cellWeight, tetScalar, he (tet t).face3.edge2 0 1 (by decide) rfl,
      he (tet t).face3.edge1 0 2 (by decide) rfl, he (tet t).face3.edge0 1 2 (by decide) rfl,
      he (tet t).face0.edge0 2 3 (by decide) rfl, he (tet t).face0.edge1 1 3 (by decide) rfl,
      he (tet t).face1.edge1 0 3 (by decide) rfl, hf (tet t).face0 0 rfl, hf (tet t).face1 1 rfl,
      hf (tet t).face2 2 rfl, hf (tet t).face3 3 rfl]
    simp only [hpos]
  rw [systemSum, hV, positionalSum]
  refine congrArg _ ?_
  rw [assignSum_image (W := W) (F := _) hmid_inj.injOn hmid_img
    (fun e => col (ρ.onEdges S e.1.1 e.1.2)) (fun e _ => ?_) ℓ₀
    (H := fun l => (∏ e, d (l e)) *
      ∑ s ∈ Fintype.piFinset fun f : K.OrdTriangle => if f ∈ (Finset.univ : Finset _) then
          st (l f.edge0) (l f.edge1) (l f.edge2) else {s₀ f},
        ∏ x : K.OrdTetrahedron, tetScalar gp gn
          (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1)) l s x)
    fun χ _ _ => ?_]
  · rw [finsum_eq_sum_of_support_subset _
      (s := Fintype.piFinset fun e : K.OrdEdge => if e ∈ (Finset.univ : Finset _) then
        col (ρ.onEdges S e.1.1 e.1.2) else {ℓ₀ e}) fun l hl => ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [mul_comm]
      refine congrArg₂ (· * ·) ?_
        ((Finset.prod_congr rfl fun e _ => ?_).trans (finprod_eq_prod_of_fintype _).symm)
      · rw [finsum_eq_sum_of_support_subset _ (s := Fintype.piFinset fun f : K.OrdTriangle =>
          if f ∈ (Finset.univ : Finset _) then st (l f.edge0) (l f.edge1) (l f.edge2)
          else {s₀ f}) fun s hs => ?_]
        · refine Finset.sum_congr rfl fun s _ => ?_
          simp [finprod_eq_prod_of_fintype]
          rfl
        · rw [Finset.mem_coe, Fintype.mem_piFinset]
          intro f
          rw [if_pos (Finset.mem_univ f)]
          by_contra hf
          refine hs (mul_eq_zero_of_left ?_ _)
          rw [finprod_eq_prod_of_fintype]
          refine Finset.prod_eq_zero (Finset.mem_univ (tet (τ' f))) ?_
          have hface : ![(tet (τ' f)).face0, (tet (τ' f)).face1, (tet (τ' f)).face2,
              (tet (τ' f)).face3] (P f) = f := by
            have h₀ := hP f 0
            have h₁ := hP f 1
            have h₂ := hP f 2
            refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
            · rw [← show (σ (τ' f)).vertex ((P f).succAbove 0) = f.1.1 from h₀]
              generalize P f = j
              fin_cases j <;> rfl
            · rw [← show (σ (τ' f)).vertex ((P f).succAbove 1) = f.1.2.1 from h₁]
              generalize P f = j
              fin_cases j <;> rfl
            · rw [← show (σ (τ' f)).vertex ((P f).succAbove 2) = f.1.2.2 from h₂]
              generalize P f = j
              fin_cases j <;> rfl
          rw [if_neg (by simp), tetScalar]
          generalize τ' f = t at hface ⊢
          generalize P f = j at hface
          subst hface
          split_ifs
          all_goals (first | refine hgp _ _ _ _ _ _ _ _ _ _ ?_ | refine hgn _ _ _ _ _ _ _ _ _ _ ?_)
          all_goals fin_cases j
          all_goals
            first
            | exact Or.inl hf
            | exact Or.inr (Or.inl hf)
            | exact Or.inr (Or.inr (Or.inl hf))
            | exact Or.inr (Or.inr (Or.inr hf))
      · have := Fintype.mem_piFinset.1 hl e
        rw [if_pos (Finset.mem_univ e)] at this
        exact (if_pos this).symm
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro e
      rw [if_pos (Finset.mem_univ e)]
      by_contra he
      refine hl (mul_eq_zero_of_right _ ?_)
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)
  · rw [colourDeg_edgeCentre ρ T hT (hA e), ← hA₀ e, ← hA₁ e, onEdges_vertex hσ]
  · simp only [Finset.mem_univ, if_true]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← hmid_img, Finset.prod_image hmid_inj.injOn]
    refine (assignSum_image hfmid_inj.injOn hfmid_img
      (fun f => st (χ (mid f.edge0)) (χ (mid f.edge1)) (χ (mid f.edge2))) (fun f _ => ?_) s₀
      (H := fun s => ∏ x : K.OrdTetrahedron, tetScalar gp gn
        (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1))
        (fun e => χ (mid e)) s x)
      fun r _ _ => ?_).trans (by simp only [Finset.mem_univ, if_true])
    · rw [stateSet_faceCentre]
      have h : ∀ (e : K.OrdEdge) i l, i < l → e.1 = (![f.1.1, f.1.2.1, f.1.2.2] i,
          ![f.1.1, f.1.2.1, f.1.2.2] l) →
          χ (T.edgeCentre (τ' f) ((P f).succAbove i) ((P f).succAbove l)) = χ (mid e) :=
        fun e i l hil he => by
          rw [hmid e _ _ _ (Fin.strictMono_succAbove _ hil) (by rw [he, hP, hP])]
      rw [h f.edge0 1 2 (by decide) rfl, h f.edge1 0 2 (by decide) rfl,
        h f.edge2 0 1 (by decide) rfl]
    · simp only [Finset.mem_univ, if_true]
      rw [← Equiv.prod_comp (Equiv.ofBijective tet htet)]
      exact Finset.prod_congr rfl fun t _ => hweight χ _ (fun _ => rfl) r _ (fun _ => rfl) t

end DefectTQFT.SurgeryHQFT

end
