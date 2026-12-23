/-
The torsion of a marked triangulation is that of the splitting of the marking.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Basics
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.ReducedMatch
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.TorsionTrees
import Canon.Lemmas.Gauge.SplittingTorsion.FrameLink

/-!
# The torsion of a triangulation on the generators of its splitting

A marking of a triangulation gives generators of its splitting into two handlebodies.  The
twisted complex of the triangulation, reduced along the two trees, has the loops of the kept
triangles and edges at the ends and, up to orthogonal blocks, the Fox derivatives of the words
of the wires in the middle, as the complex of the splitting.  So the two torsions are equal.

* `Gauge.SplittingTorsion.TriangulationMarking.toSplittingGenerators`: the generators.
* `Gauge.SplittingTorsion.TriangulationMarking.value_eq_torsion`: the equality.
-/

noncomputable section

open Set Function
open scoped Matrix
open Matrix (specialOrthogonalGroup)
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram Canon.OrderedSimplicialComplex
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls
open FramedCover (between between_mul between_trans_left inv_between between_self)

namespace Gauge.SplittingTorsion

open IsReidemeisterTorsion (Face faces mem_faces twistRepresentation laplacian value)

/-- Loops between classes with a common renamed end. -/
theorem between_trans_cast {X : Type*} [TopologicalSpace X] {x₀ x₁ a a' : X}
    (Q : Quotient x₀ x₁) (A B : Quotient x₁ a) (h : a' = a) :
    between (Q.trans (A.cast rfl h)) (Q.trans (B.cast rfl h)) =
      between (Q.trans A) (Q.trans B) := by
  subst h
  simp

variable {n : ℕ} {S : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]
  {f : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M}

namespace TriangulationMarking

variable (m : TriangulationMarking f) {x₀ : M} (q : Path x₀ (m.base : M))

/-- The loop of a triangle outside the tree, moved to the base point, runs between the classes
through the centres of its two tetrahedra. -/
theorem equivOfPath_symm_freeLeft (j : Fin m.genus) {c : Fin n}
    (hc : c ∈ (m.triangle j).vertices) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(lowerPiece f), M))
          _ (m.freeLeft (FreeGroup.of j))) =
      between (m.centreClass q (sideTet (m.triangle j) false) c)
        (m.centreClass q (sideTet (m.triangle j) true) c) := by
  have hF := vertices_subset_sideTet (m.triangle j) false hc
  have hT := vertices_subset_sideTet (m.triangle j) true hc
  rw [m.map_freeLeft j ((centreSegment f _ c hF).trans (centreSegment f _ c hT).symm) (by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset_union (range_centreSegment_subset f _ c hF)
        (range_centreSegment_subset f _ c hT)),
    equivOfPath_symm_between, m.centreClass_eq q _ hF (range_centreSegment_subset f _ c hF),
    m.centreClass_eq q _ hT (range_centreSegment_subset f _ c hT),
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    between_trans_left, FramedCover.symm_symm_eq]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The loop of an edge outside the tree, moved to the base point, runs along the edge between
the classes to its ends, in one of the two directions. -/
theorem exists_equivOfPath_symm_freeRight (i : Fin m.genus) :
    ∃ a b, ∃ h : {a, b} ∈ (S.toTriangulation f).complex.faces,
      (m.edge i).vertices = {a, b} ∧
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(upperPiece f), M))
            _ (m.freeRight (FreeGroup.of i))) =
        between ((m.vertexClass q a).trans (cls ((S.toTriangulation f).edgePath h)))
          (m.vertexClass q b) := by
  set a := (m.edge i).1 0
  set b := (m.edge i).1 1
  have hv : (m.edge i).vertices = {a, b} := vertices_edge _
  have hab : {a, b} ∈ (S.toTriangulation f).complex.faces := hv ▸ (m.edge i).2.2
  have hba : {b, a} ∈ (S.toTriangulation f).complex.faces := Finset.pair_comm a b ▸ hab
  have ha : a ∈ (m.edge i).vertices := hv ▸ Finset.mem_insert_self _ _
  have hb : b ∈ (m.edge i).vertices :=
    hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hva := vertex_toTriangulation f a
  have hvb := vertex_toTriangulation f b
  have hrange := range_edgePath_subset f hab (t := (m.edge i).vertices) ha hb
  have hy : (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
      (between ((m.toVertex a).trans
        (cls (((S.toTriangulation f).edgePath hab).cast hva.symm hvb.symm))) (m.toVertex b)) =
      between ((m.vertexClass q a).trans (cls ((S.toTriangulation f).edgePath hab)))
        (m.vertexClass q b) := by
    rw [equivOfPath_symm_between, ← between_trans_cast (cls q) _ _ hvb,
      ← cast_trans_eq hva hvb ((S.toTriangulation f).edgePath hab) rfl,
      ← Path.Homotopic.Quotient.trans_assoc]
    rfl
  rcases m.map_freeRight i (((S.toTriangulation f).edgePath hab).cast hva.symm hvb.symm)
    (by rw [Path.cast_coe]; exact hrange) with h | h
  · exact ⟨a, b, hab, hv, by rw [h]; exact hy⟩
  · refine ⟨b, a, hba, hv.trans (Finset.pair_comm a b), ?_⟩
    rw [h, map_inv, hy, inv_between]
    have hrev : cls ((S.toTriangulation f).edgePath hba) =
        cls ((S.toTriangulation f).edgePath hab).symm :=
      mk_eq_of_range_cellImage f (m.edge i).2.2
        (range_edgePath_subset f hba hb ha)
        (by rw [Path.symm_range]; exact hrange)
    rw [hrev, Path.Homotopic.Quotient.mk_symm, between_trans_left, FramedCover.symm_symm_eq]

/-- The generators of the splitting of a marking. -/
def toSplittingGenerators : SplittingGenerators m.genus (lowerPiece f) (upperPiece f) where
  splitting := m.splitting
  base := m.base
  a := m.a
  b := m.b
  generators := m.generators
  freeLeft := m.freeLeft
  freeRight := m.freeRight

/-- The triangulation of a marking has a vertex and a tetrahedron. -/
theorem nonempty_cells (m : TriangulationMarking f) :
    Nonempty (Fin n) ∧ Nonempty (S.Simplex 3) := by
  have hu := (mem_upperPiece_iff f).1 m.base.2.2
  obtain ⟨u, w, huw, -⟩ := exists_pair_le (lt_of_lt_of_le (by norm_num) hu)
  have : Nontrivial (Fin n) := ⟨u, w, huw⟩
  obtain ⟨s, -⟩ := exists_mem_thick (T := S) (f.symm (m.base : M)).2
    ((mem_lowerPiece_iff f).1 m.base.2.1)
  exact ⟨⟨u⟩, ⟨sideTet s true⟩⟩

/-- **The torsion of a triangulation on the generators of its splitting.** -/
theorem value_eq_torsion (hrel : ∀ v w, S.rel v w → v < w)
    (ρ : FundamentalGroup M x₀ →* specialOrthogonalGroup (Fin 3) ℝ)
    (γ : ∀ x, Quotient x₀ x)
    (hdet : ∀ p, (laplacian (faces (S.toTriangulation f))
      (twistRepresentation (S.toTriangulation f) (toGeneralLinearGroup ρ) γ) p).det ≠ 0) :
    value (k := 0) (faces (S.toTriangulation f))
        (twistRepresentation (S.toTriangulation f) (toGeneralLinearGroup ρ) γ) 0 =
      m.toSplittingGenerators.torsion ρ q := by
  classical
  set Tr := S.toTriangulation f
  set G := m.toSplittingGenerators
  set U := (G.matrixRep ρ q).comp G.leftLoops
  set V := (G.matrixRep ρ q).comp G.rightLoops
  set K := m.centreLoop q γ
  set P := m.vertexLoop q γ
  have horth : ∀ x, (toGeneralLinearGroup ρ x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      (toGeneralLinearGroup ρ x : Matrix (Fin 3) (Fin 3) ℝ) = 1 := fun x =>
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (ρ x).2).1
  have hR : ∀ x, (repMatrix (toGeneralLinearGroup ρ) x)ᵀ *
      repMatrix (toGeneralLinearGroup ρ) x = 1 := horth
  have hUof : ∀ j c, c ∈ (m.triangle j).vertices → U (FreeGroup.of j) =
      repMatrix (toGeneralLinearGroup ρ)
        (between (m.centreClass q (sideTet (m.triangle j) false) c)
          (m.centreClass q (sideTet (m.triangle j) true) c)) := fun j c hc => by
    rw [← m.equivOfPath_symm_freeLeft q j hc]
    rfl
  choose a b hfab hab hVof using m.exists_equivOfPath_symm_freeRight q
  obtain ⟨⟨u₀⟩, ⟨τ₁⟩⟩ := m.nonempty_cells
  obtain ⟨par, rank, eE, hrank, hEl, hEr⟩ := m.exists_vertexTree (vertexEquiv f u₀)
  obtain ⟨par', rank', eT, hrank', hTl, hTr⟩ := m.exists_tetTree (faceEquiv f 3 τ₁)
  have hne : ∀ s : S.Simplex 2,
      faceEquiv f 3 (sideTet s false) ≠ faceEquiv f 3 (sideTet s true) := fun s h => by
    have h0 := orientationSign_mul_incidenceSign f hrel s false
    have h1 := orientationSign_mul_incidenceSign f hrel s true
    rw [(faceEquiv f 3).injective h, h1] at h0
    norm_num at h0
  obtain ⟨hval, h₁, h₂⟩ := value_eq_fourTermTorsion_loops (T := Tr) (γ := γ) (K := K) (P := P)
    (o := orientationSign f) horth
    (fun s hs => S.isSingularManifold.card_le s (mem_faces.1 hs)) hdet
    (orientationSign_mul_self f) (orientationSign_add_eq_zero f hrel)
    (vertexEquiv f u₀) par rank hrank eE
    (fun v => by
      obtain ⟨e, a', b', -, hev, hva, hvb, -, he⟩ := hEr v
      rw [hev, coe_faceEquiv, he, hva, hvb, Finset.union_comm, ← Finset.insert_eq])
    (faceEquiv f 3 τ₁) par' rank' hrank' eT
    (fun w => by
      obtain ⟨s, c, -, hsw, hw, hp⟩ := hTr w
      rw [hsw, hp, hw]
      refine ⟨vertices_subset_sideTet s c, vertices_subset_sideTet s (!c), fun u hu => ?_⟩
      obtain ⟨d, rfl⟩ := exists_eq_sideTet f (coe_faceEquiv f s) hu
      cases c <;> cases d <;> simp)
    (fun v a' b' hva hvb => by
      obtain ⟨e, a'', b'', he, -, hva', hvb', hne', hev⟩ := hEr v
      rw [Finset.singleton_inj.1 (hva.symm.trans hva'),
        Finset.singleton_inj.1 (hvb.symm.trans hvb')]
      exact m.vertexLoop_eq q γ he hev hne'.symm)
    (fun w => by
      obtain ⟨s, c, hs, hsw, hw, hp⟩ := hTr w
      have h0 : s.1 0 ∈ s.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      refine ⟨s.1 0, hsw ▸ h0, ?_⟩
      rw [hp, hw, m.faceLoop_centreLoop q γ _ (vertices_subset_sideTet s c h0),
        m.faceLoop_centreLoop q γ _ (vertices_subset_sideTet s (!c) h0)]
      cases c <;> simp [m.centreClass_sideTet q hs h0])
    a b (fun i => by rw [hEl, coe_faceEquiv, hab])
    V (fun i => by
      rw [mul_assoc, m.edgeLoop_mul_vertexLoop q γ (hfab i)]
      show _ = repMatrix _ ((between _ _)⁻¹ * _)
      rw [inv_between, between_mul, ← hVof i]
      rfl)
    (fun j => faceEquiv f 3 (sideTet (m.triangle j) false))
    (fun j => faceEquiv f 3 (sideTet (m.triangle j) true))
    (fun j => by
      rw [hTl]
      refine ⟨vertices_subset_sideTet _ false, vertices_subset_sideTet _ true, hne _,
        fun w hw => ?_⟩
      obtain ⟨d, rfl⟩ := exists_eq_sideTet f (coe_faceEquiv f (m.triangle j)) hw
      cases d <;> simp)
    U (fun j => by
      have h0 : (m.triangle j).1 0 ∈ (m.triangle j).vertices :=
        Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      refine ⟨(m.triangle j).1 0, by rw [hTl]; exact h0, ?_⟩
      rw [m.faceLoop_centreLoop q γ _ (vertices_subset_sideTet _ true h0),
        m.faceLoop_centreLoop q γ _ (vertices_subset_sideTet _ false h0), inv_between,
        between_mul]
      exact hUof j _ h0)
  choose ε₀ hε₀ hdeg using fun i => exists_wireDegree_crossings hrel (m.edge i)
  let Ψ : Fin m.genus → S.Simplex 3 → FundamentalGroup M x₀ := fun i τ =>
    between (m.centreClass q τ (a i)) (m.vertexClass q (a i))
  let O : Fin m.genus → Matrix (Fin 3) (Fin 3) ℝ := fun i =>
    (incidenceSign (m.edge i).vertices {a i} * ε₀ i) • repMatrix (toGeneralLinearGroup ρ)
      (Ψ i (wireTail S (wireCrossing S (m.edge i) 0)).1)
  have hai : ∀ i, a i ∈ (m.edge i).vertices := fun i => by simp [hab i]
  have hsa : ∀ i, incidenceSign (m.edge i).vertices {a i} ^ 2 = 1 := fun i =>
    (sq _).trans (incidenceSign_sq (Finset.singleton_subset_iff.2 (hai i))
      (by rw [(m.edge i).card_vertices, Finset.card_singleton]))
  rw [hval]
  refine (pairTorsion_eq_fourTermTorsion (wU := G.leftWord) (wV := G.rightWord) (fun i => ?_)
    (fun i => ?_) G.lift_leftWord_orientableWord (G.matrixRep_comp_agree ρ q) (fun x => hR _)
    (fun i => wireWord S m.triangle (m.edge i)) m.conjugator (fun i => ?_) (O := O) (fun i => ?_)
    (Matrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => ?_) h₁ h₂).symm
  · show m.freeRight.symm (FundamentalGroup.map
      ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
      m.base (m.a i)) = _
    rw [m.map_right_a, MulEquiv.symm_apply_apply]
  · show m.freeRight.symm (FundamentalGroup.map
      ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
      m.base (m.b i)) = _
    rw [m.map_right_b, map_one]
  · rw [show G.leftWord (i, 1) = m.freeLeft.symm (FundamentalGroup.map
      ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
      m.base (m.b i)) from rfl, m.map_left_b]
    rcases Int.units_eq_one_or (m.direction i) with hd | hd <;> simp [hd]
  · simp only [O, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hR]
    rw [show incidenceSign (m.edge i).vertices {a i} * ε₀ i *
        (incidenceSign (m.edge i).vertices {a i} * ε₀ i) =
      incidenceSign (m.edge i).vertices {a i} ^ 2 * ε₀ i ^ 2 by ring, hsa, hε₀, one_mul,
      one_smul]
  rw [blockRows_mul_row, Matrix.of_apply]
  have hρf : ∀ p ∈ crossings S (m.edge i),
      U (Function.extend m.triangle FreeGroup.of 1 p.1) =
        (repMatrix (toGeneralLinearGroup ρ) (Ψ i (sideTet p.1 true)))ᵀ *
          ((repMatrix (toGeneralLinearGroup ρ) (Ψ i (sideTet p.1 false)))ᵀ)ᵀ := fun p hp => by
    have hsub := (mem_map_fst_crossings S).1 (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [Matrix.transpose_transpose, ← repMatrix_inv horth, ← _root_.map_mul, inv_between,
      between_mul]
    by_cases hp' : p.1 ∈ range m.triangle
    · obtain ⟨k, hk⟩ := hp'
      rw [← hk, m.triangle_injective.extend_apply]
      exact hUof k _ (hk ▸ hsub (hai i))
    · rw [extend_apply' _ _ _ hp', m.centreClass_sideTet q hp' (hsub (hai i)), between_self,
        Pi.one_apply, _root_.map_one, _root_.map_one]
  have hfox : ∀ t r' s', fox U (Function.extend m.triangle FreeGroup.of 1 t) r' (j, s') =
      if t = m.triangle j then (1 : Matrix (Fin 3) (Fin 3) ℝ) r' s' else 0 := fun t r' s' => by
    by_cases ht : t ∈ range m.triangle
    · obtain ⟨k, rfl⟩ := ht
      rw [m.triangle_injective.extend_apply, fox_of, generatorRow_apply]
      by_cases hkj : k = j
      · subst hkj; simp [Matrix.one_apply, eq_comm]
      · simp [m.triangle_injective.ne hkj, Ne.symm hkj]
    · rw [extend_apply' _ _ _ ht, Pi.one_apply, fox_one,
        if_neg fun h => ht ⟨j, h.symm⟩]
      rfl
  set e := m.edge i
  set t := m.triangle j
  have hblock : (foxJacobian U fun i => wireWord S m.triangle (m.edge i)).submatrix
      (Prod.mk i) id = Matrix.of fun r' p =>
        fox U (crossingWord (Function.extend m.triangle FreeGroup.of 1) (crossings S e)) r' p := by
    rw [← wireWord_eq_crossingWord]
    rfl
  rw [hblock, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [Finset.sum_congr rfl fun r' _ => by
    rw [fox_crossingWord_apply U
      (Φ := fun τ => (repMatrix (toGeneralLinearGroup ρ) (Ψ i τ))ᵀ)
      (fun τ => by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 (hR _))
      (isWire_crossings S e) hρf (hfox) r' s, hdeg]]
  have hblk : transportBlock Tr (toGeneralLinearGroup ρ) γ K P (orientationSign f)
      (eE (Sum.inl i)) (eT (Sum.inl j)) (faceEquiv f 3 (sideTet t true)) (a i) =
      (incidenceSign e.vertices {a i} * incidenceSign t.vertices e.vertices) •
        repMatrix (toGeneralLinearGroup ρ) (Ψ i (sideTet t true)) := by
    rw [transportBlock, hEl, hTl, coe_faceEquiv, coe_faceEquiv, coe_faceEquiv]
    by_cases hsub : e.vertices ⊆ t.vertices
    · rw [m.faceLoop_centreLoop q γ _ (vertices_subset_sideTet t true (hsub (hai i)))]
      show _ • repMatrix _ ((between _ _ * between _ _)⁻¹) = _
      rw [between_mul, inv_between, mul_assoc, mul_comm (incidenceSign _ t.vertices),
        orientationSign_mul_incidenceSign f hrel]
      simp [Ψ, e, t]
    · simp [e, t, incidenceSign_of_not_subset hsub]
  rw [hblk]
  set A := repMatrix (toGeneralLinearGroup ρ) (Ψ i (wireTail S (wireCrossing S e 0)).1)
  set B := repMatrix (toGeneralLinearGroup ρ) (Ψ i (sideTet t true))
  have hAB : ∑ r', A r r' * (Aᵀ * Bᵀᵀ) r' s = B r s := by
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, mul_eq_one_comm.1 (hR _), Matrix.one_mul,
      Matrix.transpose_transpose]
  simp only [O, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun r' _ => show incidenceSign e.vertices {a i} * ε₀ i * A r r' *
      (ε₀ i * incidenceSign t.vertices e.vertices * (Aᵀ * Bᵀᵀ) r' s) =
        incidenceSign e.vertices {a i} * incidenceSign t.vertices e.vertices * ε₀ i ^ 2 *
          (A r r' * (Aᵀ * Bᵀᵀ) r' s) by ring, ← Finset.mul_sum, hAB, hε₀, mul_one]

end TriangulationMarking

end Gauge.SplittingTorsion
