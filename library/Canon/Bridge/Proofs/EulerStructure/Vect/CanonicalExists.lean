/-
Every smooth Euler structure of a closed three-manifold comes from a combinatorial one.
-/
import Canon.Bridge.Proofs.EulerStructure.Vect.Combinatorics
import Canon.Bridge.Proofs.EulerStructure.Vect.Skeleton
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Lemmas.EulerStructure.CanonicalBall
import Canon.Lemmas.EulerStructure.Vect.Collapse
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The canonical correspondence is onto in dimension three

Let `v` be a field without zeros on a closed connected three-manifold with a `C¹` triangulation.
The barycentres are pushed into one tetrahedron; a push and a deformation then make the singular
field equal to `v` off this tetrahedron.  So `v` is homologous to a field which is the singular
field of the pushed triangulation off a ball, and the Euler structure of `v` corresponds to that
of an Euler chain in the ball.

## Main results

* `EulerVect.exists_openEmbedding_tetrahedron`: the open tetrahedra are open three-cells.
* `EulerVect.exists_adaptedField`: the push into one tetrahedron does not depend on the field, and
  each field is then adapted to it by ball pushes fixing the other barycentres and a deformation.
* `EulerVect.exists_isCanonical`: every smooth Euler structure corresponds to a combinatorial one.
-/

universe u

open Set Metric Function Filter AbstractSimplicialComplex Topology Topology.CWComplex
open scoped Manifold ContDiff Topology Pointwise

noncomputable section

namespace EulerVect

variable {M : Type u} [TopologicalSpace M]

/-- The triangulation moved by a homeomorphism. -/
abbrev moveTriangulation (T : TriangulationB M) (e : M ≃ₜ M) : TriangulationB M :=
  { T with toHomeomorph := T.toHomeomorph.trans e }

variable [Nonempty M] {T : TriangulationB M}

/-- An open tetrahedron is an open three-cell. -/
theorem exists_openEmbedding_tetrahedron (hp : IsPure T) {σ : Finset (Fin T.numVertices)}
    (hσ : σ ∈ T.faces) (hσc : σ.card = 4) :
    ∃ ψ : E3 → M, IsOpenEmbedding ψ ∧ range ψ = {x | carrier T x = σ} := by
  classical
  set v : Fin 4 → Fin T.numVertices := fun i => σ.orderEmbOfFin hσc i
  have hv : Injective v := (σ.orderEmbOfFin hσc).injective
  have him : Finset.univ.image v = σ := by
    apply Finset.coe_injective
    simp [v]
  set S : Set M := {x | carrier T x = σ}
  have hSeq : S = {x | σ ⊆ carrier T x} := Set.ext fun x => ⟨fun h => h.ge, fun h =>
    (Finset.eq_of_subset_of_card_le h ((hp.card_le (carrier_mem_faces x)).trans hσc.ge)).symm⟩
  have hSo : IsOpen S := hSeq ▸ isOpen_setOf_subset_carrier σ
  set U : Set E3 := ⋂ j : Fin 4, {z : E3 | 0 < corner v z (v j)}
  have hcc : Continuous (corner v) := (contDiff_corner (k := 0) v).continuous
  have hUo : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply (v j)).comp hcc)
  have hUc : Convex ℝ U := convex_iInter fun j => by
    have h := (convex_halfSpace_gt (𝕜 := ℝ) (f := fun y : Fin T.numVertices → ℝ => y (v j))
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    intro a ha b hb p q hp' hq' hpq
    have hab : corner v (p • a + q • b) = p • corner v a + q • corner v b := by
      simp only [corner, map_add, map_smul, smul_add]
      conv_lhs => rw [show (Pi.single (v 0) 1 : Fin T.numVertices → ℝ) =
        p • Pi.single (v 0) 1 + q • Pi.single (v 0) 1 by rw [← add_smul, hpq, one_smul]]
      module
    show 0 < corner v (p • a + q • b) (v j)
    rw [hab]
    exact h ha hb hp' hq' hpq
  have hUf : ∀ z ∈ U, corner v z ∈ closedFace σ := fun z hz => by
    rw [mem_iInter] at hz
    refine ⟨⟨fun i => ?_, by simp [corner, Finset.sum_add_distrib, sum_cornerLin]⟩, fun i hi => ?_⟩
    · by_cases hi : i ∈ Finset.univ.image v
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        exact (hz j).le
      · show 0 ≤ corner v z i
        have h : i ≠ v 0 := fun e => hi (e ▸ Finset.mem_image_of_mem v (Finset.mem_univ 0))
        simp [corner, cornerLin_eq_zero_of_notMem z hi, h]
    · rw [← him] at hi
      have h : i ≠ v 0 := fun e => hi (e ▸ Finset.mem_image_of_mem v (Finset.mem_univ 0))
      simp [corner, cornerLin_eq_zero_of_notMem z hi, h]
  have hUb : Bornology.IsBounded U :=
    (((isCompact_closedFace σ).image (cornerCoord v).continuous).isBounded).subset
      fun z hz => ⟨_, hUf z hz, cornerCoord_corner hv z⟩
  have hfwd : ∀ z ∈ U, extendMap T (corner v z) ∈ S ∧
      coords T (extendMap T (corner v z)) = corner v z := fun z hz => by
    have hc := coords_extendMap (M := M) hσ (hUf z hz)
    refine ⟨?_, hc⟩
    rw [hSeq]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (him.symm ▸ hi)
    rw [mem_carrier_iff_pos, hc]
    exact mem_iInter.1 hz j
  have hbwd : ∀ x ∈ S, cornerCoord v (coords T x) ∈ U ∧
      extendMap T (corner v (cornerCoord v (coords T x))) = x := fun x hx => by
    have hcl : coords T x ∈ closedFace (Finset.univ.image v) :=
      carrier_subset_iff.1 (hx.le.trans him.ge)
    refine ⟨mem_iInter.2 fun j => ?_, by rw [corner_cornerCoord hv hcl, extendMap_coords]⟩
    show 0 < corner v (cornerCoord v (coords T x)) (v j)
    rw [corner_cornerCoord hv hcl]
    exact mem_carrier_iff_pos.1 (hx.ge (him.le (Finset.mem_image_of_mem v (Finset.mem_univ j))))
  let e : U ≃ₜ S :=
    { toFun := fun z => ⟨extendMap T (corner v z), (hfwd z z.2).1⟩
      invFun := fun x => ⟨cornerCoord v (coords T x), (hbwd x x.2).1⟩
      left_inv := fun z => Subtype.ext (by
        show cornerCoord v (coords T (extendMap T (corner v z))) = z
        rw [(hfwd z z.2).2, cornerCoord_corner hv])
      right_inv := fun x => Subtype.ext (hbwd x x.2).2
      continuous_toFun := ((continuousOn_extendMap.comp hcc.continuousOn fun z hz =>
        closedFace_subset_realization _ hσ (hUf z hz)).domRestrict).subtype_mk _
      continuous_invFun := (((cornerCoord v).continuous.comp continuous_coords).comp
        continuous_subtype_val).subtype_mk _ }
  obtain ⟨x, hx⟩ := exists_carrier_eq (M := M) hσ
  obtain ⟨h, hh, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hUc
    (by rw [hUo.interior_eq]; exact ⟨_, (hbwd x hx).1⟩) hUb
  rw [hUo.interior_eq] at hh
  let f : E3 ≃ₜ S := Homeomorph.unitBall.trans
    (((h.image U).trans (Homeomorph.setCongr hh)).symm.trans e)
  refine ⟨Subtype.val ∘ f, hSo.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding, ?_⟩
  rw [range_comp, f.range_coe, image_univ, Subtype.range_coe]

omit [Nonempty M] in
/-- The carrier of a barycentre is its simplex. -/
theorem carrier_barycentre {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    carrier T (T.barycentre s hs) = s := by
  ext i
  rw [mem_carrier, TriangulationB.barycentre, coords_toHomeomorph]
  simp [TriangulationB.barycentreCoord, (T.nonempty_of_mem s hs).card_pos.ne']

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E3 M]
  [IsManifold 𝓘(ℝ, E3) ∞ M] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : M → W}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The zeros of the singular field are the barycentres. -/
theorem setOf_singularField_eq_zero (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T) :
    {x | singularField hp x = 0} =
      range fun s : {s // s ∈ T.faces} => T.barycentre s.1 s.2 := by
  ext x
  rw [Set.mem_ofPred_eq, singularField_eq_zero_iff hT hp]
  constructor
  · rintro ⟨s, hs, y, hy, rfl⟩
    exact ⟨⟨s, hs⟩, congrArg T.toHomeomorph (Subtype.ext (funext fun i => (hy i).symm))⟩
  · rintro ⟨⟨s, hs⟩, rfl⟩
    exact ⟨s, hs, T.barycentreCoord s hs, fun i => rfl, rfl⟩

/-- **The adapted field.**  One diffeomorphism `h` moves the barycentres into a three-cell `ψ`.
A field without zeros is then deformed to one which is, off a ball in this cell, the singular
field pushed by `h` and by ball pushes which fix the moved barycentres other than that of one
chosen vertex; the ball pushes return that barycentre to its place. -/
theorem exists_adaptedField (hι : IsImmersion E3 ι) (hT : T.IsOfClass 𝓘(ℝ, E3) 1)
    (hp : IsPure T) :
    ∃ (ψ : E3 → M) (h : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M) (i : Fin T.numVertices),
      IsOpenEmbedding ψ ∧ (∀ s (hs : s ∈ T.faces), h (T.barycentre s hs) ∈ range ψ) ∧
      ∀ ⦃v : M → E3⦄, Continuous (fun x => ambient ι x (v x)) → (∀ x, v x ≠ 0) →
        ∃ (k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M) (R : ℝ) (u : M → E3), 0 < R ∧
          IsBallPush ((h '' {x | singularField hp x = 0}) \
            {h (T.barycentre {i} (T.singleton_mem i))}) k ∧
          (∀ x ∈ h '' {x | singularField hp x = 0}, k x = x) ∧
          h '' {x | singularField hp x = 0} ⊆ ψ '' ball 0 R ∧
          Continuous (fun x => ambient ι x (u x)) ∧ (∀ x, u x ≠ 0) ∧
          (∀ x ∉ ψ '' ball 0 R, u x = push (h.trans k) (singularField hp) x) ∧
          Deformation ι ∅ v u := by
  classical
  obtain ⟨σ, rank, tri, hσ, htree⟩ := exists_tetrahedronTree (T := T)
  obtain ⟨ψ, hψ, hψr⟩ := exists_openEmbedding_tetrahedron hp hσ.1 hσ.2
  set F := {s // s ∈ T.faces}
  have hbinj : Injective fun s : F => T.barycentre s.1 s.2 := fun a b hab => Subtype.ext (by
    rw [← carrier_barycentre (T := T) a.2, ← carrier_barycentre (T := T) b.2]
    exact congrArg (carrier T) hab)
  obtain ⟨c⟩ : Nonempty (F ↪ ℕ) := nonempty_embedding_nat F
  obtain ⟨h, hh, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓘(ℝ, E3)) (M := M)
    (by simp) (fun x => BoundarylessManifold.isInteriorPoint) hbinj
    (y := fun s : F => ψ (EuclideanSpace.single (0 : Fin 3) ((c s : ℕ) : ℝ))) fun a b hab => by
      have := congrArg (fun z : E3 => z 0) (hψ.injective hab)
      simp at this
      exact this
  set g₀ := push h (singularField hp)
  set Z : Set M := h '' {x | singularField hp x = 0} with hZdef
  have hZr : Z = range fun s : F => h (T.barycentre s.1 s.2) := by
    rw [hZdef, setOf_singularField_eq_zero hT hp, ← range_comp]
    rfl
  have hZf : Z.Finite := hZr ▸ finite_range _
  have hZσ : ∀ z ∈ Z, carrier T z = σ := fun z hz => by
    rw [hZr] at hz
    obtain ⟨s, rfl⟩ := hz
    have : h (T.barycentre s.1 s.2) ∈ range ψ := ⟨_, (hh s).symm⟩
    rwa [hψr] at this
  have hg₀ : Continuous fun x => ambient ι x (g₀ x) :=
    continuous_push hι (continuous_singularField hι hT hp) h
  have hg₀0 : ∀ x ∉ Z, g₀ x ≠ 0 := fun x hx e => hx ⟨h.symm x, (push_eq_zero_iff h _).1 e,
    h.apply_symm_apply x⟩
  obtain ⟨i, -⟩ := T.nonempty_of_mem σ hσ.1
  set b := T.barycentre {i} (T.singleton_mem i)
  have hzZ : h b ∈ Z := hZr ▸ ⟨⟨{i}, T.singleton_mem i⟩, rfl⟩
  have hgz : IsRadialZero g₀ (h b) := by
    refine IsRadialZero.push (isRadialZero_singularField hT hp (i := i) _ ?_) h
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [TriangulationB.barycentreCoord]
    · simp [TriangulationB.barycentreCoord, hj]
  refine ⟨ψ, h, i, hψ, fun s hs => ⟨_, (hh ⟨s, hs⟩).symm⟩, fun v hv hv0 => ?_⟩
  obtain ⟨g₁, hs₁, he₁⟩ :=
    exists_step_edges hι hT hp hZf hZσ (by omega) hg₀ hg₀0 hv hv0
  have hd : ∀ t : Finset (Fin T.numVertices), ∃ d : FramedDisc ι, ∃ P : E3 ≃L[ℝ] ℝ × ℂ,
      t ∈ T.faces ∧ t.card = 3 →
      (∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
        a • (P (extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun ζ) -
          extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun 0))).2 + b • ζ ≠ 0) ∧
      d.toFun '' closedBall 0 1 = T.simplex t ∧
      (∀ ζ, ‖ζ‖ = 1 → ∃ i ∈ t, d.toFun ζ ∈ T.simplex (t.erase i)) ∧
      (∀ ζ, ‖ζ‖ < 1 → carrier T (d.toFun ζ) = t) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, d.coord v ζ = (1, 0) := by
    intro t
    by_cases ht : t ∈ T.faces ∧ t.card = 3
    · obtain ⟨d, P, hd⟩ := exists_faceDisc hι hT hp ht.1 ht.2 hv hv0
      exact ⟨d, P, fun _ => hd⟩
    · obtain ⟨r, hrσ, hrc⟩ := Finset.exists_subset_card_eq (s := σ) (n := 3) (by omega)
      obtain ⟨d, P, -⟩ := exists_faceDisc hι hT hp
        (T.down_closed σ hσ.1 r hrσ (Finset.card_pos.1 (by omega))) hrc hv hv0
      exact ⟨d, P, fun h => absurd h ht⟩
  choose d Q hd using hd
  have hd' := fun t (ht : t ∈ freeTriangles T σ tri) =>
    hd t ⟨(mem_freeTriangles.1 ht).1, (mem_freeTriangles.1 ht).2.1⟩
  obtain ⟨k, hkZ, hkv, hkdeg, hkb⟩ := exists_push_degree_zero hι hp hσ htree hZf hZσ hzZ d Q
    (fun t ht => (hd' t ht).1) (fun t ht => (hd' t ht).2.1) (fun t ht => (hd' t ht).2.2.1)
    (fun t ht => (hd' t ht).2.2.2.1) (fun t ht => (hd' t ht).2.2.2.2)
    hs₁.1 hs₁.2.1 (hgz.congr (hs₁.2.2.1 _ hzZ)) he₁
  have hkimg : k '' Z = Z := Set.ext fun y =>
    ⟨fun ⟨x, hx, e⟩ => e ▸ (hkZ x hx).symm ▸ hx, fun hy => ⟨y, hy, hkZ y hy⟩⟩
  have hk0 : ∀ x ∉ Z, push k g₁ x ≠ 0 := fun x hx e => by
    rw [push_eq_zero_iff] at e
    refine hs₁.2.1 _ (fun hm => hx ?_) e
    rw [← hkimg]
    exact ⟨_, hm, k.apply_symm_apply x⟩
  obtain ⟨g₂, hs₂, he₂⟩ := exists_step_triangles hι hZf hZσ (by omega)
    (continuous_push hι hs₁.1 k) hk0 hv hkv (freeTriangles T σ tri)
    (fun t ht => ⟨(mem_freeTriangles.1 ht).1, (mem_freeTriangles.1 ht).2.1⟩) d
    (fun t ht => (hd' t ht).2.1) (fun t ht => (hd' t ht).2.2.1) (fun t ht => (hd' t ht).2.2.2.1)
    (fun t ht => (hd' t ht).2.2.2.2) hkdeg
  obtain ⟨g₃, hs₃, he₃⟩ := exists_step_collapse hι hp hσ.2
    (fun s hs => exists_simplexFrames hι hT hp hs) htree
    (fun F hF hc => (card_tetrahedra_at_triangle hF hc).le) hZf hZσ hs₂.1 hs₂.2.1 hv hv0 he₂
  have hdef : Deformation ι Z (push (h.trans k) (singularField hp)) g₃ := by
    rw [push_trans]
    exact ((hkimg ▸ hs₁.2.2.2.push hι k).trans hs₂.2.2.2).trans hs₃.2.2.2
  -- the ball
  set P : ℝ × M → W := fun q =>
    (1 - q.1) • ambient ι q.2 (v q.2) + q.1 • ambient ι q.2 (g₃ q.2) with hP
  have hPc : Continuous P := ((continuous_const.sub continuous_fst).smul
    (hv.comp continuous_snd)).add (continuous_fst.smul (hs₃.1.comp continuous_snd))
  set C : Set M := Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ P ⁻¹' {0}) ∪ Z
  have hCc : IsCompact C :=
    (((isCompact_Icc.prod isCompact_univ).inter_right
      (isClosed_singleton.preimage hPc)).image continuous_snd).union hZf.isCompact
  have hCr : C ⊆ range ψ := by
    rw [hψr]
    rintro x (⟨⟨t, x⟩, ⟨-, h0⟩, rfl⟩ | hx)
    · by_contra hne
      have hgv : g₃ x = v x := he₃ hne
      have h1 : (1 - t) • ambient ι x (v x) + t • ambient ι x (g₃ x) = 0 := h0
      rw [hgv, ← add_smul, sub_add_cancel, one_smul, hι.ambient_eq_zero_iff] at h1
      exact hv0 x h1
    · exact hZσ x hx
  obtain ⟨r, hr⟩ := ((hψ.isEmbedding.isCompact_preimage_iff hCr).2 hCc).isBounded.subset_ball 0
  set R := max r 1
  have hR : 0 < R := lt_max_of_lt_right one_pos
  have hCR : C ⊆ ψ '' ball 0 R := fun x hx => by
    obtain ⟨y, rfl⟩ := hCr hx
    exact mem_image_of_mem ψ (ball_subset_ball (le_max_left r 1) (hr hx))
  have hAc : IsClosed (ψ '' ball 0 R)ᶜ := (hψ.isOpenMap _ isOpen_ball).isClosed_compl
  have hAC : ∀ x ∈ (ψ '' ball 0 R)ᶜ, x ∉ C := fun x hx hc => hx (hCR hc)
  have hstr : HomotopicOn ι (ψ '' ball 0 R)ᶜ v g₃ := by
    refine homotopicOn_of_Icc (fun t x => (1 - t) • v x + t • g₃ x) ?_ (fun t ht x hx h0 => ?_)
      (fun x _ => by simp) fun x _ => by simp
    · refine hPc.continuousOn.congr fun q _ => ?_
      simp [hP, map_add, map_smul]
    · refine hAC x hx (Or.inl ⟨(t, x), ⟨⟨ht, mem_univ x⟩, ?_⟩, rfl⟩)
      show P (t, x) = 0
      simp only [hP, ← map_smul, ← map_add, h0, map_zero]
  obtain ⟨u, hu, hue, -, hvu⟩ := hι.exists_extension isClosed_empty hAc (empty_disjoint _) hv
    (fun x _ => hv0 x) (hstr.trans
      (hdef.symm.homotopicOn (disjoint_left.2 fun x hx hz => hAC x hx (Or.inr hz))))
  refine ⟨k, R, u, hR, hkb, hkZ, fun x hx => hCR (Or.inr hx), hu, fun x => ?_, hue, hvu⟩
  obtain ⟨G, -, hG0, -, hG1⟩ := hvu
  rw [← hG1]
  exact hG0 1 x (notMem_empty x)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty M] in
/-- A moved triangulation is of class `C¹`. -/
theorem isOfClass_moveTriangulation (hT : T.IsOfClass 𝓘(ℝ, E3) 1)
    (h : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M) :
    (moveTriangulation T h.toHomeomorph).IsOfClass 𝓘(ℝ, E3) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 s hs
  refine ⟨h ∘ g, fun y hy => congrArg h (hg y hy),
    (h.contMDiff.of_le (by simp)).comp_contMDiffOn hgc, fun y hy L hL v hv hv0 hLv => ?_⟩
  refine hinj y hy _
    (((h.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
    y hL).congr_of_eventuallyEq (Eventually.of_forall fun z => (h.symm_apply_apply (g z)).symm)
      (h.symm_apply_apply (g y)).symm) v hv hv0 ?_
  exact (congrArg (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) h.symm ((h ∘ g) y)) hLv).trans (map_zero _)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The pushed singular field is the canonical field of the moved triangulation. -/
theorem isCanonicalFieldOn_moveTriangulation (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T)
    (h : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M) {u : M → E3} {A : Set M}
    (hu : ∀ x ∈ A, u x = push h (singularField hp) x) :
    (moveTriangulation T h.toHomeomorph).IsCanonicalFieldOn 𝓘(ℝ, E3) (fun x => u x) A := by
  intro s hs g hg y hy hyA L hL
  set p : M := T.toHomeomorph y
  have hgy : g y = h p := hg y hy
  show u (h p) = L (TriangulationB.barycentreField y.1)
  rw [hu (h p) hyA, push_apply]
  have h1 := isCanonicalFieldOn_singularField hT hp univ s hs (h.symm ∘ g)
    (fun z hz => by
      show h.symm (g z) = _
      rw [hg z hz]
      exact h.symm_apply_apply _)
    y hy trivial _
    ((h.symm.contMDiff.mdifferentiableAt (x := g y) (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      y.1 hL)
  have h2 : ∀ w : E3, selfDeriv (E := E3) h p (selfDeriv (E := E3) h.symm (h p) w) = w := by
    intro w
    have e1 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (h ∘ h.symm) (h p) =
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) h (h.symm (h p))).comp
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) h.symm (h p)) :=
      mfderiv_comp _ (h.contMDiff.mdifferentiableAt (by simp))
        (h.symm.contMDiff.mdifferentiableAt (by simp))
    rw [show (h : M → M) ∘ h.symm = id from funext h.apply_symm_apply, mfderiv_id,
      h.symm_apply_apply] at e1
    exact (DFunLike.congr_fun e1 w).symm
  have h1' : singularField hp p =
      selfDeriv (E := E3) h.symm (g y) (L (TriangulationB.barycentreField y.1)) := h1
  rw [h1', hgy]
  exact h2 _

omit [Nonempty M] in
/-- **The correspondence is onto.**  Every smooth Euler structure of a closed connected
three-manifold corresponds to a combinatorial Euler structure of some triangulation. -/
theorem exists_isCanonical (e : SmoothEulerStructure 𝓘(ℝ, E3) M) :
    ∃ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
      (_ : CWComplex.Finite (Set.univ : Set M)) (e' : EulerStructure M),
      SmoothEulerStructure.IsCanonical 𝓘(ℝ, E3) T e' e := by
  have : Nonempty M := inferInstance
  obtain ⟨N, ι, hι1, -, hι2⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E3)) (M := M)
  have hι : IsImmersion E3 ι := ⟨hι1, hι2⟩
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓘(ℝ, E3)) (M := M)
  have hp : IsPure T := isPure_of_manifold
  obtain ⟨⟨v₀, hv⟩, rfl⟩ := Quotient.exists_rep e
  let v : M → E3 := v₀
  have hvc : Continuous fun x => ambient ι x (v x) := continuous_iff_continuousAt.2 fun x => by
    have h := (hι.continuousWithinAt_ambient_iff (p := id) (u := fun y => v y) (s := univ) (z := x)
      continuousWithinAt_id).2 hv.1.continuousWithinAt
    rwa [continuousWithinAt_univ] at h
  obtain ⟨ψ, h₀, i, hψ, -, hadapt⟩ := exists_adaptedField hι hT hp
  obtain ⟨k, R, u, hR, -, hkZ, hZR, hu, hu0, hue, hdef⟩ := hadapt hvc hv.2.1
  set h := h₀.trans k
  set φ : E3 → M := ψ ∘ (Homeomorph.smulOfNeZero R hR.ne' : E3 ≃ₜ E3)
  have hφ : IsOpenEmbedding φ := hψ.comp (Homeomorph.isOpenEmbedding _)
  have hφb : φ '' ball 0 1 = ψ '' ball 0 R := by
    rw [← smul_unitBall_of_pos hR, ← image_smul, ← image_comp]
    rfl
  rw [← hφb] at hue
  have hb : ∀ s (hs : s ∈ T.faces), h (T.barycentre s hs) ∈ φ '' ball 0 1 := fun s hs => by
    have hm : h₀ (T.barycentre s hs) ∈ h₀ '' {x | singularField hp x = 0} :=
      mem_image_of_mem _ ((setOf_singularField_eq_zero hT hp).ge ⟨⟨s, hs⟩, rfl⟩)
    show k (h₀ (T.barycentre s hs)) ∈ φ '' ball 0 1
    rw [hkZ _ hm, hφb]
    exact hZR hm
  set T' := moveTriangulation T h.toHomeomorph
  let cw := T'.cwComplex
  have fin := T'.finite_cwComplex
  have : PathConnectedSpace ↥(φ '' ball (0 : E3) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (((convex_ball _ _).isPathConnected (nonempty_ball.2 one_pos)).image hφ.continuous)
  obtain ⟨ξ, hξ, hζ⟩ := T'.exists_eulerChain_barycentre signedCellSum_one_eq_zero
    (φ '' ball (0 : E3) 1) fun s hs => hb s hs
  refine ⟨T', cw, fin, EulerStructure.mk ξ,
    SmoothEulerStructure.isCanonical_iff_exists_ball.2 ⟨isOfClass_moveTriangulation hT h,
    fun n i => ⟨i.down.1, i.down.2.1, i.down.2.2, T'.closedCell_cwComplex i.down⟩,
    fun s hs => ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel
        (T'.nonempty_of_mem s hs).card_pos).symm⟩,
      (Nat.sub_add_cancel (T'.nonempty_of_mem s hs).card_pos).symm,
      T'.closedCell_cwComplex _⟩,
    ξ, rfl, fun c s hs hc => ?_, φ, hφ, hζ, fun x => u x, ?_, ?_, ?_⟩⟩
  · obtain rfl : c.2.down.1 = s := TriangulationB.eq_of_simplex_eq c.2.down.2.1 hs
      ((T'.closedCell_cwComplex c.2.down).symm.trans hc)
    rw [hξ]
    exact ⟨T'.barycentreCoord _ c.2.down.2.1, fun i => rfl, rfl⟩
  · refine ⟨continuous_iff_continuousAt.2 fun x => ?_, hu0, fun x hx => ?_⟩
    · have h' := (hι.continuousWithinAt_ambient_iff (p := id) (u := u) (s := univ) (z := x)
        continuousWithinAt_id).1 hu.continuousWithinAt
      rwa [continuousWithinAt_univ] at h'
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact absurd hx (notMem_empty x)
  · exact Quotient.sound (hdef.symm.homologous hι)
  · exact isCanonicalFieldOn_moveTriangulation hT hp h fun x hx => hue x hx

end EulerVect
