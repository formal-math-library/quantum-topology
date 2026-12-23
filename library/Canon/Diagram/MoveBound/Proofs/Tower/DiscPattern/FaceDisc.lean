/-
A disc with its rim in the open part of marked faces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Main
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.FaceInterior
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.FlatDisc
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport

/-!
# A disc with its rim in the open part of marked faces

A loop of the open part of marked faces that is null in a listed manifold and not in the faces
gives, by the loop theorem, a circle of the open part with the same two properties.  If that
circle is not null in the boundary, the bounded disc off the lines outside the open part has its
rim in the open part, as a rim beside it would lie in one open triangle.

## Main results

* `LowDimensionalTopology.Tower.exists_disc_in_faceInterior`: the bounded disc.
* `LowDimensionalTopology.Tower.exists_disc_or_null_rim`: the disc or a circle null in the boundary.

This file contains auxiliary lemmas only.
-/

open Set Filter Function Topology Metric Canon Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Canon.TriangleSurface
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {G : Finset (Finset (Fin (d.1 + 1)))}

/-- A point of the boundary is supported in three labels on which the boundary holds all weights. -/
theorem exists_face_of_mem_boundary
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d)) {p : tetrahedraSpace d}
    (hp : p ∈ manifoldBoundary 3 (tetrahedraSpace d)) :
    ∃ S : Finset (Fin (d.1 + 1)), S.card = 3 ∧
      (∀ i, (p : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ S) ∧
      ∀ v ∈ stdSimplex ℝ (Fin (d.1 + 1)), (∀ i, v i ≠ 0 → i ∈ S) →
        ∃ q ∈ manifoldBoundary 3 (tetrahedraSpace d), (q : Fin (d.1 + 1) → ℝ) = v := by
  classical
  set K := spanComplex (memberSets d)
  have hsp : K.space = tetrahedraSpace d := space_spanComplex_members
  have hX : IsPLManifoldSet 3 K.space := hsp ▸ isPLManifoldSet_tetrahedraSpace hM
  have hbd : plBoundary 3 K.space =
      Subtype.val '' manifoldBoundary 3 (tetrahedraSpace d) := by
    rw [hsp, plBoundary_tetrahedraSpace hM]
  have hpb : (p : Fin (d.1 + 1) → ℝ) ∈ plBoundary 3 K.space := hbd ▸ mem_image_of_mem _ hp
  obtain ⟨s, hs, hps⟩ := exists_face_mem_openFace K hpb.1
  obtain ⟨t, ht, hst⟩ := exists_boundaryTriangle_superset finite_faces_spanComplex hX hs hps hpb
  obtain ⟨htK, ht3, -⟩ := (mem_boundaryTriangles_topFaces finite_faces_spanComplex).1 ht
  obtain ⟨S, -, rfl⟩ := htK
  refine ⟨S, (Finset.card_map _).symm.trans ht3, fun i hi => ?_, fun v hv hvS => ?_⟩
  · have hpS : (p : Fin (d.1 + 1) → ℝ) ∈ closedSimplex S := convexHull_map_unitVertex S ▸
      convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hps)
    exact by_contra fun h => hi (hpS.2 i h)
  · obtain ⟨q, hq, hqv⟩ := hbd.subset (convexHull_subset_plBoundary finite_faces_spanComplex hX ht
      (by
        rw [convexHull_map_unitVertex]
        exact ⟨hv, fun i hi => not_not.1 fun h => hi (hvS i h)⟩))
    exact ⟨q, hq, hqv⟩

/-- A point of the boundary lies in the open part when one with a smaller support does. -/
theorem mem_faceInterior_of_support_le
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d)) {p q : tetrahedraSpace d}
    (hp : (p : Fin (d.1 + 1) → ℝ) ∈ faceInterior d G)
    (hq : q ∈ manifoldBoundary 3 (tetrahedraSpace d))
    (hle : ∀ i, (p : Fin (d.1 + 1) → ℝ) i ≠ 0 → (q : Fin (d.1 + 1) → ℝ) i ≠ 0) :
    (q : Fin (d.1 + 1) → ℝ) ∈ faceInterior d G := by
  classical
  obtain ⟨p', ⟨hpS, hnhd⟩, hpe⟩ := hp
  obtain rfl : p' = p := Subtype.ext hpe
  have hall : ∀ r ∈ manifoldBoundary 3 (tetrahedraSpace d),
      (∀ i, (p' : Fin (d.1 + 1) → ℝ) i ≠ 0 → (r : Fin (d.1 + 1) → ℝ) i ≠ 0) →
      r ∈ scarSet d G := fun r hr hpr => by
    obtain ⟨S, hS3, hrS, hS⟩ := exists_face_of_mem_boundary hM hr
    have hsum : ∑ i ∈ S, (1 / 3 : ℝ) = 1 := by simp [hS3]
    let b : Fin (d.1 + 1) → ℝ := fun i => if i ∈ S then 1 / 3 else 0
    have hb : b ∈ stdSimplex ℝ (Fin (d.1 + 1)) :=
      ⟨fun i => by simp only [b]; split_ifs <;> norm_num,
        by simpa [b, Finset.sum_ite_mem] using hsum⟩
    have hp1 : (p' : Fin (d.1 + 1) → ℝ) ∈ stdSimplex ℝ (Fin (d.1 + 1)) := by
      obtain ⟨l, -, h, -⟩ := mem_iUnion₂.1 p'.2
      exact h
    let v : ℝ → Fin (d.1 + 1) → ℝ := fun t => (1 - t) • (p' : Fin (d.1 + 1) → ℝ) + t • b
    have hv : ∀ t ∈ Ioo (0 : ℝ) 1, v t ∈ stdSimplex ℝ (Fin (d.1 + 1)) ∧
        ∀ i, v t i ≠ 0 → i ∈ S := fun t ht =>
      ⟨(convex_stdSimplex ℝ _) hp1 hb (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t),
        fun i hi => by_contra fun hiS => hi (by
          have h0 : (p' : Fin (d.1 + 1) → ℝ) i = 0 :=
            not_not.1 fun h => hiS (hrS i (hpr i h))
          simp [v, b, h0, hiS])⟩
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnhd
    obtain ⟨U', hU', hUU⟩ := (mem_nhds_induced _ _ _).1 hU
    have hlim : Tendsto v (𝓝[>] 0) (𝓝 (p' : Fin (d.1 + 1) → ℝ)) := by
      have h : Continuous v := by fun_prop
      simpa [v] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, htU, ht⟩ := ((hlim.eventually hU').and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨z, hz, hzv⟩ := hS _ (hv t ht).1 (hv t ht).2
    obtain ⟨g, hg, hgz⟩ := hUsub ⟨hUU (by rw [mem_preimage, hzv]; exact htU), hz⟩
    refine ⟨g, hg, fun i hi => hgz i ?_⟩
    rw [hzv]
    have h1 : (1 - t) * (p' : Fin (d.1 + 1) → ℝ) i ≥ 0 :=
      mul_nonneg (sub_nonneg.2 ht.2.le) (hp1.1 i)
    have h2 : 0 < t * (1 / 3 : ℝ) := mul_pos ht.1 (by norm_num)
    simp only [v, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos (hrS i hi)]
    linarith
  refine ⟨q, ⟨hall q hq hle, ?_⟩, rfl⟩
  have hpos : ∀ i, (q : Fin (d.1 + 1) → ℝ) i ≠ 0 →
      ∀ᶠ r : tetrahedraSpace d in 𝓝 q, (r : Fin (d.1 + 1) → ℝ) i ≠ 0 := fun i hi =>
    ((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually_ne hi
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_imp_distrib_left.2
      (hpos i)), self_mem_nhdsWithin] with r hr hrb
  exact hall r hrb fun i hi => hr i (hle i hi)

open scoped Classical in
/-- **A bounded disc with rim in the open part.** -/
theorem exists_disc_in_faceInterior (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    (hbd : scarSet d G ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    {γ : C(Circle, manifoldBoundary 3 (tetrahedraSpace d))}
    (hγG : ∀ t, ((γ t).1 : Fin (d.1 + 1) → ℝ) ∈ faceInterior d G)
    (hγ : ¬ γ.Nullhomotopic)
    (hnull : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 (tetrahedraSpace d), tetrahedraSpace d)).comp γ).Nullhomotopic) :
    ∃ (j : (Fin 2 → ℝ) → Fin (d.1 + 1) → ℝ) (m : ℕ)
      (Q : Fin m → Fin 4 → Fin (d.1 + 1) → ℝ),
      IsPLDiscIn (tetrahedraSpace d) (faceInterior d G) j ∧
      IsEssential (faceInterior d G)
        (⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
          C(faceInterior d G, Subtype.val '' scarSet d G)) (j '' plSphere 1) ∧
      j '' plBall 2 = ⋃ i, convexHull ℝ (range (Q i)) ∧
      m ≤ (tetraList d).length * (7 * 2 ^ (20 * ((tetraList d).length + 1)) * 200 ^ 12) := by
  -- the lines in the boundary outside the open part
  let z : List (ℕ × ℕ) :=
    ((Finset.univ.filter fun ab : Fin (d.1 + 1) × Fin (d.1 + 1) =>
      ∀ q : tetrahedraSpace d, (∀ i, (q : Fin (d.1 + 1) → ℝ) i ≠ 0 → i = ab.1 ∨ i = ab.2) →
        q ∈ manifoldBoundary 3 (tetrahedraSpace d) ∧
          (q : Fin (d.1 + 1) → ℝ) ∉ faceInterior d G).toList).map fun ab => ((ab.1 : ℕ), (ab.2 : ℕ))
  have hline : ∀ q : tetrahedraSpace d, (q : Fin (d.1 + 1) → ℝ) ∈ avoidedLines (d.1 + 1) z →
      q ∈ manifoldBoundary 3 (tetrahedraSpace d) ∧
        (q : Fin (d.1 + 1) → ℝ) ∉ faceInterior d G := by
    rintro q ⟨ab, hab, hq⟩
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.1 hab
    exact (Finset.mem_filter.1 (Finset.mem_toList.1 hm)).2 q
      fun i hi => (hq i hi).imp Fin.ext Fin.ext
  obtain ⟨D, v, hD, hDv, hbound, hoff⟩ := exists_spanning_disc_off hd hX hno
    (fun q hq => (hline q hq).1) (fun t h => (hline _ h).2 (hγG t)) hγ hnull
  obtain ⟨V, y, φ, hV, hy, hle, hess, hsupp, himg⟩ := exists_bounded_flat_disc hd hX hD hDv hbound
  have hM := hX.1
  obtain ⟨-, -, -, c, -, hrange, hn⟩ := hD
  have hcD : ∀ t, (c t).1 ∈ D := fun t => hrange.subset ⟨t, rfl⟩
  -- the rim is in the open part
  have hrim : ∀ t, ((c t).1 : Fin (d.1 + 1) → ℝ) ∈ faceInterior d G := by
    intro t
    by_contra hout
    obtain ⟨S, hS3, hcS, hS⟩ := exists_face_of_mem_boundary hM (c t).2
    have hfull : ∀ r : manifoldBoundary 3 (tetrahedraSpace d), r.1 ∈ D →
        (r.1 : Fin (d.1 + 1) → ℝ) ∉ faceInterior d G →
        3 ≤ (Finset.univ.filter fun i => (r.1 : Fin (d.1 + 1) → ℝ) i ≠ 0).card := fun r hrD hr => by
      by_contra hlt
      set T := Finset.univ.filter fun i => (r.1 : Fin (d.1 + 1) → ℝ) i ≠ 0
      obtain ⟨a, b, hT⟩ : ∃ a b, T = {a, b} := by
        obtain ⟨i, hi⟩ : T.Nonempty := by
          obtain ⟨l, -, ⟨-, h1⟩, -⟩ := mem_iUnion₂.1 r.1.2
          by_contra hempty
          have h0 : ∀ i, (r.1 : Fin (d.1 + 1) → ℝ) i = 0 := fun i => not_not.1 fun hi =>
            hempty ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
          simp [h0] at h1
        interval_cases h : T.card
        · exact absurd (Finset.card_eq_zero.1 h) (Finset.ne_empty_of_mem hi)
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
          exact ⟨a, a, by simp [ha]⟩
        · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h
          exact ⟨a, b, hab⟩
      have hmem : ∀ i, (r.1 : Fin (d.1 + 1) → ℝ) i ≠ 0 ↔ i = a ∨ i = b := fun i => by
        rw [← show i ∈ T ↔ (r.1 : Fin (d.1 + 1) → ℝ) i ≠ 0 by simp [T], hT]
        simp
      refine hoff r.1 hrD ⟨((a : ℕ), (b : ℕ)), List.mem_map.2 ⟨(a, b), Finset.mem_toList.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q hq => ?_⟩), rfl⟩,
        fun i hi => ((hmem i).1 hi).imp (congrArg Fin.val) (congrArg Fin.val)⟩
      obtain ⟨S', -, hrS, hS'⟩ := exists_face_of_mem_boundary hM r.2
      obtain ⟨l, -, hq1, -⟩ := mem_iUnion₂.1 q.2
      obtain ⟨q', hq', hqq⟩ := hS' _ hq1 fun i hi => hrS i ((hmem i).2 (hq i hi))
      obtain rfl : q' = q := Subtype.ext hqq
      exact ⟨hq', fun h => hr (mem_faceInterior_of_support_le hM h r.2
        fun i hi => (hmem i).2 (hq i hi))⟩
    set p := (c t).1
    have hpS : ∀ i, (p : Fin (d.1 + 1) → ℝ) i ≠ 0 ↔ i ∈ S := fun i => by
      have h : (Finset.univ.filter fun i => (p : Fin (d.1 + 1) → ℝ) i ≠ 0) = S :=
        Finset.eq_of_subset_of_card_le (fun i hi => hcS i (Finset.mem_filter.1 hi).2)
          (hS3.le.trans (hfull (c t) (hcD t) hout))
      rw [← h]
      simp
    let A := {s | ∀ i, ((c s).1 : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ S}
    have hcont : ∀ i, Continuous fun s => ((c s).1 : Fin (d.1 + 1) → ℝ) i := fun i =>
      (continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp c.continuous))
    have hclosed : IsClosed A := by
      have e : A = ⋂ i ∈ {i | i ∉ S}, {s | ((c s).1 : Fin (d.1 + 1) → ℝ) i = 0} := by
        ext s
        simp only [A, mem_iInter, mem_ofPred_eq]
        exact forall_congr' fun i => ⟨fun h hi => not_not.1 fun h' => hi (h h'),
          fun h hi => not_not.1 fun hi' => hi (h hi')⟩
      exact e ▸ isClosed_biInter fun i _ => isClosed_eq (hcont i) continuous_const
    have hopen : IsOpen A := by
      have e : A = ⋂ i ∈ S, {s | ((c s).1 : Fin (d.1 + 1) → ℝ) i ≠ 0} := by
        ext s
        simp only [A, mem_iInter, mem_ofPred_eq]
        refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
        · have hs : ((c s).1 : Fin (d.1 + 1) → ℝ) ∉ faceInterior d G := fun hin =>
            hout (mem_faceInterior_of_support_le hM hin (c t).2 fun i hi => (hpS i).2 (h i hi))
          have heq := Finset.eq_of_subset_of_card_le
            (s := Finset.univ.filter fun i => ((c s).1 : Fin (d.1 + 1) → ℝ) i ≠ 0) (t := S)
            (fun i hi => h i (Finset.mem_filter.1 hi).2) (hS3.le.trans (hfull (c s) (hcD s) hs))
          rw [← heq] at hi
          exact (Finset.mem_filter.1 hi).2
        · obtain ⟨S', hS', hsub, -⟩ := exists_face_of_mem_boundary hM (c s).2
          rw [Finset.eq_of_subset_of_card_le (fun j hj => hsub j (h j hj)) (hS'.le.trans hS3.ge)]
          exact hsub i hi
      exact e ▸ isOpen_biInter_finset fun i _ => isOpen_ne_fun (hcont i) continuous_const
    have : ConnectedSpace Circle := inferInstance
    have huniv : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t, hcS⟩
    -- so it is null along segments
    let w : I × Circle → Fin (d.1 + 1) → ℝ := fun q =>
      (1 - (q.1 : ℝ)) • ((c q.2).1 : Fin (d.1 + 1) → ℝ) + (q.1 : ℝ) • p.1
    have hw : ∀ q, ∃ r ∈ manifoldBoundary 3 (tetrahedraSpace d),
        (r : Fin (d.1 + 1) → ℝ) = w q := fun q => by
      obtain ⟨_, -, h1, -⟩ := mem_iUnion₂.1 (c q.2).1.2
      obtain ⟨_, -, h2, -⟩ := mem_iUnion₂.1 p.2
      refine hS _ ((convex_stdSimplex ℝ _) h1 h2 (sub_nonneg.2 q.1.2.2) q.1.2.1
        (sub_add_cancel 1 _)) fun i hi => by_contra fun hiS => hi ?_
      have e1 : ((c q.2).1 : Fin (d.1 + 1) → ℝ) i = 0 :=
        not_not.1 fun h => hiS ((huniv.symm.subset (mem_univ q.2) : q.2 ∈ A) i h)
      have e2 : (p : Fin (d.1 + 1) → ℝ) i = 0 := not_not.1 fun h => hiS (hcS i h)
      simp [w, e1, e2]
    choose r hr hre using hw
    have hrc : Continuous r :=
      IsInducing.subtypeVal.continuous_iff.2 ((show Continuous w by fun_prop).congr fun q =>
        (hre q).symm)
    exact hn ⟨c t, ⟨{
      toFun := fun q => ⟨r q, hr q⟩
      continuous_toFun := hrc.subtype_mk _
      map_zero_left := fun s => Subtype.ext (Subtype.ext (by simp [hre, w]))
      map_one_left := fun s => Subtype.ext (Subtype.ext (by simp [hre, w, p])) }⟩⟩
  -- carried to the flat disc
  have hφb : ∀ q, φ q ∈ manifoldBoundary 3 (tetrahedraSpace d) ↔
      q ∈ manifoldBoundary 3 (tetrahedraSpace d) := fun q =>
    (OpenPartialHomeomorph.mem_manifoldBoundary_iff φ.toOpenPartialHomeomorph (mem_univ q)).symm
  have hφI : ∀ t, (φ (c t).1 : Fin (d.1 + 1) → ℝ) ∈ faceInterior d G := fun t =>
    mem_faceInterior_of_support_le hM (hrim t) ((hφb _).2 (c t).2)
      fun i hi => fun h => hi ((hsupp _ i).1 h)
  obtain ⟨j, m, Q, hj, hjr, hQ, hm⟩ := exists_isPLDiscIn_of_flat hM
    (fun t v hv => (iUnion_placeMap_eq_space hd hV).subset (mem_iUnion_of_mem t ⟨v, hv, rfl⟩))
    hle hess.1 (R := faceInterior d G) fun q hq hqb => by
      obtain ⟨x, hx, rfl⟩ := himg.subset hq
      obtain ⟨t, ht⟩ := hrange.superset (show (⟨x, (hφb x).1 hqb⟩ :
        manifoldBoundary 3 (tetrahedraSpace d)) ∈ Subtype.val ⁻¹' D from hx)
      rw [show x = (c t).1 from congrArg Subtype.val ht.symm]
      exact hφI t
  refine ⟨j, m, Q, hj, ⟨hj.rim_subset, fun hnullj => hn ?_⟩, hQ, by simpa using hm⟩
  have hsb : ∀ q : Subtype.val '' scarSet d G,
      (⟨q.1, image_val_subset q.2⟩ : tetrahedraSpace d) ∈
        manifoldBoundary 3 (tetrahedraSpace d) := fun ⟨_, _, hq, he⟩ => by
    subst he
    exact hbd hq
  let back : C(Subtype.val '' scarSet d G, manifoldBoundary 3 (tetrahedraSpace d)) :=
    ⟨fun q => ⟨φ.symm ⟨q.1, image_val_subset q.2⟩,
      (hφb _).1 (by rw [φ.apply_symm_apply]; exact hsb q)⟩,
      Continuous.subtype_mk (φ.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        _)) _⟩
  let toRim : C(Circle, j '' plSphere 1) :=
    ⟨fun t => ⟨(φ (c t).1 : Fin (d.1 + 1) → ℝ), hjr.superset ⟨_, ⟨himg.superset
      (mem_image_of_mem φ (hcD t)), (hφb _).2 (c t).2⟩, rfl⟩⟩,
      (continuous_subtype_val.comp (φ.continuous.comp
        (continuous_subtype_val.comp c.continuous))).subtype_mk _⟩
  have h := (hnullj.comp_left toRim).comp_right back
  convert h using 1
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  exact (φ.symm_apply_apply _).symm

open scoped Classical in
/-- **The disc or a null circle.**  A loop of the open part null in the manifold and not in the
faces gives the bounded disc or a circle of the open part null in the boundary and not in the
faces. -/
theorem exists_disc_or_null_rim (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    (hbd : scarSet d G ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    (γ : C(Circle, faceInterior d G))
    (hess : ¬ ((⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
      C(faceInterior d G, Subtype.val '' scarSet d G)).comp γ).Nullhomotopic)
    (hnull : ((⟨inclusion faceInterior_subset_space, continuous_inclusion _⟩ :
      C(faceInterior d G, tetrahedraSpace d)).comp γ).Nullhomotopic) :
    (∃ (j : (Fin 2 → ℝ) → Fin (d.1 + 1) → ℝ) (m : ℕ)
      (Q : Fin m → Fin 4 → Fin (d.1 + 1) → ℝ),
      IsPLDiscIn (tetrahedraSpace d) (faceInterior d G) j ∧
      IsEssential (faceInterior d G)
        (⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
          C(faceInterior d G, Subtype.val '' scarSet d G)) (j '' plSphere 1) ∧
      j '' plBall 2 = ⋃ i, convexHull ℝ (range (Q i)) ∧
      m ≤ (tetraList d).length * (7 * 2 ^ (20 * ((tetraList d).length + 1)) * 200 ^ 12)) ∨
    ∃ c : C(Circle, faceInterior d G), IsEmbedding c ∧
      ¬ ((⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
        C(faceInterior d G, Subtype.val '' scarSet d G)).comp c).Nullhomotopic ∧
      ∃ c' : C(Circle, manifoldBoundary 3 (tetrahedraSpace d)),
        (∀ t, ((c' t).1 : Fin (d.1 + 1) → ℝ) = c t) ∧ c'.Nullhomotopic := by
  set K := spanComplex (memberSets d)
  have hsp : K.space = tetrahedraSpace d := space_spanComplex_members
  have hKX : IsPLManifoldSet 3 K.space := hsp ▸ isPLManifoldSet_tetrahedraSpace hX.1
  obtain ⟨U, hU, hIU⟩ := exists_isOpen_faceInterior hbd
  have hR : plBoundary 3 K.space ∩ U = faceInterior d G := by
    rw [hIU, hsp, plBoundary_tetrahedraSpace hX.1]
  -- the singular disc
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hnull
  obtain ⟨e, he, hes⟩ := exists_homeomorph_disc_plBall
  have hback : ∀ q ∈ plBall 2, e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun q hq => by
      obtain ⟨p, hp, rfl⟩ := he.symm ▸ hq
      rwa [e.symm_apply_apply]
  let f : (Fin 2 → ℝ) → Fin (d.1 + 1) → ℝ := fun q =>
    if h : e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then
      (F ⟨e.symm q, h⟩).1 else 0
  have hfeq : ∀ q (h : e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      f q = (F ⟨e.symm q, h⟩).1 := fun q h => dif_pos h
  have hf : ContinuousOn f (plBall 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (F.continuous.comp
      ((e.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun q : plBall 2 => hback q q.2))).congr fun q => (hfeq q (hback q q.2)).symm
  have hfX : MapsTo f (plBall 2) K.space := fun q hq => by
    rw [hfeq q (hback q hq), hsp]
    exact Subtype.coe_prop _
  have hsph : ∀ z : Circle, e (Complex.orthonormalBasisOneI.repr (z : ℂ)) ∈ plSphere 1 :=
    fun z => hes ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z)))
  let κ : C(Circle, plSphere 1) := ⟨fun z => ⟨_, hsph z⟩, by fun_prop⟩
  have hκs : Surjective κ := fun q => by
    obtain ⟨p, hp, hpq⟩ := hes.symm.subset q.2
    exact ⟨⟨Complex.orthonormalBasisOneI.repr.symm p, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ p).trans (mem_sphere_zero_iff_norm.1 hp))⟩,
      Subtype.ext ((congrArg e (Complex.orthonormalBasisOneI.repr.apply_symm_apply p)).trans hpq)⟩
  have hκi : Injective κ := fun a b h => Subtype.ext
    (Complex.orthonormalBasisOneI.repr.injective (e.injective (congrArg Subtype.val h :)))
  have hfκ : ∀ z : Circle, f (κ z) = (γ z : Fin (d.1 + 1) → ℝ) := fun z => by
    rw [hfeq _ (hback _ (plSphere_subset_plBall 1 (κ z).2))]
    simp only [κ, ContinuousMap.coe_mk, e.symm_apply_apply]
    rw [hF]
    rfl
  have hfrim : MapsTo f (plSphere 1) (plBoundary 3 K.space ∩ U) := fun q hq => by
    obtain ⟨z, hz⟩ := hκs ⟨q, hq⟩
    rw [show q = κ z from (congrArg Subtype.val hz).symm, hfκ, hR]
    exact (γ z).2
  obtain ⟨g, hg, hgX, hseg⟩ :=
    exists_piecewiseAffine_singular_disc finite_faces_spanComplex hKX hU hf hfX hfrim
  have hgrim : ∀ w : plSphere 1, g w ∈ plBoundary 3 K.space ∩ U := fun w =>
    hseg w w.2 (right_mem_segment ℝ _ _)
  let ρ : C((plBoundary 3 K.space ∩ U : Set _), Subtype.val '' scarSet d G) :=
    ⟨inclusion (hR.subset.trans faceInterior_subset), continuous_inclusion _⟩
  obtain ⟨j, hj, hjR, hjess⟩ := exists_isPLDiscIn_isEssential finite_faces_spanComplex hKX hU ρ hg
    hgX hgrim fun δ hδ hδnull => by
      refine hess ?_
      obtain ⟨y, hy⟩ := hδnull.comp_left κ
      refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
      have hcseg : ∀ q : I × Circle,
          (1 - (q.1 : ℝ)) • f (κ q.2) + (q.1 : ℝ) • g (κ q.2) ∈ Subtype.val '' scarSet d G :=
        fun q => faceInterior_subset (hR.subset
          (hseg _ (κ q.2).2 ⟨_, _, by linarith [q.1.2.2], q.1.2.1, by ring, rfl⟩))
      have hcf : Continuous fun q : I × Circle => f (κ q.2) :=
        (hf.mono (plSphere_subset_plBall 1)).domRestrict.comp (κ.continuous.comp continuous_snd)
      have hcg : Continuous fun q : I × Circle => g (κ q.2) :=
        (hg.1.mono (plSphere_subset_plBall 1)).domRestrict.comp (κ.continuous.comp continuous_snd)
      exact ⟨{
        toFun := fun q => ⟨_, hcseg q⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hcf).add
            ((continuous_subtype_val.comp continuous_fst).smul hcg)) _
        map_zero_left := fun z => Subtype.ext (by simp [hfκ z])
        map_one_left := fun z => by
          show _ = δ (κ z)
          rw [hδ]
          exact Subtype.ext (by simp [ρ]) }⟩
  -- the rim as a circle
  have hcI : ∀ z, j (κ z) ∈ faceInterior d G := fun z =>
    hR.subset (hjR (mem_image_of_mem j (κ z).2))
  let c : C(Circle, faceInterior d G) := ⟨fun z => ⟨j (κ z), hcI z⟩,
    ((hj.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)).domRestrict.comp
      κ.continuous).subtype_mk _⟩
  have hci : Injective c := fun a b h => hκi (Subtype.ext (hj.injOn
    (plSphere_subset_plBall 1 (κ a).2) (plSphere_subset_plBall 1 (κ b).2)
    (congrArg Subtype.val h)))
  have hc : IsEmbedding c := (c.continuous.isClosedEmbedding hci).isEmbedding
  have hcess : ¬ ((⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
      C(faceInterior d G, Subtype.val '' scarSet d G)).comp c).Nullhomotopic := fun hn => by
    refine hjess ?_
    let r : plSphere 1 ≃ₜ j '' plSphere 1 :=
      have : CompactSpace (plSphere 1) :=
        isCompact_iff_compactSpace.1 (hes ▸ (isCompact_sphere _ _).image e.continuous)
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn j (plSphere 1)
          (hj.injOn.mono (plSphere_subset_plBall 1)))
        (((hj.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)).domRestrict).subtype_mk _)
    let κ' : Circle ≃ₜ plSphere 1 := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective κ ⟨hκi, hκs⟩) κ.continuous
    convert hn.comp_left ((κ'.symm : C(plSphere 1, Circle)).comp
      (r.symm : C(j '' plSphere 1, plSphere 1))) using 1
    refine ContinuousMap.ext fun q => Subtype.ext ?_
    show (q : Fin (d.1 + 1) → ℝ) = j (κ (κ'.symm (r.symm q)))
    rw [show κ (κ'.symm (r.symm q)) = r.symm q from κ'.apply_symm_apply _]
    exact (congrArg Subtype.val (r.apply_symm_apply q)).symm
  let c' : C(Circle, manifoldBoundary 3 (tetrahedraSpace d)) :=
    ⟨fun z => ⟨⟨c z, faceInterior_subset_space (c z).2⟩, by
      obtain ⟨q, hq, hqe⟩ := faceInterior_subset (c z).2
      exact (show q = ⟨_, _⟩ from Subtype.ext hqe) ▸ hbd hq⟩, by fun_prop⟩
  by_cases hc' : c'.Nullhomotopic
  · exact Or.inr ⟨c, hc, hcess, c', fun _ => rfl, hc'⟩
  refine Or.inl (exists_disc_in_faceInterior hd hX hno hbd (fun z => (c z).2) hc' ?_)
  -- the rim dies in the disc
  have : ContractibleSpace (plBall 2) :=
    (convex_plBall 2).contractibleSpace ⟨0, by simp [plBall]⟩
  let J : C(plBall 2, tetrahedraSpace d) :=
    ⟨fun q => ⟨j q, hsp.subset (hj.mapsTo q.2)⟩,
      (continuousOn_iff_continuous_domRestrict.1 hj.isPiecewiseAffineOn.1).subtype_mk _⟩
  let ι : C(Circle, plBall 2) := ⟨fun z => ⟨κ z, plSphere_subset_plBall 1 (κ z).2⟩, by fun_prop⟩
  exact ((id_nullhomotopic (plBall 2)).comp_right J).comp_left ι

end LowDimensionalTopology.Tower
