import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Comparison
import Canon.Lemmas.Triangulation.GeometricComplex

/-!
# Naturality of comparisons

A map of spaces that takes a triangulation into another by a strictly increasing renumbering of
the vertices, with the same barycentric coordinates, takes nearest vertices to nearest vertices.
So the chains of simplices are carried along and comparisons commute with the map, exactly: the
case in use is a copy of a space in its double.

## Main definitions

* `SpineCalculus.Singular.LocalSystem.comap`, `SpineCalculus.Singular.IsRenumberingOver`

## Main results

* `SpineCalculus.Singular.toSingular_eq_comp`
* `SpineCalculus.Singular.LocalSystem.comparison_mapDomain`
-/

noncomputable section

namespace SpineCalculus.Singular

open SingularSubdivision TupleComplex AbstractSimplicialComplex

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R : Type*} [CommRing R]
  {V : Type*} [AddCommGroup V] [Module R V] {k : ℕ}

/-- The coordinates in `D` of the image of a point are its coordinates in `T`, renumbered. -/
def IsRenumberingOver (T : TriangulationB X) (D : TriangulationB Y)
    (e : Fin T.numVertices ↪o Fin D.numVertices) (h : C(X, Y)) : Prop :=
  ∀ x, coords D (h x) = TriangulationB.extendZero e.toEmbedding (coords T x)

/-- Renumbering of coordinates as a linear map. -/
def extendLinear {m n : ℕ} (f : Fin m ↪ Fin n) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := TriangulationB.extendZero f
  map_add' x y := funext fun l => by
    simp only [TriangulationB.extendZero, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' a x := funext fun l => by
    simp only [TriangulationB.extendZero, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- A renumbered basis vector. -/
theorem extendLinear_single {m n : ℕ} (f : Fin m ↪ Fin n) (i : Fin m) :
    extendLinear f (Pi.single i 1) = Pi.single (f i) 1 := by
  funext l
  by_cases hl : ∃ j, f j = l
  · obtain ⟨j, rfl⟩ := hl
    exact (TriangulationB.extendZero_apply f _ j).trans
      (by simp [Pi.single_apply, f.injective.eq_iff])
  · refine (TriangulationB.extendZero_of_notMem f _ fun j hj => hl ⟨j, hj⟩).trans ?_
    simp [fun j => Ne.symm (not_exists.1 hl j)]

/-- A renumbering whose homeomorphisms agree on extended coordinates is one over the map. -/
theorem isRenumberingOver_of_toHomeomorph {T : TriangulationB X} {D : TriangulationB Y}
    {e : Fin T.numVertices ↪o Fin D.numVertices} {h : C(X, Y)}
    (he : ∀ s ∈ T.faces, s.map e.toEmbedding ∈ D.faces)
    (hf : ∀ (y : ↥T.complex.stdRealization) (z : ↥D.complex.stdRealization),
      (z : Fin D.numVertices → ℝ) = TriangulationB.extendZero e.toEmbedding y →
        D.toHomeomorph z = h (T.toHomeomorph y)) : IsRenumberingOver T D e h := fun x => by
  obtain ⟨s, hs, hxs⟩ := exists_coords_mem_closedFace T x
  have hz : TriangulationB.extendZero e.toEmbedding (coords T x) ∈ D.complex.stdRealization :=
    closedFace_subset_realization D.complex (he s hs)
      (by rw [← TriangulationB.extendZero_image_closedFace]; exact ⟨_, hxs, rfl⟩)
  have h1 := hf (T.toHomeomorph.symm x) ⟨_, hz⟩ rfl
  rw [Homeomorph.apply_symm_apply] at h1
  rw [← h1, coords_toHomeomorph]

variable {T : TriangulationB X} {D : TriangulationB Y} {e : Fin T.numVertices ↪o Fin D.numVertices}
  {h : C(X, Y)}

/-- A simplex with renumbered vertices is the image of the simplex. -/
theorem toSingular_eq_comp (hf : IsRenumberingOver T D e h) {s : T.Simplex k} {s' : D.Simplex k}
    (hs : ∀ i, s'.vertex i = e (s.vertex i)) :
    (s'.toSingular : C(Splx k, Y)) = h.comp s.toSingular :=
  ContinuousMap.ext fun p => coords_injective D <| by
    rw [ContinuousMap.comp_apply, coords_toSingular, hf, coords_toSingular]
    refine (Eq.trans (map_sum (extendLinear e.toEmbedding) _ _) ?_).symm
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, extendLinear_single, hs]; rfl

/-- Nearest vertices are carried along. -/
theorem near_map (hf : IsRenumberingOver T D e h) (x : X) : near D (h x) = e (near T x) := by
  have hval : ∀ j, coords D (h x) (e j) = coords T x j := fun j => by
    rw [hf]
    exact TriangulationB.extendZero_apply e.toEmbedding _ j
  have hout : ∀ l, (∀ j, e j ≠ l) → coords D (h x) l = 0 := fun l hl => by
    rw [hf]
    exact TriangulationB.extendZero_of_notMem e.toEmbedding _ hl
  refine le_antisymm (near_le D fun l => ?_) ?_
  · rw [hval]
    by_cases hl : ∃ j, e j = l
    · obtain ⟨j, rfl⟩ := hl
      rw [hval]
      exact coords_le_near T x j
    · rw [hout l fun j hj => hl ⟨j, hj⟩]
      exact (coords_mem_stdSimplex T x).1 _
  · obtain ⟨j, hj⟩ : ∃ j, e j = near D (h x) := by
      by_contra hne
      have h1 := one_le_mul_near D (h x)
      rw [hout _ (not_exists.1 hne), mul_zero] at h1
      linarith
    rw [← hj]
    exact e.monotone (near_le T fun l => by
      rw [← hval, ← hval, hj]
      exact coords_le_near D (h x) _)

/-- Small simplices are carried to small simplices. -/
theorem isSmall_comp (hf : IsRenumberingOver T D e h) {σ : C(Splx k, X)}
    (hσ : IsSmall (nearSets T) σ) : IsSmall (nearSets D) (h.comp σ) := by
  obtain ⟨U, hU, hσU⟩ := hσ
  refine ⟨h '' U, ?_, by rintro _ ⟨p, rfl⟩; exact ⟨_, hσU ⟨p, rfl⟩, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [near_map hf, hf]
  exact fun h0 => hU x hx y hy ((TriangulationB.extendZero_apply e.toEmbedding _ _).symm.trans h0)

/-- The nearest vertices of the image of a simplex. -/
theorem nearTuple_comp (hf : IsRenumberingOver T D e h) (σ : C(Splx k, X)) :
    nearTuple D (h.comp σ) = e ∘ nearTuple T σ :=
  funext fun _ => near_map hf _

/-- The straight homotopy is carried along. -/
theorem straighten_comp (hf : IsRenumberingOver T D e h) {σ : C(Splx k, X)}
    (hσ : IsSmall (nearSets T) σ) :
    straighten D k (h.comp σ) = h.comp (straighten T k σ) := by
  refine ContinuousMap.ext fun q => coords_injective D ?_
  rw [coords_straighten D (isSmall_comp hf hσ), ContinuousMap.comp_apply, hf,
    coords_straighten T hσ]
  show _ = extendLinear e.toEmbedding _
  simp only [straightCoords, ContinuousMap.coe_mk, ContinuousMap.comp_apply, map_add, map_smul,
    map_sum, extendLinear_single, nearTuple_comp hf, Function.comp_apply]
  rw [show coords D (h (σ (prismCoords k q).1)) = _ from hf _]
  rfl

/-- The straight simplex on vertices of a closed simplex is carried along. -/
theorem cornerSimplex_comp (hf : IsRenumberingOver T D e h) {S : T.faces} {S' : D.faces}
    {w : Fin (k + 1) → Fin T.numVertices} (hw : ∀ i, w i ∈ S.1) (hw' : ∀ i, e (w i) ∈ S'.1) :
    cornerSimplex D S' (e ∘ w) = h.comp (cornerSimplex T S w) :=
  ContinuousMap.ext fun p => coords_injective D <| by
    rw [ContinuousMap.comp_apply, coords_cornerSimplex D (w := e ∘ w) hw', hf,
      coords_cornerSimplex T hw]
    refine (Eq.trans (map_sum (extendLinear e.toEmbedding) _ _) ?_).symm
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, extendLinear_single]; rfl

namespace LocalSystem

variable (ℒ : LocalSystem R V Y)

/-- The local system pulled back along a map. -/
def comap (h : C(X, Y)) : LocalSystem R V X where
  val σ := ℒ.val (h.comp σ)
  val_triangle σ := by simp only [← ContinuousMap.comp_assoc, ℒ.val_triangle]

/-- The transport between two vertices is that of their straight edge. -/
theorem cornerTransport_eq_val {Z : Type*} [TopologicalSpace Z] (ℒ : LocalSystem R V Z)
    (T : TriangulationB Z) (S : T.faces) (i j : Fin T.numVertices) :
    ℒ.cornerTransport T S i j = ℒ.val (cornerSimplex T S ![i, j]) := by
  refine congrArg ℒ.val (congrArg (faceMap T S).comp (congrArg _ ?_))
  funext l
  fin_cases l <;> rfl

/-- The chains of the image. -/
def mapChains (h : C(X, Y)) (k : ℕ) : Chains X V k →ₗ[R] Chains Y V k :=
  Finsupp.lmapDomain V R fun σ => h.comp σ

/-- The image of one simplex. -/
theorem mapChains_single (σ : C(Splx k, X)) (u : V) :
    mapChains (R := R) h k (Finsupp.single σ u) = Finsupp.single (h.comp σ) u :=
  Finsupp.mapDomain_single

/-- Realisations are carried along. -/
theorem mapChains_realize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) (σ : C(s, X)) (b : s) (c : Chain s (k + 1)) (u : V) :
    mapChains (R := R) h k ((ℒ.comap h).realize hs σ b k c u) =
      ℒ.realize hs (h.comp σ) b k c u := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single w a =>
    rw [← Finsupp.smul_single_one w a]
    simp only [map_zsmul, LinearMap.smul_apply, realize_single, mapChains_single,
      ContinuousMap.comp_assoc]
    rfl

/-- Subdivision is carried along. -/
theorem mapChains_subdiv (x : Chains X V k) :
    mapChains (R := R) h k ((ℒ.comap h).subdiv k x) = ℒ.subdiv k (mapChains (R := R) h k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ u =>
    rw [mapChains_single, subdiv, subdiv, extend_single, extend_single, mapChains_realize]

/-- Iterated subdivision is carried along. -/
theorem mapChains_iterate_subdiv (N : ℕ) (x : Chains X V k) :
    mapChains (R := R) h k (((ℒ.comap h).subdiv k ^ N) x) =
      (ℒ.subdiv k ^ N) (mapChains (R := R) h k x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, mapChains_subdiv, ih]

/-- Straightening is carried along. -/
theorem retract_mapChains (hf : IsRenumberingOver T D e h) (c : T.Simplex k → D.Simplex k)
    (hc : ∀ s, (c s).1 = s.1.map e.toEmbedding) {x : Chains X V k}
    (hx : x ∈ chainsIn R V (nearSets T) k) :
    ℒ.retract D k (mapChains (R := R) h k x) =
      Finsupp.lmapDomain V R c ((ℒ.comap h).retract T k x) := by
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hs := hx hσ
  have hs' := isSmall_comp hf hs
  rw [mapChains_single, retract, retract, Finsupp.lsum_single, Finsupp.lsum_single]
  by_cases hw : Function.Injective (nearTuple T σ)
  · have hw' : Function.Injective (nearTuple D (h.comp σ)) := by
      rw [nearTuple_comp hf]
      exact e.injective.comp hw
    rw [dif_pos ⟨hs', hw'⟩, dif_pos ⟨hs, hw⟩]
    have hmem : ∀ i, nearTuple T σ i ∈ (nearFace T hs).1 := nearTuple_mem_nearFace T hs
    have hmem' : ∀ i, e (nearTuple T σ i) ∈ (nearFace D hs').1 := fun i => by
      rw [show e (nearTuple T σ i) = nearTuple D (h.comp σ) i from
        (congrFun (nearTuple_comp hf σ) i).symm]
      exact nearTuple_mem_nearFace D hs' i
    have hsort : Tuple.sort (nearTuple D (h.comp σ)) = Tuple.sort (nearTuple T σ) := by
      refine Equiv.ext fun i => hw' (congrFun (?_ : nearTuple D (h.comp σ) ∘
        Tuple.sort (nearTuple D (h.comp σ)) =
          nearTuple D (h.comp σ) ∘ Tuple.sort (nearTuple T σ)) i)
      refine (Tuple.comp_sort_eq_comp_iff_monotone.2 ?_).symm
      rw [nearTuple_comp hf]
      exact e.monotone.comp (Tuple.monotone_sort (nearTuple T σ))
    have htrack : ℒ.track D (h.comp σ) = (ℒ.comap h).track T σ := by
      rw [track, track, straighten_comp hf hs]
      exact congrArg ℒ.val (ContinuousMap.comp_assoc _ _ _)
    have hcorner : ∀ i j, ℒ.cornerTransport D (nearFace D hs') (e (nearTuple T σ i))
        (e (nearTuple T σ j)) =
        (ℒ.comap h).cornerTransport T (nearFace T hs) (nearTuple T σ i) (nearTuple T σ j) :=
      fun i j => by
        rw [cornerTransport_eq_val, cornerTransport_eq_val,
          show ![e (nearTuple T σ i), e (nearTuple T σ j)] =
              e ∘ ![nearTuple T σ i, nearTuple T σ j] by
            funext l; fin_cases l <;> rfl,
          cornerSimplex_comp hf (S := nearFace T hs)
            (fun l => by fin_cases l <;> exact hmem _)
            (fun l => by fin_cases l <;> exact hmem' _)]
        rfl
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, hsort, LinearMap.comp_apply,
      LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 2
    · refine Subtype.ext ?_
      rw [hc]
      show Finset.univ.image (nearTuple D (h.comp σ)) =
        (Finset.univ.image (nearTuple T σ)).map e.toEmbedding
      rw [nearTuple_comp hf, Finset.map_eq_image, Finset.image_image]
      rfl
    · simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, htrack]
      rw [congrFun (nearTuple_comp hf σ) 0,
        congrFun (nearTuple_comp hf σ) (Tuple.sort (nearTuple T σ) 0)]
      exact LinearEquiv.congr_fun (hcorner 0 (Tuple.sort (nearTuple T σ) 0)) _
  · have hw' : ¬Function.Injective (nearTuple D (h.comp σ)) := fun hi => hw fun a b hab => hi (by
      rw [congrFun (nearTuple_comp hf σ) a, congrFun (nearTuple_comp hf σ) b]
      exact congrArg e hab)
    rw [dif_neg fun h => hw' h.2, dif_neg fun h => hw h.2]
    simp

/-- **Naturality of comparisons.** Comparisons commute with the chains of simplices carried along
a map. -/
theorem comparison_mapDomain {T₀ : TriangulationB X} {D₀ : TriangulationB Y}
    (c₀ : T₀.Simplex k → D₀.Simplex k)
    (hc₀ : ∀ s, ((c₀ s).toSingular : C(Splx k, Y)) = h.comp s.toSingular)
    (hf : IsRenumberingOver T D e h) (c : T.Simplex k → D.Simplex k)
    (hc : ∀ s, (c s).1 = s.1.map e.toEmbedding) {N : ℕ}
    (hfine : (ℒ.comap h).IsFineFor T₀ T N) (x : T₀.Simplex k →₀ V) :
    ℒ.comparison D₀ D N k (Finsupp.lmapDomain V R c₀ x) =
      Finsupp.lmapDomain V R c ((ℒ.comap h).comparison T₀ T N k x) := by
  have hι : ofSimplices D₀ R V k (Finsupp.lmapDomain V R c₀ x) =
      mapChains (R := R) h k (ofSimplices T₀ R V k x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single s u =>
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ofSimplices_single,
        ofSimplices_single, mapChains_single, hc₀]
  simp only [comparison, LinearMap.comp_apply]
  rw [hι, ← mapChains_iterate_subdiv, ℒ.retract_mapChains hf c hc (hfine.mem _ x)]

end LocalSystem

end SpineCalculus.Singular
