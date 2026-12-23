import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.FirstClasses
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Simplicial
import Mathlib.Analysis.Convex.Contractible

/-!
# Parallel vectors on a subcomplex

Vectors at the vertices of a subcomplex that are parallel along its edges extend to all its points
by transport in the closed simplices, and the extension is parallel along every path in the
subcomplex: near a point the path stays in the star of the carrier of the point, which is star
shaped.  When the vectors fixed along one loop form a line, two such extensions on a path
connected set are proportional.

## Main results

* `SpineCalculus.Singular.LocalSystem.exists_parallel`: the extension.
* `SpineCalculus.Singular.LocalSystem.exists_smul_eq_of_parallel`: the proportionality.
-/

noncomputable section

namespace SpineCalculus.Singular

open SingularSubdivision AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
  [Module R V]

open Classical in
/-- The vertices of the least closed simplex that contains a point. -/
def supportFace (T : TriangulationB X) (x : X) : Finset (Fin T.numVertices) :=
  Finset.univ.filter fun i => coords T x i ≠ 0

/-- A point lies in a closed face exactly when this contains the least one. -/
theorem coords_mem_closedFace_iff (T : TriangulationB X) {x : X}
    {t : Finset (Fin T.numVertices)} :
    coords T x ∈ closedFace t ↔ supportFace T x ⊆ t := by
  constructor
  · intro h i hi
    simp only [supportFace, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mem_of_mem_closedFace_of_ne_zero h hi
  · refine fun h => ⟨coords_mem_stdSimplex T x, fun i hi => ?_⟩
    by_contra hne
    exact hi (h (by simp [supportFace, hne]))

/-- A point has a vertex with a positive coordinate. -/
theorem supportFace_nonempty (T : TriangulationB X) (x : X) : (supportFace T x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := (coords_mem_stdSimplex T x).2
  rw [Finset.sum_eq_zero fun i _ => by
    by_contra hne
    have : i ∈ supportFace T x := by simp [supportFace, hne]
    simp [h] at this] at h1
  exact zero_ne_one h1

/-- The least closed simplex of a point is a simplex. -/
theorem supportFace_mem (T : TriangulationB X) (x : X) : supportFace T x ∈ T.faces := by
  obtain ⟨t, ht, hx⟩ := exists_coords_mem_closedFace T x
  exact T.down_closed t ht _ ((coords_mem_closedFace_iff T).1 hx) (supportFace_nonempty T x)

/-- In a subcomplex the least closed simplex of a point lies in it. -/
theorem carrier_supportFace_subset (T : TriangulationB X) {A : Set X}
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t) {x : X} (hx : x ∈ A) :
    T.carrier (supportFace T x) ⊆ A := by
  obtain ⟨t, -, htA, hxt⟩ := hA x hx
  exact fun z hz => htA ((mem_carrier_iff T).2 (closedFace_mono
    ((coords_mem_closedFace_iff T).1 ((mem_carrier_iff T).1 hxt)) ((mem_carrier_iff T).1 hz)))

namespace LocalSystem

variable (ℒ : LocalSystem R V X)

/-- Segments of a closed simplex can be computed in a larger one. -/
theorem segment_faceIncl (T : TriangulationB X) {S S' : T.faces}
    (h : (S' : Finset (Fin T.numVertices)) ⊆ (S : Finset (Fin T.numVertices)))
    (P Q : closedFace (S' : Finset (Fin T.numVertices))) :
    ℒ.segment (convex_closedFace _) (faceMap T S') P Q =
      ℒ.segment (convex_closedFace _) (faceMap T S) (faceIncl T h P) (faceIncl T h Q) :=
  ℒ.segment_comp (convex_closedFace _) (isAffineBetween_faceIncl T h) (faceMap T S) P Q

/-- A path that stays in the star of the carrier of `y` transports like the straight way through
`y`. -/
theorem val_pathEdge_star (T : TriangulationB X) {a b : X} (p : Path a b) (y : X)
    (hp : ∀ s, supportFace T y ⊆ supportFace T (p s)) (Sa Sb : T.faces)
    (ha : coords T a ∈ closedFace (Sa : Finset (Fin T.numVertices)))
    (hb : coords T b ∈ closedFace (Sb : Finset (Fin T.numVertices)))
    (hya : coords T y ∈ closedFace (Sa : Finset (Fin T.numVertices)))
    (hyb : coords T y ∈ closedFace (Sb : Finset (Fin T.numVertices))) :
    ℒ.val (pathEdge p) =
      (ℒ.segment (convex_closedFace _) (faceMap T Sa) ⟨_, ha⟩ ⟨_, hya⟩).trans
        (ℒ.segment (convex_closedFace _) (faceMap T Sb) ⟨_, hyb⟩ ⟨_, hb⟩) := by
  let K : Set (Fin T.numVertices → ℝ) :=
    {z | ∃ t ∈ T.faces, coords T y ∈ closedFace t ∧ z ∈ closedFace t}
  have hK : StarConvex ℝ (coords T y) K := by
    rintro z ⟨t, ht, hyt, hzt⟩ c d hc hd hcd
    exact ⟨t, ht, hyt, convex_closedFace _ hyt hzt hc hd hcd⟩
  have : ContractibleSpace K := hK.contractibleSpace ⟨_, _, Sa.2, hya, hya⟩
  let f : C(K, X) :=
    { toFun := fun z => T.toHomeomorph ⟨z.1, let ⟨_, ht, _, hz⟩ := z.2
        closedFace_subset_realization T.complex ht hz⟩
      continuous_toFun := T.toHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have hf : ∀ x (h : coords T x ∈ K), f ⟨coords T x, h⟩ = x := fun x h =>
    coords_injective T (coords_toHomeomorph T _)
  have hmem : ∀ s, coords T (p s) ∈ K := fun s =>
    ⟨_, supportFace_mem T (p s), (coords_mem_closedFace_iff T).2 (hp s),
      (coords_mem_closedFace_iff T).2 subset_rfl⟩
  let q : Path (⟨_, Sa.1, Sa.2, hya, ha⟩ : K) ⟨_, Sb.1, Sb.2, hyb, hb⟩ :=
    { toFun := fun s => ⟨coords T (p s), hmem s⟩
      continuous_toFun := ((coords T).continuous.comp p.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let ia : C(closedFace (Sa : Finset (Fin T.numVertices)), K) :=
    ⟨fun z => ⟨z.1, Sa.1, Sa.2, hya, z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ib : C(closedFace (Sb : Finset (Fin T.numVertices)), K) :=
    ⟨fun z => ⟨z.1, Sb.1, Sb.2, hyb, z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let la : Path (⟨_, Sa.1, Sa.2, hya, ha⟩ : K) ⟨coords T y, Sa.1, Sa.2, hya, hya⟩ :=
    (edgeAsPath (ia.comp (affineIn (convex_closedFace _)
      ![(⟨_, ha⟩ : closedFace (Sa : Finset (Fin T.numVertices))), ⟨_, hya⟩]))).cast
      (congrArg ia (affineIn_vertex (convex_closedFace _)
        ![(⟨_, ha⟩ : closedFace (Sa : Finset (Fin T.numVertices))), ⟨_, hya⟩] 0)).symm
      (congrArg ia (affineIn_vertex (convex_closedFace _)
        ![(⟨_, ha⟩ : closedFace (Sa : Finset (Fin T.numVertices))), ⟨_, hya⟩] 1)).symm
  let lb : Path (⟨coords T y, Sa.1, Sa.2, hya, hya⟩ : K) ⟨_, Sb.1, Sb.2, hyb, hb⟩ :=
    (edgeAsPath (ib.comp (affineIn (convex_closedFace _)
      ![(⟨_, hyb⟩ : closedFace (Sb : Finset (Fin T.numVertices))), ⟨_, hb⟩]))).cast
      (congrArg ib (affineIn_vertex (convex_closedFace _)
        ![(⟨_, hyb⟩ : closedFace (Sb : Finset (Fin T.numVertices))), ⟨_, hb⟩] 0)).symm
      (congrArg ib (affineIn_vertex (convex_closedFace _)
        ![(⟨_, hyb⟩ : closedFace (Sb : Finset (Fin T.numVertices))), ⟨_, hb⟩] 1)).symm
  have hpe : pathEdge (q.map f.continuous) = pathEdge p :=
    ContinuousMap.ext fun z => hf (p _) _
  have hla : pathEdge (la.map f.continuous) = (faceMap T Sa).comp
      (affineIn (convex_closedFace _) ![(⟨_, ha⟩ : closedFace _), ⟨_, hya⟩]) :=
    ContinuousMap.ext fun z => by
      show f (ia (affineIn _ _ (stdSimplexHomeomorphUnitInterval.symm
        (stdSimplexHomeomorphUnitInterval z)))) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
  have hlb : pathEdge (lb.map f.continuous) = (faceMap T Sb).comp
      (affineIn (convex_closedFace _) ![(⟨_, hyb⟩ : closedFace _), ⟨_, hb⟩]) :=
    ContinuousMap.ext fun z => by
      show f (ib (affineIn _ _ (stdSimplexHomeomorphUnitInterval.symm
        (stdSimplexHomeomorphUnitInterval z)))) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
  have hh := ℒ.val_pathEdge_eq ((SimplyConnectedSpace.paths_homotopic q (la.trans lb)).map f)
  rw [hpe, Path.map_trans, ℒ.val_pathEdge_trans, hla, hlb] at hh
  exact hh

variable {T : TriangulationB X} {A : Set X}

/-- **Parallel vectors extend.**  Vectors at the vertices of a subcomplex that are parallel along
its edges extend to its points, parallel along all singular edges in it. -/
theorem exists_parallel (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    (u : Fin T.numVertices → V)
    (hu : ∀ a b, ∀ h : {a, b} ∈ T.faces, T.carrier {a, b} ⊆ A →
      ℒ.cornerTransport T ⟨_, h⟩ a b (u a) = u b) :
    ∃ P : X → V, (∀ a, T.vertex a ∈ A → P (T.vertex a) = u a) ∧
      ∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
        ℒ.val σ (P (σ (vertices 1 0))) = P (σ (vertices 1 1)) := by
  classical
  let F : X → T.faces := fun x => ⟨supportFace T x, supportFace_mem T x⟩
  let low : X → Fin T.numVertices := fun x =>
    (supportFace T x).min' (supportFace_nonempty T x)
  let P : X → V := fun x => ℒ.segment (convex_closedFace _) (faceMap T (F x))
    (corner T (F x) (low x)) ⟨coords T x, (coords_mem_closedFace_iff T).2 subset_rfl⟩ (u (low x))
  have hP : ∀ x ∈ A, ∀ (S : T.faces) (hS : coords T x ∈ closedFace (S : Finset (Fin T.numVertices)))
      (a : Fin T.numVertices), a ∈ supportFace T x →
      P x = ℒ.segment (convex_closedFace _) (faceMap T S) (corner T S a) ⟨coords T x, hS⟩
        (u a) := by
    intro x hx S hS a ha
    have hFS := (coords_mem_closedFace_iff T).1 hS
    have hlow : low x ∈ supportFace T x := Finset.min'_mem _ _
    have hsub : ({low x, a} : Finset _) ⊆ supportFace T x := by
      simp [Finset.insert_subset_iff, hlow, ha]
    have hface : {low x, a} ∈ T.faces :=
      T.down_closed _ (supportFace_mem T x) _ hsub (Finset.insert_nonempty _ _)
    have hpair := hu (low x) a hface fun z hz => carrier_supportFace_subset T hA hx
      ((mem_carrier_iff T).2 (closedFace_mono hsub ((mem_carrier_iff T).1 hz)))
    rw [cornerTransport, segment_faceIncl ℒ T (S := S) (S' := ⟨_, hface⟩) (hsub.trans hFS),
      faceIncl_corner T _ (by simp), faceIncl_corner T _ (by simp)] at hpair
    simp only [P]
    rw [segment_faceIncl ℒ T (S := S) (S' := F x) hFS, faceIncl_corner T _ hlow, ← hpair,
      segment_segment]
    rfl
  refine ⟨P, fun a ha => ?_, fun σ hσ => ?_⟩
  · have hc := coords_vertex T a
    have ha' : a ∈ supportFace T (T.vertex a) := by simp [supportFace, hc]
    rw [hP _ ha (F (T.vertex a)) ((coords_mem_closedFace_iff T).2 subset_rfl) a ha',
      show (⟨coords T (T.vertex a), (coords_mem_closedFace_iff T).2 subset_rfl⟩ :
        closedFace (F (T.vertex a) : Finset _)) = corner T (F (T.vertex a)) a from
        Subtype.ext (hc.trans (coe_corner T ha').symm), segment_self]
    rfl
  set p := edgeAsPath σ with hp
  have hpA : ∀ s, p s ∈ A := fun s => hσ ⟨_, rfl⟩
  obtain ⟨τ, hτ0, hτm, ⟨m, hτ1⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun t : unitInterval => {s | ∀ i, coords T (p t) i ≠ 0 → coords T (p s) i ≠ 0})
    (fun t => by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_ne_fun ((continuous_apply i).comp ((coords T).continuous.comp p.continuous))
          continuous_const)
    (fun s _ => Set.mem_iUnion.2 ⟨s, fun _ h => h⟩)
  have main : ∀ n, ℒ.val (pathEdge (p.subpath (τ 0) (τ n))) (P (p (τ 0))) = P (p (τ n)) := by
    intro n
    induction n with
    | zero => rw [Path.subpath_self, ℒ.val_pathEdge_refl]; rfl
    | succ n ih =>
      obtain ⟨t, ht⟩ := hτ n
      set y := p t
      have hy : ∀ s ∈ Set.Icc (τ n) (τ (n + 1)), supportFace T y ⊆ supportFace T (p s) :=
        fun s hs i hi => by
          simp only [supportFace, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ht hs i hi
      have hl := hy (τ n) ⟨le_rfl, hτm (Nat.le_succ n)⟩
      have hr := hy (τ (n + 1)) ⟨hτm (Nat.le_succ n), le_rfl⟩
      have hmid : ∀ s, p.subpath (τ n) (τ (n + 1)) s ∈ p '' Set.Icc (τ n) (τ (n + 1)) :=
        fun s => ⟨_, ⟨Set.Icc.le_convexComb (hτm (Nat.le_succ n)) s,
          Set.Icc.convexComb_le (hτm (Nat.le_succ n)) s⟩, rfl⟩
      obtain ⟨i, hi⟩ := supportFace_nonempty T y
      rw [ℒ.val_pathEdge_eq ⟨(Path.Homotopy.subpathTransSubpath p _ (τ n) _).symm⟩,
        ℒ.val_pathEdge_trans, LinearEquiv.trans_apply, ih,
        ℒ.val_pathEdge_star T (p.subpath (τ n) (τ (n + 1))) y
          (fun s => by obtain ⟨r, hr, e⟩ := hmid s; exact e ▸ hy r hr)
          (F (p (τ n))) (F (p (τ (n + 1))))
          ((coords_mem_closedFace_iff T).2 subset_rfl) ((coords_mem_closedFace_iff T).2 subset_rfl)
          ((coords_mem_closedFace_iff T).2 hl) ((coords_mem_closedFace_iff T).2 hr),
        LinearEquiv.trans_apply,
        hP _ (hpA _) (F (p (τ n))) ((coords_mem_closedFace_iff T).2 subset_rfl) i (hl hi),
        segment_segment, ← hP y (hpA t) (F (p (τ n))) ((coords_mem_closedFace_iff T).2 hl) i hi,
        hP y (hpA t) (F (p (τ (n + 1)))) ((coords_mem_closedFace_iff T).2 hr) i hi,
        segment_segment,
        ← hP _ (hpA _) (F (p (τ (n + 1)))) ((coords_mem_closedFace_iff T).2 subset_rfl) i (hr hi)]
  have h := main m
  rw [hτ0, hτ1 m le_rfl] at h
  have hfull : pathEdge (p.subpath 0 1) = σ := by
    refine Eq.trans (ContinuousMap.ext fun z => ?_) (pathEdge_edgeAsPath σ)
    show p (Set.Icc.convexComb 0 1 _) = p _
    rw [Set.Icc.convexComb_zero_one]
  rw [hfull] at h
  simpa [p] using h

/-- **Two parallel vectors are proportional** on a path connected set in which a loop fixes only
a line. -/
theorem exists_smul_eq_of_parallel {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (ℒ : LocalSystem K W X) (hpath : IsPathConnected A) {P Q : X → W}
    (hP : ∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
      ℒ.val σ (P (σ (vertices 1 0))) = P (σ (vertices 1 1)))
    (hQ : ∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
      ℒ.val σ (Q (σ (vertices 1 0))) = Q (σ (vertices 1 1)))
    (hQ0 : ∀ x ∈ A, Q x ≠ 0) {b : X} (hb : b ∈ A) (l : Path b b) (hl : ∀ s, l s ∈ A)
    (hline : ∀ u w : W, u ≠ 0 → ℒ.val (pathEdge l) u = u → ℒ.val (pathEdge l) w = w →
      ∃ c : K, w = c • u) :
    ∃ c : K, ∀ x ∈ A, P x = c • Q x := by
  have hmove : ∀ {Φ : X → W}, (∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
      ℒ.val σ (Φ (σ (vertices 1 0))) = Φ (σ (vertices 1 1))) →
      ∀ {x y : X} (q : Path x y), (∀ s, q s ∈ A) → ℒ.val (pathEdge q) (Φ x) = Φ y :=
    fun {Φ} hΦ {x y} q hq => by
      have h := hΦ (pathEdge q) (by rintro _ ⟨z, rfl⟩; exact hq _)
      rwa [show pathEdge q (vertices 1 0) = x by simp [pathEdge_apply, vertices],
        show pathEdge q (vertices 1 1) = y by simp [pathEdge_apply, vertices]] at h
  obtain ⟨c, hc⟩ := hline (Q b) (P b) (hQ0 b hb) (hmove hQ l hl) (hmove hP l hl)
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := hpath.joinedIn b hb x hx
  rw [← hmove hP q hq, hc, map_smul, hmove hQ q hq]

end LocalSystem

end SpineCalculus.Singular

end
