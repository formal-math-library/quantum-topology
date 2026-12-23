/-
Closed edge paths in twisted singular chains.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.CirclePath
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.FirstClasses
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Simplicial
import Mathlib.Analysis.Convex.Contractible

/-!
# Edge loops are singular loops modulo boundaries

The chain of a closed edge path with a parallel vector differs from the singular edge of the loop
that runs through it by a boundary, and freely homotopic loops with transported vectors differ by
boundaries: both are read off the quotient by the boundaries, a functional that kills them.

## Main definitions

* `SpineCalculus.Singular.edgeTerm`: one edge of a path with its vector, in simplices.

## Main results

* `SpineCalculus.Singular.LocalSystem.edgeLoop_homologous`
* `SpineCalculus.Singular.LocalSystem.conj_homologous`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
  [Module R V]

/-- The quotient map by the boundaries kills them. -/
theorem LocalSystem.mkQ_comp_bdry (ℒ : LocalSystem R V X) :
    (LinearMap.range (ℒ.bdry 1)).mkQ ∘ₗ ℒ.bdry 1 = 0 :=
  LinearMap.range_mkQ_comp _

/-- **Carried loops**: a loop carried along `k` differs from the loop by a boundary. -/
theorem LocalSystem.conj_homologous (ℒ : LocalSystem R V X) {x y : X} (p : Path x x)
    (q : Path y y) (k : Path.Homotopic.Quotient x y)
    (hq : Path.Homotopic.Quotient.mk q = (k.symm.trans (.mk p)).trans k) {P : V}
    (hP : ℒ.val (pathEdge p) P = P) :
    single (pathEdge q) (ℒ.pathVal k P) - single (pathEdge p) P ∈
      LinearMap.range (ℒ.bdry 1) := by
  refine (Submodule.Quotient.eq _).1 ?_
  have hsymm : k.symm.symm = k := by
    induction k using Path.Homotopic.Quotient.ind with | mk k =>
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  have hinv : (ℒ.pathVal k.symm).symm P = ℒ.pathVal k P := by
    rw [LinearEquiv.symm_apply_eq]
    induction k using Path.Homotopic.Quotient.ind with | mk k =>
    rw [← Path.Homotopic.Quotient.mk_symm, ℒ.pathVal_mk, ℒ.pathVal_mk, ← LinearEquiv.trans_apply,
      ← ℒ.val_pathEdge_trans, ℒ.val_pathEdge_eq ⟨(Path.Homotopy.reflTransSymm k).symm⟩,
      ℒ.val_pathEdge_refl, LinearEquiv.refl_apply]
  have h := LocalSystem.pathPairing_conj (ℒ := ℒ) ℒ.mkQ_comp_bdry k.symm (.mk p) (P := P) hP
  rw [hsymm, ← hq, hinv] at h
  exact h

variable (T : TriangulationB X)

/-- One edge of an edge path with the vector of its start, in increasing vertices. -/
def edgeTerm (u : Fin T.numVertices → V) (a b : Fin T.numVertices) : T.Simplex 1 →₀ V :=
  open Classical in
  if h : {a, b} ∈ T.complex.faces ∧ a ≠ b then
    single ⟨{a, b}, h.1, Finset.card_pair h.2⟩ (if a < b then u a else -u b)
  else 0

/-- The vertices of an edge in increasing order. -/
theorem edge_vertex {a b : Fin T.numVertices} (hab : a < b) (h : {a, b} ∈ T.complex.faces)
    (i : Fin 2) :
    TriangulationB.Simplex.vertex (⟨{a, b}, h, Finset.card_pair hab.ne⟩ : T.Simplex 1) i =
      ![a, b] i := by
  refine (congrFun (Finset.orderEmbOfFin_unique (s := {a, b}) (Finset.card_pair hab.ne)
    (f := ![a, b]) (fun i => ?_) (Fin.strictMono_iff_lt_succ.2 fun i => ?_)) i).symm
  · fin_cases i <;> simp
  · fin_cases i
    simpa using hab

namespace LocalSystem

variable {T} {ℒ : LocalSystem R V X} {W : Type*} [AddCommGroup W] [Module R W]
  {φ : Chains X V 1 →ₗ[R] W}

/-- In a convex set all paths with the same ends give the value of the straight edge. -/
theorem map_pathEdge_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) (hφ : φ ∘ₗ ℒ.bdry 1 = 0) (f : C(s, X)) {a b : s} (q : Path a b) (u : V) :
    φ (single (pathEdge (q.map f.continuous)) u) =
        φ (single (f.comp (affineIn hs ![a, b])) u) ∧
      ℒ.val (pathEdge (q.map f.continuous)) u = ℒ.val (f.comp (affineIn hs ![a, b])) u := by
  have : ContractibleSpace s := hs.contractibleSpace ⟨_, a.2⟩
  let l : Path a b := (edgeAsPath (affineIn hs ![a, b])).cast
    (affineIn_vertex hs ![a, b] 0).symm (affineIn_vertex hs ![a, b] 1).symm
  have hl : pathEdge (l.map f.continuous) = f.comp (affineIn hs ![a, b]) :=
    ContinuousMap.ext fun z => by
      show f (affineIn hs ![a, b] (stdSimplexHomeomorphUnitInterval.symm
        (stdSimplexHomeomorphUnitInterval z))) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
  have hh : (q.map f.continuous).Homotopic (l.map f.continuous) :=
    (SimplyConnectedSpace.paths_homotopic q l).map f
  rw [← hl]
  exact ⟨map_pathEdge_eq hφ hh u, LinearEquiv.congr_fun (ℒ.val_pathEdge_eq hh) u⟩

/-- A piece of a path in a closed edge has the value of that edge. -/
theorem map_edgeTerm (hφ : φ ∘ₗ ℒ.bdry 1 = 0) (u : Fin T.numVertices → V)
    {a b : Fin T.numVertices} (h : {a, b} ∈ T.complex.faces)
    (hu : ℒ.cornerTransport T ⟨{a, b}, h⟩ a b (u a) = u b) {x y : X} (p : Path x y)
    (hx : x = T.vertex a) (hy : y = T.vertex b) (hp : ∀ s, p s ∈ T.carrier {a, b}) :
    φ (single (pathEdge p) (u a)) = φ (ofSimplices T R V 1 (edgeTerm T u a b)) ∧
      ℒ.val (pathEdge p) (u a) = u b := by
  classical
  let S : T.faces := ⟨{a, b}, h⟩
  have hcorner : ∀ i ∈ ({a, b} : Finset (Fin T.numVertices)),
      (faceMap T S (corner T S i) : X) = T.vertex i := fun i hi => faceMap_corner T hi
  have hmem : ∀ s, coords T (p s) ∈ closedFace ({a, b} : Finset (Fin T.numVertices)) := fun s => by
    obtain ⟨z, hz, e⟩ := hp s
    rw [← e, coords_toHomeomorph]
    exact hz
  have hend : ∀ i ∈ ({a, b} : Finset (Fin T.numVertices)),
      coords T (T.vertex i) = (corner T S i : Fin T.numVertices → ℝ) := fun i hi => by
    rw [← hcorner i hi]
    exact coords_toHomeomorph T _
  let q : Path (corner T S a) (corner T S b) :=
    { toFun := fun s => ⟨coords T (p s), hmem s⟩
      continuous_toFun := ((coords T).continuous.comp p.continuous).subtype_mk _
      source' := Subtype.ext (by simpa [p.source, hx] using hend a (by simp))
      target' := Subtype.ext (by simpa [p.target, hy] using hend b (by simp)) }
  have hpe : pathEdge p = pathEdge (q.map (faceMap T S).continuous) :=
    ContinuousMap.ext fun z => coords_injective T <| by
      show coords T (p _) = coords T (T.toHomeomorph _)
      rw [coords_toHomeomorph]
      rfl
  have hstr : ∀ i j : Fin T.numVertices,
      (faceMap T S).comp (affineIn (convex_closedFace _) ![corner T S i, corner T S j]) =
        cornerSimplex T S ![i, j] := fun i j => by
    rw [cornerSimplex]
    congr 2
    funext l
    fin_cases l <;> rfl
  obtain ⟨h1, h2⟩ := map_pathEdge_convex (convex_closedFace _) hφ (faceMap T S) q (u a)
  rw [hpe]
  refine ⟨h1.trans ?_, h2.trans hu⟩
  rw [hstr]
  have hmem' : ∀ i : Fin 2, ![a, b] i ∈ ({a, b} : Finset (Fin T.numVertices)) := fun i => by
    fin_cases i <;> simp
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [edgeTerm, dif_pos ⟨h, hab.ne⟩, if_pos hab, ofSimplices_single,
      cornerSimplex_vertex T hmem' (edge_vertex T hab h)]
  · rw [edgeTerm, dif_neg (fun e => e.2 rfl), map_zero, map_zero, ← hstr, ←
      (map_pathEdge_convex (convex_closedFace _) hφ (faceMap T S) (Path.refl _) (u a)).1,
      show (Path.refl (corner T S a)).map (faceMap T S).continuous = Path.refl _ from rfl,
      map_pathEdge_refl hφ]
  · have hba : {b, a} ∈ T.complex.faces := by rwa [Finset.pair_comm]
    have e : (⟨{a, b}, h, Finset.card_pair hab.ne'⟩ : T.Simplex 1) =
        ⟨{b, a}, hba, Finset.card_pair hab.ne⟩ := Subtype.ext (Finset.pair_comm a b)
    rw [edgeTerm, dif_pos ⟨h, hab.ne'⟩, if_neg hab.not_gt, e, ofSimplices_single, single_neg,
      map_neg, ← cornerSimplex_vertex T (S := S) (w := ![b, a])
        (fun i => by fin_cases i <;> simp [S]) (edge_vertex T hab hba)]
    -- the edge run backwards
    rw [← hstr, ← hstr]
    let l : Path (corner T S b) (corner T S a) :=
      (edgeAsPath (affineIn (convex_closedFace _) ![corner T S b, corner T S a])).cast
        (affineIn_vertex (convex_closedFace _) ![corner T S b, corner T S a] 0).symm
        (affineIn_vertex (convex_closedFace _) ![corner T S b, corner T S a] 1).symm
    obtain ⟨hf, -⟩ := map_pathEdge_convex (convex_closedFace _) hφ (faceMap T S) l (u b)
    obtain ⟨hg, hgv⟩ := map_pathEdge_convex (convex_closedFace _) hφ (faceMap T S) l.symm (u a)
    rw [← hf, ← hg]
    have ht := map_pathEdge_trans hφ (l.symm.map (faceMap T S).continuous)
      (l.map (faceMap T S).continuous) (u a)
    have : ContractibleSpace (closedFace (S : Finset (Fin T.numVertices))) :=
      (convex_closedFace _).contractibleSpace ⟨_, (corner T S a).2⟩
    rw [← Path.map_trans, map_pathEdge_eq hφ
        ((SimplyConnectedSpace.paths_homotopic (l.symm.trans l) (Path.refl _)).map (faceMap T S)),
      show (Path.refl (corner T S a)).map (faceMap T S).continuous = Path.refl _ from rfl,
      map_pathEdge_refl hφ, hgv] at ht
    have hu' : ℒ.val ((faceMap T S).comp
        (affineIn (convex_closedFace _) ![corner T S a, corner T S b])) (u a) = u b := hu
    rw [hu'] at ht
    exact eq_neg_of_add_eq_zero_left ht.symm

/-- Around an edge loop with a parallel vector: the loop fixes the vector, and has the value of
the sum of its edges. -/
theorem map_circlePath (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {A : Set X} {m : ℕ}
    {v : Fin (m + 1) → Fin T.numVertices} {c : C(Circle, X)} (hv : T.IsEdgeLoop A v c)
    (u : Fin T.numVertices → V)
    (hu : ∀ k, ∀ h : {v k, v (k + 1)} ∈ T.faces,
      ℒ.cornerTransport T ⟨_, h⟩ (v k) (v (k + 1)) (u (v k)) = u (v (k + 1))) :
    φ (single (pathEdge (circlePath c)) (u (v 0))) =
        φ (ofSimplices T R V 1 (∑ k, edgeTerm T u (v k) (v (k + 1)))) ∧
      ℒ.val (pathEdge (circlePath c)) (u (v 0)) = u (v 0) := by
  let τ (k : ℕ) : unitInterval := Set.projIcc 0 1 zero_le_one (k / (m + 1 : ℝ))
  have hval : ∀ k ≤ m + 1, (τ k : ℝ) = k / (m + 1 : ℝ) := fun k hk => by
    refine congrArg Subtype.val (Set.projIcc_of_mem _ ⟨by positivity,
      (div_le_one (by positivity)).2 ?_⟩)
    exact_mod_cast hk
  have hτ0 : τ 0 = 0 := Subtype.ext ((hval 0 (Nat.zero_le _)).trans (by simp))
  have hτN : τ (m + 1) = 1 :=
    Subtype.ext ((hval _ le_rfl).trans (by push_cast; field_simp))
  set p := circlePath c
  let e (k : ℕ) : Fin (m + 1) := Fin.ofNat (m + 1) k
  have hstep : ∀ k < m + 1,
      ((e k : Fin (m + 1)) : ℝ) = (k : ℝ) ∧ e (k + 1) = e k + 1 := fun k hk => by
    refine ⟨by simp [e, Fin.ofNat, Nat.mod_eq_of_lt hk], Fin.ext ?_⟩
    simp [e, Fin.ofNat, Fin.val_add]
  have hpoint : ∀ r ≤ m + 1, p (τ r) = T.vertex (v (e r)) := fun r hr => by
    obtain ⟨-, -, hat, -⟩ := hv (e r)
    show c (Circle.exp (2 * Real.pi * (τ r : ℝ))) = _
    rw [← hat, hval r hr]
    rcases hr.lt_or_eq with hr' | rfl
    · rw [(hstep r hr').1]
    · have : ((e (m + 1) : Fin (m + 1)) : ℝ) = 0 := by simp [e, Fin.ofNat]
      rw [this, zero_div, mul_zero, Circle.exp_zero]
      push_cast
      rw [div_self (by positivity), mul_one, Circle.exp_two_pi]
  have main : ∀ k ≤ m + 1,
      ℒ.val (pathEdge (p.subpath (τ 0) (τ k))) (u (v 0)) = u (v (e k)) ∧
        φ (single (pathEdge (p.subpath (τ 0) (τ k))) (u (v 0))) =
          ∑ j ∈ Finset.range k,
            φ (ofSimplices T R V 1 (edgeTerm T u (v (e j)) (v (e j + 1)))) := by
    intro k hk
    induction k with
    | zero =>
      rw [Path.subpath_self, ℒ.val_pathEdge_refl, map_pathEdge_refl hφ]
      simp [e]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hek, hek'⟩ := hstep k hk
      obtain ⟨hface, -, -, hin⟩ := hv (e k)
      have hpt : ∀ s, p.subpath (τ k) (τ (k + 1)) s =
          c (Circle.exp (2 * Real.pi * ((((e k : Fin (m + 1)) : ℝ) + s) / (m + 1)))) := fun s => by
        show c (Circle.exp (2 * Real.pi * (Set.Icc.convexComb (τ k) (τ (k + 1)) s : ℝ))) = _
        rw [Set.Icc.coe_convexComb, hval k (Nat.le_of_succ_le hk), hval (k + 1) hk, hek]
        congr 3
        push_cast
        field_simp
        ring
      have hsrc := hpoint k (Nat.le_of_succ_le hk)
      have htgt : p (τ (k + 1)) = T.vertex (v (e k + 1)) := hek' ▸ hpoint (k + 1) hk
      obtain ⟨h1, h2⟩ := map_edgeTerm hφ u hface (hu _ hface) (p.subpath (τ k) (τ (k + 1)))
        hsrc htgt fun s => hpt s ▸ hin s
      have hhom : (p.subpath (τ 0) (τ (k + 1))).Homotopic
          ((p.subpath (τ 0) (τ k)).trans (p.subpath (τ k) (τ (k + 1)))) :=
        ⟨(Path.Homotopy.subpathTransSubpath p _ _ _).symm⟩
      constructor
      · rw [ℒ.val_pathEdge_eq hhom, ℒ.val_pathEdge_trans, LinearEquiv.trans_apply, ih1, h2, hek']
      · rw [map_pathEdge_eq hφ hhom, map_pathEdge_trans hφ, ih1, ih2, h1, Finset.sum_range_succ]
  have hfull : pathEdge (p.subpath (τ 0) (τ (m + 1))) = pathEdge p := by
    refine ContinuousMap.ext fun z => ?_
    show p (Set.Icc.convexComb (τ 0) (τ (m + 1)) _) = p _
    rw [hτ0, hτN]
    congr 1
    exact Subtype.ext (by simp)
  refine ⟨?_, ?_⟩
  · rw [← hfull, (main (m + 1) le_rfl).2, map_sum, map_sum, ← Fin.sum_univ_eq_sum_range
      (fun j => φ (ofSimplices T R V 1 (edgeTerm T u (v (e j)) (v (e j + 1)))))]
    exact Finset.sum_congr rfl fun i _ => by simp [e]
  · rw [← hfull, (main (m + 1) le_rfl).1]
    simp [e]

/-- An edge loop fixes its parallel vector. -/
theorem val_circlePath {A : Set X} {m : ℕ} {v : Fin (m + 1) → Fin T.numVertices}
    {c : C(Circle, X)} (hv : T.IsEdgeLoop A v c) (u : Fin T.numVertices → V)
    (hu : ∀ k, ∀ h : {v k, v (k + 1)} ∈ T.faces,
      ℒ.cornerTransport T ⟨_, h⟩ (v k) (v (k + 1)) (u (v k)) = u (v (k + 1))) :
    ℒ.val (pathEdge (circlePath c)) (u (v 0)) = u (v 0) :=
  (map_circlePath ℒ.mkQ_comp_bdry hv u hu).2

/-- **An edge loop is its loop**: the chain of a closed edge path with a parallel vector differs
from the singular loop by a boundary. -/
theorem edgeLoop_homologous {A : Set X} {m : ℕ} {v : Fin (m + 1) → Fin T.numVertices}
    {c : C(Circle, X)} (hv : T.IsEdgeLoop A v c) (u : Fin T.numVertices → V)
    (hu : ∀ k, ∀ h : {v k, v (k + 1)} ∈ T.faces,
      ℒ.cornerTransport T ⟨_, h⟩ (v k) (v (k + 1)) (u (v k)) = u (v (k + 1))) :
    ofSimplices T R V 1 (∑ k, edgeTerm T u (v k) (v (k + 1))) -
        single (pathEdge (circlePath c)) (u (v 0)) ∈ LinearMap.range (ℒ.bdry 1) :=
  (Submodule.Quotient.eq _).1 (map_circlePath ℒ.mkQ_comp_bdry hv u hu).1.symm

end LocalSystem

end SpineCalculus.Singular

end
