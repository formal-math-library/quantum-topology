/-
Singular simplices realising the simplices of the nerve of the fundamental group.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.EilenbergMacLane.Faces
import Canon.Lemmas.EilenbergMacLane.Filling

/-!
# Realising the nerve of the fundamental group in an aspherical space

Let `τ` be a path transport on `X` with values in `G` that separates homotopy classes of paths
and takes every value on the loops at `x₀`, so that `G` is the fundamental group, and let the
homotopy groups of `X` in degrees at least `2` be trivial.  Then every labelling `v` of the
vertices of the simplex by elements of `G`, up to left translation, is realised by a singular
simplex whose edge from `i` to `j` transports to `(v i)⁻¹ * v j`, compatibly with faces.

## Main results

* `EilenbergMacLane.exists_realization`: the realisation.
* `EilenbergMacLane.edgeValue_comp_faceInclusion`: the edges of a face of a simplex given by a map.
-/

open CategoryTheory Simplicial Opposite Set unitInterval SingularSimplex stdSimplex
open SingularKan (map_succAbove_apply_self)

universe u v

namespace EilenbergMacLane

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)
  {n : ℕ}

/-- The simplex of a map composed with the inclusion of a face is the face of the simplex. -/
theorem ofMap_comp_faceInclusion (f : C(stdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    ofMap (f.comp (faceInclusion i)) = (TopCat.toSSet.obj (TopCat.of X)).δ i (ofMap f) :=
  (δ_ofMap f i).symm

/-- The edges of a face of a simplex given by a map are edges of the simplex. -/
theorem edgeValue_comp_faceInclusion (f : C(stdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2))
    (a b : Fin (n + 1)) :
    τ.edgeValue (ofMap (f.comp (faceInclusion i))) a b =
      τ.edgeValue (ofMap f) (i.succAbove a) (i.succAbove b) := by
  rw [ofMap_comp_faceInclusion, τ.edgeValue_δ]

/-- The transport along the edge `0 1` of a `1`-simplex given by a map is the transport along any
path that it parametrises by the second barycentric coordinate. -/
theorem edgeValue_eq_toFun {f : C(stdSimplex ℝ (Fin 2), X)} {a b : X} (γ : Path a b)
    (h : ∀ y : stdSimplex ℝ (Fin 2), f y = γ ⟨y 1, coord_one_mem y⟩) :
    τ.edgeValue (ofMap f) 0 1 = τ.toFun γ := by
  refine τ.toFun_congr _ _ fun t => ?_
  change toMap (ofMap f) (stdVertexPath 0 1 t) = _
  rw [toMap_ofMap, h]
  congr 1
  have e : stdVertexPath (0 : Fin 2) 1 t = stdSimplexHomeomorphUnitInterval.symm t := by
    change stdSimplex.map ![0, 1] _ = _
    rw [show (![0, 1] : Fin 2 → Fin 2) = id from funext fun i => by fin_cases i <;> rfl,
      stdSimplex.map_id_apply]
  rw [e]
  exact stdSimplexHomeomorphUnitInterval.apply_symm_apply t

/-- The data needed to realise the next dimension: invariance under left translation, the values
of the edges, and agreement where two faces of the next dimension meet. -/
structure IsRealization (n : ℕ) (R : (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X)) :
    Prop where
  /-- The simplex depends on the labels only up to left translation. -/
  smul : ∀ h v, R (fun i => h * v i) = R v
  /-- The edges have the required transports. -/
  edge : ∀ v i j, τ.edgeValue (ofMap (R v)) i j = (v i)⁻¹ * v j
  /-- The simplices on the faces of a labelling of the next dimension agree. -/
  agree : ∀ (u : Fin (n + 2) → G) i j y y',
    stdSimplex.map (i : Fin (n + 2)).succAbove y = stdSimplex.map (j : Fin (n + 2)).succAbove y' →
      R (u ∘ i.succAbove) y = R (u ∘ j.succAbove) y'

variable {τ}

/-- A simplex of dimension at least two has the edges of its faces. -/
theorem edgeValue_eq_of_faces {m : ℕ} {g : C(stdSimplex ℝ (Fin (m + 3)), X)}
    {w : Fin (m + 3) → G}
    (hg : ∀ c a b, τ.edgeValue (ofMap (g.comp (faceInclusion (c : Fin (m + 3))))) a b =
      (w (c.succAbove a))⁻¹ * w (c.succAbove b))
    (i j : Fin (m + 3)) : τ.edgeValue (ofMap g) i j = (w i)⁻¹ * w j := by
  obtain ⟨c, hci, hcj⟩ : ∃ c, i ≠ c ∧ j ≠ c := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin (m + 3))) ⊆ {i, j} := fun c _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.2 fun hc => ((h c (Ne.symm hc))).symm
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    simp at this
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hci
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hcj
  rw [← edgeValue_comp_faceInclusion, hg]

variable (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), τ.toFun γ = τ.toFun γ' → γ.Homotopic γ')
  {x₀ : X} (hsurj : ∀ g : G, ∃ γ : Path x₀ x₀, τ.toFun γ = g)
  (hπ : ∀ (x : X) (n : ℕ), 2 ≤ n → Subsingleton (HomotopyGroup (Fin n) X x))

/-- The constant simplices realise the labellings of a point. -/
theorem isRealization_zero (x₀ : X) :
    IsRealization τ 0 (fun _ : Fin 1 → G => ContinuousMap.const _ x₀) where
  smul _ _ := rfl
  edge v i j := by
    obtain rfl : i = j := Fin.ext (by omega)
    rw [τ.edgeValue_self, inv_mul_cancel]
  agree _ _ _ _ _ _ := rfl

include hsurj in
/-- The filling of a labelled segment. -/
theorem exists_segment (u : Fin 2 → G) :
    ∃ g : C(stdSimplex ℝ (Fin 2), X),
      (∀ i, g.comp (faceInclusion i) = ContinuousMap.const _ x₀) ∧
        ∀ i j, τ.edgeValue (ofMap g) i j = (u i)⁻¹ * u j := by
  obtain ⟨γ, hγ⟩ := hsurj ((u 0)⁻¹ * u 1)
  let g := toMap (ofPath γ)
  have h01 : τ.edgeValue (ofMap g) 0 1 = (u 0)⁻¹ * u 1 := by
    rw [edgeValue_eq_toFun τ γ (fun y => toMap_ofPath γ y), hγ]
  refine ⟨g, fun i => ContinuousMap.ext fun y => ?_, fun i j => ?_⟩
  · change toMap (ofPath γ) (stdSimplex.map i.succAbove y) = x₀
    rw [← toMap_δ]
    fin_cases i
    · rw [show ((⟨0, _⟩ : Fin 2)) = 0 from rfl, δ_zero_ofPath]
      exact congrArg (fun f : C(_, X) => f y) (toMap_ofMap _)
    · rw [show ((⟨1, _⟩ : Fin 2)) = 1 from rfl, δ_one_ofPath]
      exact congrArg (fun f : C(_, X) => f y) (toMap_ofMap _)
  · have h10 : τ.edgeValue (ofMap g) 1 0 = (u 1)⁻¹ * u 0 := by
      have := τ.edgeValue_mul (ofMap g) 1 0 1
      rw [h01, τ.edgeValue_self] at this
      rw [eq_inv_of_mul_eq_one_left this, mul_inv_rev, inv_inv]
    fin_cases i <;> fin_cases j <;> simp [h01, h10]

include hinj in
/-- The filling of a labelled triangle. -/
theorem exists_triangle_filling {R : (Fin 2 → G) → C(stdSimplex ℝ (Fin 2), X)}
    (hR : IsRealization τ 1 R) (u : Fin 3 → G) :
    ∃ g : C(stdSimplex ℝ (Fin 3), X), ∀ i, g.comp (faceInclusion i) = R (u ∘ i.succAbove) := by
  -- the sides, and their common end points
  let side : Fin 3 → C(stdSimplex ℝ (Fin 2), X) := fun i => R (u ∘ i.succAbove)
  have hv : ∀ (i j : Fin 3) (a b : Fin 2), i.succAbove a = j.succAbove b →
      side i (stdSimplex.vertex a) = side j (stdSimplex.vertex b) := fun i j a b h =>
    hR.agree u i j _ _ (by rw [stdSimplex.map_vertex, stdSimplex.map_vertex, h])
  let path : ∀ i : Fin 3, Path (side i (stdSimplex.vertex 0)) (side i (stdSimplex.vertex 1)) :=
    fun i => (edgePath (ofMap (side i))).cast (by rw [toMap_ofMap]) (by rw [toMap_ofMap])
  have hval : ∀ i (y : stdSimplex ℝ (Fin 2)), side i y = path i ⟨y 1, coord_one_mem y⟩ :=
    fun i y => by
      change _ = toMap (ofMap (side i)) (stdSimplexHomeomorphUnitInterval.symm _)
      rw [toMap_ofMap]
      congr 1
      rw [eq_comm, Homeomorph.symm_apply_eq]
      rfl
  have hτ : ∀ i, τ.toFun (path i) = (u (i.succAbove 0))⁻¹ * u (i.succAbove 1) := fun i => by
    rw [← edgeValue_eq_toFun τ (path i) (hval i)]
    exact hR.edge _ 0 1
  let e₀₁ : Path (side 2 (stdSimplex.vertex 0)) (side 2 (stdSimplex.vertex 1)) := path 2
  let e₁₂ : Path (side 2 (stdSimplex.vertex 1)) (side 1 (stdSimplex.vertex 1)) :=
    (path 0).cast (hv 2 0 1 0 rfl) (hv 1 0 1 1 rfl)
  let e₀₂ : Path (side 2 (stdSimplex.vertex 0)) (side 1 (stdSimplex.vertex 1)) :=
    (path 1).cast (hv 2 1 0 0 rfl) rfl
  have h : (e₀₁.trans e₁₂).Homotopic e₀₂ := hinj _ _ (by
    rw [τ.map_trans]
    simp only [e₀₁, e₁₂, e₀₂, τ.map_cast, hτ]
    change (u 0)⁻¹ * u 1 * ((u 1)⁻¹ * u 2) = (u 0)⁻¹ * u 2
    rw [mul_assoc, mul_inv_cancel_left])
  obtain ⟨g, hg⟩ := Path.Homotopic.exists_triangle h
  refine ⟨g, fun i => ContinuousMap.ext fun y => ?_⟩
  obtain ⟨h2, h0, h1⟩ := hg y
  change g (stdSimplex.map i.succAbove y) = side i y
  rw [hval i y]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

include hπ in
/-- The filling of a labelled simplex of dimension at least three. -/
theorem exists_simplex_filling {m : ℕ} {R : (Fin (m + 3) → G) → C(stdSimplex ℝ (Fin (m + 3)), X)}
    (hR : IsRealization τ (m + 2) R) (u : Fin (m + 4) → G) :
    ∃ g : C(stdSimplex ℝ (Fin (m + 4)), X),
      ∀ i, g.comp (faceInclusion i) = R (u ∘ i.succAbove) := by
  obtain ⟨f, hf⟩ := exists_glue_faces (fun i => R (u ∘ i.succAbove)) (hR.agree u)
  obtain ⟨g, hg⟩ := exists_extend_boundary (k := m + 2) (by omega)
    (fun x => hπ x (m + 2) (by omega)) f
  exact ⟨g, fun i => ContinuousMap.ext fun y =>
    (hg ⟨faceInclusion i y, i, map_succAbove_apply_self i y⟩).trans (hf i y)⟩

include hinj hsurj hπ in
/-- One more dimension. -/
theorem exists_realization_succ {R : (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X)}
    (hR : IsRealization τ n R) (h0 : n = 0 → ∀ v y, R v y = x₀) :
    ∃ R' : (Fin (n + 2) → G) → C(stdSimplex ℝ (Fin (n + 2)), X),
      IsRealization τ (n + 1) R' ∧
        ∀ v i, (R' v).comp (faceInclusion i) = R (v ∘ i.succAbove) := by
  have key : ∀ u : Fin (n + 2) → G, ∃ g : C(stdSimplex ℝ (Fin (n + 2)), X),
      (∀ i, g.comp (faceInclusion i) = R (u ∘ i.succAbove)) ∧
        ∀ i j, τ.edgeValue (ofMap g) i j = (u i)⁻¹ * u j := by
    intro u
    rcases n with _ | n
    · obtain ⟨g, hg, he⟩ := exists_segment hsurj u
      exact ⟨g, fun i => (hg i).trans (ContinuousMap.ext fun y => (h0 rfl _ y).symm), he⟩
    · have hex : ∃ g : C(stdSimplex ℝ (Fin (n + 3)), X),
          ∀ i, g.comp (faceInclusion i) = R (u ∘ i.succAbove) := by
        rcases n with _ | m
        · exact exists_triangle_filling hinj hR u
        · exact exists_simplex_filling hπ hR u
      obtain ⟨g, hg⟩ := hex
      exact ⟨g, hg, edgeValue_eq_of_faces fun c a b => by rw [hg c, hR.edge]; rfl⟩
  choose g hg he using key
  have hface : ∀ v i, (g fun k => (v 0)⁻¹ * v k).comp (faceInclusion i) = R (v ∘ i.succAbove) :=
    fun v i => (hg _ i).trans (hR.smul (v 0)⁻¹ (v ∘ i.succAbove))
  refine ⟨fun v => g fun k => (v 0)⁻¹ * v k, ⟨fun h v => ?_, fun v i j => ?_,
    fun u i j y y' h => ?_⟩, hface⟩
  · exact congrArg g (funext fun k => by group)
  · rw [he]
    group
  · refine agree_of_lower (ψ := fun c z => R (u ∘ c) z)
      (φ := fun i y => g (fun k => ((u ∘ i.succAbove) 0)⁻¹ * (u ∘ i.succAbove) k) y)
      (fun i a z => ?_) h
    exact DFunLike.congr_fun (hface (u ∘ i.succAbove) a) z

include hinj hsurj hπ in
/-- **The realisation of the nerve.** Every labelling of the vertices of a simplex by elements of
the group is realised by a singular simplex, invariantly under left translation and compatibly
with faces, with the prescribed transports along the edges. -/
theorem exists_realization :
    ∃ R : ∀ n, (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X),
      (∀ v y, R 0 v y = x₀) ∧ (∀ n, IsRealization τ n (R n)) ∧
        ∀ n v i, (R (n + 1) v).comp (faceInclusion i) = R n (v ∘ i.succAbove) := by
  let data : ∀ n, {R : (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X) //
      IsRealization τ n R ∧ (n = 0 → ∀ v y, R v y = x₀)} := fun n =>
    Nat.rec ⟨fun _ => ContinuousMap.const _ x₀, isRealization_zero x₀, fun _ _ _ => rfl⟩
      (fun n d => ⟨(exists_realization_succ hinj hsurj hπ d.2.1 d.2.2).choose,
        (exists_realization_succ hinj hsurj hπ d.2.1 d.2.2).choose_spec.1,
        fun h => absurd h (Nat.succ_ne_zero n)⟩) n
  exact ⟨fun n => (data n).1, fun _ _ => rfl, fun n => (data n).2.1, fun n =>
    (exists_realization_succ hinj hsurj hπ (data n).2.1 (data n).2.2).choose_spec.2⟩

end EilenbergMacLane
