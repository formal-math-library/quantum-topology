/-
The homotopy groups of Postnikov truncations.
-/
import Canon.AlgebraicTopology.HomotopyHypothesis.Basic.Truncation
import Canon.AlgebraicTopology.SimplicialCategory.HomotopyHypothesis
import Canon.Lemmas.CobordismProgram.Realization.Counit
import Canon.Lemmas.FurtherTheory.BrauerPicardSpace.Coskeleton
import Canon.Lemmas.HomotopyGroup.BasepointChange

/-!
# The homotopy groups of Postnikov truncations

The homotopy group `π_(n + 1)` of the realisation of a Kan complex is trivial exactly when every
sphere of that dimension bounds a simplex. The `(m + 1)`-coskeleton of a Kan complex has the same
simplices up to dimension `m + 1`, and above dimension `m` all its spheres bound.

## Main results

* `ComplementaryLemmas.isNType_postnikovTruncation`: the `m`-th truncation is an `m`-type.
* `ComplementaryLemmas.pathConnectedSpace_postnikovTruncation`: it is path connected if the space is.
* `ComplementaryLemmas.subsingleton_pi_postnikovTruncation`: it creates no homotopy groups.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite FurtherTheory DeltaGeneratedQuillen
open scoped Topology Topology.Homotopy

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- Every point of the realisation is joined to the point of a vertex. -/
theorem exists_joined_realizationPoint (x : SSet.toTop.obj X) :
    ∃ v : X _⦋0⦌, Joined x (SSet.realizationPoint v) := by
  obtain ⟨n, z, t, rfl⟩ := SSet.exists_simplexMap_eq x
  have : PathConnectedSpace (_root_.stdSimplex ℝ (Fin (n + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_stdSimplex _)
  refine ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z, ?_⟩
  rw [SSet.realizationPoint_eq_simplexMap, SSet.simplexMap_map]
  exact (PathConnectedSpace.joined t _).map (SSet.simplexMap z).continuous

/-- A homotopy group is trivial if it is trivial at a point of the same path component. -/
theorem subsingleton_pi_of_joined {Y : Type u} [TopologicalSpace Y] {x y : Y} (h : Joined x y)
    {i : ℕ} (hy : Subsingleton (π_ i Y y)) : Subsingleton (π_ i Y x) := by
  obtain ⟨γ⟩ := h
  exact (transportEquiv γ i).symm.subsingleton

/-- Maps of simplicial sets preserve the degenerate simplices at vertices. -/
theorem app_constSimplex {Y : SSet.{u}} (f : X ⟶ Y) (v : X _⦋0⦌) (n : ℕ) :
    f.app (op ⦋n⦌) (SSet.constSimplex v n) = SSet.constSimplex (f.app (op ⦋0⦌) v) n :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) v

/-- Every sphere of dimension `n + 1` at the vertex bounds: it is the last face of a simplex whose
other faces are degenerate at the vertex. -/
def SpheresBound (v : X _⦋0⦌) (n : ℕ) : Prop :=
  ∀ s : X _⦋n + 1⦌, SSet.IsSphere v s → ∃ y : X _⦋n + 2⦌, X.δ (Fin.last (n + 2)) y = s ∧
    ∀ i, i ≠ Fin.last (n + 2) → X.δ i y = SSet.constSimplex v (n + 1)

/-- A homotopy group of a Kan complex is trivial exactly when the spheres of that dimension
bound. -/
theorem subsingleton_pi_iff_spheresBound [SSet.KanComplex X] {n : ℕ} {v : X _⦋0⦌} :
    Subsingleton (π_ (n + 1) (SSet.toTop.obj X) (SSet.realizationPoint v)) ↔ SpheresBound v n := by
  refine ⟨fun h s hs => SSet.exists_of_sphereClass_eq_one (s := ⟨s, hs⟩) (Subsingleton.elim _ _),
    fun h => ?_⟩
  obtain ⟨e⟩ := SSet.nonempty_pi_mulEquiv (n := n) (v := v) (Γ := PUnit.{u + 1})
    (fun _ => 1) (fun _ => ⟨⟨_, SSet.isSphere_constSimplex v n⟩, rfl⟩)
    (fun _ _ _ _ _ _ _ _ => rfl) fun s _ => h s.1 s.2
  exact e.toEquiv.subsingleton

/-- In the `N`-coskeleton every sphere of dimension at least `N` bounds. -/
theorem spheresBound_cosk {N n : ℕ} (hn : N ≤ n + 1)
    (v : ((SimplicialObject.cosk N).obj X : SSet.{u}) _⦋0⦌) : SpheresBound v n := by
  intro s hs
  obtain ⟨τ, hτ⟩ := exists_extension_of_isCoskeletal (N := N)
    (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
    (fun k hk => InfinityCat.boundary_ι_app_bijective (by omega))
    (SSet.boundaryHom (fun g hg => hs.map_eq g hg))
  have hδ : ∀ i, ((SimplicialObject.cosk N).obj X : SSet.{u}).δ i (SSet.yonedaEquiv τ) =
      if ∀ x, Fin.succAbove i x ≠ Fin.last (n + 2) then
        ((SimplicialObject.cosk N).obj X : SSet.{u}).map
          (SimplexCategory.δ i ≫ SimplexCategory.σ (Fin.last (n + 1))).op s
      else SSet.constSimplex v (n + 1) := fun i => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, hτ]
    rfl
  refine ⟨SSet.yonedaEquiv τ, ?_, fun i hi => ?_⟩
  · rw [hδ, if_pos fun x => Fin.succAbove_ne _ x,
      show SimplexCategory.δ (Fin.last (n + 2)) ≫ SimplexCategory.σ (Fin.last (n + 1)) = 𝟙 _ from
        SimplexCategory.δ_comp_σ_succ' (Fin.succ_last (n + 1)).symm]
    simp
  · rw [hδ, if_neg fun h' => ?_]
    obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hi.symm
    exact h' x hx

/-- In the `N`-coskeleton the spheres of a dimension below `N` bound if they do so in the simplicial
set. -/
theorem SpheresBound.cosk {N n : ℕ} (hn : n + 1 < N) {v : X _⦋0⦌} (h : SpheresBound v n) :
    SpheresBound ((coskUnit N X).app (op ⦋0⦌) v) n := by
  intro s hs
  obtain ⟨t, rfl⟩ := (bijective_coskUnit N X hn.le).2 s
  obtain ⟨y, h₁, h₂⟩ := h t fun i => (bijective_coskUnit N X (by omega : n ≤ N)).1 (by
    rw [SSet.δ_naturality_apply, hs i, app_constSimplex])
  exact ⟨(coskUnit N X).app _ y, by rw [← SSet.δ_naturality_apply, h₁], fun i hi => by
    rw [← SSet.δ_naturality_apply, h₂ i hi, app_constSimplex]⟩

/-- **The `m`-th Postnikov truncation is an `m`-type.** -/
theorem isNType_postnikovTruncation (m : ℕ) (X : PointedTopCat.{u}) :
    TopCat.IsNType (m : ℕ∞) ((postnikovTruncation m).obj X).right := by
  intro i hi x
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hi)
  have hn : m + 1 ≤ n + 1 := by exact_mod_cast hi
  have := kanComplex_cosk (N := m + 1) (X := TopCat.toSSet.obj X.right)
  obtain ⟨v, hv⟩ := exists_joined_realizationPoint
    (X := ((SimplicialObject.cosk (m + 1)).obj (TopCat.toSSet.obj X.right) : SSet.{u})) x
  exact subsingleton_pi_of_joined hv (subsingleton_pi_iff_spheresBound.2 (spheresBound_cosk hn v))

/-- A path gives an edge of the singular set between the vertices of its ends. -/
theorem exists_singular_edge {T : TopCat.{u}} {x y : T} (h : Joined x y) :
    ∃ e : (TopCat.toSSet.obj T) _⦋1⦌,
      (TopCat.toSSet.obj T).δ 1 e = TopCat.toSSetObj₀Equiv.symm x ∧
        (TopCat.toSSet.obj T).δ 0 e = TopCat.toSSetObj₀Equiv.symm y := by
  obtain ⟨γ⟩ := h
  have key : ∀ (i j : Fin 2), i.succAbove (0 : Fin 1) = j →
      ∀ z : _root_.stdSimplex ℝ (Fin 1), _root_.stdSimplex.map i.succAbove z =
        _root_.stdSimplex.vertex (S := ℝ) j := fun i j hij z => by
    rw [show z = _root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1) from Subsingleton.elim _ _,
      _root_.stdSimplex.map_vertex, hij]
  refine ⟨(TopCat.toSSetObjEquiv T (op ⦋1⦌)).symm
    ⟨fun z => γ (stdSimplexHomeomorphUnitInterval z),
      γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩, ?_, ?_⟩
  · refine (TopCat.toSSetObjEquiv T (op ⦋0⦌)).injective (ContinuousMap.ext fun z => ?_)
    refine (congrArg (fun w => γ (stdSimplexHomeomorphUnitInterval w)) (key 1 0 rfl z)).trans ?_
    exact (congrArg γ (by simp)).trans γ.source
  · refine (TopCat.toSSetObjEquiv T (op ⦋0⦌)).injective (ContinuousMap.ext fun z => ?_)
    refine (congrArg (fun w => γ (stdSimplexHomeomorphUnitInterval w)) (key 0 1 rfl z)).trans ?_
    exact (congrArg γ (by simp)).trans γ.target

/-- The realised coskeleton of a simplicial set whose vertices are joined to one vertex by edges is
path connected. -/
theorem pathConnectedSpace_cosk {N : ℕ} (v : X _⦋0⦌)
    (h : ∀ w : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ X.δ 0 e = w) :
    PathConnectedSpace (SSet.toTop.obj ((SimplicialObject.cosk N).obj X : SSet.{u})) := by
  refine SSet.pathConnectedSpace_toTop (v := (coskUnit N X).app (op ⦋0⦌) v) fun w => ?_
  obtain ⟨w, rfl⟩ := (bijective_coskUnit N X (Nat.zero_le _)).2 w
  obtain ⟨e, h₁, h₀⟩ := h w
  exact ⟨(coskUnit N X).app (op ⦋1⦌) e, by rw [← SSet.δ_naturality_apply, h₁],
    by rw [← SSet.δ_naturality_apply, h₀]⟩

/-- **The truncations of a path connected space are path connected.** -/
theorem pathConnectedSpace_postnikovTruncation (m : ℕ) (X : PointedTopCat.{u})
    [PathConnectedSpace X.right] : PathConnectedSpace ((postnikovTruncation m).obj X).right :=
  pathConnectedSpace_cosk (X := TopCat.toSSet.obj X.right) (singularVertex X) fun w => by
      obtain ⟨y, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective w
      exact exists_singular_edge (PathConnectedSpace.joined X.pt y)

/-- In the singular set of a space the spheres bound in the dimensions in which the homotopy groups
vanish. -/
theorem spheresBound_singular {T : TopCat.{u}} (x : T) {n : ℕ}
    (h : Subsingleton (π_ (n + 1) T x)) :
    SpheresBound (X := TopCat.toSSet.obj T) (TopCat.toSSetObj₀Equiv.symm x) n := by
  have : Subsingleton (π_ (n + 1) ((𝟭 TopCat.{u}).obj T) x) := h
  exact subsingleton_pi_iff_spheresBound.1
    (CobordismProgram.Realization.bijective_piMap_counit x n).1.subsingleton

/-- **The truncations of a path connected space have no more homotopy groups than the space.** -/
theorem subsingleton_pi_postnikovTruncation (m i : ℕ) (X : PointedTopCat.{u})
    [PathConnectedSpace X.right] (hX : ∀ x : X.right, Subsingleton (π_ i X.right x))
    (x : ((postnikovTruncation m).obj X).right) :
    Subsingleton (π_ i ((postnikovTruncation m).obj X).right x) := by
  have hc := pathConnectedSpace_postnikovTruncation m X
  rcases i with _ | n
  · have : Subsingleton (ZerothHomotopy ((postnikovTruncation m).obj X).right) :=
      (pathConnectedSpace_iff_zerothHomotopy.1 hc).2
    exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  rcases Nat.lt_or_ge (n + 1) (m + 1) with hn | hn
  · have := kanComplex_cosk (N := m + 1) (X := TopCat.toSSet.obj X.right)
    refine subsingleton_pi_of_joined
      (PathConnectedSpace.joined x ((postnikovTruncation m).obj X).pt) ?_
    exact subsingleton_pi_iff_spheresBound.2 ((spheresBound_singular X.pt (hX X.pt)).cosk hn)
  · exact isNType_postnikovTruncation m X (n + 1) (by exact_mod_cast hn) x

end ComplementaryLemmas

end
