/-
Decorated spheres triangulate spheres with smooth labelled strata.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.SpheresAgree
import Canon.Lemmas.DefectTQFT.Bord.StrataFrontier
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalModels
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothModels
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothStrata
import Canon.Lemmas.DefectTQFT.SmoothBord.TopOriented
import Canon.Lemmas.OrientedStratified.SphereReflection
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace

/-!
# The stratified sphere of a decorated complex

A complex of dimension at most three that is a decorated sphere triangulates the standard oriented
sphere with smooth labelled strata.

## Main result

* `DefectTQFT.exists_mem_modelledSpheres`
-/

open Set Filter Topology OrientedStratified
open FurtherNotions.DefectData (nonempty_homeomorph_joinSphere)

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ}

/-- The realisation of a decorated sphere is a sphere. -/
theorem DefectData.IsSphere.nonempty_homeomorph {D : DefectData.{u} n}
    {P : StratifiedComplex D.Label 0} (hP : D.IsSphere P) : Nonempty (P.Space ≃ₜ UnitSphere n) := by
  obtain ⟨-, o, ⟨e⟩⟩ := hP
  obtain ⟨f⟩ := nonempty_homeomorph_joinSphere (L := bulkLabels n) (o := o) (y := ⟨⟨⟩, rfl⟩)
    (Nat.zero_le (n + 1))
  exact ⟨P.underlyingSpace.trans (e.toHomeomorph.trans f)⟩

/-- The labels of a complex are labels of the strata that it triangulates. -/
theorem exists_decorated_of_frontier {n : ℕ} {L : Fin (n + 1) → Type u}
    {P : StratifiedComplex L 0} (hP : P.Frontier) {X : Type} [TopologicalSpace X]
    {M : Stratification fullSpace n X} {h : P.Space ≃ₜ X}
    (hM : ∀ {x y}, P.labelAt x = some y → h x ∈ M.stratum y.1) :
    ∃ N : Decorated fullSpace L X, N.toStratification = M ∧
      ∀ x, P.labelAt x = some (N.label (h x)) := by
  choose l hl using fun x : P.Space => Option.isSome_iff_exists.1 x.2.2.2.1
  have hl' : ∀ x, P.labelAt x = some (l x) := hl
  refine ⟨{ toStratification := M
            label := fun y => l (h.symm y)
            mem_stratum := fun y => by simpa using hM (hl' (h.symm y))
            isLocallyConstant := fun j => (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_ },
    rfl, fun x => by simpa using hl' x⟩
  have h1 : Tendsto (fun z : M.stratum j => h.symm z) (𝓝 y) (𝓝 (h.symm y)) :=
    (h.symm.continuous.comp continuous_subtype_val).tendsto y
  filter_upwards [h1.eventually (eventually_support_subset _)] with z hz
  rcases hP (hl' (h.symm z)) hz (hl' (h.symm y)) with h2 | h2
  · exact h2.symm
  · have hy := hM (hl' (h.symm y))
    have hz := hM (hl' (h.symm z))
    rw [h.apply_symm_apply] at hy hz
    have h3 := M.stratum_unique hy y.2
    have h4 := M.stratum_unique hz z.2
    omega

/-- **The manifold of a decorated sphere.**  A decorated sphere of positive dimension at most three
triangulates the standard oriented sphere with smooth labelled strata that are modelled on the
adjacency maps. -/
theorem exists_mem_modelledSpheres (hn : n + 1 ≤ 3) {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} (hP : D.IsSphere P) :
    ∃ M ∈ modelledSpheres ((adjacencyLevel (n + 1)).models F),
      ∃ h : P.Space ≃ₜ UnitSphere (n + 1), P.IsDecoratedTriangulation M h := by
  have hloc (x : P.Space) : ∃ T ∈ (adjacencyLevel (n + 1)).models F, ∃ g : Euc (n + 1) → P.Space,
      x ∈ range g ∧ P.IsOpenPart T.toStratification T.label g := by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
    obtain ⟨-, ⟨T, hT, rfl⟩, g, hxg, -, hg⟩ := isLocally_of_isModelledAt hF
      (hP.1 v (mem_vertices_of_mem x.2.2.2.1 hv))
      ((x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support _ v).2 hv)) univ univ_mem
    exact ⟨T, hT, g, hxg, hg⟩
  have hman (x : P.Space) : P.IsManifoldAt (n + 1) x := by
    obtain ⟨T, -, g, ⟨y, rfl⟩, hg⟩ := hloc x
    exact hg.isManifoldAt y
  -- smooth strata for each homeomorphism with the sphere
  have key (h : P.Space ≃ₜ UnitSphere (n + 1)) :
      ∃ M : Decorated fullSpace D.Label (UnitSphere (n + 1)),
        P.IsOpenPart M.toStratification M.label h.symm := by
    choose l hl using fun x : P.Space => Option.isSome_iff_exists.1 x.2.2.2.1
    obtain ⟨S, hS⟩ := exists_isOpenPart (l := l ∘ h.symm) rfl hn h.symm.isOpenEmbedding
      (fun _ => hman _) fun _ => hl _
    obtain ⟨M, rfl, hM⟩ := exists_decorated_of_frontier (M := S) (h := h)
      (frontier_of_isModelledAt D.exists_isDefectSphere P hP.1) fun {x y} hy => by
        obtain ⟨j, hj, hx⟩ := hS.mem_stratum (h x)
        rw [Function.comp_apply, h.symm_apply_apply, Option.some_inj.1 ((hl x).symm.trans hy)] at hj
        exact hj ▸ hx
    refine ⟨M, (funext fun x => ?_ : l ∘ h.symm = M.label) ▸ hS⟩
    exact Option.some_inj.1 ((hl _).symm.trans ((hM _).trans (by rw [h.apply_symm_apply])))
  obtain ⟨ρ, hρ⟩ := exists_reflection n
  obtain ⟨h₀⟩ := hP.nonempty_homeomorph
  obtain ⟨M₀, hM₀⟩ := key h₀
  obtain ⟨M₁, hM₁⟩ := key (h₀.trans ρ.symm)
  obtain ⟨M, h, hM, hS⟩ : ∃ (M : Decorated fullSpace D.Label (UnitSphere (n + 1)))
      (h : P.Space ≃ₜ UnitSphere (n + 1)), P.IsOpenPart M.toStratification M.label h.symm ∧
        M.IsSphereOriented :=
    (hρ fun x => hM₁.isIsoAt rfl hM₀ (φ := ρ) (fun _ => rfl) (fun _ => iff_of_true
      (Stratification.mem_interiorPoints_fullSpace _ _)
      (Stratification.mem_interiorPoints_fullSpace _ _)) x).elim
      (fun h => ⟨_, _, hM₀, h⟩) fun h => ⟨_, _, hM₁, h⟩
  have hF' (x) : M.IsModelledAt ((adjacencyLevel (n + 1)).models F) x := by
    obtain ⟨T, hT, g, hx, hg⟩ := hloc (h.symm x)
    exact hM.isModelledAt hn hT hg (by simp) hx
  refine ⟨M, ⟨isFrontierFinite_univ hP.1 (h := h) fun {x y} hy => ?_, hS,
    Stratification.isTopOriented_of_forall fun x => ?_, hF'⟩, h, hM.isLabelledTriangulation
      (neatAt_fullSpace _) fun _ _ => Stratification.mem_interiorPoints_fullSpace _ _⟩
  · obtain ⟨j, hj, hx⟩ := hM.mem_stratum (h x)
    rw [← Option.some_inj.1 ((hM.labelAt_eq _).symm.trans ((congrArg _ (h.symm_apply_apply x)).trans
      hy))]
    exact ⟨j, hj, hx⟩
  · obtain ⟨T, hT, f, -, ⟨y, rfl⟩, h⟩ := hF' x
    exact ((isTopOriented_of_mem_models hT).topOrientedAt y).map (h y).1

end DefectTQFT
