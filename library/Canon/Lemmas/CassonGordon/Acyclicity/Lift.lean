import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.SingularCohomology.FirstCohomology

/-!
# Maps into the cover of a cocycle

A map `f` into a space with a cocycle `a`, together with a primitive `c` of the pull-back of `a`,
has one lift to a cover of `a` whose values are `c`; a pulled back cocycle has a primitive when it
vanishes on all loops.

## Main results

* `Knot.CassonGordon.IsCocycleCover.exists_lift`: the lift.
* `Knot.CassonGordon.IsCocycleCover.eq_of_eq`: a point is determined by its image and its value.
* `Knot.CassonGordon.exists_primitive_of_forall_loop`: primitives on path connected spaces.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology Set

noncomputable section

namespace Knot.CassonGordon

variable {X Y A E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
  [TopologicalSpace E] {G : Type} [AddCommGroup G]
  {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The image of the simplex at a point is the simplex at the image. -/
theorem singularSimplexMap_vertexAt (f : C(Y, X)) (y : Y) :
    singularSimplexMap 0 f (vertexAt y) = vertexAt (f y) :=
  ext_toMap fun z => by
    rw [toMap_singularSimplexMap, vertexAt, vertexAt, toMap_ofMap, toMap_ofMap]
    rfl

/-- The value at the vertex of the simplex at a point is the point. -/
theorem toMap_vertexAt (y : Y) (z : stdSimplex ℝ (Fin 1)) : toMap (vertexAt y) z = y := by
  rw [vertexAt, toMap_ofMap]
  rfl

/-- The first vertex of the simplex of a path is its source. -/
theorem toMap_ofPath_vertex_zero {y y' : Y} (γ : Path y y') :
    toMap (ofPath γ) (stdSimplex.vertex 0) = y := by
  rw [toMap_ofPath]
  refine (congrArg γ (Subtype.ext ?_)).trans γ.source
  simp [stdSimplex.vertex]

/-- The second vertex of the simplex of a path is its target. -/
theorem toMap_ofPath_vertex_one {y y' : Y} (γ : Path y y') :
    toMap (ofPath γ) (stdSimplex.vertex 1) = y' := by
  rw [toMap_ofPath]
  refine (congrArg γ (Subtype.ext ?_)).trans γ.target
  simp [stdSimplex.vertex]

/-- A point of a cover is determined by its image and its value. -/
theorem IsCocycleCover.eq_of_eq (hp : IsCocycleCover a p b) {e e' : E} (h : p e = p e')
    (hb : b e = b e') : e = e' := by
  obtain ⟨τ, -, hu⟩ := hp.lift 0 (vertexAt (p e)) (b e)
  refine vertexAt_injective ((hu _ ⟨singularSimplexMap_vertexAt p e, ?_⟩).trans
    (hu _ ⟨?_, ?_⟩).symm)
  · rw [toMap_vertexAt]
  · rw [singularSimplexMap_vertexAt, h]
  · rw [toMap_vertexAt, hb]

/-- Every point and value has a point of the cover over it. -/
theorem IsCocycleCover.exists_point (hp : IsCocycleCover a p b) (x : X) (g : G) :
    ∃ e, p e = x ∧ b e = g := by
  obtain ⟨τ, ⟨hτ, hg⟩, -⟩ := hp.lift 0 (vertexAt x) g
  obtain ⟨e, rfl⟩ := exists_vertexAt τ
  rw [singularSimplexMap_vertexAt] at hτ
  exact ⟨e, vertexAt_injective hτ, by rwa [toMap_vertexAt] at hg⟩

/-- **The lift to a cover**: a map with a primitive of the pulled back cocycle has a lift with
these values. -/
theorem IsCocycleCover.exists_lift [LocallyPathConnectedSpace A] (hp : IsCocycleCover a p b)
    (hloc : IsLocalHomeomorph p) (f : C(A, X)) (c : A → G)
    (hc : ∀ e, c (toMap e (stdSimplex.vertex 0)) + a (singularSimplexMap 1 f e) =
      c (toMap e (stdSimplex.vertex 1))) :
    ∃ h : C(A, E), (∀ y, p (h y) = f y) ∧ ∀ y, b (h y) = c y := by
  choose h hph hbh using fun y => hp.exists_point (f y) (c y)
  refine ⟨⟨h, continuous_iff_continuousAt.2 fun y => ?_⟩, hph, hbh⟩
  obtain ⟨Φ, hΦ, hpΦ⟩ := hloc (h y)
  have hf : f y ∈ Φ.target := hph y ▸ hpΦ ▸ Φ.map_source hΦ
  obtain ⟨W, ⟨hWn, hWc⟩, hW⟩ := (LocallyPathConnectedSpace.path_connected_basis y).mem_iff.1
    ((f.continuous.isOpen_preimage _ Φ.open_target).mem_nhds hf)
  refine ContinuousAt.congr (f := Φ.symm ∘ f)
    ((Φ.continuousAt_symm hf).comp f.continuous.continuousAt) ?_
  filter_upwards [hWn] with z hz
  have hp' : ∀ {w}, w ∈ Φ.target → p (Φ.symm w) = w := fun hw => by
    rw [hpΦ]; exact Φ.right_inv hw
  refine hp.eq_of_eq ((hp' (hW hz)).trans (hph z).symm) ?_
  obtain ⟨γ, hγ⟩ := hWc.joinedIn y (mem_of_mem_nhds hWn) z hz
  let Γ : Path (Φ.symm (f y)) (Φ.symm (f z)) :=
    γ.map' ((Φ.continuousOn_symm.comp f.continuous.continuousOn fun _ h => h).mono
      (by rintro _ ⟨t, rfl⟩; exact hW (hγ t)))
  have e0 : Φ.symm (f y) = h y := by
    rw [← hph y, hpΦ]
    exact Φ.left_inv hΦ
  have h1 := hp.edge (ofPath Γ)
  rw [toMap_ofPath_vertex_zero, toMap_ofPath_vertex_one, congrArg b e0, hbh y] at h1
  have h2 := hc (ofPath γ)
  rw [toMap_ofPath_vertex_zero, toMap_ofPath_vertex_one] at h2
  have h3 : singularSimplexMap 1 p (ofPath Γ) = singularSimplexMap 1 f (ofPath γ) :=
    ext_toMap fun s => by
      rw [toMap_singularSimplexMap, toMap_singularSimplexMap, ContinuousMap.comp_apply,
        ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
      exact hp' (hW (hγ _))
  rw [h3, h2] at h1
  exact (hbh z).trans h1 |>.symm

/-- A cocycle has the same value on homotopic paths. -/
theorem apply_ofPath_eq_of_homotopic (ha : a ∈ singularCocyclesB ℤ X G 1) {x y : X}
    {γ γ' : Path x y} (h : γ.Homotopic γ') : a (ofPath γ) = a (ofPath γ') :=
  SingularCochain.map_ofPath_eq_of_homotopic ((singularCocycles_one_eq ℤ X G).le ha) h

/-- On a path connected space a cocycle that vanishes on the loops at one point has a
primitive. -/
theorem exists_primitive_of_forall_loop [PathConnectedSpace X]
    (ha : a ∈ singularCocyclesB ℤ X G 1) (x : X) (h : ∀ γ : Path x x, a (ofPath γ) = 0) :
    ∃ c : X → G, ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      c (toMap e (stdSimplex.vertex 0)) + a e = c (toMap e (stdSimplex.vertex 1)) := by
  let φ : SingularCochain.oneCocycles X G := ⟨a, (singularCocycles_one_eq ℤ X G).le ha⟩
  have h0 : SingularCochain.loopHom x φ = 0 := AddMonoidHom.ext fun q => by
    induction q using Additive.rec with
    | ofMul q =>
      induction q using Quotient.inductionOn with
      | h γ => exact h γ
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero x φ h0
  refine ⟨fun y => ψ (vertexAt y), fun e => ?_⟩
  have h1 : a e = ψ (vertexAt (toMap e (stdSimplex.vertex 1))) -
      ψ (vertexAt (toMap e (stdSimplex.vertex 0))) := by
    rw [← δ_zero_ofPath (edgePath e), ← δ_one_ofPath (edgePath e), ofPath_edgePath]
    exact hψ e
  rw [h1]
  abel

/-- The value rises along a path of the cover by the value of the cocycle on its image. -/
theorem IsCocycleCover.value_add (hp : IsCocycleCover a p b) {e e' : E} (Γ : Path e e') :
    b e + a (ofPath (Γ.map p.continuous)) = b e' := by
  have h := hp.edge (ofPath Γ)
  rw [toMap_ofPath_vertex_zero, toMap_ofPath_vertex_one] at h
  rwa [show singularSimplexMap 1 p (ofPath Γ) = ofPath (Γ.map p.continuous) from
    ext_toMap fun s => by
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
      rfl] at h

/-- Paths lift to a cover, the value rising by that of the cocycle. -/
theorem IsCocycleCover.exists_pathLift (hp : IsCocycleCover a p b) (hcov : IsCoveringMap p)
    (e : E) {y : X} (γ : Path (p e) y) :
    ∃ e', p e' = y ∧ b e' = b e + a (ofPath γ) ∧ ∃ Γ : Path e e', ∀ t, p (Γ t) = γ t := by
  obtain ⟨Γ₀, h₁, h₀⟩ : ∃ Γ : C(unitInterval, E), p ∘ Γ = γ ∧ Γ 0 = e :=
    hcov.exists_path_lifts γ.toContinuousMap e γ.source
  let Γ : Path e (Γ₀ 1) := { toContinuousMap := Γ₀, source' := h₀, target' := rfl }
  refine ⟨Γ₀ 1, (congrFun h₁ 1).trans γ.target, ?_, Γ, fun t => congrFun h₁ t⟩
  rw [← hp.value_add Γ]
  congr 2
  refine ext_toMap fun s => ?_
  rw [toMap_ofPath, toMap_ofPath]
  exact congrFun h₁ _

/-- A cover is path connected when the loops at one point take every value. -/
theorem IsCocycleCover.pathConnectedSpace [PathConnectedSpace X] (hp : IsCocycleCover a p b)
    (hcov : IsCoveringMap p) (ha : a ∈ singularCocyclesB ℤ X G 1) (x : X)
    (h : ∀ g, ∃ γ : Path x x, a (ofPath γ) = g) : PathConnectedSpace E := by
  obtain ⟨e₀, he₀, hb₀⟩ := hp.exists_point x 0
  subst he₀
  suffices h1 : ∀ e, Joined e₀ e from ⟨⟨e₀⟩, fun e e' => (h1 e).symm.trans (h1 e')⟩
  intro e
  let γ := PathConnectedSpace.somePath (p e₀) (p e)
  obtain ⟨δ, hδ⟩ := h (b e - a (ofPath γ))
  obtain ⟨e', he', hb', Γ, -⟩ := hp.exists_pathLift hcov e₀ (δ.trans γ)
  rw [SingularCochain.map_ofPath_trans ((singularCocycles_one_eq ℤ X G).le ha), hδ, hb₀, zero_add,
    sub_add_cancel] at hb'
  exact hp.eq_of_eq he' hb' ▸ ⟨Γ⟩

end Knot.CassonGordon
