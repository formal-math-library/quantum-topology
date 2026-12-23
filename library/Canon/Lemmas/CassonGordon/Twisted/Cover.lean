/-
The covering space of a singular one-cocycle.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Bordism.Lagrangian
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The covering of a cocycle

Let `a` be a singular `1`-cocycle of a space `X` with values in an abelian group `G`.  A map
`p : E → X` with a function `b : E → G` is a cover of `a` when the pull-back of `a` to an edge of
`E` is the difference of `b` at its ends and every simplex of `X` has exactly one lift for every
value of `b` at the vertex `0`.  Where `a` is exact near every point of a locally path connected
space such a cover is built from the local cocycle of the differences of the local primitives;
there `G` acts by quotient covering transformations and `b` is equivariant.

## Main definitions

* `Knot.CassonGordon.IsCocycleCover a p b`.

## Main results

* `Knot.CassonGordon.exists_isCocycleCover`: existence, with the deck transformations.
* `Knot.CassonGordon.IsCocycleCover.prod`: covers of the components of `a` compose.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology Filter

noncomputable section

namespace Knot.CassonGordon

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- The map `p` with the function `b` is a cover of the `1`-cochain `a`: on edges the pull-back
of `a` is the increase of `b`, and simplices lift uniquely with a prescribed value of `b` at the
vertex `0`. -/
structure IsCocycleCover (a : singularCochain X G 1) (p : C(E, X)) (b : E → G) : Prop where
  /-- The pull-back of `a` is the increase of `b` along edges. -/
  edge : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
    b (toMap e (stdSimplex.vertex 0)) + a (singularSimplexMap 1 p e) =
      b (toMap e (stdSimplex.vertex 1))
  /-- Every simplex has one lift with a given value of `b` at the vertex `0`. -/
  lift : ∀ (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (g : G),
    ∃! τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌,
      singularSimplexMap n p τ = σ ∧ b (toMap τ (stdSimplex.vertex 0)) = g

/-- Composed simplices have composed maps. -/
theorem singularSimplexMap_comp {Z : Type} [TopologicalSpace Z] (n : ℕ) (g : C(Y, Z))
    (f : C(X, Y)) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularSimplexMap n (g.comp f) σ = singularSimplexMap n g (singularSimplexMap n f σ) :=
  ext_toMap fun _ => rfl

/-- A cover of the first component followed by a cover of the pulled back second component is a
cover of the cocycle. -/
theorem IsCocycleCover.prod {a : singularCochain X (G × H) 1} {p : C(Y, X)} {b : Y → G}
    {q : C(E, Y)} {c : E → H} (hp : IsCocycleCover (fun σ => (a σ).1) p b)
    (hq : IsCocycleCover (fun σ => (a (singularSimplexMap 1 p σ)).2) q c) :
    IsCocycleCover a (p.comp q) fun e => (b (q e), c e) where
  edge e := Prod.ext
    (by simpa [singularSimplexMap_comp, toMap_singularSimplexMap] using
      hp.edge (singularSimplexMap 1 q e))
    (by simpa [singularSimplexMap_comp] using hq.edge e)
  lift n σ g := by
    obtain ⟨ρ, ⟨hρ, hρb⟩, hρu⟩ := hp.lift n σ g.1
    obtain ⟨τ, ⟨hτ, hτc⟩, hτu⟩ := hq.lift n ρ g.2
    refine ⟨τ, ⟨by rw [singularSimplexMap_comp, hτ, hρ], Prod.ext ?_ hτc⟩, ?_⟩
    · rw [← hρb, ← hτ]
      rfl
    · rintro τ' ⟨h1, h2⟩
      refine hτu τ' ⟨hρu _ ⟨by rw [← singularSimplexMap_comp, h1], ?_⟩, congrArg Prod.snd h2⟩
      rw [← congrArg Prod.fst h2]
      rfl

section Action

variable {φ : X → X → Multiplicative G}

/-- The translations of the total space of a local cocycle by the group. -/
instance : AddAction G (IsLocalCocycle.Total φ) where
  vadd g e := ⟨e.point, Multiplicative.ofAdd g * e.value⟩
  zero_vadd _ := IsLocalCocycle.Total.ext rfl (one_mul _)
  add_vadd _ _ _ := IsLocalCocycle.Total.ext rfl (mul_assoc _ _ _)

omit [TopologicalSpace X] in
/-- A translation keeps the point and multiplies the value. -/
theorem vadd_def (g : G) (e : IsLocalCocycle.Total φ) :
    g +ᵥ e = ⟨e.point, Multiplicative.ofAdd g * e.value⟩ :=
  rfl

/-- The set of the sheet through a point over a set of the base is open. -/
theorem isOpen_sheet {x : X} {U : Set X} (hU : IsOpen U)
    (hx : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, φ x z = φ x y * φ y z) (v : Multiplicative G) :
    IsOpen (Set.ofPred fun e : IsLocalCocycle.Total φ =>
      e.point ∈ U ∧ e.value = v * φ x e.point) := by
  rintro ⟨y, h⟩ ⟨hy : y ∈ U, rfl : h = v * φ x y⟩
  filter_upwards [hU.mem_nhds hy, hx y hy] with z hz hz'
  exact ⟨hz, by simp only [hz', mul_assoc]⟩

/-- The total space of a local cocycle is a quotient covering for the group. -/
theorem isAddQuotientCoveringMap_point (hφ : IsLocalCocycle φ) :
    IsAddQuotientCoveringMap (IsLocalCocycle.Total.point : IsLocalCocycle.Total φ → X) G where
  toIsQuotientMap := hφ.isCoveringMap.isLocalHomeomorph.isOpenMap.isQuotientMap
    (IsLocalCocycle.continuous_point φ) fun x => ⟨⟨x, 1⟩, rfl⟩
  continuous_const_vadd g := IsLocalCocycle.continuous_mul_left (Multiplicative.ofAdd g)
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    refine ⟨fun h => ⟨Multiplicative.toAdd (e₁.value * e₂.value⁻¹),
      IsLocalCocycle.Total.ext h.symm ?_⟩, fun ⟨g, hg⟩ => hg ▸ rfl⟩
    change Multiplicative.ofAdd (Multiplicative.toAdd (e₁.value * e₂.value⁻¹)) * e₂.value = e₁.value
    rw [ofAdd_toAdd, inv_mul_cancel_right]
  disjoint e := by
    obtain ⟨U, hU, hUo, heU⟩ := eventually_nhds_iff.1 (hφ.trans e.point)
    refine ⟨_, (isOpen_sheet hUo hU e.value).mem_nhds
      ⟨heU, by rw [hφ.self, mul_one]⟩, fun g hg => ?_⟩
    obtain ⟨e', ⟨d, ⟨-, hd⟩, rfl⟩, -, he'⟩ := hg
    simp only [vadd_def, hd] at he'
    exact mul_eq_right.1 he'

end Action

variable [LocallyPathConnectedSpace X]

/-- **A cocycle that is exact near every point has a cover**, with `G` acting on it by quotient
covering transformations that translate the values of `b`. -/
theorem exists_isCocycleCover {a : singularCochain X G 1}
    (ha : a ∈ singularCocyclesB ℤ X G 1)
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ f : X → G, ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      (∀ s, toMap e s ∈ U) →
        a e = f (toMap e (stdSimplex.vertex 1)) - f (toMap e (stdSimplex.vertex 0))) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction G E) (p : C(E, X)) (b : E → G),
      IsAddQuotientCoveringMap p G ∧ IsCocycleCover a p b ∧ ∀ g e, b (g +ᵥ e) = g + b e := by
  choose U hU f hf using hloc
  let φ : X → X → Multiplicative G := fun x y => Multiplicative.ofAdd (f x y - f x x)
  have hone : a ∈ SingularCochain.oneCocycles X G := by
    have h := (singularCocycles_one_eq ℤ X G).le ha
    exact h
  have hφ : IsLocalCocycle φ := by
    refine ⟨fun x => by simp [φ], fun x => ?_⟩
    filter_upwards [eventually_mem_nhds_iff.2 (hU x)] with y hy
    set V : Set X := interior (U x) ∩ interior (U y)
    have hyV : y ∈ V := ⟨mem_interior_iff_mem_nhds.2 hy, mem_interior_iff_mem_nhds.2 (hU y)⟩
    filter_upwards [((isOpen_interior.inter isOpen_interior).pathComponentIn y).mem_nhds
      (mem_pathComponentIn_self hyV)] with z hz
    obtain ⟨γ, hγ⟩ := hz
    have key : ∀ w, V ⊆ U w → a (ofPath γ) = f w z - f w y := fun w hw => by
      rw [hf w (ofPath γ) fun s => hw (by rw [toMap_ofPath]; exact hγ _)]
      congr 2 <;> simp [toMap_ofPath]
    simp only [φ, ← ofAdd_add]
    congr 1
    rw [← (key x (Set.inter_subset_left.trans interior_subset)).symm.trans
      (key y (Set.inter_subset_right.trans interior_subset))]
    abel
  refine ⟨IsLocalCocycle.Total φ, inferInstance, inferInstance,
    ⟨IsLocalCocycle.Total.point, IsLocalCocycle.continuous_point φ⟩,
    fun e => Multiplicative.toAdd e.value, isAddQuotientCoveringMap_point hφ, ⟨fun e => ?_,
      fun n σ g => ?_⟩, fun g e => by simp [vadd_def]⟩
  · let p : C(IsLocalCocycle.Total φ, X) :=
      ⟨IsLocalCocycle.Total.point, IsLocalCocycle.continuous_point φ⟩
    let c : C(ℝ, IsLocalCocycle.Total φ) := (toMap e).comp
      ((⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩ :
        C(unitInterval, stdSimplex ℝ (Fin 2))).comp SingularCochain.clampI)
    let h : ℝ → G := fun t => Multiplicative.toAdd (c t).value - a (seg (p.comp c) 0 t)
    have hlc : IsLocallyConstant h := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      set x := (c t).point
      obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (hφ.trans x)
      have hO := isOpen_sheet (hWo.inter isOpen_interior)
        (fun y hy => hW y hy.1) (c t).value (U := W ∩ interior (U x)) (x := x)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage c.continuous) t
        ⟨⟨hxW, mem_interior_iff_mem_nhds.2 (hU x)⟩, by rw [hφ.self, mul_one]⟩
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      have hseg : a (seg (p.comp c) t s) = f x (c s).point - f x x := by
        rw [hf x (seg (p.comp c) t s) fun z => ?_]
        · congr 2 <;> simp [seg, affineSimplex, affine_pair, p, x]
        · have hz : affine ![t, s] z ∈ Metric.ball t ε := by
            rw [affine_pair]
            exact (convex_ball t ε) (Metric.mem_ball_self hε) hs
              (sub_nonneg.2 (coord_one_mem z).2) (coord_one_mem z).1 (sub_add_cancel _ _)
          simpa [seg, affineSimplex, p] using interior_subset (hball hz).1.2
      change Multiplicative.toAdd (c s).value - _ = Multiplicative.toAdd (c t).value - _
      rw [(hball hs).2, SingularCochain.map_seg_add hone (p.comp c) 0 t s, hseg]
      simp [φ]
    have h01 := hlc.apply_eq_of_preconnectedSpace 0 1
    have hc0 : c 0 = toMap e (stdSimplex.vertex 0) := by
      change toMap e (stdSimplexHomeomorphUnitInterval.symm (SingularCochain.clampI 0)) = _
      rw [SingularCochain.clampI_zero, ← stdSimplexHomeomorphUnitInterval_zero,
        Homeomorph.symm_apply_apply]
    have hc1 : c 1 = toMap e (stdSimplex.vertex 1) := by
      change toMap e (stdSimplexHomeomorphUnitInterval.symm (SingularCochain.clampI 1)) = _
      rw [SingularCochain.clampI_one, ← stdSimplexHomeomorphUnitInterval_one,
        Homeomorph.symm_apply_apply]
    have hs : seg (p.comp c) 0 1 = singularSimplexMap 1 p e := ext_toMap fun z => by
      simp only [seg, affineSimplex, toMap_ofMap, toMap_singularSimplexMap]
      change p (toMap e (stdSimplexHomeomorphUnitInterval.symm
        (SingularCochain.clampI (affine ![(0 : ℝ), 1] z)))) = p (toMap e z)
      rw [affine_zero_one, show SingularCochain.clampI (z 1) = ⟨z 1, coord_one_mem z⟩ from
        SingularCochain.clampI_coe ⟨z 1, coord_one_mem z⟩]
      congr 2
      rw [Homeomorph.symm_apply_eq]
      rfl
    simp only [h, SingularCochain.map_seg_self hone, sub_zero, hc0, hc1, hs] at h01
    exact eq_sub_iff_add_eq.1 h01
  · have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
    have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
    obtain ⟨F, ⟨hF0, hF⟩, hFu⟩ := hφ.isCoveringMap.existsUnique_continuousMap_lifts (toMap σ)
      (stdSimplex.vertex 0) ⟨toMap σ (stdSimplex.vertex 0), Multiplicative.ofAdd g⟩ rfl
    refine ⟨ofMap F, ⟨ext_toMap fun z => ?_, by simp [hF0]⟩, ?_⟩
    · rw [toMap_singularSimplexMap, toMap_ofMap]
      exact congrFun hF z
    · rintro τ ⟨hτ, hτg⟩
      rw [← ofMap_toMap τ]
      refine congrArg ofMap (hFu (toMap τ) ⟨IsLocalCocycle.Total.ext ?_ ?_, ?_⟩)
      · change _ = toMap σ (stdSimplex.vertex 0)
        rw [← hτ]
        rfl
      · exact hτg ▸ (ofAdd_toAdd _).symm
      · rw [← hτ]
        rfl

end Knot.CassonGordon
