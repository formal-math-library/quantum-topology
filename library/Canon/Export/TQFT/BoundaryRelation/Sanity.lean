/-
Tests for linear relations and for the relation determined by a bordism.
-/
import Canon.Export.TQFT.BoundaryRelation
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Bordism.Circle
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Lemmas.LinearAlgebra.LagrangianRelation
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Data.Rel
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for the relation determined by a bordism

* The graph of a linear map carries a submodule forwards to its image and backwards to its
  preimage; the converse relation exchanges the two.
* A line of `ℚ × ℚ` and the relation `⊥ × ⊤` give values which tell image from preimage.
* Multiplication on a field: the diagonal and the antidiagonal are Lagrangian relations, the zero
  and the whole relation are not, and changing the sign of the target form destroys the property.
* Image and preimage are those of the underlying relation of sets; a Lagrangian subspace is a
  Lagrangian relation from the zero space; an isometry of the symplectic plane has a Lagrangian
  graph and doubling has not; a Lagrangian relation carries Lagrangian subspaces to Lagrangian
  subspaces.  The relation of the disc is zero.
* The relation of a bordism carries subspaces as `pushLagrangian` and `pullLagrangian` do; it is
  a Lagrangian relation; that of a cylinder is the diagonal, that of a mapping cylinder is the
  converse graph of the pull-back.  On the torus the diagonal is neither zero nor everything and
  is not Lagrangian for the sum of the forms, and the Dehn twist gives another relation.
-/

noncomputable section

namespace Export

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

section Relation

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The image consists of the elements related to an element of the submodule. -/
theorem mem_relationImage_iff (R : Submodule K (V × W)) (L : Submodule K V) (w : W) :
    w ∈ relationImage R L ↔ ∃ v ∈ L, (v, w) ∈ R := by
  constructor
  · rintro ⟨⟨v, w'⟩, ⟨hR, hv, -⟩, rfl⟩
    exact ⟨v, hv, hR⟩
  · rintro ⟨v, hv, hR⟩
    exact ⟨(v, w), ⟨hR, hv, trivial⟩, rfl⟩

/-- The preimage consists of the elements related to an element of the submodule. -/
theorem mem_relationPreimage_iff (R : Submodule K (V × W)) (L : Submodule K W) (v : V) :
    v ∈ relationPreimage R L ↔ ∃ w ∈ L, (v, w) ∈ R := by
  constructor
  · rintro ⟨⟨v', w⟩, ⟨hR, -, hw⟩, rfl⟩
    exact ⟨w, hw, hR⟩
  · rintro ⟨w, hw, hR⟩
    exact ⟨(v, w), ⟨hR, trivial, hw⟩, rfl⟩

/-- The graph of a linear map carries a submodule to its image under the map. -/
theorem relationImage_graph (f : V →ₗ[K] W) (L : Submodule K V) :
    relationImage f.graph L = L.map f := by
  ext w
  simp only [mem_relationImage_iff, LinearMap.mem_graph_iff, Submodule.mem_map, eq_comm]

/-- The graph of a linear map carries a submodule back to its inverse image under the map. -/
theorem relationPreimage_graph (f : V →ₗ[K] W) (L : Submodule K W) :
    relationPreimage f.graph L = L.comap f := by
  ext v
  simp [mem_relationPreimage_iff, LinearMap.mem_graph_iff]

/-- The converse relation carries forwards what the relation carries back. -/
theorem relationImage_comap_swap (R : Submodule K (V × W)) (L : Submodule K W) :
    relationImage (R.comap ((LinearMap.snd K W V).prod (LinearMap.fst K W V))) L =
      relationPreimage R L := by
  ext v
  simp [mem_relationImage_iff, mem_relationPreimage_iff]

/-- Forwards and backwards, carrying is monotone. -/
theorem relationImage_mono (R : Submodule K (V × W)) {L L' : Submodule K V} (h : L ≤ L') :
    relationImage R L ≤ relationImage R L' := fun w hw => by
  obtain ⟨v, hv, hR⟩ := (mem_relationImage_iff R L w).1 hw
  exact (mem_relationImage_iff R L' w).2 ⟨v, h hv, hR⟩

/-- The image is the image under the relation of sets. -/
theorem coe_relationImage_eq_setRel_image (R : Submodule K (V × W)) (L : Submodule K V) :
    (relationImage R L : Set W) = SetRel.image (R : SetRel V W) L := by
  ext w
  exact ⟨fun ⟨p, ⟨hR, hL, _⟩, e⟩ => ⟨p.1, hL, e ▸ hR⟩,
    fun ⟨v, hv, hR⟩ => ⟨(v, w), ⟨hR, hv, trivial⟩, rfl⟩⟩

/-- The preimage is the preimage under the relation of sets. -/
theorem coe_relationPreimage_eq_setRel_preimage (R : Submodule K (V × W)) (L : Submodule K W) :
    (relationPreimage R L : Set V) = SetRel.preimage (R : SetRel V W) L := by
  ext v
  exact ⟨fun ⟨p, ⟨hR, _, hL⟩, e⟩ => ⟨p.2, hL, e ▸ hR⟩,
    fun ⟨w, hw, hR⟩ => ⟨(v, w), ⟨hR, trivial, hw⟩, rfl⟩⟩

/-- Along the diagonal a subspace is carried to itself, in both directions. -/
theorem relationImage_diagonal (L : Submodule K V) :
    relationImage (LinearMap.id (R := K) (M := V)).graph L = L ∧
      relationPreimage (LinearMap.id (R := K) (M := V)).graph L = L := by
  rw [relationImage_graph, relationPreimage_graph, Submodule.map_id, Submodule.comap_id]
  exact ⟨rfl, rfl⟩

/-- A product relation carries every subspace, zero too, to its second factor and back to its
first. -/
theorem relationImage_prod (P : Submodule K V) (Q : Submodule K W) (L : Submodule K V)
    (L' : Submodule K W) :
    relationImage (P.prod Q) L = Q ∧ relationPreimage (P.prod Q) L' = P := by
  refine ⟨le_antisymm ?_ fun w hw => ?_, le_antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨p, ⟨⟨-, hQ⟩, -⟩, rfl⟩
    exact hQ
  · exact ⟨(0, w), ⟨⟨P.zero_mem, hw⟩, L.zero_mem, trivial⟩, rfl⟩
  · rintro _ ⟨p, ⟨⟨hP, -⟩, -⟩, rfl⟩
    exact hP
  · exact ⟨(v, 0), ⟨⟨hv, Q.zero_mem⟩, trivial, L'.zero_mem⟩, rfl⟩

/-- Along the diagonal of the rational line zero goes to zero and the whole line to itself, in
both directions: the indeterminacy of a relation and its reach differ. -/
theorem relationImage_rat_diagonal :
    relationImage (LinearMap.id (R := ℚ) (M := ℚ)).graph ⊥ = ⊥ ∧
      relationPreimage (LinearMap.id (R := ℚ) (M := ℚ)).graph ⊥ = ⊥ ∧
      relationImage (LinearMap.id (R := ℚ) (M := ℚ)).graph ⊤ = ⊤ ∧
      relationPreimage (LinearMap.id (R := ℚ) (M := ℚ)).graph ⊤ = ⊤ :=
  ⟨(relationImage_diagonal ⊥).1, (relationImage_diagonal ⊥).2, (relationImage_diagonal ⊤).1,
    (relationImage_diagonal ⊤).2⟩

/-- A Lagrangian relation from the zero space is a Lagrangian subspace. -/
theorem isLagrangianRelation_bot_prod_iff [Subsingleton V] (β : LinearMap.BilinForm K V)
    (β' : LinearMap.BilinForm K W) (L : Submodule K W) :
    IsLagrangianRelation β β' ((⊥ : Submodule K V).prod L) ↔ β'.IsLagrangianB L := by
  have hv : ∀ a b : V, β a b = 0 := fun a b => by rw [Subsingleton.elim a 0]; simp
  have hmem : ∀ v : V, v ∈ (⊥ : Submodule K V) := fun v =>
    (Submodule.mem_bot K).2 (Subsingleton.elim v 0)
  constructor
  · rintro ⟨h, hmax⟩
    refine ⟨fun a ha b hb => ?_, fun L' hle hL' a ha => ?_⟩
    · simpa [hv] using h (0, a) ⟨hmem 0, ha⟩ (0, b) ⟨hmem 0, hb⟩
    · exact (hmax ((⊥ : Submodule K V).prod L') (fun p hp => ⟨hp.1, hle hp.2⟩)
        (fun p hp q hq => by simpa [hv] using hL' p.2 hp.2 q.2 hq.2)
        (show ((0 : V), a) ∈ _ from ⟨hmem 0, ha⟩)).2
  · rintro ⟨h, hmax⟩
    refine ⟨fun p hp q hq => by simpa [hv] using h p.2 hp.2 q.2 hq.2,
      fun R hle hR p hp => ⟨hmem p.1, ?_⟩⟩
    refine hmax (R.map (LinearMap.snd K V W)) (fun w hw => ?_) ?_ ⟨p, hp, rfl⟩
    · exact ⟨(0, w), hle ⟨hmem 0, hw⟩, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      simpa [hv] using hR a ha b hb

end Relation

section Values

/-- The relation `⊥ × ⊤` carries zero forwards to everything and back to zero. -/
theorem relation_bot_prod_top_values :
    relationImage ((⊥ : Submodule ℚ ℚ).prod (⊤ : Submodule ℚ ℚ)) ⊥ = ⊤ ∧
      relationPreimage ((⊥ : Submodule ℚ ℚ).prod (⊤ : Submodule ℚ ℚ)) ⊥ = ⊥ := by
  constructor
  · refine Submodule.eq_top_iff'.2 fun w => (mem_relationImage_iff _ _ w).2 ⟨0, ?_, ?_⟩ <;> simp
  · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨w, -, hR⟩ := (mem_relationPreimage_iff _ _ v).1 hv
    exact (Submodule.mem_bot ℚ).1 hR.1

/-- The graph of doubling carries the whole line to itself and zero to zero. -/
theorem relationImage_double_values :
    relationImage ((2 : ℚ) • LinearMap.id (R := ℚ) (M := ℚ)).graph ⊤ = ⊤ ∧
      relationImage ((2 : ℚ) • LinearMap.id (R := ℚ) (M := ℚ)).graph ⊥ = ⊥ := by
  refine ⟨?_, by rw [relationImage_graph, Submodule.map_bot]⟩
  rw [relationImage_graph, Submodule.map_top, LinearMap.range_eq_top]
  exact fun w => ⟨w / 2, by simp [mul_div_cancel₀]⟩

/-- For multiplication on `ℝ` the diagonal is a Lagrangian relation. -/
theorem isLagrangianRelation_diagonal :
    IsLagrangianRelation (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ)
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph := by
  refine LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun p => ?_
  simp only [LinearMap.mem_graph_iff, LinearMap.id_coe, id_eq]
  constructor
  · intro h q hq
    simp [h, hq]
  · intro h
    have := h (1, 1) rfl
    simp at this
    linarith

/-- For multiplication on `ℝ` the antidiagonal is a Lagrangian relation. -/
theorem isLagrangianRelation_antidiagonal :
    IsLagrangianRelation (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ)
      (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph := by
  refine LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun p => ?_
  simp only [LinearMap.mem_graph_iff, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
  constructor
  · intro h q hq
    simp [h, hq]
  · intro h
    have := h (1, -1) rfl
    simp at this
    linarith

/-- The zero relation on the line is isotropic and not Lagrangian. -/
theorem not_isLagrangianRelation_bot :
    ¬ IsLagrangianRelation (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ)
      (⊥ : Submodule ℝ (ℝ × ℝ)) := fun h => by
  have h' := h.2 _ bot_le isLagrangianRelation_diagonal.1
  have : ((1 : ℝ), (1 : ℝ)) ∈ (⊥ : Submodule ℝ (ℝ × ℝ)) := h' rfl
  simp at this

/-- The whole relation on the line is not isotropic. -/
theorem not_isLagrangianRelation_top :
    ¬ IsLagrangianRelation (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ)
      (⊤ : Submodule ℝ (ℝ × ℝ)) := fun h => by
  have := h.1 (1, 0) trivial (1, 0) trivial
  simp at this

/-- The two forms enter with opposite signs: with the target form negated the diagonal is no
longer isotropic. -/
theorem not_isLagrangianRelation_diagonal_neg :
    ¬ IsLagrangianRelation (LinearMap.mul ℝ ℝ) (-LinearMap.mul ℝ ℝ)
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph := fun h => by
  have := h.1 (1, 1) rfl (1, 1) rfl
  simp at this

/-- A Lagrangian relation need not be a graph: for the zero form on the target, zero times
everything is one. -/
theorem isLagrangianRelation_bot_prod_top :
    IsLagrangianRelation (LinearMap.mul ℝ ℝ) (0 : LinearMap.BilinForm ℝ ℝ)
      ((⊥ : Submodule ℝ ℝ).prod ⊤) := by
  refine ⟨fun a ha b _ => ?_, fun L' _ hiso p hp => ⟨?_, trivial⟩⟩
  · simp [(Submodule.mem_bot ℝ).1 ha.1]
  · simpa using hiso p hp p hp

end Values

section Symplectic

open LinearMap.BilinForm

/-- The standard symplectic form of the plane. -/
abbrev relationPlaneForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) -
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)

/-- The value of the symplectic form of the plane. -/
theorem relationPlaneForm_apply (a b : ℝ × ℝ) :
    relationPlaneForm a b = a.1 * b.2 - a.2 * b.1 := rfl

/-- The graph of an isometry between spaces with forms without radical is a Lagrangian
relation. -/
theorem isLagrangianRelation_graph {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (β : LinearMap.BilinForm K V) (β' : LinearMap.BilinForm K W)
    (e : V ≃ₗ[K] W) (he : ∀ a b, β' (e a) (e b) = β a b)
    (hβ : ∀ w, (∀ u, β' w u = 0) → w = 0) :
    IsLagrangianRelation β β' e.toLinearMap.graph := by
  refine isLagrangian_of_forall_mem_iff fun p => ⟨fun hp q hq => ?_, fun h => ?_⟩
  · rw [LinearMap.mem_graph_iff] at hp hq
    simp [hp, hq, he]
  · rw [LinearMap.mem_graph_iff]
    refine sub_eq_zero.1 (hβ _ fun u => ?_)
    obtain ⟨v, rfl⟩ := e.surjective u
    have h' := h (v, e v) ((LinearMap.mem_graph_iff _ _).2 rfl)
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.neg_apply] at h'
    rw [map_sub, LinearMap.sub_apply, LinearEquiv.coe_coe, he, sub_eq_add_neg, add_comm]
    exact h'

/-- The plane form has no radical. -/
theorem eq_zero_of_relationPlaneForm_eq_zero (w : ℝ × ℝ)
    (h : ∀ u, relationPlaneForm w u = 0) : w = 0 := by
  refine Prod.ext ?_ ?_
  · simpa [relationPlaneForm_apply] using h (0, 1)
  · simpa [relationPlaneForm_apply] using h (1, 0)

/-- The diagonal of the plane is a Lagrangian relation from the plane to itself. -/
theorem isLagrangianRelation_plane_diagonal :
    IsLagrangianRelation relationPlaneForm relationPlaneForm
      (LinearEquiv.refl ℝ (ℝ × ℝ)).toLinearMap.graph :=
  isLagrangianRelation_graph _ _ (LinearEquiv.refl ℝ _) (fun _ _ => rfl)
    eq_zero_of_relationPlaneForm_eq_zero

/-- The diagonal is no Lagrangian relation to the plane with the opposite form. -/
theorem not_isLagrangianRelation_plane_diagonal_neg :
    ¬ IsLagrangianRelation relationPlaneForm (-relationPlaneForm)
      (LinearEquiv.refl ℝ (ℝ × ℝ)).toLinearMap.graph := by
  rintro ⟨h, -⟩
  have h' := h ((1, 0), (1, 0)) ((LinearMap.mem_graph_iff _ _).2 rfl) ((0, 1), (0, 1))
    ((LinearMap.mem_graph_iff _ _).2 rfl)
  norm_num at h'

/-- The graph of doubling is no Lagrangian relation: doubling does not preserve the form. -/
theorem not_isLagrangianRelation_plane_double :
    ¬ IsLagrangianRelation relationPlaneForm relationPlaneForm
      ((2 : ℝ) • (LinearMap.id (R := ℝ) (M := ℝ × ℝ))).graph := by
  rintro ⟨h, -⟩
  have h' := h ((1, 0), (2, 0)) (by simp [LinearMap.mem_graph_iff]) ((0, 1), (0, 2))
    (by simp [LinearMap.mem_graph_iff])
  norm_num at h'

/-- Neither the zero subspace nor the whole space is a Lagrangian relation of the plane: the
first is isotropic and not maximal, the second is not isotropic. -/
theorem not_isLagrangianRelation_plane_bot_top :
    ¬ IsLagrangianRelation relationPlaneForm relationPlaneForm
        (⊥ : Submodule ℝ ((ℝ × ℝ) × (ℝ × ℝ))) ∧
      ¬ IsLagrangianRelation relationPlaneForm relationPlaneForm
        (⊤ : Submodule ℝ ((ℝ × ℝ) × (ℝ × ℝ))) := by
  constructor
  · rintro ⟨-, hmax⟩
    have h := hmax _ bot_le isLagrangianRelation_plane_diagonal.1
      (show (((1, 0), (1, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ _ from (LinearMap.mem_graph_iff _ _).2 rfl)
    simp at h
  · rintro ⟨h, -⟩
    have h' := h ((1, 0), 0) trivial ((0, 1), 0) trivial
    norm_num at h'

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {β : LinearMap.BilinForm ℝ V} {β' : LinearMap.BilinForm ℝ W}

/-- A product of Lagrangian subspaces is a Lagrangian relation. -/
theorem isLagrangianRelation_prod (hβ : β.IsAlt) (hβ' : β'.IsAlt) {L : Submodule ℝ V}
    {L' : Submodule ℝ W} (hL : β.IsLagrangianB L) (hL' : β'.IsLagrangianB L') :
    IsLagrangianRelation β β' (L.prod L') :=
  hL.prod_diffForm hβ hβ' hL'

/-- A Lagrangian relation carries Lagrangian subspaces to Lagrangian subspaces, in both
directions. -/
theorem isLagrangianB_relationImage [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hβ : β.IsAlt) (hβ' : β'.IsAlt) {R : Submodule ℝ (V × W)}
    (hR : IsLagrangianRelation β β' R) {L : Submodule ℝ V} (hL : β.IsLagrangianB L)
    {L' : Submodule ℝ W} (hL' : β'.IsLagrangianB L') :
    β'.IsLagrangianB (relationImage R L) ∧ β.IsLagrangianB (relationPreimage R L') := by
  let i : R →ₗ[ℝ] V := (LinearMap.fst ℝ V W).comp R.subtype
  let o : R →ₗ[ℝ] W := (LinearMap.snd ℝ V W).comp R.subtype
  have hr : LinearMap.range (i.prod o) = R := le_antisymm
    (by rintro _ ⟨p, rfl⟩; exact p.2) fun p hp => ⟨⟨p, hp⟩, rfl⟩
  have hR' : (diffForm β β').IsLagrangianB (LinearMap.range (i.prod o)) := by rw [hr]; exact hR
  have h₁ : relationImage R L = (L.comap i).map o := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, ⟨hp, hpL, -⟩, rfl⟩
      exact ⟨⟨p, hp⟩, hpL, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, ⟨p.2, hp, trivial⟩, rfl⟩
  have h₂ : relationPreimage R L' = (L'.comap o).map i := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, ⟨hp, -, hpL⟩, rfl⟩
      exact ⟨⟨p, hp⟩, hpL, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, ⟨p.2, trivial, hp⟩, rfl⟩
  rw [h₁, h₂]
  exact ⟨IsLagrangianB.map_comap hβ hβ' hR' hL, IsLagrangianB.map_comap' hβ hβ' hR' hL'⟩

end Symplectic

section Bordism

variable {m : ℕ} {M M' N : ClosedOrientedManifold m}

/-- The relation of a bordism carries a subspace forwards as the bordism does. -/
theorem relationImage_boundaryRelation (W : BordismB M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    relationImage (boundaryRelation W) L = W.pushLagrangian L := by
  ext b
  rw [mem_relationImage_iff]
  constructor
  · rintro ⟨a, ha, c, hc⟩
    obtain ⟨h₁, h₂⟩ : singularCohomologyB.map ℝ ℝ 1 W.inEnd c = a ∧
      singularCohomologyB.map ℝ ℝ 1 W.outEnd c = b := Prod.ext_iff.1 hc
    subst h₁ h₂
    exact ⟨c, ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, hc, c, rfl⟩

/-- The relation of a bordism carries a subspace back as the bordism does. -/
theorem relationPreimage_boundaryRelation (W : BordismB M N)
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    relationPreimage (boundaryRelation W) L = W.pullLagrangian L := by
  ext a
  rw [mem_relationPreimage_iff]
  constructor
  · rintro ⟨b, hb, c, hc⟩
    obtain ⟨h₁, h₂⟩ : singularCohomologyB.map ℝ ℝ 1 W.inEnd c = a ∧
      singularCohomologyB.map ℝ ℝ 1 W.outEnd c = b := Prod.ext_iff.1 hc
    subst h₁ h₂
    exact ⟨c, hb, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, hc, c, rfl⟩

/-- The relation of the cylinder is the diagonal. -/
theorem boundaryRelation_cylinder (M : ClosedOrientedManifold m) :
    boundaryRelation (BordismB.cylinder M) =
      (LinearMap.id : singularCohomologyB ℝ M.carrier ℝ 1 →ₗ[ℝ] _).graph := by
  ext ⟨a, b⟩
  rw [LinearMap.mem_graph_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [← (Prod.ext_iff.1 hc).1, ← (Prod.ext_iff.1 hc).2]
    exact (LinearMap.congr_fun (map_inEnd_cylinder_eq_map_outEnd M ℝ ℝ 1) c).symm
  · intro h
    obtain ⟨c, rfl⟩ := surjective_map_inEnd_cylinder M ℝ ℝ 1 a
    refine ⟨c, Prod.ext rfl ?_⟩
    exact (LinearMap.congr_fun (map_inEnd_cylinder_eq_map_outEnd M ℝ ℝ 1) c).symm.trans h.symm

/-- The relation of a mapping cylinder pairs a class of the target with its pull-back. -/
theorem mem_boundaryRelation_relabelIn_cylinder_iff
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) (hf : M'.orientation.Preserves M.orientation f)
    (a : singularCohomologyB ℝ M'.carrier ℝ 1) (b : singularCohomologyB ℝ M.carrier ℝ 1) :
    (a, b) ∈ boundaryRelation ((BordismB.cylinder M).relabelIn f hf) ↔
      a = singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩ b := by
  constructor
  · rintro ⟨c, hc⟩
    refine ((Prod.ext_iff.1 hc).1.symm.trans (map_inEnd_relabelIn _ f hf c)).trans ?_
    rw [LinearMap.congr_fun (map_inEnd_cylinder_eq_map_outEnd M ℝ ℝ 1) c]
    exact congrArg _ (Prod.ext_iff.1 hc).2
  · rintro rfl
    obtain ⟨c, hc⟩ := surjective_map_inEnd_cylinder M ℝ ℝ 1 b
    refine ⟨c, Prod.ext ?_ ?_⟩
    · exact (map_inEnd_relabelIn _ f hf c).trans (congrArg _ hc)
    · exact (LinearMap.congr_fun (map_inEnd_cylinder_eq_map_outEnd M ℝ ℝ 1) c).symm.trans hc

/-- Reversing a bordism gives the converse relation. -/
theorem mem_boundaryRelation_reverse_iff (W : BordismB M N)
    (a : singularCohomologyB ℝ M.carrier ℝ 1) (b : singularCohomologyB ℝ N.carrier ℝ 1) :
    (b, a) ∈ boundaryRelation W.reverse ↔ (a, b) ∈ boundaryRelation W := by
  constructor <;> rintro ⟨c, hc⟩ <;>
    exact ⟨c, Prod.ext (Prod.ext_iff.1 hc).2 (Prod.ext_iff.1 hc).1⟩

/-- Over the circle the relation of the cylinder is neither zero nor everything. -/
theorem boundaryRelation_cylinder_circle :
    boundaryRelation (cylinder circle) ≠ ⊥ ∧ boundaryRelation (cylinder circle) ≠ ⊤ := by
  have : Nontrivial (singularCohomologyB ℝ circle.carrier ℝ 1) :=
    (singularCohomologyOneCircle ℝ ℝ).toEquiv.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℝ circle.carrier ℝ 1)
  rw [boundaryRelation_cylinder]
  refine ⟨fun h => ha ?_, fun h => ha ?_⟩
  · have hm : ((a, a) : _ × _) ∈ (⊥ : Submodule ℝ _) :=
      h ▸ (LinearMap.mem_graph_iff _ _).2 rfl
    exact congrArg Prod.fst ((Submodule.mem_bot ℝ).1 hm)
  · have hm : ((0, a) : _ × _) ∈ (LinearMap.id (R := ℝ)
        (M := singularCohomologyB ℝ circle.carrier ℝ 1)).graph := h ▸ Submodule.mem_top
    exact (LinearMap.mem_graph_iff _ _).1 hm

/-- No class of the circle other than zero extends over the disc, so the relation of the disc is
zero. -/
theorem boundaryRelation_disc : boundaryRelation disc = ⊥ := by
  have : Subsingleton (singularCohomologyB ℝ disc.carrier ℝ 1) := by
    obtain ⟨ι, h⟩ := disc_spec
    have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
    have := (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)).contractibleSpace
    exact subsingleton_singularCohomology_of_contractibleSpace (R := ℝ) (A := ℝ) disc.carrier
      one_ne_zero
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨c, rfl⟩
  rw [Subsingleton.elim c 0, map_zero]

end Bordism

/-- The relation of a bordism of surfaces is Lagrangian for the two intersection forms. -/
theorem isLagrangianRelation_boundaryRelation {M N : ClosedOrientedManifold 2} (W : BordismB M N)
    {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}
    (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM) (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN) :
    IsLagrangianRelation βM βN (boundaryRelation W) :=
  W.isLagrangianB_range_map_ends hM hN

section Torus

open Manifold.FlatTorus

/-- The relation of the cylinder over the torus is neither zero nor everything, and it is not
Lagrangian for the sum of the two copies of the intersection form. -/
theorem boundaryRelation_cylinder_flatTorus_values :
    boundaryRelation (BordismB.cylinder flatTorus) ≠ ⊥ ∧
      boundaryRelation (BordismB.cylinder flatTorus) ≠ ⊤ ∧
      ¬ IsLagrangianRelation (periodForm ℝ) (-periodForm ℝ)
        (boundaryRelation (BordismB.cylinder flatTorus)) := by
  rw [boundaryRelation_cylinder]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hm : (windingClassOne ℝ, windingClassOne ℝ) ∈
        (LinearMap.id : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1 →ₗ[ℝ] _).graph := rfl
    exact windingClassOne_ne_zero ℝ (congrArg Prod.fst ((Submodule.mem_bot ℝ).1 (h ▸ hm)))
  · have hm : (windingClassOne ℝ, (0 : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)) ∈
        (LinearMap.id : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1 →ₗ[ℝ] _).graph :=
      h ▸ trivial
    exact windingClassOne_ne_zero ℝ ((LinearMap.mem_graph_iff _ _).1 hm).symm
  · have hv := h.1 (windingClassOne ℝ, windingClassOne ℝ) rfl
      (windingClassTwo ℝ, windingClassTwo ℝ) rfl
    simp [periodForm_windingClassOne_windingClassTwo] at hv

/-- The Dehn twist relates the sum of the winding classes to the first, the cylinder does not. -/
theorem boundaryRelation_dehnTwist_ne_cylinder :
    boundaryRelation ((BordismB.cylinder flatTorus).relabelIn (M' := flatTorus) dehnTwist
        preserves_dehnTwist) ≠ boundaryRelation (BordismB.cylinder flatTorus) := fun h => by
  have hm : (windingClassOne ℝ + windingClassTwo ℝ, windingClassOne ℝ) ∈
      boundaryRelation ((BordismB.cylinder flatTorus).relabelIn (M' := flatTorus) dehnTwist
        preserves_dehnTwist) :=
    (mem_boundaryRelation_relabelIn_cylinder_iff (M' := flatTorus) (M := flatTorus) _ _ _ _).2
      (map_dehnTwist_windingClassOne ℝ).symm
  rw [h, boundaryRelation_cylinder] at hm
  have hm : windingClassOne ℝ = windingClassOne ℝ + windingClassTwo ℝ := hm
  exact windingClassTwo_ne_zero ℝ (by simpa using hm)

end Torus

end Export

end
