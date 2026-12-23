/-
Homotopy equivalences of closed manifolds on open and closed pieces.
-/
import Canon.Bordism.SurgerySemisimple.Proofs.Components
import Canon.Lemmas.Covering.ClopenPiece
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Manifold.FundamentalCycleCover
import Canon.FurtherTheorems.NonspinCover

/-!
# Homotopy equivalences on pieces

An orientation-preserving homotopy equivalence of closed manifolds matches the open and closed
pieces of the one with those of the other and restricts to an orientation-preserving homotopy
equivalence of matching pieces.

## Main results

* `FurtherTheorems.NonspinCover.IsOrientationPreserving.exists_piece`: the pieces.
* `FurtherTheorems.NonspinCover.HasSpinUniversalCover.of_piece`: their universal covers.
-/

open AlgebraicTopology BordismB CategoryTheory ContinuousMap Manifold
open BordismB.TQFT (piece)
open TopologicalSpace (Clopens)
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.NonspinCover

/-- A homotopy to the identity keeps the pieces of a space. -/
theorem mem_clopens_of_homotopy_id {X : Type*} [TopologicalSpace X] {f : C(X, X)}
    (H : f.Homotopy (.id X)) {U : Clopens X} {x : X} (hx : x ∈ U) (t : unitInterval) :
    H (t, x) ∈ U :=
  ((U.isClopen.preimage (H.continuous.comp (Continuous.prodMk_left x))).eq_univ
    ⟨1, by rwa [Set.mem_preimage, Function.comp_apply, H.apply_one]⟩).superset trivial

/-- A homotopy equivalence restricts to pieces which it matches. -/
theorem exists_homotopyEquiv_clopens {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) {U : Clopens X} {V : Clopens Y} (hU : ∀ x ∈ U, h.toFun x ∈ V)
    (hV : ∀ y ∈ V, h.invFun y ∈ U) :
    ∃ g : ↥(U : Set X) ≃ₕ ↥(V : Set Y), ∀ x, (g.toFun x : Y) = h.toFun x := by
  obtain ⟨H⟩ := h.left_inv
  obtain ⟨G⟩ := h.right_inv
  refine ⟨⟨⟨fun x => ⟨h.toFun x, hU x x.2⟩, by fun_prop⟩,
    ⟨fun y => ⟨h.invFun y, hV y y.2⟩, by fun_prop⟩,
    ⟨⟨⟨fun p => ⟨H (p.1, p.2), mem_clopens_of_homotopy_id H p.2.2 p.1⟩, by fun_prop⟩,
      fun x => Subtype.ext (H.apply_zero _), fun x => Subtype.ext (H.apply_one _)⟩⟩,
    ⟨⟨⟨fun p => ⟨G (p.1, p.2), mem_clopens_of_homotopy_id G p.2.2 p.1⟩, by fun_prop⟩,
      fun x => Subtype.ext (G.apply_zero _), fun x => Subtype.ext (G.apply_one _)⟩⟩⟩, fun x => rfl⟩

/-- A space retracts to a piece with a point. -/
theorem exists_retraction_clopens {Y : Type*} [TopologicalSpace Y] {V : Clopens Y} {v : Y}
    (hv : v ∈ V) : ∃ r : C(Y, ↥(V : Set Y)), (∀ y : ↥(V : Set Y), r y = y) ∧
      ∀ y ∉ V, r y = ⟨v, hv⟩ := by
  classical
  let f : Y → Y := fun y => if y ∈ V then y else v
  have hf : ∀ y, f y ∈ V := fun y => by
    by_cases h : y ∈ V
    · rwa [show f y = y from if_pos h]
    · rwa [show f y = v from if_neg h]
  refine ⟨⟨fun y => ⟨f y, hf y⟩, Continuous.subtype_mk (continuous_id.if ?_ continuous_const) _⟩,
    fun y => Subtype.ext (if_pos y.2), fun y hy => Subtype.ext (if_neg hy)⟩
  intro y hy
  rw [show {y | y ∈ V} = (V : Set Y) from rfl, V.isClopen.frontier_eq] at hy
  exact hy.elim

variable {m : ℕ} {M N : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}

/-- The image of a fundamental cycle under a constant map is a boundary. -/
theorem exists_boundary_eq_push_const {K : Type} [TopologicalSpace K] (a : K)
    {y : singularChain M.carrier (m + 1)} (hy : IsFundamentalCycle M.orientation y) :
    ∃ w, singularChainBoundary K (m + 2) w = singularChainPush (m + 1) (.const M.carrier a) y := by
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace (S := {a})
    (singularChainPush_mem_singularChainsIn_of_forall (m + 1) (.const M.carrier a)
      (fun _ => rfl) y)
    (by rw [singularChainBoundary_singularChainPush, hy.boundary_eq_zero, map_zero])
  exact ⟨w, hw⟩

/-- The inclusion of a piece. -/
def pieceIncl (M : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (U : Clopens M.carrier) : C((piece M U).carrier, M.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The fundamental class is the sum of those of two complementary pieces. -/
theorem exists_boundary_eq_add_sub {U : Clopens M.carrier} {y : singularChain M.carrier (m + 1)}
    (hy : IsFundamentalCycle M.orientation y)
    {y₁ : singularChain (piece M U).carrier (m + 1)}
    (hy₁ : IsFundamentalCycle (piece M U).orientation y₁)
    {y₂ : singularChain (piece M Uᶜ).carrier (m + 1)}
    (hy₂ : IsFundamentalCycle (piece M Uᶜ).orientation y₂) :
    ∃ w, singularChainBoundary M.carrier (m + 2) w =
      singularChainPush (m + 1) (pieceIncl M U) y₁ +
        singularChainPush (m + 1) (pieceIncl M Uᶜ) y₂ - y := by
  obtain ⟨w, hw⟩ := hy.exists_boundary_eq_sum_restrictOpens_sub (ι := Bool)
    (U := fun b => cond b U.toOpens (Uᶜ).toOpens) (by
      rintro (_ | _) (_ | _) h
      · exact absurd rfl h
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact absurd rfl h) (fun x => (em (x ∈ U)).elim (⟨true, ·⟩) (⟨false, ·⟩))
    (z := fun b => Bool.rec y₂ y₁ b) (Bool.rec hy₂ hy₁)
  rw [Fintype.sum_bool] at hw
  exact ⟨w, hw⟩

/-- **An orientation preserving homotopy equivalence** is one on matching pieces. -/
theorem IsOrientationPreserving.restrict {h : M.carrier ≃ₕ N.carrier}
    (hh : IsOrientationPreserving M N h) {U : Clopens M.carrier} {V : Clopens N.carrier}
    (hU : ∀ x ∉ U, h.toFun x ∉ V) {g : (piece M U).carrier ≃ₕ (piece N V).carrier}
    (hg : ∀ x, pieceIncl N V (g.toFun x) = h.toFun (pieceIncl M U x)) :
    IsOrientationPreserving (piece M U) (piece N V) g := by
  obtain ⟨y, z, w, hy, hz, hw⟩ := hh
  obtain ⟨y₁, hy₁⟩ := exists_isFundamentalCycle_of_compactSpace (piece M U).orientation
    (n := m + 1) (by simp)
  obtain ⟨y₂, hy₂⟩ := exists_isFundamentalCycle_of_compactSpace (piece M Uᶜ).orientation
    (n := m + 1) (by simp)
  obtain ⟨z₁, hz₁⟩ := exists_isFundamentalCycle_of_compactSpace (piece N V).orientation
    (n := m + 1) (by simp)
  obtain ⟨z₂, hz₂⟩ := exists_isFundamentalCycle_of_compactSpace (piece N Vᶜ).orientation
    (n := m + 1) (by simp)
  obtain ⟨a, ha⟩ := exists_boundary_eq_add_sub hy hy₁ hy₂
  obtain ⟨b, hb⟩ := exists_boundary_eq_add_sub hz hz₁ hz₂
  rcases isEmpty_or_nonempty (piece N V).carrier with hV | ⟨⟨v, hv⟩⟩
  · have h0 : ∀ c : singularChain (piece N V).carrier (m + 1), c = 0 := fun c =>
      eq_zero_of_mem_singularChainsIn_of_disjoint (S := Set.univ) (T := Set.univ)
        (by simp [Set.univ_eq_empty_iff.2 hV]) ((mem_singularChainsIn_iff c).2 fun _ _ _ => trivial)
        ((mem_singularChainsIn_iff c).2 fun _ _ _ => trivial)
    exact ⟨y₁, z₁, 0, hy₁, hz₁, (h0 _).trans (h0 _).symm⟩
  · obtain ⟨r, hr, hr'⟩ := exists_retraction_clopens (V := V) hv
    let r' : C(N.carrier, (piece N V).carrier) := r
    obtain ⟨c, hc⟩ := exists_boundary_eq_push_const (K := (piece N V).carrier) ⟨v, hv⟩ hy₂
    obtain ⟨d, hd⟩ := exists_boundary_eq_push_const (K := (piece N V).carrier) ⟨v, hv⟩ hz₂
    have e₁ : (r'.comp h.toFun).comp (pieceIncl M U) = g.toFun := ContinuousMap.ext fun x =>
      (congrArg r' (hg x).symm).trans (hr (g.toFun x))
    have e₂ : (r'.comp h.toFun).comp (pieceIncl M Uᶜ) = .const _ ⟨v, hv⟩ :=
      ContinuousMap.ext fun x => hr' _ (hU _ (Subtype.property (x : (Uᶜ).toOpens)))
    have e₃ : r'.comp (pieceIncl N V) = .id _ := ContinuousMap.ext hr
    have e₄ : r'.comp (pieceIncl N Vᶜ) = .const _ ⟨v, hv⟩ :=
      ContinuousMap.ext fun x => hr' _ (Subtype.property (x : (Vᶜ).toOpens))
    refine ⟨y₁, z₁, singularChainPush (m + 2) (r'.comp h.toFun) a - c -
      singularChainPush (m + 2) r' b + d + singularChainPush (m + 2) r' w, hy₁, hz₁, ?_⟩
    have f₁ := (singularChainBoundary_singularChainPush (m + 2) (r'.comp h.toFun) a).trans
      (congrArg (singularChainPush (m + 1) (r'.comp h.toFun)) ha)
    have f₂ := (singularChainBoundary_singularChainPush (m + 2) r' b).trans
      (congrArg (singularChainPush (m + 1) r') hb)
    have f₃ := (singularChainBoundary_singularChainPush (m + 2) r' w).trans
      (congrArg (singularChainPush (m + 1) r') hw)
    rw [map_sub, map_add, ← singularChainPush_comp, ← singularChainPush_comp, e₁, e₂] at f₁
    rw [map_sub, map_add, ← singularChainPush_comp, ← singularChainPush_comp, e₃, e₄] at f₂
    rw [map_sub, ← singularChainPush_comp, singularChainPush_id] at f₃
    have key : ∀ {G : Type} [AddCommGroup G] (p c q z d s : G),
        p + c - q - c - (z + d - s) + d + (q - s) = p - z := fun p c q z d s => by abel
    rw [map_add, map_add, map_sub, map_sub, f₁, f₂, f₃, hc, hd]
    exact key _ _ _ _ _ _

/-- **Orientation preserving homotopy equivalences match pieces.** -/
theorem IsOrientationPreserving.exists_piece {h : M.carrier ≃ₕ N.carrier}
    (hh : IsOrientationPreserving M N h) (U : Clopens M.carrier) : ∃ V : Clopens N.carrier,
      (∃ g, IsOrientationPreserving (piece M U) (piece N V) g) ∧
        ∃ g, IsOrientationPreserving (piece M Uᶜ) (piece N Vᶜ) g := by
  let V (W : Clopens M.carrier) : Clopens N.carrier :=
    ⟨h.invFun ⁻¹' W, W.isClopen.preimage h.invFun.continuous⟩
  obtain ⟨H⟩ := h.left_inv
  have hV : ∀ (W : Clopens M.carrier), ∀ x ∈ W, h.toFun x ∈ V W := fun W x hx => by
    have h₁ := mem_clopens_of_homotopy_id H hx 0
    rwa [H.apply_zero] at h₁
  have key : ∀ W, ∃ g, IsOrientationPreserving (piece M W) (piece N (V W)) g := fun W => by
    obtain ⟨g, hg⟩ := exists_homotopyEquiv_clopens h (hV W) fun y hy => hy
    exact ⟨g, hh.restrict (U := W) (V := V W) (fun x hx => hV Wᶜ x hx) hg⟩
  exact ⟨V U, key U, key Uᶜ⟩

/-- A universal cover of a piece is one of the manifold. -/
theorem HasSpinUniversalCover.of_piece {U : Clopens M.carrier} {x : (piece M U).carrier}
    (h : HasSpinUniversalCover (𝓡∂ (m + 1)) x) :
    HasSpinUniversalCover (𝓡∂ (m + 1)) (pieceIncl M U x) := by
  obtain ⟨X, _, _, _, _, p, e, o, b, ⟨hp, hs, rfl⟩, hl, hb⟩ := h
  exact ⟨X, _, _, inferInstance, inferInstance, _, e, o, b,
    ⟨hp.subtypeVal_comp_of_isClopen U.isClopen, hs, rfl⟩, fun y =>
      IsLocalDiffeomorphAt.comp _ _ (hl y) (isLocalDiffeomorph_subtype_val U.toOpens _), hb⟩

end FurtherTheorems.NonspinCover

end
