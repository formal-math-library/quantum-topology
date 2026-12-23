/-
The pentagon and hexagon equations only read the admissible entries of the F- and R-symbols.
-/
import Canon.Anyon.Basic

/-!
# The pentagon and hexagon equations depend on admissible entries only

The F-symbol `F a b c u e f` is *admissible* for fusion rules `N` when the four vertices of the
two trees are allowed: `N a b e`, `N e c u`, `N b c f`, `N a f u`; the R-symbol `R a b c` is
admissible when `N a b c`. The pentagon and hexagon equations do not change when the F- and
R-symbols are changed on entries that are not admissible, so the values given to such entries
are immaterial.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F F' : M → M → M → M → M → M → ℂ} {R R' : M → M → M → ℂ}

/-- The pentagon equation passes to F-symbols with the same admissible entries. -/
theorem Pentagon.congr
    (hF : ∀ a b c u e f, N a b e → N e c u → N b c f → N a f u →
      F a b c u e f = F' a b c u e f)
    (h : Pentagon N F) : Pentagon N F' := by
  intro x y z w u p q s t h1 h2 h3 h4 h5 h6
  have e := h x y z w u p q s t h1 h2 h3 h4 h5 h6
  have eL : (if N p t u then F' x y t u p s * F' p z w u q t else 0) =
      if N p t u then F x y t u p s * F p z w u q t else 0 := by
    split_ifs with hp
    · rw [hF x y t u p s h1 hp h5 h4, hF p z w u q t h2 h3 h6 hp]
    · rfl
  rw [eL, e]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rw [hF y z w s r t hr.1 hr.2.2 h6 h5, hF x r w u q s hr.2.1 h3 hr.2.2 h4,
      hF x y z q p r h1 h2 hr.1 hr.2.1]
  · rfl

/-- The pentagon equation only depends on the admissible entries of the F-symbols. -/
theorem pentagon_congr
    (hF : ∀ a b c u e f, N a b e → N e c u → N b c f → N a f u →
      F a b c u e f = F' a b c u e f) :
    Pentagon N F ↔ Pentagon N F' :=
  ⟨Pentagon.congr hF,
    Pentagon.congr fun a b c u e f h1 h2 h3 h4 => (hF a b c u e f h1 h2 h3 h4).symm⟩

/-- The hexagon equations with the conditions on all vertices written out: since a label that
occurs in `a × b` occurs in `b × a`, the two exchanged vertices on the left are allowed, and so is
the vertex of `r x → u` on the right, once the other vertices are. -/
theorem hexagon_iff_ite :
    Hexagon N F R ↔ (∀ a b c : M, N a b c → N b a c ∧ R a b c ≠ 0) ∧
      (∀ x y z u p q : M, N x y p → N p z u → N z x q → N y q u →
        (if N y x p ∧ N x z q then R x z q * F y x z u p q * R x y p else 0) =
          ∑ r : M, if N y z r ∧ N x r u ∧ N r x u then
            F y z x u r q * R x r u * F x y z u p r else 0) ∧
      (∀ x y z u p q : M, N x y p → N p z u → N z x q → N y q u →
        (if N y x p ∧ N x z q then (R z x q)⁻¹ * F y x z u p q * (R y x p)⁻¹ else 0) =
          ∑ r : M, if N y z r ∧ N x r u ∧ N r x u then
            F y z x u r q * (R r x u)⁻¹ * F x y z u p r else 0) := by
  have key : ∀ (h0 : ∀ a b c : M, N a b c → N b a c ∧ R a b c ≠ 0) (G : M → ℂ) (x y z u : M),
      (∑ r : M, if N y z r ∧ N x r u ∧ N r x u then G r else 0) =
        ∑ r : M, if N y z r ∧ N x r u then G r else 0 := by
    intro h0 G x y z u
    refine Finset.sum_congr rfl fun r _ => if_congr ?_ rfl rfl
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (h0 _ _ _ h.2).1⟩⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun x y z u p q a1 a2 a3 a4 => ?_, fun x y z u p q a1 a2 a3 a4 => ?_⟩
    · rw [if_pos ⟨(h0 _ _ _ a1).1, (h0 _ _ _ a3).1⟩, key h0]
      exact h1 x y z u p q a1 a2 a3 a4
    · rw [if_pos ⟨(h0 _ _ _ a1).1, (h0 _ _ _ a3).1⟩, key h0]
      exact h2 x y z u p q a1 a2 a3 a4
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun x y z u p q a1 a2 a3 a4 => ?_, fun x y z u p q a1 a2 a3 a4 => ?_⟩
    · have e := h1 x y z u p q a1 a2 a3 a4
      rwa [if_pos ⟨(h0 _ _ _ a1).1, (h0 _ _ _ a3).1⟩, key h0] at e
    · have e := h2 x y z u p q a1 a2 a3 a4
      rwa [if_pos ⟨(h0 _ _ _ a1).1, (h0 _ _ _ a3).1⟩, key h0] at e

/-- The hexagon equations pass to F- and R-symbols with the same admissible entries. -/
theorem Hexagon.congr
    (hF : ∀ a b c u e f, N a b e → N e c u → N b c f → N a f u →
      F a b c u e f = F' a b c u e f)
    (hR : ∀ a b c, N a b c → R a b c = R' a b c)
    (h : Hexagon N F R) : Hexagon N F' R' := by
  obtain ⟨h0, h1, h2⟩ := h
  have hs : ∀ a b c : M, N a b c → N b a c := fun a b c hN => (h0 a b c hN).1
  refine ⟨fun a b c hN => ⟨hs a b c hN, hR a b c hN ▸ (h0 a b c hN).2⟩,
    fun x y z u p q a1 a2 a3 a4 => ?_, fun x y z u p q a1 a2 a3 a4 => ?_⟩
  · rw [← hR x z q (hs _ _ _ a3), ← hR x y p a1, ← hF y x z u p q (hs _ _ _ a1) a2 (hs _ _ _ a3) a4,
      h1 x y z u p q a1 a2 a3 a4]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rw [hF y z x u r q hr.1 (hs _ _ _ hr.2) a3 a4, hR x r u hr.2,
        hF x y z u p r a1 a2 hr.1 hr.2]
    · rfl
  · rw [← hR z x q a3, ← hR y x p (hs _ _ _ a1), ← hF y x z u p q (hs _ _ _ a1) a2 (hs _ _ _ a3) a4,
      h2 x y z u p q a1 a2 a3 a4]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rw [hF y z x u r q hr.1 (hs _ _ _ hr.2) a3 a4, hR r x u (hs _ _ _ hr.2),
        hF x y z u p r a1 a2 hr.1 hr.2]
    · rfl

/-- The hexagon equations only depend on the admissible entries of the F- and R-symbols. -/
theorem hexagon_congr
    (hF : ∀ a b c u e f, N a b e → N e c u → N b c f → N a f u →
      F a b c u e f = F' a b c u e f)
    (hR : ∀ a b c, N a b c → R a b c = R' a b c) :
    Hexagon N F R ↔ Hexagon N F' R' :=
  ⟨Hexagon.congr hF hR, Hexagon.congr
    (fun a b c u e f h1 h2 h3 h4 => (hF a b c u e f h1 h2 h3 h4).symm)
    fun a b c h => (hR a b c h).symm⟩

end Anyon
