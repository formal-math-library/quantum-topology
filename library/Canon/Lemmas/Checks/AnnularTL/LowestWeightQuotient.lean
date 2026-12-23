/-
Irreducible annular representations as quotients of their lowest weight modules.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep

/-!
# Irreducible representations are quotients of lowest weight modules

The library reads the invariant of an irreducible Hilbert representation off the rotation or the
double loop at its lowest weight. In the source the representation with this invariant is the lowest
weight module itself, modulo the null vectors of its form.

## Main results

* `Checks.LowestWeightQuotient.hasInvariant_iff_exists_surjective`: an irreducible representation
  has an invariant exactly when it is a quotient of the lowest weight module.
-/

universe u

namespace Checks.LowestWeightQuotient

open AnnularTL

variable {δ : ℝ} {V : ShadedRep.{u} δ} {inv : Invariant}

/-- Linear maps from a lowest weight module agree if they agree on the classes of diagrams. -/
theorem ext_classOf {x : ShadedObj} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : inv.LowestWeightModule x →ₗ[ℂ] M} (h : ∀ D, f (inv.classOf D) = g (inv.classOf D)) :
    f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (h D))

/-- The radial diagram at the lowest weight. -/
abbrev radial (inv : Invariant) : ShadedDiagram inv.base inv.base :=
  ⟨Diagram.id _, Diagram.isShaded_id _⟩

/-- Every diagram takes the class of the radial one to its own class. -/
theorem act_radial {x : ShadedObj} (D : ShadedDiagram inv.base x) :
    inv.act δ D (inv.classOf (radial inv)) = inv.classOf D := by
  rw [Invariant.act_classOf, Diagram.circles_id_right, pow_zero, one_smul]
  exact congrArg inv.classOf (Subtype.ext (Diagram.comp_id _))

/-- The factor of a multiple of the identity is read off a nonzero vector. -/
theorem eq_of_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ξ : E} (hξ : ξ ≠ 0)
    {c c' : ℂ} {A : E →L[ℂ] E} (hA : A = c' • ContinuousLinearMap.id ℂ E) (h : A ξ = c • ξ) :
    c' = c :=
  smul_left_injective ℂ hξ (show c' • ξ = c • ξ by rw [← h, hA]; rfl)

/-- **An irreducible representation has an invariant exactly when it is a quotient of the lowest
weight module** of the invariant, as a representation. -/
theorem hasInvariant_iff_exists_surjective (hV : V.IsIrreducible) (hv : inv.IsValid) :
    V.HasInvariant inv ↔ ∃ q : ∀ x, inv.LowestWeightModule x →ₗ[ℂ] V.space x,
      (∀ x, Function.Surjective (q x)) ∧
        ∀ {x y : ShadedObj} (T : ShadedDiagram x y) (m : inv.LowestWeightModule x),
          q y (inv.act δ T m) = V.map T (q x m) := by
  have hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      Diagram.IsShaded x z (E.1.comp D.1) := fun E D => E.2.comp D.2
  have ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint :=
    fun D => D.2.adjoint
  constructor
  · intro hi
    have hb := HilbertRep.nontrivial_base @hc @ha hV hi
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : V.space inv.base)
    let q : ∀ x, inv.LowestWeightModule x →ₗ[ℂ] V.space x := fun x =>
      (inv.relations x).liftQ (Finsupp.linearCombination ℂ fun D => V.map D ξ)
        (HilbertRep.relations_le_ker @hc @ha hV hi x ξ)
    have hq : ∀ {x} (D : ShadedDiagram inv.base x), q x (inv.classOf D) = V.map D ξ := fun D => by
      simp [q, Invariant.classOf]
    have hT : ∀ {x y : ShadedObj} (T : ShadedDiagram x y) (m : inv.LowestWeightModule x),
        q y (inv.act δ T m) = V.map T (q x m) := by
      intro x y T
      refine DFunLike.congr_fun (ext_classOf (f := q y ∘ₗ inv.act δ T)
        (g := (V.map T).toLinearMap ∘ₗ q x) fun D => ?_)
      have h := DFunLike.congr_fun (V.map_comp T D (T.2.comp D.2)) ξ
      rw [ContinuousLinearMap.comp_apply, smul_apply, ← hq, ← hq] at h
      rw [LinearMap.comp_apply, Invariant.act_classOf, map_smul]
      exact h.symm
    refine ⟨q, ?_, hT⟩
    have hW : V.IsInvariantFamily fun x => LinearMap.range (q x) := by
      refine ⟨fun x => ?_, ?_⟩
      · obtain ⟨s, hs, hs'⟩ := Invariant.exists_finite_spanning inv x
        have : FiniteDimensional ℂ (inv.LowestWeightModule x) :=
          ⟨Submodule.fg_def.2 ⟨_, hs.image _, hs'⟩⟩
        exact Submodule.closed_of_finiteDimensional _
      · rintro x y D _ ⟨m, rfl⟩
        exact ⟨_, hT D m⟩
    rcases hV.2 _ hW with h | h
    · refine absurd ?_ hξ
      have h₁ : q inv.base (inv.classOf (radial inv)) ∈ LinearMap.range (q inv.base) := ⟨_, rfl⟩
      rw [h, Submodule.mem_bot, hq, V.map_id] at h₁
      exact h₁
    · exact fun x => LinearMap.range_eq_top.1 (h x)
  · rintro ⟨q, hq, hT⟩
    let ξ := q _ (inv.classOf (radial inv))
    have h₁ : ∀ x (D : ShadedDiagram inv.base x), V.map D ξ = q x (inv.classOf D) := fun x D => by
      rw [← hT, act_radial]
    have h₀ : ∀ x, (∀ D, inv.classOf D = (0 : inv.LowestWeightModule x)) →
        Subsingleton (V.space x) := by
      intro x h
      have h₂ : q x = 0 := ext_classOf fun D => by rw [h D, map_zero, map_zero]
      refine ⟨fun v w => ?_⟩
      obtain ⟨v, rfl⟩ := hq x v
      obtain ⟨w, rfl⟩ := hq x w
      rw [h₂]
      rfl
    have hξ : ξ ≠ 0 := by
      intro h
      obtain ⟨x, hx⟩ := hV.1
      have h₂ : q x = 0 := ext_classOf fun D => by rw [← h₁, h, map_zero]; rfl
      obtain ⟨v, hv⟩ := exists_ne (0 : V.space x)
      obtain ⟨v, rfl⟩ := hq x v
      exact hv (by rw [h₂]; rfl)
    have h₂ : q _ (inv.classOf (radial inv)) = ξ := rfl
    match inv, hv, q, ξ, h₁, h₀, hξ, h₂ with
    | .rotation k ω, hv, q, ξ, h₁, h₀, hξ, h₂ =>
      have hk : V.HasLowestWeight k := ⟨⟨.marked k, rfl, ⟨ξ, 0, hξ⟩⟩, fun x hx => h₀ x fun D =>
        Invariant.classOf_eq_zero_of_throughCount D (D.1.throughCount_le.trans_lt hx)⟩
      obtain ⟨-, ω', -, hω⟩ := HilbertRep.exists_omega @hc @ha hV hk
      have h : ω' = ω := eq_of_apply_eq hξ hω ((h₁ _ (ShadedDiagram.rho k)).trans
        ((congrArg (q _) (Invariant.classOf_comp_rho (radial (.rotation k ω)) (ShadedDiagram.rho k)
          (Diagram.id_comp _).symm)).trans ((map_smul _ _ _).trans (congrArg (ω • ·) h₂))))
      exact ⟨hk, fun v _ => by rw [hω, h]; rfl⟩
    | .loop t, hv, q, ξ, h₁, h₀, hξ, h₂ =>
      have hk : V.HasLowestWeight 0 :=
        ⟨⟨.empty false, rfl, ⟨ξ, 0, hξ⟩⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
      obtain ⟨-, t', -, ht, -⟩ := HilbertRep.exists_loop_scalar @hc @ha hV hk
      have h : (t' : ℂ) = t := eq_of_apply_eq hξ (ht false)
        ((h₁ _ (ShadedDiagram.doubleLoop false)).trans
          ((congrArg (q _) (Invariant.classOf_comp_doubleLoop (radial (.loop t))
            (ShadedDiagram.doubleLoop false) (Diagram.id_comp _).symm)).trans
              ((map_smul _ _ _).trans (congrArg ((t : ℂ) • ·) h₂))))
      exact ⟨hk, hv, fun s => by rw [ht, h]⟩
    | .shading s, hv, q, ξ, h₁, h₀, hξ, h₂ =>
      have hk : V.HasLowestWeight 0 :=
        ⟨⟨.empty s, rfl, ⟨ξ, 0, hξ⟩⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
      obtain ⟨-, t', -, ht, -, ht'⟩ := HilbertRep.exists_loop_scalar @hc @ha hV hk
      have h : (t' : ℂ) = 0 := eq_of_apply_eq hξ (ht s) ((h₁ _ (ShadedDiagram.doubleLoop s)).trans
        ((congrArg (q _) (Invariant.classOf_eq_zero_of_loops _ two_ne_zero)).trans
          ((map_zero _).trans (zero_smul ℂ ξ).symm)))
      obtain ⟨r, -, hr⟩ := ht' (Complex.ofReal_eq_zero.1 h)
      have hn : Nontrivial (V.space (.empty s)) := ⟨ξ, 0, hξ⟩
      exact ⟨hk, fun s' => by rw [ht, h, zero_smul], hn, not_nontrivial_iff_subsingleton.1
        fun h' => Bool.not_ne_self s ((hr _ h').trans (hr _ hn).symm)⟩

end Checks.LowestWeightQuotient
