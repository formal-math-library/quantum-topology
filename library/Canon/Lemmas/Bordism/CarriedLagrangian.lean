/-
Subspaces carried through bordisms of surfaces: Lagrangian, functorial, and the exchange identity.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.AlgebraicTopology.RelativeGlue
import Canon.Lemmas.Bordism.HalfLives
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.LinearAlgebra.LagrangianRelation

/-!
# Subspaces carried through bordisms

The subspaces `W_* L` and `W^* L` of Lagrangian subspaces are Lagrangian for every bordism of
surfaces.  Classes of the two pieces of a gluing with one restriction to the seam are restrictions
of a class of the glued bordism, so carrying through a gluing is carrying through the pieces one
after the other.  With the exchange identity of the Maslov index this gives the identity of
weights behind the associativity of gluing.

## Main results

* `BordismB.isLagrangianB_pullLagrangian`.
* `BordismB.IsGluing.exists_map_left_eq_and_map_right_eq`: the glued class.
* `BordismB.IsGluing.pushLagrangian_eq`, `BordismB.IsGluing.pullLagrangian_eq`: functoriality.
* `BordismB.maslovIndexB_exchange`: the identity of weights.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Set Function

noncomputable section

namespace BordismB

section Lagrangian

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)
  {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
  {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}

/-- The subspace carried backwards from a Lagrangian subspace is Lagrangian. -/
theorem isLagrangianB_pullLagrangian (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN)
    {L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)} (hL : βN.IsLagrangianB L) :
    βM.IsLagrangianB (W.pullLagrangian L) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  exact LinearMap.BilinForm.IsLagrangianB.map_comap' hM.isAlt hN.isAlt
    (W.isLagrangianB_range_map_ends hM hN) hL

/-- The Lagrangian subspace of a surface is Lagrangian for every intersection form. -/
theorem ClosedOrientedManifold.IsLagrangianB.of_isCupPairing
    {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (h : M.IsLagrangianB L)
    (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM) : βM.IsLagrangianB L := by
  obtain ⟨β, hβ, hL⟩ := h
  exact hM.eq (k := 1) hβ ▸ hL

/-- **The exchange identity of weights.**  Across a bordism `W` from `M` to `N`, for Lagrangian
subspaces `a`, `b` of `M` and `e`, `f` of `N`. -/
theorem maslovIndexB_exchange (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN)
    {a b : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    {e f : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)} (ha : βM.IsLagrangianB a)
    (hb : βM.IsLagrangianB b) (he : βN.IsLagrangianB e) (hf : βN.IsLagrangianB f) :
    βM.maslovIndexB a b (W.pullLagrangian e) + βN.maslovIndexB (W.pushLagrangian a) e f =
      βN.maslovIndexB (W.pushLagrangian b) e f + βM.maslovIndexB a b (W.pullLagrangian f) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  exact LinearMap.BilinForm.maslovIndexB_exchange hM.isAlt hN.isAlt
    (W.isLagrangianB_range_map_ends hM hN) ha hb he hf

end Lagrangian

namespace IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **The glued class.**  Classes of the two pieces with one restriction to the seam are the
restrictions of a class of the glued bordism. -/
theorem exists_map_left_eq_and_map_right_eq (hg : IsGluing W₁ W₂ X j₁ j₂) (R : Type*) [CommRing R]
    (A : Type*) [AddCommGroup A] [Module R A] (c₁ : singularCohomologyB R W₁.carrier A 1)
    (c₂ : singularCohomologyB R W₂.carrier A 1)
    (hc : singularCohomologyB.map R A 1 W₁.outEnd c₁ = singularCohomologyB.map R A 1 W₂.inEnd c₂) :
    ∃ c : singularCohomologyB R X.carrier A 1,
      singularCohomologyB.map R A 1 ⟨j₁, hg.continuous_left⟩ c = c₁ ∧
        singularCohomologyB.map R A 1 ⟨j₂, hg.continuous_right⟩ c = c₂ := by
  set b := bicollar W₁ W₂ j₁ j₂
  have hb : Topology.IsOpenEmbedding b :=
    hg.isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      hg.injective_bicollar
  let ι₁ : C(W₁.carrier, X.carrier) := ⟨j₁, hg.continuous_left⟩
  let ι₂ : C(W₂.carrier, X.carrier) := ⟨j₂, hg.continuous_right⟩
  obtain ⟨φ₁, rfl⟩ := singularCohomologyB.exists_mk_eq c₁
  obtain ⟨φ₂, rfl⟩ := singularCohomologyB.exists_mk_eq c₂
  have hrel : ∀ {Y : Type} [TopologicalSpace Y] (φ : singularCocyclesB R Y A 1),
      φ.1 ∈ relativeCocycles R Y A (∅ : Set Y) 1 := fun φ =>
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, φ.2⟩
  let inv : C(range b, ℝ × N.carrier) :=
    ⟨hb.isEmbedding.toHomeomorph.symm, hb.isEmbedding.toHomeomorph.symm.continuous⟩
  have hinv : ∀ x : range b, b (inv x) = x := fun x =>
    congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply x)
  let H : C(unitInterval × range b, X.carrier) :=
    ⟨fun z => b ((1 - (z.1 : ℝ)) * (inv z.2).1, (inv z.2).2), hb.continuous.comp (by fun_prop)⟩
  obtain ⟨c, hc₁, hc₂⟩ := relativeCohomology.exists_map_eq_of_seam (R := R) (A := A)
    (S := (∅ : Set X.carrier)) (ι₁ := ι₁) (ι₂ := ι₂) (T := (∅ : Set N.carrier))
    (hg.continuous_left.isClosedEmbedding hg.injective_left)
    (hg.continuous_right.isClosedEmbedding hg.injective_right)
    (mapsTo_empty _ _) (mapsTo_empty _ _) hg.range_union (fun x => x.2.elim) W₁.outEnd W₂.inEnd
    (fun y => (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩) hb.isOpen_range
    (by
      rintro x ⟨⟨w, rfl⟩, ⟨z, hz⟩⟩
      obtain ⟨y, rfl, -⟩ := (hg.eq_iff w z).1 hz.symm
      exact ⟨(0, y), hg.bicollar_zero y⟩)
    H (fun x => by simp [H, hinv])
    ⟨fun x => (inv x).2, continuous_snd.comp inv.continuous⟩
    (fun x => (show H (1, x) = b (0, (inv x).2) by simp [H]).trans (hg.bicollar_zero _))
    (fun x hx t => by
      show b _ ∈ range j₁
      rw [hg.bicollar_mem_range_left_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [t.2.2])
        ((hg.bicollar_mem_range_left_iff _).1 (show b (inv x) ∈ range j₁ by rw [hinv]; exact hx)))
    (fun x hx t => by
      show b _ ∈ range j₂
      rw [hg.bicollar_mem_range_right_iff]
      exact mul_nonneg (by linarith [t.2.2])
        ((hg.bicollar_mem_range_right_iff _).1 (show b (inv x) ∈ range j₂ by rw [hinv]; exact hx)))
    (fun x hx hx' t => by
      have h0 : (inv x).1 = 0 :=
        le_antisymm ((hg.bicollar_mem_range_left_iff _).1
            (show b (inv x) ∈ range j₁ by rw [hinv]; exact hx))
          ((hg.bicollar_mem_range_right_iff _).1
            (show b (inv x) ∈ range j₂ by rw [hinv]; exact hx'))
      refine Eq.trans ?_ (hinv x)
      show b _ = b (inv x)
      rw [show (1 - (t : ℝ)) * (inv x).1 = (inv x).1 by rw [h0, mul_zero]])
    (mapsTo_empty _ _) (mapsTo_empty _ _) (fun y hy => hy.elim)
    W₂.isClosedEmbedding_inCollar_zero.injective
    (Submodule.Quotient.mk ⟨φ₁.1, hrel φ₁⟩) (Submodule.Quotient.mk ⟨φ₂.1, hrel φ₂⟩) (by
      rw [relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff]
      rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk] at hc
      obtain ⟨η, hη⟩ := (Submodule.Quotient.eq _).1 hc
      exact ⟨η, mem_relativeCochains_iff_forall.2 fun σ hσ =>
        (hσ (stdSimplex.vertex 0)).elim, hη⟩)
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hc₁ hc₂
  refine ⟨Submodule.Quotient.mk ⟨ψ.1, ψ.2.2⟩, ?_, ?_⟩
  · rw [singularCohomologyB.map_mk]
    obtain ⟨η, -, hη⟩ := hc₁
    exact (Submodule.Quotient.eq _).2 ⟨η, hη⟩
  · rw [singularCohomologyB.map_mk]
    obtain ⟨η, -, hη⟩ := hc₂
    exact (Submodule.Quotient.eq _).2 ⟨η, hη⟩

end IsGluing

namespace IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The restrictions of a class of the glued bordism to the outer ends and to the seam. -/
theorem map_ends_eq (hg : IsGluing W₁ W₂ X j₁ j₂) (c : singularCohomologyB ℝ X.carrier ℝ 1) :
    let c₁ := singularCohomologyB.map ℝ ℝ 1 ⟨j₁, hg.continuous_left⟩ c
    let c₂ := singularCohomologyB.map ℝ ℝ 1 ⟨j₂, hg.continuous_right⟩ c
    singularCohomologyB.map ℝ ℝ 1 W₁.inEnd c₁ = singularCohomologyB.map ℝ ℝ 1 X.inEnd c ∧
      singularCohomologyB.map ℝ ℝ 1 W₁.outEnd c₁ = singularCohomologyB.map ℝ ℝ 1 W₂.inEnd c₂ ∧
      singularCohomologyB.map ℝ ℝ 1 W₂.outEnd c₂ = singularCohomologyB.map ℝ ℝ 1 X.outEnd c := by
  simp only [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  refine ⟨?_, ?_, ?_⟩ <;> congr 2 <;> refine ContinuousMap.ext fun y => ?_
  · exact hg.apply_inEnd y
  · exact (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  · exact hg.apply_outEnd y

/-- **Carrying forwards through a gluing** is carrying through the first piece and then through
the second. -/
theorem pushLagrangian_eq (hg : IsGluing W₁ W₂ X j₁ j₂)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    X.pushLagrangian L = W₂.pushLagrangian (W₁.pushLagrangian L) := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hg.map_ends_eq c
    exact ⟨_, ⟨_, by show _ ∈ L; rw [h₁]; exact hc, h₂⟩, h₃⟩
  · rintro ⟨c₂, ⟨c₁, hc₁, hc⟩, rfl⟩
    obtain ⟨c, rfl, rfl⟩ := hg.exists_map_left_eq_and_map_right_eq ℝ ℝ c₁ c₂ hc
    obtain ⟨h₁, -, h₃⟩ := hg.map_ends_eq c
    exact ⟨c, by show _ ∈ L; rw [← h₁]; exact hc₁, h₃.symm⟩

/-- **Carrying backwards through a gluing** is carrying through the second piece and then
through the first. -/
theorem pullLagrangian_eq (hg : IsGluing W₁ W₂ X j₁ j₂)
    (L : Submodule ℝ (singularCohomologyB ℝ P.carrier ℝ 1)) :
    X.pullLagrangian L = W₁.pullLagrangian (W₂.pullLagrangian L) := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hg.map_ends_eq c
    exact ⟨_, ⟨_, by show _ ∈ L; rw [h₃]; exact hc, h₂.symm⟩, h₁⟩
  · rintro ⟨c₁, ⟨c₂, hc₂, hc⟩, rfl⟩
    obtain ⟨c, rfl, rfl⟩ := hg.exists_map_left_eq_and_map_right_eq ℝ ℝ c₁ c₂ hc.symm
    obtain ⟨h₁, -, h₃⟩ := hg.map_ends_eq c
    exact ⟨c, by show _ ∈ L; rw [← h₃]; exact hc₂, h₁.symm⟩

end IsGluing

end BordismB

end
