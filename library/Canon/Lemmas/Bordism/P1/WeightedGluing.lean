/-
Gluings of bordisms with p₁-structure and the weights of Walker.
-/
import Canon.Bordism.Extended
import Canon.Bordism.Glue
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.ExtendedGluingAssociative
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.P1.CylinderUnit
import Canon.Lemmas.Bordism.P1.GluingAssoc
import Canon.Lemmas.Bordism.P1.Monoidal

/-!
# Gluings of bordisms with `p₁`-structure and their weights

For Lagrangian subspaces of the three surfaces a gluing of two bordisms with `p₁`-structure has a
weight, minus the Maslov index of Walker.  The weight is a cocycle, it adds up under disjoint
unions, and it vanishes for a mapping cylinder that carries one Lagrangian subspace to the other.

## Main definitions

* `BordismB.P1Cobordism.Glues W₁ W₂ X L L' L'' n`: the bordism `X` is a gluing of `W₁` and `W₂`, of
  weight `n`.
-/

open scoped Manifold ContDiff
open Manifold AlgebraicTopology

noncomputable section

/-- The Maslov index vanishes when the form vanishes on the first subspace and the first two
subspaces coincide. -/
theorem LinearMap.BilinForm.maslovIndexB_self_left_of_isotropic {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (b : LinearMap.BilinForm ℝ V) {B : Submodule ℝ V}
    (C : Submodule ℝ V) (hB : ∀ x ∈ B, ∀ y ∈ B, b x y = 0) : b.maslovIndexB B B C = 0 := by
  have h : b.maslovForm B B C = 0 := by
    ext ⟨⟨x, y⟩, hxy⟩
    have hxy' := hxy
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hxy'
    simpa [maslovForm] using hB y hxy'.1.2 _ (B.add_mem hxy'.1.1 hxy'.1.2)
  change Goeritz.sig (b.maslovForm B B C) = 0
  rw [h, Goeritz.sig_zero]

namespace BordismB

/-- The Lagrangian subspaces of the first real cohomology of a closed oriented surface. -/
abbrev ClosedOrientedManifold.Lagr (M : ClosedOrientedManifold 2) : Type :=
  {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1) // M.IsLagrangianB L}

/-- The direct sum of two Lagrangian subspaces. -/
def ClosedOrientedManifold.Lagr.sum {M N : ClosedOrientedManifold 2} (L : M.Lagr) (L' : N.Lagr) :
    (M.sum N).Lagr :=
  ⟨sumLagrangian L.1 L'.1, L.2.sum L'.2⟩

/-- Equivalent bordisms carry the same subspaces from one end to the other. -/
theorem Equiv.carried_eq {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    (h : W.Equiv W') (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.pushLagrangian L = W'.pushLagrangian L ∧ W.pullLagrangian L' = W'.pullLagrangian L' := by
  obtain ⟨e, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have hin' : W'.inEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.inEnd :=
    ContinuousMap.ext fun x => (hin (halfLineMk 0, x) (by simpa [halfLineMk] using hε)).symm
  have hout' : W'.outEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.outEnd :=
    ContinuousMap.ext fun y => (hout (halfLineMk 0, y) (by simpa [halfLineMk] using hδ)).symm
  have hsurj : Function.Surjective
      (singularCohomologyB.map ℝ ℝ 1 (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier))) := fun c =>
    ⟨singularCohomologyB.map ℝ ℝ 1 (⟨e.symm, e.symm.continuous⟩ : C(W'.carrier, W.carrier)) c, by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (⟨e.symm, e.symm.continuous⟩ : C(W'.carrier, W.carrier)).comp
          (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)) = ContinuousMap.id W.carrier from
          ContinuousMap.ext e.symm_apply_apply, singularCohomologyB.map_id, LinearMap.id_apply]⟩
  constructor <;>
  · simp only [pushLagrangian, pullLagrangian]
    rw [hin', hout', singularCohomologyB.map_comp, singularCohomologyB.map_comp,
      Submodule.comap_comp, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hsurj]

/-- The first cohomology of a surface without points is zero. -/
theorem subsingleton_cohomology_of_isEmpty (M : ClosedOrientedManifold 2) [IsEmpty M.carrier] :
    Subsingleton (singularCohomologyB ℝ M.carrier ℝ 1) := by
  have := isEmpty_singularSimplex (X := M.carrier) 1
  unfold singularCohomologyB
  infer_instance

/-- From an end without points all subspaces are carried back to the restrictions of all classes. -/
theorem pullLagrangian_of_isEmpty {M N : ClosedOrientedManifold 2} [IsEmpty N.carrier]
    (W : BordismB M N) (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.pullLagrangian L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.inEnd) := by
  have := subsingleton_cohomology_of_isEmpty N
  rw [pullLagrangian, Subsingleton.elim L ⊤, Submodule.comap_top, Submodule.map_top]

namespace P1Cobordism

variable {M M' N P Q : P1Surface}

/-- The bordism `W` with Lagrangian subspaces of its ends and the weight `n` in place of its
`p₁`-structure. -/
def ext (W : P1Cobordism M N) (L : M.manifold.Lagr) (L' : N.manifold.Lagr) (n : ℤ) :
    ExtendedBordismB ⟨M.manifold, L.1, L.2⟩ ⟨N.manifold, L'.1, L'.2⟩ :=
  ⟨W.bordism, n⟩

/-- The bordism `X` is a gluing of `W₁` and `W₂`, of weight `n` for the Lagrangian subspaces `L`,
`L'` and `L''` of the three surfaces. -/
def Glues (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) (X : P1Cobordism M P)
    (L : M.manifold.Lagr) (L' : N.manifold.Lagr) (L'' : P.manifold.Lagr) (n : ℤ) : Prop :=
  ∃ j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ ∧
    (W₁.ext L L' 0).IsGluing (W₂.ext L' L'' 0) (X.ext L L'' n) j₁ j₂

/-- A gluing of bordisms with `p₁`-structure has a weight. -/
theorem IsGluing.exists_glues {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
    {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) (L : M.manifold.Lagr) (L' : N.manifold.Lagr)
    (L'' : P.manifold.Lagr) : ∃ n, W₁.Glues W₂ X L L' L'' n := by
  obtain ⟨γ, hγ, -⟩ := L'.2
  exact ⟨_, j₁, j₂, h, h.1, γ, hγ, rfl⟩

/-- Any two composable bordisms with `p₁`-structure have a gluing. -/
theorem exists_glues (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) (L : M.manifold.Lagr)
    (L' : N.manifold.Lagr) (L'' : P.manifold.Lagr) : ∃ X n, W₁.Glues W₂ X L L' L'' n := by
  obtain ⟨X, j₁, j₂, hg⟩ := BordismB.exists_isGluing W₁.bordism W₂.bordism
  obtain ⟨β, hin, hout, h⟩ := exists_isGluing W₁ W₂ hg
  exact ⟨_, h.exists_glues L L' L''⟩

/-- Gluing is associative, and the weights form a cocycle. -/
theorem Glues.assoc {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {W₃ : P1Cobordism P Q}
    {X₁₂ : P1Cobordism M P} {X₂₃ : P1Cobordism N Q} {Z : P1Cobordism M Q} {L₁ L₂ L₃ L₄}
    {n₁₂ n₂₃ m : ℤ} (h₁₂ : W₁.Glues W₂ X₁₂ L₁ L₂ L₃ n₁₂) (h₂₃ : W₂.Glues W₃ X₂₃ L₂ L₃ L₄ n₂₃)
    (h : X₁₂.Glues W₃ Z L₁ L₃ L₄ m) : W₁.Glues X₂₃ Z L₁ L₂ L₄ (n₁₂ + m - n₂₃) := by
  obtain ⟨i₁, i₂, hp, he⟩ := h₁₂
  obtain ⟨l₂, l₃, hp', he'⟩ := h₂₃
  obtain ⟨k₁₂, k₃, hp'', hg, β, hβ, hw⟩ := h
  have hg' : (X₁₂.ext L₁ L₃ n₁₂).IsGluing (W₃.ext L₃ L₄ 0) (Z.ext L₁ L₄ (n₁₂ + m)) k₁₂ k₃ := by
    refine ⟨hg, β, hβ, ?_⟩
    simp only [ext] at hw ⊢
    rw [hw]
    ring
  obtain ⟨hg₃, γ, hγ, hw₃⟩ := he.assoc he' hg'
  refine ⟨_, _, hp.assoc hp' hp'', hg₃, γ, hγ, ?_⟩
  simp only [ext] at hw₃ ⊢
  rw [hw₃]
  ring

/-- Gluings of equivalent bordisms are equivalent and have the same weight. -/
theorem Glues.congr {W₁ W₁' : P1Cobordism M N} {W₂ W₂' : P1Cobordism N P}
    {X X' : P1Cobordism M P} {L L' L''} {n n' : ℤ} (h : W₁.Glues W₂ X L L' L'' n)
    (h' : W₁'.Glues W₂' X' L L' L'' n') (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') :
    X.Equiv X' ∧ n = n' := by
  obtain ⟨j₁, j₂, hp, hg, β, hβ, hw⟩ := h
  obtain ⟨j₁', j₂', hp', hg', β', hβ', hw'⟩ := h'
  refine ⟨hp.equiv_of_equiv hp' e₁ e₂, ?_⟩
  have h₁ := (e₁.bordism_equiv.carried_eq L.1 L'.1).1
  have h₂ := (e₂.bordism_equiv.carried_eq L'.1 L''.1).2
  simp only [ext] at hw hw'
  rw [hw, hw', hβ.eq (k := 1) hβ', h₁, h₂]

/-- A disjoint union of gluings is a gluing of the disjoint unions, and the weights add up. -/
theorem Glues.sum {M' N' P' : P1Surface} {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P}
    {X : P1Cobordism M P} {W₁' : P1Cobordism M' N'} {W₂' : P1Cobordism N' P'}
    {X' : P1Cobordism M' P'} {L₁ L₂ L₃ L₁' L₂' L₃'} {n n' : ℤ} (h : W₁.Glues W₂ X L₁ L₂ L₃ n)
    (h' : W₁'.Glues W₂' X' L₁' L₂' L₃' n') :
    (W₁.sum W₁').Glues (W₂.sum W₂') (X.sum X') (L₁.sum L₁') (L₂.sum L₂') (L₃.sum L₃')
      (n + n') := by
  obtain ⟨j₁, j₂, hp, hg, β, hβ, hw⟩ := h
  obtain ⟨j₁', j₂', hp', hg', β', hβ', hw'⟩ := h'
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N.manifold.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N'.manifold.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  refine ⟨_, _, hp.sum hp', hg.sum hg', singularCohomologyB.sumForm β β', hβ.sum hβ', ?_⟩
  have h₁ : (W₁.bordism.sum W₁'.bordism).pushLagrangian (sumLagrangian L₁.1 L₁'.1) =
      sumLagrangian (W₁.bordism.pushLagrangian L₁.1) (W₁'.bordism.pushLagrangian L₁'.1) :=
    map_comap_map_inEnd_sum W₁.bordism W₁'.bordism L₁.1 L₁'.1
  have h₂ : (W₂.bordism.sum W₂'.bordism).pullLagrangian (sumLagrangian L₃.1 L₃'.1) =
      sumLagrangian (W₂.bordism.pullLagrangian L₃.1) (W₂'.bordism.pullLagrangian L₃'.1) :=
    map_comap_map_outEnd_sum W₂.bordism W₂'.bordism L₃.1 L₃'.1
  refine (congrArg₂ (· + ·) hw hw').trans (Eq.trans ?_ (congrArg (0 + 0 - ·) (congrArg₂ (fun a b =>
    (singularCohomologyB.sumForm β β').maslovIndexB a (sumLagrangian L₂.1 L₂'.1) b) h₁ h₂).symm))
  rw [maslovIndex_sumForm_sumLagrangian]
  simp only [ext]
  ring

/-- A mapping cylinder that carries the Lagrangian subspace `L'` to `L` glues with weight zero, and
relabels the incoming end. -/
theorem glues_relabelIn (Y : P1Cobordism M P)
    (f : M'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier) (hf : M'.Preserves M f)
    {L' : M'.manifold.Lagr} {L : M.manifold.Lagr}
    (hL : L'.1.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = L.1) (L'') :
    ((cylinder M).relabelIn f hf).Glues Y (Y.relabelIn f hf) L' L L'' 0 := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_cylinder_self Y
  obtain ⟨β, hβ, hL₀⟩ := L.2
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.manifold.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have h' := h.relabelIn f hf
  refine ⟨j₁, j₂, h', h'.1, β, hβ, ?_⟩
  have e : ((BordismB.cylinder M.manifold).relabelIn f hf.orientation).pushLagrangian L'.1 = L.1 :=
    (map_comap_map_inEnd_relabelIn_cylinder f hf.orientation L'.1).trans hL
  refine Eq.trans ?_ (congrArg (fun a => 0 + 0 - β.maslovIndexB a L.1
    (Y.bordism.pullLagrangian L''.1)) e.symm)
  rw [LinearMap.BilinForm.maslovIndexB_self_left_of_isotropic β _ hL₀.1]
  rfl

/-- A gluing relabelled at an outgoing end without points is a gluing of the same weight. -/
theorem Glues.relabelOut {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
    {L L' L''} {n : ℤ} (h : W₁.Glues W₂ X L L' L'' n) [IsEmpty P.manifold.carrier]
    [IsEmpty Q.manifold.carrier]
    (g : P.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q.manifold.carrier) (hg : P.Preserves Q g) (K) :
    W₁.Glues (W₂.relabelOut g hg) (X.relabelOut g hg) L L' K n := by
  obtain ⟨j₁, j₂, hp, hq, β, hβ, hw⟩ := h
  have h' := hp.relabelOut g hg
  refine ⟨j₁, j₂, h', h'.1, β, hβ, hw.trans (congrArg (fun a => 0 + 0 - β.maslovIndexB
    (W₁.bordism.pushLagrangian L.1) L'.1 a) ?_)⟩
  exact (pullLagrangian_of_isEmpty W₂.bordism L''.1).trans
    (pullLagrangian_of_isEmpty (W₂.bordism.relabelOut g hg.orientation) K.1).symm

end P1Cobordism

end BordismB
