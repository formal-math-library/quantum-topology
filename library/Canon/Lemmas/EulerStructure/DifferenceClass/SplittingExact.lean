/-
A two-cocycle with primitives on the two sides of a Heegaard splitting that agree on the loops of
the surface is a coboundary.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.FloerAnalysis.BDC.SplittingGlue
import Canon.Lemmas.FundamentalGroup.StallingsTheorem
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.HandlebodyHomology
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.TwoCocycleExact

/-!
# Exactness along a Heegaard splitting

Every two-cocycle has a primitive on a handlebody.  Primitives on the two closed sides of a
splitting extend to the deformable neighbourhoods of the sides.  If they agree on the loops of
the surface, their difference is the coboundary of a function near the surface, and the primitives
glue.

## Main results

* `SpinorCocycle.exists_primitive_on_handlebody`: primitives on a handlebody.
* `SpinorCocycle.mem_singularCoboundaries_of_splitting`: the gluing.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex Manifold3
open scoped unitInterval

noncomputable section

namespace SpinorCocycle

variable {N : Type} [TopologicalSpace N]

/-- The inclusion of a subset. -/
abbrev inclMap (S : Set N) : C(S, N) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A cochain extended by zero has the same values on the simplices in the subset. -/
theorem singularCochainMap_extendByZero {S : Set N} {k : ℕ} (χ : singularCochain S ℤ k) :
    singularCochainMap ℤ ℤ k (inclMap S) (extendByZero S χ) = χ :=
  funext fun τ => extendByZero_singularSimplexMap χ τ

/-- The value on a simplex in a subset is that of the restriction. -/
theorem apply_eq_singularCochainMap {S : Set N} {k : ℕ} (φ : singularCochain N ℤ k)
    {ρ : (TopCat.toSSet.obj (TopCat.of N)) _⦋k⦌} (h : ∀ t, toMap ρ t ∈ S) :
    φ ρ = singularCochainMap ℤ ℤ k (inclMap S) φ (restrictSimplex ρ h) :=
  (congrArg φ (singularSimplexMap_restrictSimplex ρ h)).symm

/-- Cochains with one restriction agree on the simplices in the subset. -/
theorem eqOn_of_singularCochainMap_eq {S : Set N} {k : ℕ} {φ φ' : singularCochain N ℤ k}
    (h : singularCochainMap ℤ ℤ k (inclMap S) φ = singularCochainMap ℤ ℤ k (inclMap S) φ')
    {ρ : (TopCat.toSSet.obj (TopCat.of N)) _⦋k⦌} (hρ : ∀ t, toMap ρ t ∈ S) : φ ρ = φ' ρ := by
  rw [apply_eq_singularCochainMap φ hρ, h, ← apply_eq_singularCochainMap φ' hρ]

/-- A coboundary restricts to the coboundary of the restriction. -/
theorem singularCoboundary_singularCochainMap_of_eqOn {S : Set N} {k : ℕ}
    {η : singularCochain N ℤ k} {β : singularCochain N ℤ (k + 1)}
    (h : ∀ ρ, (∀ t, toMap ρ t ∈ S) → singularCoboundary ℤ N ℤ k η ρ = β ρ) :
    singularCoboundary ℤ S ℤ k (singularCochainMap ℤ ℤ k (inclMap S) η) =
      singularCochainMap ℤ ℤ (k + 1) (inclMap S) β := by
  rw [← singularCochainMap_singularCoboundary]
  funext τ
  rw [singularCochainMap_apply, singularCochainMap_apply]
  exact h _ fun t => (toMap τ t).2

/-- **Every two-cocycle has a primitive on a handlebody.** -/
theorem exists_primitive_on_handlebody {H : Set N} {g : ℕ} (e : H ≃ₜ handlebody g)
    {β : singularCochain N ℤ 2} (hβ : singularCoboundary ℤ N ℤ 2 β = 0) :
    ∃ η : singularCochain N ℤ 1,
      ∀ ρ, (∀ t, toMap ρ t ∈ H) → singularCoboundary ℤ N ℤ 1 η ρ = β ρ := by
  have : PathConnectedSpace ↥(handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  have : PathConnectedSpace H := e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing g
  let f : FreeGroup (Fin g) ≃* FundamentalGroup H (e.symm ⟨_, base_mem_handlebody g⟩) :=
    ψ.symm.trans (MulEquiv.ofBijective (FundamentalGroup.map (e.symm : C(↥(handlebody g), H)) _)
      (FundamentalGroup.map_homeomorph_bijective e.symm _))
  have := FundamentalGroup.projective_homology_one_of_abelianization _ f.toMonoidHom
    (MulEquiv.abelianizationCongr f).bijective
  obtain ⟨θ, hθ⟩ := exists_singularCoboundary_eq_of_homology_two ℤ H ℤ
    (subsingleton_homology_of_homeomorph_handlebody le_rfl e)
    (φ := singularCochainMap ℤ ℤ 2 (inclMap H) β)
    (by rw [← singularCochainMap_singularCoboundary, hβ, map_zero])
  refine ⟨extendByZero H θ, fun ρ hρ => eqOn_of_singularCochainMap_eq ?_ hρ⟩
  rw [singularCochainMap_singularCoboundary, singularCochainMap_extendByZero, hθ]

/-- **A primitive extends to a neighbourhood which deforms to the subset.** -/
theorem exists_primitive_on_of_deformation {U S : Set N} (hSU : S ⊆ U) (D : C(I × U, N))
    (h0 : ∀ x : U, D (0, x) = x) (h1 : ∀ x : U, D (1, x) ∈ S)
    (hfix : ∀ x : U, (x : N) ∈ S → D (1, x) = x) {β : singularCochain N ℤ 2}
    (hβ : singularCoboundary ℤ N ℤ 2 β = 0) {η₀ : singularCochain N ℤ 1}
    (hη₀ : ∀ ρ, (∀ t, toMap ρ t ∈ S) → singularCoboundary ℤ N ℤ 1 η₀ ρ = β ρ) :
    ∃ η : singularCochain N ℤ 1,
      (∀ ρ, (∀ t, toMap ρ t ∈ U) → singularCoboundary ℤ N ℤ 1 η ρ = β ρ) ∧
      ∀ ρ, (∀ t, toMap ρ t ∈ S) → η ρ = η₀ ρ := by
  let r : C(U, S) := ⟨fun x => ⟨D (1, x), h1 x⟩, by fun_prop⟩
  let j : C(S, U) := ContinuousMap.inclusion hSU
  have hrj : r.comp j = ContinuousMap.id S :=
    ContinuousMap.ext fun x => Subtype.ext (hfix (j x) x.2)
  let Hh : (inclMap U).Homotopy ((inclMap S).comp r) :=
    { toFun := fun z => D z
      continuous_toFun := D.continuous
      map_zero_left := h0
      map_one_left := fun x => rfl }
  obtain ⟨θ, hθ⟩ := mem_singularCoboundaries_succ_iff.1
    (singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ 2 Hh ⟨β, mem_singularCocycles_iff.2 hβ⟩)
  set η' := singularCochainMap ℤ ℤ 1 (inclMap S) η₀
  have hη' := singularCoboundary_singularCochainMap_of_eqOn hη₀
  set a := singularCochainMap ℤ ℤ 1 j θ
  have hcomp : ∀ {k : ℕ} (φ : singularCochain N ℤ k),
      singularCochainMap ℤ ℤ k j (singularCochainMap ℤ ℤ k (inclMap U) φ) =
        singularCochainMap ℤ ℤ k (inclMap S) φ := fun φ => rfl
  have hcomp' : ∀ {k : ℕ} (φ : singularCochain S ℤ k),
      singularCochainMap ℤ ℤ k j (singularCochainMap ℤ ℤ k r φ) = φ := fun {k} φ => by
    funext τ
    simp only [singularCochainMap_apply]
    refine congrArg φ (SingularSimplex.ext_toMap fun t => ?_)
    exact DFunLike.congr_fun hrj (toMap τ t)
  -- the corrected primitive
  set η := singularCochainMap ℤ ℤ 1 r η' + θ - singularCochainMap ℤ ℤ 1 r a
  refine ⟨extendByZero U η, fun ρ hρ => eqOn_of_singularCochainMap_eq ?_ hρ,
    fun ρ hρ => eqOn_of_singularCochainMap_eq ?_ hρ⟩
  · have ha : singularCoboundary ℤ S ℤ 1 a = 0 := by
      rw [← singularCochainMap_singularCoboundary, hθ, map_sub]
      show singularCochainMap ℤ ℤ 2 j (singularCochainMap ℤ ℤ 2 (inclMap U) β) -
        singularCochainMap ℤ ℤ 2 j (singularCochainMap ℤ ℤ 2 r
          (singularCochainMap ℤ ℤ 2 (inclMap S) β)) = 0
      rw [hcomp, hcomp', sub_self]
    have hr : ∀ φ : singularCochain S ℤ 1,
        singularCoboundary ℤ U ℤ 1 (singularCochainMap ℤ ℤ 1 r φ) =
          singularCochainMap ℤ ℤ 2 r (singularCoboundary ℤ S ℤ 1 φ) := fun φ =>
      (singularCochainMap_singularCoboundary ℤ ℤ 1 r φ).symm
    rw [singularCochainMap_singularCoboundary, singularCochainMap_extendByZero, map_sub, map_add,
      hr, hr, hη', ha, map_zero, sub_zero, hθ]
    show singularCochainMap ℤ ℤ 2 r (singularCochainMap ℤ ℤ 2 (inclMap S) β) +
      (singularCochainMap ℤ ℤ 2 (inclMap U) β - singularCochainMap ℤ ℤ 2 r
        (singularCochainMap ℤ ℤ 2 (inclMap S) β)) = _
    abel
  · rw [← hcomp, singularCochainMap_extendByZero, map_sub, map_add, hcomp', hcomp']
    show η' + a - a = _
    rw [add_sub_cancel_right]

/-- A neighbourhood of the surface moves to the surface inside any given one. -/
theorem exists_surface_deformation [T2Space N] {g : ℕ} {H₁ H₂ : Set N}
    (h : IsHeegaardSplitting g H₁ H₂) {W : Set N} (hW : IsOpen W) (hSW : H₁ ∩ H₂ ⊆ W) :
    ∃ (W' : Set N) (H : C(I × W', N)), IsOpen W' ∧ H₁ ∩ H₂ ⊆ W' ∧ W' ⊆ W ∧
      (∀ x : W', H (0, x) = x) ∧ (∀ x : W', H (1, x) ∈ H₁ ∩ H₂) ∧ ∀ z, H z ∈ W := by
  classical
  obtain ⟨U₁, D₁, hU₁, hH₁, hD₁0, hD₁1, hD₁fix, hD₁2⟩ := FloerAnalysis.BDC.exists_deformation_fst h
  obtain ⟨U₂, D₂, hU₂, hH₂, hD₂0, hD₂1, hD₂fix, hD₂2⟩ :=
    FloerAnalysis.BDC.exists_deformation_fst h.symm
  have hcov : ∀ x, x ∈ H₁ ∨ x ∈ H₂ := fun x => h.union_eq_univ.symm.subset (mem_univ x)
  let j₁ : C(↥(U₁ ∩ U₂), ↥U₁) := ContinuousMap.inclusion inter_subset_left
  let j₂ : C(↥(U₁ ∩ U₂), ↥U₂) := ContinuousMap.inclusion inter_subset_right
  let P : C(I × ↥(U₁ ∩ U₂), N) :=
    { toFun := fun z => if (z.2 : N) ∈ H₁ then D₂ (z.1, j₂ z.2) else D₁ (z.1, j₁ z.2)
      continuous_toFun := by
        have hc : Continuous fun z : I × ↥(U₁ ∩ U₂) => (z.2 : N) := by fun_prop
        refine continuous_if (fun z hz => ?_) (by fun_prop) (by fun_prop)
        have h1 : (z.2 : N) ∈ H₁ :=
          (h.isClosed_fst.preimage hc).closure_subset (frontier_subset_closure hz)
        have h2 : (z.2 : N) ∈ H₂ := by
          rw [← frontier_compl] at hz
          exact closure_minimal (fun y hy => (hcov (y.2 : N)).resolve_left hy)
            (h.isClosed_snd.preimage hc) (frontier_subset_closure hz)
        rw [hD₂fix _ _ h2, hD₁fix _ _ h1]
        rfl }
  have hP0 : ∀ x, P (0, x) = x := fun x => by
    show (if (x : N) ∈ H₁ then D₂ (0, j₂ x) else D₁ (0, j₁ x)) = x
    split_ifs
    exacts [hD₂0 _, hD₁0 _]
  have hP1 : ∀ x, P (1, x) ∈ H₁ ∩ H₂ := fun x => by
    show (if (x : N) ∈ H₁ then D₂ (1, j₂ x) else D₁ (1, j₁ x)) ∈ H₁ ∩ H₂
    split_ifs with hx
    exacts [⟨hD₂2 _ _ hx, hD₂1 _⟩, ⟨hD₁1 _, hD₁2 _ _ ((hcov _).resolve_left hx)⟩]
  let T : Set ↥(U₁ ∩ U₂) := {x | ∀ t, P (t, x) ∈ W}
  have hT : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨u, v, -, hv, hu, hxv, huv⟩ := generalized_tube_lemma (isCompact_univ (X := I))
      (isCompact_singleton (x := x)) (hW.preimage P.continuous) (fun z hz => by
        obtain ⟨-, rfl⟩ : z.1 ∈ univ ∧ z.2 = x := hz
        exact hx z.1)
    exact Filter.mem_of_superset (hv.mem_nhds (hxv rfl))
      fun y hy t => huv (show (t, y) ∈ u ×ˢ v from ⟨hu (mem_univ t), hy⟩)
  have hopen : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  refine ⟨Subtype.val '' T,
    ⟨fun z => P (z.1, ⟨z.2, by obtain ⟨y, -, e⟩ := z.2.2; exact e ▸ y.2⟩), by fun_prop⟩,
    hopen.isOpenMap_subtype_val _ hT, fun x hx => ?_, ?_, fun x => ?_, fun x => ?_, fun z => ?_⟩
  · refine ⟨⟨x, hH₁ hx.1, hH₂ hx.2⟩, fun t => ?_, rfl⟩
    show (if x ∈ H₁ then D₂ (t, _) else _) ∈ W
    rw [if_pos hx.1, hD₂fix _ _ hx.2]
    exact hSW hx
  · rintro _ ⟨y, hy, rfl⟩
    exact hP0 y ▸ hy 0
  · exact hP0 _
  · exact hP1 _
  · obtain ⟨t, x, y, hy, rfl⟩ := z
    exact hy t

/-- A cochain closed on the simplices in `W` which vanishes on the loops of a subset to which a
smaller set moves inside `W` is there the coboundary of a function. -/
theorem exists_eq_sub_of_loops_eq_zero {W W' S : Set N} (hSW : S ⊆ W) (hW' : W' ⊆ W)
    [PathConnectedSpace S] (H : C(I × W', N)) (h0 : ∀ x : W', H (0, x) = x)
    (h1 : ∀ x : W', H (1, x) ∈ S) (hHW : ∀ z, H z ∈ W) {ω : singularCochain N ℤ 1}
    (hω : ∀ ρ, (∀ t, toMap ρ t ∈ W) → singularCoboundary ℤ N ℤ 1 ω ρ = 0) (x₀ : S)
    (hloop : ∀ γ : Path x₀ x₀, ω (ofPath (γ.map continuous_subtype_val)) = 0) :
    ∃ k : N → ℤ, ∀ ρ : (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌, (∀ t, toMap ρ t ∈ W') →
      ω ρ = k (toMap ρ (stdSimplex.vertex 1)) - k (toMap ρ (stdSimplex.vertex 0)) := by
  classical
  set ωW := singularCochainMap ℤ ℤ 1 (inclMap W) ω
  have hωW : singularCoboundary ℤ W ℤ 1 ωW = 0 := by
    rw [singularCoboundary_singularCochainMap_of_eqOn (β := 0) fun ρ hρ => hω ρ hρ, map_zero]
  let p : C(W', S) := ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
  let Hh : (ContinuousMap.inclusion hW').Homotopy ((ContinuousMap.inclusion hSW).comp p) :=
    { toFun := fun z => ⟨H z, hHW z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x)
      map_one_left := fun x => rfl }
  obtain ⟨θ₀, hθ₀⟩ := mem_singularCoboundaries_succ_iff.1
    (singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ 1 Hh ⟨ωW, mem_singularCocycles_iff.2 hωW⟩)
  -- exact on the subset
  set ωS := singularCochainMap ℤ ℤ 1 (ContinuousMap.inclusion hSW) ωW
  have hωS : singularCoboundary ℤ S ℤ 1 ωS = 0 := by
    rw [← singularCochainMap_singularCoboundary, hωW, map_zero]
  let φ : SingularCochain.oneCocycles S ℤ :=
    ⟨ωS, (singularCocycles_one_eq ℤ S ℤ).le (mem_singularCocycles_iff.2 hωS)⟩
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero x₀ φ <| by
    refine AddMonoidHom.ext fun q => ?_
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q.toMul)
    show SingularCochain.pathValue φ (FundamentalGroup.toPath q.toMul) = 0
    rw [← hγ, SingularCochain.pathValue_mk]
    refine Eq.trans ?_ (hloop γ)
    show ω _ = ω _
    refine congrArg ω (SingularSimplex.ext_toMap fun t => ?_)
    show (toMap (ofPath γ) t : N) = toMap (ofPath (γ.map continuous_subtype_val)) t
    rw [toMap_ofPath, toMap_ofPath]
    rfl
  let k₀ : W' → ℤ := fun x => θ₀ (vertexAt x) + ψ (vertexAt (p x))
  refine ⟨fun x => if hx : x ∈ W' then k₀ ⟨x, hx⟩ else 0, fun ρ hρ => ?_⟩
  set τ := restrictSimplex ρ hρ
  have e := congrFun hθ₀ τ
  have hψ' := hψ ((TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋1⦌) τ)
  have hv : ∀ i, toMap τ (stdSimplex.vertex i) = ⟨toMap ρ (stdSimplex.vertex i), hρ _⟩ :=
    fun i => Subtype.ext (toMap_restrictSimplex ρ hρ _)
  have hd : ∀ {Y : Type} [TopologicalSpace Y] (ρ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌)
      (i : Fin 2), (TopCat.toSSet.obj (TopCat.of Y)).δ i ρ =
        vertexAt (toMap ρ (stdSimplex.vertex (i.succAbove 0))) := fun {Y} _ ρ i => by
    obtain ⟨a, ha⟩ := exists_vertexAt ((TopCat.toSSet.obj (TopCat.of Y)).δ i ρ)
    rw [← ha]
    congr 1
    have := congrArg (fun v => toMap v (stdSimplex.vertex 0)) ha
    simpa [vertexAt, toMap_δ_apply] using this
  have hρ' : ω ρ = singularCochainMap ℤ ℤ 1 (ContinuousMap.inclusion hW') ωW τ :=
    apply_eq_singularCochainMap ω hρ
  have hSp : singularCochainMap ℤ ℤ 1 ((ContinuousMap.inclusion hSW).comp p) ωW τ =
      ψ (vertexAt (p (toMap τ (stdSimplex.vertex 1)))) -
        ψ (vertexAt (p (toMap τ (stdSimplex.vertex 0)))) := by
    refine Eq.trans (show _ = φ.1 _ from rfl) (hψ'.trans ?_)
    rw [hd, hd]
    rfl
  have e' : θ₀ (vertexAt (toMap τ (stdSimplex.vertex 1))) -
      θ₀ (vertexAt (toMap τ (stdSimplex.vertex 0))) =
        singularCochainMap ℤ ℤ 1 (ContinuousMap.inclusion hW') ωW τ -
          singularCochainMap ℤ ℤ 1 ((ContinuousMap.inclusion hSW).comp p) ωW τ := by
    refine Eq.trans ?_ e
    show _ = ∑ i : Fin 2, ((-1) ^ (i : ℕ) : ℤ) •
      θ₀ ((TopCat.toSSet.obj (TopCat.of W')).δ i τ)
    rw [Fin.sum_univ_two, hd, hd]
    simp [sub_eq_add_neg]
  rw [hv, hv] at e'
  rw [hv, hv] at hSp
  simp only [dif_pos (hρ _), k₀]
  linarith [hρ', hSp, e']

/-- Primitives on two open sets covering the space which differ by the coboundary of a function
on the common part give a global one. -/
theorem mem_singularCoboundaries_of_cover {U V : Set N} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) {β : singularCochain N ℤ 2} (hβ : singularCoboundary ℤ N ℤ 2 β = 0)
    {ηU ηV : singularCochain N ℤ 1}
    (hηU : ∀ ρ, (∀ t, toMap ρ t ∈ U) → singularCoboundary ℤ N ℤ 1 ηU ρ = β ρ)
    (hηV : ∀ ρ, (∀ t, toMap ρ t ∈ V) → singularCoboundary ℤ N ℤ 1 ηV ρ = β ρ) {k : N → ℤ}
    (hk : ∀ ρ : (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌, (∀ t, toMap ρ t ∈ U ∩ V) →
      ηU ρ - ηV ρ = k (toMap ρ (stdSimplex.vertex 1)) - k (toMap ρ (stdSimplex.vertex 0))) :
    β ∈ singularCoboundariesB ℤ N ℤ 2 := by
  classical
  let d : singularCochain N ℤ 1 :=
    singularCoboundary ℤ N ℤ 0 fun v => k (toMap v (stdSimplex.vertex 0))
  have hd : ∀ ρ, d ρ =
      k (toMap ρ (stdSimplex.vertex 1)) - k (toMap ρ (stdSimplex.vertex 0)) := fun ρ => by
    show ∑ i : Fin 2, ((-1) ^ (i : ℕ) : ℤ) • k (toMap
      ((TopCat.toSSet.obj (TopCat.of N)).δ i ρ) (stdSimplex.vertex 0)) = _
    simp [Fin.sum_univ_two, toMap_δ_apply, sub_eq_add_neg]
  let η : singularCochain N ℤ 1 := fun ρ =>
    if ∀ t, toMap ρ t ∈ U then ηU ρ else ηV ρ + d ρ
  have hface : ∀ {S : Set N} {ρ : (TopCat.toSSet.obj (TopCat.of N)) _⦋2⦌},
      (∀ t, toMap ρ t ∈ S) → ∀ i t, toMap ((TopCat.toSSet.obj (TopCat.of N)).δ i ρ) t ∈ S :=
    fun h i t => by
      rw [toMap_δ_apply]
      exact h _
  have hsmall : IsVanishingOnSmall ({U, V} : Set (Set N))
      (β - singularCoboundary ℤ N ℤ 1 η) := fun ρ hρ => by
    obtain ⟨S, hS, hsub⟩ := hρ
    have hm : ∀ t, toMap ρ t ∈ S := fun t => hsub (mem_range_self t)
    refine sub_eq_zero.2 ?_
    rcases hS with rfl | rfl
    · rw [← hηU ρ hm]
      show ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • ηU ((TopCat.toSSet.obj (TopCat.of N)).δ i ρ) =
        ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • η ((TopCat.toSSet.obj (TopCat.of N)).δ i ρ)
      exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos (hface hm i)).symm
    · have e : singularCoboundary ℤ N ℤ 1 η ρ = singularCoboundary ℤ N ℤ 1 (ηV + d) ρ := by
        show ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • η ((TopCat.toSSet.obj (TopCat.of N)).δ i ρ) =
          ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
            (ηV + d) ((TopCat.toSSet.obj (TopCat.of N)).δ i ρ)
        refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
        simp only [η, Pi.add_apply]
        split_ifs with h
        · rw [hd, ← hk _ fun t => ⟨h t, hface hm i t⟩]
          ring
        · rfl
      rw [e, map_add, singularCoboundary_singularCoboundary, add_zero, hηV ρ hm]
  obtain ⟨-, -, h3⟩ := exists_small_cochain_operators (R := ℤ) (A := ℤ)
    (𝒰 := ({U, V} : Set (Set N))) (by simp [hU.interior_eq, hV.interior_eq, hUV])
  obtain ⟨ζ, -, hζ⟩ := h3 1 _ hsmall (by
    rw [map_sub, hβ, singularCoboundary_singularCoboundary, sub_zero])
  exact mem_singularCoboundaries_succ_iff.2 ⟨η + ζ, by rw [map_add, hζ]; abel⟩

/-- **Gluing along a splitting.** -/
theorem mem_singularCoboundaries_of_splitting [T2Space N] {g : ℕ} {H₁ H₂ : Set N}
    (h : IsHeegaardSplitting g H₁ H₂) [PathConnectedSpace ↥(H₁ ∩ H₂)] (x₀ : ↥(H₁ ∩ H₂))
    {β : singularCochain N ℤ 2} (hβ : singularCoboundary ℤ N ℤ 2 β = 0)
    {η₁ η₂ : singularCochain N ℤ 1}
    (hη₁ : ∀ ρ, (∀ t, toMap ρ t ∈ H₁) → singularCoboundary ℤ N ℤ 1 η₁ ρ = β ρ)
    (hη₂ : ∀ ρ, (∀ t, toMap ρ t ∈ H₂) → singularCoboundary ℤ N ℤ 1 η₂ ρ = β ρ)
    (hloop : ∀ γ : Path x₀ x₀, η₁ (ofPath (γ.map continuous_subtype_val)) =
      η₂ (ofPath (γ.map continuous_subtype_val))) :
    β ∈ singularCoboundariesB ℤ N ℤ 2 := by
  obtain ⟨U₁, D₁, hU₁, hH₁, hD₁0, hD₁1, hD₁fix, -⟩ := FloerAnalysis.BDC.exists_deformation_fst h
  obtain ⟨U₂, D₂, hU₂, hH₂, hD₂0, hD₂1, hD₂fix, -⟩ :=
    FloerAnalysis.BDC.exists_deformation_fst h.symm
  obtain ⟨ζ₁, hζ₁, hζ₁'⟩ := exists_primitive_on_of_deformation hH₁ D₁ hD₁0 hD₁1 (hD₁fix 1) hβ hη₁
  obtain ⟨ζ₂, hζ₂, hζ₂'⟩ := exists_primitive_on_of_deformation hH₂ D₂ hD₂0 hD₂1 (hD₂fix 1) hβ hη₂
  have hSW : H₁ ∩ H₂ ⊆ U₁ ∩ U₂ := fun x hx => ⟨hH₁ hx.1, hH₂ hx.2⟩
  obtain ⟨W', H, hW'o, hSW', hW'W, h0, h1, hHW⟩ :=
    exists_surface_deformation h (hU₁.inter hU₂) hSW
  obtain ⟨k, hk⟩ := exists_eq_sub_of_loops_eq_zero hSW hW'W H h0 h1 hHW (ω := ζ₁ - ζ₂)
    (fun ρ hρ => by
      rw [map_sub, Pi.sub_apply, hζ₁ ρ fun t => (hρ t).1, hζ₂ ρ fun t => (hρ t).2, sub_self])
    x₀ fun γ => by
      have hm : ∀ t, toMap (ofPath (γ.map continuous_subtype_val)) t ∈ H₁ ∩ H₂ := fun t => by
        rw [toMap_ofPath]
        exact (γ _).2
      rw [Pi.sub_apply, hζ₁' _ fun t => (hm t).1, hζ₂' _ fun t => (hm t).2, hloop γ, sub_self]
  have hcov : ∀ x, x ∈ H₁ ∨ x ∈ H₂ := fun x => h.union_eq_univ.symm.subset (mem_univ x)
  refine mem_singularCoboundaries_of_cover (U := H₂ᶜ ∪ W') (V := H₁ᶜ ∪ W')
    (h.isClosed_snd.isOpen_compl.union hW'o) (h.isClosed_fst.isOpen_compl.union hW'o) ?_ hβ
    (fun ρ hρ => hζ₁ ρ fun t => (hρ t).elim (fun hx => hH₁ ((hcov _).resolve_right hx))
      fun hx => (hW'W hx).1)
    (fun ρ hρ => hζ₂ ρ fun t => (hρ t).elim (fun hx => hH₂ ((hcov _).resolve_left hx))
      fun hx => (hW'W hx).2)
    (k := k) fun ρ hρ => hk ρ fun t => ?_
  · refine eq_univ_of_forall fun x => ?_
    by_cases h2 : x ∈ H₂
    · by_cases h1' : x ∈ H₁
      exacts [Or.inl (Or.inr (hSW' ⟨h1', h2⟩)), Or.inr (Or.inl h1')]
    · exact Or.inl (Or.inl h2)
  · rcases hρ t with ⟨h2 | h2, h1' | h1'⟩
    · exact absurd ((hcov _).resolve_right h2) h1'
    all_goals assumption

end SpinorCocycle
