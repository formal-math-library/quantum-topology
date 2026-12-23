/-
A class of the first relative cohomology of a space made of two pieces is determined by its
pull-backs to the pieces.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Mathlib.Topology.Subpath

/-!
# Classes of a space glued from two pieces along a seam

Let a space `X` be the union of two embedded pieces `W₁` and `W₂` which meet in the image of a
seam `Y`, let every point of the seam be joined in the seam to one which lies over the two base
sets, and let short paths of `X` decompose into paths of the pieces.  Then a class of
`H^1(X, S; A)` whose pull-backs to the two pieces vanish is zero: relative potentials of the
pull-backs agree on the seam, so together they give a potential on `X`.

This is the injectivity of the Mayer–Vietoris sequence of a gluing, relative to base points.

## Main results

* `AlgebraicTopology.relativeCohomology.eq_zero_of_map_eq_zero_of_seam`: a class which vanishes
  on both pieces vanishes.
-/

universe u v w

open Set Topology unitInterval

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X W W₁ W₂ Y : Type u} [TopologicalSpace X]
  [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

namespace relativeCohomology

/-- Two paths which are equal as maps have the same singular simplex. -/
private theorem ofPath_eq {a b a' b' : X} {γ : Path a b} {γ' : Path a' b'}
    (h : ∀ t, γ t = γ' t) : SingularSimplex.ofPath γ = SingularSimplex.ofPath γ' :=
  SingularSimplex.ext_toMap fun z => by
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath, h]

/-- A path in the image of an embedding is the image of a path. -/
private theorem exists_lift_path {ι : C(W, X)} (hι : IsEmbedding ι) {p q : X} (γ : Path p q)
    (hγ : range γ ⊆ range ι) :
    ∃ (a b : W) (δ : Path a b), ι a = p ∧ ι b = q ∧ ∀ t, ι (δ t) = γ t := by
  choose f hf using fun t => hγ (mem_range_self t)
  have hfc : Continuous f := hι.isInducing.continuous_iff.2 (by
    have : ι ∘ f = γ := funext hf
    rw [this]
    exact γ.continuous)
  exact ⟨f 0, f 1, { toFun := f, continuous_toFun := hfc, source' := rfl, target' := rfl },
    (hf 0).trans γ.source, (hf 1).trans γ.target, hf⟩

/-- A relative potential of a cocycle whose pull-back along `ι` has class zero. -/
private theorem exists_potential {S : Set X} {T : Set W} {ι : C(W, X)} (hm : MapsTo ι T S)
    (φ : relativeCocycles R X A S 1)
    (h : map R A 1 ι hm (Submodule.Quotient.mk φ) = 0) :
    ∃ g : W → A, (∀ w ∈ T, g w = 0) ∧ ∀ (a b : W) (δ : Path a b),
      (φ : singularCochain X A 1) (SingularSimplex.ofPath (δ.map ι.continuous)) = g b - g a := by
  rw [map_mk, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨ψ, hψ, hδ⟩ := h
  refine ⟨fun w => ψ (SingularSimplex.vertexAt w),
    fun w hw => relativeCochains_zero_vertexAt hψ hw, fun a b δ => ?_⟩
  have e : singularCochainMap R A 1 ι (φ : singularCochain X A 1) (SingularSimplex.ofPath δ) =
      singularCoboundary R W A 0 ψ (SingularSimplex.ofPath δ) := (congrFun hδ _).symm
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath,
    singularCoboundary_zero_ofPath] at e
  exact e

/-- **A class on two pieces.**  Let `X` be the union of the images of the embeddings `ι₁` and
`ι₂`, which meet in the image of the seam `Y`, every point of which is joined in `Y` to a point
over the two base sets, and let every point `x` have a neighbourhood in which each path runs in
one piece or is homotopic to a product of two paths through `x`, each in one piece.  A class of
`H^1(X, S; A)` which pulls back to zero on both pieces is zero, when `S` is covered by the two
base sets. -/
theorem eq_zero_of_map_eq_zero_of_seam {S : Set X} {S₁ : Set W₁} {S₂ : Set W₂}
    {ι₁ : C(W₁, X)} {ι₂ : C(W₂, X)} (h₁ : IsEmbedding ι₁) (h₂ : IsEmbedding ι₂)
    (hm₁ : MapsTo ι₁ S₁ S) (hm₂ : MapsTo ι₂ S₂ S) (hcov : range ι₁ ∪ range ι₂ = univ)
    (hS : S ⊆ ι₁ '' S₁ ∪ ι₂ '' S₂) (e₁ : C(Y, W₁)) (e₂ : C(Y, W₂))
    (he : ∀ y, ι₁ (e₁ y) = ι₂ (e₂ y))
    (hseam : ∀ w₁ w₂, ι₁ w₁ = ι₂ w₂ → ∃ y, e₁ y = w₁ ∧ e₂ y = w₂)
    (hbase : ∀ y, ∃ y₀, Joined y₀ y ∧ e₁ y₀ ∈ S₁ ∧ e₂ y₀ ∈ S₂)
    (hloc : ∀ x, ∃ O ∈ 𝓝 x, ∀ (p q : X) (γ : Path p q), range γ ⊆ O →
      range γ ⊆ range ι₁ ∨ range γ ⊆ range ι₂ ∨ ∃ (δ₁ : Path p x) (δ₂ : Path x q),
        (range δ₁ ⊆ range ι₁ ∨ range δ₁ ⊆ range ι₂) ∧
        (range δ₂ ⊆ range ι₁ ∨ range δ₂ ⊆ range ι₂) ∧ γ.Homotopic (δ₁.trans δ₂))
    (c : relativeCohomology R X A S 1) (hc₁ : map R A 1 ι₁ hm₁ c = 0)
    (hc₂ : map R A 1 ι₂ hm₂ c = 0) : c = 0 := by
  classical
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    have hφ := relativeCocycles_mem_oneCocycles S φ
    set f : singularCochain X A 1 := (φ : singularCochain X A 1) with hf
    obtain ⟨g₁, hg₁, hd₁⟩ := exists_potential hm₁ φ hc₁
    obtain ⟨g₂, hg₂, hd₂⟩ := exists_potential hm₂ φ hc₂
    -- the potentials agree on the seam
    have hagree : ∀ w₁ w₂, ι₁ w₁ = ι₂ w₂ → g₁ w₁ = g₂ w₂ := by
      intro w₁ w₂ hw
      obtain ⟨y, rfl, rfl⟩ := hseam w₁ w₂ hw
      obtain ⟨y₀, ⟨δ⟩, hy₁, hy₂⟩ := hbase y
      have e1 := hd₁ _ _ (δ.map e₁.continuous)
      have e2 := hd₂ _ _ (δ.map e₂.continuous)
      rw [hg₁ _ hy₁, sub_zero] at e1
      rw [hg₂ _ hy₂, sub_zero] at e2
      rw [← e1, ← e2]
      exact congrArg f (ofPath_eq fun t => he (δ t))
    let G : X → A := fun x =>
      if h : x ∈ range ι₁ then g₁ h.choose else
        g₂ ((hcov ▸ mem_univ x : x ∈ range ι₁ ∪ range ι₂).resolve_left h).choose
    have hG₁ : ∀ w, G (ι₁ w) = g₁ w := fun w => by
      have h : ι₁ w ∈ range ι₁ := mem_range_self w
      rw [show G (ι₁ w) = g₁ h.choose from dif_pos h, h₁.injective h.choose_spec]
    have hG₂ : ∀ w, G (ι₂ w) = g₂ w := fun w => by
      by_cases h : ι₂ w ∈ range ι₁
      · rw [show G (ι₂ w) = g₁ h.choose from dif_pos h]
        exact hagree _ _ h.choose_spec
      · have h' := (hcov ▸ mem_univ (ι₂ w) : ι₂ w ∈ range ι₁ ∪ range ι₂).resolve_left h
        rw [show G (ι₂ w) = g₂ h'.choose from dif_neg h, h₂.injective h'.choose_spec]
    -- the cocycle is the coboundary of `G` on a path in one piece
    have hpiece : ∀ (p q : X) (γ : Path p q), range γ ⊆ range ι₁ ∨ range γ ⊆ range ι₂ →
        f (SingularSimplex.ofPath γ) = G q - G p := by
      rintro p q γ (hγ | hγ)
      · obtain ⟨a, b, δ, rfl, rfl, hδ⟩ := exists_lift_path h₁ γ hγ
        rw [hG₁, hG₁, ← hd₁ a b δ]
        exact congrArg f (ofPath_eq fun t => (hδ t).symm)
      · obtain ⟨a, b, δ, rfl, rfl, hδ⟩ := exists_lift_path h₂ γ hγ
        rw [hG₂, hG₂, ← hd₂ a b δ]
        exact congrArg f (ofPath_eq fun t => (hδ t).symm)
    -- and so on every path
    have hall : ∀ (p q : X) (γ : Path p q), f (SingularSimplex.ofPath γ) = G q - G p := by
      intro p q γ
      let k : I → A := fun t =>
        f (SingularSimplex.ofPath (γ.subpath 0 t)) - (G (γ t) - G (γ 0))
      have hk : IsLocallyConstant k := by
        refine (IsLocallyConstant.iff_eventually_eq k).2 fun t => ?_
        obtain ⟨O, hO, hOγ⟩ := hloc (γ t)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
          (γ.continuous.continuousAt.preimage_mem_nhds hO)
        filter_upwards [Metric.ball_mem_nhds t hε] with s hs
        have hsub : range (γ.subpath t s) ⊆ O := by
          rw [Path.range_subpath]
          rintro _ ⟨u, hu, rfl⟩
          refine hball ?_
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs ⊢
          refine lt_of_le_of_lt (abs_sub_left_of_mem_uIcc ?_) hs
          rcases le_total t s with hts | hts
          · rw [uIcc_of_le hts] at hu
            rw [uIcc_of_le (show (t : ℝ) ≤ s from hts)]
            exact ⟨hu.1, hu.2⟩
          · rw [uIcc_of_ge hts] at hu
            rw [uIcc_of_ge (show (s : ℝ) ≤ t from hts)]
            exact ⟨hu.1, hu.2⟩
        have hts : f (SingularSimplex.ofPath (γ.subpath t s)) = G (γ s) - G (γ t) := by
          rcases hOγ _ _ _ hsub with h | h | ⟨δ₁, δ₂, hδ₁, hδ₂, hhom⟩
          · exact hpiece _ _ _ (Or.inl h)
          · exact hpiece _ _ _ (Or.inr h)
          · rw [SingularCochain.map_ofPath_eq_of_homotopic hφ hhom,
              SingularCochain.map_ofPath_trans hφ, hpiece _ _ _ hδ₁, hpiece _ _ _ hδ₂]
            abel
        have hcat : f (SingularSimplex.ofPath (γ.subpath 0 s)) =
            f (SingularSimplex.ofPath (γ.subpath 0 t)) + f (SingularSimplex.ofPath (γ.subpath t s)) := by
          rw [← SingularCochain.map_ofPath_trans hφ]
          exact (SingularCochain.map_ofPath_eq_of_homotopic hφ
            ⟨Path.Homotopy.subpathTransSubpath γ 0 t s⟩).symm
        show f _ - _ = f _ - _
        rw [hcat, hts]
        abel
      have h01 : k 1 = k 0 := hk.apply_eq_of_preconnectedSpace 1 0
      have h0 : k 0 = 0 := by
        show f (SingularSimplex.ofPath (γ.subpath 0 0)) - (G (γ 0) - G (γ 0)) = 0
        rw [Path.subpath_self, SingularCochain.map_ofPath_refl hφ, sub_self, sub_zero]
      rw [h0] at h01
      have h1 := sub_eq_zero.1 h01
      have h2 : f (SingularSimplex.ofPath γ) = f (SingularSimplex.ofPath (γ.subpath 0 1)) :=
        congrArg f (ofPath_eq fun u => by simp [Path.subpath])
      rw [h2, h1, γ.source, γ.target]
    have hGS : ∀ x ∈ S, G x = 0 := by
      intro x hx
      rcases hS hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rw [hG₁, hg₁ w hw]
      · rw [hG₂, hg₂ w hw]
    refine eq_zero_of_evalLoop_of_evalPath S _ (fun x γ => ?_) fun x y hx hy γ => ?_
    · exact (hall x x γ).trans (sub_self _)
    · exact (hall x y γ).trans (by rw [hGS x hx, hGS y hy, sub_self])

end relativeCohomology

end AlgebraicTopology
