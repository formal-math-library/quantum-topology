/-
The annuli of a cut manifold over boundary tori.
-/
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Annuli over boundary tori

Let a torus of a manifold `M` meet a surface `S` in the graph of `u` and open up, in `M` cut along
`S`, into an annulus `A`. If the graph is injective on fundamental groups in `S` and `S` in `M`,
the annulus is injective in the cut manifold. If no loop of `S` is homotopic to a meridian of the
torus, no disc of the cut manifold meets the annulus in one arc across it and the part over the
surface in the rest of its rim.

## Main results

* `SkeinStructure.Guts.isPi1Injective_range_annulus`
* `SkeinStructure.Guts.not_exists_spanning_disc`
-/

open Set Topology Manifold3
open scoped unitInterval

namespace SkeinStructure.Guts

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {S : Set M}
  {π : X → M} {T : C(Circle × Circle, M)} {u : C(Circle, Circle)} {A : C(Circle × I, X)}

/-- An opened torus is incompressible if its graph is in the surface and the surface in `M`. -/
theorem isPi1Injective_range_annulus (hπc : Continuous π) (hA : IsEmbedding A)
    (hπA : ∀ p, π (A p) = T (p.1, u p.1 * Circle.exp (2 * Real.pi * p.2))) {g : C(Circle, S)}
    (hg : ∀ z, (g z : M) = T (z, u z)) (hinj : IsPi1Injective S)
    (hcore : ∀ z, Function.Injective (FundamentalGroup.map g z)) :
    IsPi1Injective (range A) := by
  intro x
  obtain ⟨a, rfl⟩ := (hA.toHomeomorph).surjective x
  let e := hA.toHomeomorph
  let j : C(range A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  suffices h : Function.Injective (FundamentalGroup.map (j.comp (e : C(Circle × I, range A))) a) by
    refine fun p q hpq => ?_
    obtain ⟨p', rfl⟩ := (Canon.fundamentalGroup_map_bijective_of_homeomorph e a).2 p
    obtain ⟨q', rfl⟩ := (Canon.fundamentalGroup_map_bijective_of_homeomorph e a).2 q
    refine congrArg _ (h ?_)
    exact ((Canon.fundamentalGroup_map_comp_apply j (e : C(Circle × I, range A)) a p').trans
      hpq).trans (Canon.fundamentalGroup_map_comp_apply j (e : C(Circle × I, range A)) a q').symm
  rw [show j.comp (e : C(Circle × I, range A)) = A from rfl]
  refine Canon.fundamentalGroup_map_injective_of_comp (g := ⟨π, hπc⟩) ?_
  let i : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let H : ContinuousMap.Homotopy ((i.comp g).comp (ContinuousMap.fst : C(Circle × I, Circle)))
      ((⟨π, hπc⟩ : C(X, M)).comp A) :=
    { toFun := fun q => π (A (q.2.1, q.1 * q.2.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun q => by simp [hπA, i, hg]
      map_one_left := fun q => by simp }
  refine Canon.fundamentalGroup_map_injective_of_homotopic ⟨H⟩ ?_
  have hfst : Function.Injective
      (FundamentalGroup.map (ContinuousMap.fst : C(Circle × I, Circle)) a) := by
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨fun z => (z, 0), by fun_prop⟩ : C(Circle, Circle × I))) ?_
    exact Canon.fundamentalGroup_map_injective_of_homotopic (f := ContinuousMap.id _)
      ⟨{ toFun := fun q => (q.2.1, unitInterval.symm q.1 * q.2.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun q => by simp
         map_one_left := fun q => by simp }⟩
      (Canon.fundamentalGroup_map_id_injective a)
  intro p q hpq
  simp only [Canon.fundamentalGroup_map_comp_apply] at hpq
  exact hfst (hcore _ (hinj _ hpq))

/-- No disc crosses an opened torus once and has the rest of its rim over the surface, if no loop
of the surface is homotopic to a meridian. -/
theorem not_exists_spanning_disc (hπc : Continuous π) (hA : IsEmbedding A)
    (hπA : ∀ p, π (A p) = T (p.1, u p.1 * Circle.exp (2 * Real.pi * p.2)))
    (hgraph : T ⁻¹' S = {p | p.2 = u p.1})
    (hmer : ∀ (s : S) (γ : Path s s) (δ : Path (s : M) s) (p : Circle × Circle),
      (∀ t, δ t = T (p.1, p.2 * Circle.exp (2 * Real.pi * t))) →
      ¬ (γ.map continuous_subtype_val).Homotopic δ) :
    ¬ ∃ (d : C(Metric.closedBall (0 : ℂ) 1, X)) (z w : Circle),
      d '' {q | ‖(q : ℂ)‖ = 1 ∧ 0 ≤ (q : ℂ).im} ⊆ π ⁻¹' S ∧
      d '' {q | ‖(q : ℂ)‖ = 1 ∧ (q : ℂ).im ≤ 0} ⊆ range A ∧
      (∃ q : Metric.closedBall (0 : ℂ) 1, (q : ℂ) = 1 ∧ d q = A (z, 0)) ∧
      ∃ q : Metric.closedBall (0 : ℂ) 1, (q : ℂ) = -1 ∧ d q = A (w, 1) := by
  rintro ⟨d, z, w, hupper, hlower, ⟨q₀, hq₀, hd₀⟩, q₁, hq₁, hd₁⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (Metric.nonempty_closedBall.2 zero_le_one)
  have hball : ∀ r : ℝ, Complex.exp ((r : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun r => by simp [Complex.norm_exp_ofReal_mul_I]
  -- the two halves of the rim
  have hends : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ p : Path q₀ q₁,
      ∀ t, ((p t : Metric.closedBall (0 : ℂ) 1) : ℂ) =
        Complex.exp (((s * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    intro s hs
    refine ⟨⟨⟨fun t => ⟨_, hball (s * Real.pi * t)⟩, by fun_prop⟩, Subtype.ext ?_,
      Subtype.ext ?_⟩, fun t => rfl⟩
    · simp [hq₀]
    · rcases hs with rfl | rfl <;> simp [hq₁, Complex.exp_neg]
  obtain ⟨up, hup⟩ := hends 1 (Or.inl rfl)
  obtain ⟨dn, hdn⟩ := hends (-1) (Or.inr rfl)
  have hudh : (up.map d.continuous).Homotopic (dn.map d.continuous) :=
    (SimplyConnectedSpace.paths_homotopic up dn).map d
  have hupS : ∀ t, π (d (up t)) ∈ S := fun t => hupper ⟨up t, by
    constructor
    · rw [hup, Complex.norm_exp_ofReal_mul_I]
    · rw [hup, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity)
        (by nlinarith [Real.pi_pos, t.2.2]), rfl⟩
  have hdnA : ∀ t, d (dn t) ∈ range A := fun t => hlower ⟨dn t, by
    constructor
    · rw [hdn, Complex.norm_exp_ofReal_mul_I]
    · rw [hdn, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (by nlinarith [Real.pi_pos, t.2.1]) (by nlinarith [Real.pi_pos, t.2.2]), rfl⟩
  -- the lower half runs along a side of the annulus, then straight across
  let e := hA.toHomeomorph
  let a : Path ((z, 0) : Circle × I) (w, 1) :=
    ⟨⟨fun t => e.symm ⟨d (dn t), hdnA t⟩, by fun_prop⟩,
      e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext (by simp [e, hd₀])),
      e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext (by simp [e, hd₁]))⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    (nonempty_Icc.2 zero_le_one)
  let v : Path ((w, 0) : Circle × I) (w, 1) := (Path.refl w).prod ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  let b : Path ((z, 0) : Circle × I) (w, 0) := (a.map continuous_fst).prod (Path.refl 0)
  have hab : a.Homotopic (b.trans v) := by
    rw [Path.trans_prod_eq_prod_trans]
    have : a = (a.map continuous_fst).prod (a.map continuous_snd) := Path.ext rfl
    rw [this]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl _).symm
      (SimplyConnectedSpace.paths_homotopic _ _).some⟩
  let i : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hzero : ∀ y, π (A (y, 0)) = T (y, u y) := fun y => by simp [hπA]
  have hone : ∀ y, π (A (y, 1)) = T (y, u y) := fun y => by simp [hπA]
  have hS : ∀ y, T (y, u y) ∈ S := fun y => by
    show (y, u y) ∈ T ⁻¹' S
    rw [hgraph]
    rfl
  have h0 : π (d q₀) = T (z, u z) := by rw [hd₀, hzero]
  have h1 : π (d q₁) = T (w, u w) := by rw [hd₁, hone]
  let sz : S := ⟨_, hS z⟩
  let sw : S := ⟨_, hS w⟩
  let γ₁ : Path sz sw := ⟨⟨fun t => ⟨π (d (up t)), hupS t⟩, by fun_prop⟩,
    Subtype.ext (by simp [h0, sz]), Subtype.ext (by simp [h1, sw])⟩
  let γ₂ : Path sz sw := ⟨⟨fun t => ⟨T ((a t).1, u (a t).1), hS _⟩, by fun_prop⟩,
    Subtype.ext (by simp [sz]), Subtype.ext (by simp [sw])⟩
  let δ : Path (sw : M) sw := ⟨⟨fun t => T (w, u w * Circle.exp (2 * Real.pi * t)), by fun_prop⟩,
    by simp [sw], by simp [sw]⟩
  refine hmer sw (γ₂.symm.trans γ₁) δ (w, u w) (fun t => rfl) (Path.Homotopic.Quotient.eq.1 ?_)
  have hA' : ((b.trans v).map (hπc.comp A.continuous)).cast (hzero z).symm (hone w).symm =
      (γ₂.map continuous_subtype_val).trans δ := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, hπA]
    split_ifs <;> simp [b, v, γ₂, δ, sw, Path.prod_coe]
  have hγ₁ : (γ₁.map continuous_subtype_val).Homotopic
      ((γ₂.map continuous_subtype_val).trans δ) := by
    rw [← hA']
    have hd := hudh.map ⟨π, hπc⟩
    have ha : (dn.map d.continuous).map hπc =
        (a.map (hπc.comp A.continuous)).cast (congrArg π hd₀) (congrArg π hd₁) :=
      Path.ext (funext fun t => congrArg π (congrArg Subtype.val
        (e.apply_symm_apply ⟨d (dn t), hdnA t⟩)).symm)
    replace hd := (ha ▸ hd).trans
      ((hab.map ⟨π ∘ A, hπc.comp A.continuous⟩).pathCast (congrArg π hd₀) (congrArg π hd₁))
    refine Path.Homotopic.trans ?_ (hd.pathCast h0.symm h1.symm)
    exact ⟨(Path.Homotopy.refl _).cast (Path.ext rfl) (Path.ext rfl)⟩
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    show γ₂.symm.map continuous_subtype_val = (γ₂.map continuous_subtype_val).symm from
      Path.ext rfl, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.eq.2 hγ₁, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end SkeinStructure.Guts
