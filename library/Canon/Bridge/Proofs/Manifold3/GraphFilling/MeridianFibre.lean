/-
Fillings of Seifert fibred spaces along the fibres.
-/
import Canon.Lemmas.FundamentalGroup.CirclePowers
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.NormalSurfaces.TorusFamily.BoundaryFibres
import Canon.Lemmas.NormalSurfaces.TorusFamily.HalfTube
import Canon.Lemmas.Topology.CircleMissesPoint
import Canon.Lemmas.Topology.PlanarThinCover
import Canon.Lemmas.Topology.SolidTorusExtension
import Mathlib.Topology.TietzeExtension

/-!
# Fillings along the fibres

Let a space without torsion in its fundamental groups consist of a connected Seifert fibred space
and solid tori attached to all of its boundary tori so that the meridians are fibres: on each
torus the fibres are the levels of `w ^ k * exp L`, with `w` the longitude and `k ≠ 0`. Then every
fibre is null-homotopic, and the space maps to the space of fibres, a surface, so that it has a
finite open cover without four common points by sets with null-homotopic inclusions. A space in
which such covers are impossible, like a closed aspherical 3-manifold, is no such filling.

Route: a fibre in a boundary torus is null-homotopic as its power lifts along the longitude; this
spreads over fibred solid tori as there is no torsion; a half tube at a boundary fibre is pushed
onto the torus, and the set over an arc of fibres there is null-homotopic for the same reason.

## Main results

* `Manifold3.GraphFilling.false_of_meridian_fibres`
-/

noncomputable section

open Set Topology Metric

namespace Manifold3.GraphFilling

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- A map through a solid torus is homotopic to the core composed with the longitude. -/
theorem homotopic_core (σ : C(closedBall (0 : ℂ) 1 × Circle, X))
    (f : C(A, closedBall (0 : ℂ) 1 × Circle)) :
    (σ.comp f).Homotopic ((⟨fun w : Circle => σ (⟨0, mem_closedBall_self zero_le_one⟩, w),
      by fun_prop⟩ : C(Circle, X)).comp ⟨fun a => (f a).2, by fun_prop⟩) := by
  have hmem : ∀ p : unitInterval × A,
      (1 - (p.1 : ℝ) : ℝ) • ((f p.2).1 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 p.1.2.2)]
    exact mul_le_one₀ (sub_le_self _ p.1.2.1) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (f p.2).1.2)
  refine ⟨⟨⟨fun p => σ (⟨_, hmem p⟩, (f p.2).2), σ.continuous.comp
    ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))⟩, fun a => ?_, fun a => ?_⟩⟩
  · change σ _ = σ (f a)
    congr 1
    exact Prod.ext (Subtype.ext (by simp)) rfl
  · change σ _ = σ _
    congr 1
    exact Prod.ext (Subtype.ext (by simp)) rfl

/-- A map through a solid torus on which a longitudinal monomial `w ^ k * exp L`, `k ≠ 0`, misses
a value is null-homotopic. -/
theorem nullhomotopic_of_monomial_ne [PathConnectedSpace X]
    (σ : C(closedBall (0 : ℂ) 1 × Circle, X)) {k : ℤ} (hk : k ≠ 0)
    (L : C(closedBall (0 : ℂ) 1 × Circle, ℝ)) {v : Circle}
    (f : C(A, closedBall (0 : ℂ) 1 × Circle))
    (hf : ∀ a, (f a).2 ^ k * Circle.exp (L (f a)) ≠ v) : (σ.comp f).Nullhomotopic := by
  obtain ⟨θ, hθ⟩ := Circle.exists_continuous_lift_of_forall_ne
    ⟨fun a => (f a).2 ^ k * Circle.exp (L (f a)), by fun_prop⟩ v hf
  obtain ⟨y, hy⟩ := Circle.nullhomotopic_comp_of_zpow_eq_exp
    ⟨fun a => (f a).2, by fun_prop⟩ hk
    ⟨fun a => Complex.arg (v : ℂ) + θ a + -L (f a), by fun_prop⟩ (fun a => by
      change (f a).2 ^ k = Circle.exp (Complex.arg (v : ℂ) + θ a + -L (f a))
      rw [Circle.exp_add, Circle.exp_add, Circle.exp_arg, Circle.exp_neg,
        eq_mul_inv_iff_mul_eq]
      exact hθ a)
    (⟨fun w : Circle => σ (⟨0, mem_closedBall_self zero_le_one⟩, w), by fun_prop⟩ : C(Circle, X))
  exact ⟨y, (homotopic_core σ f).trans hy⟩

/-- A monomial `z ↦ z ^ k * exp (G z)` with `k ≠ 0` takes every value. -/
theorem surjective_monomial {k : ℤ} (hk : k ≠ 0) (G : C(Circle, ℝ)) :
    Function.Surjective fun z : Circle => z ^ k * Circle.exp (G z) := by
  intro v
  by_contra h
  push Not at h
  obtain ⟨θ, hθ⟩ := Circle.exists_continuous_lift_of_forall_ne
    ⟨fun z => z ^ k * Circle.exp (G z), by fun_prop⟩ v h
  have h1 := Circle.nullhomotopic_comp_of_zpow_eq_exp (ContinuousMap.id Circle) hk
    ⟨fun z => Complex.arg (v : ℂ) + θ z + -G z, by fun_prop⟩ (fun z => by
      change z ^ k = Circle.exp (Complex.arg (v : ℂ) + θ z + -G z)
      rw [Circle.exp_add, Circle.exp_add, Circle.exp_arg, Circle.exp_neg,
        eq_mul_inv_iff_mul_eq]
      exact hθ z) (ContinuousMap.id Circle)
  rw [ContinuousMap.id_comp, ← Circle.degree_eq_zero_iff_nullhomotopic, Circle.degree_id] at h1
  exact one_ne_zero h1

/-- **Fillings along the fibres.** A compact path connected space without torsion and without
thin covers by sets with null-homotopic inclusions does not consist of a connected Seifert fibred
space and solid tori attached along all of its boundary with meridians among the fibres. -/
theorem false_of_meridian_fibres {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PathConnectedSpace X]
    (htf : ∀ (y : X) (g : FundamentalGroup X y), IsOfFinOrder g → g = 1)
    (hthin : ∀ (n : ℕ) (U : Fin n → Set X), (∀ a, IsOpen (U a)) → (∀ x, ∃ a, x ∈ U a) →
      (∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅) →
      (∀ a, (⟨Subtype.val, continuous_subtype_val⟩ : C(U a, X)).Nullhomotopic) → False)
    {C : Set X} (hC : IsClosed C) (hCc : IsPreconnected C) (S : SeifertFibration C)
    {ι : Type*} [Finite ι] [Nonempty ι] (σ : ι → C(closedBall (0 : ℂ) 1 × Circle, X))
    (hσ : ∀ i, IsClosedEmbedding (σ i))
    (hdis : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hcov : C ∪ ⋃ i, range (σ i) = univ) (hmeet : ∀ i p, σ i p ∈ C ↔ ‖(p.1 : ℂ)‖ = 1)
    (hbd : ∀ c : C, c ∈ TopManifold.boundary 3 C ↔ ∃ i, (c : X) ∈ range (σ i))
    (hfib : ∀ i, ∃ (k : ℤ) (L : C(Circle × Circle, ℝ)), k ≠ 0 ∧ ∀ (a b : Circle × Circle)
      (x y : C), (x : X) = σ i (SolidTorusExtension.circleToDisc a.1, a.2) →
      (y : X) = σ i (SolidTorusExtension.circleToDisc b.1, b.2) →
      (S.fibres.r x y ↔ a.2 ^ k * Circle.exp (L a) = b.2 ^ k * Circle.exp (L b))) :
    False := by
  classical
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hCc
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hB2 : T2Space (Quotient S.fibres) := S.t2Space_fibreSpace
  have : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num [Circle.coe_exp] at h'⟩⟩
  set incl : C(C, X) := ⟨Subtype.val, continuous_subtype_val⟩ with hincl
  -- the boundary tori
  choose k L hk hkL using hfib
  have hcd : Continuous SolidTorusExtension.circleToDisc :=
    continuous_subtype_val.subtype_mk _
  let bd : ι → C(Circle × Circle, C) := fun i =>
    ⟨fun a => ⟨σ i (SolidTorusExtension.circleToDisc a.1, a.2),
      (hmeet i _).2 (Circle.norm_coe a.1)⟩,
      ((σ i).continuous.comp ((hcd.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have hbdmem : ∀ i (c : C), (c : X) ∈ range (σ i) → c ∈ range (bd i) := by
    rintro i c ⟨p, hp⟩
    have h : ‖(p.1 : ℂ)‖ = 1 := (hmeet i p).1 (hp ▸ c.2)
    refine ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 h⟩, p.2), Subtype.ext ?_⟩
    exact (congrArg (σ i) (Prod.ext (Subtype.ext rfl) rfl)).trans hp
  have hbdσ : ∀ i a, (bd i a : X) ∈ range (σ i) := fun i a => mem_range_self _
  have hsame : ∀ i (c d : C), (c : X) ∈ range (σ i) → S.fibres.r d c →
      (d : X) ∈ range (σ i) := by
    intro i c d hc hdc
    by_contra hd
    have hK : {e | S.fibres.r e c} ⊆ TopManifold.boundary 3 C := fun e he =>
      S.mem_boundary_of_rel ((hbd c).2 ⟨i, hc⟩) he
    have hclosed : ∀ j, IsClosed {e : C | (e : X) ∈ range (σ j)} := fun j =>
      (hσ j).isClosed_range.preimage continuous_subtype_val
    obtain ⟨e, -, hei, hej⟩ := isPreconnected_closed_iff.1 (S.isConnected_fibre c).isPreconnected
      {e : C | (e : X) ∈ range (σ i)} (⋃ j : {j // j ≠ i}, {e : C | (e : X) ∈ range (σ j)})
      (hclosed i) (isClosed_iUnion_of_finite fun j => hclosed j)
      (fun e he => by
        obtain ⟨j, hj⟩ := (hbd e).1 (hK he)
        rcases eq_or_ne j i with rfl | hne
        · exact Or.inl hj
        · exact Or.inr (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩))
      ⟨c, S.fibres.refl c, hc⟩ ⟨d, hdc, by
        obtain ⟨j, hj⟩ := (hbd d).1 (hK hdc)
        exact mem_iUnion.2 ⟨⟨j, fun h => hd (h ▸ hj)⟩, hj⟩⟩
    obtain ⟨⟨j, hj⟩, hej⟩ := mem_iUnion.1 hej
    exact disjoint_left.1 (hdis hj.symm) hei hej
  let u : ι → C(Circle × Circle, Circle) := fun i =>
    ⟨fun a => a.2 ^ k i * Circle.exp (L i a), by fun_prop⟩
  have hu : ∀ i a b, S.fibres.r (bd i a) (bd i b) ↔ u i a = u i b := fun i a b =>
    hkL i a b _ _ rfl rfl
  have husurj : ∀ i, Function.Surjective (u i) := fun i v => by
    obtain ⟨z, hz⟩ := surjective_monomial (hk i)
      ((L i).comp ⟨fun z => (1, z), by fun_prop⟩) v
    exact ⟨(1, z), hz⟩
  have hβex : ∀ i, ∃ β : C(Circle, Quotient S.fibres), Function.Injective β ∧
      ∀ a, β (u i a) = S.fibreMk (bd i a) := by
    intro i
    have hq := (u i).continuous.isClosedMap.isQuotientMap (u i).continuous (husurj i)
    let f : C(Circle × Circle, Quotient S.fibres) :=
      ⟨fun a => S.fibreMk (bd i a), S.continuous_fibreMk.comp (bd i).continuous⟩
    have hf : Function.FactorsThrough f (u i) := fun a b h =>
      S.fibreMk_eq_iff.2 ((hu i a b).2 h)
    have hval : ∀ a, hq.lift f hf (u i a) = f a := fun a =>
      congrFun (congrArg DFunLike.coe (hq.lift_comp f hf)) a
    refine ⟨hq.lift f hf, fun v w hvw => ?_, hval⟩
    obtain ⟨a, rfl⟩ := husurj i v
    obtain ⟨b, rfl⟩ := husurj i w
    rw [hval, hval] at hvw
    exact (hu i a b).1 (S.fibreMk_eq_iff.1 hvw)
  choose β hβi hβ using hβex
  have hemb : IsClosedEmbedding fun a : Circle × Circle =>
      ((SolidTorusExtension.circleToDisc a.1, a.2) : closedBall (0 : ℂ) 1 × Circle) :=
    ((hcd.comp continuous_fst).prodMk continuous_snd).isClosedEmbedding fun a b h =>
      Prod.ext (Subtype.ext (congrArg Subtype.val (congrArg Prod.fst h) :))
        (congrArg Prod.snd h :)
  have hLex : ∀ i, ∃ L' : C(closedBall (0 : ℂ) 1 × Circle, ℝ),
      L' ∘ (fun a : Circle × Circle => (SolidTorusExtension.circleToDisc a.1, a.2)) = L i :=
    fun i => (L i).exists_extension' hemb
  choose L' hL' using hLex
  let F : ι → C(closedBall (0 : ℂ) 1 × Circle, Circle) := fun i =>
    ⟨fun p => p.2 ^ k i * Circle.exp (L' i p), by fun_prop⟩
  have hF : ∀ i a, F i (SolidTorusExtension.circleToDisc a.1, a.2) = u i a := fun i a => by
    simp only [F, u, ContinuousMap.coe_mk, ← congrFun (hL' i) a, Function.comp_apply]
  -- the map to the space of fibres
  let π : C(C ⊕ (Σ _ : ι, closedBall (0 : ℂ) 1 × Circle), X) :=
    ⟨Sum.elim Subtype.val fun p => σ p.1 p.2,
      continuous_subtype_val.sumElim (continuous_sigma fun i => (σ i).continuous)⟩
  have hπs : Function.Surjective π := fun x => by
    rcases hcov.ge (mem_univ x) with h | h
    · exact ⟨.inl ⟨x, h⟩, rfl⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inr ⟨i, p⟩, rfl⟩
  have hπq := π.continuous.isClosedMap.isQuotientMap π.continuous hπs
  let Φ : C(C ⊕ (Σ _ : ι, closedBall (0 : ℂ) 1 × Circle), Quotient S.fibres) :=
    ⟨Sum.elim S.fibreMk fun p => β p.1 (F p.1 p.2), S.continuous_fibreMk.sumElim
      (continuous_sigma fun i => (β i).continuous.comp (F i).continuous)⟩
  have hΦ : Function.FactorsThrough Φ π := by
    have key : ∀ (c : C) i p, (c : X) = σ i p → S.fibreMk c = β i (F i p) := by
      intro c i p hcp
      obtain ⟨a, ha⟩ := hbdmem i c ⟨p, hcp.symm⟩
      have hp : (SolidTorusExtension.circleToDisc a.1, a.2) = p :=
        (hσ i).injective ((congrArg Subtype.val ha).trans hcp)
      rw [← hp, hF, hβ, ha]
    rintro (c | ⟨i, p⟩) (d | ⟨j, q⟩) h
    · exact congrArg S.fibreMk (Subtype.ext h)
    · exact key c j q h
    · exact (key d i p h.symm).symm
    · rcases eq_or_ne i j with rfl | hne
      · have hpq : p = q := (hσ i).injective h
        rw [hpq]
      · exact absurd ⟨q, (h : σ i p = σ j q).symm⟩ (disjoint_left.1 (hdis hne) ⟨p, rfl⟩)
  let R : C(X, Quotient S.fibres) := hπq.lift Φ hΦ
  have hR : ∀ z, R (π z) = Φ z := fun z =>
    congrFun (congrArg DFunLike.coe (hπq.lift_comp Φ hΦ)) z
  have hRC : ∀ c : C, R c = S.fibreMk c := fun c => hR (.inl c)
  have hRσ : ∀ i p, R (σ i p) = β i (F i p) := fun i p => hR (.inr ⟨i, p⟩)
  have hRfib : ∀ i p, ∃ c : C, (c : X) ∈ range (σ i) ∧ R (σ i p) = S.fibreMk c := fun i p => by
    obtain ⟨a, ha⟩ := husurj i (F i p)
    exact ⟨bd i a, hbdσ i a, by rw [hRσ, ← ha, hβ]⟩
  -- all fibres are null-homotopic
  have hmodel : ∀ c : C, ∃ N : Set C, N ∈ 𝓝ˢ {y | S.fibres.r y c} ∧
      (∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N) ∧
      ∀ y ∈ N, (incl.comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C({z | S.fibres.r z y}, C))).Nullhomotopic →
        (incl.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(N, C))).Nullhomotopic := by
    intro c
    obtain ⟨N, p, q, e, hN, hsat, -, hq, he⟩ := S.exists_nhds_nat c
    refine ⟨N, hN, hsat, fun y hy hnull => ?_⟩
    let τ : C(closedBall (0 : ℂ) 1 × Circle, X) :=
      (incl.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(N, C))).comp
        (e.symm : C(closedBall (0 : ℂ) 1 × Circle, N))
    let orb : C(Circle, closedBall (0 : ℂ) 1 × Circle) :=
      ⟨fun θ => solidTorusAct p q θ (e ⟨y, hy⟩),
        (continuous_solidTorusAct p q).comp (continuous_id.prodMk continuous_const)⟩
    let toFib : C(Circle, {z | S.fibres.r z y}) :=
      ⟨fun θ => ⟨(e.symm (orb θ) : C), S.fibres.symm ((he ⟨y, hy⟩ (e.symm (orb θ))).2
        ⟨θ, by rw [e.apply_symm_apply]; rfl⟩)⟩,
        (continuous_subtype_val.comp (e.symm.continuous.comp orb.continuous)).subtype_mk _⟩
    have h1 : (τ.comp orb).Nullhomotopic := hnull.comp_left toFib
    set w := (e ⟨y, hy⟩).2 with hw
    let core : C(Circle, X) :=
      ⟨fun z => τ (⟨0, mem_closedBall_self zero_le_one⟩, z), by fun_prop⟩
    let γ : C(Circle, X) := core.comp ⟨fun z => z * w, by fun_prop⟩
    have h2 : (γ.comp (Circle.zpowMap q)).Nullhomotopic := by
      obtain ⟨x₀, hx₀⟩ := h1
      exact ⟨x₀, (homotopic_core τ orb).symm.trans hx₀⟩
    have h3 := (FundamentalGroup.nullhomotopic_of_comp_zpowMap htf
      (Int.natCast_ne_zero.2 hq) h2).comp_left ⟨fun z => z * w⁻¹, by fun_prop⟩
    have h4 : γ.comp ⟨fun z => z * w⁻¹, by fun_prop⟩ = core :=
      ContinuousMap.ext fun z => congrArg core (inv_mul_cancel_right z w)
    rw [h4] at h3
    obtain ⟨x₁, hx₁⟩ := h3.comp_left
      ⟨fun z : N => (e z).2, continuous_snd.comp e.continuous⟩
    have h5 : τ.comp (e : C(N, closedBall (0 : ℂ) 1 × Circle)) =
        incl.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(N, C)) :=
      ContinuousMap.ext fun z => congrArg (fun v : N => ((v : C) : X)) (e.symm_apply_apply z)
    exact ⟨x₁, h5 ▸ (homotopic_core τ _).trans hx₁⟩
  let P : C → Prop := fun c =>
    (incl.comp (⟨Subtype.val, continuous_subtype_val⟩ : C({z | S.fibres.r z c}, C))).Nullhomotopic
  have hPN : ∀ (N : Set C), (∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N) →
      (incl.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(N, C))).Nullhomotopic →
      ∀ y ∈ N, P y := fun N hsat h y hy =>
    h.comp_left ⟨fun z : {z | S.fibres.r z y} => ⟨z, hsat y hy z (S.fibres.symm z.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hclopen : IsClopen {c | P c} := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun c hc => ?_)
      obtain ⟨N, hN, hsat, hnull⟩ := hmodel c
      have hcN : c ∈ N := subset_of_mem_nhdsSet hN (S.fibres.refl c)
      exact Filter.mem_of_superset (mem_nhdsSet_iff_forall.1 hN c (S.fibres.refl c))
        fun y hy hPy => hc (hPN N hsat (hnull y hy hPy) c hcN)
    · refine isOpen_iff_mem_nhds.2 fun c hc => ?_
      obtain ⟨N, hN, hsat, hnull⟩ := hmodel c
      have hcN : c ∈ N := subset_of_mem_nhdsSet hN (S.fibres.refl c)
      exact Filter.mem_of_superset (mem_nhdsSet_iff_forall.1 hN c (S.fibres.refl c))
        fun y hy => hPN N hsat (hnull c hcN hc) y hy
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hseed : P (bd i₀ 1) := by
    obtain ⟨v, hv⟩ : ∃ v : Circle, v ≠ u i₀ 1 := exists_ne _
    have hin : ∀ z : {z | S.fibres.r z (bd i₀ 1)}, ((z : C) : X) ∈ range (σ i₀) := fun z =>
      hsame i₀ _ _ (hbdσ i₀ 1) z.2
    let f : C({z | S.fibres.r z (bd i₀ 1)}, closedBall (0 : ℂ) 1 × Circle) :=
      ⟨fun z => (hσ i₀).isEmbedding.toHomeomorph.symm ⟨((z : C) : X), hin z⟩,
        (hσ i₀).isEmbedding.toHomeomorph.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    have hfσ : ∀ z, σ i₀ (f z) = ((z : C) : X) := fun z =>
      congrArg Subtype.val ((hσ i₀).isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hin z⟩)
    have h := nullhomotopic_of_monomial_ne (σ i₀) (hk i₀) (L' i₀) (v := v) f fun z h => hv (by
      obtain ⟨a, ha⟩ := hbdmem i₀ z (hin z)
      have hfz : f z = (SolidTorusExtension.circleToDisc a.1, a.2) :=
        (hσ i₀).injective ((hfσ z).trans (congrArg Subtype.val ha).symm)
      have h' : F i₀ (f z) = v := h
      rw [hfz, hF] at h'
      exact h'.symm.trans ((hu i₀ a 1).1 (ha.symm ▸ z.2)))
    have hcomp : (σ i₀).comp f =
        incl.comp (⟨Subtype.val, continuous_subtype_val⟩ : C({z | S.fibres.r z (bd i₀ 1)}, C)) :=
      ContinuousMap.ext hfσ
    exact (congrArg ContinuousMap.Nullhomotopic hcomp).mp h
  have hPall : ∀ c, P c := fun c =>
    (hclopen.eq_univ ⟨_, hseed⟩).ge (mem_univ c)
  -- sets of fibres with null-homotopic inclusion
  have hbclosed : IsClosed (TopManifold.boundary 3 C) := by
    have h : TopManifold.boundary 3 C = ⋃ i, {c : C | (c : X) ∈ range (σ i)} := by
      ext c
      simp only [hbd c, mem_iUnion, mem_ofPred_eq]
    rw [h]
    exact isClosed_iUnion_of_finite fun i =>
      (hσ i).isClosed_range.preimage continuous_subtype_val
  have hW : ∀ b : Quotient S.fibres, ∃ W : Set (Quotient S.fibres), IsOpen W ∧ b ∈ W ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R ⁻¹' W, X)).Nullhomotopic := by
    intro b
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    by_cases hx : x ∈ TopManifold.boundary 3 C
    · obtain ⟨i, hxi⟩ := (hbd x).1 hx
      obtain ⟨ψ, hψ, ⟨θ₀, hθ₀⟩, hψr, hψs, hψb⟩ :=
        NormalSurfaces.TorusFamily.exists_halfTube S hx
      obtain ⟨a₀, ha₀⟩ := hbdmem i x hxi
      obtain ⟨v, hv⟩ : ∃ v : Circle, v ≠ u i a₀ := exists_ne _
      set Wa : Set (Quotient S.fibres) :=
        ({β i v} ∪ ⋃ j : {j // j ≠ i}, range (β j))ᶜ with hWa
      have hWao : IsOpen Wa := (isClosed_singleton.union (isClosed_iUnion_of_finite
        fun j : {j // j ≠ i} => (isCompact_range (β (j : ι)).continuous).isClosed)).isOpen_compl
      have hWai : ∀ y, R y ∈ Wa → y ∈ (⋃ j, range (σ j)) →
          y ∈ range (σ i) ∧ ∀ p, σ i p = y → F i p ≠ v := by
        intro y hy hyj
        obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hyj
        rcases eq_or_ne j i with rfl | hne
        · exact ⟨mem_range_self _, fun q hq h => hy (Or.inl (by
            rw [← hq, hRσ, h, mem_singleton_iff]))⟩
        · exact (hy (Or.inr (mem_iUnion.2 ⟨⟨j, hne⟩, _, (hRσ j p).symm⟩))).elim
      have hxWa : S.fibreMk x ∈ Wa := by
        rintro (h | h)
        · rw [← ha₀, ← hβ, mem_singleton_iff] at h
          exact hv (hβi i h).symm
        · obtain ⟨⟨j, hj⟩, w, hw⟩ := mem_iUnion.1 h
          obtain ⟨a, rfl⟩ := husurj j w
          rw [hβ] at hw
          exact disjoint_left.1 (hdis hj)
            (hsame j _ _ (hbdσ j a) (S.fibres.symm (S.fibreMk_eq_iff.1 hw))) hxi
      have hline : Continuous fun z : {z : ℂ // 0 ≤ z.im} => S.fibreMk (ψ (z, θ₀)) :=
        S.continuous_fibreMk.comp (hψ.continuous.comp (continuous_id.prodMk continuous_const))
      obtain ⟨r, hr, hrWa⟩ := Metric.isOpen_iff.1 (hWao.preimage hline) ⟨0, le_rfl⟩
        (show S.fibreMk (ψ (⟨0, le_rfl⟩, θ₀)) ∈ Wa by rwa [hθ₀])
      have hlev : ∀ a, S.fibreMk (ψ a) = S.fibreMk (ψ (a.1, θ₀)) := fun a =>
        S.fibreMk_eq_iff.2 ((hψr _ _).2 rfl)
      refine ⟨S.fibreMk '' (ψ '' (ball (⟨0, le_rfl⟩ : {z : ℂ // 0 ≤ z.im}) r ×ˢ univ)),
        S.isOpenMap_fibreMk _ (hψ.isOpenMap _ (isOpen_ball.prod isOpen_univ)),
        ⟨x, ⟨(⟨0, le_rfl⟩, θ₀), ⟨mem_ball_self hr, mem_univ _⟩, hθ₀⟩, rfl⟩, ?_⟩
      set Y : Set X :=
        R ⁻¹' (S.fibreMk '' (ψ '' (ball (⟨0, le_rfl⟩ : {z : ℂ // 0 ≤ z.im}) r ×ˢ univ))) with hY
      have hYWa : ∀ y ∈ Y, R y ∈ Wa := by
        rintro y ⟨_, ⟨a, ⟨ha, -⟩, rfl⟩, hRy⟩
        rw [← hRy, hlev a]
        exact hrWa ha
      have hpsi : ∀ y : Y, ∀ h : (y : X) ∈ C, (⟨y, h⟩ : C) ∈ range ψ ∧
          ∀ a, ψ a = ⟨y, h⟩ → a.1 ∈ ball (⟨0, le_rfl⟩ : {z : ℂ // 0 ≤ z.im}) r := by
        rintro ⟨y, _, ⟨a, ⟨ha, -⟩, rfl⟩, hRy⟩ h
        rw [hRC ⟨y, h⟩, S.fibreMk_eq_iff] at hRy
        refine ⟨hψs _ _ hRy, fun a' ha' => ?_⟩
        have := (hψr a a').1 (ha' ▸ hRy)
        rwa [← this]
      -- push the half tube onto the torus
      let press : unitInterval × {z : ℂ // 0 ≤ z.im} → {z : ℂ // 0 ≤ z.im} := fun p =>
        ⟨(p.2.1.re : ℂ) + (((1 - (p.1 : ℝ)) * p.2.1.im : ℝ) : ℂ) * Complex.I, by
          have h1 := mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2
          simpa using h1⟩
      have hpressc : Continuous press := by fun_prop
      let H : unitInterval × Y → X := fun p => if h : (p.2 : X) ∈ C then
        ((ψ (press (p.1, (hψ.isEmbedding.toHomeomorph.symm ⟨_, (hpsi p.2 h).1⟩).1),
          (hψ.isEmbedding.toHomeomorph.symm ⟨_, (hpsi p.2 h).1⟩).2) : C) : X) else (p.2 : X)
      have hinv : ∀ (c : C) (h : c ∈ range ψ),
          ψ (hψ.isEmbedding.toHomeomorph.symm ⟨c, h⟩) = c := fun c h =>
        congrArg Subtype.val (hψ.isEmbedding.toHomeomorph.apply_symm_apply ⟨c, h⟩)
      have hfix : ∀ (s : unitInterval) (y : Y), (y : X) ∈ ⋃ j, range (σ j) → H (s, y) = y := by
        intro s y hy
        by_cases h : (y : X) ∈ C
        · simp only [H, dif_pos h]
          set a := hψ.isEmbedding.toHomeomorph.symm ⟨_, (hpsi y h).1⟩ with ha
          have hay : ψ a = ⟨y, h⟩ := hinv _ (hpsi y h).1
          have him : a.1.1.im = 0 := (hψb a).1 (hay ▸ (hbd _).2 (mem_iUnion.1 hy))
          have hp : press (s, a.1) = a.1 := Subtype.ext (by
            apply Complex.ext <;> simp [press, him])
          rw [hp, hay]
        · simp only [H, dif_neg h]
      have hHc : Continuous H := by
        have hcl1 : IsClosed {p : unitInterval × Y | (p.2 : X) ∈ C} :=
          hC.preimage (continuous_subtype_val.comp continuous_snd)
        have hcl2 : IsClosed {p : unitInterval × Y | (p.2 : X) ∈ ⋃ j, range (σ j)} :=
          (isClosed_iUnion_of_finite fun j => (hσ j).isClosed_range).preimage
            (continuous_subtype_val.comp continuous_snd)
        rw [← continuousOn_univ]
        refine ContinuousOn.mono (ContinuousOn.union_of_isClosed (?_ : ContinuousOn H _)
          (?_ : ContinuousOn H _) hcl1 hcl2) fun p _ => hcov.ge (mem_univ (p.2 : X))
        · rw [continuousOn_iff_continuous_domRestrict]
          have hg : Continuous fun p : {p : unitInterval × Y | (p.2 : X) ∈ C} =>
              hψ.isEmbedding.toHomeomorph.symm
                ⟨⟨(p.1.2 : X), p.2⟩, (hpsi p.1.2 p.2).1⟩ :=
            hψ.isEmbedding.toHomeomorph.symm.continuous.comp
              (((continuous_subtype_val.comp (continuous_snd.comp
                continuous_subtype_val)).subtype_mk _).subtype_mk _)
          refine Continuous.congr (continuous_subtype_val.comp (hψ.continuous.comp
            ((hpressc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
              (continuous_fst.comp hg))).prodMk (continuous_snd.comp hg)))) fun p => ?_
          simp only [Set.domRestrict_apply, H, Function.comp_apply]
          rw [dif_pos (show (p.1.2 : X) ∈ C from p.2)]
        · exact ((continuous_subtype_val.comp continuous_snd).continuousOn).congr
            fun p hp => hfix p.1 p.2 hp
      have hend : ∀ y : Y, H (1, y) ∈ range (σ i) ∧
          ∀ p, σ i p = H (1, y) → F i p ≠ v := by
        intro y
        by_cases h : (y : X) ∈ C
        · set a := hψ.isEmbedding.toHomeomorph.symm ⟨_, (hpsi y h).1⟩ with ha
          set a' := (press (1, a.1), a.2) with ha'
          have hH : H (1, y) = (ψ a' : X) := by simp only [H, dif_pos h, a', a]
          have him : a'.1.1.im = 0 := by simp [a', press]
          have hball : a.1 ∈ ball (⟨0, le_rfl⟩ : {z : ℂ // 0 ≤ z.im}) r :=
            (hpsi y h).2 a (hinv _ (hpsi y h).1)
          have hball' : a'.1 ∈ ball (⟨0, le_rfl⟩ : {z : ℂ // 0 ≤ z.im}) r := by
            rw [mem_ball, Subtype.dist_eq, dist_zero_right] at hball ⊢
            refine lt_of_le_of_lt ?_ hball
            have hre : (a'.1 : ℂ) = ((a.1.1.re : ℝ) : ℂ) := by
              apply Complex.ext <;> simp [a', press]
            rw [hre, Complex.norm_real, Real.norm_eq_abs]
            exact Complex.abs_re_le_norm _
          rw [hH]
          refine hWai _ ?_ (mem_iUnion.2 ((hbd _).1 ((hψb a').2 him)))
          rw [hRC, hlev]
          exact hrWa hball'
        · have hy : (y : X) ∈ ⋃ j, range (σ j) := (hcov.ge (mem_univ _)).resolve_left h
          rw [hfix 1 y hy]
          exact hWai _ (hYWa y y.2) hy
      let f : C(Y, closedBall (0 : ℂ) 1 × Circle) :=
        ⟨fun y => (hσ i).isEmbedding.toHomeomorph.symm ⟨H (1, y), (hend y).1⟩,
          (hσ i).isEmbedding.toHomeomorph.symm.continuous.comp
            ((hHc.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
      have hfσ : ∀ y, σ i (f y) = H (1, y) := fun y =>
        congrArg Subtype.val ((hσ i).isEmbedding.toHomeomorph.apply_symm_apply ⟨_, (hend y).1⟩)
      obtain ⟨x₀, hx₀⟩ := nullhomotopic_of_monomial_ne (σ i) (hk i) (L' i) (v := v) f
        fun y => (hend y).2 _ (hfσ y)
      refine ⟨x₀, ContinuousMap.Homotopic.trans ⟨⟨⟨H, hHc⟩, fun y => ?_, fun y => (hfσ y).symm⟩⟩
        hx₀⟩
      by_cases h : (y : X) ∈ C
      · simp only [H, dif_pos h]
        set a := hψ.isEmbedding.toHomeomorph.symm ⟨_, (hpsi y h).1⟩ with ha
        have hp : press (0, a.1) = a.1 := Subtype.ext (by
          apply Complex.ext <;> simp [press])
        rw [hp, hinv _ (hpsi y h).1]
        rfl
      · simp only [H, dif_neg h]
        rfl
    · obtain ⟨N, hN, hsat, hnull⟩ := hmodel x
      have hxN : x ∈ N := subset_of_mem_nhdsSet hN (S.fibres.refl x)
      refine ⟨S.fibreMk '' (interior N \ TopManifold.boundary 3 C),
        S.isOpenMap_fibreMk _ (isOpen_interior.sdiff hbclosed),
        ⟨x, ⟨mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hN x (S.fibres.refl x)), hx⟩,
          rfl⟩, ?_⟩
      have hmem : ∀ y ∈ R ⁻¹' (S.fibreMk '' (interior N \ TopManifold.boundary 3 C)),
          ∃ h : y ∈ C, (⟨y, h⟩ : C) ∈ N := by
        rintro y ⟨o, ⟨hoN, hob⟩, hoy⟩
        by_cases h : y ∈ C
        · rw [hRC ⟨y, h⟩] at hoy
          exact ⟨h, hsat o (interior_subset hoN) _ (S.fibreMk_eq_iff.1 hoy)⟩
        · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 ((hcov.ge (mem_univ y)).resolve_left h)
          obtain ⟨c, hc, hRc⟩ := hRfib j p
          rw [hRc] at hoy
          exact absurd ((hbd o).2 ⟨j, hsame j c o hc (S.fibreMk_eq_iff.1 hoy)⟩) hob
      exact (hnull x hxN (hPall x)).comp_left
        ⟨fun y : R ⁻¹' (S.fibreMk '' (interior N \ TopManifold.boundary 3 C)) =>
            ⟨⟨(y : X), (hmem y y.2).1⟩, (hmem y y.2).2⟩,
          ((continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  choose W hWo hbW hWnull using hW
  have hloc : ∀ b : Quotient S.fibres,
      ∃ K ∈ 𝓝 b, IsCompact K ∧ ∃ c : C(K, ℂ), Function.Injective c := by
    intro b
    obtain ⟨K, hK, hKc, χ, hχc, hχi⟩ := S.exists_isCompact_planar b
    exact ⟨K, hK, hKc, ⟨K.domRestrict χ, hχc.domRestrict⟩,
      fun y z h => Subtype.ext (hχi y.2 z.2 h)⟩
  obtain ⟨n, U, hUo, hUc, hUW, hU4⟩ := exists_refinement_without_four_common_points hloc W hWo
    (eq_univ_of_forall fun b => mem_iUnion.2 ⟨b, hbW b⟩)
  refine hthin n (fun a => R ⁻¹' U a) (fun a => (hUo a).preimage R.continuous)
    (fun x => hUc (R x)) (fun a b c d hab hbc hcd => ?_) fun a => ?_
  · rw [← preimage_inter, ← preimage_inter, ← preimage_inter, hU4 a b c d hab hbc hcd,
      preimage_empty]
  · obtain ⟨b, hb⟩ := hUW a
    exact (hWnull b).comp_left
      ⟨inclusion (preimage_mono hb), continuous_inclusion _⟩

end Manifold3.GraphFilling
