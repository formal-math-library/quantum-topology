/-
The bidegree of the maps of moving parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Motions
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDegree

/-!
# The degree of a motion

The annuli of a motion are homeomorphic to the product of the link at the inner end with a
segment, so their Euler characteristic is `0` and the map keeps the bidegree.

## Main results

* `Lasagna.Theory.exists_motionEquiv_degree`: the isomorphisms in each bidegree.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter AlgebraicTopology

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {P : σ → ℝ → ℂ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' : SphereLink}

open Shape

/-- **The annuli of a motion have Euler characteristic `0`.** -/
theorem Shape.eulerCharacteristic_motion [Fintype σ] (h : IsMotion cmp dir P) {r x y : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : IsSchedule r φ x y) (hx : x ∈ Icc (0 : ℝ) 1)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) {D : Diagram (fun _ : Unit => K) K'}
    (hD : D.surface.HasShape T (motionShape cmp dir P r φ)) :
    eulerCharacteristic D.surface.carrier = 0 := by
  let I' := Icc r 1
  have : CompactSpace K.carrier := by
    obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
    exact e.compactSpace
  have : ContractibleSpace I' := (convex_Icc _ _).contractibleSpace (Set.nonempty_Icc.2 hr.2.le)
  let sheet : σ → ℝ × ℝ → E4 := fun a q => shellMap T (cmp a) (q.1, q.2, P a (φ q.1))
  have hper : ∀ a ρ t (n : ℤ), sheet a (ρ, t + n * (2 * Real.pi)) = sheet a (ρ, t) :=
    fun a ρ t n => shellMap_periodic T (cmp a) ρ t _ n
  have hex : ∀ p : K.carrier, ∃ q : σ × ℝ, p.1 = T (cmp q.1) (q.2, P q.1 x) := fun p => by
    obtain ⟨a, t, e⟩ := hK.carrier_eq.subset p.2
    exact ⟨(a, t), e⟩
  choose par hpar using hex
  let f : K.carrier × I' → E4 := fun q => sheet (par q.1).1 (q.2, (par q.1).2)
  have heq : ∀ (a : σ) (θ : ℝ) (p : K.carrier), p.1 = T (cmp a) (θ, P a x) →
      ∀ ρ, sheet (par p).1 (ρ, (par p).2) = sheet a (ρ, θ) := by
    intro a θ p hp ρ
    obtain ⟨hi, hw, n, hn⟩ := T.injective ((hpar p).symm.trans hp)
    have e : (par p).1 = a := h.injective _ _ x hx hi hw
    rw [e, show (par p).2 = θ + n * (2 * Real.pi) by linarith, hper]
  let π : σ × Icc 0 (2 * Real.pi) × I' → K.carrier × I' := fun q =>
    (⟨T (cmp q.1) (q.2.1, P q.1 x), hK.carrier_eq.superset ⟨_, _, rfl⟩⟩, q.2.2)
  let : TopologicalSpace σ := ⊥
  have : DiscreteTopology σ := ⟨rfl⟩
  have hπc : Continuous π := by
    refine continuous_prod_of_discrete_left.2 fun a => Continuous.prodMk
      (Continuous.subtype_mk ?_ _) continuous_snd
    exact (T.contMDiff (cmp a)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const (y := P a x)))
  have hπs : Surjective π := fun ⟨p, ρ⟩ => by
    refine ⟨((par p).1, ⟨toIcoMod Real.two_pi_pos 0 (par p).2, ⟨(toIcoMod_mem_Ico _ _ _).1, by
      simpa using (toIcoMod_mem_Ico Real.two_pi_pos 0 (par p).2).2.le⟩⟩, ρ), ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    show T (cmp (par p).1) (toIcoMod Real.two_pi_pos 0 (par p).2, P (par p).1 x) = p.1
    rw [hpar p, toIcoMod, zsmul_eq_mul]
    exact (Function.Periodic.sub_int_mul_eq (f := fun u => T (cmp (par p).1) (u, P (par p).1 x))
      (fun u => T.periodic _ u _) _)
  have hq : Topology.IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
  have hsheet : ∀ a, Continuous (sheet a) := fun a =>
    (contDiff_shellMap T (cmp a)).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
      (((h.contDiff a).comp hφ.contDiff).continuous.comp continuous_fst)))
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have e : f ∘ π = fun q => sheet q.1 (q.2.2, q.2.1) := funext fun q => heq q.1 q.2.1 _ rfl _
    rw [e]
    exact continuous_prod_of_discrete_left.2 fun a => (hsheet a).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
  have hinj : Injective f := fun p q hpq => by
    have h0 : ∀ ρ : I', (0 : ℝ) < ρ := fun ρ => hr.1.trans_le ρ.2.1
    obtain ⟨hi, er, ez, n, hn⟩ := eq_of_shellMap_eq T (q := ((p.2 : ℝ), (par p.1).2, _))
      (q' := ((q.2 : ℝ), (par q.1).2, _)) (h0 p.2) (h0 q.2) hpq
    simp only at er ez hn
    rw [er] at ez
    have e : (par p.1).1 = (par q.1).1 := h.injective _ _ _ (hφ.mem _) hi ez
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext er)
    rw [hpar p.1, hpar q.1, e, hn]
    exact Function.Periodic.int_mul (f := fun u => T (cmp (par q.1).1) (u, P (par q.1).1 x))
      (fun u => T.periodic _ u _) n _
  have hrange : Set.range f = D.surface.carrier := by
    rw [hD.carrier_eq, motionShape_eq h hr.2 hφ.contDiff]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, _, _, mem_iUnion.2 ⟨_, q.2, q.2.2, 1, one_pos, rfl⟩, _, rfl⟩
    · rintro ⟨i, p, v, hp, t, rfl⟩
      obtain ⟨a, ρ, hρ, c, -, e⟩ := mem_iUnion.1 hp
      cases e
      exact ⟨(⟨T (cmp a) (t, P a x), hK.carrier_eq.superset ⟨a, t, rfl⟩⟩, ⟨ρ, hρ⟩),
        heq a t _ rfl ρ⟩
  obtain ⟨N, -, hN⟩ := K.exists_isHomologyFinite_carrier
  rw [← eulerCharacteristic_eq_of_homeomorph
      (((hfc.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)),
    eulerCharacteristic_eq_of_homotopyEquiv
        ((((ContinuousMap.HomotopyEquiv.refl K.carrier).prodCongr
      (ContractibleSpace.hequiv_unit I').some)).trans
        (Homeomorph.prodPUnit K.carrier).toHomotopyEquiv)]
  exact hN

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **The map of a motion keeps the bidegree.** -/
theorem Theory.IsMotionMap.exists_apply_of {A : Theory.{v} R N} [Fintype σ]
    (h : IsMotion cmp dir P) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) (hK' : IsPlaced T K' cmp (fun a => P a y) dir)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d}
    (he : A.IsMotionMap cmp dir P T x y e) (d : ℤ × ℤ) (v : A.space K d) :
    ∃ v' : A.space K' d, e (DirectSum.of (fun p => A.space K p) d v) =
      DirectSum.of (fun p => A.space K' p) d v' := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨φ, hφ, -⟩ := exists_isSchedule h2.2 hx hy
  obtain ⟨D, hb, hS⟩ := exists_motionDiagram h h2 hφ hK hK'
  have hdeg : D.surface.degree N (fun _ : Unit => d) = d := by
    simp [Surface.degree, eulerCharacteristic_motion h h2 hφ hx hK hS]
  rw [← he _ h2 φ hφ D hb hS, A.totalMap_of]
  generalize A.evaluate D (fun _ => d) (fun _ => v) = z
  revert z
  rw [hdeg]
  exact fun z => ⟨z, rfl⟩

/-- **The isomorphisms of a motion in each bidegree.** -/
theorem Theory.exists_motionEquiv_degree (A : Theory.{v} R N) [Fintype σ]
    (h : IsMotion cmp dir P) (hK : IsPlaced T K cmp (fun a => P a 0) dir)
    (hK' : IsPlaced T K' cmp (fun a => P a 1) dir) :
    ∃ (e : ∀ d, A.space K d ≃ₗ[R] A.space K' d) (e' : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d),
      A.IsMotionMap cmp dir P T 0 1 e' ∧ ∀ d v, e' (DirectSum.of (fun p => A.space K p) d v) =
        DirectSum.of (fun p => A.space K' p) d (e d v) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨E, hE, hE'⟩ := A.exists_motionEquiv h hK hK'
  choose f hf using fun d (v : A.space K d) => hE.exists_apply_of h h0 h1 hK hK' d v
  choose g hg using fun d (v : A.space K' d) => hE'.exists_apply_of h h1 h0 hK' hK d v
  have hi := fun d => DirectSum.of_injective (β := fun p => A.space K' p) d
  have hi' := fun d => DirectSum.of_injective (β := fun p => A.space K p) d
  refine ⟨fun d => LinearEquiv.ofLinearMap
    { toFun := f d
      map_add' := fun v w => hi d (by rw [← hf, map_add, map_add, hf, hf, ← map_add])
      map_smul' := fun c v => hi d (by
        simp only [← DirectSum.lof_eq_of R] at hf ⊢
        rw [← hf, map_smul, map_smul, hf, RingHom.id_apply, map_smul]) }
    { toFun := g d
      map_add' := fun v w => hi' d (by rw [← hg, map_add, map_add, hg, hg, ← map_add])
      map_smul' := fun c v => hi' d (by
        simp only [← DirectSum.lof_eq_of R] at hg ⊢
        rw [← hg, map_smul, map_smul, hg, RingHom.id_apply, map_smul]) }
    (LinearMap.ext fun v => hi d ?_) (LinearMap.ext fun v => hi' d ?_), E.toLinearMap, hE,
    fun d v => hf d v⟩
  · show DirectSum.of (fun p => A.space K' p) d (f d (g d v)) =
      DirectSum.of (fun p => A.space K' p) d v
    rw [← hf, ← hg]
    exact E.apply_symm_apply _
  · show DirectSum.of (fun p => A.space K p) d (g d (f d v)) =
      DirectSum.of (fun p => A.space K p) d v
    rw [← hg, ← hf]
    exact E.symm_apply_apply _

end Lasagna

end
