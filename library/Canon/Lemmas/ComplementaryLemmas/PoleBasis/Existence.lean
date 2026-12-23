/-
Adapted bases on compact Riemann surfaces.
-/
import Canon.Algebra.Vertex.FreeFermion.ChiralState
import Canon.Lemmas.ComplementaryLemmas.PoleBasis.Echelon
import Canon.Lemmas.ComplementaryLemmas.PoleBasis.PolarMap

/-!
# Adapted bases on compact Riemann surfaces

The functions on a compact connected Riemann surface with one pole are polynomials in `1 / t` up to
functions that vanish at the pole, `t` a coordinate there, and so they have a reduced basis.

## Main results

* `ComplementaryLemmas.PoleBasis.nonempty_poleBasis`: the basis.
* `ComplementaryLemmas.PoleBasis.mem_index_iff`: it is indexed by the orders of the poles.
-/

open Filter RiemannSurface

noncomputable section

namespace ComplementaryLemmas.PoleBasis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {c : BoundaryCoordinates X 1}

/-- **Adapted bases exist** on every compact connected Riemann surface, for every coordinate. -/
theorem nonempty_poleBasis (c : BoundaryCoordinates X 1) : Nonempty (PoleBasis c) := by
  let T : functionsRegularAway (c.point 0) →ₗ[ℂ] Polynomial ℂ := polarPart c
  obtain ⟨b, hb⟩ := exists_basis (LinearMap.range T)
  let e := LinearEquiv.ofInjective T (polarPart_injective c)
  refine ⟨⟨degrees (LinearMap.range T), b.map e.symm, fun n => ?_⟩⟩
  obtain ⟨f, hf, hfm, -⟩ := exists_meromorphicOn (e.symm (b n)).2
  have h1 : T (e.symm (b n)) = b n := congrArg Subtype.val (e.apply_symm_apply (b n))
  have h2 : IsPolarPart c (e.symm (b n)) (T (e.symm (b n))) := isPolarPart_polarPart _
  rw [h1] at h2
  have h3 := meromorphicAt_comp_symm (c.coord_mem 0) (c.point_mem 0) (hfm _ trivial)
  rw [c.coord_point 0] at h3
  have h4 := h3.sub (meromorphicAt_eval_inv (b n))
  exact ⟨f, b n, hf.trans (by rw [Module.Basis.map_apply]), (hb n).1, (hb n).2.1, (hb n).2.2, h4,
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg h4).1 ⟨0, h2.tendsto hf⟩⟩

/-- The polar parts of an adapted basis have the admissible pole orders as degrees. -/
theorem exists_polarPart (B : PoleBasis c) :
    ∃ T : functionsRegularAway (c.point 0) →ₗ[ℂ] Polynomial ℂ,
      (∀ φ : functionsRegularAway (c.point 0), IsPolarPart c φ (T φ)) ∧
      ∀ n, T (B.basis n) ≠ 0 ∧ (T (B.basis n)).natDegree = n := by
  refine ⟨polarPart c, isPolarPart_polarPart, fun n => ⟨fun h => B.basis.ne_zero n
    ((map_eq_zero_iff _ (polarPart_injective c)).1 h), ?_⟩⟩
  obtain ⟨f, p, hf, -, hpn, -, h1, h2⟩ := B.regular n
  obtain ⟨a, ha⟩ := exists_isPolarPart_add_C h1 h2
  exact (congrArg Polynomial.natDegree ((isPolarPart_polarPart (B.basis n)).unique (hf ▸ ha))).trans
    (Polynomial.natDegree_add_C.trans hpn)

/-- **The admissible pole orders are the orders of the poles** of the functions that are regular off
the point. -/
theorem mem_index_iff (B : PoleBasis c) {n : ℕ} : n ∈ B.index ↔ ∃ f : X → ℂ,
    MeromorphicOn f Set.univ ∧ (∀ P ≠ c.point 0, 0 ≤ order f P) ∧
      order f (c.point 0) = ((-n : ℤ) : WithTop ℤ) := by
  classical
  obtain ⟨T, hT, hTB⟩ := exists_polarPart B
  constructor
  · intro hn
    obtain ⟨f, hf, hfm, hfo⟩ := exists_meromorphicOn (B.basis ⟨n, hn⟩).2
    have h1 := hT (B.basis ⟨n, hn⟩)
    rw [← hf] at h1
    exact ⟨f, hfm, hfo, by rw [h1.order_eq hfm (hTB ⟨n, hn⟩).1, (hTB ⟨n, hn⟩).2]⟩
  · rintro ⟨f, hf, hfo, hfn⟩
    have h0 : (f : Germ (codiscrete X) ℂ) ∈ functionsRegularAway (c.point 0) := by
      refine Submodule.mem_iSup_of_mem n ((coe_mem_riemannRochSpace hf).2 fun x => ?_)
      rw [Finsupp.single_apply]
      split_ifs with hx
      · rw [← hx, hfn]
      · exact hfo x (Ne.symm hx)
    obtain ⟨v, hv⟩ : ∃ v : functionsRegularAway (c.point 0), (f : Germ (codiscrete X) ℂ) = v :=
      ⟨⟨f, h0⟩, rfl⟩
    have h1 : IsPolarPart c f (T v) := hv ▸ hT v
    have h2 : v ≠ 0 := by
      rintro rfl
      have h3 : order f (c.point 0) = ⊤ := by
        rw [order_congr (f' := 0) (Germ.coe_eq.1 hv) (c.point 0)]
        exact meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)
      rw [h3] at hfn
      exact WithTop.top_ne_coe hfn
    have h3 : T v ≠ 0 := fun h => h2 (Subtype.ext (IsPolarPart.eq_zero v.2 (h ▸ hT v)))
    rw [h1.order_eq hf h3] at hfn
    have h4 : (T v).natDegree = n := by exact_mod_cast neg_inj.1 (WithTop.coe_inj.1 hfn)
    exact h4 ▸ natDegree_mem B.basis T hTB h2

end ComplementaryLemmas.PoleBasis
