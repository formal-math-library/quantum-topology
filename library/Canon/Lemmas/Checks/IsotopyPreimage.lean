/-
The points at which an isotopy of a knot meets a link, as an inverse image on the annulus.
-/
import Canon.Skein.ThreadUnion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The inverse image of a link under an isotopy of a knot

An isotopy of framed knots is a map `H` of the annulus `S¹ × [1, 2]` with embedded stages, and the
set `Skein.isotopyIntersectionSet` has one point for each point of the inverse image `H ⁻¹ K` of the
link `K`.  The parity of a transverse isotopy is the number of points of that inverse image.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Checks.IsotopyPreimage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The cores of an isotopy of framed links form, for each component, a continuous map of the
annulus whose stages are embedded circles. -/
theorem exists_annulus_map [IsManifold I ∞ M] [T2Space M] {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : Skein.IsFramedLinkIsotopy I G) (j : Fin n) :
    ∃ h : C(AddCircle (1 : ℝ) × Icc (1 : ℝ) 2, M),
      (∀ (x : ℝ) t, h (x, t) = G t j (x, 0)) ∧ ∀ t, IsEmbedding fun x => h (x, t) := by
  have hp : ∀ t : Icc (1 : ℝ) 2, Function.Periodic (fun x => G t j (x, 0)) 1 := fun t x =>
    (hG.2.1 t t.2).2.1 j x 0
  let f : AddCircle (1 : ℝ) × Icc (1 : ℝ) 2 → M := fun q => (hp q.2).lift q.1
  have hf : ∀ (x : ℝ) t, f (x, t) = G t j (x, 0) := fun x t => (hp t).lift_coe x
  have hc : Continuous f := by
    have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (id : Icc (1 : ℝ) 2 → _)) :=
      (QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
    refine hq.isQuotientMap.continuous_iff.2 ?_
    refine Continuous.congr ?_ fun q : ℝ × Icc (1 : ℝ) 2 => (hf q.1 q.2).symm
    exact (hG.1 j).continuous.comp (by fun_prop : Continuous fun q : ℝ × Icc (1 : ℝ) 2 =>
      ((q.2 : ℝ), q.1, (0 : ℝ)))
  refine ⟨⟨f, hc⟩, hf, fun t => ?_⟩
  refine (Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => ?_).isEmbedding
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨-, -, k, rfl⟩ := (hG.2.1 t t.2).2.2.2.1 j j x 0 y 0 (by simp) (by simp)
    ((hf x t).symm.trans (hxy.trans (hf y t)))
  exact (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩))

variable {m : ℕ} {F : ℝ → ℝ × ℝ → M} {b : Fin m → ℝ × ℝ → M}
  {h : AddCircle (1 : ℝ) × Icc (1 : ℝ) 2 → M}

omit [TopologicalSpace M] in
/-- **The intersection set is the inverse image of the link**: reducing the first coordinate modulo
one is a bijection onto the inverse image of the link under the isotopy. -/
theorem exists_equiv_preimage (hh : ∀ (x : ℝ) t, h (x, t) = F t (x, 0)) :
    ∃ e : Skein.isotopyIntersectionSet F b ≃ h ⁻¹' ⋃ i, range fun y => b i (y, 0),
      ∀ p, (e p).1 = ((p.1.1 : AddCircle (1 : ℝ)), ⟨p.1.2, p.2.2.1⟩) := by
  let f : Skein.isotopyIntersectionSet F b → h ⁻¹' ⋃ i, range fun y => b i (y, 0) := fun p =>
    ⟨((p.1.1 : AddCircle (1 : ℝ)), ⟨p.1.2, p.2.2.1⟩), by
      obtain ⟨i, y, hy⟩ := p.2.2.2
      exact mem_iUnion.2 ⟨i, y, ((hh _ _).trans hy).symm⟩⟩
  have hmem : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → x ∈ Ico (0 : ℝ) (0 + 1) := fun hx => by simpa using hx
  refine ⟨Equiv.ofBijective f ⟨fun p q hpq => ?_, fun ⟨⟨x, t⟩, hx⟩ => ?_⟩, fun _ => rfl⟩
  · have h1 := congrArg (fun z => (AddCircle.equivIco (1 : ℝ) 0 z.1.1 : ℝ)) hpq
    have h2 := congrArg (fun z => (z.1.2 : ℝ)) hpq
    simp only [f, AddCircle.equivIco_coe_eq (hmem p.2.1), AddCircle.equivIco_coe_eq (hmem q.2.1)]
      at h1
    exact Subtype.ext (Prod.ext h1 h2)
  · have hx1 := (AddCircle.equivIco (1 : ℝ) 0 x).2
    have hx2 : ((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) : AddCircle (1 : ℝ)) = x :=
      AddCircle.coe_equivIco
    obtain ⟨i, y, hy⟩ := mem_iUnion.1 hx
    refine ⟨⟨(AddCircle.equivIco (1 : ℝ) 0 x, t), by simpa using hx1, t.2, i, y, ?_⟩,
      Subtype.ext (Prod.ext hx2 rfl)⟩
    exact ((hh _ t).symm.trans (by rw [hx2])).trans hy.symm

/-- The parity of a transverse isotopy is the number of points of the inverse image, modulo two. -/
theorem ncard_preimage_of_isTransverseIntersectionParity [IsManifold I ∞ M]
    (hh : ∀ (x : ℝ) t, h (x, t) = F t (x, 0)) {d : ZMod 2}
    (hd : Skein.IsTransverseIntersectionParity I F b d) :
    (h ⁻¹' ⋃ i, range fun y => b i (y, 0)).Finite ∧
      ((h ⁻¹' ⋃ i, range fun y => b i (y, 0)).ncard : ZMod 2) = d := by
  obtain ⟨e, -⟩ := exists_equiv_preimage (b := b) hh
  have := hd.2.1.to_subtype
  refine ⟨Set.finite_coe_iff.1 (Finite.of_equiv _ e), ?_⟩
  rw [← hd.2.2, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e]

end Checks.IsotopyPreimage
