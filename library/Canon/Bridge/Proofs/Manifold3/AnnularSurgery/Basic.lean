/-
Surgery of a surface along an annulus that runs from a curve of it to the boundary.
-/
import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# Annular surgery

Let an annulus run from a curve of a surface `S` to the boundary of a space, and let a thickening
of it be parametrised by `Circle × I × (-1, 1)`, the surface at `1` and the boundary at `0`.
Surgery replaces the band of heights less than `3 / 4` about the curve by the graphs of a height
function and of its negative. The result is the surface less the band of heights less than
`3 / 8`, up to a homeomorphism homotopic to the inclusion.

## Main definitions

* `Manifold3.AnnularSlab`: the thickening of the annulus.
* `Manifold3.AnnularSlab.surgered`: the surface after surgery.

## Main results

* `Manifold3.AnnularSlab.exists_homeomorph_cut`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A thickened annulus from a curve of `S` to the boundary, with the height of the two annuli
that surgery puts in. -/
structure AnnularSlab (S : Set M) where
  /-- The thickening. -/
  map : Circle × I × Ioo (-1 : ℝ) 1 → M
  /-- It is an embedding. -/
  isEmbedding : IsEmbedding map
  /-- It meets the surface at `1`. -/
  mem_iff : ∀ p, map p ∈ S ↔ p.2.1 = 1
  /-- It meets the boundary at `0`. -/
  mem_boundary_iff : ∀ p, map p ∈ Canon.manifoldBoundary 3 M ↔ p.2.1 = 0
  /-- Its part off the surface is open. -/
  isOpen_image : IsOpen (map '' {p | p.2.1 ≠ 1})
  /-- Its part on the surface is open there. -/
  isOpen_trace : IsOpen (Subtype.val ⁻¹' (map '' {p | p.2.1 = 1}) : Set S)
  /-- The height of the new annuli. -/
  height : Circle × I → ℝ
  /-- The height is continuous. -/
  continuous_height : Continuous height
  /-- The height is between zero and three quarters. -/
  height_mem : ∀ a, height a ∈ Ioc (0 : ℝ) (3 / 4)
  /-- Along the curve it is three quarters. -/
  height_one : ∀ u, height (u, 1) = 3 / 4

namespace AnnularSlab

variable {S : Set M} (A : AnnularSlab S)

/-- The height of the upper or lower new annulus. -/
def signedHeight (s : Bool) (a : Circle × I) : Ioo (-1 : ℝ) 1 :=
  ⟨bif s then A.height a else -A.height a, by
    have h := A.height_mem a
    cases s <;> constructor <;> simp only [cond_true, cond_false] <;> linarith [h.1, h.2]⟩

/-- The new annuli. -/
def annulus (q : Bool × Circle × I) : M := A.map (q.2.1, q.2.2, A.signedHeight q.1 q.2)

/-- The band of the surface about the curve of heights less than `w`. -/
def band (w : ℝ) : Set M := A.map '' {p | p.2.1 = 1 ∧ |(p.2.2 : ℝ)| < w}

/-- The upper or lower edge of the narrow band. -/
def edge (s : Bool) (u : Circle) : M :=
  A.map (u, 1, ⟨bif s then 3 / 8 else -(3 / 8), by cases s <;> norm_num⟩)

/-- The surface after surgery. -/
def surgered : Set M := S \ A.band (3 / 4) ∪ range A.annulus

/-- The signed height is continuous. -/
theorem continuous_signedHeight (s : Bool) : Continuous (A.signedHeight s) := by
  have := A.continuous_height
  refine Continuous.subtype_mk ?_ _
  cases s <;> simp only [cond_true, cond_false] <;> fun_prop

/-- The new annuli form a continuous map. -/
theorem continuous_annulus : Continuous A.annulus := by
  refine A.isEmbedding.continuous.comp (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk ?_))
  exact continuous_prod_of_discrete_left.2 A.continuous_signedHeight

/-- The new annuli are injective. -/
theorem injective_annulus : Injective A.annulus := by
  rintro ⟨s, u, r⟩ ⟨s', u', r'⟩ h
  simp only [annulus, A.isEmbedding.injective.eq_iff, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  have h0 := (A.height_mem (u, r)).1
  cases s <;> cases s' <;> first
    | rfl
    | (have := congrArg (fun t : Ioo (-1 : ℝ) 1 => (t : ℝ)) h
       simp only [signedHeight, cond_true, cond_false] at this
       linarith)

/-- A band is open in the surface. -/
theorem isOpen_band (w : ℝ) : IsOpen (Subtype.val ⁻¹' A.band w : Set S) := by
  have hcl : IsOpen {p : Circle × I × Ioo (-1 : ℝ) 1 | |(p.2.2 : ℝ)| < w} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨V, hV, hVe⟩ := A.isEmbedding.isOpen_iff.1 hcl
  convert A.isOpen_trace.inter (hV.preimage continuous_subtype_val) using 1
  ext x
  simp only [band, mem_preimage, mem_image, mem_inter_iff]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, h⟩
    exact ⟨⟨p, h1, h⟩, h ▸ hVe.ge h2⟩
  · rintro ⟨⟨p, h1, h⟩, hx⟩
    exact ⟨p, ⟨h1, hVe.le (show A.map p ∈ V from h ▸ hx)⟩, h⟩

/-- The surface less a band is closed. -/
theorem isClosed_diff_band (hS : IsClosed S) (w : ℝ) : IsClosed (S \ A.band w) := by
  have h := hS.isClosedEmbedding_subtypeVal.isClosedMap _ (A.isOpen_band w).isClosed_compl
  convert h using 1
  ext x
  simp

/-- The surgered surface is closed. -/
theorem isClosed_surgered [T2Space M] (hS : IsClosed S) : IsClosed A.surgered :=
  (A.isClosed_diff_band hS _).union (isCompact_range A.continuous_annulus).isClosed

/-- The surgered surface has the rim of the old one and the ends of the two annuli as rim. -/
theorem surgered_inter_boundary : A.surgered ∩ Canon.manifoldBoundary 3 M =
    S ∩ Canon.manifoldBoundary 3 M ∪ A.annulus '' {q | q.2.2 = 0} := by
  have hb : ∀ w, Disjoint (A.band w) (Canon.manifoldBoundary 3 M) := fun w =>
    disjoint_left.2 fun x ⟨p, hp, hx⟩ hxb => by
      have h0 := (A.mem_boundary_iff p).1 (hx ▸ hxb)
      rw [hp.1] at h0
      exact zero_ne_one h0.symm
  ext x
  constructor
  · rintro ⟨hx | ⟨q, rfl⟩, hxb⟩
    · exact .inl ⟨hx.1, hxb⟩
    · exact .inr ⟨q, (A.mem_boundary_iff _).1 hxb, rfl⟩
  · rintro (⟨hx, hxb⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨.inl ⟨hx, fun h => disjoint_left.1 (hb _) h hxb⟩, hxb⟩
    · exact ⟨.inr (mem_range_self q), (A.mem_boundary_iff _).2 hq⟩

/-- The path of a point of a new annulus to the band. -/
private def push (v : I) (q : Bool × Circle × I) : M :=
  A.map (q.2.1, ⟨(1 - (v : ℝ)) * q.2.2 + v, by
      constructor <;> nlinarith [v.2.1, v.2.2, q.2.2.2.1, q.2.2.2.2]⟩,
    ⟨bif q.1 then (1 - (v : ℝ)) * A.height q.2 + v * (3 / 8 + 3 / 8 * q.2.2)
      else -((1 - (v : ℝ)) * A.height q.2 + v * (3 / 8 + 3 / 8 * q.2.2)), by
      have h := A.height_mem q.2
      cases q.1 <;> constructor <;> simp only [cond_true, cond_false] <;>
        nlinarith [v.2.1, v.2.2, q.2.2.2.1, q.2.2.2.2, h.1, h.2]⟩)

/-- The surgered surface is homeomorphic to the surface less a narrow band, by a homeomorphism
homotopic to the inclusion along the slab that fixes the surface off the wide band and takes
the rims of the new annuli to the edges of the narrow band. -/
theorem exists_homeomorph_cut [T2Space M] [CompactSpace M] (hS : IsClosed S) :
    ∃ κ : A.surgered ≃ₜ ↥(S \ A.band (3 / 8)),
      (∀ x : A.surgered, (x : M) ∈ S \ A.band (3 / 4) → (κ x : M) = x) ∧
      (∀ (s : Bool) (u : Circle) (x : A.surgered), A.annulus (s, u, 0) = x →
        (κ x : M) = A.edge s u) ∧
      ∃ H : C(I × A.surgered, M), (∀ x, H (0, x) = x) ∧ ∀ x, H (1, x) = κ x := by
  classical
  have hTc := A.isClosed_surgered hS
  have : CompactSpace A.surgered := isCompact_iff_compactSpace.1 hTc.isCompact
  have hannS : ∀ q, A.annulus q ∈ S \ A.band (3 / 4) → q.2.2 = 1 := fun q h =>
    (A.mem_iff _).1 h.1
  have hpush0 : ∀ q, A.push 0 q = A.annulus q := fun q => by
    simp only [push, annulus, signedHeight]
    congr 2
    refine Prod.ext (Subtype.ext (by simp)) (Subtype.ext ?_)
    rcases q with ⟨_ | _, _⟩ <;> simp
  have hpush1 : ∀ v q, q.2.2 = 1 → A.push v q = A.annulus q := fun v q hq => by
    simp only [push, annulus, signedHeight]
    congr 2
    have h : A.height q.2 = 3 / 4 := by
      rw [show q.2 = (q.2.1, 1) from Prod.ext rfl hq, A.height_one]
    refine Prod.ext (Subtype.ext (by simp [hq])) (Subtype.ext ?_)
    have h1 : (q.2.2 : ℝ) = 1 := congrArg Subtype.val hq
    obtain ⟨_ | _, u, r⟩ := q <;> simp only [cond_true, cond_false] at h h1 ⊢ <;> rw [h, h1] <;>
      ring
  let Q : I × ↥A.surgered → M := fun z =>
    if h : (z.2 : M) ∈ S \ A.band (3 / 4) then z.2 else A.push z.1 (z.2.2.resolve_left h).choose
  have hQS : ∀ v (x : A.surgered), (x : M) ∈ S \ A.band (3 / 4) → Q (v, x) = x := fun v x h =>
    dif_pos h
  have hQA : ∀ v (x : A.surgered) q, A.annulus q = x → Q (v, x) = A.push v q := fun v x q hq => by
    by_cases h : (x : M) ∈ S \ A.band (3 / 4)
    · rw [hQS v x h, hpush1 v q (hannS q (hq ▸ h)), hq]
    · refine (dif_neg h).trans ?_
      rw [A.injective_annulus ((x.2.resolve_left h).choose_spec.trans hq.symm)]
  have hQ : Continuous Q := by
    let U : Set (I × A.surgered) := {z | (z.2 : M) ∈ S \ A.band (3 / 4)}
    let V : Set (I × A.surgered) := {z | (z.2 : M) ∈ range A.annulus}
    have hcov : U ∪ V = univ := eq_univ_of_forall fun z => z.2.2
    have hU : IsClosed U := (A.isClosed_diff_band hS _).preimage (by fun_prop)
    have hV : IsClosed V := (isCompact_range A.continuous_annulus).isClosed.preimage (by fun_prop)
    refine continuousOn_univ.1 (hcov ▸ ContinuousOn.union_of_isClosed ?_ ?_ hU hV)
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun z hz =>
        hQS z.1 z.2 hz
    · let e := (A.continuous_annulus.isClosedEmbedding A.injective_annulus).isEmbedding.toHomeomorph
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have hp : Continuous fun z : V => A.push z.1.1 (e.symm ⟨z.1.2, z.2⟩) := by
        have hpc : Continuous fun w : I × Bool × Circle × I => A.push w.1 w.2 := by
          have := A.continuous_height
          refine A.isEmbedding.continuous.comp ((by fun_prop : Continuous
            fun w : I × Bool × Circle × I => w.2.2.1).prodMk
              ((Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk ?_ _)))
          refine (?_ : Continuous ((fun w : Bool × ℝ => bif w.1 then w.2 else -w.2) ∘
            fun w : I × Bool × Circle × I => (w.2.1,
              (1 - (w.1 : ℝ)) * A.height w.2.2 + w.1 * (3 / 8 + 3 / 8 * w.2.2.2))))
          exact (continuous_prod_of_discrete_left.2 fun s => by
            cases s <;> simp only [cond_true, cond_false] <;> fun_prop).comp (by fun_prop)
        exact hpc.comp ((continuous_subtype_val.fst).prodMk
          (e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)))
      exact hp.congr fun z => (hQA z.1.1 z.1.2 _
        (congrArg Subtype.val (e.apply_symm_apply ⟨z.1.2, z.2⟩) :)).symm
  have hpos : ∀ r : I, (0 : ℝ) < 3 / 8 + 3 / 8 * (r : ℝ) := fun r => by linarith [r.2.1]
  have hone : ∀ q : Bool × Circle × I, ∃ t : Ioo (-1 : ℝ) 1, A.push 1 q = A.map (q.2.1, 1, t) ∧
      (t : ℝ) = (bif q.1 then (3 / 8 + 3 / 8 * (q.2.2 : ℝ)) else -(3 / 8 + 3 / 8 * q.2.2)) ∧
      |(t : ℝ)| = 3 / 8 + 3 / 8 * (q.2.2 : ℝ) := fun q => by
    refine ⟨_, congrArg A.map (Prod.ext rfl (Prod.ext (Subtype.ext (by simp)) rfl)), ?_, ?_⟩
    · rcases q with ⟨_ | _, _⟩ <;> simp
    · rcases q with ⟨_ | _, u, r⟩ <;> simp only [cond_true, cond_false, Icc.coe_one] <;>
        ring_nf <;> first
          | rw [abs_of_pos (by linarith [hpos r])]
          | (rw [abs_of_neg (by linarith [hpos r])]; ring)
  have hmem : ∀ x, Q (1, x) ∈ S \ A.band (3 / 8) := fun x => by
    rcases x.2 with h | ⟨q, hq⟩
    · rw [hQS 1 x h]
      exact ⟨h.1, fun ⟨p, hp, hpx⟩ => h.2 ⟨p, ⟨hp.1, hp.2.trans (by norm_num)⟩, hpx⟩⟩
    · obtain ⟨t, ht, -, hta⟩ := hone q
      rw [hQA 1 x q hq, ht]
      refine ⟨(A.mem_iff _).2 rfl, fun ⟨p, hp, hpx⟩ => ?_⟩
      rw [A.isEmbedding.injective hpx] at hp
      have : |(t : ℝ)| < 3 / 8 := hp.2
      linarith [q.2.2.2.1]
  let K : C(A.surgered, ↥(S \ A.band (3 / 8))) :=
    ⟨fun x => ⟨Q (1, x), hmem x⟩, (hQ.comp (by fun_prop)).subtype_mk _⟩
  have hnear : ∀ q : Bool × Circle × I, ∀ y ∈ S \ A.band (3 / 4),
      A.push 1 q = y → A.annulus q = y := fun q y hy hqy => by
    refine (hpush1 1 q ?_).symm.trans hqy
    by_contra hne
    obtain ⟨t, ht, -, hta⟩ := hone q
    refine hy.2 (hqy ▸ ⟨_, ⟨rfl, ?_⟩, ht.symm⟩)
    have hr : (q.2.2 : ℝ) < 1 := q.2.2.2.2.lt_of_ne fun h => hne (Subtype.ext h)
    show |(t : ℝ)| < 3 / 4
    linarith
  have hinj : Injective K := by
    intro x y h
    replace h : Q (1, x) = Q (1, y) := congrArg Subtype.val h
    rcases x.2 with hx | ⟨q, hq⟩
    · rcases y.2 with hy | ⟨q', hq'⟩
      · exact Subtype.ext ((hQS 1 x hx).symm.trans (h.trans (hQS 1 y hy)))
      · rw [hQS 1 x hx, hQA 1 y q' hq'] at h
        exact Subtype.ext ((hnear q' x hx h.symm).symm.trans hq')
    · rw [hQA 1 x q hq] at h
      rcases y.2 with hy | ⟨q', hq'⟩
      · rw [hQS 1 y hy] at h
        exact Subtype.ext (hq.symm.trans (hnear q y hy h))
      · obtain ⟨t, ht, hts, -⟩ := hone q
        obtain ⟨t', ht', hts', -⟩ := hone q'
        rw [hQA 1 y q' hq', ht, ht'] at h
        obtain ⟨h2, -, rfl⟩ := by simpa using A.isEmbedding.injective h
        refine Subtype.ext (hq.symm.trans (Eq.trans ?_ hq'))
        congr 1
        obtain ⟨s, u, r⟩ := q
        obtain ⟨s', u', r'⟩ := q'
        cases s <;> cases s' <;> simp only [cond_true, cond_false] at hts hts' <;>
          first
            | exact Prod.ext rfl (Prod.ext h2 (Subtype.ext (by linarith)))
            | (exfalso; linarith [hpos r, hpos r'])
  have hsurj : Surjective K := by
    rintro ⟨y, hy⟩
    by_cases h : y ∈ A.band (3 / 4)
    · obtain ⟨⟨u, r, t⟩, ⟨hr, ht⟩, rfl⟩ := h
      change r = 1 at hr
      change |(t : ℝ)| < 3 / 4 at ht
      subst hr
      have ht' : 3 / 8 ≤ |(t : ℝ)| := not_lt.1 fun h' => hy.2 ⟨_, ⟨rfl, h'⟩, rfl⟩
      refine ⟨⟨A.annulus (decide (0 < (t : ℝ)), u, ⟨(|(t : ℝ)| - 3 / 8) * (8 / 3),
        by constructor <;> linarith⟩), .inr ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
      show Q (1, _) = _
      rw [hQA 1 _ _ rfl]
      refine congrArg A.map (Prod.ext rfl (Prod.ext (Subtype.ext (by simp)) (Subtype.ext ?_)))
      rcases lt_or_ge 0 (t : ℝ) with h0 | h0
      · simp [h0, abs_of_pos h0]
        ring
      · simp [h0.not_gt, abs_of_nonpos h0]
        ring
    · exact ⟨⟨y, .inl ⟨hy.1, h⟩⟩, Subtype.ext (hQS 1 _ ⟨hy.1, h⟩)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective K ⟨hinj, hsurj⟩) K.continuous,
    fun x hx => hQS 1 x hx, fun s u x hx => ?_, ⟨Q, hQ⟩, fun x => ?_, fun x => rfl⟩
  · show Q (1, x) = _
    obtain ⟨t, ht, hts, -⟩ := hone (s, u, 0)
    rw [hQA 1 x _ hx, ht, edge]
    refine congrArg A.map (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))
    cases s <;> simpa using hts
  rcases x.2 with h | ⟨q, hq⟩
  · exact hQS 0 x h
  · exact (hQA 0 x q hq).trans ((hpush0 q).trans hq)

end AnnularSlab

end Manifold3

end
