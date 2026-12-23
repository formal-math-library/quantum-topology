/-
The lift of a triangulated surface is a triangulated surface.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedComplex
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceSubdivision

/-!
# The lift of a surface complex

Along a cocycle the triangles on a lifted edge and the link of a lifted vertex are those below, so
the lift of a surface complex with boundary is one, with the lifted positions as its boundary.

## Main results

* `FinePattern.triangle_mem_liftFaces`: a triangle lifts from each lift of a vertex.
* `FinePattern.isSurfaceComplex_lift`: the lift of a surface complex.
-/

namespace FinePattern

variable {ι : Type} [DecidableEq ι] {π : Type} [Group π] [DecidableEq π] {K : Set (Finset ι)}
  {ω : ι → ι → π}

/-- **A triangle lifts from each lift of a vertex.** -/
theorem triangle_mem_liftFaces (hω : IsCocycle K ω) (hK : IsClosedComplex K) {a c d : ι}
    (hac : a ≠ c) (hcd : c ≠ d) (had : a ≠ d) (h : ({a, c, d} : Finset ι) ∈ K) (g : π) :
    ({(g, a), (g * ω a c, c), (g * ω a d, d)} : Finset (π × ι)) ∈ liftFaces K ω := by
  have h3 : ({a, c, d} : Finset ι).card = 3 :=
    Finset.card_eq_three.2 ⟨a, c, d, hac, had, hcd, rfl⟩
  have edge : ∀ u w, u ≠ w → u ∈ ({a, c, d} : Finset ι) → w ∈ ({a, c, d} : Finset ι) →
      ({u, w} : Finset ι) ∈ K := fun u w huw hu hw =>
    hK _ h h3 _ (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw))
      (Finset.card_pair huw)
  have hda := hω.mul_symm d a had.symm (edge d a had.symm (by simp) (by simp))
  have hcyc : ω a c * ω c d = ω a d :=
    (mul_eq_one_iff_eq_inv.1 (hω.triangle a c d hac hcd had h)).trans
      (inv_eq_of_mul_eq_one_right hda)
  refine ⟨by simpa using h, ?_, ?_⟩
  · intro u hu v hv e
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd e hac
      | exact absurd e hac.symm
      | exact absurd e hcd
      | exact absurd e hcd.symm
      | exact absurd e had
      | exact absurd e had.symm
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | rfl | skip
    · show g = g * ω a c * ω c a
      rw [mul_assoc, hω.mul_symm a c hac (edge a c hac (by simp) (by simp)), mul_one]
    · show g * ω a d = g * ω a c * ω c d
      rw [mul_assoc, hcyc]
    · show g = g * ω a d * ω d a
      rw [mul_assoc, hω.mul_symm a d had (edge a d had (by simp) (by simp)), mul_one]
    · show g * ω a c = g * ω a d * ω d c
      rw [← hcyc, mul_assoc g, mul_assoc (ω a c),
        hω.mul_symm c d hcd (edge c d hcd (by simp) (by simp)), mul_one]

/-- **The triangles on a lifted edge are those below.** -/
theorem encard_trianglesAt_lift (hω : IsCocycle K ω) (hK : IsClosedComplex K) {a c : π × ι}
    (hne : a ≠ c) (h : ({a, c} : Finset (π × ι)) ∈ liftFaces K ω) :
    (trianglesAt (liftFaces K ω) a c).encard = (trianglesAt K a.2 c.2).encard := by
  obtain ⟨hne2, hc1⟩ := fst_of_mem_liftFaces h (by simp : a ∈ _) (by simp : c ∈ _) hne
  have hinj : Set.InjOn Prod.snd (trianglesAt (liftFaces K ω) a c) := by
    rintro ⟨k, d⟩ ⟨hka, -, hk⟩ ⟨k', d'⟩ ⟨hka', -, hk'⟩ (rfl : d = d')
    have h1 := (fst_of_mem_liftFaces hk (by simp : a ∈ _) (by simp : (k, d) ∈ _) hka.symm).2
    have h2 := (fst_of_mem_liftFaces hk' (by simp : a ∈ _) (by simp : (k', d) ∈ _) hka'.symm).2
    exact Prod.ext (h1.trans h2.symm) rfl
  rw [← hinj.encard_image]
  congr 1
  ext d
  constructor
  · rintro ⟨⟨k, d⟩, ⟨hka, hkc, hk⟩, rfl⟩
    exact ⟨fun e => hka (hk.2.1 (by simp) (by simp) e), fun e => hkc (hk.2.1 (by simp) (by simp) e),
      by simpa using hk.1⟩
  · rintro ⟨hda, hdc, hd⟩
    refine ⟨(a.1 * ω a.2 d, d), ⟨fun e => hda (congrArg Prod.snd e),
      fun e => hdc (congrArg Prod.snd e), ?_⟩, rfl⟩
    have := triangle_mem_liftFaces hω hK hne2 hdc.symm hda.symm hd a.1
    rwa [← hc1] at this

/-- **The lift of a surface complex is one.** -/
theorem isSurfaceComplex_lift {Pos : Type} {b : Pos → ι} {next : Equiv.Perm Pos}
    (hb : IsBoundary K b next) (hω : IsCocycle K ω) (hS : IsSurfaceComplex K b next) :
    IsSurfaceComplex (liftFaces K ω) (fun p : π × Pos => (p.1, b p.2)) (liftNext hb hω) where
  closed := isClosedComplex_liftFaces hS.closed
  boundary y := by
    have hB := isBoundary_lift hb hω
    refine (encard_trianglesAt_lift hω hS.closed (fun e => hB.apply_ne y (hB.injective e).symm)
      (hB.edge_mem y)).trans ?_
    exact hS.boundary y.2
  interior a c hne h hno := by
    obtain ⟨hne2, hc1⟩ := fst_of_mem_liftFaces h (by simp : a ∈ _) (by simp : c ∈ _) hne
    have hbase : ({a.2, c.2} : Finset ι) ∈ K := by simpa using h.1
    refine (encard_trianglesAt_lift hω hS.closed hne h).trans
      (hS.interior _ _ hne2 hbase fun x e => ?_)
    have hs : s(a.2, c.2) = s(b x, b (next x)) :=
      Sym2.ext fun z => by simpa using congrArg (z ∈ ·) e
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine hno (a.1, x) ?_
      show ({a, c} : Finset (π × ι)) = {(a.1, b x), (a.1 * ω (b x) (b (next x)), b (next x))}
      rw [← h1, ← h2, ← hc1]
    · refine hno (c.1, x) ?_
      show ({a, c} : Finset (π × ι)) = {(c.1, b x), (c.1 * ω (b x) (b (next x)), b (next x))}
      rw [← h1, ← h2, (fst_of_mem_liftFaces h (by simp : c ∈ _) (by simp : a ∈ _) hne.symm).2.symm,
        Finset.pair_comm]
  link := by
    rintro ⟨g, a⟩
    let f : linkGraph K a →g linkGraph (liftFaces K ω) (g, a) :=
      { toFun := fun v => ⟨(g * ω a v.1, v.1), fun e => v.2.1 (congrArg Prod.snd e),
          pair_mem_liftFaces hω v.2.1 v.2.2 g⟩
        map_rel' := fun {v w} h => ⟨fun e => h.1 (Subtype.ext (congrArg (fun u => u.1.2) e)),
          triangle_mem_liftFaces hω hS.closed v.2.1 (fun e => h.1 (Subtype.ext e)) w.2.1 h.2 g⟩ }
    refine (hS.link a).map f fun v => ?_
    obtain ⟨hne2, hv1⟩ :=
      fst_of_mem_liftFaces v.2.2 (by simp : (g, a) ∈ _) (by simp : v.1 ∈ _) v.2.1
    exact ⟨⟨v.1.2, hne2, by simpa using v.2.2.1⟩, Subtype.ext (Prod.ext hv1.symm rfl)⟩

end FinePattern
