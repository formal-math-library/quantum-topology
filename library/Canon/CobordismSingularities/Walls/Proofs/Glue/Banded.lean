import Canon.Lemmas.CobordismSingularities.Test.Double
import Canon.CobordismSingularities.Walls.Proofs.Defs
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Bordisms with a domain wall that are products near the wall

A bordism with free boundary with an exact collar is the positive part of a bordism with a domain
wall whose points near the hyperplane are those over its wall; the reflection keeps this property.

## Main definitions

* `CobordismSingularities.Walls.IsBanded I G`: the points near the hyperplane are those over the
  points on it.

## Main results

* `CobordismSingularities.Walls.exists_banded_plus_eq`: the extension across the free boundary.
* `CobordismSingularities.Walls.reflTriple_mem_iff_of_wall`: halves with exact collars and equal
  walls agree, reflected, on the hyperplane.
-/

open Bundle Function HigherBord CobordismProgram
open CobordismProgram.Fold (FrGraph frameCoord)

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The points of the graph within some positive continuous width of the hyperplane are those over
its points on the hyperplane. -/
def IsBanded (I : ∀ i : Fin d, IntSimplex (k i) l) (G : Set (FrGraph n d l)) : Prop :=
  ∃ ε : (Fin d → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
    (∀ q ∈ boxFamily I, 0 < ε q) ∧
      ∀ y : TotalInf d l, y.2 ∈ boxFamily I → |y.1 0| < ε y.2 →
        (y ∈ GraphInf.support _ _ G ↔ (update y.1 0 0, y.2) ∈ GraphInf.support _ _ G)

/-- A point is below a reflected graph exactly when its reflection is below the graph. -/
theorem mem_support_image_reflTriple {G : Set (FrGraph n d l)} {y : TotalInf d l} :
    y ∈ GraphInf.support _ _ (reflTriple '' G) ↔
      (reflSeq y.1, y.2) ∈ GraphInf.support _ _ G := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, Prod.ext (reflSeq_reflSeq _).symm rfl⟩
  · rintro ⟨z, hz, hy⟩
    exact ⟨_, ⟨z, hz, rfl⟩, Prod.ext ((congrArg reflSeq (congrArg Prod.fst hy)).trans
      (reflSeq_reflSeq _)) (congrArg Prod.snd hy :)⟩

/-- The reflection keeps the points near the hyperplane over its points. -/
theorem IsBanded.image_reflTriple {I : ∀ i : Fin d, IntSimplex (k i) l} {G : Set (FrGraph n d l)}
    (h : IsBanded I G) : IsBanded I (reflTriple '' G) := by
  obtain ⟨ε, hε, hpos, hG⟩ := h
  refine ⟨ε, hε, hpos, fun y hy hlt => ?_⟩
  rw [mem_support_image_reflTriple, mem_support_image_reflTriple,
    hG (reflSeq y.1, y.2) hy (show |reflSeq y.1 0| < ε y.2 by rwa [reflSeq_zero, abs_neg])]
  have h1 : update (reflSeq y.1) 0 0 = reflSeq (update y.1 0 0) := funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [reflSeq_of_ne hi, hi]
  exact iff_of_eq (congrArg (fun v => (v, y.2) ∈ _) h1)

/-- A family whose points are those whose absolute point is in an exactly collared half is the
family over its points on the hyperplane near it. -/
theorem isBanded_of_double {σ : PBordSimplex (r + 1) (n + 1) d k l}
    {F : halfBundle σ.M → EuclideanSpace ℝ (Fin (n + 1))} (hlin : IsLinearHalf F)
    (hc : IsCollared σ.I (halfGraph F))
    {τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l}
    (hτ : τ.M = absPoint ⁻¹' σ.M) : IsBanded σ.I τ.graphInf := by
  obtain ⟨ε, hεc, hpos, hε⟩ := hc
  have hmem : ∀ x : Total (r + 1) d l, x.2 ∈ boxFamily σ.I → |x.1 0| < ε x.2 →
      (x ∈ τ.M ↔ (update x.1 0 0, x.2) ∈ τ.M) := fun x hb hx => by
    have h0 : absPoint (update x.1 0 0, x.2) = ((update x.1 0 0, x.2) : Total (r + 1) d l) :=
      absPoint_of_nonneg (by simp)
    rw [hτ, Set.mem_preimage, Set.mem_preimage, h0, mem_iff_flat hε hlin
      (show (absPoint x).2 ∈ _ from hb) (absPoint_fst_zero x ▸ abs_nonneg _)
      (absPoint_fst_zero x ▸ hx)]
    simp [absPoint, update_idem]
  refine ⟨ε, hεc, hpos, fun y hb hy => ?_⟩
  simp only [GraphInf.support, StrSimplex.image_graphInf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h0 : x.toInf.1 0 = x.1 0 := by simp [Total.toInf, extendZero]
    exact ⟨_, (hmem x hb (h0 ▸ hy)).1 hx,
      Prod.ext (CobordismProgram.Fold.extendZero_update x.1 0) rfl⟩
  · rintro ⟨x, hx, hxy⟩
    have h1 : x.2 = y.2 := (congrArg Prod.snd hxy :)
    have h2 : extendZero (r + 1) x.1 = update y.1 0 0 := (congrArg Prod.fst hxy :)
    have h3 : update x.1 0 0 = x.1 := by
      have : x.1 0 = 0 := by
        have := congrFun h2 0
        simpa [extendZero] using this
      exact update_eq_self_iff.2 this.symm
    refine ⟨(update x.1 0 (y.1 0), x.2), (hmem _ (h1.symm ▸ hb) ?_).2 ?_, Prod.ext ?_ h1⟩
    · simpa [h1] using hy
    · simpa [update_idem, h3] using hx
    · show extendZero (r + 1) (update x.1 0 (y.1 0)) = y.1
      rw [CobordismProgram.Fold.extendZero_update, h2, update_idem, update_eq_self]

/-- **Extending across the free boundary.** A tuple with free boundary with exact collars is the
positive part of a tuple with a domain wall whose points near the hyperplane are those over its
points on it. -/
theorem exists_banded_plus_eq (p : StableFrBdryTuple n d m k l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) :
    ∃ w : StableWallTuple n d m k l, w.plus = p ∧ ∀ β, IsBanded w.1.1.1 (w.1.1.2 β) := by
  obtain ⟨q, hI, -, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ₀ hσI hσG using hσ
  choose σ hσI' hσG' using fun β => StrSimplex.exists_graphInf_eq (Nat.le_succ r) (σ₀ β)
  have hI₀ : ∀ β, (σ β).I = p.1.1.1 := fun β => (hσI' β).trans ((hσI β).trans hI)
  have hhalf : ∀ β, halfGraph (halfFraming (σ β)) = p.1.1.2 β := fun β => by
    rw [(halfGraph_halfFraming (σ β)).2.2, hσG' β, hσG β, hG]
  have hc' : ∀ β, IsCollared (σ β).toPBordSimplex.I (halfGraph (halfFraming (σ β))) := fun β => by
    rw [hhalf, hI₀]; exact hc β
  choose δ F hδI hδM hδsym hF hFlin hFG using fun β => exists_double
    (halfGraph_halfFraming (σ β)).2.1 (halfGraph_halfFraming (σ β)).1 (hc' β)
  choose τ hτδ hτG htr hin using fun β => exists_strSimplex_reflect (δ β) (hδsym β) (F β) (hF β)
    (hFlin β) (wall_of_isCollared (hFlin β) (show IsCollared (δ β).I (halfGraph (F β)) by
      rw [hFG, hδI]; exact hc' β))
  have hτM : ∀ β, (τ β).M = absPoint ⁻¹' (σ β).M := fun β =>
    (congrArg PBordSimplex.M (hτδ β)).trans (hδM β)
  have hτI : ∀ β, (τ β).I = p.1.1.1 := fun β =>
    (congrArg PBordSimplex.I (hτδ β)).trans ((hδI β).trans (hI₀ β))
  have hM : Pairwise (Function.onFun Disjoint fun β =>
      GraphInf.support _ _ ((τ β).graphInf)) := fun β β' hne => by
    have h := hdisj hne
    simp only [Function.onFun, GraphInf.support, ← hσG, ← hσG', StrSimplex.image_graphInf,
      Set.disjoint_image_iff Total.toInf_injective] at h ⊢
    rw [hτM, hτM]
    exact h.preimage _
  have htr' : ∀ β, GraphInf.IsTransverse p.1.1.1 (τ β).graphInf := fun β => by
    have h := htr β
    rwa [hδI β, hI₀ β] at h
  refine ⟨⟨⟨(p.1.1.1, fun β => (τ β).graphInf), ⟨r + 1, fun β => ⟨τ β, hτI β, rfl⟩⟩, hM⟩,
    fun β => ⟨htr' β, hin β⟩⟩, ?_, fun β => ?_⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    show (τ β).graphInf ∩ _ = _
    rw [hτG, hFG, hhalf]
  · show IsBanded p.1.1.1 (τ β).graphInf
    rw [← hI₀ β]
    exact isBanded_of_double (halfGraph_halfFraming (σ β)).2.1 (hc' β) (hτM β)

/-- Two halves with exact collars and the same wall agree on the hyperplane, the second one
reflected. -/
theorem reflTriple_mem_iff_of_wall {I : ∀ i : Fin d, IntSimplex (k i) l}
    {G H : Set (FrGraph n d l)} (hG : IsCollared I G) (hH : IsCollared I H)
    (hw : ∀ z : FrGraph n d l, z.1.1.1 0 = 0 → z.1.2.1 0 = 0 → (z ∈ G ↔ z ∈ H))
    (hGI : G ⊆ {z | z.1.1.2 ∈ boxFamily I}) (hHI : H ⊆ {z | z.1.1.2 ∈ boxFamily I})
    {z : FrGraph n d l} (h0 : z.1.1.1 0 = 0) : z ∈ G ↔ reflTriple z ∈ H := by
  by_cases hb : z.1.1.2 ∈ boxFamily I
  swap
  · exact iff_of_false (fun h => hb (hGI h)) fun h => hb (@hHI (reflTriple z) h)
  obtain ⟨εG, -, hposG, hG⟩ := hG
  obtain ⟨εH, -, hposH, hH⟩ := hH
  have h0' : (reflTriple z).1.1.1 0 = 0 := by simp [reflTriple, h0]
  have hlast : frameCoord (reflTriple z) (Fin.last n) = -frameCoord z (Fin.last n) :=
    lastCoord_reflTriple z
  have hwall : wallTriple (reflTriple z) = wallTriple z := by
    have hs : ∀ v : ℕ → ℝ, update (reflSeq v) 0 0 = update v 0 0 := fun v => funext fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · simp [reflSeq_of_ne hi, hi]
    refine Prod.ext (Prod.ext (Prod.ext (hs _) rfl) (Prod.ext (hs _) rfl))
      (TotalSpace.ext rfl (heq_of_eq ?_))
    show frameCoord (reflTriple z) - _ = frameCoord z - _
    rw [hlast]
    show negLast n (frameCoord z) - _ = _
    rw [negLast_apply]
    simp only [PiLp.single_neg, two_mul, add_smul]
    ext i
    simp
    ring
  rw [hG z hb (h0 ▸ hposG _ hb), hH (reflTriple z) hb
    (h0'.symm ▸ hposH _ hb), hwall, hlast, h0', h0,
    hw (wallTriple z) (by simp [wallTriple]) (by simp [wallTriple]),
    show (reflTriple z).1.2.1 0 = -(z.1.2.1 0) from rfl, neg_inj]

end CobordismSingularities.Walls
