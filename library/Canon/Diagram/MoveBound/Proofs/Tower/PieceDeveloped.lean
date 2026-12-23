/-
The developed complex of orbits of a coned piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceConed
import Canon.Diagram.MoveBound.Proofs.Tower.PieceCover
import Canon.Diagram.MoveBound.Proofs.Tower.PieceFrame
import Canon.Lemmas.LowDimensionalTopology.Tower.DevelopedCover

/-!
# The developed complex of a coned piece

When the parts of a coned piece cover its frontier, its straight cover develops: the slice of the
cover has a complex of orbits with boundedly many vertices, whose cusps are those of the system.

## Main results

* `LowDimensionalTopology.Tower.IsConedPiece.exists_straightCover`: the cover.
* `LowDimensionalTopology.Tower.IsConedPiece.exists_developed`: its developed slice.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open scoped MatrixGroups

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ}
  {Q : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
  {jQ : C(↥Q, X)} {comp : Fin k → Set (EuclideanSpace ℝ (Fin 3))}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)}
  {vtx : Fin n → EuclideanSpace ℝ (Fin 3)} {a : Fin k → Fin n}
  {bary : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ} {j : (Fin n → ℝ) → X}
  {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ}

open scoped Classical in
/-- **The straight cover of a coned piece** whose parts cover its frontier. -/
theorem IsConedPiece.exists_straightCover
    (hp : IsConedPiece C q₀ R Q T jQ comp K A vtx a bary j σ z)
    (hg : ∀ c, ∃ g ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g c)), dist (g.1 q₀) q₀ ≤ R)
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hQ : Q = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier Q, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier Q ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hcompfr : frontier Q = ⋃ i, comp i) (hclosed : ∀ i, IsClosed (comp i))
    (hdisj : Pairwise fun i i' => Disjoint (comp i) (comp i'))
    (htri : ∀ i, ∃ s ∈ T, 3 ≤ s.card ∧
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ comp i)
    (hint₀ : IsPreconnected (interior Q)) (hne₀ : (interior Q).Nonempty)
    (hemb : Topology.IsEmbedding jQ)
    (hopen : ∀ U : Set Q, IsOpen U → U ⊆ Subtype.val ⁻¹' interior Q → IsOpen (jQ '' U))
    (hcore : ∀ p ∉ cuspRegion S C.g 1, p ∈ jQ '' (Subtype.val ⁻¹' interior Q)) :
    ∃ (t : ℕ) (z' : Fin t → Fin 4 → Fin 4 → ℝ) (Pf : Fin t → Finset (Fin 4)) (g₀ : Fin t → S.Γ),
      t ≤ (n + 4) ^ 4 ∧
      IsStraightCover (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) futureCone z' Pf g₀ ∧
      (∀ b, ∀ i ∉ Pf b, ∃ c, ∃ δ : S.Γ, z' b i = lorentzRep δ.1 (cuspVector (C.g c))) ∧
      (∀ c, ∃ b, ∃ i ∉ Pf b, ∃ δ : S.Γ, z' b i = lorentzRep δ.1 (cuspVector (C.g c))) ∧
      ∀ b, ∀ γ ∈ nearElements (distanceForm S.Γ q₀) (z' b) (Pf b) (g₀ b),
        dist (γ.1 q₀) q₀ ≤ 4 * R := by
  refine hp.lift.exists_straightCover hg hT hint hQ hfr hint₀ hne₀ hp.injOn_vtx hp.faces_iff
    (fun s hs hd hsub => ?_) (fun c => ?_) hp.exists_face jQ (fun x s hs hd w hw he => ?_)
    hemb hopen hcore
  · set H := convexHull ℝ (s.image vtx : Set (EuclideanSpace ℝ (Fin 3)))
    obtain ⟨x, hx⟩ : H.Nonempty :=
      (Finset.coe_nonempty.2 (((hT _ ((hp.faces_iff s hd).1 hs)).1))).convexHull
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcompfr.subset (hsub hx))
    refine ⟨i, (hp.cone_iff s hs hd i).2 fun y hy => by_contra fun hyi => ?_⟩
    have hrest : IsClosed (⋃ i' : {i' // i' ≠ i}, comp i'.1) :=
      isClosed_iUnion_of_finite fun i' => hclosed i'.1
    obtain ⟨w, -, hwi, hwr⟩ := isPreconnected_closed_iff.1
      (convex_convexHull ℝ _).isPreconnected _ _ (hclosed i) hrest
      (fun w hw => by
        obtain ⟨i', hi'⟩ := mem_iUnion.1 (hcompfr.subset (hsub hw))
        by_cases h : i' = i
        · exact Or.inl (h ▸ hi')
        · exact Or.inr (mem_iUnion.2 ⟨⟨i', h⟩, hi'⟩))
      ⟨x, hx, hi⟩ (by
        obtain ⟨i', hi'⟩ := mem_iUnion.1 (hcompfr.subset (hsub hy))
        exact ⟨y, hy, mem_iUnion.2 ⟨⟨i', fun h => hyi (h ▸ hi')⟩, hi'⟩⟩)
    obtain ⟨⟨i', hne'⟩, hw'⟩ := mem_iUnion.1 hwr
    exact disjoint_left.1 (hdisj hne') hw' hwi
  · obtain ⟨s₀, hs₀, h3', hsub₀⟩ := htri c
    obtain ⟨s', hsub', h3⟩ := Finset.exists_subset_card_eq h3'
    have hne' : s'.Nonempty := Finset.card_pos.1 (by rw [h3]; norm_num)
    obtain ⟨s, hs, hd, hu⟩ := hp.exists_face s' ((hT s₀ hs₀).2.2 s' hsub' hne')
    refine ⟨s, hs, hd, (hp.cone_iff s hs hd c).2 (hu ▸ ?_), ?_⟩
    · exact (convexHull_mono (Finset.coe_subset.2 hsub')).trans hsub₀
    rw [← h3, ← hu, Finset.card_image_of_injOn fun v hv w hw e =>
      hp.injOn_vtx (Finset.disjoint_left.1 hd hv) (Finset.disjoint_left.1 hd hw) e]
  · have hwP : w ∈ K.stdRealization ∩ {x | ∀ c ∈ A, x c = 0} :=
      ⟨closedFace_subset_realization K hs hw, fun c hc' =>
        hw.2 c fun h => Finset.disjoint_left.1 hd h hc'⟩
    obtain ⟨y, hy, rfl⟩ := hp.bijOn_bary.surjOn hwP
    rw [hp.sum_bary y hy] at he
    subst he
    exact hp.map_bary x

/-- **The developed slice of a coned piece**: its cusps are those of the system and its complex
of orbits has boundedly many vertices. -/
theorem IsConedPiece.exists_developed (hp : IsConedPiece C q₀ R Q T jQ comp K A vtx a bary j σ z)
    (hor : S.Γ ≤ orientationPreserving)
    (hg : ∀ c, ∃ g ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g c)), dist (g.1 q₀) q₀ ≤ R)
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hQ : Q = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier Q, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier Q ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hcompfr : frontier Q = ⋃ i, comp i) (hclosed : ∀ i, IsClosed (comp i))
    (hdisj : Pairwise fun i i' => Disjoint (comp i) (comp i'))
    (htri : ∀ i, ∃ s ∈ T, 3 ≤ s.card ∧
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ comp i)
    (hint₀ : IsPreconnected (interior Q)) (hne₀ : (interior Q).Nonempty)
    (hemb : Topology.IsEmbedding jQ)
    (hopen : ∀ U : Set Q, IsOpen U → U ⊆ Subtype.val ⁻¹' interior Q → IsOpen (jQ '' U))
    (hcore : ∀ p ∉ cuspRegion S C.g 1, p ∈ jQ '' (Subtype.val ⁻¹' interior Q))
    {N : ℕ} (Fn : Finset S.Γ) (hFn : Fn.card ≤ N)
    (hcount : ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ 4 * R → γ ∈ Fn) :
    ∃ (Cl : Set (Fin 4 → ℝ)) (q : Set S.Γ → Fin 4 → ℝ),
      IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone Cl q ∧
      Cl.Nonempty ∧ (∀ i, (timeForm (cuspVector (C.g i)))⁻¹ • cuspVector (C.g i) ∈ Cl) ∧
      (∀ x ∈ Cl, x ∉ futureCone →
        ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (C.g i))) ∧
      Finite (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl)) ∧
      Nat.card (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl)) ≤
        2 ^ ((n + 4) ^ 4 * 2 ^ N * (N + 4)) := by
  obtain ⟨t, z', Pf, g₀, ht, hcov, hcusp, hall, hnear⟩ :=
    hp.exists_straightCover hg hT hint hQ hfr hcompfr hclosed hdisj htri hint₀ hne₀ hemb hopen
      hcore
  have ho1 : (1 : S.Γ) ∈ labels (distanceForm S.Γ q₀) (toHyperboloid q₀) := fun d => by
    rw [distanceForm_toHyperboloid, distanceForm_toHyperboloid,
      show ((1 : S.Γ).1 q₀) = q₀ from rfl, dist_self, Real.cosh_zero]
    exact Real.one_le_cosh _
  have hS := isLabelSpace_lorentz S q₀
  have htf := not_isOfFinOrder_of_ne_one S hor
  have ho := toHyperboloid_mem_futureCone q₀
  obtain ⟨q, hq⟩ := hcov.exists_isDeveloped hS htf ho ho1
  obtain ⟨hfin, hcard⟩ := hcov.card_chainOrbit_le hS htf ho ho1 (fun _ => Fn) (fun _ => hFn)
    fun b γ hγ => hcount γ (hnear b γ hγ)
  refine ⟨_, q, hq, ⟨_, hq.mem_of_future _ (sliceHomeomorph q₀).2.1 (sliceHomeomorph q₀).2.2⟩,
    fun i => ?_, fun x hx hxf => ?_, hfin, hcard.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  · obtain ⟨b, l, hl, δ, hδ⟩ := hall i
    exact smul_cuspVector_mem_developedSlice hl one_pos (hδ.trans (one_smul ℝ _).symm)
  · refine exists_eq_smul_cuspVector (fun b l hl => ?_) hx hxf
    obtain ⟨c, δ, hδ⟩ := hcusp b l hl
    exact ⟨c, δ, 1, hδ.trans (one_smul ℝ _).symm⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)

end LowDimensionalTopology.Tower

end
