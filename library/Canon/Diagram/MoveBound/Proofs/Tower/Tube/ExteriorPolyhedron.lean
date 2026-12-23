/-
Exteriors of tubes are polyhedra of bounded size.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Exterior
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.LowDimensionalTopology.Tower.Subdivision

/-!
# Exteriors of tubes as polyhedra

Fifteen affine functions for each cell of each prism decide by their signs which points lie in the
open tube.  So the exterior of a tube over a fixed set that is decided by finitely many signs is,
when closed and bounded, a union of boundedly many simplices.

## Main results

* `LowDimensionalTopology.Tower.isPolyhedronWith_of_isSignClosed`.
* `LowDimensionalTopology.Tower.Tube.exists_signs_openTube`.
* `LowDimensionalTopology.Tower.Tube.isPolyhedronWith_tubeExterior`.
-/

open Set Bornology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A closed set decided by the signs of affine functions holds the faces of its cells. -/
theorem isSignClosed_of_isClosed {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ι → E →ᵃ[ℝ] ℝ} {X : Set E} (hX : IsClosed X)
    (h : ∀ x y, signsAt φ x = signsAt φ y → x ∈ X → y ∈ X) : IsSignClosed φ X := by
  intro x hx y hy
  have hc : Continuous fun u : ℝ => AffineMap.lineMap x y u := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hsub : Ico (0 : ℝ) 1 ⊆ (fun u : ℝ => AffineMap.lineMap x y u) ⁻¹' X := fun u hu =>
    h x _ (signsAt_lineMap hy hu.1 hu.2).symm hx
  have h1 := (hX.preimage hc).closure_subset_iff.2 hsub
    (show (1 : ℝ) ∈ closure (Ico 0 1) by rw [closure_Ico zero_ne_one]; simp)
  simpa using h1

/-- **A bounded union of cells is a polyhedron** of size polynomial in the number of functions. -/
theorem isPolyhedronWith_of_isSignClosed {J : Type*} [Fintype J]
    {φ : J → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsSignClosed φ X) (hb : IsBounded X) :
    IsPolyhedronWith (((2 * Fintype.card J + 1) ^ 3 + 1) ^ 4) X := by
  classical
  obtain ⟨T, hcard, hT, -, hsub⟩ := exists_sign_triangulation hX hb
  simp only [finrank_euclideanSpace_fin] at hcard
  have hrange : ∀ s : T, ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
      range p = (s.1 : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro ⟨s, hs⟩
    obtain ⟨⟨a, ha⟩, hind, -⟩ := hT s hs
    have h4 : s.card ≤ 4 := by
      have := hind.card_le_finrank_succ
      rw [Fintype.card_coe] at this
      exact this.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans (by simp)) 1)
    let e : Fin s.card → EuclideanSpace ℝ (Fin 3) := fun i => (s.equivFin.symm i : s)
    refine ⟨fun i => if h : (i : ℕ) < s.card then e ⟨i, h⟩ else a, ?_⟩
    ext x
    simp only [mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with h
      · exact (s.equivFin.symm ⟨i, h⟩).2
      · exact ha
    · intro hx
      refine ⟨⟨s.equivFin ⟨x, hx⟩, lt_of_lt_of_le (s.equivFin ⟨x, hx⟩).2 h4⟩, ?_⟩
      simp [e]
  choose p hp using hrange
  refine ⟨T.card, hcard, fun i => p (T.equivFin.symm i), Subset.antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨s, hs, -, hxs⟩ := (hsub X subset_rfl hX).2 x hx
    refine mem_iUnion.2 ⟨T.equivFin ⟨s, hs⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, hp]
    exact hxs
  · refine iUnion_subset fun i => ?_
    rw [hp]
    exact (hsub X subset_rfl hX).1 _ (T.equivFin.symm i).2 (hT _ (T.equivFin.symm i).2).2.2.2.1

namespace Tube

variable {ι : Type*} {next : ι → ι} {v : ι → EuclideanSpace ℝ (Fin 3)}
  {o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The twelve functions whose signs decide the cells of a prism and the weight that is left. -/
def cellFun : Fin 12 → (ℝ × (Fin 3 → ℝ)) →ᵃ[ℝ] ℝ :=
  ![(LinearMap.fst ℝ ℝ (Fin 3 → ℝ)).toAffineMap,
    AffineMap.const ℝ _ 1 - (LinearMap.fst ℝ ℝ (Fin 3 → ℝ)).toAffineMap,
    (weightCoord 0).toAffineMap, (weightCoord 1).toAffineMap, (weightCoord 2).toAffineMap,
    AffineMap.const ℝ _ 1 - (weightCoord 0 + weightCoord 1 + weightCoord 2).toAffineMap,
    (restCoord 0).toAffineMap, (restCoord 1).toAffineMap, (restCoord 2).toAffineMap,
    (weightCoord 0 - restCoord 0).toAffineMap, (weightCoord 1 - restCoord 1).toAffineMap,
    (weightCoord 2 - restCoord 2).toAffineMap]

/-- The signs of these functions decide the cell and whether weight is left. -/
theorem mem_prismCell_of_signsAt {p q : ℝ × (Fin 3 → ℝ)}
    (h : signsAt cellFun p = signsAt cellFun q) {z : Fin 3} {κ : Fin 3 → Fin 3}
    (hp : p ∈ prismCell z κ) (hsum : p.2 0 + p.2 1 + p.2 2 < 1) :
    q ∈ prismCell z κ ∧ q.2 0 + q.2 1 + q.2 2 < 1 := by
  have hs : ∀ j, (0 ≤ cellFun j p → 0 ≤ cellFun j q) ∧ (cellFun j p ≤ 0 → cellFun j q ≤ 0) ∧
      (0 < cellFun j p → 0 < cellFun j q) := fun j => by
    have hj : SignType.sign (cellFun j p) = SignType.sign (cellFun j q) := congrFun h j
    rcases lt_trichotomy (cellFun j p) 0 with e | e | e
    · rw [sign_neg e, eq_comm, sign_eq_neg_one_iff] at hj
      exact ⟨fun h => absurd h (not_le.2 e), fun _ => hj.le, fun h => absurd h (not_lt.2 e.le)⟩
    · rw [e, sign_zero, eq_comm, sign_eq_zero_iff] at hj
      rw [e, hj]
      exact ⟨id, id, id⟩
    · rw [sign_pos e, eq_comm, sign_eq_one_iff] at hj
      exact ⟨fun _ => hj.le, fun h => absurd h (not_le.2 e), fun _ => hj⟩
  obtain ⟨⟨⟨h0, h1⟩, hw, -, hz⟩, hκ⟩ := hp
  have c0 := hs 0
  have c1 := hs 1
  have c2 := hs 2
  have c3 := hs 3
  have c4 := hs 4
  have c5 := hs 5
  have c6 := hs 6
  have c7 := hs 7
  have c8 := hs 8
  have c9 := hs 9
  have c10 := hs 10
  have c11 := hs 11
  simp [cellFun, weightCoord] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  have hq : q.2 0 + q.2 1 + q.2 2 < 1 := c5.2.2 hsum
  refine ⟨⟨⟨⟨c0.1 h0, c1.1 h1⟩, fun a => ?_, hq.le, ?_⟩, fun a => ?_⟩, hq⟩
  · fin_cases a
    · exact c2.1 (hw 0)
    · exact c3.1 (hw 1)
    · exact c4.1 (hw 2)
  · fin_cases z <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hz ⊢
    · exact le_antisymm (c2.2.1 hz.le) (c2.1 hz.ge)
    · exact le_antisymm (c3.2.1 hz.le) (c3.1 hz.ge)
    · exact le_antisymm (c4.2.1 hz.le) (c4.1 hz.ge)
  · have ha := hκ a
    generalize κ a = b at ha ⊢
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val] at ha ⊢
    · exact c6.2.1 ha
    · exact ⟨c6.1 ha.1, c9.1 ha.2⟩
    · exact c9.2.1 ha
    · exact c7.2.1 ha
    · exact ⟨c7.1 ha.1, c10.1 ha.2⟩
    · exact c10.2.1 ha
    · exact c8.2.1 ha
    · exact ⟨c8.1 ha.1, c11.1 ha.2⟩
    · exact c11.2.1 ha

/-- **Signs decide the open tube.** -/
theorem exists_signs_openTube (hinj : ∀ a, InjOn (tubePoint next v o ε a) PrismParam) :
    ∃ φ : (ι × Fin 3 × (Fin 3 → Fin 3)) × Fin 15 → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ,
      ∀ x y, signsAt φ x = signsAt φ y → x ∈ openTube next v o ε → y ∈ openTube next v o ε := by
  have h : ∀ c : ι × Fin 3 × (Fin 3 → Fin 3),
      ∃ (A : (ℝ × (Fin 3 → ℝ)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
        (B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ × (Fin 3 → ℝ)),
        EqOn (tubePoint next v o ε c.1) A (prismCell c.2.1 c.2.2) ∧
          ∀ p ∈ prismCell c.2.1 c.2.2, B (A p) = p := fun c => by
    obtain ⟨A, hA⟩ : ∃ A : (ℝ × (Fin 3 → ℝ)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (tubePoint next v o ε c.1) A (prismCell c.2.1 c.2.2) :=
      exists_affine_prismPoint _ _ _ _ c.2.1 c.2.2
    obtain ⟨B, hB⟩ := exists_affine_leftInverse A (convex_prismCell c.2.1 c.2.2)
      (((hinj c.1).mono (prismCell_subset _ _)).congr hA)
    exact ⟨A, B, hA, hB⟩
  choose A B hA hB using h
  refine ⟨fun cj => Fin.append (fun j => (cellFun j).comp (B cj.1))
    (fun i : Fin 3 => ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap.comp
      ((A cj.1).comp (B cj.1) - AffineMap.id ℝ _))) cj.2, ?_⟩
  intro x y hxy hx
  obtain ⟨a, p, ⟨hp, hsum⟩, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨z, κ, hzκ⟩ := exists_prismCell hp
  set c : ι × Fin 3 × (Fin 3 → Fin 3) := (a, z, κ)
  have hxp : B c (tubePoint next v o ε a p) = p := by
    rw [show tubePoint next v o ε a p = A c p from hA c hzκ]
    exact hB c p hzκ
  have hy : A c (B c y) = y := by
    refine PiLp.ext fun i => ?_
    have h := congrFun hxy (c, Fin.natAdd 12 i)
    simp only [signsAt, Fin.append_right] at h
    rw [show tubePoint next v o ε a p = A c p from hA c hzκ] at hxp h
    simp [hxp] at h
    linarith [sign_eq_zero_iff.1 h.symm]
  have hcell := mem_prismCell_of_signsAt (p := p) (q := B c y) (funext fun j => by
    have h := congrFun hxy (c, Fin.castAdd 3 j)
    simp only [signsAt, Fin.append_left, AffineMap.comp_apply, hxp] at h
    exact h) hzκ hsum
  refine mem_iUnion.2 ⟨a, B c y, ⟨prismCell_subset _ _ hcell.1, hcell.2⟩, ?_⟩
  rw [show tubePoint next v o ε a (B c y) = A c (B c y) from hA c hcell.1, hy]

/-- **The exterior is a polyhedron of bounded size.** -/
theorem isPolyhedronWith_tubeExterior [Fintype ι]
    (hinj : ∀ a, InjOn (tubePoint next v o ε a) PrismParam)
    (hM : IsClosed (tubeExterior F next v o ε)) (hb : IsBounded Fᶜ) {J : Type*} [Fintype J]
    (ψ : J → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ)
    (hψ : ∀ x y, signsAt ψ x = signsAt ψ y → x ∈ F → y ∈ F) :
    IsPolyhedronWith (((2 * (1215 * Fintype.card ι + Fintype.card J) + 1) ^ 3 + 1) ^ 4)
      (tubeExterior F next v o ε) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_signs_openTube hinj
  have hclosed : IsSignClosed (Sum.elim φ ψ) (tubeExterior F next v o ε) := by
    refine isSignClosed_of_isClosed hM fun x y hxy hx hy => hx ?_
    exact hy.imp (hφ y x (funext fun i => (congrFun hxy (.inl i)).symm))
      (hψ y x (funext fun i => (congrFun hxy (.inr i)).symm))
  have hbd : IsBounded (tubeExterior F next v o ε) :=
    hb.subset fun x hx hF => hx (.inr hF)
  convert isPolyhedronWith_of_isSignClosed hclosed hbd using 5
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

end Tube

end LowDimensionalTopology.Tower
