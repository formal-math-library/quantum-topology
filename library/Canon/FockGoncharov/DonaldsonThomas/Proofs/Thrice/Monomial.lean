import Canon.FockGoncharov.DonaldsonThomas.Proofs.MonomialAction
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Thrice.WeylImage
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.BoundaryCorners

/-!
# The group on the sphere with three punctures

The exchange matrix of a triangulation without self-folded triangles is zero for `m = 2`, so every
run is an invertible monomial map, and so is every element of `Γ_S × W ^ n × Out(PGL_2)` whose
mapping class and involution are runs.

* `GarsideBaxter.DonaldsonThomas.Thrice.mTriangulationExchange_eq_zero`: the exchange matrix.
* `GarsideBaxter.DonaldsonThomas.Thrice.isTrackedRun_weyl_revPerm`: all three transpositions.
* `GarsideBaxter.DonaldsonThomas.Thrice.exists_monomial_groupImage`: the elements of the group.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*} [Fintype F]
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

namespace Thrice

/-- The vertex of a triangle in the middle of the side `k`. -/
def midVertex (k : Fin 3) : TriangleVertex 2 :=
  weightVertex (sideWeight 2 k 1) (by revert k; decide) (by revert k; decide)

/-- The middle vertices are all vertices. -/
theorem bijective_midVertex : Function.Bijective midVertex := by
  refine ⟨fun a b h => ?_, fun p => ?_⟩
  · have key : ∀ a b : Fin 3, sideWeight 2 a 1 = sideWeight 2 b 1 → a = b := by decide
    exact key a b (by simpa [midVertex] using congrArg faceWeight h)
  · have := p.valid
    have hp : ∀ i, faceWeight p i < 2 := faceWeight_lt p
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, faceWeight p (k + 2) = 0 := by
      by_contra! h
      have := h 0; have := h 1; have := h 2
      simp [faceWeight] at *
      omega
    refine ⟨k, eq_of_mem_side (k := k) (by simp [midVertex, sideWeight_add_two]) hk ?_⟩
    have := sum_faceWeight p k
    have := hp k; have := hp (k + 1)
    simp only [midVertex, faceWeight_weightVertex, sideWeight_self]
    omega

/-- A reflection of a triangle reverses its arrows. -/
theorem triangleExchange_midVertex : ∀ c a b : Fin 3,
    triangleExchange (midVertex a).toSmallVertex (midVertex b).toSmallVertex +
      triangleExchange (midVertex (c - a)).toSmallVertex (midVertex (c - b)).toSmallVertex = 0 := by
  decide

omit [Fintype F] in
/-- The middle of a side of the second face is an inner vertex. -/
theorem mk_midVertex {f g : F} {c : Fin 3} (hfg : f ≠ g) (hall : ∀ u, u = f ∨ u = g)
    (hmate : ∀ k, T.IsMate (f, k) (g, c - k)) (k : Fin 3) :
    Quot.mk (VertexGlued T.side 2) (g, midVertex (c - k)) =
      (sideIndexEquiv hfg hall hmate k).1 :=
  (Quot.sound ⟨k, c - k, (hmate k).1, (hmate k).2, by simp [midVertex, sideWeight],
    by simp [midVertex, sideWeight], by simp [midVertex, sideWeight],
    by simp [midVertex, sideWeight]⟩ :
      Quot.mk (VertexGlued T.side 2) (f, midVertex k) = _).symm

variable [CompactSpace M] [T2Space M]

/-- **The exchange matrix is zero.** -/
theorem mTriangulationExchange_eq_zero (hM : IsOfType M 0 0 0) (hP : P.card = 3)
    (hT : ∀ f, Function.Injective (T.side f)) : mTriangulationExchange T 2 = 0 := by
  classical
  have : ChartedSpace (EuclideanHalfSpace 2) M := (nonempty_chartedSpace_of_isOfType hM).some
  obtain ⟨f, g, c, hfg, hall, hmate, -⟩ :=
    exists_mirror hM hP T hT (dense_compl_of_finite P.finite_toSet)
  set e := sideIndexEquiv hfg hall hmate
  have hf : ∀ k, Quot.mk (VertexGlued T.side 2) (f, midVertex k) = (e k).1 := fun k => rfl
  have hg := mk_midVertex hfg hall hmate
  ext u w
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective w
  have hcol : ∀ (u : F) (v : Fin 3 ≃ TriangleVertex 2),
      (∀ k, Quot.mk (VertexGlued T.side 2) (u, v k) = (e k).1) →
      (∑ p, ∑ r, if Quot.mk (VertexGlued T.side 2) (u, p) = (e a).1 ∧
          Quot.mk (VertexGlued T.side 2) (u, r) = (e b).1 then
          triangleExchange p.toSmallVertex r.toSmallVertex else 0) =
        triangleExchange (v a).toSmallVertex (v b).toSmallVertex := fun u v hv => by
    rw [← v.sum_comp, Finset.sum_eq_single a (fun j _ hj => Finset.sum_eq_zero fun r _ => if_neg
      fun h => hj (e.injective (Subtype.ext ((hv j).symm.trans h.1)))) (by simp),
      ← v.sum_comp, Finset.sum_eq_single b (fun j _ hj => if_neg
        fun h => hj (e.injective (Subtype.ext ((hv j).symm.trans h.2)))) (by simp),
      if_pos ⟨hv a, hv b⟩]
  have huniv : (Finset.univ : Finset F) = {f, g} := Finset.ext fun u => by simpa using hall u
  let v := Equiv.ofBijective midVertex bijective_midVertex
  rw [mTriangulationExchange_apply, huniv, Finset.sum_pair hfg, hcol f v hf,
    hcol g ((Equiv.subLeft c).trans v) hg]
  exact triangleExchange_midVertex c a b

/-- **The transposition at all three punctures is a run**: the mutations at the three vertices. -/
theorem isTrackedRun_weyl_revPerm (hM : IsOfType M 0 0 0) (hP : P.card = 3)
    (hT : ∀ f, Function.Injective (T.side f)) :
    IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ 2 P) =>
      IsWeylImage (fun _ => Fin.revPerm) L L' := by
  classical
  have : ChartedSpace (EuclideanHalfSpace 2) M := (nonempty_chartedSpace_of_isOfType hM).some
  have hε := mTriangulationExchange_eq_zero hM hP hT
  obtain ⟨f, g, c, hfg, hall, hmate, -⟩ :=
    exists_mirror hM hP T hT (dense_compl_of_finite P.finite_toSet)
  set e := sideIndexEquiv hfg hall hmate
  have h0 : ∀ k, matrixMutation id (0 : Matrix (InnerVertex T.side 2) (InnerVertex T.side 2) ℤ) k
      = 0 := fun k => Matrix.ext fun a b => by simp [matrixMutation]
  have hseed : IsSeedRunWith T.side T.side 2 (IsBoundaryTracked T T id) [e 0, e 1, e 2]
      (Equiv.refl _) := by
    have hval := surjective_innerVertex_val_of_boundary_eq_empty (T := T) (m := 2)
      (hM.topManifold_boundary_eq_empty_iff.2 rfl)
    have hV : vertexExchange T.side 2 = 0 := Matrix.ext fun a b => by
      obtain ⟨v, rfl⟩ := hval a
      obtain ⟨w, rfl⟩ := hval b
      exact ((congrFun (congrFun (mTriangulationExchange_eq_submatrix T) v) w).symm.trans
        (congrFun (congrFun hε v) w))
    refine ⟨Equiv.refl _, isBoundaryTracked_refl, fun _ => rfl, fun a b _ => ?_⟩
    simp [hV, matrixMutation]
  refine ⟨[e 0, e 1, e 2], Equiv.refl _, hseed,
    (holdsGenerically_imageAt hfg hall hmate hM fun _ => Fin.revPerm).mono
      fun K _ _ x _ hx L hL => ?_⟩
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  have hexp : ∀ k j, reflectionExponent (fun _ => true) k j = if j = k then -1 else 0 := by decide
  convert hx L hL using 5 with _ _ i
  obtain ⟨k, rfl⟩ := e.surjective i
  rw [hε, ← e.prod_comp]
  simp only [hrev, ne_eq, not_false_eq_true, decide_true, hexp, Equiv.symm_apply_apply, e]
  fin_cases k <;> simp [xMutationRun, xMutationValue, h0]

/-- **Every element of the group is generically an invertible monomial map** once the mapping
class and the involution are runs. -/
theorem exists_monomial_groupImage (hM : IsOfType M 0 0 0) (hP : P.card = 3)
    (hT : ∀ f, Function.Injective (T.side f)) {h : M ≃ₜ M} {hh : ∀ p, h p ∈ P ↔ p ∈ P}
    (hpush : IsSystemRun T T (SystemRel.pushforward 2 h hh))
    (hdual : IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ 2 P) => IsDualSystem L L')
    (w : P → Equiv.Perm (Fin 2)) (dual : Bool) :
    ∃ A B : Matrix (InnerVertex T.side 2) (InnerVertex T.side 2) ℤ, A * B = 1 ∧
      HoldsGenerically fun K _ _ x =>
        ImageAt T T (groupImage h hh w dual) K x fun i => ∏ j, x j ^ A i j :=
  let ⟨W, hW, hw⟩ := exists_monomial_imageAt hM hP hT w
  isMonomialRel_groupImage (mTriangulationExchange_eq_zero hM hP hT) hpush ⟨W, W, hW, hw⟩ hdual

end Thrice

end GarsideBaxter.DonaldsonThomas
