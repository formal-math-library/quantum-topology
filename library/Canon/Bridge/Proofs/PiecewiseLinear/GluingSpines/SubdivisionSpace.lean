/-
The glued space of the barycentric subdivision of a gluing.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Subdivision
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricCoordinates

/-!
# Barycentric subdivision keeps the glued space

The point of a flag with weights at the centres goes to the point of the old tetrahedron with the
sorted coordinates of these weights, listed in the order of the flag.  This respects the gluings
and so does the inverse, which may take any decreasing order of the coordinates.

## Main results

* `TetrahedralGluing.exists_homeomorph_subdivision`: the homeomorphism, on the first vertex of
  each flag the vertex that begins it.
-/

open Equiv Topology
open Canon.BarycentricChamber

noncomputable section

namespace TetrahedralGluing

variable {σ : Type} (G : TetrahedralGluing σ)

/-- Equal neighbouring sorted coordinates mean weight zero at the centre between them. -/
theorem toCentred_eq_zero_of_eq {z : Fin 4 → ℝ} :
    ∀ {j : Fin 4}, j ≠ 3 → z j = z (j + 1) → toCentred z j = 0 := by
  intro j hj h
  fin_cases j <;> simp at hj h ⊢ <;> simp [toCentred, h]

/-- Weight zero at a centre means equal neighbouring sorted coordinates. -/
theorem ofCentred_eq_of_eq_zero {x : Fin 4 → ℝ} :
    ∀ {j : Fin 4}, j ≠ 3 → x j = 0 → ofCentred x j = ofCentred x (j + 1) := by
  intro j hj h
  fin_cases j <;> simp at hj h ⊢ <;> simp [ofCentred, h]

/-- A point of a flag, in the old tetrahedron. -/
def flagPoint (p : Σ _ : σ × Perm (Fin 4), stdSimplex ℝ (Fin 4)) :
    Σ _ : σ, stdSimplex ℝ (Fin 4) :=
  ⟨p.1.1, fun v => ofCentred (p.2 : Fin 4 → ℝ) (p.1.2.symm v),
    fun _ => (isSorted_iff.1 (isSorted_ofCentred p.2.2)).1.1 _,
    (Equiv.sum_comp p.1.2.symm _).trans (isSorted_iff.1 (isSorted_ofCentred p.2.2)).1.2⟩

/-- The coordinate of the image at a label of the flag. -/
theorem flagPoint_apply (p : Σ _ : σ × Perm (Fin 4), stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    ((flagPoint p).2 : Fin 4 → ℝ) (p.1.2 k) = ofCentred (p.2 : Fin 4 → ℝ) k :=
  congrArg (ofCentred (p.2 : Fin 4 → ℝ)) (p.1.2.symm_apply_apply k)

/-- The map of glued spaces. -/
def flagMap : (subdivision G).space → G.space :=
  Quot.lift (fun p => Quot.mk _ (flagPoint p)) fun p q h => by
    obtain ⟨j, hj, ht, hν⟩ := h
    obtain ⟨⟨t, π⟩, x⟩ := p
    obtain ⟨b, x'⟩ := q
    obtain rfl : b = G.flagStep j (t, π) := ht.symm
    obtain rfl : x' = x := Subtype.ext (funext hν)
    change (x' : Fin 4 → ℝ) j = 0 at hj
    by_cases h3 : j = 3
    · subst h3
      refine Quot.sound ⟨π 3, ?_, by simp [flagPoint, flagStep], fun u => ?_⟩
      · exact (flagPoint_apply ⟨(t, π), x'⟩ 3).trans (by simp [ofCentred, hj])
      · obtain ⟨k, rfl⟩ := π.surjective u
        refine Eq.trans ?_ (flagPoint_apply ⟨(t, π), x'⟩ k).symm
        show ((flagPoint ⟨G.flagStep 3 (t, π), x'⟩).2 : Fin 4 → ℝ) (G.vertexMap (t, π 3) (π k)) =
          ofCentred (x' : Fin 4 → ℝ) k
        rw [show G.vertexMap (t, π 3) (π k) = (G.flagStep 3 (t, π)).2 k by simp [flagStep]]
        exact flagPoint_apply ⟨G.flagStep 3 (t, π), x'⟩ k
    · have hs : G.flagStep j (t, π) = (t, π * swap j (j + 1)) := by simp [flagStep, h3]
      refine congrArg _ ?_
      refine Sigma.ext (congrArg Prod.fst hs).symm (heq_of_eq (Subtype.ext (funext fun v => ?_)))
      obtain ⟨k, rfl⟩ := π.surjective v
      refine (flagPoint_apply ⟨(t, π), x'⟩ k).trans ?_
      conv_rhs => rw [show π k = (G.flagStep j (t, π)).2 (swap j (j + 1) k) by simp [hs]]
      refine Eq.trans ?_ (flagPoint_apply ⟨G.flagStep j (t, π), x'⟩ _).symm
      exact (congrFun (comp_swap_of_eq (ofCentred_eq_of_eq_zero h3 hj)) k).symm

/-- Sorted coordinates of a point in a decreasing order. -/
theorem isSorted_comp_perm (y : stdSimplex ℝ (Fin 4)) (π : Perm (Fin 4))
    (hπ : Antitone ((y : Fin 4 → ℝ) ∘ π)) : IsSorted ((y : Fin 4 → ℝ) ∘ π) :=
  isSorted_iff.2 ⟨⟨fun _ => y.2.1 _, (Equiv.sum_comp π (y : Fin 4 → ℝ)).trans y.2.2⟩, hπ⟩

/-- A point, in the flag of a decreasing order of its coordinates. -/
def orderPoint (q : Σ _ : σ, stdSimplex ℝ (Fin 4)) (π : Perm (Fin 4))
    (hπ : Antitone ((q.2 : Fin 4 → ℝ) ∘ π)) : (subdivision G).space :=
  Quot.mk _ ⟨(q.1, π), toCentred ((q.2 : Fin 4 → ℝ) ∘ π),
    toCentred_mem (isSorted_comp_perm q.2 π hπ)⟩

/-- The decreasing order does not matter. -/
theorem orderPoint_eq (q : Σ _ : σ, stdSimplex ℝ (Fin 4)) {π π' : Perm (Fin 4)}
    (hπ : Antitone ((q.2 : Fin 4 → ℝ) ∘ π)) (hπ' : Antitone ((q.2 : Fin 4 → ℝ) ∘ π')) :
    G.orderPoint q π hπ = G.orderPoint q π' hπ' := by
  classical
  have key := eq_of_antitone hπ hπ'
    (fun ρ => if h : Antitone ((q.2 : Fin 4 → ℝ) ∘ ρ) then some (G.orderPoint q ρ h) else none) ?_
  · simpa only [dif_pos hπ, dif_pos hπ', Option.some.injEq] using key
  intro ρ hρ j hj he
  have hcomp : (q.2 : Fin 4 → ℝ) ∘ (ρ * swap j (j + 1) : Perm (Fin 4)) =
      (q.2 : Fin 4 → ℝ) ∘ ρ := by
    rw [Perm.coe_mul, ← Function.comp_assoc]
    exact comp_swap_of_eq he
  have hρ' : Antitone ((q.2 : Fin 4 → ℝ) ∘ (ρ * swap j (j + 1) : Perm (Fin 4))) := by
    rwa [hcomp]
  simp only [dif_pos hρ, dif_pos hρ', Option.some.injEq]
  symm
  refine Quot.sound ⟨j, toCentred_eq_zero_of_eq hj he, by simp [subdivision, flagStep, hj],
    fun u => ?_⟩
  show toCentred _ ((1 : Perm (Fin 4)) u) = toCentred _ u
  rw [Perm.one_apply, hcomp]

/-- The inverse map. -/
def orderMap : G.space → (subdivision G).space :=
  Quot.lift (fun q => G.orderPoint q _ (exists_antitone (q.2 : Fin 4 → ℝ)).choose_spec)
    fun q q' h => by
      obtain ⟨i, hi, ht, hν⟩ := h
      obtain ⟨π, hπ, hlast⟩ := exists_antitone_last q.2.2.1 hi
      subst hlast
      have hcomp : (q'.2 : Fin 4 → ℝ) ∘ (G.vertexMap (q.1, π 3) * π : Perm (Fin 4)) =
          (q.2 : Fin 4 → ℝ) ∘ π := funext fun v => hν (π v)
      have hπ' : Antitone ((q'.2 : Fin 4 → ℝ) ∘
          (G.vertexMap (q.1, π 3) * π : Perm (Fin 4))) := by rwa [hcomp]
      refine (G.orderPoint_eq q _ hπ).trans (Eq.trans ?_ (G.orderPoint_eq q' hπ' _))
      refine Quot.sound ⟨3, ?_, ?_, fun u => ?_⟩
      · show toCentred _ 3 = (0 : ℝ)
        simp [toCentred, hi]
      · show G.flagStep 3 (q.1, π) = (q'.1, G.vertexMap (q.1, π 3) * π)
        simp [flagStep, ht]
      · show toCentred _ ((1 : Perm (Fin 4)) u) = toCentred _ u
        rw [Perm.one_apply, hcomp]

/-- The inverse on a point, read in any decreasing order of its coordinates. -/
theorem orderMap_mk (q : Σ _ : σ, stdSimplex ℝ (Fin 4)) {π : Perm (Fin 4)}
    (hπ : Antitone ((q.2 : Fin 4 → ℝ) ∘ π)) :
    G.orderMap (Quot.mk _ q) = G.orderPoint q π hπ :=
  G.orderPoint_eq q (exists_antitone (q.2 : Fin 4 → ℝ)).choose_spec hπ

/-- The inverse undoes the map. -/
theorem orderMap_flagMap : Function.LeftInverse G.orderMap G.flagMap := by
  rintro ⟨⟨⟨t, π⟩, x⟩⟩
  have hcomp : ((flagPoint ⟨(t, π), x⟩).2 : Fin 4 → ℝ) ∘ π = ofCentred (x : Fin 4 → ℝ) :=
    funext fun k => flagPoint_apply ⟨(t, π), x⟩ k
  refine (G.orderPoint_eq _
    (exists_antitone ((flagPoint ⟨(t, π), x⟩).2 : Fin 4 → ℝ)).choose_spec (π' := π) (by
      rw [hcomp]; exact (isSorted_iff.1 (isSorted_ofCentred x.2)).2)).trans ?_
  refine congrArg (fun y => Quot.mk (subdivision G).Glued ⟨(t, π), y⟩) (Subtype.ext ?_)
  show toCentred _ = _
  rw [hcomp, toCentred_ofCentred]
  rfl

/-- The map undoes the inverse. -/
theorem flagMap_orderMap : Function.RightInverse G.orderMap G.flagMap := by
  rintro ⟨q⟩
  refine congrArg (Quot.mk G.Glued) (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun v => ?_))))
  show ofCentred (toCentred _) _ = _
  rw [ofCentred_toCentred]
  exact congrArg (q.2 : Fin 4 → ℝ) (apply_symm_apply _ v)

/-- Barycentric subdivision keeps the glued space, the first vertex of a flag going to the vertex
that begins it. -/
theorem exists_homeomorph_subdivision :
    ∃ h : (subdivision G).space ≃ₜ G.space,
      ∀ x : σ × Perm (Fin 4), h ((subdivision G).vertex x 0) = G.vertex x.1 (x.2 0) := by
  classical
  have hflag : Continuous G.flagMap := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun x => ?_))
    refine Continuous.comp
      (g := Sigma.mk (β := fun _ : σ => stdSimplex ℝ (Fin 4)) x.1) continuous_sigmaMk ?_
    refine Continuous.subtype_mk (f := fun y : stdSimplex ℝ (Fin 4) =>
      fun v => ofCentred (y : Fin 4 → ℝ) (x.2.symm v)) (continuous_pi fun v => ?_) _
    exact (continuous_apply _).comp
      ((show Continuous fun y : Fin 4 → ℝ => ofCentred y by
        unfold ofCentred; fun_prop).comp continuous_subtype_val)
  have horder : Continuous G.orderMap := by
    refine continuous_quot_lift _ (continuous_sigma fun t => ?_)
    let S : Perm (Fin 4) → Set (stdSimplex ℝ (Fin 4)) := fun π =>
      {y | Antitone ((y : Fin 4 → ℝ) ∘ π)}
    refine (locallyFinite_of_finite S).continuous ?_ (fun π => ?_) fun π => ?_
    · exact Set.iUnion_eq_univ_iff.2 fun y => exists_antitone _
    · simp only [S, antitone_iff_forall_lt, Set.ofPred_forall, Function.comp_apply]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply _).comp continuous_subtype_val)
          ((continuous_apply _).comp continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      have he : (S π).domRestrict (fun y => G.orderPoint ⟨t, y⟩ _
          (exists_antitone (y : Fin 4 → ℝ)).choose_spec) =
          fun y => G.orderPoint ⟨t, y.1⟩ π y.2 :=
        funext fun y => G.orderPoint_eq ⟨t, y.1⟩ (exists_antitone _).choose_spec y.2
      rw [he]
      refine continuous_quot_mk.comp (Continuous.comp
        (g := Sigma.mk (β := fun _ : σ × Perm (Fin 4) => stdSimplex ℝ (Fin 4)) (t, π))
        continuous_sigmaMk ?_)
      refine Continuous.subtype_mk (f := fun y : S π =>
        toCentred ((y.1 : Fin 4 → ℝ) ∘ π)) (continuous_pi fun k => ?_) _
      have hc : ∀ i, Continuous fun y : S π => ((y.1 : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) i :=
        fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
      fin_cases k <;> simp [toCentred] <;> fun_prop
  refine ⟨{ toFun := G.flagMap, invFun := G.orderMap, left_inv := G.orderMap_flagMap,
            right_inv := G.flagMap_orderMap,
            continuous_toFun := hflag, continuous_invFun := horder }, fun x => ?_⟩
  refine congrArg (fun y => Quot.mk G.Glued ⟨x.1, y⟩) (Subtype.ext (funext fun v => ?_))
  obtain ⟨k, rfl⟩ := x.2.surjective v
  refine (flagPoint_apply ⟨x, _⟩ k).trans ?_
  fin_cases k <;> simp [ofCentred]

end TetrahedralGluing
