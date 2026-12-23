/-
The signature of a manifold in two pieces.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Components.Split
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SignatureTransfer
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.IntersectionForm

/-!
# The signature is additive over the pieces

The relative cocycles of a complex in two pieces are the sums of those of the pieces, and the
intersection form is the orthogonal sum of the two forms.

## Main results

* `Canon.ShadowRow.IsSplit.signature_add`: additivity.
-/

open Set Finset Geometry Geometry.SimplicialComplex Canon.GluingSpines
open SimplicialCochain (finite_listings finiteDimensional_relativeTwoCocycles)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {A B : Set E}

/-- The form as a sum over the listings. -/
theorem intersectionForm_apply (hW : W.faces.Finite) (ω : W.Orientation 4)
    (χ : W.relativeTwoCocycles) :
    ω.intersectionForm χ = (120 : ℝ)⁻¹ * ∑ v ∈ (finite_listings hW 4).toFinset,
      (ω.toFun v : ℝ) * (χ.1 ![v 0, v 1, v 2] * χ.1 ![v 2, v 3, v 4]) := by
  have : Fintype {v : Fin 5 → E // W.IsOrderedFace v} := (finite_listings hW 4).fintype
  simp only [Orientation.intersectionForm, finsum_eq_sum_of_fintype]
  simp [cupAt]
  exact (Finset.sum_subtype _ (fun v => Finite.mem_toFinset _) fun v : Fin 5 → E =>
    (ω.toFun v : ℝ) * (χ.1 ![v 0, v 1, v 2] * χ.1 ![v 2, v 3, v 4])).symm

/-- The part of a listing in a piece is a listing of the piece. -/
theorem isOrderedFace_comp {K : SimplicialComplex ℝ E} {m n : ℕ} {v : Fin (n + 1) → E}
    (hv : K.IsOrderedFace v) {e : Fin (m + 1) → Fin (n + 1)} (he : Function.Injective e) :
    K.IsOrderedFace (v ∘ e) :=
  ⟨hv.1.comp he, K.down_closed hv.2 (fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_image_of_mem v (Finset.mem_univ (e i))) (Finset.univ_nonempty.image _)⟩

/-- A listing of the complex with a part listed in a piece is listed in the piece. -/
theorem IsSplit.isOrderedFace_of_comp (h : IsSplit W.space A B) {m n : ℕ} {v : Fin (n + 1) → E}
    (hv : W.IsOrderedFace v) {e : Fin (m + 1) → Fin (n + 1)}
    (he : (restrict W A).IsOrderedFace (v ∘ e)) : (restrict W A).IsOrderedFace v :=
  ⟨hv.1, h.mem_left hv.2 (Finset.mem_image_of_mem v (Finset.mem_univ (e 0))) (he.2.2 (by simp))⟩

open Classical in
/-- The part of a cochain on a subcomplex. -/
def cochainPart (W : SimplicialComplex ℝ E) (A : Set E) :
    ((Fin 3 → E) → ℝ) →ₗ[ℝ] ((Fin 3 → E) → ℝ) where
  toFun φ v := if (restrict W A).IsOrderedFace v then φ v else 0
  map_add' φ ψ := by ext v; by_cases hv : (restrict W A).IsOrderedFace v <;> simp [hv]
  map_smul' c φ := by ext v; by_cases hv : (restrict W A).IsOrderedFace v <;> simp [hv]

/-- A cocycle of a piece is one of the complex. -/
theorem IsSplit.mem_relativeTwoCocycles (h : IsSplit W.space A B) {φ : (Fin 3 → E) → ℝ}
    (hφ : φ ∈ (restrict W A).relativeTwoCocycles) : φ ∈ W.relativeTwoCocycles := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  refine ⟨fun v hv => h1 v fun hv' => hv ⟨hv'.1, hv'.2.1⟩, fun v hv => ?_, h3, fun u hu => ?_⟩
  · by_cases hv' : (restrict W A).IsOrderedFace v
    · exact h2 v ⟨hv.1, h.faces_boundary.superset ⟨hv.2, hv'.2.2⟩⟩
    · exact h1 v hv'
  · by_cases hu' : (restrict W A).IsOrderedFace u
    · exact h4 u hu'
    · exact Finset.sum_eq_zero fun i _ => by
        rw [h1 _ fun hi => hu' (h.isOrderedFace_of_comp hu hi), mul_zero]

/-- The part of a cocycle on a piece is one of the piece. -/
theorem IsSplit.cochainPart_mem (h : IsSplit W.space A B) {φ : (Fin 3 → E) → ℝ}
    (hφ : φ ∈ W.relativeTwoCocycles) :
    cochainPart W A φ ∈ (restrict W A).relativeTwoCocycles := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  refine ⟨fun v hv => if_neg hv, fun v hv => ?_, fun v π => ?_, fun u hu => ?_⟩
  · simp only [cochainPart, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h2 v ⟨hv.1, (h.faces_boundary.subset hv.2).1⟩, ite_self]
  · simp only [cochainPart, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hv : (restrict W A).IsOrderedFace v
    · rw [if_pos hv, if_pos (isOrderedFace_comp hv π.injective), h3]
    · rw [if_neg hv, if_neg, mul_zero]
      intro hv'
      exact hv (by simpa [Function.comp_assoc] using isOrderedFace_comp hv' π.symm.injective)
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h4 u ⟨hu.1, hu.2.1⟩)
    simp only [cochainPart, LinearMap.coe_mk, AddHom.coe_mk]
    rw [if_pos (isOrderedFace_comp hu Fin.succAbove_right_injective)]

/-- A cochain on the listings of a complex is the sum of its parts. -/
theorem IsSplit.cochainPart_add (h : IsSplit W.space A B) {φ : (Fin 3 → E) → ℝ}
    (hφ : φ ∈ W.relativeTwoCocycles) : cochainPart W A φ + cochainPart W B φ = φ := by
  classical
  ext v
  simp only [cochainPart, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  by_cases hv : W.IsOrderedFace v
  · rcases h.mem_or_mem hv.2 with hA | hB
    · rw [if_pos ⟨hv.1, hA⟩, if_neg fun hB => h.disjoint_faces.notMem_of_mem_left hA hB.2,
        add_zero]
    · rw [if_neg fun hA => h.disjoint_faces.notMem_of_mem_left hA.2 hB, if_pos ⟨hv.1, hB⟩,
        zero_add]
  · rw [if_neg fun h' => hv ⟨h'.1, h'.2.1⟩, if_neg fun h' => hv ⟨h'.1, h'.2.1⟩, add_zero,
      hφ.1 v hv]

/-- The cocycles of the complex from those of its pieces. -/
def cocycleSum (h : IsSplit W.space A B) :
    ((restrict W A).relativeTwoCocycles × (restrict W B).relativeTwoCocycles) →ₗ[ℝ]
      W.relativeTwoCocycles where
  toFun p := ⟨p.1.1 + p.2.1, add_mem (h.mem_relativeTwoCocycles p.1.2)
    (h.symm.mem_relativeTwoCocycles p.2.2)⟩
  map_add' p q := Subtype.ext (add_add_add_comm p.1.1 q.1.1 p.2.1 q.2.1)
  map_smul' c p := Subtype.ext (smul_add c p.1.1 p.2.1).symm

/-- **The signature is additive over the pieces.** -/
theorem IsSplit.signature_add (h : IsSplit W.space A B) (hW : W.faces.Finite)
    (ω : W.Orientation 4) :
    ω.signature =
      (restrictOrientation ω A).signature + (restrictOrientation ω B).signature := by
  classical
  have hWA : (restrict W A).faces.Finite := hW.subset fun _ hs => hs.1
  have hWB : (restrict W B).faces.Finite := hW.subset fun _ hs => hs.1
  have := finiteDimensional_relativeTwoCocycles hWA
  have := finiteDimensional_relativeTwoCocycles hWB
  -- a cocycle of a piece vanishes on the listings of the other
  have hout : ∀ {A B : Set E}, IsSplit W.space A B →
      ∀ (φ : (restrict W A).relativeTwoCocycles) {v : Fin 3 → E},
      (restrict W B).IsOrderedFace v → φ.1 v = 0 := fun h φ v hv =>
    φ.2.1 v fun hv' => h.disjoint_faces.notMem_of_mem_left hv'.2 hv.2
  have hinj : Function.Injective (cocycleSum h) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hp' : ∀ v, p.1.1 v + p.2.1 v = 0 := fun v => congrFun (congrArg Subtype.val hp) v
    refine Prod.ext (Subtype.ext (funext fun v => ?_)) (Subtype.ext (funext fun v => ?_))
    · by_cases hv : (restrict W A).IsOrderedFace v
      · simpa [hout h.symm p.2 hv] using hp' v
      · exact p.1.2.1 v hv
    · by_cases hv : (restrict W B).IsOrderedFace v
      · simpa [hout h p.1 hv] using hp' v
      · exact p.2.2.1 v hv
  have hsurj : Function.Surjective (cocycleSum h) := fun φ =>
    ⟨(⟨_, h.cochainPart_mem φ.2⟩, ⟨_, h.symm.cochainPart_mem φ.2⟩),
      Subtype.ext (h.cochainPart_add φ.2)⟩
  let e : QuadraticMap.IsometryEquiv ((restrictOrientation ω A).intersectionForm.prod
      (restrictOrientation ω B).intersectionForm) ω.intersectionForm :=
    { LinearEquiv.ofBijective (cocycleSum h) ⟨hinj, hsurj⟩ with
      map_app' := fun p => by
        show ω.intersectionForm (cocycleSum h p) = _
        rw [QuadraticMap.prod_apply, intersectionForm_apply hWA, intersectionForm_apply hWB,
          intersectionForm_apply hW, ← mul_add]
        have hunion : (finite_listings hW 4).toFinset =
            (finite_listings hWA 4).toFinset ∪ (finite_listings hWB 4).toFinset := by
          ext v
          simp only [Finite.mem_toFinset, Finset.mem_union, Set.mem_ofPred_eq]
          exact ⟨fun hv => (h.mem_or_mem hv.2).imp (⟨hv.1, ·⟩) (⟨hv.1, ·⟩),
            fun hv => hv.elim (fun h' => ⟨h'.1, h'.2.1⟩) fun h' => ⟨h'.1, h'.2.1⟩⟩
        rw [hunion, Finset.sum_union (Finite.disjoint_toFinset.2 (Set.disjoint_left.2
          fun v hA hB => h.disjoint_faces.notMem_of_mem_left hA.2 hB.2))]
        have key : ∀ {K : SimplicialComplex ℝ E} {v : Fin 5 → E}, K.IsOrderedFace v →
            K.IsOrderedFace ![v 0, v 1, v 2] ∧ K.IsOrderedFace ![v 2, v 3, v 4] := fun hv => by
          constructor
          · convert isOrderedFace_comp hv (e := ![(0 : Fin 5), 1, 2]) (by decide) using 1
            funext i; fin_cases i <;> rfl
          · convert isOrderedFace_comp hv (e := ![(2 : Fin 5), 3, 4]) (by decide) using 1
            funext i; fin_cases i <;> rfl
        congr 2 <;> refine Finset.sum_congr rfl fun v hv => ?_
        · have hv' : (restrict W A).IsOrderedFace v := by simpa using hv
          rw [restrictOrientation_apply ω hv']
          simp [cocycleSum, hout h.symm p.2 (key hv').1, hout h.symm p.2 (key hv').2]
        · have hv' : (restrict W B).IsOrderedFace v := by simpa using hv
          rw [restrictOrientation_apply ω hv']
          simp [cocycleSum, hout h p.1 (key hv').1, hout h p.1 (key hv').2] }
  simp only [Orientation.signature, ← (QuadraticMap.Equivalent.sigPos_eq ⟨e⟩),
    ← (QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩), Goeritz.sigPos_prod, Goeritz.sigNeg_prod]
  push_cast
  ring

end Canon.ShadowRow

end
