/-
Homotopic maps to the cycles of forms agree on chains up to fillers.
-/
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereClasses

/-!
# Values of homotopic maps on chains

For a commutative dg algebra `S` two maps from a simplicial set to the cycles of `S ⊗ Ω(Δ^•)` of
one class take values on a chain of dimension two without boundary that differ by the face `0` of
a cycle on `Δ³` whose other faces vanish.  If a multiple of the class of `Δⁿ` is such a face, its
coefficient is exact.

## Main results

* `DerivedGeometry.exists_filler_of_classOf_eq`: the filler.
* `DerivedGeometry.exists_primitive_of_filler`: a multiple of the class with a filler is exact.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory TensorProduct DirectSum
open DerivedGeometry.PolynomialForm (formsTensor)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {S : CommDGAlgCat.{u} k}

/-- A coefficient of the class of `Δⁿ` is exact if the product is the face `0` of a cycle whose
other faces vanish. -/
theorem exists_primitive_of_filler [Algebra ℚ k] {n : ℕ} {c : S.obj.carrier}
    (hdc : S.obj.d c = 0) {G : (formsAlg S (op ⦋n + 1⦌)).carrier}
    (hdG : (formsAlg S (op ⦋n + 1⦌)).d G = 0)
    (hface : ∀ j : Fin (n + 2), (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom G =
      if j = 0 then formTerm S n c (PolynomialForm.relativeClass k n) else 0) :
    ∃ b : S.obj.carrier, S.obj.d b = c := by
  let D := formTerm S (n + 1) c (PolynomialForm.relativeLift k n) - G
  have hD : HasNoFaces (A := formsTensor k S.obj.carrier)
      (formsCoefficients S (n + 1) D) := by
    refine (hasNoFaces_formsCoefficients_iff D).2 fun l => ?_
    rw [map_sub, hface, formsAlgMap_δ_formTerm]
    by_cases hl : l = 0
    · subst hl
      rw [if_pos rfl, PolynomialForm.pullback_zero_relativeLift, sub_self]
    · rw [if_neg hl, PolynomialForm.pullback_relativeLift_of_ne k hl, formTerm_zero, sub_self]
  have hp : S.obj.d (CommDGAlgCat.degreeSign S c) = 0 := by
    rw [← neg_eq_zero, ← CommDGAlgCat.degreeSign_d, hdc, map_zero]
  obtain ⟨b, hb⟩ := PolynomialForm.exists_primitive_of_class
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d hp hD (by
      rw [← formsCoefficients_d, map_sub, hdG, sub_zero, d_formTerm, hdc,
        PolynomialForm.d_relativeLift, map_add, formsCoefficients_formTerm,
        formsCoefficients_formTerm, TensorProduct.zero_tmul, zero_add])
  refine ⟨-CommDGAlgCat.degreeSign S b, ?_⟩
  rw [map_neg, ← CommDGAlgCat.degreeSign_d, ← hb, CommDGAlgCat.degreeSign_degreeSign]

variable {Y : SSet.{u}}

/-- The value of a map from a cylinder at a pair of simplices. -/
def cylinderVal (H : Y ⊗ Δ[1] ⟶ cycleSpace S) {d : SimplexCategory}
    (x : Y.obj (op d)) (b : d ⟶ ⦋1⦌) : (formsAlg S (op d)).carrier :=
  cycleVal S (H.app (op d)
    ((x, SSet.stdSimplex.objEquiv.symm b) : Y.obj (op d) × (Δ[1] : SSet.{u}).obj (op d)))

theorem formsAlgMap_cylinderVal (H : Y ⊗ Δ[1] ⟶ cycleSpace S) {d e : SimplexCategory}
    (θ : e ⟶ d) (x : Y.obj (op d)) (b : d ⟶ ⦋1⦌) :
    (formsAlgMap S θ.op).toAlgHom (cylinderVal H x b) =
      cylinderVal H (Y.map θ.op x) (θ ≫ b) := by
  rw [cylinderVal, ← cycleVal_map]
  exact congrArg (cycleVal S) (NatTrans.naturality_apply H θ.op
    ((x, SSet.stdSimplex.objEquiv.symm b) : Y.obj (op d) × (Δ[1] : SSet.{u}).obj (op d))).symm

theorem cylinderVal_zero (H : Y ⊗ Δ[1] ⟶ cycleSpace S) {f : Y ⟶ cycleSpace S}
    (h : SSet.ι₀ ≫ H = f) {m : ℕ} (x : Y _⦋m⦌) :
    cylinderVal H x (SimplexCategory.const ⦋m⦌ ⦋1⦌ 0) = cycleVal S (f.app _ x) := by
  subst h
  exact congrArg (fun t => cycleVal S (H.app (op ⦋m⦌)
    ((x, t) : Y _⦋m⦌ × (Δ[1] : SSet.{u}) _⦋m⦌))) (SSet.stdSimplex.ext _ _ fun _ => rfl)

theorem cylinderVal_one (H : Y ⊗ Δ[1] ⟶ cycleSpace S) {g : Y ⟶ cycleSpace S}
    (h : SSet.ι₁ ≫ H = g) {m : ℕ} (x : Y _⦋m⦌) :
    cylinderVal H x (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1) = cycleVal S (g.app _ x) := by
  subst h
  exact congrArg (fun t => cycleVal S (H.app (op ⦋m⦌)
    ((x, t) : Y _⦋m⦌ × (Δ[1] : SSet.{u}) _⦋m⦌))) (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- The maps `Δ³ → Δ¹` that send the vertices up to `l` to `0`. -/
def stepMap (l : Fin 3) : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i.val ≤ l.val then 0 else 1, fun i j h => by
    dsimp only
    have : i.val ≤ j.val := h
    split_ifs <;> first
      | exact le_rfl
      | exact Fin.zero_le _
      | omega⟩

/-- The prism on a simplex of dimension two under a map from a cylinder. -/
def prism (H : Y ⊗ Δ[1] ⟶ cycleSpace S) (y : Y _⦋2⦌) : (formsAlg S (op ⦋3⦌)).carrier :=
  cylinderVal H (Y.map (SimplexCategory.σ (0 : Fin 3)).op y) (stepMap 0) -
    cylinderVal H (Y.map (SimplexCategory.σ (1 : Fin 3)).op y) (stepMap 1) +
    cylinderVal H (Y.map (SimplexCategory.σ (2 : Fin 3)).op y) (stepMap 2)

/-- A face of a summand of the prism. -/
theorem formsAlgMap_prism_term (H : Y ⊗ Δ[1] ⟶ cycleSpace S) (y : Y _⦋2⦌) (j : Fin 4)
    (l : Fin 3) {a : ⦋2⦌ ⟶ ⦋2⦌} {b : ⦋2⦌ ⟶ ⦋1⦌}
    (ha : SimplexCategory.δ j ≫ SimplexCategory.σ l = a)
    (hb : SimplexCategory.δ j ≫ stepMap l = b) :
    (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom
        (cylinderVal H (Y.map (SimplexCategory.σ l).op y) (stepMap l)) =
      cylinderVal H (Y.map a.op y) b := by
  rw [formsAlgMap_cylinderVal, ← ha, ← hb, op_comp, Functor.map_comp]
  rfl

variable {ι : Type} [Fintype ι] (m : ι → ℤ) (y : ι → Y _⦋2⦌)

/-- The sum over a chain of the prisms has the two ends as faces `0` and `3`. -/
theorem formsAlgMap_sum_prism (H : Y ⊗ Δ[1] ⟶ cycleSpace S) {f g : Y ⟶ cycleSpace S}
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g)
    (hy : ∀ (j : Fin 3) (A : Type u) [AddCommGroup A] (F : Y _⦋1⦌ → A),
      ∑ i, m i • F (Y.map (SimplexCategory.δ j).op (y i)) = 0) (j : Fin 4) :
    (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom (∑ i, m i • prism H (y i)) =
      (if j = 0 then ∑ i, m i • cycleVal S (g.app _ (y i)) else 0) +
        if j = 3 then ∑ i, m i • cycleVal S (f.app _ (y i)) else 0 := by
  have hz : ∀ (j : Fin 3) (s : Fin 2) (b : ⦋2⦌ ⟶ ⦋1⦌),
      ∑ i, m i • cylinderVal H
        (Y.map (SimplexCategory.σ s ≫ SimplexCategory.δ j).op (y i)) b = 0 := fun j s b => by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (hy j _ fun z => cylinderVal H (Y.map (SimplexCategory.σ s).op z) b)
    rw [op_comp, Functor.map_comp]
    rfl
  have hid : ∀ x : Y _⦋2⦌, Y.map (𝟙 ⦋2⦌).op x = x := fun x => by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  simp only [map_sum, map_zsmul, prism, map_add, map_sub]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [formsAlgMap_prism_term H _ 0 0 (a := 𝟙 ⦋2⦌)
        (b := SimplexCategory.const _ _ 1) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl),
      formsAlgMap_prism_term H _ 0 1 (a := SimplexCategory.σ 0 ≫ SimplexCategory.δ 0)
        (by ext i; fin_cases i <;> rfl) rfl,
      formsAlgMap_prism_term H _ 0 2 (a := SimplexCategory.σ 1 ≫ SimplexCategory.δ 0)
        (by ext i; fin_cases i <;> rfl) rfl, hz, hid, cylinderVal_one H h₁]
    simp
  · simp only [formsAlgMap_prism_term H _ 1 0 (a := 𝟙 ⦋2⦌)
        (b := SimplexCategory.δ 1 ≫ stepMap 0) (by ext i; fin_cases i <;> rfl) rfl,
      formsAlgMap_prism_term H _ 1 1 (a := 𝟙 ⦋2⦌) (b := SimplexCategory.δ 1 ≫ stepMap 0)
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl),
      formsAlgMap_prism_term H _ 1 2 (a := SimplexCategory.σ 1 ≫ SimplexCategory.δ 1)
        (by ext i; fin_cases i <;> rfl) rfl, hz]
    simp
  · simp only [formsAlgMap_prism_term H _ 2 0 (a := SimplexCategory.σ 0 ≫ SimplexCategory.δ 1)
        (by ext i; fin_cases i <;> rfl) rfl,
      formsAlgMap_prism_term H _ 2 1 (a := 𝟙 ⦋2⦌) (b := SimplexCategory.δ 2 ≫ stepMap 1)
        (by ext i; fin_cases i <;> rfl) rfl,
      formsAlgMap_prism_term H _ 2 2 (a := 𝟙 ⦋2⦌) (b := SimplexCategory.δ 2 ≫ stepMap 1)
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl), hz]
    simp
  · simp only [formsAlgMap_prism_term H _ 3 0 (a := SimplexCategory.σ 0 ≫ SimplexCategory.δ 2)
        (by ext i; fin_cases i <;> rfl) rfl,
      formsAlgMap_prism_term H _ 3 1 (a := SimplexCategory.σ 1 ≫ SimplexCategory.δ 2)
        (by ext i; fin_cases i <;> rfl) rfl,
      formsAlgMap_prism_term H _ 3 2 (a := 𝟙 ⦋2⦌) (b := SimplexCategory.const _ _ 0)
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl), hz, hid,
      cylinderVal_zero H h₀]
    simp

theorem cylinderVal_mem (H : Y ⊗ Δ[1] ⟶ cycleSpace S) {d : SimplexCategory}
    (x : Y.obj (op d)) (b : d ⟶ ⦋1⦌) :
    cylinderVal H x b ∈ (formsAlg S (op d)).deg 0 :=
  cycleVal_mem S _

theorem d_cylinderVal (H : Y ⊗ Δ[1] ⟶ cycleSpace S) {d : SimplexCategory}
    (x : Y.obj (op d)) (b : d ⟶ ⦋1⦌) :
    (formsAlg S (op d)).d (cylinderVal H x b) = 0 :=
  d_cycleVal S _

theorem d_sum_prism (H : Y ⊗ Δ[1] ⟶ cycleSpace S) :
    (formsAlg S (op ⦋3⦌)).d (∑ i, m i • prism H (y i)) = 0 := by
  simp only [map_sum, map_zsmul, prism, map_add, map_sub, d_cylinderVal, sub_zero, add_zero,
    smul_zero, Finset.sum_const_zero]

/-- Maps of one class differ on a chain without boundary by the face `0` of a cycle whose other
faces vanish. -/
theorem exists_filler_of_classOf_eq
    (hy : ∀ (j : Fin 3) (A : Type u) [AddCommGroup A] (F : Y _⦋1⦌ → A),
      ∑ i, m i • F (Y.map (SimplexCategory.δ j).op (y i)) = 0)
    {f g : Y ⟶ cycleSpace S} (h : classOf Y f = classOf Y g) :
    ∃ G : (formsAlg S (op ⦋3⦌)).carrier, (formsAlg S (op ⦋3⦌)).d G = 0 ∧
      ∀ j : Fin 4, (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom G =
        if j = 0 then ∑ i, m i • cycleVal S (g.app _ (y i)) -
          ∑ i, m i • cycleVal S (f.app _ (y i)) else 0 := by
  let value (v : (sHom Y (cycleSpace S)) _⦋0⦌) : (formsAlg S (op ⦋2⦌)).carrier :=
    ∑ i, m i • cycleVal S (((SimplicialCategory.homEquiv' Y (cycleSpace S)).symm v).app _ (y i))
  suffices key : ∀ v w, Relation.EqvGen SSet.π₀Rel v w →
      ∃ G : (formsAlg S (op ⦋3⦌)).carrier, (formsAlg S (op ⦋3⦌)).d G = 0 ∧
        ∀ j : Fin 4, (formsAlgMap S (SimplexCategory.δ j).op).toAlgHom G =
          if j = 0 then value w - value v else 0 by
    obtain ⟨G, hG, hf⟩ := key _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h)
    refine ⟨G, hG, fun j => (hf j).trans ?_⟩
    simp only [value, Equiv.symm_apply_apply]
  intro v w hvw
  induction hvw with
  | rel v w hvw =>
    obtain ⟨E⟩ := hvw
    obtain ⟨H, hH⟩ := exists_mapEdge E.edge
    have h₀ : SSet.ι₀ ≫ H = (SimplicialCategory.homEquiv' Y (cycleSpace S)).symm v :=
      (SimplicialCategory.homEquiv' Y (cycleSpace S)).eq_symm_apply.2
        ((δ_one_mapEdge H).symm.trans ((congrArg _ hH).trans E.src_eq))
    have h₁ : SSet.ι₁ ≫ H = (SimplicialCategory.homEquiv' Y (cycleSpace S)).symm w :=
      (SimplicialCategory.homEquiv' Y (cycleSpace S)).eq_symm_apply.2
        ((δ_zero_mapEdge H).symm.trans ((congrArg _ hH).trans E.tgt_eq))
    refine ⟨(∑ i, m i • prism H (y i)) -
      ∑ i, m i • prism (fst Y Δ[1] ≫ (SimplicialCategory.homEquiv' Y (cycleSpace S)).symm v) (y i),
      by rw [map_sub, d_sum_prism, d_sum_prism, sub_zero], fun j => ?_⟩
    rw [map_sub, formsAlgMap_sum_prism m y H h₀ h₁ hy j,
      formsAlgMap_sum_prism m y _ (SSet.ι₀_fst_assoc Y _) (SSet.ι₁_fst_assoc Y _) hy j,
      add_sub_add_right_eq_sub]
    split_ifs <;> simp [value]
  | refl v => exact ⟨0, map_zero _, fun j => by simp⟩
  | symm v w _ ih =>
    obtain ⟨G, hG, hf⟩ := ih
    exact ⟨-G, by rw [map_neg, hG, neg_zero], fun j => by
      rw [map_neg, hf j]; split_ifs <;> simp⟩
  | trans v w z _ _ ih ih' =>
    obtain ⟨G, hG, hf⟩ := ih
    obtain ⟨G', hG', hf'⟩ := ih'
    exact ⟨G + G', by rw [map_add, hG, hG', add_zero], fun j => by
      rw [map_add, hf j, hf' j]; split_ifs <;> simp⟩

end DerivedGeometry

end
