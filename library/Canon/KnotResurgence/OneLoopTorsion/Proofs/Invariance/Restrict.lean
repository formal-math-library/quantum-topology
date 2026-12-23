/-
The comparison of two triangulations on a common subcomplex.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Matrices
import Canon.Lemmas.SpineCalculus.Torsion.PrefixBlocks
import Canon.Lemmas.SpineCalculus.Torsion.QuasiIso

/-!
# Restrictions to a subcomplex

Let a set be a union of closed simplices of two triangulations.  The boundaries and the comparison
restrict to the simplices in the set, and the restricted comparison is bijective on homology, so
the torsion of its cone is not zero.

## Main definitions

* `SpineCalculus.extendVec`: extension by zero.

## Main results

* `SpineCalculus.matTorsion_restrict_comparison_ne_zero`
-/

noncomputable section

open Matrix

namespace SpineCalculus

open SpineCalculus.Torsion Singular Singular.LocalSystem

variable {F : Type} [Field F] {r : ℕ}

/-- A vector on part of the indices, extended by zero. -/
def extendVec {α : Type*} {p : α → Prop} [DecidablePred p] (x : {a // p a} → F) (a : α) : F :=
  if h : p a then x ⟨a, h⟩ else 0

/-- Extension by zero is injective. -/
theorem extendVec_injective {α : Type*} {p : α → Prop} [DecidablePred p] :
    Function.Injective (extendVec (F := F) (p := p)) := fun x y e => funext fun a => by
  simpa [extendVec, a.2] using congrFun e a.1

/-- Extension by zero is additive. -/
theorem extendVec_add {α : Type*} {p : α → Prop} [DecidablePred p] (x y : {a // p a} → F) :
    extendVec (x + y) = extendVec x + extendVec y := funext fun a => by
  by_cases ha : p a <;> simp [extendVec, ha]

/-- A restricted matrix applied to a vector. -/
theorem mulVec_extendVec {α β : Type*} [Fintype β] {p : α → Prop} {q : β → Prop} [DecidablePred q]
    (M : Matrix α β F) (x : {b // q b} → F) (a : {a // p a}) :
    (M.submatrix (Subtype.val : {a // p a} → α) (Subtype.val : {b // q b} → β) *ᵥ x) a =
      (M *ᵥ extendVec x) a.1 := by
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [← Finset.sum_subset (Finset.filter_subset q Finset.univ) fun b _ hb => by
    rw [extendVec, dif_neg (by simpa using hb), mul_zero]]
  rw [Finset.sum_subtype (Finset.univ.filter q) (p := q) (by simp) fun b => M a.1 b * extendVec x b]
  exact Finset.sum_congr rfl fun b _ => by rw [extendVec, dif_pos b.2]

/-- The image of an extended vector vanishes outside a part closed under the matrix. -/
theorem extendVec_mulVec {α β : Type*} [Fintype β] {p : α → Prop} {q : β → Prop} [DecidablePred p]
    [DecidablePred q] {M : Matrix α β F} (hM : ∀ a b, q b → ¬ p a → M a b = 0)
    (x : {b // q b} → F) :
    extendVec (M.submatrix (Subtype.val : {a // p a} → α) (Subtype.val : {b // q b} → β) *ᵥ x) =
      M *ᵥ extendVec x := by
  funext a
  by_cases ha : p a
  · rw [extendVec, dif_pos ha]
    exact mulVec_extendVec M x ⟨a, ha⟩
  · rw [extendVec, dif_neg ha]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : q b
    · simp [hM a b hb ha]
    · simp [extendVec, hb]

variable {X : Type*} [TopologicalSpace X] {B : Set X}

section Chains

variable {U : TriangulationB X} {k : ℕ} {p : U.Simplex k × Fin r → Prop} [DecidablePred p]

/-- An extended vector is a chain of simplices in the union of those of the part. -/
theorem extendVec_mem_simplicesIn (hp : ∀ a, p a → U.carrier a.1.1 ⊆ B) (x : {a // p a} → F) :
    (coordEquiv F r _).symm (extendVec x) ∈ simplicesIn U F (Fin r → F) B k := by
  intro s hs
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (Finsupp.mem_support_iff.1 hs)
  have h1 : extendVec x (s, j) ≠ 0 := by
    have e := coordEquiv_apply ((coordEquiv F r _).symm (extendVec x)) (s, j)
    rw [LinearEquiv.apply_symm_apply] at e
    rw [e]
    exact hj
  refine hp (s, j) (by_contra fun hn => h1 ?_)
  rw [extendVec, dif_neg hn]

/-- A chain in the union is an extended vector. -/
theorem extendVec_coordEquiv (hp : ∀ a, U.carrier a.1.1 ⊆ B → p a)
    {c : U.Simplex k →₀ (Fin r → F)} (hc : c ∈ simplicesIn U F (Fin r → F) B k) :
    extendVec (fun a : {a // p a} => coordEquiv F r _ c a.1) = coordEquiv F r _ c :=
  funext fun a => by
    rw [extendVec]
    split_ifs with ha
    · rfl
    · rw [coordEquiv_apply, Finsupp.notMem_support_iff.1 fun hs => ha (hp a (hc hs))]
      rfl

end Chains

variable (ℒ : LocalSystem F (Fin r → F) X) {T T' : TriangulationB X} {N : ℕ}

/-- The boundary of a simplex in a union of closed simplices lies in it. -/
theorem boundaryMatrix_eq_zero_of_subset {n : ℕ} {a : T.Simplex n × Fin r}
    {b : T.Simplex (n + 1) × Fin r} (hb : T.carrier b.1.1 ⊆ B) (ha : ¬ T.carrier a.1.1 ⊆ B) :
    ℒ.boundaryMatrix T n a b = 0 := by
  rw [show b = (b.1, b.2) from rfl, boundaryMatrix, chainMatrix_apply, simplexBdry_single,
    Finsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, Pi.zero_apply]
  refine fun e => ha (fun x hx => hb ((mem_carrier_iff T).2
    (AbstractSimplicialComplex.closedFace_mono ?_ ((mem_carrier_iff T).1 hx))))
  rw [e]
  exact Finset.erase_subset _ _

/-- The comparison of a simplex in a union of closed simplices lies in it. -/
theorem comparisonMatrix_eq_zero_of_subset (h : ℒ.IsFineFor T T' N)
    (hT' : ∀ x ∈ B, ∃ t ∈ T'.faces, T'.carrier t ⊆ B ∧ x ∈ T'.carrier t) {n : ℕ}
    {a : T'.Simplex n × Fin r} {b : T.Simplex n × Fin r} (hb : T.carrier b.1.1 ⊆ B)
    (ha : ¬ T'.carrier a.1.1 ⊆ B) : ℒ.comparisonMatrix T T' N n a b = 0 := by
  rw [show b = (b.1, b.2) from rfl, comparisonMatrix, chainMatrix_apply]
  have h1 := ℒ.comparison_mem_simplicesIn h hT' (k := n)
    (c := Finsupp.single b.1 (Pi.single b.2 (1 : F))) fun s hs => by
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
      exact hb
  rw [Finsupp.notMem_support_iff.1 fun hs => ha (h1 hs), Pi.zero_apply]

/-- **The comparison on a subcomplex.**  The cone of the restricted comparison has non-zero
torsion. -/
theorem matTorsion_restrict_comparison_ne_zero (h : ℒ.IsFineFor T T' N)
    (hT : ∀ x ∈ B, ∃ t ∈ T.faces, T.carrier t ⊆ B ∧ x ∈ T.carrier t)
    (hT' : ∀ x ∈ B, ∃ t ∈ T'.faces, T'.carrier t ⊆ B ∧ x ∈ T'.carrier t)
    (p : ∀ n, T'.Simplex n × Fin r → Prop) (q : ∀ n, T.Simplex n × Fin r → Prop)
    [∀ n, DecidablePred (p n)] [∀ n, DecidablePred (q n)]
    (hp : ∀ n a, p n a ↔ T'.carrier a.1.1 ⊆ B) (hq : ∀ n a, q n a ↔ T.carrier a.1.1 ⊆ B) :
    matTorsion (coneMat (restrictMat p p (d := fun n => n + 1) (ℒ.boundaryMatrix T'))
      (restrictMat q q (d := fun n => n + 1) (ℒ.boundaryMatrix T))
      (restrictMat p q (d := id) fun k => ℒ.comparisonMatrix T T' N k)) ≠ 0 := by
  have cp : ∀ n a b, p (n + 1) b → ¬ p n a → ℒ.boundaryMatrix T' n a b = 0 := fun n a b hb ha =>
    boundaryMatrix_eq_zero_of_subset ℒ ((hp _ b).1 hb) (mt (hp _ a).2 ha)
  have cq : ∀ n a b, q (n + 1) b → ¬ q n a → ℒ.boundaryMatrix T n a b = 0 := fun n a b hb ha =>
    boundaryMatrix_eq_zero_of_subset ℒ ((hq _ b).1 hb) (mt (hq _ a).2 ha)
  have cf : ∀ n a b, q n b → ¬ p n a → ℒ.comparisonMatrix T T' N n a b = 0 := fun n a b hb ha =>
    comparisonMatrix_eq_zero_of_subset ℒ h hT' ((hq _ b).1 hb) (mt (hp _ a).2 ha)
  -- the restricted matrices on chains
  have ep : ∀ n (w : {a // p (n + 1) a} → F),
      extendVec (restrictMat p p (d := fun n => n + 1) (ℒ.boundaryMatrix T') n *ᵥ w) =
        coordEquiv F r _ (ℒ.simplexBdry T' n ((coordEquiv F r _).symm (extendVec w))) :=
    fun n w => by
      rw [← boundaryMatrix_mulVec, LinearEquiv.apply_symm_apply]
      exact extendVec_mulVec (cp n) w
  have eq : ∀ n (w : {a // q (n + 1) a} → F),
      extendVec (restrictMat q q (d := fun n => n + 1) (ℒ.boundaryMatrix T) n *ᵥ w) =
        coordEquiv F r _ (ℒ.simplexBdry T n ((coordEquiv F r _).symm (extendVec w))) :=
    fun n w => by
      rw [← boundaryMatrix_mulVec, LinearEquiv.apply_symm_apply]
      exact extendVec_mulVec (cq n) w
  have ef : ∀ n (y : {a // q n a} → F),
      extendVec (restrictMat p q (d := id) (fun k => ℒ.comparisonMatrix T T' N k) n *ᵥ y) =
        coordEquiv F r _ (ℒ.comparison T T' N n ((coordEquiv F r _).symm (extendVec y))) :=
    fun n y => by
      rw [← comparisonMatrix_mulVec, LinearEquiv.apply_symm_apply]
      exact extendVec_mulVec (cf n) y
  have inp : ∀ n (w : {a // p n a} → F),
      (coordEquiv F r _).symm (extendVec w) ∈ simplicesIn T' F (Fin r → F) B n :=
    fun n w => extendVec_mem_simplicesIn (fun a ha => (hp n a).1 ha) w
  have inq : ∀ n (w : {a // q n a} → F),
      (coordEquiv F r _).symm (extendVec w) ∈ simplicesIn T F (Fin r → F) B n :=
    fun n w => extendVec_mem_simplicesIn (fun a ha => (hq n a).1 ha) w
  have surj : ∀ n (x : {a // p n a} → F),
      (coordEquiv F r _).symm (extendVec x) ∈ ℒ.simplexCycles T' n →
      ∃ y : {a // q n a} → F, (coordEquiv F r _).symm (extendVec y) ∈ ℒ.simplexCycles T n ∧
        ∃ w, x = restrictMat p q (d := id) (fun k => ℒ.comparisonMatrix T T' N k) n *ᵥ y +
          restrictMat p p (d := fun n => n + 1) (ℒ.boundaryMatrix T') n *ᵥ w := by
    intro n x hx
    obtain ⟨c, hc, hcB, d, hdB, hd⟩ := ℒ.comparison_surjective h hT hT' hx (inp n x)
    have ec := extendVec_coordEquiv (p := q n) (fun a ha => (hq n a).2 ha) hcB
    have ed := extendVec_coordEquiv (p := p (n + 1)) (fun a ha => (hp _ a).2 ha) hdB
    refine ⟨fun a => coordEquiv F r _ c a.1, ?_, fun a => coordEquiv F r _ d a.1,
      extendVec_injective ?_⟩
    · rwa [ec, LinearEquiv.symm_apply_apply]
    · refine Eq.trans ?_ ((extendVec_add _ _).trans (congrArg₂ (· + ·) (ef n _) (ep n _))).symm
      rw [ec, ed, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← map_add, ← hd,
        LinearEquiv.apply_symm_apply]
  have inj : ∀ n (y : {a // q n a} → F),
      (coordEquiv F r _).symm (extendVec y) ∈ ℒ.simplexCycles T n →
      (∃ w, restrictMat p q (d := id) (fun k => ℒ.comparisonMatrix T T' N k) n *ᵥ y =
        restrictMat p p (d := fun n => n + 1) (ℒ.boundaryMatrix T') n *ᵥ w) →
      ∃ v, y = restrictMat q q (d := fun n => n + 1) (ℒ.boundaryMatrix T) n *ᵥ v := by
    rintro n y hy ⟨w, hw⟩
    have e : extendVec (restrictMat p q (d := id) (fun k => ℒ.comparisonMatrix T T' N k) n *ᵥ y) =
        extendVec (restrictMat p p (d := fun n => n + 1) (ℒ.boundaryMatrix T') n *ᵥ w) :=
      congrArg (fun z => extendVec z) hw
    obtain ⟨d', hd'B, hd'⟩ := ℒ.comparison_injective h hT hT' hy (inq n y) (inp (n + 1) w)
      ((coordEquiv F r _).injective ((ef n y).symm.trans (e.trans (ep n w))))
    refine ⟨fun a => coordEquiv F r _ d' a.1, extendVec_injective (Eq.trans ?_ (eq n _).symm)⟩
    rw [extendVec_coordEquiv (p := q (n + 1)) (fun a ha => (hq _ a).2 ha) hd'B,
      LinearEquiv.symm_apply_apply, hd', LinearEquiv.apply_symm_apply]
  have hzero : ∀ {α : Type} {P : α → Prop} [DecidablePred P] {x : {a // P a} → F},
      x = 0 ↔ extendVec x = 0 := fun {α P _ x} => by
    constructor
    · rintro rfl
      funext a
      simp [extendVec]
    · exact fun h0 => funext fun a => by simpa [extendVec, a.2] using congrFun h0 a.1
  refine matTorsion_coneMat_ne_zero (m := T.numVertices + T'.numVertices) (fun n => ?_)
    (fun n => ?_) (fun n => ?_) (fun x => ?_) (fun y hy => inj 0 y trivial hy) (fun i x hx => ?_)
    (fun i y hy hw => inj (i + 1) y (LinearMap.mem_ker.2 ?_) hw)
    (fun i hi => ⟨fun a => absurd (LocalSystem.lt_numVertices a.1.1) (by omega)⟩)
    fun i hi => ⟨fun a => absurd (LocalSystem.lt_numVertices a.1.1) (by omega)⟩
  · simp only [restrictMat]
    rw [restrictMat_mul _ _ fun a b hb ha => cp (n + 1) a b hb ha,
      ℒ.boundaryMatrix_mul_boundaryMatrix, submatrix_zero]
    rfl
  · simp only [restrictMat]
    rw [restrictMat_mul _ _ fun a b hb ha => cq (n + 1) a b hb ha,
      ℒ.boundaryMatrix_mul_boundaryMatrix, submatrix_zero]
    rfl
  · simp only [restrictMat, id_eq]
    rw [restrictMat_mul _ _ fun a b hb ha => cf (n + 1) a b hb ha,
      restrictMat_mul _ _ fun a b hb ha => cq n a b hb ha,
      ℒ.boundaryMatrix_mul_comparisonMatrix h n]
  · obtain ⟨y, -, hw⟩ := surj 0 x trivial
    exact ⟨y, hw⟩
  · obtain ⟨y, hy, w, hw⟩ := surj (i + 1) x (LinearMap.mem_ker.2
      ((coordEquiv F r _).map_eq_zero_iff.1 ((ep i x).symm.trans (hzero.1 hx))))
    refine ⟨y, w, hzero.2 ?_, hw⟩
    rw [eq i y, LinearMap.mem_ker.1 hy, map_zero]
  · exact (coordEquiv F r _).map_eq_zero_iff.1 ((eq i y).symm.trans (hzero.1 hy))

end SpineCalculus

end
