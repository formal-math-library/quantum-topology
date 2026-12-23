/-
Trivialisations of the sheaves of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CrossingFactors
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.HomogeneousBases
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusComponents
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusIdeal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Trivialised

/-!
# Trivialisations of the sheaves of a crossing

On a product of intersections of charts homogeneous bases `(c, e)` and `(c', e')` of the steps at a
crossing trivialise `E^∨ ⊗ E'` by `c ⊗ e'` and give the factors `s = ⟨c, e'⟩` and `q = ⟨c', z e⟩`
of the equation of the crossing.  On the locus of the crossing they cut out the diagonal and the
part over the correspondence of the cap, each is killed by the other and regular on its component,
the trace of a section is `s` times its value and the section `q (c ⊗ e')` does not depend on the
bases.  These are the ingredients of the triangles of the crossings of Cautis and Kamnitzer.

## Main definitions

* `CautisKamnitzer.IsCrossingBasis`: homogeneous bases at a crossing.
* `CautisKamnitzer.diagonalFactor`, `CautisKamnitzer.capFactor`: `s` and `q`.
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram Matrix

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The product of two copies of the variety of a crossing. -/
abbrev crossingProduct : GradedRingDiagram (ChartSet (n + 2) × ChartSet (n + 2)) :=
  (chartDiagram hn d w).prod (chartDiagram hn d w)

/-- The pullback of functions of the first factor. -/
abbrev leftFun (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    chartOverlap hn U.1 →ₐ[ℂ] (crossingProduct hn d w).ring U :=
  (GradedRingDiagram.Map.fst (chartDiagram hn d w) (chartDiagram hn d w)).app U

/-- The pullback of functions of the second factor. -/
abbrev rightFun (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    chartOverlap hn U.2 →ₐ[ℂ] (crossingProduct hn d w).ring U :=
  (GradedRingDiagram.Map.snd (chartDiagram hn d w) (chartDiagram hn d w)).app U

/-- The data of `E^∨ ⊗ E'` at a crossing, on the whole product. -/
abbrev twistData : (crossingProduct hn d w).Subquotient
    ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  ((dualLineData hn d w i.succ).pullbackSpan (GradedRingDiagram.Map.fst _ _)).tensorSpan
    ((lineData hn d w i.castSucc).pullbackSpan (GradedRingDiagram.Map.snd _ _))

/-- The ideal of the locus of a crossing. -/
abbrev crossingIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Ideal ((crossingProduct hn d w).ring U) :=
  locusIdeal hn hn (fun _ _ L L' => InCrossingLocus i L L') U

/-- The ideal of the diagonal. -/
abbrev diagonalIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Ideal ((crossingProduct hn d w).ring U) :=
  locusIdeal hn hn (fun _ _ M M' => M = M') U

/-- The ideal of the component over the correspondence of the cap. -/
abbrev capComponentIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Ideal ((crossingProduct hn d w).ring U) :=
  locusIdeal hn hn (capCrossRel N (n + 2) i) U

/-- The sum of the diagonal coordinates. -/
def diagSum (R : Type) [CommRing R] {κ : Type} [Fintype κ] : (κ × κ → R) →ₗ[R] R :=
  ∑ p, LinearMap.proj (p, p)

theorem diagSum_apply {R : Type} [CommRing R] {κ : Type} [Fintype κ] (v : κ × κ → R) :
    diagSum R v = ∑ p, v (p, p) := by
  simp [diagSum]

/-- The sum of the diagonal coordinates on products of spans. -/
theorem diagSum_mem_of_product {R : Type} [CommRing R] {κ : Type} [Fintype κ] {A B : Set (κ → R)}
    {I : Ideal R} (h : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b ∈ I) {v : κ × κ → R}
    (hv : v ∈ Subquotient.productSubmodule (Submodule.span R A) (Submodule.span R B)) :
    diagSum R v ∈ I := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hv
    rw [diagSum_apply]
    show a ⬝ᵥ b ∈ I
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb => exact h a ha b hb
      | zero => rw [dotProduct_zero]; exact zero_mem I
      | add x y _ _ hx hy => rw [dotProduct_add]; exact add_mem hx hy
      | smul r x _ hx => rw [dotProduct_smul]; exact Ideal.mul_mem_left _ r hx
    | zero => rw [zero_dotProduct]; exact zero_mem I
    | add x y _ _ hx hy => rw [add_dotProduct]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_dotProduct]; exact Ideal.mul_mem_left _ r hx
  | zero => rw [map_zero]; exact zero_mem I
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Ideal.mul_mem_left _ r hx

/-- A form vanishing on the smaller member is a multiple of that of a basis of the step, up to one
vanishing on the larger member. -/
theorem Chain.IsStepBasis.sub_smul_mem_annihilator {A : Type} [CommRing A] {m k : ℕ}
    {L : Chain A N m} {c e v : Fin 2 × Fin N → A} (h : IsStepBasis L k c e)
    (hv : v ∈ annihilatorVectors (L.member k)) :
    v - (e ⬝ᵥ v) • c ∈ annihilatorVectors (L.member (k + 1)) := fun x hx => by
  show (v - (e ⬝ᵥ v) • c) ⬝ᵥ x = 0
  have h0 : v ⬝ᵥ (x - (c ⬝ᵥ x) • e) = 0 := hv _ (h.2.2.2 x hx)
  rw [dotProduct_sub, dotProduct_smul, dotProduct_comm v e, smul_eq_mul, sub_eq_zero] at h0
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, h0, sub_eq_zero]
  exact mul_comm _ _

section Bases

variable {U : ChartSet (n + 2) × ChartSet (n + 2)}

/-- Homogeneous bases of the steps after and before the changed member, in the two factors. -/
structure IsCrossingBasis (U : ChartSet (n + 2) × ChartSet (n + 2))
    (c e : Fin 2 × Fin N → chartOverlap hn U.1) (c' e' : Fin 2 × Fin N → chartOverlap hn U.2)
    (η η' : ℤ) : Prop where
  basis : IsStepBasis (chartChain hn U.1) (i + 1) c e
  basis' : IsStepBasis (chartChain hn U.2) i c' e'
  vec : IsHomogeneous (X := chartDiagram hn d w) (torusWeight d w) η e
  form : IsHomogeneous (X := chartDiagram hn d w) (fun p => -torusWeight d w p) (-η) c
  vec' : IsHomogeneous (X := chartDiagram hn d w) (torusWeight d w) η' e'
  form' : IsHomogeneous (X := chartDiagram hn d w) (fun p => -torusWeight d w p) (-η') c'

/-- Bases exist on every product of intersections of charts. -/
theorem exists_isCrossingBasis (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    ∃ c e c' e' η η', IsCrossingBasis hn d w i U c e c' e' η η' := by
  obtain ⟨c, e, η, h₁, h₂, h₃⟩ := exists_isStepBasis_homogeneous hn d w U.1
    (show (i : ℕ) + 1 < n + 2 by omega)
  obtain ⟨c', e', η', h₄, h₅, h₆⟩ := exists_isStepBasis_homogeneous hn d w U.2
    (show (i : ℕ) < n + 2 by omega)
  exact ⟨c, e, c', e', η, η', h₁, h₄, h₂, h₃, h₅, h₆⟩

variable (U) in
/-- The generator `c ⊗ e'`. -/
def crossingGen (c : Fin 2 × Fin N → chartOverlap hn U.1)
    (e' : Fin 2 × Fin N → chartOverlap hn U.2) :
    (Fin 2 × Fin N) × Fin 2 × Fin N → (crossingProduct hn d w).ring U :=
  fun p => leftFun hn d w U (c p.1) *
    rightFun hn d w U (e' p.2)

variable (U) in
/-- The factor `s` cutting out the diagonal. -/
def diagonalFactor (c : Fin 2 × Fin N → chartOverlap hn U.1)
    (e' : Fin 2 × Fin N → chartOverlap hn U.2) : (crossingProduct hn d w).ring U :=
  (leftFun hn d w U ∘ c) ⬝ᵥ (rightFun hn d w U ∘ e')

variable (U) in
/-- The factor `q` cutting out the part over the correspondence of the cap. -/
def capFactor (c' : Fin 2 × Fin N → chartOverlap hn U.2)
    (e : Fin 2 × Fin N → chartOverlap hn U.1) : (crossingProduct hn d w).ring U :=
  (rightFun hn d w U ∘ c') ⬝ᵥ
    shift _ N (leftFun hn d w U ∘ e)

/-- The pairing of two products. -/
theorem dotProduct_prod_mul {R κ μ : Type} [CommRing R] [Fintype κ] [Fintype μ] (a a₁ : κ → R)
    (b b₁ : μ → R) : (fun p : κ × μ => a p.1 * b p.2) ⬝ᵥ (fun p => a₁ p.1 * b₁ p.2) =
      (a ⬝ᵥ a₁) * (b ⬝ᵥ b₁) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]

/-- The pairing of two generators. -/
theorem dotProduct_crossingGen (a a₁ : Fin 2 × Fin N → chartOverlap hn U.1)
    (b b₁ : Fin 2 × Fin N → chartOverlap hn U.2) :
    crossingGen hn d w U a b ⬝ᵥ crossingGen hn d w U a₁ b₁ =
      ((leftFun hn d w U ∘ a) ⬝ᵥ
          (leftFun hn d w U ∘ a₁)) *
        ((rightFun hn d w U ∘ b) ⬝ᵥ (rightFun hn d w U ∘ b₁)) :=
  dotProduct_prod_mul (R := (crossingProduct hn d w).ring U)
    (leftFun hn d w U ∘ a) (leftFun hn d w U ∘ a₁)
    (rightFun hn d w U ∘ b) (rightFun hn d w U ∘ b₁)

namespace IsCrossingBasis

variable {c e : Fin 2 × Fin N → chartOverlap hn U.1}
  {c' e' : Fin 2 × Fin N → chartOverlap hn U.2} {η η' : ℤ}
  (h : IsCrossingBasis hn d w i U c e c' e' η η')
include h

/-- Bases restrict. -/
theorem res {V : ChartSet (n + 2) × ChartSet (n + 2)} (hUV : U ≤ V) :
    IsCrossingBasis hn d w i V (chartRes hn hUV.1 ∘ c) (chartRes hn hUV.1 ∘ e)
      (chartRes hn hUV.2 ∘ c') (chartRes hn hUV.2 ∘ e') η η' where
  basis := map_chartRes hn hUV.1 ▸ h.basis.map (chartRes hn hUV.1).toRingHom
  basis' := map_chartRes hn hUV.2 ▸ h.basis'.map (chartRes hn hUV.2).toRingHom
  vec := fun p => res_mem_piece (X := chartDiagram hn d w) hUV.1 (h.vec p)
  form := fun p => res_mem_piece (X := chartDiagram hn d w) hUV.1 (h.form p)
  vec' := fun p => res_mem_piece (X := chartDiagram hn d w) hUV.2 (h.vec' p)
  form' := fun p => res_mem_piece (X := chartDiagram hn d w) hUV.2 (h.form' p)

/-- The dual bundle of the first factor. -/
theorem isTrivialisedBy_dual :
    (dualLineData hn d w i.succ).IsTrivialisedBy U.1 c e (-η) where
  mem_num := fun v hv => h.basis.2.2.1 v hv
  isHomogeneous := h.form
  isHomogeneous_form := fun p => by
    simpa [dualLineData, Subquotient.exp] using h.vec p
  dot_eq_one := (dotProduct_comm e c).trans h.basis.2.1
  dot_den := fun v hv => (dotProduct_comm e v).trans (hv e h.basis.1)
  sub_mem := fun v hv => h.basis.sub_smul_mem_annihilator hv

/-- The bundle of the second factor. -/
theorem isTrivialisedBy_line :
    (lineData hn d w i.castSucc).IsTrivialisedBy U.2 e' c' η' where
  mem_num := h.basis'.1
  isHomogeneous := h.vec'
  isHomogeneous_form := h.form'
  dot_eq_one := h.basis'.2.1
  dot_den := h.basis'.2.2.1
  sub_mem := h.basis'.2.2.2

/-- **`E^∨ ⊗ E'` is trivialised by `c ⊗ e'`.** -/
theorem isTrivialisedBy :
    (twistData hn d w i).IsTrivialisedBy U (crossingGen hn d w U c e') (crossingGen hn d w U e c')
      (-η + η') :=
  (h.isTrivialisedBy_dual.pullback (GradedRingDiagram.Map.fst _ _)).tensor
    (h.isTrivialisedBy_line.pullback (GradedRingDiagram.Map.snd _ _))

/-- The weight of `s`. -/
theorem diagonalFactor_mem_piece : diagonalFactor hn d w U c e' ∈
    ((chartDiagram hn d w).prod (chartDiagram hn d w)).piece U (-η + η') := by
  unfold diagonalFactor dotProduct
  refine sum_mem fun p _ => ?_
  have := h.isTrivialisedBy.isHomogeneous (p, p)
  rwa [show (twistData hn d w i).exp (p, p) = 0 from neg_add_cancel _, sub_zero] at this

/-- The weight of `q`. -/
theorem capFactor_mem_piece : capFactor hn d w U c' e ∈
    ((chartDiagram hn d w).prod (chartDiagram hn d w)).piece U (η - d - η') := by
  unfold capFactor dotProduct
  refine sum_mem fun p _ => ?_
  show rightFun hn d w U (c' p) * shift _ N _ p ∈ _
  by_cases hp : (p.2 : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ _ _ hp]
    have h1 := (GradedRingDiagram.Map.snd (chartDiagram hn d w) (chartDiagram hn d w)).app_mem_piece
      (U := U) (h.form' p)
    have h2 := (GradedRingDiagram.Map.fst (chartDiagram hn d w) (chartDiagram hn d w)).app_mem_piece
      (U := U) (h.vec (p.1, ⟨p.2 + 1, hp⟩))
    rw [show η - d - η' = (-η' - -torusWeight d w p) +
        (η - torusWeight d w (p.1, (⟨p.2 + 1, hp⟩ : Fin N))) by
      simp only [torusWeight]; push_cast; ring]
    exact mul_mem_piece (X := (chartDiagram hn d w).prod (chartDiagram hn d w)) h1 h2
  · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt hp), mul_zero]
    exact zero_mem _

/-- **The ideals of the locus and of its components.** -/
theorem isCrossingIdeals :
    IsCrossingIdeals (i : ℕ)
      ((chartChain hn U.1).map (leftFun hn d w U).toRingHom)
      ((chartChain hn U.2).map (rightFun hn d w U).toRingHom)
      (crossingIdeal hn d w i U) (diagonalIdeal hn d w U) (capComponentIdeal hn d w i U)
      (leftFun hn d w U ∘ c)
      (leftFun hn d w U ∘ e)
      (rightFun hn d w U ∘ c') (rightFun hn d w U ∘ e') where
  index := by omega
  basis := h.basis.map _
  basis' := h.basis'.map _
  mem_cross x := by
    simp only [Chain.map_map]
    rfl
  mem_diag x := by
    simp only [Chain.map_map]
    rfl
  mem_cap x := by
    simp only [Chain.map_map]
    exact ⟨fun hx A _ _ φ h₁ h₂ => hx A φ ⟨h₁, h₂⟩, fun hx A _ _ φ h => hx A φ h.1 h.2⟩
  exists_isLocusRing := by
    obtain ⟨K, L, hB, hK, hL⟩ := exists_isLocusRing_locusIdeal (ha := hn) (hb := hn)
      (Rel := fun _ _ L L' => InCrossingLocus i L L')
      (fun _ _ K L s t hs ht => exists_ideal_crossRel i hs ht) U
    obtain ⟨v, hv⟩ := U.1.2
    refine ⟨chartFrames hn U.1, chartFrames hn U.2, _, hn,
      Finset.mem_image_of_mem (wordFrame hn) hv, U.2.2.image _, ?_⟩
    rw [Chain.map_map, Chain.map_map]
    exact (hK ▸ hL ▸ hB : _)

/-- **The trace of a section of `E^∨ ⊗ E'` is `s` times its value.** -/
theorem diagSum_sub_mem
    {v : (Fin 2 × Fin N) × Fin 2 × Fin N → (crossingProduct hn d w).ring U}
    (hv : v ∈ (twistData hn d w i).num U) :
    diagSum _ v - (crossingGen hn d w U e c' ⬝ᵥ v) * diagonalFactor hn d w U c e' ∈
      crossingIdeal hn d w i U := by
  have h0 := h.isTrivialisedBy.sub_mem v hv
  rw [show diagonalFactor hn d w U c e' = diagSum _ (crossingGen hn d w U c e') from
    (diagSum_apply (crossingGen hn d w U c e')).symm, ← smul_eq_mul, ← map_smul, ← map_sub]
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h0
  refine Eq.mp (congrArg (fun u => diagSum _ u ∈ crossingIdeal hn d w i U) hab) ?_
  refine Eq.mp (congrArg (· ∈ crossingIdeal hn d w i U) (map_add (diagSum _) a b).symm) ?_
  have key : ∀ {k l : ℕ}, l ≤ (i : ℕ) + 1 → ((k = i + 2) ∨ (l = i ∧ k = i + 1)) →
      ∀ a ∈ (leftFun hn d w U ∘ ·) ''
          (annihilatorVectors ((chartChain hn U.1).member k) :
            Set (Fin 2 × Fin N → chartOverlap hn U.1)),
        ∀ b ∈ (rightFun hn d w U ∘ ·) ''
            ((chartChain hn U.2).member l : Set (Fin 2 × Fin N → chartOverlap hn U.2)),
          a ⬝ᵥ b ∈ crossingIdeal hn d w i U := by
    rintro k l hl hkl _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ A _ _ φ hφ
    replace hφ : CrossRel i ((chartChain hn U.1).map (φ.comp (leftFun hn d w U)).toRingHom)
        ((chartChain hn U.2).map (φ.comp (rightFun hn d w U)).toRingHom) := hφ
    refine (φ.toRingHom.map_dotProduct _ _).trans ?_
    have ha' := comp_mem_annihilatorVectors
      (φ.comp (leftFun hn d w U)).toRingHom ha
    rw [← member_map] at ha'
    refine ha' _ ?_
    have hb' := Submodule.comp_mem_coordMap
      (f := (φ.comp (rightFun hn d w U)).toRingHom) hb
    rw [← member_map] at hb'
    rcases hkl with rfl | ⟨rfl, rfl⟩
    · rw [hφ (i + 2) (by omega) (by omega)]
      exact Chain.member_mono _ (by omega) hb'
    · rw [← hφ i (by omega) (by omega)] at hb'
      exact Chain.member_mono _ i.1.le_succ hb'
  refine add_mem (diagSum_mem_of_product ?_ ha) (diagSum_mem_of_product ?_ hb)
  · exact key (k := i + 2) (l := i + 1) le_rfl (Or.inl rfl)
  · exact key (k := i + 1) (l := i) (Nat.le_succ _) (Or.inr ⟨rfl, rfl⟩)

/-- **The section `q (c ⊗ e')` does not depend on the bases.** -/
theorem dot_capFactor_sub_mem {c₁ e₁ : Fin 2 × Fin N → chartOverlap hn U.1}
    {c₁' e₁' : Fin 2 × Fin N → chartOverlap hn U.2} {η₁ η₁' : ℤ}
    (h₁ : IsCrossingBasis hn d w i U c₁ e₁ c₁' e₁' η₁ η₁') :
    crossingGen hn d w U e c' ⬝ᵥ (capFactor hn d w U c₁' e₁ • crossingGen hn d w U c₁ e₁') -
      capFactor hn d w U c' e ∈ crossingIdeal hn d w i U := by
  rw [dotProduct_smul, smul_eq_mul, dotProduct_crossingGen, dotProduct_comm _ (_ ∘ c₁)]
  refine Eq.mp (congrArg (fun z => z - _ ∈ crossingIdeal hn d w i U) ?_)
    (h.isCrossingIdeals.capFactor_eq (h₁.basis.map _) (h₁.basis'.map _))
  exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

end IsCrossingBasis

end Bases

end CautisKamnitzer

end
