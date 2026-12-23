import Canon.FurtherTheory.GraphHQFT.AnomalyFree
import Canon.Lemmas.DefectTQFT.GModular.Anomaly
import Canon.Lemmas.FurtherTheory.CrossedRibbon.GaussSum
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Modular
import Canon.Lemmas.FurtherTheory.GraphHQFT.CanonicalRank
import Canon.Lemmas.FurtherTheory.GraphHQFT.Lines
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernaryLines
import Canon.TensorCat.GRibbon.Sanity

/-!
# Tests for anomaly free modular categories and their canonical rank

* Vector spaces graded by a finite abelian group, with the braiding scalars `c(a, b)`, are anomaly
  free exactly when they are modular and the sums of the `c(a, a)` and of their inverses over the
  kernel of the grading are equal; the canonical rank is this sum.
* The toric code has canonical rank `2`, and super vector spaces graded by parity have `1`, as do
  the lines of a group, which have no direct sums.
* Non-examples: the semion category and the lines of order three have different sums; super vector
  spaces with the symmetric braiding have equal sums, but they are not modular, and the integral
  lines with a pivotal structure that is not spherical are not ribbon.
* Every set of representatives gives the canonical rank, with both signs.  Its square is the
  dimension of the neutral component.
-/

namespace FurtherTheory.AnomalyFreeSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim)

universe w w' v u

section VecG

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type w} [Field k] {A : Type u} [CommGroup A]
  (ζ : mulAbelianCocycles₃ A kˣ) {Z : Type w'} [CommGroup Z] (φ : A →* Z)

/-- Graded vector spaces are anomaly free exactly when they are modular and the two sums of the
scalars `c(a, a)` and of their inverses over the kernel of the grading are equal. -/
theorem isAnomalyFree_vecG_iff [Fintype {g : A // φ g = 1}] :
    IsAnomalyFree (crossedOfHom ζ φ) ↔ (crossedOfHom ζ φ).IsGModular ∧
      ∑ a : {g : A // φ g = 1}, (ζ.1.2 a.1 a.1 : k) =
        ∑ a : {g : A // φ g = 1}, (((ζ.1.2 a.1 a.1)⁻¹ : kˣ) : k) := by
  constructor
  · intro h
    have hm := h.isModularGraded
    obtain ⟨n, I, hI⟩ := hm.isFusionGraded.exists_representativeSet
    refine ⟨isGModular_iff.2 ⟨inferInstance, hm⟩, ?_⟩
    have h₁ := neutralGaussSum_vecG ζ φ (hI.isRepresentativeSimples 1)
    rw [← h₁.1, ← h₁.2]
    exact h.neutralGaussSum_eq (hI.isRepresentativeSimples 1)
  · rintro ⟨h, he⟩
    refine ⟨h.isModularGraded, fun hI => ?_⟩
    rwa [(neutralGaussSum_vecG ζ φ hI).1, (neutralGaussSum_vecG ζ φ hI).2]

/-- The canonical rank of graded vector spaces is the sum of the scalars `c(a, a)` over the kernel
of the grading. -/
theorem canonicalRank_vecG (h : IsAnomalyFree (crossedOfHom ζ φ)) [Fintype {g : A // φ g = 1}] :
    h.canonicalRank = ∑ a : {g : A // φ g = 1}, (ζ.1.2 a.1 a.1 : k) := by
  obtain ⟨n, I, hI⟩ := h.isModularGraded.isFusionGraded.exists_representativeSet
  exact (h.neutralGaussSum_eq_canonicalRank (hI.isRepresentativeSimples 1) true).symm.trans
    (neutralGaussSum_vecG ζ φ (hI.isRepresentativeSimples 1)).1

end VecG

section Examples

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The toric code is anomaly free, and its canonical rank is `2`. -/
theorem canonicalRank_toric : ∃ h : IsAnomalyFree (crossedOfHom (ofBicharacter
      (fun a b : ℤˣ × ℤˣ => PointedSkel.signTwist ℚ (-1) a.1 b.2)
      (fun a b d => PointedSkel.signTwist_mul_left ℚ (-1) a.1 b.1 d.2)
      (fun a b d => PointedSkel.signTwist_mul_right ℚ (-1) a.1 b.2 d.2))
      (1 : ℤˣ × ℤˣ →* Unit)), h.canonicalRank = 2 := by
  have : Fintype {g : ℤˣ × ℤˣ // (1 : ℤˣ × ℤˣ →* Unit) g = 1} := Fintype.ofFinite _
  have h₁ : ∑ a : ℤˣ × ℤˣ, (PointedSkel.signTwist ℚ (-1) a.1 a.2 : ℚ) = 2 := by
    simp [Fintype.sum_prod_type, UnitsInt.univ, PointedSkel.signTwist, PointedSkel.signTwistInt]
    norm_num
  have h₂ : ∑ a : ℤˣ × ℤˣ, (((PointedSkel.signTwist ℚ (-1) a.1 a.2)⁻¹ : ℚˣ) : ℚ) = 2 := by
    simp [Fintype.sum_prod_type, UnitsInt.univ, PointedSkel.signTwist, PointedSkel.signTwistInt]
    norm_num
  have h := (isAnomalyFree_vecG_iff _ _).2 ⟨GRibbonSanity.isGModular_toric,
    ((sum_degree_one _).trans h₁).trans ((sum_degree_one _).trans h₂).symm⟩
  exact ⟨h, (canonicalRank_vecG _ _ h).trans ((sum_degree_one _).trans h₁)⟩

/-- Super vector spaces graded by parity are anomaly free, and their canonical rank is `1`. -/
theorem canonicalRank_parity : ∃ h : IsAnomalyFree
    (crossedOfHom (1 : mulAbelianCocycles₃ ℤˣ ℚˣ) (MonoidHom.id ℤˣ)), h.canonicalRank = 1 := by
  have : Unique {g : ℤˣ // (MonoidHom.id ℤˣ) g = 1} :=
    ⟨⟨⟨1, rfl⟩⟩, fun a => Subtype.ext a.2⟩
  have h := (isAnomalyFree_vecG_iff (1 : mulAbelianCocycles₃ ℤˣ ℚˣ) (MonoidHom.id ℤˣ)).2
    ⟨GRibbonSanity.isGModular_parity, by simp⟩
  exact ⟨h, (canonicalRank_vecG _ _ h).trans (by simp)⟩

/-- The lines of a group, graded by the group and permuted by conjugation, are anomaly free of
canonical rank `1`, although two of them have no direct sum. -/
theorem canonicalRank_conj (k : Type) [Field k] (G : Type) [Group G] :
    letI := PointedSkel.charPivotal (1 : G →* kˣ)
    ∃ h : IsAnomalyFree (PointedSkel.crossed (MonoidHom.id G) MulAut.conj (fun _ _ => (1 : kˣ))
      (fun _ _ => rfl) (fun a b => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      fun _ _ _ => rfl), h.canonicalRank = 1 :=
  ⟨isAnomalyFree_conjLines k G, canonicalRank_conjLines _⟩

/-- The semion category is modular, but not anomaly free: its sums are `1 + i` and `1 - i`. -/
theorem not_isAnomalyFree_semion : ∃ (ξ : ℂˣ) (h₁ : ξ ^ (2 * 2) = 1), (ξ : ℂ) = Complex.I ∧
    (crossedOfHom (cyclic (n := 2) ξ h₁ h₁) (1 : Multiplicative (ZMod 2) →* Unit)).IsGModular ∧
    ¬ IsAnomalyFree
      (crossedOfHom (cyclic (n := 2) ξ h₁ h₁) (1 : Multiplicative (ZMod 2) →* Unit)) := by
  obtain ⟨ξ, h₁, hξ, h⟩ := GRibbonSanity.isGModular_semion
  refine ⟨ξ, h₁, hξ, h, fun H => ?_⟩
  have : Fintype {g : Multiplicative (ZMod 2) //
      (1 : Multiplicative (ZMod 2) →* Unit) g = 1} := Fintype.ofFinite _
  have e := ((isAnomalyFree_vecG_iff _ _).1 H).2
  have e₁ : ∑ a : Multiplicative (ZMod 2), ((cyclicBraid ξ a a : ℂˣ) : ℂ) =
      ∑ a : Multiplicative (ZMod 2), (((cyclicBraid ξ a a)⁻¹ : ℂˣ) : ℂ) :=
    (sum_degree_one fun a => ((cyclicBraid ξ a a : ℂˣ) : ℂ)).symm.trans (e.trans
      (sum_degree_one fun a => (((cyclicBraid ξ a a)⁻¹ : ℂˣ) : ℂ)))
  have e₂ : (ξ : ℂ) = ((ξ⁻¹ : ℂˣ) : ℂ) := by
    have e₃ : ∑ a : Fin 2, ((ξ ^ (a.val * a.val) : ℂˣ) : ℂ) =
      ∑ a : Fin 2, (((ξ ^ (a.val * a.val))⁻¹ : ℂˣ) : ℂ) := e₁
    simpa [Fin.sum_univ_two] using e₃
  rw [Units.val_inv_eq_inv_val, hξ, Complex.inv_I] at e₂
  exact Complex.I_ne_zero (self_eq_neg.1 e₂)

/-- Graded lines of order three are modular, but not anomaly free: their sums are `± i √3`. -/
theorem not_isAnomalyFree_ternary : ShortProofs.SurgeryTernary.ternary.IsGModular ∧
    ¬ IsAnomalyFree ShortProofs.SurgeryTernary.ternary := by
  refine ⟨ShortProofs.SurgeryTernary.isGModular_ternary, fun h => ?_⟩
  obtain ⟨n, I, hI⟩ := h.isModularGraded.isFusionGraded.exists_representativeSet
  have e := ShortProofs.SurgeryTernary.neutralGaussSum_ternary (hI.isRepresentativeSimples 1)
  have e' := (e.1.symm.trans (h.neutralGaussSum_eq (hI.isRepresentativeSimples 1))).trans e.2
  have h₀ : ShortProofs.SurgeryTernary.root ≠ 0 := by
    intro h₀
    have := ShortProofs.SurgeryTernary.root_sq
    rw [h₀] at this
    norm_num at this
  exact mul_ne_zero Complex.I_ne_zero h₀ (self_eq_neg.1 e')

/-- The integral lines graded by themselves, with the pivotal structure of weights `2 ^ a`, are not
anomaly free: they are not ribbon, although their neutral component is modular with equal sums. -/
theorem not_isAnomalyFree_two :
    ¬ (letI := PointedSkel.charPivotal (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))
    IsAnomalyFree (BraidedGCrossed.SelfGraded.selfGraded ℚ (Multiplicative ℤ))) := fun h => by
  let := PointedSkel.charPivotal (k := ℚ) (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))
  exact GRibbonSanity.not_isGRibbon_two rfl h.isModularGraded.isGRibbon

/-- Super vector spaces with the symmetric braiding have equal sums, but they are not modular. -/
theorem not_isAnomalyFree_symmetric :
    ¬ IsAnomalyFree (crossedOfHom (1 : mulAbelianCocycles₃ ℤˣ ℚˣ) (1 : ℤˣ →* Unit)) := fun h =>
  GRibbonSanity.not_isGModular_symmetric
    (isGModular_iff.2 ⟨inferInstance, h.isModularGraded⟩)

end Examples

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} (h : IsAnomalyFree S) {n : ℕ} {I : Fin n → C}

/-- Both sums over every set of representatives are the canonical rank. -/
theorem neutralGaussSum_eq (hI : S.grading.IsRepresentativeSimples k 1 I) (positive : Bool) :
    neutralGaussSum S I hI.mem positive = h.canonicalRank :=
  h.neutralGaussSum_eq_canonicalRank hI positive

/-- The canonical rank is a square root of the dimension of the neutral component, and not `0`. -/
theorem canonicalRank_sq [IsAlgClosed k] [HasFiniteBiproducts C]
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    h.canonicalRank ^ 2 = ∑ i, scalarDim k (I i) ^ 2 ∧ h.canonicalRank ≠ 0 := by
  have := S.grading.monoidalPreadditive
  have := h.isModularGraded.isFusionGraded.linear
  obtain ⟨e, h₀⟩ := GModular.sum_mul_sum_curl h.isModularGraded.isGModular hI
  have e' : h.canonicalRank * h.canonicalRank = ∑ i, scalarDim k (I i) ^ 2 := by
    rw [← e]
    exact congrArg₂ (· * ·) (neutralGaussSum_eq h hI true).symm (neutralGaussSum_eq h hI false).symm
  exact ⟨(sq _).trans e', fun h₁ => h₀ (by rw [← e', h₁, mul_zero])⟩

end General

end FurtherTheory.AnomalyFreeSanity
