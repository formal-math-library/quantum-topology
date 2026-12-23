import Canon.FurtherTheory.LagrangianFloer.SpinLagrangian
import Canon.Lemmas.Checks.CanonicalRoot.HolomorphicStructure
import Canon.Lemmas.FurtherTheory.LagrangianFloer.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LagrangianSubspace
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LinearLagrangian
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ProjectiveSpace
import Canon.Models.FurtherTheory.LagrangianFloer.GraphLagrangian
import Canon.Models.FurtherTheory.LagrangianFloer.ProjectiveRoot
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for complex Lagrangians with spin structures

Square roots of the canonical bundle: the squaring map of each line is onto the forms of top degree
and identifies opposite elements only.  The elements with a given volume form as their square are a
double cover.  Sections with holomorphic squares are the frames of a holomorphic structure.  The
vector space has exactly one square root and the punctured line has two different ones.  Projective
spaces have them exactly in odd dimensions and dimension zero, and in positive dimensions these line
bundles are not trivial.

Lagrangians: a linear subspace of half the dimension is a Lagrangian exactly when the symplectic form
vanishes on it, and a graph in the cotangent bundle of `ℂⁿ` exactly when it is the graph of a closed
one-form.  The tangent spaces of Lagrangians are their own orthogonal complements.  The cusp
`p² = q³` is no Lagrangian, since it is no submanifold, and no projective space of even positive
dimension is one, since it has no spin structure.
-/

namespace FurtherTheory.LagrangianFloer.SpinLagrangianTests

open Bundle Topology Set Function FurtherTheory.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

/-- **No spin structure**: the canonical bundle of a projective space of even positive dimension has
no square root. -/
theorem isEmpty_canonicalRoot_projectiveSpace {n : ℕ} (hn : Even n) (h0 : n ≠ 0) :
    IsEmpty (CanonicalRoot n (ProjectiveSpace n)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨fun S => ?_⟩
  have hu : ∀ z : {z : ℂ // z ≠ 0}, (Pi.single (0 : Fin (n + 1)) (z : ℂ) : Fin (n + 1) → ℂ) 0 ≠ 0 :=
    fun z => by simpa using z.2
  have hc : Continuous fun z : {z : ℂ // z ≠ 0} =>
      (Pi.single (0 : Fin (n + 1)) (z : ℂ) : Fin (n + 1) → ℂ) :=
    (continuous_single (A := fun _ : Fin (n + 1) => ℂ) 0).comp continuous_subtype_val
  obtain ⟨g, hg, h⟩ := S.exists_sq_eq_det (ProjectiveSpace.contMDiff_point 0)
    (ProjectiveSpace.injective_mfderiv_point 0) (ProjectiveSpace.contMDiff_point 1)
    (ProjectiveSpace.injective_mfderiv_point 1) hc
    (continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
      (ProjectiveSpace.differentiableAt_change (hu z)).continuousAt hc.continuousAt)
    (fun z => (ProjectiveSpace.point_change (hu z)).symm)
    fun z v => ProjectiveSpace.mfderiv_point (hu z) v
  refine not_sq_eq_zpow hg (m := -(n + 2)) ?_ (neg_ne_zero.2 one_ne_zero) fun z =>
    (h z).trans (ProjectiveSpace.det_fderiv_change n z.2)
  obtain ⟨k, hk⟩ := hn
  exact ⟨-k - 1, by omega⟩

/-- **Spin structures on projective spaces** exist exactly in odd dimensions and on the point. -/
theorem nonempty_canonicalRoot_projectiveSpace_iff {n : ℕ} :
    Nonempty (CanonicalRoot n (ProjectiveSpace n)) ↔ n = 0 ∨ Odd n := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun h0 => Nat.not_even_iff_odd.1 fun hn =>
    (isEmpty_canonicalRoot_projectiveSpace hn h0).false h.some, ?_⟩
  rintro (h | ⟨k, hk⟩)
  · exact ⟨ProjectiveSpace.spinStructure (m := 0) (.inr h)⟩
  · exact ⟨ProjectiveSpace.spinStructure (m := k + 1) (.inl (by omega))⟩

/-! ### Square roots -/

section Root

variable {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L]
  [IsManifold 𝓘(ℂ, Coord n) ω L] (S : CanonicalRoot n L)

/-- The square of zero is zero. -/
theorem square_zero (x : L) : S.square x 0 = 0 := by
  have h := S.square_smul x 0 0
  rw [zero_smul, zero_pow two_ne_zero] at h
  exact h.trans (zero_smul ℂ (S.square x 0))

/-- Two elements of a line have the same square exactly when they differ by a sign. -/
theorem square_eq_square_iff (x : L) (s t : S.fibre x) :
    S.square x s = S.square x t ↔ s = t ∨ s = -t := by
  by_cases ht : t = 0
  · subst ht
    rw [neg_zero, or_self, square_zero]
    exact ⟨fun h => by_contra fun hs => S.square_ne_zero x s hs h, fun h => by rw [h, square_zero]⟩
  · obtain ⟨c, rfl⟩ : ∃ c : ℂ, c • t = s := ⟨_, lineRatio_smul_self s ht⟩
    rw [S.square_smul]
    have hq : S.square x t (Pi.basisFun ℂ (Fin n)) ≠ 0 :=
      alternating_basis_ne_zero (S.square_ne_zero x t ht) _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : c ^ 2 * S.square x t (Pi.basisFun ℂ (Fin n)) =
          1 * S.square x t (Pi.basisFun ℂ (Fin n)) := (congrArg (fun α : TangentSpace 𝓘(ℂ, Coord n) x
            [⋀^Fin n]→L[ℂ] ℂ => α (Pi.basisFun ℂ (Fin n))) h).trans (one_mul _).symm
      rcases sq_eq_one_iff.1 (mul_right_cancel₀ hq h1) with rfl | rfl
      · exact .inl (one_smul ℂ t)
      · exact .inr (neg_one_smul ℂ t)
    · have h1 : c ^ 2 = 1 := by
        rcases h with h | h
        · rw [smul_left_injective ℂ ht (h.trans (one_smul ℂ t).symm), one_pow]
        · rw [smul_left_injective ℂ ht (h.trans (neg_one_smul ℂ t).symm), neg_one_sq]
      rw [h1]
      exact one_smul ℂ (S.square x t)

/-- Every form of top degree on a tangent space is a square. -/
theorem exists_square_eq (x : L) (α : TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ) :
    ∃ s, S.square x s = α := by
  obtain ⟨t, U, -, hx, h⟩ := exists_section S.fibre x
  have hq : S.square x (t x) (Pi.basisFun ℂ (Fin n)) ≠ 0 :=
    alternating_basis_ne_zero (S.square_ne_zero x _ (h x hx).1) _
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (α (Pi.basisFun ℂ (Fin n)) /
    S.square x (t x) (Pi.basisFun ℂ (Fin n))) two_pos
  refine ⟨c • t x, ContinuousAlternatingMap.ext fun v => ?_⟩
  rw [S.square_smul, hc]
  show _ / _ * S.square x (t x) v = α v
  rw [div_mul_eq_mul_div, div_eq_iff hq]
  exact (alternating_mul_comm α (S.square x (t x)) v _).symm

/-- The elements with a given volume form as their square are a double cover of the manifold. -/
theorem isDoubleCovering_square_eq {η : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ}
    (h : IsVolumeForm η) : IsDoubleCovering fun w : {w : TotalSpace ℂ S.fibre //
      S.square w.proj w.snd = η w.proj} => w.1.proj :=
  SkeinFloer.isDoubleCovering_square_eq h S

/-- Let a section have the square `η`.  There is one with the square `f η` exactly when `f` has a
continuous square root. -/
theorem exists_section_smul_iff {η : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ}
    (h0 : ∀ x, η x ≠ 0) {s : ∀ x, S.fibre x} (hs : Continuous fun x => TotalSpace.mk' ℂ x (s x))
    (hη : ∀ x, S.square x (s x) = η x) (f : L → ℂ) :
    (∃ t : ∀ x, S.fibre x, (Continuous fun x => TotalSpace.mk' ℂ x (t x)) ∧
      ∀ x, S.square x (t x) = f x • η x) ↔ ∃ g : L → ℂ, Continuous g ∧ ∀ x, g x ^ 2 = f x := by
  have hs0 : ∀ x, s x ≠ 0 := fun x hx => h0 x (by rw [← hη, hx, square_zero])
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨fun x => lineRatio S.fibre (t x) (s x), continuous_iff_continuousAt.2 fun x =>
      continuousAt_lineRatio ht.continuousAt hs.continuousAt (hs0 x), fun x => ?_⟩
    have h1 := h x
    rw [← lineRatio_smul_self (t x) (hs0 x), S.square_smul, hη] at h1
    exact mul_right_cancel₀ (alternating_basis_ne_zero (h0 x) (Pi.basisFun ℂ (Fin n)))
      (congrArg (fun α : TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ =>
        α (Pi.basisFun ℂ (Fin n))) h1)
  · rintro ⟨g, hg, h⟩
    refine ⟨fun x => g x • s x, continuous_iff_continuousAt.2 fun x =>
      continuousAt_line_smul hg.continuousAt hs.continuousAt, fun x => ?_⟩
    rw [S.square_smul, hη, h]

/-- **Holomorphic frames**: near each point there is a continuous section whose square is the form
`dz₁ ∧ … ∧ dzₙ` of the chart there. -/
theorem exists_frame (x₀ : L) : ∃ s : ∀ x, S.fibre x, ∀ᶠ x in 𝓝 x₀,
    ContinuousAt (fun y => TotalSpace.mk' ℂ y (s y)) x ∧
      S.square x (s x) = (coordVolume n).compContinuousLinearMap
        (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (chartAt (Coord n) x₀) x) :=
  exists_holomorphicFrame S x₀

/-- **Holomorphic transitions**: when the squares of two continuous sections differ by a holomorphic
function, then the sections do.  So the frames above give the holomorphic structure of the root. -/
theorem exists_contMDiffAt {s t : ∀ x, S.fibre x} {x : L}
    (hs : ContinuousAt (fun y => TotalSpace.mk' ℂ y (s y)) x)
    (ht : ContinuousAt (fun y => TotalSpace.mk' ℂ y (t y)) x) (hs0 : s x ≠ 0) (ht0 : t x ≠ 0)
    {f : L → ℂ} (hf : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ) ω f x)
    (h : ∀ᶠ y in 𝓝 x, S.square y (t y) = f y • S.square y (s y)) :
    ∃ g : L → ℂ, ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ) ω g x ∧ ∀ᶠ y in 𝓝 x, t y = g y • s y :=
  ⟨_, contMDiffAt_lineRatio S hs ht hs0 ht0 hf h, (eventually_ne_zero S hs hs0).mono fun y hy =>
    (lineRatio_smul_self (t y) hy).symm⟩

/-- **The holomorphic structure**: a square root has exactly one holomorphic structure, given by the
set of its holomorphic frames, for which the squares of these frames are holomorphic forms. -/
theorem existsUnique_isHolomorphicStructure : ∃! A : Set (Set L × ∀ x, S.fibre x),
    Checks.CanonicalRoot.IsHolomorphicStructure (n := n) A ∧ ∀ f ∈ A,
      Checks.CanonicalRoot.IsHolomorphicOn (Checks.CanonicalRoot.squareForm S f.2) f.1 :=
  Checks.CanonicalRoot.existsUnique_isHolomorphicStructure S

/-- The squares of a continuous section without zeros are a volume form. -/
theorem isVolumeForm_square {s : ∀ x, S.fibre x} (hs : Continuous fun x => TotalSpace.mk' ℂ x (s x))
    (h0 : ∀ x, s x ≠ 0) : IsVolumeForm fun x => S.square x (s x) where
  ne_zero x := S.square_ne_zero x _ (h0 x)
  continuous := by
    have h : Continuous fun p : {p : L × (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) //
        ∀ i, (p.2 i).proj = p.1} => (⟨(⟨p.1.1, s p.1.1⟩, p.1.2), p.2⟩ : {p : TotalSpace ℂ S.fibre ×
          (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj}) :=
      ((hs.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact S.continuous_square.comp h

/-- Isomorphisms of square roots: continuous families of linear maps which keep squares. -/
def Iso (S T : CanonicalRoot n L) : Prop :=
  ∃ φ : ∀ x, S.fibre x →ₗ[ℂ] T.fibre x, (Continuous fun p : TotalSpace ℂ S.fibre =>
    (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace ℂ T.fibre)) ∧ ∀ x s, T.square x (φ x s) = S.square x s

/-- Square roots with sections of equal squares are isomorphic. -/
theorem iso_of_sections {S T : CanonicalRoot n L} {s : ∀ x, S.fibre x} {t : ∀ x, T.fibre x}
    (hs : Continuous fun x => TotalSpace.mk' ℂ x (s x)) (hs0 : ∀ x, s x ≠ 0)
    (ht : Continuous fun x => TotalSpace.mk' ℂ x (t x)) (h : ∀ x, S.square x (s x) = T.square x (t x)) :
    Iso S T := by
  have hφ : ∀ x (u : S.fibre x), lineHom S.fibre T.fibre (s x) (t x) u =
      lineRatio S.fibre u (s x) • t x := fun x u => by
    conv_lhs => rw [← lineRatio_smul_self u (hs0 x)]
    rw [map_smul, lineHom_apply (hs0 x)]
  refine ⟨fun x => (lineHom S.fibre T.fibre (s x) (t x)).toLinearMap,
    continuous_iff_continuousAt.2 fun p => ?_, fun x u => ?_⟩
  · have hp : Continuous fun p : TotalSpace ℂ S.fibre => p.proj := FiberBundle.continuous_proj ℂ _
    refine (continuousAt_line_smul (b := fun p : TotalSpace ℂ S.fibre => p.proj)
      (t := fun p => lineRatio S.fibre p.snd (s p.proj)) (v := fun p => t p.proj)
      (continuousAt_lineRatio continuousAt_id (hs.comp hp).continuousAt (hs0 _))
      (ht.comp hp).continuousAt).congr (.of_forall fun p => ?_)
    exact congrArg (TotalSpace.mk' ℂ p.proj) (hφ p.proj p.snd).symm
  · refine (congrArg (T.square x) (hφ x u)).trans ?_
    conv_rhs => rw [← lineRatio_smul_self u (hs0 x)]
    rw [T.square_smul, S.square_smul, h]

/-- A simply connected manifold with a volume form has at most one spin structure. -/
theorem iso_of_simplyConnected [SimplyConnectedSpace L] [LocallyPathConnectedSpace L]
    {η : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ} (h : IsVolumeForm η)
    (S T : CanonicalRoot n L) : Iso S T := by
  obtain ⟨s, hs, hs1⟩ := exists_section_square_eq h S
  obtain ⟨t, ht, ht1⟩ := exists_section_square_eq h T
  exact iso_of_sections hs (fun x hx => h.ne_zero x (by rw [← hs1, hx, square_zero])) ht
    fun x => (hs1 x).trans (ht1 x).symm

end Root

/-- **Nontrivial line bundles**: over a projective space of positive dimension every section of a
square root has a zero. -/
theorem exists_eq_zero_of_projectiveSpace {n : ℕ} (h0 : n ≠ 0)
    (S : CanonicalRoot n (ProjectiveSpace n)) {s : ∀ x, S.fibre x}
    (hs : Continuous fun x => TotalSpace.mk' ℂ x (s x)) : ∃ x, s x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact not_forall_not.1 fun h => ProjectiveSpace.not_isVolumeForm _ (isVolumeForm_square S hs h)

/-- The vector space has exactly one spin structure. -/
theorem exists_root_coord (n : ℕ) :
    ∃ S : CanonicalRoot n (Coord n), ∀ T : CanonicalRoot n (Coord n), Iso S T :=
  ⟨volumeRoot (isVolumeForm_coordVolume n), iso_of_simplyConnected (isVolumeForm_coordVolume n) _⟩

/-- The punctured line. -/
def puncturedLine : TopologicalSpace.Opens (Coord 1) :=
  ⟨{z | z 0 ≠ 0}, isOpen_ne_fun (continuous_apply 0) continuous_const⟩

/-- The multiples of the form `dz` by functions on the punctured line. -/
theorem exists_volume (f : Coord 1 → ℂ) (hf : Continuous f) (hf0 : ∀ z ∈ puncturedLine, f z ≠ 0) :
    ∃ η : ∀ x : puncturedLine, TangentSpace 𝓘(ℂ, Coord 1) x [⋀^Fin 1]→L[ℂ] ℂ, IsVolumeForm η ∧
      ∀ x v, η x v = f x.1 * (mfderiv 𝓘(ℂ, Coord 1) 𝓘(ℂ, Coord 1)
        (Subtype.val : puncturedLine → Coord 1) x (v 0) : Coord 1) 0 := by
  have hi := Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℂ, Coord 1)) (n := ω) puncturedLine
  let ζ : Coord 1 → Coord 1 [⋀^Fin 1]→ₗ[ℂ] ℂ := fun z => f z • (coordVolume 1).toAlternatingMap
  have hζ : ∀ z v, ζ z v = f z * v 0 0 := fun z v =>
    congrArg (f z * ·) (Matrix.det_fin_one (Matrix.of v))
  have hη : ContinuousOn (fun p : Coord 1 × (Fin 1 → Coord 1) => ζ p.1 p.2)
      ((puncturedLine : Set (Coord 1)) ×ˢ univ) :=
    ((hf.comp continuous_fst).mul ((coordVolume 1).cont.comp continuous_snd)).continuousOn
  refine ⟨restrictVolume hη (j := (Subtype.val : puncturedLine → Coord 1)) fun x => x.2,
    isVolumeForm_restrictVolume hη _ hi.contMDiff fun x => ?_, fun x v => hζ _ _⟩
  let D : Coord 1 →L[ℂ] Coord 1 :=
    mfderiv 𝓘(ℂ, Coord 1) 𝓘(ℂ, Coord 1) (Subtype.val : puncturedLine → Coord 1) x
  have hD : Injective D.toLinearMap := hi.isImmersion.injective_mfderiv (by simp) x
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hD fun _ => 1
  exact ⟨fun _ => v, (hζ _ _).trans_ne
    (mul_ne_zero (hf0 _ x.2) ((congrFun hv 0).trans_ne one_ne_zero))⟩

/-- The punctured line has two different spin structures. -/
theorem exists_not_iso : ∃ S T : CanonicalRoot 1 puncturedLine, ¬ Iso S T := by
  obtain ⟨η₁, h₁, e₁⟩ := exists_volume (fun _ => 1) continuous_const fun _ _ => one_ne_zero
  obtain ⟨η₂, h₂, e₂⟩ := exists_volume (fun z => z 0) (continuous_apply 0) fun _ h => h
  refine ⟨volumeRoot h₁, volumeRoot h₂, ?_⟩
  rintro ⟨φ, hφ, hq⟩
  have hc : Continuous fun x : puncturedLine => TotalSpace.mk' ℂ (E := Bundle.Trivial _ ℂ) x 1 :=
    (Bundle.Trivial.homeomorphProd _ ℂ).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hv : ∀ {η : ∀ x : puncturedLine, TangentSpace 𝓘(ℂ, Coord 1) x [⋀^Fin 1]→L[ℂ] ℂ}
      (h : IsVolumeForm η) x, (volumeRoot h).square x (1 : ℂ) = η x := fun h x =>
    (congrArg (· • _) (one_pow 2)).trans (one_smul ℂ _)
  have h2 : ∀ x, (volumeRoot h₂).square x (1 : ℂ) = x.1 0 • η₁ x := fun x =>
    (hv h₂ x).trans (ContinuousAlternatingMap.ext fun v => by
      rw [e₂]
      exact congrArg (x.1 0 * ·) ((one_mul _).symm.trans (e₁ x v).symm))
  obtain ⟨g, hg, h⟩ := (exists_section_smul_iff (volumeRoot h₂) h₁.ne_zero (hφ.comp hc)
    (fun x => (hq x _).trans (hv h₁ x)) fun x => x.1 0).1 ⟨fun _ => (1 : ℂ), hc, h2⟩
  refine not_sq_eq_zpow (g := fun z => g ⟨fun _ => z, z.2⟩) (m := 1) (hg.comp (by fun_prop))
    odd_one one_ne_zero fun z => ?_
  rw [h, one_mul, zpow_one]

/-! ### Tangent spaces -/

section Tangent

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coord n × Coord n) M]
  [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- The tangent spaces of a Lagrangian are their own orthogonal complements. -/
theorem exists_mfderiv_eq_of_orthogonal {hσ : Manifold.IsHolomorphicSymplecticForm σ}
    (L : SpinLagrangian hσ) (x : L.carrier) (w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x.1)
    (hw : ∀ v, σ x ![mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val x v, w] = 0) :
    ∃ v, mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) (Subtype.val : L.carrier → M) x v = w :=
  exists_eq_of_orthogonal (E := Coord n × Coord n) (F := Coord n) (s := σ x) (hσ.1.2 x)
    (L.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) x) (by simp [two_mul])
    (L.isotropic x) hw

end Tangent

section Submanifold

variable {n : ℕ} {σ : (x : Coord n × Coord n) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- The vectors of the tangent spaces of a Lagrangian, from a parametrisation of it with a linear
inverse. -/
theorem exists_mfderiv_eq {hσ : Manifold.IsHolomorphicSymplecticForm σ} (L : SpinLagrangian hσ)
    (r : Coord n × Coord n →L[ℂ] Coord n) {g : Coord n → Coord n × Coord n}
    (h : ∀ y ∈ L.carrier, g (r y) = y) (x : L.carrier) (hg : DifferentiableAt ℂ g (r x))
    (a : Coord n) : ∃ v, mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n)
      (Subtype.val : L.carrier → Coord n × Coord n) x v = fderiv ℂ g (r x) a := by
  have hi := L.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) x
  have hd := (L.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
  let D : Coord n →L[ℂ] Coord n × Coord n :=
    mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) (Subtype.val : L.carrier → _) x
  have h1 : HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) (fun y : L.carrier => g (r y)) x
      ((fderiv ℂ g (r x)).comp (r.comp D)) :=
    (hg.hasFDerivAt.comp x.1 r.hasFDerivAt).hasMFDerivAt.comp x hd
  have h2 : ∀ v, fderiv ℂ g (r x) (r (D v)) = D v := fun v =>
    congrArg (fun f : Coord n →L[ℂ] Coord n × Coord n => f v)
      (hasMFDerivAt_unique (h1.congr_of_eventuallyEq (.of_forall fun y => (h y y.2).symm)) hd)
  have h3 : Injective (r.comp D).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hi ?_
    have hv' : r (D v) = 0 := hv
    have hD : D v = 0 := by rw [← h2, hv', map_zero]
    exact hD.trans (map_zero D).symm
  obtain ⟨v, rfl⟩ := LinearMap.injective_iff_surjective.1 h3 a
  exact ⟨v, (h2 v).symm⟩

/-- **Linear Lagrangians**: a linear subspace of half the dimension is a Lagrangian exactly when the
symplectic form vanishes on it. -/
theorem exists_carrier_eq_range_iff {s : (Coord n × Coord n) [⋀^Fin 2]→L[ℂ] ℂ}
    (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) {e : Coord n →L[ℂ] Coord n × Coord n}
    {r : Coord n × Coord n →L[ℂ] Coord n} (h : LeftInverse r e) :
    (∃ L : SpinLagrangian (isHolomorphicSymplecticForm_const hs), L.carrier = range e) ↔
      ∀ u v, s ![e u, e v] = 0 := by
  refine ⟨?_, fun h0 => (exists_linearLagrangian hs h h0).imp fun L => And.left⟩
  rintro ⟨L, hL⟩ u v
  have hx : (0 : Coord n × Coord n) ∈ L.carrier := hL ▸ ⟨0, map_zero e⟩
  have he : ∀ y ∈ L.carrier, e (r y) = y := fun y hy => by
    obtain ⟨u, rfl⟩ := hL ▸ hy
    rw [h u]
  obtain ⟨u', hu⟩ := exists_mfderiv_eq L r he ⟨0, hx⟩ e.differentiableAt u
  obtain ⟨v', hv⟩ := exists_mfderiv_eq L r he ⟨0, hx⟩ e.differentiableAt v
  have h0 := L.isotropic ⟨0, hx⟩ u' v'
  rw [hu, hv, e.fderiv] at h0
  exact h0

end Submanifold

/-! ### Graphs in the cotangent bundle -/

/-- **Lagrangian graphs**: the graph of a holomorphic one-form on an open subset of `ℂⁿ` is a
Lagrangian exactly when the form is closed. -/
theorem exists_carrier_eq_graph_iff {n : ℕ} {U : Set (Coord n)} {α : Coord n → Coord n}
    (hU : IsOpen U) (hα : AnalyticOnNhd ℂ α U) :
    (∃ L : SpinLagrangian (Cotangent.isHolomorphicSymplecticForm_form (n := n)),
      L.carrier = graphOver U α) ↔
    ∀ q ∈ U, ∀ i j, fderiv ℂ α q (Pi.single i 1) j = fderiv ℂ α q (Pi.single j 1) i := by
  refine ⟨?_, exists_graphLagrangian hU hα⟩
  rintro ⟨L, hL⟩ q hq i j
  have hx : (q, α q) ∈ L.carrier := hL ▸ ⟨hq, rfl⟩
  have hg : ∀ y ∈ L.carrier, (y.1, α y.1) = y := fun y hy => by
    obtain ⟨-, h⟩ := hL ▸ hy
    exact Prod.ext rfl h.symm
  have hd : HasFDerivAt (fun y => (y, α y))
    ((ContinuousLinearMap.id ℂ (Coord n)).prod (fderiv ℂ α q)) q :=
    (hasFDerivAt_id q).prodMk (hα q hq).differentiableAt.hasFDerivAt
  obtain ⟨v, hv⟩ := exists_mfderiv_eq L (.fst ℂ _ _) hg ⟨_, hx⟩ hd.differentiableAt (Pi.single i 1)
  obtain ⟨w, hw⟩ := exists_mfderiv_eq L (.fst ℂ _ _) hg ⟨_, hx⟩ hd.differentiableAt (Pi.single j 1)
  have h := L.isotropic ⟨_, hx⟩ v w
  rw [hv, hw] at h
  have h' : canonicalForm (fderiv ℂ (fun y => (y, α y)) q (Pi.single i 1))
    (fderiv ℂ (fun y => (y, α y)) q (Pi.single j 1)) = 0 := h
  rw [hd.fderiv] at h'
  simp [canonicalForm, Finset.sum_sub_distrib, Pi.single_apply] at h'
  exact sub_eq_zero.1 h'

/-- No Lagrangian is biholomorphic to a projective space of even positive dimension, since these have
no spin structure. -/
theorem not_injective_mfderiv {n : ℕ} (hn : Even n) (h0 : n ≠ 0) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coord n × Coord n) M] [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M]
    {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}
    {hσ : Manifold.IsHolomorphicSymplecticForm σ} (L : SpinLagrangian hσ)
    {φ : ProjectiveSpace n → L.carrier} (hφ : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω φ) :
    ¬ ∀ x, Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x) := fun h =>
  (isEmpty_canonicalRoot_projectiveSpace hn h0).false (L.spin.comap hφ h)

/-- A curve in a Lagrangian of the cotangent plane of the line, through a given point with nonzero
velocity. -/
theorem exists_curve (L : SpinLagrangian (Cotangent.isHolomorphicSymplecticForm_form (n := 1)))
    (x : L.carrier) : ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ AnalyticAt ℂ b 0 ∧ a 0 = x.1.1 0 ∧
      b 0 = x.1.2 0 ∧ (deriv a 0 ≠ 0 ∨ deriv b 0 ≠ 0) ∧
      ∀ t, ((fun _ => a t, fun _ => b t) : Coord 1 × Coord 1) ∈ L.carrier := by
  let e := chartAt (Coord 1) x
  let u : Coord 1 := fun _ => 1
  let g : Coord 1 → Coord 1 × Coord 1 := fun z => (e.symm z).1
  have hx : e x ∈ e.target := mem_chart_target (Coord 1) x
  have hg : AnalyticAt ℂ g (e x) := by
    have h : ContMDiffOn 𝓘(ℂ, Coord 1) 𝓘(ℂ, Coord 1 × Coord 1) ω g e.target :=
      L.isSmoothEmbedding.contMDiff.comp_contMDiffOn contMDiffOn_chart_symm
    exact ((contMDiffOn_iff_contDiffOn.1 h).contDiffAt (e.open_target.mem_nhds hx)).analyticAt
  have hgu : fderiv ℂ g (e x) u ≠ 0 := by
    have h := L.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) x
    rw [mfderiv_eq_fderiv_chart (L.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))] at h
    refine fun h0 => one_ne_zero (congrFun (h (h0.trans (map_zero _).symm) : u = 0) 0)
  have hl : AnalyticAt ℂ (fun t : ℂ => e x + t • u) 0 := by fun_prop
  have hγ : AnalyticAt ℂ (fun t : ℂ => g (e x + t • u)) 0 :=
    AnalyticAt.comp (g := g) (by simpa using hg) hl
  have hd : HasDerivAt (fun t : ℂ => g (e x + t • u)) (fderiv ℂ g (e x) u) 0 :=
    hg.differentiableAt.hasFDerivAt.hasLineDerivAt u
  let p₁ : Coord 1 × Coord 1 →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (.fst ℂ _ _)
  let p₂ : Coord 1 × Coord 1 →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (.snd ℂ _ _)
  have h₁ := (p₁.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  have h₂ := (p₂.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  have h0 : g (e x + (0 : ℂ) • u) = x := by
    simp [g, e]
  refine ⟨_, _, (p₁.analyticAt _).comp hγ, (p₂.analyticAt _).comp hγ, congrArg p₁ h0,
    congrArg p₂ h0, ?_, fun t => ?_⟩
  · rw [h₁, h₂, ← not_and_or]
    exact fun h => hgu (Prod.ext (funext fun i => Subsingleton.elim i 0 ▸ h.1)
      (funext fun i => Subsingleton.elim i 0 ▸ h.2))
  · have h : ((fun _ => p₁ (g (e x + t • u)), fun _ => p₂ (g (e x + t • u))) :
        Coord 1 × Coord 1) = (e.symm (e x + t • u)).1 :=
      Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
        (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
    exact h ▸ (e.symm (e x + t • u)).2

/-- The cusp `p² = q³` is no complex submanifold, so no Lagrangian. -/
theorem carrier_ne_cusp (L : SpinLagrangian (Cotangent.isHolomorphicSymplecticForm_form (n := 1))) :
    L.carrier ≠ {x | x.2 0 ^ 2 = x.1 0 ^ 3} := fun h => by
  have h0 : (0 : Coord 1 × Coord 1) ∈ L.carrier := h ▸ by simp
  obtain ⟨a, b, ha, hb, ha0, hb0, hd, hab⟩ := exists_curve L ⟨0, h0⟩
  have e : b ^ 2 = a ^ 3 := funext fun t =>
    (h ▸ hab t : (_ : Coord 1 × Coord 1) ∈ {x : Coord 1 × Coord 1 | x.2 0 ^ 2 = x.1 0 ^ 3})
  have h1 := congrArg (fun f => analyticOrderAt f 0) e
  simp only [analyticOrderAt_pow hb, analyticOrderAt_pow ha] at h1
  rcases hd with hd | hd
  · rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ha0 hd] at h1
    generalize analyticOrderAt b 0 = m at h1
    induction m using ENat.recTopCoe with
    | top => simp at h1
    | coe m =>
      simp only [nsmul_eq_mul] at h1
      have h2 : 2 * m = 3 * 1 := by exact_mod_cast h1
      omega
  · rw [hb.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hb0 hd] at h1
    generalize analyticOrderAt a 0 = m at h1
    induction m using ENat.recTopCoe with
    | top => simp at h1
    | coe m =>
      simp only [nsmul_eq_mul] at h1
      have h2 : 2 * 1 = 3 * m := by exact_mod_cast h1
      omega

end

end FurtherTheory.LagrangianFloer.SpinLagrangianTests
