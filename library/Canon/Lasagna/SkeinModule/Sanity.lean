/-
Tests for skein lasagna modules.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.FurtherTheory.Lasagna.TwoSides
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lasagna.Transport.Sanity
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Models.LasagnaBall.Equiv
import Canon.Lasagna.Filling.Sanity
import Canon.Lasagna.Theory.Sanity
import Canon.Lasagna.KhovanovTheory.Sanity
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.Decomposition.Homogeneous
import Canon.Lemmas.Lasagna.HalfSpaceCap
import Canon.Lemmas.Lasagna.Renumber
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.SphereSquare.Position.Isotopy
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Support
import Canon.Lemmas.FurtherNotions.Lasagna.Reparametrisation
import Canon.Manifold.Orientation.Sum
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tests for `Lasagna.SkeinModule`

* The relations: linearity in a label, renumbering and isotopy of the balls, evaluation.
* Over the constant theory the product of the labels is a linear functional on the module, so the
  empty filling is not zero and neither is the module.
* A ball without surface may be deleted: its label is the value of the empty diagram.
* If the modules of all links are zero, fillings are zero: with balls by linearity, without balls
  by evaluation of the empty diagram.
* Over a manifold without points the module is the ground ring, spanned by the empty filling.
* A ball without surface labelled `c` times the value of the empty diagram is `c` times the empty
  filling; over the constant theory this recovers the link homology `R` of the empty link as a
  direct summand.
* Only isotopies identify fillings: exchanging two copies of `ℝ⁴` changes the class of a ball.
* Over the constant theory every diagram without output link, as a filling of `ℝ⁴`, is the empty
  filling times its evaluation.
* The module of `ℝ⁴` over the constant theory is a line: whatever its balls and surface, a filling
  is the empty filling times the product of its labels.
* The classes of fillings span the module, and so do the parts of given bidegrees, which are
  independent; over the constant theory only the part of bidegree `0` is non-zero.
* A cap is a filling with a non-empty surface, its bidegree that of the label moved by `(0, 1 - N)`;
  fillings may have several balls.
* The module of the closed 4-ball with empty link is the link homology of the empty link, by one
  label on the ball of a radial filling, bidegree by bidegree; for `KhR₂` it is a line in bidegree
  `(0, 0)`.
* On a fixed skein the labels give a linear map on the tensor product of the input links' values;
  neither the numbering, up to sign, nor the parametrisations of the balls matter: skeins with the
  same surface and the same bare balls carry the same labels, with the same classes.
* The classes are universal among values on labelled fillings that kill the relations.
* For every framed link of the sphere the module of the closed 4-ball is the value of the link:
  for `KhR_N` the homology of its diagram, for `N = 2` Khovanov homology.
* A link that no surface bounds has no fillings and the module zero, so `ℝ⁴` with a circle has, and
  `S¹ × B³` with the core circle, which is not null-homologous.
* The label of a ball lies in the homology of the link that the surface cuts out on its sphere.
* A labelled filling is exactly a skein with labels in the homology of its input links.
-/

noncomputable section

namespace Lasagna

attribute [local instance] sumOrder optionOrder

open scoped Manifold ContDiff DirectSum
open Metric ConstantTheory

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}

section relations

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

namespace SkeinModule

/-- The class of a filling is linear in each label. -/
theorem mk_update {n : ℕ} (L : Fin n → SphereLink) (F : Filling o bd L) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) (i : Fin n) (a b : R) (x y : A.space (L i) (d i)) :
    mk (⟨n, L, F, d, Function.update v i (a • x + b • y)⟩ : LabelledFilling A o bd) =
      a • mk (⟨n, L, F, d, Function.update v i x⟩ : LabelledFilling A o bd) +
        b • mk (⟨n, L, F, d, Function.update v i y⟩ : LabelledFilling A o bd) := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inl ?_)))
  exact ⟨n, L, F, d, v, i, a, b, x, y, by simp⟩

/-- A filling with a zero label has class zero. -/
theorem mk_update_zero {n : ℕ} (L : Fin n → SphereLink) (F : Filling o bd L) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) (i : Fin n) :
    mk (⟨n, L, F, d, Function.update v i 0⟩ : LabelledFilling A o bd) = 0 := by
  have h := mk_update L F d v i 0 0 0 0
  simpa using h

/-- Replacing input balls by a ball labelled with the value of their diagram keeps the class. -/
theorem mk_evaluation {n₁ n₂ : ℕ} {L₁ : Fin n₁ → SphereLink} {L₂ : Fin n₂ → SphereLink}
    {K : SphereLink} (D : Diagram L₁ K)
    (F₂ : Filling o bd fun i : Option (Fin n₂) => i.elim K L₂)
    (F : Filling o bd (Sum.elim L₁ L₂)) (d₁ : Fin n₁ → ℤ × ℤ) (d₂ : Fin n₂ → ℤ × ℤ)
    (v₁ : ∀ i, A.space (L₁ i) (d₁ i)) (v₂ : ∀ i, A.space (L₂ i) (d₂ i))
    (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface) :
    mk (LabelledFilling.ofFilling (A := A) F (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
      mk (LabelledFilling.ofFilling (A := A) F₂
        (fun i : Option (Fin n₂) => i.elim (D.surface.degree N d₁) d₂) fun i => match i with
          | none => A.evaluate D d₁ v₁
          | some j => v₂ j) := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ?_))
  exact ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, h, rfl⟩

/-- The classes of labelled fillings span the module. -/
theorem span_range_mk_eq_top :
    Submodule.span R (Set.range (mk : LabelledFilling A o bd → _)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem (hf trivial) (hg trivial)
  | single F r =>
    have : Finsupp.single F r = r • Finsupp.single F (1 : R) := by simp
    rw [this, map_smul]
    exact Submodule.smul_mem (Submodule.span R (Set.range (mk : LabelledFilling A o bd → _))) r
      (Submodule.subset_span (Set.mem_range_self F))

/-- The parts of given bidegrees span the module. -/
theorem iSup_gradedPiece : ⨆ p, gradedPiece A o bd p = ⊤ := by
  rw [← span_range_mk_eq_top, eq_comm]
  refine le_antisymm (Submodule.span_le.2 ?_)
    (span_range_mk_eq_top (A := A) (o := o) (bd := bd) ▸ le_top)
  rintro _ ⟨F, rfl⟩
  exact Submodule.mem_iSup_of_mem F.degree (Submodule.subset_span ⟨F, rfl, rfl⟩)

/-- A filling lies in the part of its bidegree. -/
theorem mk_mem_gradedPiece (F : LabelledFilling A o bd) :
    mk F ∈ gradedPiece A o bd F.degree :=
  Submodule.subset_span ⟨F, rfl, rfl⟩

end SkeinModule

end relations

section trivialTheory

/-- A multiple of a label gives the multiple of the class. -/
theorem mk_smul_label :
    ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (L : Fin 1 → SphereLink)
      (F : Filling (Manifold.Orientation.euclidean 4) bd L) (d : Fin 1 → ℤ × ℤ)
      (v : ∀ i, Line ℚ (d i)) (a : ℚ),
      SkeinModule.mk (⟨1, L, F, d, fun i => a • v i⟩ : LabelledFilling (constantTheory ℚ) _ bd) =
        a • SkeinModule.mk (⟨1, L, F, d, v⟩ : LabelledFilling (constantTheory ℚ) _ bd) := by
  intro bd L F d v a
  have h := SkeinModule.mk_update (A := constantTheory ℚ) L F d v 0 a 0 (v 0) 0
  rw [zero_smul, zero_smul, add_zero, add_zero] at h
  erw [Function.update_eq_self] at h
  refine (congrArg SkeinModule.mk ?_).trans h
  congr 1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (Function.update_self (f := v) (0 : Fin 1) (a • v 0)).symm

/-- If the labels are all zero, a filling with a ball has class zero. -/
theorem mk_eq_zero_of_subsingleton : ∀ (A : Theory.{0} ℚ 1),
    (∀ K p, Subsingleton (A.space K p)) →
    ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (F : LabelledFilling A (Manifold.Orientation.euclidean 4) bd),
      F.numBalls ≠ 0 → SkeinModule.mk F = 0 := fun A hA bd ⟨n, L, F, d, v⟩ hn => by
  have := hA
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have e : Function.update v i 0 = v := funext fun j => Subsingleton.elim _ _
  exact e ▸ SkeinModule.mk_update_zero L F d v i

/-- A labelled filling without balls carries nothing but its surface: it has no label and no
degree of its own. -/
theorem eq_of_numBalls_eq_zero : ∀ (A : Theory.{0} ℚ 1)
    (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (F G : LabelledFilling A (Manifold.Orientation.euclidean 4) bd),
    F.numBalls = 0 → G.numBalls = 0 → F.filling.surface = G.filling.surface → F = G := by
  rintro A bd ⟨n, L, F, d, v⟩ ⟨m, L', G, d', v'⟩ hn hm hS
  dsimp only at hn hm hS
  subst hn
  subst hm
  obtain rfl : L = L' := funext fun i => i.elim0
  obtain rfl : d = d' := funext fun i => i.elim0
  obtain rfl : v = v' := funext fun i => i.elim0
  have : F = G := by
    obtain ⟨b, S, _, _, _, _, _, _, _⟩ := F
    obtain ⟨b', S', _, _, _, _, _, _, _⟩ := G
    obtain rfl : b = b' := funext fun i => i.elim0
    obtain rfl : S = S' := hS
    rfl
  rw [this]

/-- If the labels are all zero, a filling without balls and without surface has class zero: it is
equivalent to a ball labelled by the value of the empty diagram. -/
theorem mk_empty_eq_zero_of_subsingleton : ∀ (A : Theory.{0} ℚ 1),
    (∀ K p, Subsingleton (A.space K p)) →
    ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (F : LabelledFilling A (Manifold.Orientation.euclidean 4) bd),
      F.numBalls = 0 → F.filling.surface.carrier = ∅ → SkeinModule.mk F = 0 :=
  fun A hA bd ⟨n, L, F, d, v⟩ hn hS => by
  have := hA
  dsimp only at hn hS
  subst hn
  have hb : bd.carrier = ∅ := by rw [← F.inter_boundary', hS, Set.empty_inter]
  have hbd : F.surface.boundary = ∅ := by simp [F.boundary_eq', hb]
  let F₂ : Filling (Manifold.Orientation.euclidean 4) bd
      fun i : Option (Fin 0) => i.elim SphereLink.empty Fin.elim0 :=
    { ball := fun _ => Ball.standard
      surface := F.surface
      disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
      inter_image' := fun i => by
        cases i with
        | none => simp [hS]
        | some j => exact j.elim0
      crosses' := fun i => by
        cases i with
        | none =>
          refine ⟨by simp [hS], fun v hv => hv.elim, ?_⟩
          simp [OrientedFramedLink.empty]
        | some j => exact j.elim0
      inter_boundary' := F.inter_boundary'
      crosses_boundary' := F.crosses_boundary'
      framing_boundary' := F.framing_boundary'
      boundary_eq' := by
        rw [hb, hbd, Set.empty_union, eq_comm, Set.iUnion_eq_empty]
        rintro (_ | j)
        · simp
        · exact j.elim0 }
  let F₀ : Filling (Manifold.Orientation.euclidean 4) bd
      (Sum.elim (Fin.elim0 : Fin 0 → SphereLink) (Fin.elim0 : Fin 0 → SphereLink)) :=
    { ball := Sum.elim Fin.elim0 Fin.elim0
      surface := F.surface
      disjoint' := fun i => i.elim (·.elim0) (·.elim0)
      inter_image' := fun i => i.elim (·.elim0) (·.elim0)
      crosses' := fun i => i.elim (·.elim0) (·.elim0)
      inter_boundary' := F.inter_boundary'
      crosses_boundary' := F.crosses_boundary'
      framing_boundary' := F.framing_boundary'
      boundary_eq' := by simp [hb, hbd] }
  have h := SkeinModule.mk_evaluation (A := A) Diagram.empty F₂ F₀ Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0)
    ⟨fun j => j.elim0, fun j => j.elim0, by simp [F₂, F₀, Diagram.empty, Surface.empty],
      by simp [F₂, F₀, Diagram.empty, Surface.empty],
      by simp [F₂, F₀, Diagram.empty, Surface.empty]⟩
  have key : ∀ (G : LabelledFilling A (Manifold.Orientation.euclidean 4) bd),
      G.numBalls = 0 → G.filling.surface = F.surface →
        (⟨0, L, F, d, v⟩ : LabelledFilling A (Manifold.Orientation.euclidean 4) bd) = G :=
    fun G hm hG => eq_of_numBalls_eq_zero A bd _ G rfl hm hG.symm
  refine (congrArg SkeinModule.mk (key _ ?_ ?_)).trans (h.trans ?_)
  · simp [LabelledFilling.ofFilling]
  · rfl
  exact mk_eq_zero_of_subsingleton A hA bd _ (by simp [LabelledFilling.ofFilling])

end trivialTheory

section constantTheory

variable (R : Type) [CommRing R]

/-- The product of the coefficients of the labels. -/
def fillingValue (F : LabelledFilling (constantTheory R) o bd) : R :=
  ∏ i, coefficient R (F.labelDegree i) (F.label i)

theorem fillingValue_ofFilling {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    (F : Filling o bd L) (d : ι → ℤ × ℤ) (v : ∀ i, Line R (d i)) :
    fillingValue R (LabelledFilling.ofFilling (A := constantTheory R) F d v) =
      ∏ i, coefficient R (d i) (v i) :=
  (monoEquivOfFin ι rfl).toEquiv.prod_comp fun i => coefficient R (d i) (v i)

/-- Over the constant theory the product of the labels is defined on the module. -/
theorem exists_linearMap_fillingValue :
    ∃ ε : SkeinModule (constantTheory R) o bd →ₗ[R] R,
      ∀ F, ε (SkeinModule.mk F) = fillingValue R F := by
  classical
  let φ := Finsupp.linearCombination R (fillingValue R (o := o) (bd := bd))
  refine ⟨Submodule.liftQ _ φ (Submodule.span_le.2 ?_), fun F => ?_⟩
  swap
  · exact (Submodule.liftQ_apply _ φ _).trans (by simp [φ])
  rintro r ((⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ | ⟨F, F', ψ, e, g, -, -, -, hG, h, rfl⟩) |
    ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, -, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, φ,
      Finsupp.linearCombination_single, fillingValue, smul_eq_mul]
    have key : ∀ z, ∏ j, coefficient R (d j) (Function.update v i z j) =
        coefficient R (d i) z * ∏ j ∈ Finset.univ.erase i, coefficient R (d j) (v j) := fun z => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [key, key, key]
    erw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, φ,
      Finsupp.linearCombination_single, one_smul, fillingValue, sub_eq_zero]
    by_cases hd : ∀ i, F.labelDegree i = 0
    swap
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h0 := coefficient_of_ne R hi (F.label i)
      have h1 : coefficient R (F'.labelDegree (e i)) (F'.label (e i)) = 0 := by
        have := congrArg (totalCoefficient R) (h i)
        erw [totalCoefficient_of, totalCoefficient_of] at this
        exact this.trans h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]
      refine (smul_eq_zero_of_right _ ?_).symm
      exact Finset.prod_eq_zero (i := e i) (Finset.mem_univ _) h1
    rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul]
    rw [← e.prod_comp fun j => coefficient R (F'.labelDegree j) (F'.label j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrArg (totalCoefficient R) (h i)
    erw [totalCoefficient_of, totalCoefficient_of] at this
    exact this.symm
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, φ,
      Finsupp.linearCombination_single, one_smul, sub_eq_zero]
    refine (fillingValue_ofFilling R F _ _).trans (Eq.trans ?_
      (fillingValue_ofFilling R F₂ _ _).symm)
    rw [Fintype.prod_sum_type, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    exact congrArg (· * _) (coefficient_scalar_prod (degree_one D.surface d₁) v₁).symm

/-- Over the constant theory every filling sits in bidegree `0`, so the other parts vanish. -/
theorem gradedPiece_eq_bot_of_ne : ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (p : ℤ × ℤ), p ≠ 0 →
    SkeinModule.gradedPiece (constantTheory ℚ) (Manifold.Orientation.euclidean 4) bd p = ⊥ := by
  intro bd p hp
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨⟨n, L, F, d, v⟩, hF, rfl⟩
  have hs : p = ∑ i, d i := hF.symm.trans (degree_one _ _)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs ▸ hp)
  have hv : (0 : Line ℚ (d i)) = v i :=
    (map_zero (scalar ℚ (d i))).symm.trans
      ((congrArg (scalar ℚ (d i)) (coefficient_of_ne ℚ hi (v i)).symm).trans
        (scalar_coefficient ℚ (d i) (v i)))
  have e : Function.update v i 0 = v := by
    rw [show (0 : (constantTheory ℚ).space (L i) (d i)) = v i from hv, Function.update_eq_self]
  exact e ▸ SkeinModule.mk_update_zero (A := constantTheory ℚ) L F d v i

/-- Over the constant theory a filling without balls is not zero in the module. -/
theorem mk_ne_zero_of_numBalls_eq_zero :
    ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (F : LabelledFilling (constantTheory ℚ) (Manifold.Orientation.euclidean 4) bd),
    F.numBalls = 0 → SkeinModule.mk F ≠ 0 := by
  intro bd F hF h
  obtain ⟨ε, hε⟩ := exists_linearMap_fillingValue ℚ (o := Manifold.Orientation.euclidean 4)
    (bd := bd)
  have : IsEmpty (Fin F.numBalls) := hF ▸ Fin.isEmpty'
  have h1 := (hε F).symm.trans ((congrArg ε h).trans (map_zero ε))
  simp [fillingValue] at h1

end constantTheory

section values

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- Without balls and without surface there is only the empty filling. -/
theorem eq_empty_of_numBalls_eq_zero (F : LabelledFilling A o (OrientedFramedLink.empty I W))
    (hn : F.numBalls = 0) (hS : F.filling.surface = Surface.empty) :
    F = ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩ := by
  obtain ⟨n, L, F, d, v⟩ := F
  dsimp only at hn hS
  subst hn
  obtain rfl : L = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : d = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : v = fun i => i.elim0 := funext fun i => i.elim0
  have : F = Filling.empty := by
    obtain ⟨b, S, _, _, _, _, _, _, _⟩ := F
    obtain rfl : b = Fin.elim0 := funext fun i => i.elim0
    obtain rfl : S = Surface.empty := hS
    rfl
  rw [this]

/-- One ball, without surface. -/
def oneBall (φ : Ball o) : Filling o (OrientedFramedLink.empty I W)
    fun i : Option (Fin 0) => i.elim SphereLink.empty Fin.elim0 where
  ball _ := φ
  surface := Surface.empty
  disjoint' i j h := absurd (Subsingleton.elim i j) h
  inter_image' i := by
    cases i with
    | none => simp [Surface.empty]
    | some j => exact j.elim0
  crosses' i := by
    cases i with
    | none => exact ⟨by simp [Surface.empty], fun v hv => hv.elim,
        by simp [OrientedFramedLink.empty]⟩
    | some j => exact j.elim0
  inter_boundary' := by simp [Surface.empty]
  crosses_boundary' v hv := hv.elim
  framing_boundary' := Set.empty_subset _
  boundary_eq' := by
    rw [show (OrientedFramedLink.empty I W).carrier = ∅ from OrientedFramedLink.carrier_empty,
      Set.empty_union]
    refine (Set.iUnion_eq_empty.2 ?_).symm
    rintro (_ | j)
    · simp
    · exact j.elim0

/-- **A value.**  The module of a manifold without points is the ground ring, with the empty
filling as generator. -/
theorem exists_linearEquiv_of_isEmpty [IsEmpty W] :
    ∃ e : R ≃ₗ[R] SkeinModule A o (OrientedFramedLink.empty I W),
      e 1 = SkeinModule.mk
        ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩ := by
  let E : LabelledFilling A o (OrientedFramedLink.empty I W) :=
    ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩
  have h0 : ∀ {n : ℕ} {L : Fin n → SphereLink},
      Filling o (OrientedFramedLink.empty I W) L → Fin n → False := fun F i =>
    IsEmpty.false ((F.ball i).toFun 0)
  have hall : ∀ F, F = E := fun F => by
    have : IsEmpty (TangentBundle I W) := ⟨fun v => IsEmpty.false v.proj⟩
    exact eq_empty_of_numBalls_eq_zero F (Nat.eq_zero_of_not_pos fun h => h0 F.filling ⟨0, h⟩)
      (Surface.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _))
  let φ := Finsupp.linearCombination R
    (fun _ : LabelledFilling A o (OrientedFramedLink.empty I W) => (1 : R))
  let ε : SkeinModule A o (OrientedFramedLink.empty I W) →ₗ[R] R :=
    Submodule.liftQ _ φ (Submodule.span_le.2 (by
      rintro r ((⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ | ⟨F, F', ψ, e, g, -, -, -, hG, -, rfl⟩) |
        ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, -, rfl⟩)
      · exact (h0 F i).elim
      · have : IsEmpty (Fin F.numBalls) := ⟨h0 F.filling⟩
        simp [φ, koszulSign_of_subsingleton]
      · exact (IsEmpty.false ((F₂.ball none).toFun 0)).elim))
  have hε : ε (SkeinModule.mk E) = 1 :=
    (Submodule.liftQ_apply _ φ _).trans (by simp [φ])
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton R _ (SkeinModule.mk E)) ε ?_ ?_,
    (LinearMap.toSpanSingleton_apply ..).trans (one_smul ..)⟩
  · refine LinearMap.ext_on SkeinModule.span_range_mk_eq_top ?_
    rintro _ ⟨F, rfl⟩
    obtain rfl := hall F
    simp [hε]
  · ext
    simp [hε]

/-- **Recovering the empty link.**  A ball without surface whose label is `c` times the value of
the empty diagram is `c` times the filling without balls, in every theory and every manifold. -/
theorem mk_oneBall (φ : Ball o) (c : R) :
    SkeinModule.mk (LabelledFilling.ofFilling (A := A) (oneBall φ)
        (fun i : Option (Fin 0) =>
          i.elim (Diagram.empty.surface.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ)) Fin.elim0)
        fun i => match i with
          | none => c • A.evaluate Diagram.empty Fin.elim0 fun i => i.elim0
          | some j => j.elim0) =
      c • (SkeinModule.mk
        ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩ :
          SkeinModule A o (OrientedFramedLink.empty I W)) := by
  let q := (monoEquivOfFin (Option (Fin 0)) rfl).toEquiv
  let p := fun i : Option (Fin 0) =>
    i.elim (Diagram.empty.surface.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ)) Fin.elim0
  let lab : A.space SphereLink.empty (p none) →
      ∀ i : Option (Fin 0), A.space (i.elim SphereLink.empty Fin.elim0) (p i) :=
    fun x i => match i with
      | none => x
      | some j => j.elim0
  let v₀ : A.space SphereLink.empty (p none) :=
    A.evaluate Diagram.empty Fin.elim0 fun i => i.elim0
  let i₀ : Fin (Fintype.card (Option (Fin 0))) := ⟨0, by decide⟩
  have hs : Subsingleton (Fin (Fintype.card (Option (Fin 0)))) := q.subsingleton
  have h := SkeinModule.mk_update (A := A) (fun i => (q i).elim SphereLink.empty Fin.elim0)
    ((oneBall φ).reindex q) (fun i => p (q i)) (fun i => lab v₀ (q i)) i₀ c 0
    (lab v₀ (q i₀)) (lab v₀ (q i₀))
  rw [zero_smul, zero_smul, add_zero, add_zero] at h
  erw [Function.update_eq_self] at h
  have hc : Function.update (fun i => lab v₀ (q i)) i₀ (c • lab v₀ (q i₀)) =
      fun i => lab (c • v₀) (q i) := funext fun j => by
    obtain rfl := Subsingleton.elim i₀ j
    rw [Function.update_self]
    generalize q i₀ = k
    match k with
    | none => rfl
    | some j => exact j.elim0
  rw [hc] at h
  let F₀ : Filling o (OrientedFramedLink.empty I W)
      (Sum.elim (Fin.elim0 : Fin 0 → SphereLink) (Fin.elim0 : Fin 0 → SphereLink)) :=
    { ball := Sum.elim Fin.elim0 Fin.elim0
      surface := Surface.empty
      disjoint' := fun i => i.elim (·.elim0) (·.elim0)
      inter_image' := fun i => i.elim (·.elim0) (·.elim0)
      crosses' := fun i => i.elim (·.elim0) (·.elim0)
      inter_boundary' := by simp [Surface.empty]
      crosses_boundary' := fun v hv => hv.elim
      framing_boundary' := Set.empty_subset _
      boundary_eq' := by simp [Surface.empty] }
  have e := SkeinModule.mk_evaluation (A := A) Diagram.empty (oneBall φ) F₀ Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0)
    ⟨fun j => j.elim0, fun j => j.elim0, by simp [oneBall, F₀, Diagram.empty, Surface.empty],
      by simp [oneBall, F₀, Diagram.empty, Surface.empty],
      by simp [oneBall, F₀, Diagram.empty, Surface.empty]⟩
  have hl : ∀ (x : A.space SphereLink.empty (p none))
      (g : ∀ i : Option (Fin 0), A.space (i.elim SphereLink.empty Fin.elim0) (p i)), g none = x →
      LabelledFilling.ofFilling (A := A) (oneBall φ) p g =
        LabelledFilling.ofFilling (oneBall φ) p (lab x) := fun x g hg =>
    congrArg (LabelledFilling.ofFilling (oneBall φ) p) (funext fun i => match i with
      | none => hg
      | some j => j.elim0)
  refine (congrArg SkeinModule.mk (hl (c • v₀) _ rfl)).trans (h.trans (congrArg (c • ·) ?_))
  refine Eq.trans ?_ (e.symm.trans
    (congrArg SkeinModule.mk (eq_empty_of_numBalls_eq_zero _ ?_ rfl)))
  · exact (congrArg SkeinModule.mk (hl v₀ _ rfl)).symm
  · simp [LabelledFilling.ofFilling]

/-- Over the constant theory the link homology `R` of the empty link is a direct summand of the
module of the closed 4-ball, by the one-ball fillings: `c ↦ [ball, c]` has a left inverse. -/
theorem exists_retraction_closedBall :
    ∃ (u : R →ₗ[R] SkeinModule (constantTheory R) (Manifold.ClosedBall.orientation 4)
        (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4)))
      (ε : SkeinModule (constantTheory R) (Manifold.ClosedBall.orientation 4)
        (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4)) →ₗ[R] R),
      (∀ c, ε (u c) = c) ∧
      u 1 = SkeinModule.mk ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩ := by
  obtain ⟨ε, hε⟩ := exists_linearMap_fillingValue R
    (o := Manifold.ClosedBall.orientation 4)
    (bd := OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4))
  refine ⟨LinearMap.toSpanSingleton R _
    (SkeinModule.mk ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩), ε, fun c => ?_,
    one_smul R _⟩
  rw [LinearMap.toSpanSingleton_apply, map_smul, hε, smul_eq_mul]
  simp [fillingValue]

/-- **The ball.**  Every diagram without output link, seen as a filling of `ℝ⁴`, is the empty
filling multiplied by its evaluation, the product of its labels: evaluation loses nothing. -/
theorem mk_diagram_constantTheory {n : ℕ} {L : Fin n → SphereLink}
    (D : Diagram L SphereLink.empty) (d : Fin n → ℤ × ℤ) (v : ∀ i, Line R (d i))
    (F : Filling (Manifold.Orientation.euclidean 4)
      (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (Sum.elim L (Fin.elim0 : Fin 0 → SphereLink)))
    (hb : ∀ j, F.ball (.inl j) = D.ball j) (hS : F.surface = D.surface) :
    SkeinModule.mk (LabelledFilling.ofFilling (A := constantTheory R) F (Sum.elim d Fin.elim0)
        fun i => match i with
          | .inl j => v j
          | .inr j => j.elim0) =
      (∏ i, coefficient R (d i) (v i)) •
        SkeinModule.mk ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩ := by
  have hins : IsInsertion D (oneBall Ball.standard).ball (oneBall Ball.standard).surface
      F.ball F.surface := by
    refine ⟨fun j p _ => by rw [hb j]; rfl, fun j => j.elim0, ?_⟩
    have ht : tangentMap (𝓡 4) (𝓡 4)
        (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = id := tangentMap_id
    show Surface.IsUnionAlong Ball.standard Surface.empty D.surface F.surface
    rw [hS]
    exact ⟨by simp [Surface.empty, Ball.standard], by simp [Surface.empty, Ball.standard, ht],
      by simp [Surface.empty, Ball.standard, ht]⟩
  refine ((congrArg SkeinModule.mk (congrArg (LabelledFilling.ofFilling (A := constantTheory R) F
    (Sum.elim d Fin.elim0)) (funext fun i => ?_))).trans (SkeinModule.mk_evaluation
      (A := constantTheory R) D (oneBall Ball.standard) F d Fin.elim0 v (fun i => i.elim0)
      hins)).trans ?_
  · match i with
    | .inl j => rfl
    | .inr j => exact j.elim0
  have key : ∀ p : ℤ × ℤ, p = Diagram.empty.surface.degree 1 (Fin.elim0 : Fin 0 → ℤ × ℤ) →
      SkeinModule.mk (LabelledFilling.ofFilling (A := constantTheory R)
          (oneBall (o := Manifold.Orientation.euclidean 4) Ball.standard)
          (fun i : Option (Fin 0) => i.elim p Fin.elim0) fun i => match i with
            | none => scalar R p (∏ j, coefficient R (d j) (v j))
            | some j => j.elim0) =
        (∏ i, coefficient R (d i) (v i)) •
          SkeinModule.mk ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩ := by
    rintro p rfl
    refine Eq.trans ?_ (mk_oneBall (A := constantTheory R) Ball.standard _)
    refine congrArg SkeinModule.mk (congrArg (LabelledFilling.ofFilling (A := constantTheory R)
      (oneBall (o := Manifold.Orientation.euclidean 4) Ball.standard) _) (funext fun i => ?_))
    match i with
    | some j => exact j.elim0
    | none =>
      change scalar R _ _ = (∏ j, coefficient R (d j) (v j)) • scalar R _ (1 : R)
      rw [← map_smul, smul_eq_mul, mul_one]
  rcases eq_or_ne (∑ i, d i) 0 with h0 | h0
  · have h1 : D.surface.degree 1 d =
        Diagram.empty.surface.degree 1 (Fin.elim0 : Fin 0 → ℤ × ℤ) := by
      rw [degree_one, degree_one, h0]; simp
    refine Eq.trans ?_ (key _ h1)
    refine congrArg SkeinModule.mk (congrArg (LabelledFilling.ofFilling (A := constantTheory R)
      (oneBall (o := Manifold.Orientation.euclidean 4) Ball.standard) _) (funext fun i => ?_))
    match i with
    | some j => exact j.elim0
    | none => rfl
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hc : ∏ j, coefficient R (d j) (v j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (coefficient_of_ne R hi _)
    rw [hc, zero_smul]
    let q := (monoEquivOfFin (Option (Fin 0)) rfl).toEquiv
    let i₀ : Fin (Fintype.card (Option (Fin 0))) := ⟨0, by decide⟩
    have hs : Subsingleton (Fin (Fintype.card (Option (Fin 0)))) := q.subsingleton
    refine Eq.trans (congrArg SkeinModule.mk ?_)
      (SkeinModule.mk_update_zero (A := constantTheory R)
        (fun j => (q j).elim SphereLink.empty Fin.elim0)
        ((oneBall (o := Manifold.Orientation.euclidean 4) Ball.standard).reindex q)
        (fun j => (q j).elim (D.surface.degree 1 d) Fin.elim0) (fun _ => 0) i₀)
    refine congrArg (fun w => (⟨_, _, _, _, w⟩ : LabelledFilling (constantTheory R) _ _))
      (funext fun j => ?_)
    obtain rfl := Subsingleton.elim i₀ j
    rw [Function.update_self]
    dsimp only
    generalize q i₀ = k
    match k with
    | some j => exact j.elim0
    | none =>
      change scalar R _ (∏ j, coefficient R (d j) (v j)) = 0
      rw [hc, map_zero]

/-- Every filling of `ℝ⁴` without boundary link can be shrunk into the unit ball, where it is a
diagram. -/
theorem exists_diagram_euclidean
    (F : LabelledFilling A (Manifold.Orientation.euclidean 4)
      (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) :
    ∃ (D : Diagram F.link SphereLink.empty) (G : Filling (Manifold.Orientation.euclidean 4)
        (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) F.link),
      G.ball = D.ball ∧ G.surface = D.surface ∧
        (SkeinModule.mk ⟨_, _, G, F.labelDegree, F.label⟩ : SkeinModule A _ _) =
          SkeinModule.mk F := by
  obtain ⟨r, hr⟩ := F.filling.isCompact_support.isBounded.subset_ball 0
  let c : ℝ := max r 1
  have hc : 0 < c := one_pos.trans_le (le_max_right _ _)
  let ψ : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) := fun t =>
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (Real.exp (-(t * Real.log c))) (Real.exp_ne_zero _))).toDiffeomorph
  have hψa : ∀ t x, ψ t x = Real.exp (-(t * Real.log c)) • x := fun t x => rfl
  have hψ : IsFixingIsotopy ψ := by
    refine ⟨?_, fun x => by simp [hψa], fun u x hx => ?_⟩
    · have h : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-(t * Real.log c)) :=
        (contDiff_id.mul contDiff_const).neg.exp
      exact (h.contMDiff.comp contMDiff_fst).smul contMDiff_snd
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
  have hlt : ∀ x ∈ F.filling.support, ψ 1 x ∈ ball 0 1 := fun x hx => by
    have hx' : ‖x‖ < c := (mem_ball_zero_iff.1 (hr hx)).trans_le (le_max_left _ _)
    rw [mem_ball_zero_iff, hψa, one_mul, Real.exp_neg, Real.exp_log hc, norm_smul, norm_inv,
      Real.norm_of_nonneg hc.le, inv_mul_lt_one₀ hc]
    exact hx'
  let G : Filling (Manifold.Orientation.euclidean 4)
      (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) F.link :=
    (F.isotopyPush hψ).filling
  have hball : ∀ i, (G.ball i).image ⊆ ball 0 1 := fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact hlt _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, p, hp, rfl⟩))
  have hS : G.surface.carrier ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hlt _ (Set.mem_union_left _ hx)
  refine ⟨⟨G.ball, G.surface, G.disjoint', G.inter_image', G.crosses', hball,
    hS.trans ball_subset_closedBall, ⟨?_, fun v hv => hv.elim, ?_⟩, ?_⟩, G, rfl, rfl,
    SkeinModule.mk_isotopyPush F hψ⟩
  · rw [OrientedFramedLink.carrier_empty, Set.image_empty]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨hx, p, rfl⟩
    exact (mem_ball_zero_iff.1 (hS hx)).ne (mem_sphere_zero_iff_norm.1 p.2)
  · exact (Set.image_empty _).subset.trans (Set.empty_subset _)
  · simpa using G.boundary_eq'

/-- Over the constant theory every filling of `ℝ⁴` without boundary link is the empty filling
multiplied by the product of its labels. -/
theorem mk_euclidean_constantTheory
    (F : LabelledFilling (constantTheory R) (Manifold.Orientation.euclidean 4)
      (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) :
    SkeinModule.mk F = fillingValue R F •
      SkeinModule.mk ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩ := by
  obtain ⟨D, G, hb, hS, hG⟩ := exists_diagram_euclidean F
  let e : Fin F.numBalls ≃ Fin F.numBalls ⊕ Fin 0 := (Equiv.sumEmpty _ _).symm
  obtain ⟨G', hb', hS'⟩ := G.exists_reindex (L' := Sum.elim F.link (Fin.elim0 : Fin 0 → SphereLink))
    e.symm fun i => i.rec (fun _ => rfl) fun j => j.elim0
  refine hG.symm.trans (Eq.trans ?_ (mk_diagram_constantTheory D F.labelDegree F.label G'
    (fun j => (hb' _).trans (congrFun hb j)) (hS'.trans hS)))
  exact SkeinModule.mk_eq_mk_ofFilling ⟨_, _, G, F.labelDegree, F.label⟩ G' e
    (fun i j h => (Sum.Lex.inl_lt_inl_iff (α := Fin F.numBalls) (β := Fin 0)).2 h) (fun _ => rfl)
    (fun i p _ => congrFun (congrArg Ball.toFun (hb' (e i))) p) hS' _ _ (fun _ => rfl)
    fun _ => HEq.rfl

/-- **The module of `ℝ⁴`.**  Over the constant theory it is a line, like the value of the empty
link: balls that overlap, or that carry links which the surface misses, would make it bigger. -/
theorem finrank_skeinModule_euclidean :
    ∀ bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)), bd.carrier = ∅ →
      Module.finrank ℚ
        (SkeinModule (constantTheory ℚ) (Manifold.Orientation.euclidean 4) bd) = 1 := by
  intro bd hbd
  obtain rfl := bd.eq_empty_iff_carrier_eq_empty.2 hbd
  refine finrank_eq_one (SkeinModule.mk
    ⟨0, Fin.elim0, Filling.empty, Fin.elim0, fun i => i.elim0⟩)
    (mk_ne_zero_of_numBalls_eq_zero _ _ rfl) fun w => Submodule.mem_span_singleton.1 ?_
  refine (SkeinModule.span_range_mk_eq_top.ge.trans (Submodule.span_le.2 ?_)) trivial
  rintro _ ⟨F, rfl⟩
  exact Submodule.mem_span_singleton.2 ⟨_, (mk_euclidean_constantTheory F).symm⟩

end values

section renumbering

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- **Exchanging odd labels.**  A filling and the same filling with the numbers of two balls with
odd labels exchanged have opposite classes. -/
theorem SkeinModule.mk_exchange_odd {L : Fin 2 → SphereLink} (G : Filling o bd L)
    (d : Fin 2 → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) (hd : ∀ i, Odd (d i).1) :
    (SkeinModule.mk ⟨2, fun i => L (Equiv.swap 0 1 i), G.reindex (Equiv.swap 0 1),
        fun i => d (Equiv.swap 0 1 i), fun i => v (Equiv.swap 0 1 i)⟩ : SkeinModule A o bd) =
      -SkeinModule.mk ⟨2, L, G, d, v⟩ := by
  have hid : ∀ K : SphereLink, K.IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K :=
    fun K => ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
  refine Eq.trans ((Submodule.Quotient.eq (skeinRelations A o bd)).2
    (Submodule.subset_span (Or.inl (Or.inr ?_)))) (Submodule.Quotient.mk_neg _)
  refine ⟨⟨2, fun i => L (Equiv.swap 0 1 i), G.reindex (Equiv.swap 0 1),
      fun i => d (Equiv.swap 0 1 i), fun i => v (Equiv.swap 0 1 i)⟩, ⟨2, L, G, d, v⟩,
    fun _ => Diffeomorph.refl I W ∞, Equiv.swap 0 1, fun _ => Diffeomorph.refl _ _ ∞,
    contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    ⟨by simp [Filling.reindex], by simp [Filling.reindex, tangentMap_id],
      by simp [Filling.reindex, tangentMap_id], fun i => by simp [Filling.reindex],
      fun i p => rfl, fun _ => Manifold.Orientation.Preserves.id _, fun i => hid _⟩,
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm, ?_⟩
  have h : Odd ((d 1).1 * (d 0).1) := (hd 1).mul (hd 0)
  have hsign : koszulSign (Equiv.swap (0 : Fin 2) 1) (fun i => d (Equiv.swap 0 1 i)) = -1 := by
    simp [koszulSign, Fin.prod_univ_two, h.neg_one_zpow]
  rw [hsign]
  simp

/-- **The Koszul sign.**  In two copies of `ℝ⁴`, over an algebra that is not zero, exchanging the
numbers of two balls with labels of homological degree `1` changes the sign of the class. -/
theorem mk_exchange_odd_twoSpaces :
    ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)))
      (L : Fin 2 → SphereLink)
      (G : Filling ((Manifold.Orientation.euclidean 4).sum (Manifold.Orientation.euclidean 4)) bd L)
      (v : ∀ i, (ShiftedTheory.shiftedTheory ℚ 1).space (L i) (1, 0)),
      (SkeinModule.mk ⟨2, fun i => L (Equiv.swap 0 1 i), G.reindex (Equiv.swap 0 1),
          fun _ => (1, 0), fun i => v (Equiv.swap 0 1 i)⟩ :
          SkeinModule (ShiftedTheory.shiftedTheory ℚ 1) _ bd) =
        -SkeinModule.mk ⟨2, L, G, fun _ => (1, 0), v⟩ :=
  fun _ _ G v => SkeinModule.mk_exchange_odd G _ v fun _ => odd_one

end renumbering

section isotopy

/-- In the thickened torus, fillings without balls whose surfaces are carried into each other by
an isotopy have the same class. -/
theorem mk_eq_of_isotopy_thickenedTorus :
    ∀ (bd : OrientedFramedLink ((𝓡∂ 2).prod (𝓡 1))
        (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)))
      (F F' : LabelledFilling (constantTheory ℚ)
        (Manifold.TorusOverHalfSpace.orientation.prod (Manifold.Orientation.euclidean 1)) bd)
      (ψ : ℝ → (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))
        ≃ₘ^∞⟮(𝓡∂ 2).prod (𝓡 1), (𝓡∂ 2).prod (𝓡 1)⟯
        (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))),
      F.numBalls = 0 → F'.numBalls = 0 →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod (𝓡 1))) ((𝓡∂ 2).prod (𝓡 1)) ∞
        (fun q : ℝ × (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)) => ψ q.1 q.2) →
      (∀ x, ψ 0 x = x) →
      ψ 1 '' F.filling.surface.carrier = F'.filling.surface.carrier →
      Prod.map (tangentMap ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) (ψ 1))
          (tangentMap ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) (ψ 1)) '' F.filling.surface.frames =
        F'.filling.surface.frames →
      tangentMap ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) (ψ 1) '' F.filling.surface.normal =
        F'.filling.surface.normal →
      SkeinModule.mk F = SkeinModule.mk F' := by
  intro bd F F' ψ hn hn' hψ h0 hc hf hm
  have he : IsEmpty (Fin F.numBalls) := by rw [hn]; infer_instance
  have he' : IsEmpty (Fin F'.numBalls) := by rw [hn']; infer_instance
  have hr : Finsupp.single F (1 : ℚ) - Finsupp.single F' 1 ∈ isotopyRelators (constantTheory ℚ)
      (Manifold.TorusOverHalfSpace.orientation.prod (Manifold.Orientation.euclidean 1)) bd := by
    refine ⟨F, F', ψ, Equiv.equivOfIsEmpty _ _, isEmptyElim, hψ, h0, fun u x hx => ?_,
      ⟨hc, hf, hm, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim,
      by rw [koszulSign_of_subsingleton, Units.val_one, one_smul]⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  exact (Submodule.Quotient.eq (skeinRelations (constantTheory ℚ)
    (Manifold.TorusOverHalfSpace.orientation.prod (Manifold.Orientation.euclidean 1)) bd)).2
    (Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_right _ hr)))

/-- **Isotopies, not diffeomorphisms.**  Exchanging two copies of `ℝ⁴` carries a labelled ball to
one that has another class, over a suitable lasagna algebra. -/
theorem exists_isCarriedTo_mk_ne :
    ∃ (A : Theory.{0} ℚ 1)
      (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)))
      (L : Fin 1 → SphereLink)
      (F F' : Filling
        ((Manifold.Orientation.euclidean 4).sum (Manifold.Orientation.euclidean 4)) bd L)
      (f : (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯
        (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)))
      (d : Fin 1 → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
      IsCarriedTo f (Equiv.refl _) (fun _ => Diffeomorph.refl _ _ ∞) F.ball L F.surface
          F'.ball L F'.surface ∧
        (SkeinModule.mk ⟨1, L, F, d, v⟩ : SkeinModule A _ bd) ≠ SkeinModule.mk ⟨1, L, F', d, v⟩ :=
  FurtherTheory.exists_isCarriedTo_mk_ne

end isotopy

section bigrading

universe w v

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}

/-- A filling with a zero label has the class zero. -/
theorem single_mem_skeinRelations (F : LabelledFilling A o bd) (i : Fin F.numBalls)
    (h : F.label i = 0) : Finsupp.single F (1 : R) ∈ skeinRelations A o bd := by
  obtain ⟨n, L, Φ, d, v⟩ := F
  change v i = 0 at h
  have hz : Function.update v i ((0 : R) • v i + (0 : R) • v i) = v := by
    rw [zero_smul, add_zero, ← h, Function.update_eq_self]
  have hr : Finsupp.single (⟨n, L, Φ, d, v⟩ : LabelledFilling A o _) (1 : R) ∈
      linearityRelators A o bd :=
    ⟨n, L, Φ, d, v, i, 0, 0, v i, v i, by rw [hz, Function.update_eq_self]; simp⟩
  exact Submodule.subset_span (Or.inl (Or.inl hr))

/-- Inserting a diagram into a filling adds the Euler characteristics. -/
theorem eulerCharacteristic_insertion {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K : SphereLink} (D : Diagram L₁ K)
    (F₂ : Filling o bd fun i : Option ι₂ => i.elim K L₂) (F : Filling o bd (Sum.elim L₁ L₂))
    (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface) :
    AlgebraicTopology.eulerCharacteristic F.surface.carrier =
      AlgebraicTopology.eulerCharacteristic F₂.surface.carrier +
        AlgebraicTopology.eulerCharacteristic D.surface.carrier := by
  refine eulerCharacteristic_of_isInsertion D F₂ F ?_ h ?_
  · obtain ⟨n, ⟨e⟩⟩ := bd.exists_homeomorph_carrier
    exact (isCompact_iff_compactSpace.2 e.compactSpace).isClosed
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨U, -, hU, -, -, -, hint⟩ := (F₂.ball none).exists_open'
    obtain ⟨p, hp, rfl⟩ := hx'
    exact I.disjoint_interior_boundary.le_bot ⟨hint p (hU hp), (F₂.inter_boundary'.ge hx).2⟩

open Classical in
/-- The relations of the skein lasagna module are homogeneous. -/
theorem filter_mem_skeinRelations : ∀ t ∈ skeinRelations A o bd, ∀ p : ℤ × ℤ,
    t.filter (fun F : LabelledFilling A o bd => F.degree = p) ∈ skeinRelations A o bd := by
  refine Finsupp.filter_mem_span (R := R) (fun F : LabelledFilling A o bd => F.degree) ?_
  intro r hr p
  have hmem : r ∈ skeinRelations A o bd := Submodule.subset_span hr
  rcases hr with (⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ |
      ⟨F, F', ψ, e, g, -, -, -, hG, hlab, rfl⟩) |
    ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩
  · by_cases hp : F.surface.degree N d = p
    · rw [Finsupp.filter_eq_self_iff _ _ |>.2]
      · exact hmem
      intro G hG
      by_contra hne
      refine hG ?_
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hne (h ▸ hp)
    · rw [Finsupp.filter_eq_zero_iff _ _ |>.2]
      · exact zero_mem _
      intro G hG
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hp (h ▸ hG :)
  · rw [Finsupp.smul_single] at hmem ⊢
    refine Finsupp.filter_single_sub_single_mem _ _ hmem ?_ p
    by_cases hd : ∀ i, F'.labelDegree (e i) = F.labelDegree i
    · left
      have hχ : AlgebraicTopology.eulerCharacteristic F'.filling.surface.carrier =
          AlgebraicTopology.eulerCharacteristic F.filling.surface.carrier :=
        (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
          (((ψ 1).toHomeomorph.image F.filling.surface.carrier).trans
            (Homeomorph.setCongr hG.1))).symm
      simp only [LabelledFilling.degree, Surface.degree, hχ]
      rw [← e.sum_comp fun i => F'.labelDegree i, Finset.sum_congr rfl fun i _ => hd i]
    · right
      push Not at hd
      obtain ⟨i, hi⟩ := hd
      have h := hlab i
      have h' : F'.label (e i) = 0 := by
        have := congrArg (fun x => x (F'.labelDegree (e i))) h
        rwa [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hi] at this
      have h'' : F.label i = 0 := by
        have := congrArg (fun x => x (F.labelDegree i)) h
        rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)] at this
        exact (LinearEquiv.map_eq_zero_iff _).1 this.symm
      refine ⟨single_mem_skeinRelations F i h'', ?_⟩
      rw [← Finsupp.smul_single]
      exact zsmul_mem (single_mem_skeinRelations F' (e i) h') _
  · let := sumOrder (Fin n₁) (Fin n₂)
    let := optionOrder (Fin n₂)
    refine Finsupp.filter_single_sub_single_mem _ _ hmem (Or.inl ?_) p
    have hdeg : ∀ {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}
        (F : Filling o bd L) (d : κ → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        (LabelledFilling.ofFilling F d v).degree = F.surface.degree N d := fun F d v =>
      congrArg (· + ((0, (1 - (N : ℤ)) *
        AlgebraicTopology.eulerCharacteristic F.surface.carrier) : ℤ × ℤ))
        ((monoEquivOfFin _ rfl).toEquiv.sum_comp d)
    show (LabelledFilling.ofFilling F _ _).degree = (LabelledFilling.ofFilling F₂ _ _).degree
    rw [hdeg, hdeg, Surface.degree, Surface.degree, Surface.degree, Fintype.sum_sum_type,
      Fintype.sum_option, eulerCharacteristic_insertion D F₂ F hins]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
    ext <;> simp
    ring

end bigrading

section further

/-- The cap as a filling of `ℝ⁴`: one ball on the round unknot and the sphere less a disc. -/
def capFilling : Filling (Manifold.Orientation.euclidean 4)
    (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) fun _ : Fin 1 => roundUnknot where
  ball _ := CapDiagram.capBall
  surface := CapDiagram.capSurface
  disjoint' i j h := (h (Subsingleton.elim i j)).elim
  inter_image' _ := CapDiagram.carrier_inter_image
  crosses' _ := CapDiagram.crosses
  inter_boundary' := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.inter_empty,
      OrientedFramedLink.carrier_empty]
  crosses_boundary' v hv := hv.elim
  framing_boundary' := Set.empty_subset _
  boundary_eq' := by
    rw [OrientedFramedLink.carrier_empty, Set.empty_union, Set.iUnion_const]
    exact CapDiagram.capDisc_image_boundary

/-- **A surface and its bidegree.**  In every theory the cap, a sphere less a disc, with one input
ball on the round unknot, is a filling of `ℝ⁴` whose bidegree is that of its label moved by
`(0, 1 - N)`. -/
theorem exists_degree_cap : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
    ∃ (K : SphereLink) (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (F : Filling (Manifold.Orientation.euclidean 4) bd (fun _ : Fin 1 => K)),
      F.surface.carrier.Nonempty ∧ ∀ (p : ℤ × ℤ) (x : A.space K p),
        (⟨1, fun _ => K, F, fun _ => p, fun _ => x⟩ : LabelledFilling A _ _).degree =
            p + (0, 1 - (N : ℤ)) ∧
          SkeinModule.mk (⟨1, fun _ => K, F, fun _ => p, fun _ => x⟩ : LabelledFilling A _ _) ∈
            SkeinModule.gradedPiece A _ bd (p + (0, 1 - (N : ℤ))) := by
  intro R _ N A
  have hχ : AlgebraicTopology.eulerCharacteristic capFilling.surface.carrier = 1 := by
    have h1 : Topology.IsEmbedding CapDiagram.capDisc :=
      (CapDiagram.contMDiff_capDisc.continuous.isClosedEmbedding
        CapDiagram.capDisc_injective).isEmbedding
    have h2 : Topology.IsEmbedding FlatDisc.disc :=
      (FlatDisc.contMDiff_disc.continuous.isClosedEmbedding
        FlatDisc.disc_injective).isEmbedding
    exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (h1.toHomeomorph.symm.trans h2.toHomeomorph)).trans eulerCharacteristic_range_disc
  refine ⟨roundUnknot, _, capFilling, ⟨_, Kirby.UnknotZeroTrace.Disc.mk 0 (by simp), rfl⟩,
    fun p x => ⟨?_, ?_⟩⟩
  all_goals
    have hd : (⟨1, fun _ => roundUnknot, capFilling, fun _ => p, fun _ => x⟩ :
        LabelledFilling A _ _).degree = p + (0, 1 - (N : ℤ)) := by
      simp [LabelledFilling.degree, Surface.degree, hχ]
  · exact hd
  · exact Submodule.subset_span ⟨_, hd, rfl⟩

/-- The degree of a disc: in every theory some filling by a contractible surface with one ball
has the bidegree of its label moved by `(0, 1 - N)`. -/
theorem exists_degree_disc_filling : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
    ∃ (K : SphereLink) (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (F : Filling (Manifold.Orientation.euclidean 4) bd (fun _ : Fin 1 => K)),
      ContractibleSpace F.surface.carrier ∧ ∀ (p : ℤ × ℤ) (x : A.space K p),
        (⟨1, fun _ => K, F, fun _ => p, fun _ => x⟩ : LabelledFilling A _ _).degree =
          p + (0, 1 - (N : ℤ)) := by
  intro R _ N A
  have hc : ContractibleSpace capFilling.surface.carrier :=
    CapDiagram.contractibleSpace_range_capDisc
  refine ⟨roundUnknot, _, capFilling, hc, fun p x => ?_⟩
  simp [LabelledFilling.degree, Surface.degree,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible
      capFilling.surface.carrier]

/-- **Several balls.**  A filling may have two labelled balls. -/
theorem exists_two_labelled_balls : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
    ∃ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (F : LabelledFilling A (Manifold.Orientation.euclidean 4) bd),
      F.numBalls = 2 ∧ F.degree = 0 := by
  intro R _ N A
  let c : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![0, EuclideanSpace.single 0 3]
  have hb : Pairwise fun i j =>
      Disjoint (Ball.affine (c i) 1 one_pos).image (Ball.affine (c j) 1 one_pos).image :=
    fun i j hij => by
      change Disjoint (Ball.affine (c i) 1 one_pos).image (Ball.affine (c j) 1 one_pos).image
      rw [affine_image, affine_image]
      refine closedBall_disjoint_closedBall ?_
      fin_cases i <;> fin_cases j <;> simp [c, dist_eq_norm] at hij ⊢ <;> norm_num
  refine ⟨_, ⟨2, fun _ => SphereLink.empty, Filling.balls _ hb, 0, fun _ => 0⟩, rfl, ?_⟩
  exact (degree_empty N (0 : Fin 2 → ℤ × ℤ)).trans (by simp)

/-- **The bigrading.**  For every boundary link the module is the direct sum of its parts of given
bidegree. -/
theorem isInternal_gradedPiece : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] (o : Manifold.Orientation I W)
    (bd : OrientedFramedLink I W), DirectSum.IsInternal (SkeinModule.gradedPiece A o bd) :=
  fun A _ _ _ _ _ _ _ _ _ _ _ o bd => by
    classical
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Finsupp.iSupIndep_span_mkQ_fiber (skeinRelations A o bd) LabelledFilling.degree
        filter_mem_skeinRelations) SkeinModule.iSup_gradedPiece

/-- **The ball.**  The skein lasagna module of the closed 4-ball is the value of the algebra on the
empty link, bidegree by bidegree, over every ring, so over `ℤ`. -/
theorem exists_ball_linearEquiv : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
    ∃ (F : Filling (Manifold.ClosedBall.orientation 4)
        (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4))
        (fun _ : Fin 1 => SphereLink.empty))
      (Φ : (⨁ p, A.space SphereLink.empty p) ≃ₗ[R] SkeinModule A (Manifold.ClosedBall.orientation 4)
        (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4))),
      (∀ p (v : A.space SphereLink.empty p),
        Φ (DirectSum.of (fun p => A.space SphereLink.empty p) p v) =
          SkeinModule.mk ⟨1, fun _ => SphereLink.empty, F, fun _ => p, fun _ => v⟩) ∧
      ∀ p, Submodule.map Φ.toLinearMap
          (LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun p => A.space SphereLink.empty p) p)) =
        SkeinModule.gradedPiece A (Manifold.ClosedBall.orientation 4)
          (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4)) p := by
  intro R _ N A
  obtain ⟨hex, hiso⟩ := skeinModule_unitBall_equiv A
    (Manifold.ClosedBall.orientation 4) Manifold.ClosedBall.val isUnitBall_closedBall
    SphereLink.empty (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4))
    (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    ⟨by simp [OrientedFramedLink.empty], by simp [OrientedFramedLink.empty]⟩
    ⟨by simp [OrientedFramedLink.empty], by simp [OrientedFramedLink.empty]⟩
  obtain ⟨D, F, hD, hF, -⟩ := hex (1 / 2) (by norm_num) (by norm_num)
  exact ⟨F, hiso D F hD hF⟩

/-- **Where a label lives.**  The link in whose homology the label of a ball lies is the one that
the surface cuts out on the sphere of that ball: the points of the sphere that the parametrisation
sends into the surface. -/
theorem preimage_surface_eq_link : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] [T2Space W] (o : Manifold.Orientation I W) (bd : OrientedFramedLink I W)
    (F : LabelledFilling A o bd) (i : Fin F.numBalls),
    (F.filling.ball i).sphereMap ⁻¹' F.filling.surface.carrier = (F.link i).carrier := by
  intro R _ N A E _ _ H _ I W _ _ _ _ o bd F i
  obtain ⟨U, -, hU, -, hinj, -, -⟩ := (F.filling.ball i).exists_open'
  have hi : Function.Injective (F.filling.ball i).sphereMap := fun p q h =>
    Subtype.ext (hinj (hU (sphere_subset_closedBall p.2)) (hU (sphere_subset_closedBall q.2)) h)
  ext p
  rw [Set.mem_preimage, ← hi.mem_set_image (s := (F.link i).carrier),
    ← F.filling.inter_image' i]
  exact ⟨fun h => ⟨h, Set.mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩, And.left⟩

/-- **A filling is a skein with labels.**  Every labelled filling is some skein with, on each ball,
a label in the homology of that skein's own input link: nothing else is carried. -/
theorem exists_eq_ofFilling : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] [T2Space W] (o : Manifold.Orientation I W) (bd : OrientedFramedLink I W)
    (F : LabelledFilling A o bd),
    ∃ (n : ℕ) (L : Fin n → SphereLink) (G : Filling o bd L) (d : Fin n → ℤ × ℤ)
      (v : ∀ i, A.space (L i) (d i)), F = LabelledFilling.ofFilling G d v := by
  intro R _ N A E _ _ H _ I W _ _ _ _ o bd F
  obtain ⟨n, L, G, d, v⟩ := F
  refine ⟨n, L, G, d, v, ?_⟩
  have key : ∀ (m : ℕ) (e : Fin m ≃o Fin n), (⟨n, L, G, d, v⟩ : LabelledFilling A o bd) =
      ⟨m, fun i => L (e i), G.reindex e.toEquiv, fun i => d (e i), fun i => v (e i)⟩ := by
    intro m e
    obtain rfl : m = n := by simpa using Fintype.card_congr e.toEquiv
    obtain rfl : e = OrderIso.refl (Fin m) := Subsingleton.elim _ _
    rfl
  exact key _ (monoEquivOfFin (Fin n) rfl)

/-- **No compatible filling.**  If no surface outside balls bounds the link, there are no labelled
fillings and the module is zero. -/
theorem subsingleton_of_isEmpty_filling : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] [T2Space W] (o : Manifold.Orientation I W) (bd : OrientedFramedLink I W),
    (∀ (n : ℕ) (L : Fin n → SphereLink), IsEmpty (Filling o bd L)) →
      IsEmpty (LabelledFilling A o bd) ∧ Subsingleton (SkeinModule A o bd) := by
  intro R _ N A E _ _ H _ I W _ _ _ _ o bd h
  have hF : IsEmpty (LabelledFilling A o bd) := ⟨fun F => (h _ F.link).false F.filling⟩
  exact ⟨hF, ⟨fun x y => Quotient.inductionOn₂ x y fun u v =>
    congrArg Submodule.Quotient.mk (Subsingleton.elim u v)⟩⟩

/-- A circle of `ℝ⁴`, which has no boundary to hold it, has no fillings: its module is zero. -/
theorem exists_subsingleton_skeinModule : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
    ∃ bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)), bd.carrier.Nonempty ∧
      Subsingleton (SkeinModule A (Manifold.Orientation.euclidean 4) bd) := by
  intro R _ N A
  let c : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (HalfSpaceCap.circle t).1
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have hd : ∀ t, (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) =
      -Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := fun t => by
    rw [mfderiv_eq_fderiv]
    have h := ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))).add
      ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
    rw [show fderiv ℝ c t = _ from h.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  let K : Knot.Link (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 1 :=
    { toFun := fun _ => c
      contMDiff' := fun _ => HalfSpaceCap.contMDiff_coe_circle
      periodic' := fun _ t => by simp [c, HalfSpaceCap.circle]
      mfderiv_ne_zero' := fun _ t h => by
        have h0 : -Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
            Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) =
              (0 : EuclideanSpace ℝ (Fin 4)) :=
          (hd t).symm.trans (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L 1) h)
        have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 2)) h0
        simp at h1
        simpa [h1.1, h1.2] using Real.sin_sq_add_cos_sq t
      injective' := fun i j s t h => HalfSpaceCap.link.injective (Subtype.ext h) }
  let bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
    { tangents := {v | ∃ (i : Fin 1) (t : ℝ), ∃ a : ℝ, 0 < a ∧
        v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (K i) t (1 : ℝ)⟩}
      framing := {v | ∃ (_ : Fin 1) (t : ℝ), v = ⟨c t, e⟩}
      exists_parametrization' := ⟨1, K, fun _ t => ⟨c t, e⟩,
        fun _ x => Bundle.contMDiffAt_totalSpace.2 ⟨K.contMDiff 0 x,
          contMDiffAt_const (c := e) |>.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y => by simp)⟩,
        fun _ t => by
          show (⟨c (t + 2 * Real.pi), e⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = _
          rw [show c (t + 2 * Real.pi) = c t from K.periodic 0 t],
        fun _ _ => rfl,
        fun i t a h => by
          have h2 : e = a • (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) :=
            eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2
          rw [hd] at h2
          have h3 : e = (a • (-Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
              Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 4)) := h2
          simpa [e] using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) h3,
        rfl, rfl⟩ }
  have hc : bd.carrier.Nonempty := ⟨c 0, _, ⟨0, 0, 1, one_pos, rfl⟩, rfl⟩
  refine ⟨bd, hc, (subsingleton_of_isEmpty_filling A _ bd fun n L => ⟨fun F => ?_⟩).2⟩
  obtain ⟨x, hx⟩ := hc
  have hi : x ∈ (𝓡 4).interior (EuclideanSpace ℝ (Fin 4)) := BoundarylessManifold.isInteriorPoint
  exact (𝓡 4).disjoint_interior_boundary.le_bot ⟨hi, (F.inter_boundary'.ge hx).2⟩

/-- **A link that is not null-homologous.**  The circle over a point of the boundary sphere of
`S¹ × B³`, framed along the sphere, has no fillings, so for every lasagna algebra the module is
zero. -/
theorem exists_subsingleton_skeinModule_core : ∀ {R : Type} [CommRing R] {N : ℕ}
    (A : Theory.{0} R N)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 3)) (Circle × Manifold.ClosedBall 3)),
    ∃ bd : OrientedFramedLink ((𝓡 1).prod (𝓡∂ 3)) (Circle × Manifold.ClosedBall 3),
      (∃ p, bd.carrier = {x | x.2 = p}) ∧
      bd.tangents ∪ bd.framing ⊆ (Manifold.tangentBundleWithBoundary _ _).2 0 ∧
      Subsingleton (SkeinModule A o bd) := by
  intro R _ N A o
  obtain ⟨bd, hc, hb, h⟩ := exists_link_isEmpty_filling
  exact ⟨bd, hc, hb, (subsingleton_of_isEmpty_filling A o bd (h o)).2⟩

/-- **The case of `KhR₂`.**  For every lasagna algebra of `gl₂` Khovanov–Rozansky homology the
module of the closed 4-ball with empty link is a line in bidegree `(0, 0)` and nothing else. -/
theorem gradedPiece_closedBall_khRTwo : ∀ (k : Type) [Field k] [CharZero k] (A : Theory.{0} k 2),
    A.IsKhRTwo →
      Nonempty (SkeinModule.gradedPiece A (Manifold.ClosedBall.orientation 4)
        (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4)) (0, 0) ≃ₗ[k] k) ∧
      ∀ p, p ≠ (0, 0) → SkeinModule.gradedPiece A (Manifold.ClosedBall.orientation 4)
        (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4)) p = ⊥ := by
  intro k _ _ A hA
  classical
  obtain ⟨F, Φ, -, hp⟩ := exists_ball_linearEquiv A
  constructor
  · obtain ⟨e⟩ := KhovanovTheorySanity.space_empty hA
    let i := Φ.toLinearMap ∘ₗ DirectSum.lof k (ℤ × ℤ) (fun p => A.space SphereLink.empty p) (0, 0)
    have hi : Function.Injective i :=
      Φ.injective.comp (DirectSum.of_injective (β := fun p => A.space SphereLink.empty p) (0, 0))
    exact ⟨((LinearEquiv.ofEq _ _ ((hp (0, 0)).symm.trans (LinearMap.range_comp _ _).symm)).trans
      (LinearEquiv.ofInjective i hi).symm).trans e⟩
  · intro p h0
    rw [← hp p, Submodule.map_eq_bot_iff, LinearMap.range_eq_bot]
    ext v
    rw [KhovanovTheorySanity.space_empty_eq_zero hA p v h0]
    simp

end further

section anyTheory

open scoped TensorProduct

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- **The skein of a filling.**  The labels on a fixed skein give a linear map on the tensor
product `Z(Σ) = ⨂ Z(Kᵢ)` of its input links. -/
theorem SkeinModule.exists_linearMap_piTensorProduct {n : ℕ} (L : Fin n → SphereLink)
    (F : Filling o bd L) (d : Fin n → ℤ × ℤ) :
    ∃ φ : (⨂[R] i, A.space (L i) (d i)) →ₗ[R] SkeinModule A o bd,
      ∀ v : ∀ i, A.space (L i) (d i),
        φ (PiTensorProduct.tprod R v) = SkeinModule.mk ⟨n, L, F, d, v⟩ := by
  refine ⟨PiTensorProduct.lift
    { toFun := fun v => SkeinModule.mk (⟨n, L, F, d, v⟩ : LabelledFilling A o bd)
      map_update_add' := fun {inst} v i x y => ?_
      map_update_smul' := fun {inst} v i a x => ?_ }, fun v => PiTensorProduct.lift.tprod v⟩
  · obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    simpa using SkeinModule.mk_update L F d v i 1 1 x y
  · obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    simpa using SkeinModule.mk_update L F d v i a 0 x 0

/-- **The numbering is forgotten.**  Numbering the same balls in another order multiplies the class
by the Koszul sign, whichever permutation it is. -/
theorem SkeinModule.mk_renumber {n : ℕ} {L : Fin n → SphereLink} (F : Filling o bd L)
    (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) (e : Fin n ≃ Fin n) :
    (SkeinModule.mk ⟨n, fun i => L (e i), F.reindex e, fun i => d (e i), fun i => v (e i)⟩ :
        SkeinModule A o bd) =
      (koszulSign e (fun i => d (e i)) : ℤ) • SkeinModule.mk ⟨n, L, F, d, v⟩ := by
  have hid : ∀ K : SphereLink, K.IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K :=
    fun K => ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
  refine Eq.trans ((Submodule.Quotient.eq (skeinRelations A o bd)).2
    (Submodule.subset_span (Or.inl (Or.inr ?_)))) rfl
  exact ⟨⟨n, fun i => L (e i), F.reindex e, fun i => d (e i), fun i => v (e i)⟩, ⟨n, L, F, d, v⟩,
    fun _ => Diffeomorph.refl I W ∞, e, fun _ => Diffeomorph.refl _ _ ∞,
    contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    ⟨by simp [Filling.reindex], by simp [Filling.reindex, tangentMap_id],
      by simp [Filling.reindex, tangentMap_id], fun i => by simp [Filling.reindex],
      fun i p => rfl, fun _ => Manifold.Orientation.Preserves.id _, fun i => hid _⟩,
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm, rfl⟩

/-- **Parametrisations are forgotten.**  Two fillings with the same surface and the same balls,
whose parametrisations of the spheres differ by orientation-preserving diffeomorphisms of the
sphere, have the same class when the labels correspond by naturality. -/
theorem SkeinModule.mk_reparametrise {n : ℕ} {L L' : Fin n → SphereLink} (F : Filling o bd L)
    (F' : Filling o bd L')
    (g : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g i))
    (hS : F'.surface = F.surface) (hball : ∀ i, (F'.ball i).image = (F.ball i).image)
    (hsphere : ∀ i p, (F'.ball i).sphereMap (g i p) = (F.ball i).sphereMap p)
    (hL : ∀ i, (L i).IsMappedTo (g i) (L' i)) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    (SkeinModule.mk ⟨n, L', F', d,
        fun i => A.transport (g i) (hg i) (L i) (L' i) (hL i) (d i) (v i)⟩ : SkeinModule A o bd) =
      SkeinModule.mk ⟨n, L, F, d, v⟩ := by
  refine (((Submodule.Quotient.eq (skeinRelations A o bd)).2
    (Submodule.subset_span (Or.inl (Or.inr ?_))))).symm
  refine ⟨⟨n, L, F, d, v⟩, ⟨n, L', F', d,
      fun i => A.transport (g i) (hg i) (L i) (L' i) (hL i) (d i) (v i)⟩,
    fun _ => Diffeomorph.refl I W ∞, Equiv.refl _, g, contMDiff_snd, fun _ => rfl,
    fun _ _ _ => rfl, ⟨by simp [hS], by simp [hS, tangentMap_id], by simp [hS, tangentMap_id],
      fun i => by simp [hball], fun i p => (hsphere i p).symm, hg, hL⟩, fun i => rfl, ?_⟩
  rw [koszulSign_of_strictMono strictMono_id, Units.val_one, one_smul]

/-- **Only the bare balls count.**  Two skeins with the same surface and the same balls, however
these are numbered and parametrised, carry the same labels: there are a bijection of the numbers and
isomorphisms of the spaces of labels, and corresponding labels give the same class. -/
theorem SkeinModule.exists_labelEquiv_of_range_image_eq {n n' : ℕ} {L : Fin n → SphereLink}
    {L' : Fin n' → SphereLink} (F : Filling o bd L) (F' : Filling o bd L')
    (hS : F'.surface = F.surface)
    (hB : (Set.range fun j => (F'.ball j).image) = Set.range fun i => (F.ball i).image) :
    ∃ (e : Fin n ≃ Fin n') (t : ∀ i p, A.space (L i) p ≃ₗ[R] A.space (L' (e i)) p),
      ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        (SkeinModule.mk ⟨n, fun i => L' (e i), F'.reindex e, d, fun i => t i (d i) (v i)⟩ :
          SkeinModule A o bd) = SkeinModule.mk ⟨n, L, F, d, v⟩ := by
  obtain ⟨e, g, -, -, -, hb, hs, hg, hL⟩ :=
    FurtherNotions.LasagnaBalls.exists_isCarriedTo_id F F' hS hB
  refine ⟨e, fun i => A.transport (g i) (hg i) (L i) (L' (e i)) (hL i), fun d v =>
    SkeinModule.mk_reparametrise F (F'.reindex e) g hg hS (fun i => ?_) (fun i p => (hs i p).symm)
      hL d v⟩
  exact (hb i).symm.trans (Set.image_id _)

/-- **Link homology is recovered.**  For a framed link of the sphere, seen in the boundary of the
closed 4-ball, the module is the link's value in the algebra, bidegree by bidegree. -/
theorem exists_ball_linearEquiv_link : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (L : SphereLink) (bd : OrientedFramedLink (𝓡∂ 4) (Manifold.ClosedBall 4))
    (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
    bd.IsMappedTo Manifold.ClosedBall.val K →
    L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K →
    ∃ (F : Filling (Manifold.ClosedBall.orientation 4) bd (fun _ : Fin 1 => L))
      (Φ : (⨁ p, A.space L p) ≃ₗ[R] SkeinModule A (Manifold.ClosedBall.orientation 4) bd),
      (∀ p (v : A.space L p), Φ (DirectSum.of (fun p => A.space L p) p v) =
        SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩) ∧
      ∀ p, Submodule.map Φ.toLinearMap
          (LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun p => A.space L p) p)) =
        SkeinModule.gradedPiece A (Manifold.ClosedBall.orientation 4) bd p := by
  intro R _ N A L bd K hbd hL
  obtain ⟨hex, hiso⟩ := skeinModule_unitBall_equiv A (Manifold.ClosedBall.orientation 4)
    Manifold.ClosedBall.val isUnitBall_closedBall L bd K hbd hL
  obtain ⟨D, F, hD, hF, -⟩ := hex (1 / 2) (by norm_num) (by norm_num)
  exact ⟨F, hiso D F hD hF⟩

end anyTheory

section khovanovRozansky

open scoped TensorProduct

/-- The part of bidegree `p` of the module of the closed 4-ball is the value of the link there. -/
theorem nonempty_gradedPiece_equiv_space {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (L : SphereLink) (bd : OrientedFramedLink (𝓡∂ 4) (Manifold.ClosedBall 4))
    (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hbd : bd.IsMappedTo Manifold.ClosedBall.val K)
    (hL : L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) (p : ℤ × ℤ) :
    Nonempty (SkeinModule.gradedPiece A (Manifold.ClosedBall.orientation 4) bd p ≃ₗ[R]
      A.space L p) := by
  classical
  obtain ⟨-, Φ, -, hp⟩ := exists_ball_linearEquiv_link A L bd K hbd hL
  let i := Φ.toLinearMap ∘ₗ DirectSum.lof R (ℤ × ℤ) (fun p => A.space L p) p
  have hi : Function.Injective i :=
    Φ.injective.comp (DirectSum.of_injective (β := fun p => A.space L p) p)
  exact ⟨(LinearEquiv.ofEq _ _ ((hp p).symm.trans (LinearMap.range_comp _ _).symm)).trans
    (LinearEquiv.ofInjective i hi).symm⟩

/-- **`KhR_N` of a link is recovered.**  For functorial `gl_N` Khovanov–Rozansky homology over any
ring, so over `ℤ`, the module of the closed 4-ball with a drawn link in its boundary is the
homology of the diagram, bidegree by bidegree. -/
theorem gradedPiece_closedBall_khR : ∀ {N : ℕ} {k : Type} [CommRing k] (A : Theory.{0} k N),
    FoamCat.IsFoamKhRAlgebra A → ∀ (X : FoamCat.DrawnLink) (L : SphereLink),
      IsVerticalLink L X.link →
    ∀ (bd : OrientedFramedLink (𝓡∂ 4) (Manifold.ClosedBall 4))
      (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      bd.IsMappedTo Manifold.ClosedBall.val K →
      L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4))) K →
      ∀ p, Nonempty (SkeinModule.gradedPiece A (Manifold.ClosedBall.orientation 4) bd p ≃ₗ[k]
        FoamCat.KhR.part N k X.diagram (FoamCat.framedDegree N X p)) := by
  intro N k _ A hA X L hL bd K hbd hLK p
  obtain ⟨e, -⟩ := hA
  obtain ⟨f⟩ := nonempty_gradedPiece_equiv_space A L bd K hbd hLK p
  exact ⟨f.trans (e X L hL p)⟩

/-- **Khovanov homology is recovered.**  For `gl₂` the module of the closed 4-ball with the framed
mirror image of the link of a diagram `D` in its boundary is the Khovanov homology of `D`, in the
bidegrees of `KhR₂`. -/
theorem gradedPiece_closedBall_khovanov : ∀ (k : Type) [CommRing k] [Module.Flat ℤ k]
    (A : Theory.{0} k 2), A.IsKhRTwo → ∀ (so : StateOrders)
      (D : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame D.toCode), D.IsPlaneRecord F →
    ∀ L : SphereLink, IsVerticalMirror L F.link →
    ∀ (bd : OrientedFramedLink (𝓡∂ 4) (Manifold.ClosedBall 4))
      (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      bd.IsMappedTo Manifold.ClosedBall.val K →
      L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4))) K →
      ∀ p, Nonempty (SkeinModule.gradedPiece A (Manifold.ClosedBall.orientation 4) bd p ≃ₗ[k]
        (khRTwoPart so D p).baseChange k) := by
  intro k _ _ A hA so D F hF L hL bd K hbd hLK p
  obtain ⟨e, -⟩ := hA.shellLaw so
  obtain ⟨f⟩ := nonempty_gradedPiece_equiv_space A L bd K hbd hLK p
  exact ⟨f.trans (e D F hF L hL p)⟩

end khovanovRozansky

section colimit

/-- **The colimit.**  To map the module linearly is to give a value to each labelled filling that
is linear in the labels, kept by isotopies up to the sign of renumbering and kept by evaluation of
the balls inside a bigger ball. -/
theorem SkeinModule.existsUnique_lift {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}
    {M : Type} [AddCommGroup M] [Module R M]
    (f : LabelledFilling A o bd → M)
    (hlin : linearityRelators A o bd ⊆ LinearMap.ker (Finsupp.linearCombination R f))
    (hiso : isotopyRelators A o bd ⊆ LinearMap.ker (Finsupp.linearCombination R f))
    (heval : evaluationRelators A o bd ⊆ LinearMap.ker (Finsupp.linearCombination R f)) :
    ∃! φ : SkeinModule A o bd →ₗ[R] M, ∀ F, φ (SkeinModule.mk F) = f F := by
  let φ : SkeinModule A o bd →ₗ[R] M := Submodule.liftQ _ (Finsupp.linearCombination R f)
    (Submodule.span_le.2 (Set.union_subset (Set.union_subset hlin hiso) heval))
  refine ⟨φ, fun F => (Submodule.liftQ_apply _ _ _).trans (by simp), fun ψ hψ => ?_⟩
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => exact (congrArg ψ (map_zero _)).trans ((map_zero ψ).trans
      ((congrArg φ (map_zero _)).trans (map_zero φ)).symm)
  | add a b ha hb => exact (congrArg ψ (map_add _ a b)).trans ((map_add ψ _ _).trans
      ((congrArg₂ (· + ·) ha hb).trans
        ((congrArg φ (map_add _ a b)).trans (map_add φ _ _)).symm))
  | single F r =>
    have e : (skeinRelations A o bd).mkQ (Finsupp.single F r) =
        r • (skeinRelations A o bd).mkQ (Finsupp.single F 1) := by
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (congrArg ψ e).trans ((map_smul ψ r _).trans ((congrArg (r • ·) ((hψ F).trans
      ((Submodule.liftQ_apply _ _ _).trans (by simp)).symm)).trans
        ((congrArg φ e).trans (map_smul φ r _)).symm))

end colimit

end Lasagna

end
