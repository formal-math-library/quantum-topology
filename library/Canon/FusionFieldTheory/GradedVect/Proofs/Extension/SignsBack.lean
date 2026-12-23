/-
Classes of signs as classes of a space with an equivariant map from the independent tuples.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClassesTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignClasses
import Canon.Lemmas.FusionFieldTheory.Extension.SphereMaps

/-!
# From classes of signs back to classes of frames

A map from the independent tuples of tangent vectors to a space of points, equivariant for the
rotations, turns classes of signs into classes of that space: a sign is a coset of the rotations,
the tuple is pulled back by a member of the coset and paired with its image. In the plane the
independent pairs map equivariantly to the non-zero sequences of plane vectors, entry by entry.

## Main definitions

* `FusionFieldTheory.Extension.signsBack ψ hψ`: bordisms with classes of signs as bordisms with
  classes of points.
* `FusionFieldTheory.Extension.pairSequence`: pairs of tangent vectors as sequences.

## Main results

* `FusionFieldTheory.Extension.signsBackValue_pos`: the value at a positive sign.
* `FusionFieldTheory.Extension.pairSequence_frameSMul`: equivariance of the sequences.
-/

open CategoryTheory Set Matrix Canon Canon.Bordism
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace FusionFieldTheory.Extension

section MapOn

variable {n : ℕ} {D E : FieldType n} (S : Set D.Value) (hS : ∀ W x, D.IsAdmissible W x → x ∈ S)
  (v : C(S, E.Value))
  (hv : ∀ W (x : S), D.IsAdmissible W x.1 → E.IsAdmissible W (v x))

/-- The map of bordisms with fields induced by a map of values defined where the admissible
values lie. -/
def fieldBordMapOn : fieldBord D ⟶ fieldBord E where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ ⟨σ.1, ({
        value := fun p ↦ v ⟨(σ.2 : TangentField D σ.1.total).value p,
          hS _ _ ((σ.2 : TangentField D σ.1.total).isAdmissible p)⟩
        continuous_value := v.continuous.comp
          ((σ.2 : TangentField D σ.1.total).continuous_value.subtype_mk _)
        isAdmissible := fun p ↦ hv _ _ ((σ.2 : TangentField D σ.1.total).isAdmissible p) } :
        TangentField E σ.1.total)⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

end MapOn

variable {n : ℕ}

/-- Tuples changed by an orthogonal matrix stay independent. -/
theorem linearIndependent_frameSMul (g : Matrix.orthogonalGroup (Fin n) ℝ) {v : Fin n → Ambient n}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (Canon.frameSMul g v) :=
  (TwoDim.isAdmissible_frameSMul g (W := ⊤) ⟨hv, fun _ ↦ trivial⟩).1

/-- The independent tuples of tangent vectors. -/
abbrev IndependentTuples (n : ℕ) : Type :=
  {v : Fin n → Ambient n // LinearIndependent ℝ v}

/-- A matrix changing an independent tuple. -/
def changeTuple (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : IndependentTuples n) :
    IndependentTuples n :=
  ⟨Canon.frameSMul g v.1, linearIndependent_frameSMul g v.2⟩

/-- The change of tuples is continuous in both arguments. -/
theorem continuous_changeTuple {X : Type} [TopologicalSpace X]
    {g : X → Matrix.orthogonalGroup (Fin n) ℝ} {v : X → IndependentTuples n}
    (hg : Continuous g) (hv : Continuous v) : Continuous fun x ↦ changeTuple (g x) (v x) :=
  (TwoDim.continuous_frameSMul hg (continuous_subtype_val.comp hv)).subtype_mk _

/-- Classes of signs with an independent tuple. -/
def independentClasses (n : ℕ) : Set (structureClassType n (Signs n)).Value :=
  {c | ∀ u v, c = Quotient.mk _ (u, v) → LinearIndependent ℝ v}

/-- Admissible classes have independent tuples. -/
theorem mem_independentClasses {W : Submodule ℝ (Ambient n)}
    {c : (structureClassType n (Signs n)).Value}
    (hc : (structureClassType n (Signs n)).IsAdmissible W c) : c ∈ independentClasses n :=
  fun u v h ↦ (hc u v h).1

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (ψ : C(IndependentTuples n, P))

/-- The class of the image of a tuple, with the tuple. -/
def tupleClass (w : IndependentTuples n) : (structureClassType n P).Value :=
  Quotient.mk _ (ψ w, w.1)

variable (hψ : ∀ (g : Matrix.rotationGroup n) (v : IndependentTuples n),
  ψ (changeTuple g.1 v) = g.1 • ψ v)

include hψ in
/-- The class of the image of a tuple does not see rotations. -/
theorem tupleClass_changeTuple (g : Matrix.rotationGroup n) (w : IndependentTuples n) :
    tupleClass ψ (changeTuple g.1 w) = tupleClass ψ w :=
  (Quotient.sound (s := structureClassSetoid P) ⟨g.1, (hψ g w).symm, rfl⟩).symm

/-- A matrix and a tuple, as the class of the sign of the matrix with the tuple. -/
def signedTuple (n : ℕ) (x : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → Ambient n)) :
    (structureClassType n (Signs n)).Value :=
  Quotient.mk _ (QuotientGroup.mk x.1, x.2)

/-- Signed tuples cover the classes by an open quotient map. -/
theorem isOpenQuotientMap_signedTuple : IsOpenQuotientMap (signedTuple n) :=
  (isOpenQuotientMap_class (P := Signs n)).comp
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id)

/-- The class of the pulled back tuple, on signed tuples with independent tuple. -/
def signedBack : C(signedTuple n ⁻¹' independentClasses n, (structureClassType n P).Value) :=
  ⟨fun x ↦ tupleClass ψ (changeTuple x.1.1⁻¹ ⟨x.1.2, x.2 _ _ rfl⟩),
    continuous_quotient_mk'.comp (((ψ.continuous.prodMk continuous_subtype_val)).comp
      (continuous_changeTuple (continuous_fst.comp continuous_subtype_val).inv
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))⟩

include hψ in
/-- Signed tuples of one class have one pulled back class. -/
theorem signedBack_congr {x y : signedTuple n ⁻¹' independentClasses n}
    (h : signedTuple n x.1 = signedTuple n y.1) : signedBack ψ x = signedBack ψ y := by
  obtain ⟨a, h₁, h₂⟩ := Quotient.exact h
  have hk : x.1.1⁻¹ * (a⁻¹ * y.1.1) ∈ Matrix.rotationGroup n := by
    rw [← mul_assoc, ← _root_.mul_inv_rev]
    exact QuotientGroup.eq.1 h₁
  have e : changeTuple x.1.1⁻¹ ⟨x.1.2, x.2 _ _ rfl⟩ =
      changeTuple (⟨_, hk⟩ : Matrix.rotationGroup n).1
        (changeTuple y.1.1⁻¹ ⟨y.1.2, y.2 _ _ rfl⟩) := by
    refine Subtype.ext ?_
    change Canon.frameSMul x.1.1⁻¹ x.1.2 =
      Canon.frameSMul (x.1.1⁻¹ * (a⁻¹ * y.1.1)) (Canon.frameSMul y.1.1⁻¹ y.1.2)
    rw [← h₂, ← Canon.frameSMul_mul, ← Canon.frameSMul_mul]
    congr 1
    group
  change tupleClass ψ _ = tupleClass ψ _
  rw [e, tupleClass_changeTuple ψ hψ]

/-- **A class of signs as a class of points**: pull the tuple back along the sign. -/
def signsBackValue : C(independentClasses n, (structureClassType n P).Value) :=
  (isOpenQuotientMap_signedTuple.restrictPreimage (independentClasses n)).isQuotientMap.lift
    (f := ⟨_, isOpenQuotientMap_signedTuple.continuous.restrictPreimage⟩) (signedBack ψ)
    fun _ _ h ↦ signedBack_congr ψ hψ (congrArg Subtype.val h)

/-- The value on a signed tuple. -/
theorem signsBackValue_signedTuple (x : signedTuple n ⁻¹' independentClasses n) :
    signsBackValue ψ hψ ⟨signedTuple n x.1, x.2⟩ = signedBack ψ x :=
  DFunLike.congr_fun ((isOpenQuotientMap_signedTuple.restrictPreimage
      (independentClasses n)).isQuotientMap.lift_comp
    (f := ⟨_, isOpenQuotientMap_signedTuple.continuous.restrictPreimage⟩) (signedBack ψ)
    fun _ _ h ↦ signedBack_congr ψ hψ (congrArg Subtype.val h)) x

/-- The class at a positive sign is that of the image of the tuple. -/
theorem signsBackValue_pos (v : IndependentTuples n)
    (hv : (Quotient.mk _ (QuotientGroup.mk 1, v.1) : (structureClassType n (Signs n)).Value) ∈
      independentClasses n) :
    signsBackValue ψ hψ ⟨_, hv⟩ = Quotient.mk _ (ψ v, v.1) := by
  refine (signsBackValue_signedTuple ψ hψ ⟨(1, v.1), hv⟩).trans ?_
  refine congrArg (tupleClass ψ) (Subtype.ext ?_)
  change Canon.frameSMul (1 : Matrix.orthogonalGroup (Fin n) ℝ)⁻¹ v.1 = v.1
  rw [inv_one, Canon.frameSMul_one]

/-- The classes of points over admissible classes of signs are admissible. -/
theorem isAdmissible_signsBackValue (W : Submodule ℝ (Ambient n)) (c : independentClasses n)
    (hc : (structureClassType n (Signs n)).IsAdmissible W c.1) :
    (structureClassType n P).IsAdmissible W (signsBackValue ψ hψ c) := by
  obtain ⟨c, hc'⟩ := c
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_signedTuple.surjective c
  rw [signsBackValue_signedTuple ψ hψ ⟨x, hc'⟩]
  intro u v h
  obtain ⟨g, -, hg⟩ := Quotient.exact h
  obtain ⟨hli, hspan⟩ := hc _ _ rfl
  change Canon.frameSMul g (Canon.frameSMul x.1⁻¹ x.2) = v at hg
  subst hg
  exact ⟨linearIndependent_frameSMul _ (linearIndependent_frameSMul _ hli),
    (span_range_frameSMul _ _).trans ((span_range_frameSMul _ _).trans hspan)⟩

/-- **Bordisms with classes of signs as bordisms with classes of points.** -/
def signsBack :
    fieldBord (structureClassType n (Signs n)) ⟶ fieldBord (structureClassType n P) :=
  fieldBordMapOn (independentClasses n) (fun _ _ h ↦ mem_independentClasses h)
    (signsBackValue ψ hψ) (isAdmissible_signsBackValue ψ hψ)

section Pairs

/-- The coordinates of a vector of the ambient space in one sequence: first the times. -/
def coordinate (i : ℕ) : Ambient 2 →L[ℝ] ℝ :=
  if h : i < 2 then (ContinuousLinearMap.proj ⟨i, h⟩).comp
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 2 → ℝ))
  else (ContinuousLinearMap.proj (i - 2)).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin 2 → ℝ))

/-- A vector with no coordinate is zero. -/
theorem eq_zero_of_coordinate {x : Ambient 2} (h : ∀ i, coordinate i x = 0) : x = 0 := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simpa [coordinate] using h (j + 2)
  · simpa [coordinate, j.2] using h j.1

/-- The coordinates of an independent pair, two at a time, as a non-zero sequence. -/
def pairSequence : C(IndependentTuples 2, Sequences) :=
  ⟨fun v ↦ ⟨fun i a ↦ coordinate i (v.1 a), fun h ↦ v.2.ne_zero 0
      (eq_zero_of_coordinate fun i ↦ congrFun (congrFun h i) 0)⟩,
    Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun a ↦
      (coordinate i).continuous.comp ((continuous_apply a).comp continuous_subtype_val)) _⟩

/-- The sequence of a rotated pair is the rotated sequence. -/
theorem pairSequence_frameSMul (g : Matrix.rotationGroup 2) (v : IndependentTuples 2) :
    pairSequence (changeTuple g.1 v) = g • pairSequence v :=
  Subtype.ext (funext fun i ↦ funext fun a ↦ by
    change coordinate i (∑ b, g.1.1 a b • v.1 b) = (g.1.1 *ᵥ fun b ↦ coordinate i (v.1 b)) a
    simp [Matrix.mulVec, dotProduct, map_smul])

end Pairs

end FusionFieldTheory.Extension
