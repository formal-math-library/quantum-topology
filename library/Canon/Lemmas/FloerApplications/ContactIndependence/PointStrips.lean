/-
Strips of families on the zero-fold symmetric product.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Mathlib.Tactic

/-!
# Signs of strips in dimension zero

On a one-point space the sign that a system of orientations gives to a framing is the sign of its
determinant, so every strip of every family has the sign `1`, and the signed count on the
zero-fold symmetric product is one at multiplicity zero and zero elsewhere.

## Main results

* `FarFloer.ContactIndependence.PointStrips.hasStripSign_point_iff`: the sign of a strip.
* `FarFloer.ContactIndependence.PointStrips.signedStripCount_point`: the signed count.
-/

noncomputable section

namespace FarFloer.ContactIndependence.PointStrips

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer FloerAnalysis
open HeegaardFloer.PointOrientation (nullOperator nullSign operator_eq isFraming_iff
  isFraming_empty transport_eq nullSign_mul_relSign relSign_self_null transportSign_null
  isUnit_nullSign nullSign_append)

section Point

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] [Subsingleton X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)} {Tα Tβ : Set X}

/-- Every representative on a one-point space lies over every class. -/
theorem isOver_point {x y : ↥(Tα ∩ Tβ)} (r : StripRep 0 X)
    (φ : WhitneyClass Tα Tβ (x : X) y) : r.IsOver φ := by
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) X) :=
    ⟨fun v w => Bundle.TotalSpace.ext (Subsingleton.elim _ _)
      (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))⟩
  have hv : ∀ (S : Set X) (q p : X), p ∈ S → tangentVectors (d := 0) S q = univ := fun S q p hp =>
    eq_univ_of_forall fun v => ⟨fun _ => q, contMDiff_const,
      range_subset_iff.2 fun _ => Subsingleton.elim p q ▸ hp, rfl, Subsingleton.elim _ _⟩
  have hi : ∀ A : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), A '' realVectors 0 = univ := fun A =>
    eq_univ_of_forall fun v => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
  have he : ∀ (z : X) (σ : ℤˣ), r.HasEnd z σ := fun z σ =>
    ⟨0, 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
      ⟨0, fun _ _ _ => by convert mem_extChartAt_source (I := 𝓘(ℝ, Fin 0 → ℂ)) z⟩,
      PointOrientation.convergesAtEnd_subsingleton _ _ σ,
      PointOrientation.convergesAtEnd_subsingleton _ _ σ,
      PointOrientation.convergesAtEnd_subsingleton _ _ σ⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  refine ⟨⟨u, hu, rfl, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    contMDiffOn_of_subsingleton, contDiffOn_const.congr fun _ _ => Subsingleton.elim _ (0 : _),
    fun t => ⟨(hi _).trans (hv _ _ _ x.2.1).symm, (hi _).trans (hv _ _ _ x.2.2).symm⟩, he _ _,
    he _ _⟩

/-- On a one-point space the orientation is forced: the sign of the determinant. -/
theorem sign_point (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X} (hJ : J ∈ 𝒥)
    (r : StripRep 0 X) {b : StripBorder 0}
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    o.sign φ J r b = nullSign b := by
  obtain rfl : x = y := Subtype.ext (Subsingleton.elim _ _)
  have hop := operator_eq r J
  have : Subsingleton (StripRep 0 X) :=
    inferInstanceAs (Subsingleton ((ℝ × ℝ → X) × _ × _ × _))
  have he := isFraming_empty
  have key : ∀ b', b'.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) →
      o.sign φ J r b' = o.sign φ J r PointOrientation.emptyBorder * nullSign b' := fun b' hb' => by
    have := o.sign_mul_relSign φ J r PointOrientation.emptyBorder b' hJ (isOver_point r φ)
      (hop ▸ he) (hop ▸ hb')
    rwa [hop] at this
  obtain ⟨T₀, hT⟩ := o.sign_glue φ φ J r r PointOrientation.emptyBorder
    PointOrientation.emptyBorder 0 hJ (isOver_point r φ) (isOver_point r φ)
    (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ _ => Subsingleton.elim _ _) (hop ▸ he) (hop ▸ he)
  have hglue := hT T₀ le_rfl φ (isOver_point _ φ)
  rw [transport_eq, transport_eq, Subsingleton.elim (r.glue r T₀) r,
    key _ (nullSign_append he he).1, (nullSign_append he he).2,
    show nullSign PointOrientation.emptyBorder = 1 from relSign_self_null he] at hglue
  rcases o.sign_eq_one_or φ J r PointOrientation.emptyBorder hJ (isOver_point r φ)
    (hop ▸ he) with h | h
  · rw [key b hb, h, one_mul]
  · rw [h] at hglue
    norm_num [PointOrientation.emptyBorder, StripRep.gluingSign] at hglue

variable {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y}

/-- Value: in dimension zero the sign of every strip of every family is `1`, and no other. -/
theorem hasStripSign_point_iff (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) X) (T : ℝ) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin 0 → ℂ) K Tα Tβ (x : X) y φ) (ε : ℤ) :
    HasStripSign o J K T φ u ε ↔ ε = 1 := by
  have hfam : ∀ (r : StripRep 0 X) K', familyOperator r K' = nullOperator := fun r K' =>
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  have hee : emptyBorder 0 = PointOrientation.emptyBorder := rfl
  constructor
  · rintro ⟨-, -, r, f, σ, -, -, -, -, hf, hσ, rfl⟩
    rw [operator_eq] at hf
    simp only [hfam] at hσ
    rw [sign_point o φ hJ r hf, TransportSign.eq_sign hσ (transportSign_null hf), mul_comm, hee,
      ← nullSign_mul_relSign hf isFraming_empty]
    exact relSign_self_null isFraming_empty
  · rintro rfl
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep φ
    let r : StripRep 0 X := (fun _ => (x : X), 0, 0, 0)
    refine ⟨hJ, hu, r, PointOrientation.emptyBorder, 1, isOver_point r _,
      fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _,
      hee ▸ (hfam r K).symm ▸ isFraming_empty, (operator_eq r J).symm ▸ isFraming_empty, ?_, ?_⟩
    · simp only [hfam, hee]
      simpa [relSign_self_null isFraming_empty] using
        transportSign_null (b' := PointOrientation.emptyBorder) isFraming_empty
    · exact ((one_mul _).trans ((sign_point o _ hJ r isFraming_empty).trans
        (relSign_self_null isFraming_empty))).symm

/-- Example: a strip of dimension zero has the sign `1`, so `stripSign` gives it `1`. -/
theorem stripSign_point (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) X) (T : ℝ) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin 0 → ℂ) K Tα Tβ (x : X) y φ) :
    stripSign o J K T φ u = 1 := by
  rw [stripSign, show {ε : ℤ | HasStripSign o J K T φ u ε} = {1} from
    ext (hasStripSign_point_iff o hJ K T u hu), finsum_mem_singleton]

end Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (a b : Fin 0 → Set S) (z : S)

/-- Value: on the zero-fold symmetric product a family counts one strip at multiplicity zero,
with the sign `1`, and none elsewhere. -/
theorem signedStripCount_point
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)} (hJ : J ∈ 𝒥)
    (K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) (T : ℝ)
    (x y : ↥(torus a ∩ torus b)) (n : ℤ) :
    signedStripCount z o J K T x y n = if n = 0 then 1 else 0 := by
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => Bundle.TotalSpace.ext (Subsingleton.elim _ _)
      (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))⟩
  have hu := PointModel.isWhitneyDisk_disk (S := S) SymmetricProductSpace.mk a b
    (x : SymmetricProductSpace S 0) y
  let φ₀ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S 0) y :=
    Quot.mk _ ⟨_, hu⟩
  have hall : ∀ φ, φ = φ₀ := fun φ =>
    PointModel.whitneyClass_eq SymmetricProductSpace.mk a b _ _ φ φ₀
  unfold signedStripCount
  rw [finsum_eq_single _ φ₀ fun φ hφ => absurd (hall φ) hφ]
  have hiff : ((∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ₀ μ ↔ μ = 0) ∧
      ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ₀ m ↔ m = n) ↔ n = 0 := by
    refine ⟨fun h => ((h.2 0).1 ((PointModel.hasClassMultiplicity_iff _ a b z φ₀ 0).2 rfl)).symm,
      ?_⟩
    rintro rfl
    exact ⟨PointModel.hasClassMaslovIndex_iff _ a b φ₀,
      PointModel.hasClassMultiplicity_iff _ a b z φ₀⟩
  simp only [hiff]
  split_ifs
  · have hset : continuationModuli 𝓘(ℝ, Fin 0 → ℂ) K (torus a) (torus b)
        (x : SymmetricProductSpace S 0) y φ₀ = {PointModel.disk SymmetricProductSpace.mk} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨⟨fun s _ t p v => Subsingleton.elim (α := Fin 0 → ℂ) _ _,
        contMDiffOn_of_subsingleton⟩, hu, rfl,
        contMDiffOn_const.congr fun w _ => Subsingleton.elim _ (x : SymmetricProductSpace S 0),
        fun w _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩, fun u _ => PointModel.disk_eq _ u⟩
    rw [hset, finsum_mem_singleton]
    exact stripSign_point o hJ K T _ (hset ▸ mem_singleton _)
  · rfl

end FarFloer.ContactIndependence.PointStrips

end
