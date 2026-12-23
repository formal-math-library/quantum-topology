/-
Tests for the space of the twisted character variety.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians.TwistedVariety
import Canon.Lemmas.TopologicalTheories.SkeinFloer.InfinitesimalRigidity
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Traces
import Canon.Lemmas.FurtherNotions.SkeinFloer.LastPair
import Canon.Lemmas.FurtherNotions.SkeinFloer.TwistedVariety

/-!
# Tests for the space of the twisted character variety

Twisted representations are irreducible, so that only `±1` fixes one of them, and their classes are
determined by their characters and form a closed part of the character variety of the free group.
In terms of the matrices at the standard generators they are the tuples with `∏ [Aᵢ, Bᵢ] = -1`, up
to conjugation.  In genus `g` they form a complex symplectic manifold of dimension `6 * g - 6`.
There are none for the sphere and there is one for the torus; in higher genus the trace at a
generator takes all values.
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.TwistedVarietySanity

open CharacterVariety Function Set Topology TwistedCharacterVariety
open FarTopology.SkeinFloer hiding Coord
open scoped Manifold ContDiff MatrixGroups

variable {n : ℕ}

/-- The twisted representations of the free group on standard generators. -/
abbrev Rep (n : ℕ) : Type := TwistedRep (MulEquiv.refl (FreeGroup (Fin n ⊕ Fin n)))

/-- Two twisted representations have the same class if and only if they are conjugate. -/
theorem mk_eq_mk_iff {ρ ρ' : Rep n} :
    mk ρ = mk ρ' ↔ ∃ A : SL(2, ℂ), ∀ γ, ρ'.1 γ = A * ρ.1 γ * A⁻¹ := by
  have h : Equivalence fun ρ ρ' : Rep n => ∃ A : SL(2, ℂ), ∀ γ, ρ'.1 γ = A * ρ.1 γ * A⁻¹ :=
    ⟨fun ρ => ⟨1, by simp⟩, fun ⟨A, hA⟩ => ⟨A⁻¹, fun γ => by simp [hA, mul_assoc]⟩,
      fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨B * A, fun γ => by simp [hA, hB, mul_assoc]⟩⟩
  exact ⟨fun h' => h.eqvGen_iff.1 (Quot.eqvGen_exact h'), fun h => Quot.sound h⟩

/-- Twisted representations are irreducible. -/
theorem not_exists_eigenvector (ρ : Rep n) :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ μ : ℂ, (ρ.1 γ).1.mulVec v = μ • v :=
  LagrangianFloer.not_exists_eigenvector (surfaceRelator_mem_commutator n) ρ.2

/-- **Only `±1` fixes a twisted representation**: the matrix that conjugates two representations of
the same class is unique up to sign. -/
theorem mk_eq_mk_iff_unique {ρ ρ' : Rep n} : mk ρ = mk ρ' ↔
    ∃ A : SL(2, ℂ), ∀ B : SL(2, ℂ), (∀ γ, ρ'.1 γ = B * ρ.1 γ * B⁻¹) ↔ B = A ∨ B = -A := by
  refine mk_eq_mk_iff.trans ⟨fun ⟨A, hA⟩ => ⟨A, fun B => ⟨fun hB => ?_, ?_⟩⟩,
    fun ⟨A, hA⟩ => ⟨A, (hA A).2 (.inl rfl)⟩⟩
  · have h : conjRep (A⁻¹ * B) ρ.1 = ρ.1 := MonoidHom.ext fun γ => by
      have h1 : A⁻¹ * B * ρ.1 γ * (A⁻¹ * B)⁻¹ = A⁻¹ * (B * ρ.1 γ * B⁻¹) * A := by group
      rw [conjRep_apply_eq, h1, ← hB, hA]
      group
    refine (eq_one_or_eq_neg_one_of_conjRep_eq (not_exists_eigenvector ρ) h).imp
      (fun h => (inv_mul_eq_one.1 h).symm) fun h => ?_
    rw [← mul_inv_cancel_left A B, h, mul_neg, mul_one]
  · rintro (rfl | rfl)
    exacts [hA, fun γ => by rw [hA]; simp]

/-- **The classes are determined by their characters.** -/
theorem mk_eq_mk_iff_character {ρ ρ' : Rep n} : mk ρ = mk ρ' ↔ character ρ.1 = character ρ'.1 := by
  refine mk_eq_mk_iff.trans ⟨fun ⟨A, hA⟩ => ?_, fun h => ?_⟩
  · rw [show ρ'.1 = conjRep A ρ.1 from MonoidHom.ext hA, character_conjRep]
  · obtain ⟨A, hA⟩ := exists_conjRep_eq_of_character_eq h (not_exists_eigenvector ρ)
    exact ⟨A, fun γ => by rw [← hA, conjRep_apply_eq]⟩

/-- **The twisted character variety is a closed part of the character variety** of the free group.
-/
theorem exists_isClosedEmbedding (n : ℕ) :
    ∃ F : TwistedCharacterVariety n → Point (FreeGroup (Fin n ⊕ Fin n)), IsClosedEmbedding F ∧
      (∀ ρ, F (mk ρ) = Point.ofRep ρ.1) ∧
      range F = {x | ∃ ρ : FreeGroup (Fin n ⊕ Fin n) →* SL(2, ℂ),
        ρ (Surface.surfaceRelator n) = -1 ∧ Point.ofRep ρ = x} := by
  let _ := repTopology (FreeGroup (Fin n ⊕ Fin n))
  let _ : TopologicalSpace (Rep n) := .induced TwistedRep.matrices inferInstance
  have h1 : IsClosedEmbedding fun ρ : Rep n => ρ.1 := by
    refine ⟨⟨⟨?_⟩, Subtype.val_injective⟩, ?_⟩
    · exact ((congrArg (TopologicalSpace.induced _) (repTopology_eq_induced_of_closure _
        (FreeGroup.closure_range_of (Fin n ⊕ Fin n)))).trans induced_compose).symm
    · have h : range (fun ρ : Rep n => ρ.1) =
          (fun ρ => (ρ (Surface.surfaceRelator n)).1) ⁻¹' {-1} :=
        Subtype.range_coe.trans (Set.ext fun ρ => Subtype.ext_iff)
      exact h ▸ isClosed_singleton.preimage (continuous_apply_repTopology _)
  let F : TwistedCharacterVariety n → Point (FreeGroup (Fin n ⊕ Fin n)) :=
    Quot.lift (fun ρ => Point.ofRep ρ.1) fun ρ ρ' h =>
      (Point.ofRep_eq_ofRep_iff_character_eq _ _).2 (mk_eq_mk_iff_character.1 (mk_eq_mk_iff.2 h))
  refine ⟨F, .of_continuous_injective_isClosedMap ?_ ?_ ?_, fun ρ => rfl, ?_⟩
  · exact continuous_coinduced_dom.2 (continuous_coinduced_rng.comp h1.continuous)
  · rintro ⟨ρ⟩ ⟨ρ'⟩ h
    exact mk_eq_mk_iff_character.2 ((Point.ofRep_eq_ofRep_iff_character_eq _ _).1 h)
  · intro C hC
    have h2 := h1.isClosedMap _ (hC.preimage (f := mk) continuous_coinduced_rng)
    have h3 := isClosed_image_traceCoordinates _ (closure_range_rowGenerator n) h2 <| by
      rintro _ ⟨ρ, hρ, rfl⟩ A
      refine ⟨⟨conjRep A ρ.1, ?_⟩, ?_, rfl⟩
      · rw [conjRep_apply_eq, ρ.2]
        simp
      · rwa [mem_preimage, mk_eq_mk_iff.2 ⟨A⁻¹, fun γ => ?_⟩]
        simp [conjRep_apply_eq, mul_assoc]
    rw [(Point.isClosedEmbedding_characterOf_orderedProd _
      (closure_range_rowGenerator n)).isClosed_iff_image_isClosed]
    have h4 : Surjective (mk (n := n)) := Quot.mk_surjective
    rw [← image_preimage_eq C h4]
    simp only [image_image] at h3 ⊢
    exact h3
  · ext x
    refine ⟨?_, fun ⟨ρ, h, hx⟩ => ⟨mk ⟨ρ, h⟩, hx⟩⟩
    rintro ⟨⟨ρ⟩, rfl⟩
    exact ⟨ρ.1, ρ.2, rfl⟩

/-- The twisted character variety is a Hausdorff space. -/
theorem t2Space (n : ℕ) : T2Space (TwistedCharacterVariety n) := by
  obtain ⟨F, hF, -⟩ := exists_isClosedEmbedding n
  have := Point.t2Space (G := FreeGroup (Fin n ⊕ Fin n))
  exact hF.isEmbedding.t2Space

/-- The value at the loop around the point is `∏ [Aᵢ, Bᵢ]`. -/
theorem map_surfaceRelator (ρ : FreeGroup (Fin n ⊕ Fin n) →* SL(2, ℂ)) :
    ρ (Surface.surfaceRelator n) = (List.ofFn fun i => ρ (.of (.inl i)) * ρ (.of (.inr i)) *
      (ρ (.of (.inl i)))⁻¹ * (ρ (.of (.inr i)))⁻¹).prod := by
  simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, comp_def]

/-- The tuples of matrices with `∏ [Aᵢ, Bᵢ] = -1`. -/
abbrev Tuple (n : ℕ) : Type := {x : Fin n ⊕ Fin n → SL(2, ℂ) //
  (List.ofFn fun i => x (.inl i) * x (.inr i) * (x (.inl i))⁻¹ * (x (.inr i))⁻¹).prod = -1}

/-- **The matrices at the standard generators**: the twisted character variety is the quotient of
the space of the tuples with `∏ [Aᵢ, Bᵢ] = -1` by conjugation. -/
theorem exists_homeomorph (n : ℕ) : ∃ F : TwistedCharacterVariety n ≃ₜ
      Quot fun x y : Tuple n => ∃ A : SL(2, ℂ), ∀ s, y.1 s = A * x.1 s * A⁻¹,
    ∀ (ρ : Rep n) x, (∀ s, ρ.1 (.of s) = x.1 s) → F (mk ρ) = Quot.mk _ x := by
  let _ : TopologicalSpace (Rep n) := .induced TwistedRep.matrices inferInstance
  have h2 : Continuous fun (ρ : Rep n) s => ρ.1 (.of s) := continuous_pi fun s =>
    continuous_induced_rng.2
      ((continuous_apply s).comp (continuous_induced_dom (f := TwistedRep.matrices)))
  have h3 : Continuous fun x : Tuple n => (fun s => (x.1 s).1 : SurfaceTuple n) :=
    continuous_pi fun s =>
      continuous_subtype_val.comp ((continuous_apply s).comp continuous_subtype_val)
  let E : Rep n ≃ₜ Tuple n :=
    { toFun := fun ρ => ⟨fun s => ρ.1 (.of s), (map_surfaceRelator ρ.1).symm.trans ρ.2⟩
      invFun := fun x => ⟨FreeGroup.lift x.1, (map_surfaceRelator _).trans (by simpa using x.2)⟩
      left_inv := fun ρ => Subtype.ext (by ext; simp)
      right_inv := fun x => Subtype.ext (by ext; simp)
      continuous_toFun := h2.subtype_mk _
      continuous_invFun := continuous_induced_rng.2 (h3.congr fun x => funext fun s =>
        congrArg (fun A : SL(2, ℂ) => A.1) FreeGroup.lift_apply_of.symm) }
  have h4 : ∀ ρ ρ' : Rep n, (∃ A : SL(2, ℂ), ∀ γ, ρ'.1 γ = A * ρ.1 γ * A⁻¹) ↔
      ∃ A : SL(2, ℂ), ∀ s, (E ρ').1 s = A * (E ρ).1 s * A⁻¹ := fun ρ ρ' =>
    exists_congr fun A => ⟨fun h s => h _, fun h => DFunLike.congr_fun
      (FreeGroup.ext_hom _ ((MulAut.conj A).toMonoidHom.comp ρ.1) h)⟩
  exact ⟨{
    toFun := Quot.lift (fun ρ => Quot.mk _ (E ρ)) fun ρ ρ' h => Quot.sound ((h4 ρ ρ').1 h)
    invFun := Quot.lift (fun x => mk (E.symm x)) fun x y h =>
      Quot.sound ((h4 _ _).2 (by simpa using h))
    left_inv := by rintro ⟨ρ⟩; exact congrArg mk (E.symm_apply_apply ρ)
    right_inv := by rintro ⟨x⟩; exact congrArg (Quot.mk _) (E.apply_symm_apply x)
    continuous_toFun := continuous_coinduced_dom.2 (continuous_quot_mk.comp E.continuous)
    continuous_invFun := continuous_quot_lift _ (continuous_coinduced_rng.comp E.symm.continuous) },
    fun ρ x h => congrArg (Quot.mk _) (Subtype.ext (funext h))⟩

/-- **A complex symplectic manifold** of dimension `6 * g - 6` in genus `g = n + 1`. -/
theorem exists_isHolomorphicSymplecticForm (n : ℕ) :
    Module.finrank ℂ (Coord (n * 3) × Coord (n * 3)) = 6 * (n + 1) - 6 ∧
    ∃ (_ : ChartedSpace (Coord (n * 3) × Coord (n * 3)) (TwistedCharacterVariety (n + 1)))
      (_ : IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω (TwistedCharacterVariety (n + 1)))
      (σ : (x : TwistedCharacterVariety (n + 1)) →
        TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ),
      Manifold.IsHolomorphicSymplecticForm σ := by
  obtain ⟨_, _, σ, hσ, -⟩ := FurtherNotions.exists_symplecticStructure n
  refine ⟨?_, _, _, σ, hσ⟩
  simp
  omega

/-- There are no twisted representations for the sphere. -/
theorem isEmpty_zero : IsEmpty (TwistedCharacterVariety 0) := by
  refine ⟨?_⟩
  rintro ⟨ρ, h⟩
  rw [MulEquiv.refl_apply, Surface.surfaceRelator_zero, map_one] at h
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  norm_num at h1

/-- **For the torus there is one point**, the class of the anticommuting pair. -/
theorem exists_eq_one : ∃ ρ : Rep 1, (ρ.1 (.of (.inl 0))).1 = !![Complex.I, 0; 0, -Complex.I] ∧
    (ρ.1 (.of (.inr 0))).1 = !![0, 1; -1, 0] ∧ ∀ x, x = mk ρ := by
  obtain ⟨ρ, -, ha, hb⟩ := FurtherNotions.exists_twistedRep (.refl _) (x := 1) (g := 0) (by simp)
  refine ⟨ρ, ha, hb, ?_⟩
  rintro ⟨ρ'⟩
  have h : ∀ ρ : Rep 1, ρ.1 (.of (.inl 0)) * ρ.1 (.of (.inr 0)) * (ρ.1 (.of (.inl 0)))⁻¹ *
      (ρ.1 (.of (.inr 0)))⁻¹ = -1 := fun ρ => by
    simpa using (map_surfaceRelator ρ.1).symm.trans ρ.2
  obtain ⟨A, hA, hA'⟩ := exists_conj_of_commutator_eq_neg_one (h ρ') (h ρ)
  refine mk_eq_mk_iff.2 ⟨A, DFunLike.congr_fun (FreeGroup.ext_hom _
    ((MulAut.conj A).toMonoidHom.comp ρ'.1) ?_)⟩
  exact Sum.rec (Fin.forall_fin_one.2 hA.symm) (Fin.forall_fin_one.2 hA'.symm)

/-- **In higher genus there are many points**: the trace at the first generator is a continuous
function with all values. -/
theorem exists_trace (n : ℕ) : ∃ t : TwistedCharacterVariety (n + 2) → ℂ, Continuous t ∧
    Surjective t ∧ ∀ ρ, t (mk ρ) = (ρ.1 (.of (.inl 0))).1.trace := by
  obtain ⟨F, hF, hF', -⟩ := exists_isClosedEmbedding (n + 2)
  have h : ∀ ρ, Point.characterOf (F (mk ρ)) (.of (.inl 0)) = (ρ.1 (.of (.inl 0))).1.trace :=
    fun ρ => congrArg (fun x => Point.characterOf x (.of (.inl 0))) (hF' ρ)
  refine ⟨fun x => Point.characterOf (F x) (.of (.inl 0)),
    (continuous_apply _).comp (Point.continuous_characterOf.comp hF.continuous), fun z => ?_, h⟩
  obtain ⟨A, hA⟩ : ∃ A : SL(2, ℂ), A.1.trace = z :=
    ⟨⟨!![z, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, by simp [Matrix.trace_fin_two]⟩
  obtain ⟨ρ, hρ, -⟩ := FurtherNotions.exists_twistedRep (.refl _) (g := n + 1)
    (x := Sum.elim (fun _ => A) fun _ => 1) (by rw [map_surfaceRelator]; simp)
  exact ⟨mk ρ, (h ρ).trans ((congrArg (fun A : SL(2, ℂ) => A.1.trace) (hρ (.inl 0))).trans hA)⟩

end FurtherTheory.LagrangianFloer.TwistedVarietySanity

end
