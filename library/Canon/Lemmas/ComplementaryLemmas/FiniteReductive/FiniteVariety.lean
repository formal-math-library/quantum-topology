import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Variety

/-!
# Finite Deligne–Lusztig varieties

The points of the spectrum of a finite Deligne–Lusztig variety are its rational points, and the
direct image of a constant sheaf on it has the permutation module on these points as its global
sections.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry HopfAlgebra

namespace ComplementaryLemmas.FiniteVariety

section Image

open EquivariantImage

variable {X Y : Scheme.{u}} (π : X ⟶ Y) {Γ : Type u} [Group Γ] (σ : Γ →* End (Over.mk π))

theorem act_comp_snd (V : Y.Etale) (γ : Γ) :
    act π σ V γ ≫ pullback.snd V.hom π = pullback.snd V.hom π ≫ (σ γ).left :=
  pullback.lift_snd _ _ _

/-- The global sections of the direct image of a constant sheaf on a finite set of points. -/
def permutationIso (Λ : Type u) [CommRing Λ] {Ω : Type u} [Finite Ω] [MulAction Γ Ω]
    [DiscreteTopology X] (e : Ω ≃ X) (he : ∀ γ ω, (σ γ).left (e ω) = e (γ • ω)) :
    Rep.ofMulAction Λ Γ Ω ≅ (presheaf π σ Λ).obj (op (Scheme.Etale.mk (𝟙 Y))) :=
  let V := Scheme.Etale.mk (𝟙 Y)
  let s : pullback V.hom π ⟶ X := pullback.snd _ π
  have : IsIso s := inferInstanceAs (IsIso (pullback.snd (𝟙 Y) π))
  have : DiscreteTopology ↥(pullback V.hom π) := s.homeomorph.isEmbedding.discreteTopology
  let b : Ω ≃ ↥(pullback V.hom π) := e.trans s.homeomorph.symm.toEquiv
  let a : (Ω → Λ) ≃ₗ[Λ] LocallyConstant ↥(pullback V.hom π) Λ :=
    { toFun f := ⟨f ∘ b.symm, .of_discrete _⟩
      invFun f := f ∘ b
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := funext fun ω => congrArg f (b.symm_apply_apply ω)
      right_inv f := LocallyConstant.ext fun p => congrArg f (b.apply_symm_apply p) }
  have h (γ : Γ) (ω : Ω) : act π σ V γ (b ω) = b (γ • ω) := by
    apply s.homeomorph.injective
    have h1 : s.homeomorph (b (γ • ω)) = e (γ • ω) := s.homeomorph.apply_symm_apply _
    have h2 : s.homeomorph (b ω) = e ω := s.homeomorph.apply_symm_apply _
    rw [h1, ← he, ← h2]
    exact congrArg (fun m => m (b ω)) (act_comp_snd π σ V γ)
  Rep.mkIso (.mk (MonoidAlgebra.coeffLinearEquiv Λ ≪≫ₗ Finsupp.linearEquivFunOnFinite Λ Λ Ω ≪≫ₗ a)
    fun γ => LinearMap.ext fun f => LocallyConstant.ext fun p => by
      obtain ⟨ω, rfl⟩ := b.surjective p
      have h1 : b.symm (act π σ V γ⁻¹ (b ω)) = γ⁻¹ • b.symm (b ω) := by
        rw [h, b.symm_apply_apply, b.symm_apply_apply]
      exact (Representation.coeff_ofMulAction γ f _).trans (congrArg f.coeff h1.symm))

end Image

open DeligneLusztig

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Points

variable {Z : Set (Points k H k)}

/-- The evaluation of the functions at a point of `Z`. -/
def eval (z : Z) : H ⧸ vanishingIdeal Z →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ z.1.val.ofConv fun _ ha => mem_vanishingIdeal.1 ha z z.2

theorem eval_mk (z : Z) (a : H) : eval z (Ideal.Quotient.mk _ a) = z.1.val.ofConv a := rfl

theorem eq_zero_of_forall_eval {a : H ⧸ vanishingIdeal Z} (h : ∀ z, eval z a = 0) : a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_vanishingIdeal.2 fun x hx => h ⟨x, hx⟩)

/-- The point of the spectrum at a point of `Z`. -/
def point (z : Z) : Spec (.of (H ⧸ vanishingIdeal Z)) :=
  ⟨RingHom.ker (eval z), RingHom.ker_isPrime _⟩

theorem isMaximal_ker_eval (z : Z) : (RingHom.ker (eval z)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k _ a, (eval z).commutes a⟩

theorem point_injective : Function.Injective (point (Z := Z)) := fun x y h => by
  have h : RingHom.ker (eval x) = RingHom.ker (eval y) := congrArg PrimeSpectrum.asIdeal h
  refine Subtype.ext (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_)))
  have h1 : Ideal.Quotient.mk (vanishingIdeal Z) a - algebraMap k _ (x.1.val.ofConv a) ∈
      RingHom.ker (eval x) := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, eval_mk]
    exact sub_self _
  rw [h, RingHom.mem_ker, map_sub, AlgHom.commutes, eval_mk, sub_eq_zero] at h1
  exact h1.symm

theorem point_surjective [Finite Z] : Function.Surjective (point (Z := Z)) := fun p => by
  cases nonempty_fintype Z
  have h : Finset.univ.inf (fun z : Z => RingHom.ker (eval z)) ≤ p.asIdeal := fun a ha => by
    rw [Submodule.mem_finsetInf] at ha
    rw [eq_zero_of_forall_eval fun z => ha z (Finset.mem_univ z)]
    exact zero_mem _
  obtain ⟨z, -, hz⟩ := (Ideal.IsPrime.inf_le' p.isPrime).1 h
  exact ⟨z, PrimeSpectrum.ext ((isMaximal_ker_eval z).eq_of_le p.isPrime.ne_top hz)⟩

theorem discreteTopology [Finite Z] : DiscreteTopology (Spec (.of (H ⧸ vanishingIdeal Z))) := by
  have : Finite (Spec (.of (H ⧸ vanishingIdeal Z))) := .of_surjective _ point_surjective
  have : T1Space (Spec (.of (H ⧸ vanishingIdeal Z))) := ⟨fun p => by
    obtain ⟨z, rfl⟩ := point_surjective p
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (isMaximal_ker_eval z)⟩
  infer_instance

end Points

variable (F : Points k H k →* Points k H k) {U L : Subgroup (Points k H k)}
  (hU : L ≤ Subgroup.normalizer (U : Set (Points k H k)))

/-- The action of `G^F × (L^F)ᵒᵖ` on the points of the Deligne–Lusztig variety. -/
abbrev varietyAction : MulAction (ActingGroup F L) (F.deligneLusztigVariety U) where
  smul γ x := ⟨γ.1.1 * x * γ.2.unop.1.1, mul_mem_variety F hU γ.1.2 γ.2.unop.1.2 γ.2.unop.2 x.2⟩
  one_smul x := Subtype.ext ((mul_one _).trans (one_mul _))
  mul_smul γ δ x := Subtype.ext (by
    change γ.1.1 * δ.1.1 * x.1 * (δ.2.unop.1.1 * γ.2.unop.1.1) =
      γ.1.1 * (δ.1.1 * x.1 * δ.2.unop.1.1) * γ.2.unop.1.1
    simp only [mul_assoc])

theorem eval_varietyAct (γ : ActingGroup F L) (x : F.deligneLusztigVariety U)
    (a : VarietyRing F U) :
    letI := varietyAction F hU
    eval x (varietyAct F hU γ a) = eval (γ • x) a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact apply_translation _ _ _ _

theorem deck_point (γ : ActingGroup F L) (x : F.deligneLusztigVariety U) :
    letI := varietyAction F hU
    (deck F hU γ).left (point x) = point (γ • x) :=
  PrimeSpectrum.ext (Ideal.ext fun a => by
    change eval x (varietyAct F hU γ a) = 0 ↔ eval _ a = 0
    rw [eval_varietyAct])

/-- If the action is transitive, the quotient has only the constant functions. -/
theorem quotientRing_eq_bot (x : F.deligneLusztigVariety U)
    (h : ∀ y : F.deligneLusztigVariety U, ∃ γ : ActingGroup F L, γ.1.1 * x * γ.2.unop.1.1 = y.1) :
    quotientRing F hU = ⊥ := by
  refine le_antisymm (fun a ha => Algebra.mem_bot.2 ⟨eval x a, ?_⟩) bot_le
  refine (sub_eq_zero.1 (eq_zero_of_forall_eval fun y => ?_)).symm
  obtain ⟨γ, hγ⟩ := h y
  let _ := varietyAction F hU
  have hy : y = γ • x := Subtype.ext hγ.symm
  rw [map_sub, AlgHom.commutes, hy, ← eval_varietyAct, varietyAct_apply_of_mem F hU γ ha]
  exact sub_self _

/-- The global sections of the direct image of `Λ` from a finite Deligne–Lusztig variety. -/
def sectionsIso [Finite (F.deligneLusztigVariety U)] (Λ : Type u) [CommRing Λ] :
    letI := varietyAction F hU
    Rep.ofMulAction Λ (ActingGroup F L) (F.deligneLusztigVariety U) ≅
      (EquivariantImage.presheaf (quotientMap F hU) (deck F hU) Λ).obj
        (op (Scheme.Etale.mk (𝟙 _))) :=
  letI := varietyAction F hU
  have : DiscreteTopology ↥(Spec (.of (VarietyRing F U))) := discreteTopology
  permutationIso (quotientMap F hU) (deck F hU) Λ
    (.ofBijective point ⟨point_injective, point_surjective⟩) (deck_point F hU)

end ComplementaryLemmas.FiniteVariety
