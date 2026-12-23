import Canon.AlgebraicGeometry.FarguesFontaine.Relative

universe u

namespace PeriodSheaf

variable (p : ℕ)

/-- `CompletedPlus.map f` extends `f` along `A → lim_n A/pⁿ`.
Catalogue: nt-def-robba-ring. -/
theorem CompletedPlus.map_of {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    CompletedPlus.map p f (AdicCompletion.of (Ideal.span {(p : A)}) A a) =
      (AdicCompletion.of (Ideal.span {(p : B)}) B (f a) : CompletedPlus B p) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  simp only [CompletedPlus.map]
  generalize_proofs
  erw [AdicCompletion.evalₐ_liftRingHom]
  assumption

/-- `CompletedPlus.map` sends the identity of `A` to the identity of `lim_n A/pⁿ`.
Catalogue: nt-def-robba-ring. -/
theorem CompletedPlus.map_id {A : Type u} [CommRing A] (x : CompletedPlus A p) :
    CompletedPlus.map p (RingHom.id A) x = x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  obtain ⟨y, hy⟩ :=
    Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {(p : A)}) n x)
  simp only [CompletedPlus.map]
  generalize_proofs
  erw [AdicCompletion.evalₐ_liftRingHom]
  all_goals first | assumption | simp [← hy]

/-- `Completed.map f` restricts to `CompletedPlus.map f` along `lim_n A/pⁿ → A_∧[1/p]`.
Catalogue: nt-def-robba-ring. -/
theorem Completed.map_algebraMap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (x : CompletedPlus A p) :
    Completed.map p f (algebraMap _ (Completed A p) x) =
      algebraMap _ (Completed B p) (CompletedPlus.map p f x) := by
  simp [Completed.map]

/-- `Completed.map` sends the identity of `A` to the identity of `A_∧[1/p]`.
Catalogue: nt-def-robba-ring. -/
theorem Completed.map_id {A : Type u} [CommRing A] (x : Completed A p) :
    Completed.map p (RingHom.id A) x = x := by
  have h : Completed.map p (RingHom.id A) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : CompletedPlus A p)) <| RingHom.ext fun y => by
      simp only [RingHom.comp_apply, Completed.map_algebraMap, CompletedPlus.map_id,
        RingHom.id_apply]
  rw [h, RingHom.id_apply]

end PeriodSheaf
