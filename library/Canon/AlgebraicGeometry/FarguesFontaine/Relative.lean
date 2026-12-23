import Canon.AlgebraicGeometry.FarguesFontaine.Basic

universe u

namespace PeriodSheaf

variable {A B : Type u} [CommRing A] [CommRing B] (p : ℕ)

/-- Helper (ours): the map `lim_n A/pⁿ → lim_n B/pⁿ` of `p`-adic completions induced by
`f : A →+* B`. Neither caraiani-scholze-generic-part §3.3 nor scholze-weinstein-berkeley
Definition 22.1.2 states such a map.
See more: caraiani-scholze-generic-part, §3.3, unnumbered.
See more: scholze-weinstein-berkeley, Definition 22.1.2.
Catalogue: nt-def-robba-ring. -/
noncomputable def CompletedPlus.map (f : A →+* B) : CompletedPlus A p →+* CompletedPlus B p :=
  have hle : ∀ n, Ideal.span {(p : A)} ^ n ≤ (Ideal.span {(p : B)} ^ n).comap f := fun n =>
    Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton,
      map_natCast])
  AdicCompletion.liftRingHom _ (fun n => (Ideal.quotientMap _ f (hle n)).comp
    (AdicCompletion.evalₐ (Ideal.span {(p : A)}) n).toRingHom) fun {m n} hmn => by
    ext x
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
    have hc := SModEq.sub_mem.1 (c.2 hmn).symm
    rw [smul_eq_mul, Ideal.mul_top] at hc
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hle m hc

/-- Helper (ours): the induced map `A_∧[1/p] → B_∧[1/p]` of completed rings with `p` inverted.
Neither caraiani-scholze-generic-part §3.3 nor scholze-weinstein-berkeley Definition 22.1.2
states such a map.
See more: caraiani-scholze-generic-part, §3.3, unnumbered.
See more: scholze-weinstein-berkeley, Definition 22.1.2.
Catalogue: nt-def-robba-ring. -/
noncomputable def Completed.map (f : A →+* B) : Completed A p →+* Completed B p :=
  IsLocalization.Away.lift (p : CompletedPlus A p)
    (g := (algebraMap _ (Completed B p)).comp (CompletedPlus.map p f)) <| by
    simpa only [RingHom.comp_apply, map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Completed B p) (p : CompletedPlus B p)

end PeriodSheaf
