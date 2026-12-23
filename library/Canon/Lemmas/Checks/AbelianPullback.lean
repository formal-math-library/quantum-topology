import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Canon.Lemmas.TensorCat.PointedBraided.SkeletalModels
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.AbelianCocycleCategory

/-!
# Braided functors between pointed categories and the pullback of abelian cohomology

An abelian 3-cocycle `ζ` on a finite abelian group gives a braided category with simple objects
`δ_g`. Exercise 8.4.6 of Etingof, Gelaki, Nikshych and Ostrik describes the braided tensor functors
between two of these categories: such a functor takes `δ_h` to `δ_{f h}` for a homomorphism `f`, and
the cocycle of the source and the pullback along `f` of that of the target differ by a coboundary.
So some functor realises `f` exactly when the pullback `f^*` of the library takes the class of the
target to the class of the source.

* `comap_mk_eq_iff_diag`: on the quadratic forms `h ↦ c (h, h)` the pullback is composition with
  `f`.
* `exists_braided_iff`: the criterion for a functor over `f`.
-/

universe w v v'

open CategoryTheory MonoidalCategory TensorCat groupCohomology AbelianCocycleCategory

namespace Checks.AbelianPullback

section Classes

variable {H G A : Type*} [CommGroup H] [CommGroup G] [CommGroup A] (f : H →* G)
  (ζ : mulAbelianCocycles₃ H A) (ζ' : mulAbelianCocycles₃ G A)

/-- The pullback along `f` takes the class of `ζ'` to that of `ζ` exactly when the quadratic form of
`ζ` is that of `ζ'` composed with `f`. -/
theorem comap_mk_eq_iff_diag :
    mulAbelianCohomology₃.comap f (QuotientGroup.mk ζ') = QuotientGroup.mk ζ ↔
      ∀ h, ζ.1.2 h h = ζ'.1.2 (f h) (f h) := by
  change QuotientGroup.mk (mulAbelianCocycles₃.comap f ζ') = QuotientGroup.mk ζ ↔ _
  rw [QuotientGroup.eq, mulAbelianCoboundaries₃, MonoidHom.mem_range]
  constructor
  · rintro ⟨κ, hκ⟩ h
    have h1 := congrArg (fun x : mulAbelianCocycles₃ H A => x.1.2 h h) hκ
    change κ h h / κ h h = (ζ'.1.2 (f h) (f h))⁻¹ * ζ.1.2 h h at h1
    rw [div_self', eq_comm, inv_mul_eq_one] at h1
    exact h1.symm
  · intro h
    obtain ⟨κ, h1, h2⟩ := (exists_coboundary_iff_diag_eq_one
      ((mulAbelianCocycles₃.comap f ζ')⁻¹ * ζ).2).2 fun a => by
        change (ζ'.1.2 (f a) (f a))⁻¹ * ζ.1.2 a a = 1
        rw [h, inv_mul_cancel]
    refine ⟨κ, Subtype.ext (Prod.ext (funext fun a => funext fun b => funext fun c => ?_)
      (funext fun a => funext fun b => ?_))⟩
    · rw [h1]
      change κ b c / κ (a * b) c * κ a (b * c) / κ a b = _
      rw [div_eq_mul_inv, div_eq_mul_inv]
    · rw [h2]
      exact div_eq_mul_inv _ _

end Classes

section Functors

variable {k : Type w} [Field k] {H : Type v} [CommGroup H] [Finite H] {G : Type v'} [CommGroup G]
  [Finite G] (f : H →* G) (ζ : mulAbelianCocycles₃ H kˣ) (ζ' : mulAbelianCocycles₃ G kˣ)

/-- The criterion for a functor over `f`, for the matrix models of the two categories. -/
theorem exists_braided_vecG_iff :
    (∃ (F : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ VecG k (mulAbelianCocycles₃.toCocycle ζ'))
      (_ : F.Braided), IsTensorFunctor k F ∧ ∀ h, Nonempty (F.obj (VecG.single k _ h) ≅
        VecG.single k (mulAbelianCocycles₃.toCocycle ζ') (f h))) ↔
      mulAbelianCohomology₃.comap f (QuotientGroup.mk ζ') = QuotientGroup.mk ζ := by
  rw [comap_mk_eq_iff_diag]
  constructor
  · rintro ⟨F, hB, hF, hf⟩ h
    have := hF.additive
    have := hF.linear
    have hy := VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ')
    have := hy.simple_tensor (hy.simple (f h)) (hy.simple (f h))
    exact Units.ext (smul_id_injective k (id_nonzero _) ((braiding_self_eq_smul_of_iso (hf h).some
      (map_braiding_self_eq_smul F (VecG.braiding_single_self ζ h))).symm.trans
        (VecG.braiding_single_self ζ' (f h))))
  · intro h
    obtain ⟨ψ, hω, hc⟩ := mulAbelianCocycles₃.exists_cochain_of_diag_eq (ζ := ζ)
      (ζ' := mulAbelianCocycles₃.comap f ζ') fun a => h a
    obtain ⟨F, hB, hF, hf⟩ := VecG.exists_isBraidedEquivalence_of_cohomologous ψ hω hc
    let φ : VecG.AbelianCocycleHom (mulAbelianCocycles₃.comap f ζ') ζ' :=
      { toMonoidHom := f
        map_cocycle := fun _ _ _ => rfl
        map_braid := fun _ _ => rfl }
    have := hF.1.additive
    have := hF.1.linear
    have := hF.1.faithful
    have := VecG.isFusion (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)
    have := VecG.isFusion (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ')
    let hP : (VecG.pushforward φ.toCocycleHom).Braided := VecG.pushforward_braided φ
    refine ⟨F ⋙ VecG.pushforward φ.toCocycleHom, inferInstance, ⟨inferInstance, inferInstance,
      inferInstance, preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k _,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩, fun a => ?_⟩
    exact ⟨(VecG.pushforward φ.toCocycleHom).mapIso (hf a).some⟩

/-- There is a braided tensor functor that takes `δ_h` to `δ_{f h}` exactly when the pullback along
`f` takes the class of the cocycle of the target to that of the source. -/
theorem exists_braided_iff :
    (∃ (F : AbelianCocycleCategory k ζ ⥤ AbelianCocycleCategory k ζ') (_ : F.Braided),
      IsTensorFunctor k F ∧ ∀ h, Nonempty (F.obj (delta ζ h) ≅ delta ζ' (f h))) ↔
      mulAbelianCohomology₃.comap f (QuotientGroup.mk ζ') = QuotientGroup.mk ζ :=
  exists_braided_vecG_iff f ζ ζ'

end Functors

end Checks.AbelianPullback
