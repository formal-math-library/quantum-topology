import Canon.AlgebraicGeometry.EtaleCohomology.LAdicCoefficients

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace LAdicCoefficientsSanity

/-- A limit over `ℕᵒᵖ` of `ℤ_ℓ`-modules whose terms all vanish vanishes. -/
theorem subsingleton_limit {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[ℓ])
    (h : ∀ n, Subsingleton (D.obj n)) : Subsingleton (limit D : ModuleCat.{u} ℤ_[ℓ]) :=
  ⟨fun x y => Concrete.limit_ext D x y fun _ => Subsingleton.elim _ _⟩

/-- `ℚ_ℓ ⊗_{ℤ_ℓ} M = 0` when `M = 0`. -/
theorem subsingleton_tensor {ℓ : ℕ} [Fact ℓ.Prime] (M : Type u) [AddCommGroup M]
    [Module ℤ_[ℓ] M] [Subsingleton M] : Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) :=
  subsingleton_of_forall_eq 0 fun t => t.induction_on rfl
    (fun a y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
    (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])

/-- On an empty scheme every abelian étale sheaf is zero. -/
theorem isZero_sheaf_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : IsZero F := by
  have htop : X.smallEtaleTopology = ⊤ := by
    rw [GrothendieckTopology.eq_top_iff]
    intro U
    have : IsEmpty U.left := ⟨fun x => isEmptyElim (show X from U.hom.base x)⟩
    have h := (ofArrows_mem_smallEtaleTopology_iff (W := U) (Z := fun _ : PEmpty.{1} => U)
      (fun e => e.elim)).2 (Set.eq_univ_of_forall fun x => isEmptyElim x)
    refine GrothendieckTopology.superset_covering _ ?_ h
    rintro V g ⟨W, a, b, ⟨e⟩, -⟩
    exact e.elim
  exact (Sheaf.isTerminalOfEqTop htop F).isZero

end LAdicCoefficientsSanity

open LAdicCoefficientsSanity

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {Y : Scheme.{u}}
  (j : X ⟶ Y) (g : Y ⟶ Spec (.of k)) [IsOpenImmersion j] [IsCompletion j g]
  [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]

/-- `Hʳ_c(X, ℱ) = 0` as soon as every level `Hʳ_c(X, Fₙ) = Hʳ(X̄, j_! Fₙ)` (the
`Hom.etaleCohomologyCompactSupport`) vanishes. False for the ordinary `Hʳ(X, ℱ)` (`X = 𝔸¹`,
`r = 0`), for `Hʳ(X̄, ℚ_ℓ)` and for `Hʳ(Spec k, ℚ_ℓ)`.
Catalogue: nt-def-l-adic-cohomology-with-coefficients-in-a-q-l-sheaf. -/
theorem RatEllAdicSheaf.compactSupportCohomology_subsingleton (F : X.RatEllAdicSheaf ℓ) (r : ℕ)
    (h : ∀ n, Subsingleton ((j.etaleCohomologyCompactSupport g (f := j ≫ g) rfl r).obj
      (F.toEllAdicSheaf.obj n))) :
    Subsingleton (F.compactSupportCohomology j g r) :=
  have : Subsingleton (F.toEllAdicSheaf.compactSupportCohomology j g r) :=
    subsingleton_limit _ fun n => h n.unop
  subsingleton_tensor (ℓ := ℓ) (F.toEllAdicSheaf.compactSupportCohomology j g r)

/-- Degenerate case: `Hʳ_c(∅, ℱ) = 0` for every `ℚ_ℓ`-sheaf on an empty scheme (`j_!` of the zero
sheaf is zero). False for the cohomology `Hʳ(Spec k, ℚ_ℓ)` of the base (at `r = 0`).
Catalogue: nt-def-l-adic-cohomology-with-coefficients-in-a-q-l-sheaf. -/
theorem RatEllAdicSheaf.compactSupportCohomology_subsingleton_of_isEmpty [IsEmpty X]
    (F : X.RatEllAdicSheaf ℓ) (r : ℕ) : Subsingleton (F.compactSupportCohomology j g r) :=
  have : Subsingleton (F.toEllAdicSheaf.compactSupportCohomology j g r) :=
    subsingleton_limit _ fun _ => AddCommGrpCat.subsingleton_of_isZero <|
      Functor.map_isZero (Y.etaleCohomology r) <|
        Functor.map_isZero (j.etaleExtensionByZero AddCommGrpCat.{u}) (isZero_sheaf_of_isEmpty _)
  subsingleton_tensor (ℓ := ℓ) (F.toEllAdicSheaf.compactSupportCohomology j g r)

/-- If the `ℤ_ℓ`-lattice `lim_n Hʳ(X̄, j_! Fₙ)` is `≅ ℤ_ℓ`, then `dim_{ℚ_ℓ} Hʳ_c(X, ℱ) = 1`: `ℚ_ℓ ⊗`
is applied after the limit. False for the limit of the `ℚ_ℓ ⊗ Hʳ(X̄, j_! Fₙ)` (every term is
torsion, the answer `0`), and for definitions not built from this lattice.
Catalogue: nt-def-l-adic-cohomology-with-coefficients-in-a-q-l-sheaf. -/
theorem RatEllAdicSheaf.finrank_compactSupportCohomology_of_linearEquiv (F : X.RatEllAdicSheaf ℓ)
    (r : ℕ) (e : F.toEllAdicSheaf.compactSupportCohomology j g r ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    Module.finrank ℚ_[ℓ] (F.compactSupportCohomology j g r) = 1 :=
  ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ]) e).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ])).finrank_eq.trans
      (Module.finrank_self ℚ_[ℓ])

/-- Agreement with Deligne's (1.3): for a `ℚ_ℓ`-sheaf whose `ℤ_ℓ`-sheaf is the constant system
`(ℤ/ℓⁿ)ₙ`, `Hʳ_c(X, ℱ)` is the `Scheme.compactSupportCohomology j g ℓ r = Hʳ_c(X, ℚ_ℓ)`, as
`ModuleCat.of ℚ_ℓ`. False for ordinary cohomology, for `Hʳ(X̄, ℚ_ℓ)` (no `j_!`), for tensoring
before the limit and for the base's cohomology.
Catalogue: nt-def-l-adic-cohomology-with-coefficients-in-a-q-l-sheaf. -/
theorem RatEllAdicSheaf.compactSupportCohomology_iso_of_constant (F : X.RatEllAdicSheaf ℓ)
    (h : F.toEllAdicSheaf.toEllAdicSystem = X.constantEllAdicSystem ℓ) (r : ℕ) :
    Nonempty (F.compactSupportCohomology j g r ≅
      ModuleCat.of ℚ_[ℓ] (AlgebraicGeometry.Scheme.compactSupportCohomology j g ℓ r)) := by
  suffices ∀ T : X.EllAdicSystem ℓ, T = X.constantEllAdicSystem ℓ →
      Nonempty (ModuleCat.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (T.extendByZero j).cohomology r) ≅
        ModuleCat.of ℚ_[ℓ] (AlgebraicGeometry.Scheme.compactSupportCohomology j g ℓ r)) from
    this _ h
  rintro T rfl
  exact ⟨Iso.refl _⟩

end AlgebraicGeometry.Scheme
