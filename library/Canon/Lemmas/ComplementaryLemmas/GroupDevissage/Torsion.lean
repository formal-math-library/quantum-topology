import Canon.AlgebraicGeometry.AbelianVariety.TateModule
import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.BaseChange
import Canon.NumberTheory.GaloisRepresentation.Purity

/-!
# Group schemes without torsion

The Tate module of a commutative group scheme without `ℓ`-torsion is zero: it is a local system,
pure of every weight. Every group scheme is an extension of itself by the trivial group.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry
open scoped Obj TensorProduct

noncomputable section

namespace ComplementaryLemmas.GroupDevissage

variable {S : Scheme.{u}}

/-- Every group scheme is an extension of itself by the trivial group. -/
theorem isExtension_one (B : Over S) [GrpObj B] :
    GroupScheme.IsExtension (η : 𝟙_ (Over S) ⟶ B) (𝟙 B) where
  comp_eq_one := by rw [Category.comp_id, Hom.one_def, toUnit_unit, Category.id_comp]
  isIso_lift := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (pullback.snd (𝟙 B) η)
      (pullback_snd_iso_of_left_iso _ _) ?_
    rw [pullback.lift_snd, toUnit_unit]
    infer_instance
  surjective T c := ⟨T, 𝟙 T, c, { toFlat := inferInstanceAs (Flat (𝟙 T.left))
                                  toSurjective := inferInstanceAs (Surjective (𝟙 T.left))
                                  toLocallyOfFinitePresentation :=
                                    inferInstanceAs (LocallyOfFinitePresentation (𝟙 T.left)) },
    (Category.id_comp c).trans (Category.comp_id c).symm⟩

/-- The fibres of the identity are points, so they are geometrically connected. -/
theorem geometricallyConnected_id (S : Scheme.{u}) : GeometricallyConnected (𝟙 S) where
  geometrically_connectedSpace K _ y Z fst snd h :=
    have := h.isIso_snd_of_isIso
    let e := (Scheme.homeoOfIso (asIso snd)).symm
    e.surjective.connectedSpace e.continuous

section Lisse

variable (P : CommGrp (Over S)) (ℓ : ℕ) (h : ∀ (U : Over S) (x : U ⟶ P.X), x ^ ℓ = 1 → x = 1)

include h

/-- Without `ℓ`-torsion there is no `ℓⁿ`-torsion. -/
theorem eq_one_of_pow_eq_one (n : ℕ) {U : Over S} (x : U ⟶ P.X) (hx : x ^ ℓ ^ n = 1) : x = 1 := by
  induction n with
  | zero => rwa [pow_zero, pow_one] at hx
  | succ n ih => exact ih (h U _ (by rw [← pow_mul, ← pow_succ, hx]))

/-- A base change of a group scheme without `ℓ`-torsion has none. -/
theorem eq_one_of_pow_eq_one_pullback {T : Scheme.{u}} (f : T ⟶ S) (U : Over T)
    (x : U ⟶ ((Over.pullback f).mapCommGrp.obj P).X) (hx : x ^ ℓ = 1) : x = 1 :=
  (pullbackPoints P f U).symm.injective ((h _ _ (by rw [← map_pow, hx, map_one])).trans
    (map_one _).symm)

/-- The levels of the Tate module are zero. -/
theorem subsingleton_ellAdicTateModule (n : ℕᵒᵖ) (U : S.Etaleᵒᵖ) :
    Subsingleton (((Scheme.ellAdicTateModule P ℓ).obj n).obj U) :=
  ⟨fun x y => Additive.toMul.injective (Subtype.ext
    ((eq_one_of_pow_eq_one P ℓ h n.unop _ (Additive.toMul x).2).trans
      (eq_one_of_pow_eq_one P ℓ h n.unop _ (Additive.toMul y).2).symm))⟩

/-- The Tate module of a group scheme without `ℓ`-torsion is a local system. -/
theorem isLisseEllAdic_of_pow_eq_one :
    Scheme.IsLisseEllAdic S ℓ (Scheme.ellAdicTateModule P ℓ) := by
  have hs := subsingleton_ellAdicTateModule P ℓ h
  have hz (n : ℕᵒᵖ) : IsZero ((Scheme.ellAdicTateModule P ℓ).obj n) :=
    Functor.isZero _ fun U => have := hs n U; AddCommGrpCat.isZero_of_subsingleton _
  have hc : IsZero ((Functor.const S.Etaleᵒᵖ).obj (AddCommGrpCat.of PUnit.{u + 1})) :=
    Functor.isZero _ fun U => AddCommGrpCat.isZero_of_subsingleton (.of PUnit)
  refine ⟨fun n => (Presheaf.isSheaf_of_iso_iff ((hz _).iso hc)).2
      (Presheaf.isSheaf_of_isTerminal _ (AddCommGrpCat.isZero_of_subsingleton _).isTerminal),
    fun n => (hz _).eq_of_src _ _,
    fun n => ⟨Over.mk (𝟙 S), MorphismProperty.id_mem (@IsFinite) _,
      inferInstanceAs (Etale (𝟙 S)), ⟨?_⟩⟩,
    fun n m _ => Presheaf.isLocallySurjective_of_surjective _ _ fun U x => ⟨0, (hs _ _).elim _ _⟩,
    fun n m _ U x _ => ?_⟩
  · refine NatIso.ofComponents (fun U => Equiv.toIso
      ⟨fun _ => Over.mkIdTerminal.from _, fun _ => 0, fun _ => (hs _ _).elim _ _,
        fun _ => Over.mkIdTerminal.hom_ext _ _⟩) fun f => ?_
    ext
    exact Over.mkIdTerminal.hom_ext _ _
  · exact GrothendieckTopology.superset_covering _
      (fun V f _ => ⟨0, (hs _ _).elim _ _⟩) (GrothendieckTopology.top_mem _ _)

end Lisse

section Field

variable {F : Type u} [Field F] (A : Over (Spec (.of F))) [GrpObj A] [IsCommMonObj A] (ℓ : ℕ)
  (h : ∀ (U : Over (Spec (.of F))) (x : U ⟶ A), x ^ ℓ = 1 → x = 1)

include h

/-- The Tate module of a group scheme without `ℓ`-torsion over a field is zero. -/
theorem subsingleton_tateModule : Subsingleton (GroupScheme.tateModule A ℓ) := by
  have hz (a : GroupScheme.tateModule A ℓ) : a = 0 := by
    refine Subtype.ext (funext fun n => ?_)
    refine Additive.toMul.injective (eq_one_of_pow_eq_one (.mk A) ℓ h n _ ?_)
    have h1 := a.2.1 n
    rw [← Nat.cast_pow, natCast_zsmul] at h1
    exact congrArg Additive.toMul h1
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- The Tate module of a group scheme without `ℓ`-torsion over a finite field is pure of every
weight. -/
theorem exists_isPureOfWeight [Fintype F] [Fact ℓ.Prime] (w : ℤ) :
    ∃ _ : FiniteDimensional ℚ_[ℓ] (GroupScheme.rationalTateModule A ℓ),
      (GroupScheme.rationalTateModuleGaloisRep A ℓ).IsPureOfWeight w := by
  have := subsingleton_tateModule A ℓ h
  have hs : Subsingleton (GroupScheme.rationalTateModule A ℓ) := inferInstance
  refine ⟨inferInstance, fun α hα => ?_⟩
  rw [(LinearMap.charpoly_monic _).natDegree_eq_zero.1
    ((LinearMap.charpoly_natDegree _).trans Module.finrank_zero_of_subsingleton)] at hα
  simp at hα

end Field

end ComplementaryLemmas.GroupDevissage
