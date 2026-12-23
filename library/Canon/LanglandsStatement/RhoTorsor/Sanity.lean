import Canon.LanglandsStatement.RhoTorsor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.Modules
import Canon.Lemmas.LanglandsStatement.RhoTorsor.GLTwo
import Canon.Lemmas.LanglandsStatement.RhoTorsor.TrivialTorsor
import Canon.Lemmas.LanglandsStatement.Whittaker.Character
import Canon.Lemmas.SatakeTheory.TorusTorsors.ProjectiveLine
import Canon.Lemmas.SatakeTheory.TorusTorsors.Unique

/-!
# Tests for the torus bundle `ρ(ω)`

* Integral powers extend the natural ones; the non-zero powers of zero are zero and all powers of
  a trivial line are trivial.
* For a line `θ` the torus bundle exists and is unique up to isomorphism, and for a square root of
  the canonical bundle the simple roots of a reductive group give the canonical bundle.
* For a trivial `θ`, a square root of a trivial canonical bundle, the trivial torsor is `ρ(ω)`.
  On the projective line no square root is trivial, and for `GL₂` the trivial torsor is not `ρ(ω)`.
* For `GL₂` the line of the character `(a, b)` is `θ^(a - b)`; in particular the determinant
  gives a trivial line, and the trivial torsor is not `ρ(ω)` for `θ = 0` over a point.
* Without positive coroots, as for a torus, `ρ(ω)` is the torsor with all lines trivial.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra

namespace LanglandsStatement.RhoTorsorTests

/-- A natural exponent gives the tensor power. -/
theorem integralPower_natCast {Y : Scheme.{u}} (M : Y.Modules) (n : ℕ) :
    integralPower M (n : ℤ) = Scheme.Modules.tensorPower M n :=
  rfl

/-- All powers of a trivial line are trivial. -/
theorem nonempty_integralPower_iso {Y : Scheme.{u}} {M : Y.Modules}
    (t : M ≅ Scheme.Modules.structureModule Y) (n : ℤ) :
    Nonempty (integralPower M n ≅ Scheme.Modules.structureModule Y) := by
  cases n with
  | ofNat n => exact ⟨Scheme.Modules.tensorPowerTriv t n⟩
  | negSucc n => exact ⟨Scheme.Modules.tensorPowerTriv (Scheme.Modules.dualTriv t) (n + 1)⟩

/-- The non-zero powers of the zero module are zero, the negative ones included. -/
theorem isZero_integralPower {Y : Scheme.{u}} {M : Y.Modules} (hM : IsZero M) {n : ℤ}
    (hn : n ≠ 0) : IsZero (integralPower M n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hn
    | succ n => exact Scheme.Modules.isZero_tensorObj_right _ hM
  | negSucc n => exact Scheme.Modules.isZero_tensorObj_right _ (Scheme.Modules.isZero_dual hM)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {C : Over (Spec (CommRingCat.of k))}

/-- There are finitely many positive coroots, and the torus bundle of a line `θ` exists and is
unique up to isomorphism. -/
theorem exists_isRhoTorsor_unique [Algebra.FiniteType k H] [IsLocallyNoetherian C.left]
    (P : BorelTorus k H X) {θ : C.left.Modules} (hθ : θ.IsLocallyFreeOfRank 1) :
    P.positiveCoroots.Finite ∧ ∃ F : SchemeTorsor P.torusGroup C, IsRhoTorsor P θ F ∧
      ∀ F' : SchemeTorsor P.torusGroup C, IsRhoTorsor P θ F' → Nonempty (F' ≅ F) := by
  obtain ⟨F, hF⟩ := exists_isRhoTorsor P hθ
  exact ⟨finite_positiveCoroots P, F, hF, fun F' hF' => hF'.nonempty_iso hF⟩

/-- For a square root `θ` of the canonical bundle the line of each simple root of a connected
reductive group is the canonical bundle. -/
theorem nonempty_simpleRoot_iso_canonicalBundle [IsSmoothProjectiveCurve C.hom]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) (P : Pinning k H X)
    {θ : C.left.Modules}
    (e : Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)
    {F : SchemeTorsor P.torusGroup C} (hF : IsRhoTorsor P.toBorelTorus θ F) {α : X}
    (hα : α ∈ P.simpleRoots) :
    Nonempty (F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom) := by
  have := hG.1
  obtain ⟨a⟩ := hF α
  rw [finsum_positiveCoroots_eq_two P hG hα] at a
  exact ⟨a ≪≫ (nonempty_integralPower_two_iso θ).some ≪≫ e⟩

/-- For a trivial `θ` the trivial torsor is the torus bundle. -/
theorem isRhoTorsor_trivial (P : BorelTorus k H X) {θ : C.left.Modules}
    (t : θ ≅ Scheme.Modules.structureModule C.left) :
    IsRhoTorsor P θ (SchemeTorsor.trivial (SplitTorus.scheme k X) C) := fun χ => by
  obtain ⟨a⟩ := SplitTorus.nonempty_trivial_line_iso C χ
  obtain ⟨b⟩ := nonempty_integralPower_iso t (∑ᶠ l ∈ P.positiveCoroots, l χ)
  exact ⟨a ≪≫ b.symm⟩

/-- A character killed by every positive coroot gives a trivial line. -/
theorem nonempty_iso_of_forall_coroot_eq_zero (P : BorelTorus k H X) {θ : C.left.Modules}
    {F : SchemeTorsor P.torusGroup C} (hF : IsRhoTorsor P θ F) {χ : X}
    (hχ : ∀ l ∈ P.positiveCoroots, l χ = 0) :
    Nonempty (F.associatedBundle (FDComod.character k χ) ≅
      Scheme.Modules.structureModule C.left) := by
  obtain ⟨e⟩ := hF χ
  rw [finsum_mem_eq_zero_of_forall_eq_zero hχ] at e
  exact ⟨e⟩

/-- Without positive coroots the torus bundle is the one with all lines trivial. -/
theorem isRhoTorsor_iff_of_positiveCoroots_eq_empty (P : BorelTorus k H X)
    (hP : P.positiveCoroots = ∅) (θ : C.left.Modules) (F : SchemeTorsor P.torusGroup C) :
    IsRhoTorsor P θ F ↔ ∀ χ : X, Nonempty (F.associatedBundle (FDComod.character k χ) ≅
      Scheme.Modules.structureModule C.left) := by
  refine ⟨fun h χ => nonempty_iso_of_forall_coroot_eq_zero P h (by simp [hP]), fun h χ => ?_⟩
  have h0 : (∑ᶠ l ∈ P.positiveCoroots, l χ) = 0 := by simp [hP]
  rw [h0]
  exact h χ

section GLTwo

open GLTwoBorelTorus (glTwo)

/-- For `GL₂` the line of the character `(a, b)` is the power `θ^(a - b)`. -/
theorem isRhoTorsor_glTwo_iff {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Over (Spec (CommRingCat.of k))} (θ : C.left.Modules)
    (F : SchemeTorsor (glTwo k).torusGroup C) :
    IsRhoTorsor (glTwo k) θ F ↔ ∀ a b : ℤ,
      Nonempty (F.associatedBundle (FDComod.character k ((a, b) : ℤ × ℤ)) ≅
        integralPower θ (a - b)) := by
  have key : ∀ a b : ℤ, (∑ᶠ l ∈ (glTwo k).positiveCoroots, l (a, b)) = a - b := fun a b => by
    rw [GLTwoBorelTorus.positiveCoroots_eq, finsum_mem_singleton]
    rfl
  exact ⟨fun h a b => key a b ▸ h (a, b), fun h χ => (key χ.1 χ.2).symm ▸ h χ.1 χ.2⟩

/-- On the projective line the torus bundle of `GL₂` for a square root of the canonical bundle
exists, the line of the positive root is the canonical bundle, and the trivial torsor is not it. -/
theorem exists_isRhoTorsor_projectiveLine (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ θ : (projectiveLine k).left.Modules, θ.IsLocallyFreeOfRank 1 ∧
      Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom) ∧
      (∃ F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k), IsRhoTorsor (glTwo k) θ F ∧
        Nonempty (F.associatedBundle (FDComod.character k ((1, -1) : ℤ × ℤ)) ≅
          Scheme.canonicalBundle (projectiveLine k).hom)) ∧
      ¬ IsRhoTorsor (glTwo k) θ
        (SchemeTorsor.trivial (SplitTorus.scheme k (ℤ × ℤ)) (projectiveLine k)) := by
  obtain ⟨θ, hθ, ⟨e⟩⟩ := projectiveLine.exists_squareRoot k
  obtain ⟨F, hF⟩ := exists_isRhoTorsor (glTwo k) hθ
  obtain ⟨a⟩ := (isRhoTorsor_glTwo_iff θ F).1 hF 1 (-1)
  exact ⟨θ, hθ, ⟨e⟩, ⟨F, hF, ⟨a ≪≫ (nonempty_integralPower_two_iso θ).some ≪≫ e⟩⟩,
    not_isRhoTorsor_trivial_projectiveLine e⟩

/-- Over a point the trivial torsor of `GL₂` is not the torus bundle of `θ = 0`. -/
theorem not_isRhoTorsor_zero (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {θ : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.Modules} (hθ : IsZero θ) :
    ¬ IsRhoTorsor (glTwo k) θ
      (SchemeTorsor.trivial (SplitTorus.scheme k (ℤ × ℤ)) (Over.mk (𝟙 _))) := fun h => by
  obtain ⟨e⟩ := (isRhoTorsor_glTwo_iff θ _).1 h 1 0
  obtain ⟨a⟩ := SplitTorus.nonempty_trivial_line_iso (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    ((1, 0) : ℤ × ℤ)
  have : Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))
  exact Scheme.Modules.not_isZero_structureModule
    (((isZero_integralPower hθ (by norm_num : (1 : ℤ) - 0 ≠ 0)).of_iso e).of_iso a.symm)

/-- The zero module exists, so some `θ` fails. -/
theorem exists_not_isRhoTorsor (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ θ : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.Modules, ¬ IsRhoTorsor (glTwo k) θ
      (SchemeTorsor.trivial (SplitTorus.scheme k (ℤ × ℤ)) (Over.mk (𝟙 _))) := by
  open ZeroObject in
  exact ⟨0, not_isRhoTorsor_zero k (isZero_zero _)⟩

end GLTwo

end LanglandsStatement.RhoTorsorTests

end
