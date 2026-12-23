import Canon.Bridge.Proofs.DerivedGeometry.ShortExactCofibres
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExactCoherent
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExactPolynomial

/-!
# Cofibre sequences of Koszul duals

Along a map `ρ` from a semifree algebra `R` to an exterior algebra, a short exact sequence of
graded modules gives a null pushout square of semifree resolutions of the restricted Koszul duals,
and the resolution of that of a free graded module `C[x₁, …, xₙ] ⊗ P` is the resolution of `P`.

## Main results

* `DerivedGeometry.SupportConditions.exists_nullPushout_koszulDual`;
* `DerivedGeometry.SupportConditions.nonempty_iso_koszulDual_tensor`;
* `DerivedGeometry.SupportConditions.isCoherent_of_quasiIso_koszulDual`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open scoped TensorProduct

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {C : Type u} [CommRing C] [Algebra k C] {n : ℕ} (ρ : R.1.obj ⟶ (exteriorDG k C (Fin n → C)).obj)

section

variable {N N' N'' : Type u}
  [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N]
  [AddCommGroup N'] [Module C N'] [Module (MvPolynomial (Fin n) C) N']
  [IsScalarTower C (MvPolynomial (Fin n) C) N']
  [AddCommGroup N''] [Module C N''] [Module (MvPolynomial (Fin n) C) N'']
  [IsScalarTower C (MvPolynomial (Fin n) C) N'']
  {G : PolyGrading C n N} {G' : PolyGrading C n N'} {G'' : PolyGrading C n N''}

/-- **A short exact sequence of graded modules gives a null pushout square of resolutions of the
restricted Koszul duals.** -/
theorem exists_nullPushout_koszulDual {φ : N →ₗ[MvPolynomial (Fin n) C] N'}
    {ψ : N' →ₗ[MvPolynomial (Fin n) C] N''} (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m)
    (hψ : ∀ m, ∀ v ∈ G'.piece m, ψ v ∈ G''.piece m) (hinj : Function.Injective φ)
    (hexact : Function.Exact φ ψ) (hsurj : Function.Surjective ψ)
    {L K P : SemifreeModule R.1.obj} {a : L.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ}
    {b : K.toDGModule ⟶ (G'.koszulDual k).restrictScalars ρ}
    {c : P.toDGModule ⟶ (G''.koszulDual k).restrictScalars ρ}
    (ha : DGModule.quasiIsomorphisms R.1.obj a) (hb : DGModule.quasiIsomorphisms R.1.obj b)
    (hc : DGModule.quasiIsomorphisms R.1.obj c) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 0 0)) ≅ hoObj (moduleObject R L)) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 1 0)) ≅ hoObj (moduleObject R K)) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 1 1)) ≅ hoObj (moduleObject R P)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := PolyGrading.koszulDualMap_shortExact k hφ hψ hinj hexact hsurj
  exact exists_nullPushout_of_shortExact
    (f := DGModule.restrictHom ρ (PolyGrading.koszulDualMap k φ hφ))
    (g := DGModule.restrictHom ρ (PolyGrading.koszulDualMap k ψ hψ)) h₁
    (DGModule.hom_ext fun x => by
      have h := congrArg (fun f : G.koszulDual k ⟶ G''.koszulDual k => f.toLinearMap x) h₂
      exact h) h₃ h₄ ha hb hc

omit [CharZero k] in
/-- A resolution of the restricted Koszul dual of a finite graded module is coherent. -/
theorem isCoherent_of_quasiIso_koszulDual [IsNoetherianRing C]
    [Module.Finite (MvPolynomial (Fin n) C) N]
    (hρ : ∀ c : C, ∃ a ∈ R.1.obj.deg 0, R.1.obj.d a = 0 ∧
      ρ.toAlgHom a = algebraMap C (ExteriorAlgebra C (Fin n → C)) c)
    {L : SemifreeModule R.1.obj} {q : L.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ}
    (hq : DGModule.quasiIsomorphisms R.1.obj q) : L.toDGModule.IsCoherent :=
  DGModule.IsCoherent.of_quasiIso q hq (G.isCoherent_restrictScalars_koszulDual ρ hρ)

end

omit [CharZero k] in
/-- **Resolutions of a module and of the Koszul dual of the free graded module on it are
isomorphic.** -/
theorem nonempty_iso_koszulDual_tensor {P : Type u} [AddCommGroup P] [Module C P]
    {L K : SemifreeModule R.1.obj}
    {a : L.toDGModule ⟶
      ((ExteriorAction.trivial C (Fin n → C) P).toDGModule k).restrictScalars ρ}
    {b : K.toDGModule ⟶ ((PolyGrading.tensor C n P).koszulDual k).restrictScalars ρ}
    (ha : DGModule.quasiIsomorphisms R.1.obj a) (hb : DGModule.quasiIsomorphisms R.1.obj b) :
    Nonempty (hoObj (moduleObject R L) ≅ hoObj (moduleObject R K)) :=
  nonempty_hoObj_iso_of_quasiIso_resolutions
    ((DGModule.quasiIsomorphisms R.1.obj).comp_mem _ _ ha
      (DGModule.quasiIsomorphisms_restrictHom ρ (PolyGrading.quasiIsomorphisms_tensorIncl k C n P)))
    hb

end DerivedGeometry.SupportConditions
