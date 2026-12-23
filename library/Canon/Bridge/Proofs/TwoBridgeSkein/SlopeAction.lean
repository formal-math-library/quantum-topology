/-
The action of the slopes of a boundary torus through a multiplicative model of the skein module.
-/
import Canon.Bridge.Proofs.TwoBridgeSkein.PeripheralTorus
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.CollarSlopeCore
import Canon.Lemmas.Skein.CollarUnionHom

/-!
# The slopes of a boundary torus in a multiplicative model

At `A = -1` the skein module of a connected oriented 3-manifold is the skein algebra of its
fundamental group, the union of links is the product and a framed knot goes to minus the class of
its core. Whenever a model of the skein module has these properties, up to signs, an end collar of
a torus makes the skein algebra of the torus act through a homomorphism of algebras, which sends
the threaded element of a coprime slope to plus or minus the class of that slope of the collar.

## Main results

* `Skein.exists_isUnionAlgebra_groupSkeinAlgebra_neg_one`: the isomorphism at `A = -1`.
* `Skein.IsCollarOfEnd.exists_traceHom_of_isUnionAlgebra`: the homomorphism through which the torus
  acts.
* `Skein.IsCollarOfEnd.exists_traceHom_neg_one`: both together.
-/

open scoped Manifold ContDiff
open CharacterVariety

noncomputable section

namespace FundamentalGroup

/-- An element represented by a loop is carried by a based map to an element represented by the
image of the loop. -/
theorem RepresentsLoop.mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {y : Y} {g : FundamentalGroup X x} {γ : C(Circle, X)} (hg : RepresentsLoop g γ) (f : C(X, Y))
    (hy : f x = y) : RepresentsLoop (FundamentalGroup.mapOfEq f hy g) (f.comp γ) := by
  subst hy
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact hg.map f

end FundamentalGroup

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- At `A = -1` the skein module of a connected oriented 3-manifold is the skein algebra of the
fundamental group, union being the product; a framed knot goes to minus its class. -/
theorem exists_isUnionAlgebra_groupSkeinAlgebra_neg_one [SecondCountableTopology M]
    [ConnectedSpace M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M) :
    ∃ ψ : SkeinModule o ℂ (-1) ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x),
      SkeinModule.IsUnionAlgebra ψ ∧
      ∀ (L : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
        L.HasCores (fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
        ψ (SkeinModule.mk o ℂ (-1) L) = -GroupSkeinAlgebra.of ℂ g := by
  obtain ⟨e, he⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  refine ⟨e, SkeinModule.isUnionAlgebra_of_forall_eq_prod x
    (fun g => -GroupSkeinAlgebra.of ℂ g) he, fun L c g hL hg => ?_⟩
  rw [he 1 L _ hL (fun _ => g) fun _ => hg]
  simp

/-- If an isomorphism onto the skein algebra of the group carries the union of links to the
product and framed knots to plus or minus their classes, then an end collar of a torus gives a
homomorphism of algebras from the skein algebra of the torus, through which the torus acts by
multiplication; it sends a coprime slope to plus or minus the class of the slope. -/
theorem IsCollarOfEnd.exists_traceHom_of_isUnionAlgebra {o : Manifold.Orientation I M}
    {e : (Circle × Circle) × ℝ → M} (h : IsCollarOfEnd Surface.torusOrientation o e)
    (F : C(Canon.Torus, M)) (hF : ∀ w, F w = e ((w.2, w.1), 0)) {x : M} (hx : F 1 = x) {A : ℂˣ}
    {ψ : SkeinModule o ℂ A ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x)}
    (hψ : SkeinModule.IsUnionAlgebra ψ)
    (hknot : ∀ (L : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
      L.HasCores (fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
      ∃ ε : ℤˣ, ψ (SkeinModule.mk o ℂ A L) = ε • GroupSkeinAlgebra.of ℂ g) :
    ∃ Θ : SkeinAlgebra Surface.torusOrientation ℂ A →ₐ[ℂ]
        GroupSkeinAlgebra ℂ (FundamentalGroup M x),
      (∀ z m, ψ (collarAction h ℂ A z m) = Θ z * ψ m) ∧
      ∀ p q : ℤ, IsCoprime p q → ∃ ε : ℤˣ, Θ (torusThreaded ℂ A (p, q)) =
        ε • GroupSkeinAlgebra.of ℂ
          (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass p q)) := by
  let θ : SkeinAlgebra Surface.torusOrientation ℂ A →ₗ[ℂ]
      GroupSkeinAlgebra ℂ (FundamentalGroup M x) :=
    (ψ : SkeinModule o ℂ A →ₗ[ℂ] _) ∘ₗ
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o ℂ A e
  have h1 : θ 1 = 1 := by
    show ψ (SkeinModule.map _ o ℂ A e 1) = 1
    rw [← h.collarAction_mk_empty ℂ A, map_one, Module.End.one_apply]
    exact hψ.1
  refine ⟨AlgHom.ofLinearMap θ h1 (fun z w => hψ.map_collar_mul h z w),
    fun z m => hψ.map_collarAction h z m, fun p q hpq => ?_⟩
  obtain ⟨L, c, hL, hcores, hc⟩ := h.exists_hasCores_map_torusThreaded ℂ A hpq
  have hbase : FundamentalGroup.RepresentsLoop (Canon.torusBaseClass p q)
      (Canon.torusCurve p q) :=
    (FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle)).mapOfEq
      (Canon.torusCurve p q) _
  have hrep := hbase.mapOfEq F hx
  have hcomp : F.comp (Canon.torusCurve p q) = c :=
    ContinuousMap.ext fun z => by rw [ContinuousMap.comp_apply, hF, hc]; rfl
  rw [hcomp] at hrep
  obtain ⟨ε, hε⟩ := hknot L c _ hcores hrep
  refine ⟨ε, ?_⟩
  rw [AlgHom.ofLinearMap_apply, ← hε, ← hL]
  rfl

/-- At `A = -1` an end collar of a torus gives a homomorphism of algebras from the skein algebra
of the torus, through which the torus acts by multiplication, to the skein algebra of the group,
the empty link going to `1`; it sends a coprime slope to plus or minus the class of the slope. -/
theorem IsCollarOfEnd.exists_traceHom_neg_one [SecondCountableTopology M] [ConnectedSpace M]
    {o : Manifold.Orientation I M} {e : (Circle × Circle) × ℝ → M}
    (h : IsCollarOfEnd Surface.torusOrientation o e) (hE : Module.finrank ℝ E = 3)
    (F : C(Canon.Torus, M)) (hF : ∀ w, F w = e ((w.2, w.1), 0)) {x : M} (hx : F 1 = x) :
    ∃ (ψ : SkeinModule o ℂ (-1) ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x))
      (Θ : SkeinAlgebra Surface.torusOrientation ℂ (-1) →ₐ[ℂ]
        GroupSkeinAlgebra ℂ (FundamentalGroup M x)),
      ψ (SkeinModule.mk o ℂ (-1) ∅) = 1 ∧
      (∀ z m, ψ (collarAction h ℂ (-1) z m) = Θ z * ψ m) ∧
      ∀ p q : ℤ, IsCoprime p q → ∃ ε : ℤˣ, Θ (torusThreaded ℂ (-1) (p, q)) =
        ε • GroupSkeinAlgebra.of ℂ
          (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass p q)) := by
  obtain ⟨ψ, hψ, hknot⟩ := exists_isUnionAlgebra_groupSkeinAlgebra_neg_one o hE x
  obtain ⟨Θ, hact, hΘ⟩ := h.exists_traceHom_of_isUnionAlgebra F hF hx hψ
    fun L c g hL hg => ⟨-1, by simp [hknot L c g hL hg]⟩
  exact ⟨ψ, Θ, hψ.1, hact, hΘ⟩

end Skein

end
