/-
A chain of the empty diagram that spans a free summand.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart

/-!
# The chains of the empty diagram

In homological degree `0` the empty diagram has a chain on which a functional over the symmetric
polynomials is `1`: the class of the empty foam.  A multiple of such an element lies in `I M` only
if the factor lies in `I`.  Modulo the kernel of a map `S → k` a free `S`-module of rank one is `k`.
-/

namespace ComplementaryLemmas

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness

set_option maxSynthPendingDepth 3

/-- If a functional is `1` at `x`, then a multiple of `x` lies in `I M` only if the factor lies in
the ideal `I`. -/
theorem mem_of_smul_mem_smul_top {S M : Type} [CommRing S] [AddCommGroup M] [Module S M]
    (φ : M →ₗ[S] S) {x : M} (hx : φ x = 1) {I : Ideal S} {p : S}
    (h : p • x ∈ I • (⊤ : Submodule S M)) : p ∈ I := by
  have hp : φ (p • x) ∈ I :=
    Submodule.smul_induction_on (p := fun y => φ y ∈ I) h
      (fun a ha y _ => by rw [map_smul]; exact Ideal.mul_mem_right _ _ ha)
      fun y z hy hz => by rw [map_add]; exact Ideal.add_mem _ hy hz
  rwa [map_smul, hx, smul_eq_mul, mul_one] at hp

/-- A free module of rank one over a `k`-algebra `S`, modulo the kernel of a map `S → k`, is
`k`. -/
theorem nonempty_quotient_smul_top_equiv {k S M : Type} [CommRing k] [CommRing S] [Algebra k S]
    [AddCommGroup M] [Module S M] [Module k M] [IsScalarTower k S M] (ε : S →+* k)
    (hε : ∀ a, ε (algebraMap k S a) = a) (f : M ≃ₗ[S] S) :
    Nonempty ((M ⧸ RingHom.ker ε • (⊤ : Submodule S M)) ≃ₗ[k] k) := by
  let c : S →ₗ[k] k :=
    { ε.toAddMonoidHom with
      map_smul' := fun a s => by
        show ε (a • s) = a * ε s
        rw [Algebra.smul_def, map_mul, hε] }
  let g : M →ₗ[k] k := c.comp (f.toLinearMap.restrictScalars k)
  have hg : Function.Surjective g := fun a =>
    ⟨f.symm (algebraMap k S a), (congrArg ε (f.apply_symm_apply _)).trans (hε a)⟩
  have hk : LinearMap.ker g =
      (RingHom.ker ε • (⊤ : Submodule S M)).restrictScalars k := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · have h : f x • f.symm 1 = x := f.injective <|
        (map_smul f (f x) _).trans <| by rw [f.apply_symm_apply, smul_eq_mul, mul_one]
      exact (congrArg (· ∈ RingHom.ker ε • (⊤ : Submodule S M)) h).mp
        (Submodule.smul_mem_smul hx trivial)
    · refine Submodule.smul_induction_on (p := fun y => y ∈ LinearMap.ker g)
        ((Submodule.restrictScalars_mem k _ x).1 hx) (fun a ha y _ => ?_)
        fun y z hy hz => add_mem hy hz
      show ε (f (a • y)) = 0
      rw [map_smul, smul_eq_mul, map_mul, show ε a = 0 from ha, zero_mul]
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv k _).symm.trans <|
    (Submodule.quotEquivOfEq _ _ hk.symm).trans (g.quotKerEquivOfSurjective hg)⟩

/-- The empty diagram has a chain with the value `1` under a functional. -/
theorem exists_unit_emptyChain (N : ℕ) (k : Type) [CommRing k] :
    ∃ (x : emptyDiagram.Chain N k 0)
      (φ : emptyDiagram.Chain N k 0 →ₗ[SymPoly N k] SymPoly N k), φ x = 1 := by
  have hΓ : ∀ Γ : PlaneWeb, Γ = PlaneWeb.empty → ∃ (x : StateSpace N k Γ)
      (φ : StateSpace N k Γ →ₗ[SymPoly N k] SymPoly N k), φ x = 1 := by
    rintro Γ rfl
    exact ⟨_, StateSpace.emptyPairing N k, StateSpace.emptyPairing_empty N k⟩
  have : IsEmpty (Fin (emptyDiagram.numEdges + emptyDiagram.numCrossings * 8)) :=
    ⟨fun i => i.elim0⟩
  choose x φ h using fun r : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} =>
    hΓ (emptyDiagram.resolution r.1) (PlaneWeb.eq_empty (Finset.card_eq_zero.2
      (Finset.eq_empty_of_isEmpty (emptyDiagram.present r.1))))
  exact ⟨x, (φ ⟨fun c => c.elim0, by simp [stateDegree]⟩).comp (LinearMap.proj _), h _⟩

end ComplementaryLemmas
