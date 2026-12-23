import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismGeneral.Values.Proofs.Reverse.Family

/-!
# Families of patches with a time reversed

When the patches of a second family are those of a first one with one time negated, in the same
coordinates, frames and labels, over the negated intervals, then the labelled family of the second
is that of the first with this time reversed.

## Main results

* `CobordismGeneral.Generation.reverse_labelled`
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value fieldBord)
open CobordismGeneral.Sites (labelled value_labelled eq_labelled)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

open Values (reflectTimes reflectTimes_reflectTimes reversePoint reverseStructured reverseGrid
  mem_total_reverseFamily)

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} (i : Fin n)
  {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  {A : Patches P n m} {D : MovingGrid P k} (hA : A.IsPlaced D)
  {B : Patches Q n m} {D' : MovingGrid Q k} (hB : B.IsPlaced D')

include hA hB in
/-- The differential of patches with a time negated. -/
theorem inclLinear_deriv_reverse {r : Fin A.num} {r' : Fin B.num} {p : P} {q : Q}
    {u : Fin n → ℝ} (hu : (u, q) ∈ B.dom r') (hdom : ∀ x, (x, q) ∈ B.dom r' ↔ (x, p) ∈ A.dom r)
    (hpoint : ∀ x, (x, p) ∈ A.dom r → B.point r' (x, q) = reflectTimes i (A.point r (x, p)))
    (w : Fin n → ℝ) :
    inclLinear n B.coords (B.deriv r' (u, q) w) =
      reflectTimes i (inclLinear n A.coords (A.deriv r (u, p) w)) := by
  have hopen : IsOpen {x : Fin n → ℝ | (x, q) ∈ B.dom r'} :=
    (hB.isOpen r').preimage (f := fun x : Fin n → ℝ ↦ (x, q)) (by fun_prop)
  have hdB : HasFDerivAt (fun x ↦ B.param r' (x, q)) (B.deriv r' (u, q)) u :=
    (hB.smooth r').hasFDerivAt (q := (u, q)) hu
  have hdA : HasFDerivAt (fun x ↦ A.param r (x, p)) (A.deriv r (u, p)) u :=
    (hA.smooth r).hasFDerivAt (q := (u, p)) ((hdom u).1 hu)
  have hev : (fun x ↦ reflectTimes i (inclLinear n A.coords (A.param r (x, p))))
      =ᶠ[𝓝 u] fun x ↦ inclLinear n B.coords (B.param r' (x, q)) :=
    (hopen.eventually_mem hu).mono fun x hx ↦ (hpoint x ((hdom x).1 hx)).symm
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · let ψ : ∀ N, (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ := fun N ↦
      ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).comp
        (inclLinear n N)
    exact DFunLike.congr_fun (((ψ B.coords).hasFDerivAt.comp u hdB).unique
      (((ψ A.coords).hasFDerivAt.comp u hdA).congr_of_eventuallyEq
        (hev.mono fun x hx ↦ (congrArg (fun e : Ambient n ↦ e.1 l) hx).symm))) w
  · let ψ : ∀ N, (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ := fun N ↦
      (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))
    have h₂ := ((ψ A.coords).hasFDerivAt.comp u hdA).const_mul (Values.timeSign i l)
    exact DFunLike.congr_fun (((ψ B.coords).hasFDerivAt.comp u hdB).unique
      (h₂.congr_of_eventuallyEq
        (hev.mono fun x hx ↦ (congrArg (fun e : Ambient n ↦ e.2 l) hx).symm))) w

variable [T2Space P] [T2Space Q] {tag : Fin A.num → (Fin n → ℝ) × P → Fin n → Coord n}
  (ha : ∀ r, ContinuousOn (tag r) (A.dom r))
  {tag' : Fin B.num → (Fin n → ℝ) × Q → Fin n → Coord n}
  (hb : ∀ r, ContinuousOn (tag' r) (B.dom r))
  (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, Q))

/-- **A labelled family of patches with a time reversed** is that of the patches with the time
negated. -/
theorem reverse_labelled (e : Fin A.num ≃ Fin B.num) (hlabel : ∀ r, B.label (e r) = A.label r)
    (hI : reverseGrid i (D.grid g) = D'.grid g')
    (hdom : ∀ r u s, (u, g' s) ∈ B.dom (e r) ↔ (u, g s) ∈ A.dom r)
    (hpoint : ∀ r u s, (u, g s) ∈ A.dom r →
      B.point (e r) (u, g' s) = reflectTimes i (A.point r (u, g s)))
    (hframe : ∀ r u s, (u, g s) ∈ A.dom r → B.frame (e r) (u, g' s) = A.frame r (u, g s))
    (htag : ∀ r u s, (u, g s) ∈ A.dom r → tag' (e r) (u, g' s) = tag r (u, g s)) :
    reverseStructured i (labelled hA ha g) = labelled hB hb g' := by
  refine eq_labelled hB hb g' hI (fun β ↦ Set.ext fun p ↦ ?_) fun r' u p hu he ↦ ?_
  · change reversePoint i p ∈ A.piece g (fun r ↦ A.label r = β) ↔ _
    rw [A.mem_piece_iff, B.mem_piece_iff]
    constructor
    · rintro ⟨r, u, hr, hu, he⟩
      refine ⟨e r, u, (hlabel r).trans hr, (hdom r _ _).2 hu, ?_⟩
      exact (hpoint r u _ hu).trans
        ((congrArg (reflectTimes i) he).trans (reflectTimes_reflectTimes i p.1))
    · rintro ⟨r', u, hr', hu', he⟩
      obtain ⟨r, rfl⟩ := e.surjective r'
      have hu := (hdom r u _).1 hu'
      refine ⟨r, u, (hlabel r).symm.trans hr', hu, ?_⟩
      change A.point r (u, g p.2) = reflectTimes i p.1
      rw [← he, hpoint r u _ hu, reflectTimes_reflectTimes]
  · obtain ⟨r, rfl⟩ := e.surjective r'
    have hu' := (hdom r u _).1 hu
    have hp : A.point r (u, g p.1.2) = reflectTimes i p.1.1 := by
      rw [← he, hpoint r u _ hu', reflectTimes_reflectTimes]
    have hq := value_labelled hA ha g
      (⟨reversePoint i p.1, (mem_total_reverseFamily i).1 p.2⟩ :
        (labelled hA ha g).family.total) hu' hp
    refine (congrArg (fun x ↦ (labelType n).map
      (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) hq).trans ?_
    refine Prod.ext (funext fun l ↦ ?_) (htag r u _ hu').symm
    change reflectTimes i (inclLinear n A.coords (A.deriv r (u, g p.1.2)
        (A.frame r (u, g p.1.2) l))) =
      inclLinear n B.coords (B.deriv (e r) (u, g' p.1.2) (B.frame (e r) (u, g' p.1.2) l))
    rw [inclLinear_deriv_reverse i hA hB hu (fun x ↦ hdom r x _) (fun x hx ↦ hpoint r x _ hx),
      hframe r u _ hu']

end CobordismGeneral.Generation
