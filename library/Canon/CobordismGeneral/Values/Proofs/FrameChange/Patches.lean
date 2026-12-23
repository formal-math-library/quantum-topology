import Canon.CobordismGeneral.Generation.Proofs.Models.Profile
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismGeneral.Values.Proofs.FrameChange.LabelReflection

/-!
# Reflected families of patches

When the patches of a second family are those of a first one read in coordinates with one sign
changed, with a position coordinate reflected, then the labelled family of the second is the
reflection of that of the first. A model by linear rows and a form is of this kind when its rows,
form and labels are read in the changed coordinates, as the marked positions are odd.

## Main results

* `CobordismGeneral.Values.reflect_labelled`
* `CobordismGeneral.Values.reflectSpace_markPoint`, `profileTimes_flipCoord`
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow
open CobordismLow.Opens (value fieldBord)
open CobordismGeneral.Generation (Coord Rows Forms profileTimes)
open CobordismGeneral.Sites (labelled value_labelled eq_labelled)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Values

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} (j : ℕ) (r : Fin n)

/-- The reflection of a labelled family. -/
def reflectLabelled (σ : StructuredFamily (fieldStructure (labelType n)) m k a) :
    StructuredFamily (fieldStructure (labelType n)) m k a :=
  Opens.mapValue (flipLabelled r) (reflectStructured j σ) fun p ↦
    isAdmissible_flipLabelled r _ _
      (((reflectStructured j σ).str : TangentField (labelType n)
        (reflectStructured j σ).family.total).isAdmissible p)

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  {A : Patches P n m} {D : MovingGrid P k} (hA : A.IsPlaced D)
  {B : Patches Q n m} {D' : MovingGrid Q k} (hB : B.IsPlaced D')

include hA hB in
/-- The differential of reflected patches. -/
theorem inclLinear_deriv_reflect {i : Fin A.num} {i' : Fin B.num} {p : P} {q : Q} {u : Fin n → ℝ}
    (hu : (u, q) ∈ B.dom i') (hdom : ∀ x, (x, q) ∈ B.dom i' ↔ (flipCoord r x, p) ∈ A.dom i)
    (hpoint : ∀ x, (flipCoord r x, p) ∈ A.dom i →
      B.point i' (x, q) = reflectSpace n j (A.point i (flipCoord r x, p))) (w : Fin n → ℝ) :
    inclLinear n B.coords (B.deriv i' (u, q) w) =
      reflectSpace n j (inclLinear n A.coords (A.deriv i (flipCoord r u, p) (flipCoord r w))) := by
  have hopen : IsOpen {x : Fin n → ℝ | (x, q) ∈ B.dom i'} :=
    (hB.isOpen i').preimage (f := fun x : Fin n → ℝ ↦ (x, q)) (by fun_prop)
  have hdB : HasFDerivAt (fun x ↦ B.param i' (x, q)) (B.deriv i' (u, q)) u :=
    (hB.smooth i').hasFDerivAt (q := (u, q)) hu
  have hdA : HasFDerivAt (fun x ↦ A.param i (flipCoord r x, p))
      ((A.deriv i (flipCoord r u, p)).comp
        (flipCoord r : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) u := by
    have h := (hA.smooth i).hasFDerivAt (q := (flipCoord r u, p)) ((hdom u).1 hu)
    exact h.comp u (flipCoord r).hasFDerivAt
  have hev : (fun x ↦ reflectSpace n j (inclLinear n A.coords (A.param i (flipCoord r x, p))))
      =ᶠ[𝓝 u] fun x ↦ inclLinear n B.coords (B.param i' (x, q)) :=
    (hopen.eventually_mem hu).mono fun x hx ↦ (hpoint x ((hdom x).1 hx)).symm
  refine Prod.ext (funext fun l ↦ ?_) ?_
  · let ψ : ∀ N, (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ := fun N ↦
      ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).comp
        (inclLinear n N)
    have h₁ := (ψ B.coords).hasFDerivAt.comp u hdB
    have h₂ := (((ψ A.coords).hasFDerivAt.comp u hdA).const_mul (spaceSign j l))
    exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq
      (hev.mono fun x hx ↦ (congrArg (fun e : Ambient n ↦ e.1 l) hx).symm))) w
  · have h₁ := (ContinuousLinearMap.snd ℝ (Fin B.coords → ℝ) (Fin n → ℝ)).hasFDerivAt.comp u hdB
    have h₂ := (ContinuousLinearMap.snd ℝ (Fin A.coords → ℝ) (Fin n → ℝ)).hasFDerivAt.comp u hdA
    exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq
      (hev.mono fun x hx ↦ (congrArg Prod.snd hx).symm))) w

variable [T2Space P] [T2Space Q] {tag : Fin A.num → (Fin n → ℝ) × P → Fin n → Coord n}
  (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {tag' : Fin B.num → (Fin n → ℝ) × Q → Fin n → Coord n}
  (hb : ∀ i, ContinuousOn (tag' i) (B.dom i))
  (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, Q))

/-- **The reflection of a labelled family of patches** is that of the patches read in the changed
coordinates at reflected positions. -/
theorem reflect_labelled (e : Fin A.num ≃ Fin B.num)
    (hlabel : ∀ i, B.label (e i) = A.label i) (hI : D.grid g = D'.grid g')
    (hdom : ∀ i u s, (u, g' s) ∈ B.dom (e i) ↔ (flipCoord r u, g s) ∈ A.dom i)
    (hpoint : ∀ i u s, (flipCoord r u, g s) ∈ A.dom i →
      B.point (e i) (u, g' s) = reflectSpace n j (A.point i (flipCoord r u, g s)))
    (hframe : ∀ i u s l, (flipCoord r u, g s) ∈ A.dom i →
      B.frame (e i) (u, g' s) l =
        timeSign r l • flipCoord r (A.frame i (flipCoord r u, g s) l))
    (htag : ∀ i u s, (flipCoord r u, g s) ∈ A.dom i →
      tag' (e i) (u, g' s) = fun l ↦ flipCoord r (tag i (flipCoord r u, g s) l)) :
    reflectLabelled j r (labelled hA ha g) = labelled hB hb g' := by
  refine eq_labelled hB hb g' hI (fun β ↦ Set.ext fun p ↦ ?_) fun i' u p hu he ↦ ?_
  · change reflectPoint j p ∈ A.piece g (fun i ↦ A.label i = β) ↔ _
    rw [A.mem_piece_iff, B.mem_piece_iff]
    constructor
    · rintro ⟨i, u, hi, hu, he⟩
      have hu' : (flipCoord r (flipCoord r u), g p.2) ∈ A.dom i := by
        rw [flipCoord_flipCoord]
        exact hu
      refine ⟨e i, flipCoord r u, (hlabel i).trans hi, (hdom i _ _).2 hu', ?_⟩
      rw [hpoint i _ _ hu', flipCoord_flipCoord]
      exact (congrArg (reflectSpace n j) he).trans (reflectSpace_reflectSpace j p.1)
    · rintro ⟨i', u, hi', hu', he⟩
      obtain ⟨i, rfl⟩ := e.surjective i'
      have hu := (hdom i u _).1 hu'
      refine ⟨i, flipCoord r u, (hlabel i).symm.trans hi', hu, ?_⟩
      change A.point i (flipCoord r u, g p.2) = reflectSpace n j p.1
      rw [← he, hpoint i u _ hu, reflectSpace_reflectSpace]
  · obtain ⟨i, rfl⟩ := e.surjective i'
    have hu' := (hdom i u _).1 hu
    have hp : A.point i (flipCoord r u, g p.1.2) = reflectSpace n j p.1.1 := by
      rw [← he, hpoint i u _ hu', reflectSpace_reflectSpace]
    have hq := value_labelled hA ha g
      (⟨reflectPoint j p.1, (mem_total_reflectFamily j).1 p.2⟩ :
        (labelled hA ha g).family.total) hu' hp
    refine (congrArg (fun x ↦ flipLabelled r ((labelType n).map
      (reflectSpace n j : Ambient n →ₗ[ℝ] Ambient n) x)) hq).trans ?_
    refine Prod.ext (funext fun l ↦ ?_) (htag i u _ hu').symm
    change timeSign r l • reflectSpace n j
        (inclLinear n A.coords (A.deriv i (flipCoord r u, g p.1.2)
          (A.frame i (flipCoord r u, g p.1.2) l))) =
      inclLinear n B.coords (B.deriv (e i) (u, g' p.1.2) (B.frame (e i) (u, g' p.1.2) l))
    rw [inclLinear_deriv_reflect j r hA hB hu (fun x ↦ hdom i x _) (fun x hx ↦ hpoint i x _ hx),
      hframe i u _ l hu', map_smul, map_smul, map_smul, map_smul, flipCoord_flipCoord]

/-! ### Models by rows and forms -/

/-- The marked positions are odd in each coordinate. -/
theorem reflectSpace_markPoint {d : ℕ} (r : Fin (d + 1)) (u t : Fin (d + 1) → ℝ) :
    reflectSpace (d + 1) ((r : ℕ) + 1)
        (inclLinear (d + 1) (d + 1 + 1) (Patches.markPoint 0 u, t)) =
      inclLinear (d + 1) (d + 1 + 1) (Patches.markPoint 0 (flipCoord r u), t) := by
  refine Prod.ext (funext fun l ↦ ?_) rfl
  by_cases hl : l < d + 1 + 1
  · rcases l with _ | l
    · simp [inclLinear, spaceSign, Patches.markPoint]
    · have hl' : l < d + 1 := by omega
      have e : (⟨l + 1, hl⟩ : Fin (d + 1 + 1)) = (⟨l, hl'⟩ : Fin (d + 1)).succ := rfl
      simp only [reflectSpace_fst, inclLinear, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, dif_pos hl, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', e, Patches.markPoint,
        Fin.cons_succ, flipCoord_apply]
      by_cases h : l = r
      · simp [spaceSign, timeSign, h, Real.arctan_neg]
      · simp [spaceSign, timeSign, Fin.ext_iff, h]
  · simp [inclLinear, show ¬ l ≤ d + 1 by omega]

/-- Rows and a form read in changed coordinates give the times read there. -/
theorem profileTimes_flipCoord {d : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (r : Fin (d + 1)) {L : Rows P d} {L' : Rows Q d} {μ : (Fin d → ℝ) × P → ℝ}
    {μ' : (Fin d → ℝ) × Q → ℝ} {F : Forms P d} {F' : Forms Q d} {p : P} {q : Q}
    (hL : ∀ u, L' q u = L p (flipCoord r u))
    (hF : ∀ u, F' q u u = F p (flipCoord r u) (flipCoord r u))
    (hμ : ∀ y, μ' (y, q) = μ (y, p)) (u : Fin (d + 1) → ℝ) :
    profileTimes L' μ' F' (u, q) = profileTimes L μ F (flipCoord r u, p) := by
  funext l
  cases l using Fin.lastCases with
  | last => simp [hL, hF, hμ]
  | cast i => simp [hL]

end CobordismGeneral.Values
