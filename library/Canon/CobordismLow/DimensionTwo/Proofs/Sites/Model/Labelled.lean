import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Blend

/-!
# Labelled families of patches

Placed patches of dimension two with a label at each point of their domains give families of
labelled framed bordisms, naturally in the simplex of parameters.

## Main definitions

* `CobordismLow.Patches.IsPlaced.labelled`: the labelled family over a simplex of parameters.

## Main results

* `CobordismLow.Patches.IsPlaced.eq_labelled`, `labelled_congr`, `labelled_congr_point`,
  `labelled_comp_map`.
-/

open CategoryTheory Simplicial Opposite Set Function Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismLow.Patches

variable {P : Type*} [TopologicalSpace P] [T2Space P] {m : ℕ} {k : Fin 2 → ℕ}
  {A : Patches P 2 m} {D : MovingGrid P k} (hA : A.IsPlaced D)
  {tag : Fin A.num → (Fin 2 → ℝ) × P → ℝ × ℝ} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {a b : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The labelled family of the patches over a simplex of parameters. -/
def IsPlaced.labelled : StructuredFamily (fieldStructure labelType) m k a :=
  ⟨hA.family g, ({
    value := fun p ↦ (((hA.framing g).vec p,
      tag (hA.paramOf g p).1 ((hA.paramOf g p).2.1, g (hA.paramOf g p).2.2)) :
        (Fin 2 → Ambient 2) × (ℝ × ℝ))
    continuous_value := (hA.framing g).continuous_vec.prodMk <|
      continuous_iff_continuousAt.2 fun p ↦
        ((hA.continuousAt_comp g ha (hA.paramOf_mem g p).1).comp
          (hA.continuous_paramOf g).continuousAt :)
    isAdmissible := fun p ↦ (Framing.toTangentField (hA.framing g)).isAdmissible p } :
    TangentField labelType (hA.family g).total)⟩

/-- The value at a point of a patch: the pushed frame and the label. -/
theorem IsPlaced.value_labelled (p : (hA.labelled ha g).family.total) {i : Fin A.num}
    {u : Fin 2 → ℝ} (hu : (u, g p.1.2) ∈ A.dom i) (he : A.point i (u, g p.1.2) = p.1.1) :
    value (hA.labelled ha g) p =
      ((fun j ↦ inclLinear 2 A.coords (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) j))),
        tag i (u, g p.1.2)) := by
  refine Prod.ext (funext fun j ↦ hA.vec_framing g p hu he j) ?_
  change (fun x : A.Index a.len ↦ tag x.1 (x.2.1, g x.2.2)) (hA.paramOf g p) = _
  rw [hA.paramOf_eq g p hu he]

/-- A labelled family with the intervals, parts and values of the patches is that of the
patches. -/
theorem IsPlaced.eq_labelled {σ : StructuredFamily (fieldStructure labelType) m k a}
    (hI : σ.family.intervals = D.grid g)
    (hpart : ∀ β, σ.family.part β = A.piece g fun i ↦ A.label i = β)
    (hvalue : ∀ (i : Fin A.num) (u : Fin 2 → ℝ) (p : σ.family.total), (u, g p.1.2) ∈ A.dom i →
      A.point i (u, g p.1.2) = p.1.1 → value σ p =
        ((fun j ↦ inclLinear 2 A.coords (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) j))),
          tag i (u, g p.1.2))) :
    σ = hA.labelled ha g := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext hpart)) fun p hp hp' ↦ ?_
  obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p).1 hp'
  exact (hvalue i u ⟨p, hp⟩ hu he).trans (hA.value_labelled ha g ⟨p, hp'⟩ hu he).symm

/-- Labelled patches whose domains, points, values and grids along two simplices of parameters
agree give the same labelled family. -/
theorem IsPlaced.labelled_congr {Q : Type*} [TopologicalSpace Q] [T2Space Q] {B : Patches Q 2 m}
    {D' : MovingGrid Q k} (hB : B.IsPlaced D') {tag' : Fin B.num → (Fin 2 → ℝ) × Q → ℝ × ℝ}
    (hb : ∀ i, ContinuousOn (tag' i) (B.dom i)) (g' : C(Canon.TopologicalSimplex a.len, Q))
    (e : Fin A.num ≃ Fin B.num) (hlabel : ∀ i, B.label (e i) = A.label i)
    (hdom : ∀ i u s, (u, g' s) ∈ B.dom (e i) ↔ (u, g s) ∈ A.dom i) (hI : D.grid g = D'.grid g')
    (hpoint : ∀ i u s, (u, g s) ∈ A.dom i → B.point (e i) (u, g' s) = A.point i (u, g s))
    (hframe : ∀ i u s j, (u, g s) ∈ A.dom i →
      inclLinear 2 B.coords (B.deriv (e i) (u, g' s) (B.frame (e i) (u, g' s) j)) =
        inclLinear 2 A.coords (A.deriv i (u, g s) (A.frame i (u, g s) j)))
    (htag : ∀ i u s, (u, g s) ∈ A.dom i → tag' (e i) (u, g' s) = tag i (u, g s)) :
    hA.labelled ha g = hB.labelled hb g' := by
  refine hB.eq_labelled hb g' hI (fun β ↦ Set.ext fun p ↦ ?_) fun i' u p hu he ↦ ?_
  · show (p ∈ A.piece g fun i ↦ A.label i = β) ↔ _
    refine Iff.trans ?_ (B.mem_piece_iff g' _ p).symm
    refine (A.mem_piece_iff g _ p).trans ⟨?_, ?_⟩
    · rintro ⟨i, u, hi, hu, he⟩
      exact ⟨e i, u, (hlabel i).trans hi, (hdom i u _).2 hu, (hpoint i u _ hu).trans he⟩
    · rintro ⟨i', u, hi', hu', he⟩
      obtain ⟨i, rfl⟩ := e.surjective i'
      have hu := (hdom i u _).1 hu'
      exact ⟨i, u, (hlabel i).symm.trans hi', hu, (hpoint i u _ hu).symm.trans he⟩
  · obtain ⟨i, rfl⟩ := e.surjective i'
    have hu' := (hdom i u _).1 hu
    rw [htag i u _ hu', hA.value_labelled ha g p hu' ((hpoint i u _ hu').symm.trans he)]
    exact Prod.ext (funext fun j ↦ (hframe i u _ j hu').symm) rfl

/-- Labelled patches with the same domains, points, frames, labels and grids along two simplices of
parameters give the same labelled family: the pushed frames follow the points. -/
theorem IsPlaced.labelled_congr_point {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    {B : Patches Q 2 m} {D' : MovingGrid Q k} (hB : B.IsPlaced D')
    {tag' : Fin B.num → (Fin 2 → ℝ) × Q → ℝ × ℝ} (hb : ∀ i, ContinuousOn (tag' i) (B.dom i))
    (g' : C(Canon.TopologicalSimplex a.len, Q)) (e : Fin A.num ≃ Fin B.num)
    (hlabel : ∀ i, B.label (e i) = A.label i)
    (hdom : ∀ i u s, (u, g' s) ∈ B.dom (e i) ↔ (u, g s) ∈ A.dom i) (hI : D.grid g = D'.grid g')
    (hpoint : ∀ i u s, (u, g s) ∈ A.dom i → B.point (e i) (u, g' s) = A.point i (u, g s))
    (hframe : ∀ i u s, (u, g s) ∈ A.dom i → B.frame (e i) (u, g' s) = A.frame i (u, g s))
    (htag : ∀ i u s, (u, g s) ∈ A.dom i → tag' (e i) (u, g' s) = tag i (u, g s)) :
    hA.labelled ha g = hB.labelled hb g' :=
  hA.labelled_congr ha g hB hb g' e hlabel hdom hI hpoint (fun i u s j hu ↦ by
    rw [hframe i u s hu]
    exact deriv_congr hu (hA.isOpen i) (hA.smooth i) (hB.smooth _) ((hdom i u s).2 hu)
      (fun x hx ↦ hpoint i x s hx) _) htag

/-- The labelled family of patches is natural in the simplex of parameters. -/
theorem IsPlaced.labelled_comp_map (f : b ⟶ a) :
    hA.labelled ha (g.comp (Canon.TopologicalSimplex.map f)) =
      (hA.labelled ha g).reindex some (fun _ ↦ OrderHom.id) f := by
  refine (hA.eq_labelled ha _ rfl (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_).symm
  · refine Iff.trans ?_ (A.mem_piece_iff _ _ p).symm
    constructor
    · rintro ⟨-, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := (A.mem_piece_iff g (fun i ↦ A.label i = β') _).1 hp
      exact ⟨i, u, hi.trans (Option.some_injective _ hβ), hu, he⟩
    · rintro ⟨i, u, hi, hu, he⟩
      refine ⟨?_, β, rfl,
        (A.mem_piece_iff g (fun i ↦ A.label i = β) _).2 ⟨i, u, hi, hu, he⟩⟩
      show timeParam p ∈ (D.grid (g.comp (Canon.TopologicalSimplex.map f))).box
      have ht : timeParam p =
          (A.time i (u, g (Canon.TopologicalSimplex.map f p.2)), p.2) := by
        rw [timeParam, ← he]; rfl
      rw [ht]
      exact (D.mem_box_grid _).2 (hA.mem_span hu)
  · exact hA.value_labelled ha g
      ((hA.family g).isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f |>.toBase p) hu he

end CobordismLow.Patches
