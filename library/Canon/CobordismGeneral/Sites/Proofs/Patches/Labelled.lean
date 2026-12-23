import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Blend

/-!
# Labelled families of patches in every dimension

Placed patches of any dimension with a label at each point of their domains give families of
labelled framed bordisms, naturally in the simplex of parameters; one placed patch parametrises
the whole of its families.

## Main definitions

* `CobordismGeneral.Sites.labelled`: the family over a simplex of parameters.

## Main results

* `CobordismGeneral.Sites.eq_labelled`, `labelled_congr`, `labelled_congr_point`,
  `labelled_comp_map`, `isPatchOf_labelled`.
-/

open CategoryTheory Simplicial Opposite Set Function Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Generation (Coord)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismGeneral.Sites

variable {n : ℕ}

section Labelled

variable {P : Type*} [TopologicalSpace P] [T2Space P] {m : ℕ} {k : Fin n → ℕ}
  {A : Patches P n m} {D : MovingGrid P k} (hA : A.IsPlaced D)
  {tag : Fin A.num → (Fin n → ℝ) × P → Fin n → Coord n} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {a b : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The labelled family of the patches over a simplex of parameters. -/
def labelled : StructuredFamily (fieldStructure (labelType n)) m k a :=
  ⟨hA.family g, ({
    value := fun p ↦ (((hA.framing g).vec p,
      tag (hA.paramOf g p).1 ((hA.paramOf g p).2.1, g (hA.paramOf g p).2.2)) :
        (Fin n → Ambient n) × (Fin n → Coord n))
    continuous_value := (hA.framing g).continuous_vec.prodMk <|
      continuous_iff_continuousAt.2 fun p ↦
        ((hA.continuousAt_comp g ha (hA.paramOf_mem g p).1).comp
          (hA.continuous_paramOf g).continuousAt :)
    isAdmissible := fun p ↦ (Framing.toTangentField (hA.framing g)).isAdmissible p } :
    TangentField (labelType n) (hA.family g).total)⟩

/-- The value at a point of a patch: the pushed frame and the label. -/
theorem value_labelled (p : (labelled hA ha g).family.total) {i : Fin A.num}
    {u : Fin n → ℝ} (hu : (u, g p.1.2) ∈ A.dom i) (he : A.point i (u, g p.1.2) = p.1.1) :
    value (labelled hA ha g) p =
      ((fun j ↦ inclLinear n A.coords (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) j))),
        tag i (u, g p.1.2)) := by
  refine Prod.ext (funext fun j ↦ hA.vec_framing g p hu he j) ?_
  change (fun x : A.Index a.len ↦ tag x.1 (x.2.1, g x.2.2)) (hA.paramOf g p) = _
  rw [hA.paramOf_eq g p hu he]

/-- A labelled family with the intervals, parts and values of the patches is that of the
patches. -/
theorem eq_labelled {σ : StructuredFamily (fieldStructure (labelType n)) m k a}
    (hI : σ.family.intervals = D.grid g)
    (hpart : ∀ β, σ.family.part β = A.piece g fun i ↦ A.label i = β)
    (hvalue : ∀ (i : Fin A.num) (u : Fin n → ℝ) (p : σ.family.total), (u, g p.1.2) ∈ A.dom i →
      A.point i (u, g p.1.2) = p.1.1 → value σ p =
        ((fun j ↦ inclLinear n A.coords (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) j))),
          tag i (u, g p.1.2))) :
    σ = labelled hA ha g := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext hpart)) fun p hp hp' ↦ ?_
  obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p).1 hp'
  exact (hvalue i u ⟨p, hp⟩ hu he).trans (value_labelled hA ha g ⟨p, hp'⟩ hu he).symm

/-- Labelled patches whose domains, points, values and grids along two simplices of parameters
agree give the same labelled family. -/
theorem labelled_congr {Q : Type*} [TopologicalSpace Q] [T2Space Q] {B : Patches Q n m}
    {D' : MovingGrid Q k} (hB : B.IsPlaced D')
    {tag' : Fin B.num → (Fin n → ℝ) × Q → Fin n → Coord n}
    (hb : ∀ i, ContinuousOn (tag' i) (B.dom i)) (g' : C(Canon.TopologicalSimplex a.len, Q))
    (e : Fin A.num ≃ Fin B.num) (hlabel : ∀ i, B.label (e i) = A.label i)
    (hdom : ∀ i u s, (u, g' s) ∈ B.dom (e i) ↔ (u, g s) ∈ A.dom i) (hI : D.grid g = D'.grid g')
    (hpoint : ∀ i u s, (u, g s) ∈ A.dom i → B.point (e i) (u, g' s) = A.point i (u, g s))
    (hframe : ∀ i u s j, (u, g s) ∈ A.dom i →
      inclLinear n B.coords (B.deriv (e i) (u, g' s) (B.frame (e i) (u, g' s) j)) =
        inclLinear n A.coords (A.deriv i (u, g s) (A.frame i (u, g s) j)))
    (htag : ∀ i u s, (u, g s) ∈ A.dom i → tag' (e i) (u, g' s) = tag i (u, g s)) :
    labelled hA ha g = labelled hB hb g' := by
  refine eq_labelled hB hb g' hI (fun β ↦ Set.ext fun p ↦ ?_) fun i' u p hu he ↦ ?_
  · change (p ∈ A.piece g fun i ↦ A.label i = β) ↔ _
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
    rw [htag i u _ hu', value_labelled hA ha g p hu' ((hpoint i u _ hu').symm.trans he)]
    exact Prod.ext (funext fun j ↦ (hframe i u _ j hu').symm) rfl

/-- Labelled patches with the same domains, points, frames, labels and grids along two simplices of
parameters give the same labelled family: the pushed frames follow the points. -/
theorem labelled_congr_point {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    {B : Patches Q n m} {D' : MovingGrid Q k} (hB : B.IsPlaced D')
    {tag' : Fin B.num → (Fin n → ℝ) × Q → Fin n → Coord n}
    (hb : ∀ i, ContinuousOn (tag' i) (B.dom i))
    (g' : C(Canon.TopologicalSimplex a.len, Q)) (e : Fin A.num ≃ Fin B.num)
    (hlabel : ∀ i, B.label (e i) = A.label i)
    (hdom : ∀ i u s, (u, g' s) ∈ B.dom (e i) ↔ (u, g s) ∈ A.dom i) (hI : D.grid g = D'.grid g')
    (hpoint : ∀ i u s, (u, g s) ∈ A.dom i → B.point (e i) (u, g' s) = A.point i (u, g s))
    (hframe : ∀ i u s, (u, g s) ∈ A.dom i → B.frame (e i) (u, g' s) = A.frame i (u, g s))
    (htag : ∀ i u s, (u, g s) ∈ A.dom i → tag' (e i) (u, g' s) = tag i (u, g s)) :
    labelled hA ha g = labelled hB hb g' :=
  labelled_congr hA ha g hB hb g' e hlabel hdom hI hpoint (fun i u s j hu ↦ by
    rw [hframe i u s hu]
    exact Patches.deriv_congr hu (hA.isOpen i) (hA.smooth i) (hB.smooth _) ((hdom i u s).2 hu)
      (fun x hx ↦ hpoint i x s hx) _) htag

/-- The labelled family of patches is natural in the simplex of parameters. -/
theorem labelled_comp_map (f : b ⟶ a) :
    labelled hA ha (g.comp (Canon.TopologicalSimplex.map f)) =
      (labelled hA ha g).reindex some (fun _ ↦ OrderHom.id) f := by
  refine (eq_labelled hA ha _ rfl (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_).symm
  · refine Iff.trans ?_ (A.mem_piece_iff _ _ p).symm
    constructor
    · rintro ⟨-, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := (A.mem_piece_iff g (fun i ↦ A.label i = β') _).1 hp
      exact ⟨i, u, hi.trans (Option.some_injective _ hβ), hu, he⟩
    · rintro ⟨i, u, hi, hu, he⟩
      refine ⟨?_, β, rfl,
        (A.mem_piece_iff g (fun i ↦ A.label i = β) _).2 ⟨i, u, hi, hu, he⟩⟩
      change timeParam p ∈ (D.grid (g.comp (Canon.TopologicalSimplex.map f))).box
      have ht : timeParam p =
          (A.time i (u, g (Canon.TopologicalSimplex.map f p.2)), p.2) := by
        rw [timeParam, ← he]; rfl
      rw [ht]
      exact (D.mem_box_grid _).2 (hA.mem_span hu)
  · exact value_labelled hA ha g
      ((hA.family g).isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f |>.toBase p) hu he

end Labelled

section Patch

variable {P : Type*} [TopologicalSpace P] [T2Space P] {m : ℕ} {k : Fin n → ℕ}
  {A : Patches P n m} {D : MovingGrid P k} (hA : A.IsPlaced D)
  {tag : Fin A.num → (Fin n → ℝ) × P → Fin n → Coord n} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- A single placed patch parametrises all of its family. -/
theorem isPatchOf_labelled (i : Fin A.num) (hone : ∀ j, j = i) :
    IsPatchOf (labelled hA ha g).family.total univ {q | (q.1, g q.2) ∈ A.dom i}
      (fun q ↦ A.param i (q.1, g q.2)) := by
  refine
    { isOpen := (hA.isOpen i).preimage
        (f := fun q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len ↦ (q.1, g q.2)) (by fun_prop)
      smooth := ((hA.smooth i).pullback g.continuous).mono fun _ hq ↦ hq
      injOn := fun q hq q' hq' e ↦ ?_
      injective_fibreDeriv := fun q hq ↦ hA.injective_deriv (q := (q.1, g q.2)) hq
      image_eq := Set.ext fun p ↦ ?_ }
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨q₁', q₂'⟩ := q'
    obtain rfl : q₂ = q₂' := e₂
    exact Prod.ext (hA.inj hq hq' e₁).2 rfl
  · rw [univ_inter]
    refine Iff.trans ?_ (hA.mem_total_family_iff g p).symm
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨i, q.1, ?_, ?_⟩ <;> simp only [inclPoint_eq]
      · exact hq
      · rfl
    · rintro ⟨j, u, hu, he⟩
      obtain rfl := hone j
      refine ⟨(u, p.2), hu, ?_⟩
      simp only [inclPoint_eq]
      exact Prod.ext he rfl

end Patch

end CobordismGeneral.Sites
