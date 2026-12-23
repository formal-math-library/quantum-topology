/-
The discs on a circle as disoriented cobordisms.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue

/-!
# The discs on a circle

A disc with `d` dots over a circle, from nothing, has degree `1 - 2 * d`, and for `d` at most one
it is no combination of cobordisms of another degree over a ring mapping to the field with two
elements, as it closes to a sphere with one dot.

## Main results

* `ClarkMorrisonWalker.Discs.cupClass_mem`, `cupClass_notMem`, `value_sphere`.
-/

namespace ClarkMorrisonWalker.Discs

open CategoryTheory Sum

/-- One circle. -/
abbrev circle : DisorientedSmoothing := DisorientedSmoothing.ofCircles Unit

/-- A disc over one circle, from nothing, with dots. -/
noncomputable def cup (d : ℕ) : DisorientedSurface DisorientedSmoothing.empty circle where
  Seam := PEmpty
  Region := Unit
  seamOf := fun m => (m.elim (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim PEmpty.elim PEmpty.elim))
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 1
  dots _ := d
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    have : IsEmpty (EndMark DisorientedSmoothing.empty circle) :=
      inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty,
      Nat.card_eq_one_iff_exists.2 ⟨⟨inr (inl ()), rfl⟩, ?_⟩]
    · norm_num
    · rintro ⟨c | c | ⟨z, -⟩, h⟩
      exacts [c.elim, rfl, z.elim]

/-- A disc under one circle, to nothing, with dots. -/
noncomputable def cap (d : ℕ) : DisorientedSurface circle DisorientedSmoothing.empty :=
  LocalPicture.disc.withDots fun _ => d

/-- Degrees add when cobordisms are glued. -/
theorem degree_comp {S T U : DisorientedSmoothing} (f : DisorientedCobordism S T)
    (g : DisorientedCobordism T U) : (f.comp g).degree = f.degree + g.degree := by
  induction f using Quotient.ind with | _ Y => ?_
  induction g using Quotient.ind with | _ Z => ?_
  have h : ∑ᶠ r, ((Y.comp Z).dots r : ℤ) =
      ∑ᶠ r, (Y.dots r : ℤ) + ∑ᶠ r, (Z.dots r : ℤ) := by
    classical
    have := Fintype.ofFinite Y.Region
    have := Fintype.ofFinite Z.Region
    have := Fintype.ofFinite (Y.comp Z).Region
    have h := DisorientedSurface.finsum_fiberSum (Sum.elim Y.dots Z.dots)
      (Quot.mk (Y.RegionJoined Z))
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h ⊢
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, ← h]
    exact congrArg _ (finsum_eq_sum_of_fintype ((Y.comp Z).dots)).symm
  show (Y.comp Z).degree = Y.degree + Z.degree
  simp only [DisorientedSurface.degree, DisorientedSurface.eulerChar_comp, h]
  ring

/-- The disc over a circle has degree one less twice its dots. -/
theorem degree_cup (d : ℕ) : (DisorientedCobordism.mk (cup d)).degree = 1 - 2 * (d : ℤ) := by
  show (cup d).eulerChar - 2 * _ = _
  rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
  show ∑ᶠ _r : Unit, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) -
    2 * ∑ᶠ _r : Unit, (d : ℤ) = _
  simp [finsum_eq_sum_of_fintype]

/-- The disc under a circle has degree one less twice its dots. -/
theorem degree_cap (d : ℕ) : (DisorientedCobordism.mk (cap d)).degree = 1 - 2 * (d : ℤ) := by
  show (cap d).eulerChar - 2 * _ = _
  rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
  show ∑ᶠ _r : Unit, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) -
    2 * ∑ᶠ _r : Unit, (d : ℤ) = _
  simp [finsum_eq_sum_of_fintype]

/-- Two discs with one dot between them close to a surface of value one. -/
theorem value_sphere {d e : ℕ} (h : d + e = 1) : ClosedValue.cobordismValue
    ((DisorientedCobordism.mk (cup d)).comp (DisorientedCobordism.mk (cap e))) = 1 := by
  let Y := (cup d).comp (cap e)
  have hz : ∀ p : Y.Component, p = Y.compOf (Quot.mk _ (inl ())) := fun p =>
    Quot.inductionOn p fun r => Quot.inductionOn r fun x => by
      rcases x with x | x
      · rfl
      · exact congrArg Y.compOf (Quot.sound (.inl ⟨(), rfl, rfl⟩)).symm
  have hcard : Nat.card Y.Component = 1 := Nat.card_eq_one_iff_exists.2 ⟨_, hz⟩
  refine if_pos ⟨?_, fun c => ?_⟩
  · show Y.eulerChar = 2 * (Nat.card Y.Component : ℤ)
    rw [hcard, DisorientedSurface.eulerChar_comp, DisorientedSurface.eulerChar, DisorientedSurface.eulerChar,
      DisorientedSurface.natCard_entry, DisorientedSurface.natCard_entry]
    show ∑ᶠ _r : Unit, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) +
      (∑ᶠ _r : Unit, (1 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ)) = _
    simp [finsum_eq_sum_of_fintype]
  · show Y.dotsOn c = 1
    have hall : ∀ r, Y.compOf r = c := fun r => (hz _).trans (hz c).symm
    have : Y.dotsOn c = ∑ᶠ r, Y.dots r := by
      simp only [DisorientedSurface.dotsOn, fiberSum, hall, if_true]
    rw [this]
    refine (DisorientedSurface.finsum_fiberSum (Sum.elim (fun _ : Unit => d) fun _ : Unit => e)
      (Quot.mk ((cup d).RegionJoined (cap e)))).trans ?_
    simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, h]

section

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The class of a disc over a circle. -/
noncomputable def cupClass (d : ℕ) :
    (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of circle :=
  DisCob.ofSurface (cup d)

/-- The class of a disc lies in its degree. -/
theorem cupClass_mem (d : ℕ) : (cupClass d : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of circle) ∈ DisCob.ofDegree R ω (1 - 2 * d) DisorientedSmoothing.empty circle :=
  Submodule.subset_span ⟨_, degree_cup d, rfl⟩

variable [Algebra R (ZMod 2)]

/-- A disc with at most one dot is no combination of cobordisms of another degree. -/
theorem cupClass_notMem {d : ℕ} (hd : d ≤ 1) {n : ℤ} (hn : n ≠ 1 - 2 * (d : ℤ)) :
    (cupClass d : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of circle) ∉
      DisCob.ofDegree R ω n DisorientedSmoothing.empty circle := fun h => by
  obtain ⟨e, he⟩ : ∃ e, d + e = 1 := ⟨1 - d, by omega⟩
  refine DisCob.ofCobordism_notMem_ofDegree ω (n := n + (1 - 2 * (e : ℤ))) (by omega) _
    (value_sphere he) ?_
  rw [← DisCob.ofCobordism_comp]
  suffices key : ∀ x ∈ DisCob.ofDegree R ω n DisorientedSmoothing.empty circle,
      x ≫ DisCob.ofSurface (cap e) ∈ DisCob.ofDegree R ω (n + (1 - 2 * (e : ℤ)))
        DisorientedSmoothing.empty DisorientedSmoothing.empty from key _ h
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Preadditive.add_comp]; exact add_mem hx hy
  | smul c x _ hx => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Submodule.subset_span ⟨_, (degree_comp f _).trans (by rw [hf, degree_cap]),
      DisCob.ofCobordism_comp f _⟩

end

end ClarkMorrisonWalker.Discs
