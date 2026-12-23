import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Colimit
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration

/-!
# The slim slice is a left fibration

A map from a finite simplicial set `L` to the alternative slice under a diagram in a quasicategory,
given in the slim slice on a part `A` of `L`, has the same apex map as a map from `L` to the slim
slice that is the given one on `A`: the cells of `L` outside `A` move to the slim slice one after
the other.  As the apex map of the alternative slice is a left fibration, so is that of the slim
slice.

## Main results

* `ComparisonTheorems.ColimitSlice.exists_slim_extension`: extension to the slim slice.
* `ComparisonTheorems.ColimitSlice.leftFibrations_collapseMap_forget`: the left fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.slimSlice InfinityCat.CylinderHomotopy

namespace ComparisonTheorems.ColimitSlice

variable {K Y L : SSet.{u}} {p : K ⟶ Y}

/-- A finite simplicial set has finitely many subcomplexes. -/
theorem finite_subcomplex [SSet.Finite L] : Finite L.Subcomplex := by
  refine Finite.of_injective (fun C : L.Subcomplex ↦ {x : L.N | x.simplex ∈ C.obj _}) fun C D h ↦ ?_
  have key : ∀ {C D : L.Subcomplex},
      {x : L.N | x.simplex ∈ C.obj _} = {x : L.N | x.simplex ∈ D.obj _} → C ≤ D := fun h ↦ by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    exact fun m y hy ↦ (Set.ext_iff.1 h (N.mk y.1 y.2)).1 hy
  exact le_antisymm (key h) (key h.symm)

/-- A subcomplex other than the whole simplicial set lacks a nondegenerate simplex with boundary in
it. -/
theorem exists_cell {C : L.Subcomplex} (hC : C ≠ ⊤) : ∃ (n : ℕ) (x : L _⦋n⦌),
    x ∈ L.nonDegenerate n ∧ x ∉ C.obj _ ∧
      Subcomplex.range (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) ≤ C := by
  classical
  have h : ∃ n, ∃ x ∈ L.nonDegenerate n, x ∉ C.obj _ := by
    by_contra h
    push Not at h
    exact hC ((Subcomplex.eq_top_iff_contains_nonDegenerate C).2 h)
  obtain ⟨x, hx, hxC⟩ := Nat.find_spec h
  refine ⟨_, x, hx, hxC, (Subcomplex.le_iff_contains_nonDegenerate _ _).2 fun m y hy ↦ ?_⟩
  by_contra hyC
  refine Nat.find_min h ?_ ⟨y.1, y.2, hyC⟩
  let R := Subcomplex.range (∂Δ[Nat.find h].ι ≫ SSet.yonedaEquiv.symm x)
  exact dim_lt_of_nonDegenerate R ⟨⟨y.1, hy⟩, (Subcomplex.mem_nonDegenerate_iff R _).2 y.2⟩ _

/-- A map from a finite simplicial set to the alternative slice that is given in the slim slice on
a part has the apex map of an extension of this part in the slim slice. -/
theorem exists_slim_extension [Quasicategory Y] [SSet.Finite L] (A : L.Subcomplex)
    (s : (A : SSet.{u}) ⟶ slimSlice p) (f : L ⟶ altSlice p)
    (hs : s ≫ collapseMap p = A.ι ≫ f) :
    ∃ t : L ⟶ slimSlice p, A.ι ≫ t = s ∧
      t ≫ collapseMap p ≫ altSlice.forget p = f ≫ altSlice.forget p := by
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq f
  let good (C : L.Subcomplex) : Prop :=
    ∃ (hAC : A ≤ C) (G' : (K ⊗ L) ⊗ Δ[1] ⟶ Y) (h₀' : ι₀ ≫ G' = fst K _ ≫ p)
      (h₁' : ι₁ ≫ G' = snd K _ ≫ v) (t : (C : SSet.{u}) ⟶ slimSlice p),
      Subcomplex.homOfLE hAC ≫ t = s ∧ t ≫ collapseMap p = C.ι ≫ altSlice.lift G' v h₀' h₁'
  have : Finite L.Subcomplex := finite_subcomplex
  obtain ⟨C, ⟨hAC, G', h₀', h₁', t, rfl, ht⟩, hmax⟩ :=
    Set.Finite.exists_maximal (Set.toFinite {C | good C}) ⟨A, le_rfl, G, h₀, h₁, s, rfl, hs⟩
  have hC : C = ⊤ := by
    by_contra hC
    obtain ⟨n, x, hx, hxC, hβ⟩ := exists_cell hC
    obtain ⟨G'', h₀'', h₁'', t', -, rfl, ht'⟩ := exists_slim_step C hx hxC hβ G' v h₀' h₁' t ht
    exact hxC (hmax (y := C ⊔ Subcomplex.ofSimplex x)
      ⟨hAC.trans le_sup_left, G'', h₀'', h₁'', t', rfl, ht'⟩ le_sup_left _
      (Or.inr (Subcomplex.mem_ofSimplex_obj x)))
  subst hC
  refine ⟨(Subcomplex.topIso L).inv ≫ t, rfl, ?_⟩
  rw [Category.assoc, reassoc_of% ht, altSlice.lift_forget', altSlice.lift_forget']
  rfl

/-- **The apex map of the slim slice under a diagram in a quasicategory is a left fibration.** -/
theorem leftFibrations_collapseMap_forget [Quasicategory Y] (p : K ⟶ Y) :
    leftFibrations (collapseMap p ≫ altSlice.forget p) := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {s v} sq ↦ ?_⟩
  have := altSlice.leftFibrations_forget p _ ⟨i, hi⟩
  have sq' : CommSq (s ≫ collapseMap p) Λ[_ + 1, i].ι (altSlice.forget p) v := ⟨by
    rw [Category.assoc, sq.w]⟩
  obtain ⟨t, ht, ht'⟩ := exists_slim_extension _ s sq'.lift sq'.fac_left.symm
  exact ⟨⟨⟨t, ht, ht'.trans sq'.fac_right⟩⟩⟩

end ComparisonTheorems.ColimitSlice
