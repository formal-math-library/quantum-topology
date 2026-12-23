/-
The curves that records put together have in common.
-/
import Canon.Lemmas.BarNatan.Assembly.Assoc
import Canon.Lemmas.BarNatan.Assembly.Radial
import Canon.Lemmas.BarNatan.Assembly.Renaming

/-!
# Common parts of curves of records put together

When the records in the holes of a diagram are replaced by other records, a curve of the record put
together before and a curve of the one put together after have a part in common if this is a curve
of the diagram, or a common part of curves in a hole.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.Assembly.Share`: two curves have a part in common.
* `BarNatan.OrientedPlanarArcCode.Assembly.share_assoc`: putting together in two stages.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s}

namespace Assembly

variable {V V' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
  (A : D.Assembly V U) (A' : D.Assembly V' U')

/-- Two curves of records put together have a part in common: a curve of `D`, or curves in a hole
that have a part in common, as `K` tells. -/
def Share (K : ∀ i, (V i).Strand → (V' i).Strand → Prop) (u : U.Strand) (v : U'.Strand) : Prop :=
  (∃ c, A.outer c = u ∧ A'.outer c = v) ∨
    ∃ i c c', K i c c' ∧ A.inner ⟨i, c⟩ = u ∧ A'.inner ⟨i, c'⟩ = v

/-- The common parts after a relabelling of the records in the holes. -/
theorem share_renaming (R : ∀ i, (V i).Renaming (V' i)) {S : U.Renaming U'}
    (ho : ∀ c, S.strand (A.outer c) = A'.outer c)
    (hi : ∀ i c, S.strand (A.inner ⟨i, c⟩) = A'.inner ⟨i, (R i).strand c⟩) (u : U.Strand)
    (v : U'.Strand) : A.Share A' (fun i c c' => (R i).strand c = c') u v ↔ S.strand u = v := by
  refine ⟨?_, ?_⟩
  · rintro (⟨c, rfl, rfl⟩ | ⟨i, c, c', rfl, rfl, rfl⟩)
    · exact ho c
    · exact hi i c
  · rintro rfl
    rcases A.isGlued.cover u with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
    · exact Or.inl ⟨c, rfl, (ho c).symm⟩
    · exact Or.inr ⟨i, c, _, rfl, rfl, (hi i c).symm⟩

variable {A A'}

/-- Putting the first records together once more changes no common part. -/
theorem exists_share_and_share {U₁ : OrientedTangleDiagram s} (A₁ : D.Assembly V U₁)
    (K : ∀ i, (V i).Strand → (V' i).Strand → Prop) (u : U.Strand) (v : U'.Strand) :
    (∃ b, A.Share A₁ (fun _ => Eq) u b ∧ A₁.Share A' K b v) ↔ A.Share A' K u v := by
  obtain ⟨S, -, -, ho, hi⟩ := A.exists_renaming A₁ fun i => OrientedTangleDiagram.Renaming.refl _
  have h : ∀ b, A.Share A₁ (fun _ => Eq) u b ↔ S.strand u = b := A.share_renaming A₁ _ ho hi u
  simp only [h, exists_eq_left']
  refine or_congr (exists_congr fun c => ?_) (exists_congr fun i => exists_congr fun c =>
    exists_congr fun c' => ?_)
  · rw [← ho, S.bijective.injective.eq_iff]
  · rw [← S.bijective.injective.eq_iff, hi]
    rfl

/-- Putting the second records together once more changes no common part. -/
theorem exists_share_and_share' {U₁ : OrientedTangleDiagram s} (A₁ : D.Assembly V' U₁)
    (K : ∀ i, (V i).Strand → (V' i).Strand → Prop) (u : U.Strand) (v : U'.Strand) :
    (∃ b, A.Share A₁ K u b ∧ A₁.Share A' (fun _ => Eq) b v) ↔ A.Share A' K u v := by
  obtain ⟨S, -, -, ho, hi⟩ := A₁.exists_renaming A' fun i => OrientedTangleDiagram.Renaming.refl _
  have h : ∀ b, A₁.Share A' (fun _ => Eq) b v ↔ S.strand b = v :=
    fun b => A₁.share_renaming A' _ ho hi b v
  simp only [h]
  constructor
  · rintro ⟨b, ⟨c, rfl, rfl⟩ | ⟨i, c, c', hk, rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨c, rfl, (ho c).symm⟩
    · exact Or.inr ⟨i, c, c', hk, rfl, (hi i c').symm⟩
  · rintro (⟨c, rfl, rfl⟩ | ⟨i, c, c', hk, rfl, rfl⟩)
    · exact ⟨_, Or.inl ⟨c, rfl, rfl⟩, ho c⟩
    · exact ⟨_, Or.inr ⟨i, c, c', hk, rfl, rfl⟩, hi i c'⟩

variable (A A')

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {P P' : ∀ x : Σ i, κ i, OrientedTangleDiagram (ts x.1 x.2)}
  (B : ∀ i, (E i).Assembly (fun j => P ⟨i, j⟩) (V i))
  (B' : ∀ i, (E i).Assembly (fun j => P' ⟨i, j⟩) (V' i))
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι')

/-- **Common parts of curves of records put together in two stages.** -/
theorem share_assoc (K : ∀ x, (P x).Strand → (P' x).Strand → Prop) :
    A.Share A' (fun i => (B i).Share (B' i) fun j => K ⟨i, j⟩) =
      (A.assoc B τ).Share (A'.assoc B' τ) fun c => K (τ.symm c) := by
  funext u v
  refine propext ⟨?_, ?_⟩
  · rintro (⟨c, rfl, rfl⟩ | ⟨i, c, c', ⟨e, rfl, rfl⟩ | ⟨j, x, x', h, rfl, rfl⟩, rfl, rfl⟩)
    · exact Or.inl ⟨_, A.assoc_outer_outer B τ c, A'.assoc_outer_outer B' τ c⟩
    · exact Or.inl ⟨_, A.assoc_outer_inner B τ i e, A'.assoc_outer_inner B' τ i e⟩
    · have key : ∀ (y : Σ i, κ i) (x : (P y).Strand) (x' : (P' y).Strand), K y x x' →
          ∃ c x₁ x₁', K (τ.symm c) x₁ x₁' ∧
            (A.assoc B τ).inner ⟨c, x₁⟩ = A.inner ⟨y.1, (B y.1).inner ⟨y.2, x⟩⟩ ∧
            (A'.assoc B' τ).inner ⟨c, x₁'⟩ = A'.inner ⟨y.1, (B' y.1).inner ⟨y.2, x'⟩⟩ := by
        intro y
        obtain ⟨c, rfl⟩ := τ.symm.surjective y
        exact fun x x' h => ⟨c, x, x', h, rfl, rfl⟩
      exact Or.inr (key ⟨i, j⟩ x x' h)
  · rintro (⟨c, rfl, rfl⟩ | ⟨c, x, x', h, rfl, rfl⟩)
    · rcases (substCodeJoint D E τ).isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
      · exact Or.inl ⟨c, (A.assoc_outer_outer B τ c).symm, (A'.assoc_outer_outer B' τ c).symm⟩
      · exact Or.inr ⟨i, _, _, Or.inl ⟨c, rfl, rfl⟩, (A.assoc_outer_inner B τ i c).symm,
          (A'.assoc_outer_inner B' τ i c).symm⟩
    · exact Or.inr ⟨_, _, _, Or.inr ⟨_, x, x', h, rfl, rfl⟩, rfl, rfl⟩

end Assembly

/-- The curves of a record in the hole of a radial diagram. -/
theorem share_radialAssembly {s : List Bool} (R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
    (hR : R.toArcDiagram = radial s.length) (T : OrientedTangleDiagram s) :
    (R.radialAssembly hR T).Share (R.radialAssembly hR T) (fun _ => Eq) = Eq := by
  funext u v
  refine propext ⟨?_, fun h => Or.inr ⟨0, u, v, h, rfl, rfl⟩⟩
  rintro (⟨c, rfl, rfl⟩ | ⟨i, c, c', rfl, rfl, rfl⟩) <;> rfl

end OrientedPlanarArcCode

end BarNatan
