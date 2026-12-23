/-
Colimits over covering families of finitary open subsets of a manifold.
-/
import Canon.HomologyTheories.Proofs.Descent.OpensDiagram
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.OpenCoverColimit

/-!
# Colimits over covering families of open subsets of a manifold

Let the values of a map `G` on manifolds have descent along disks at `M`.  For a diagram of
finitary open subsets of `M` with a member around each finite set of points, whose indices above
each disk are weakly contractible, the value at `M` is the colimit over the diagram.

## Main results

* `HomologyTheories.HasDiskDescent.isColimitCylinder_cover`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits TopologicalSpace
open FactorizationHomology InfinityCat

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {M : Mfld.{u} n} {Y : SSet.{u + 1}}
  {G : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) ⟶ Y}

/-- **Descent along a diagram of open subsets.**  The value at the manifold, or at one of its
finitary open subsets, is the colimit over a diagram of finitary open subsets below it which has
a member around each finite set of points and whose indices above each disk are weakly
contractible. -/
theorem HasDiskDescent.isColimitCylinder_cover [SSet.Quasicategory Y] (h : HasDiskDescent G M)
    {T : Type (u + 1)} [Category.{u + 1} T] (W : T → FinitaryOpens M)
    (hW : ∀ {t t'}, (t ⟶ t') → (W t).1 ≤ (W t').1) (a : OpensOver M)
    (hle : ∀ t, (W t).1 ≤ opensCarrier a)
    (hcover : ∀ S : Set M, S.Finite → S ⊆ (opensCarrier a : Set M) →
      ∃ t, S ⊆ ((W t).1 : Set M))
    (hcontr : ∀ V : FinitaryOpens M, IsDiskOpen V.1 → (∃ t, V.1 ≤ (W t).1) →
      Canon.IsWeakEquivalence (terminal.from
        (CategoryTheory.nerve (ObjectProperty.FullSubcategory fun t : T ↦ V.1 ≤ (W t).1)))) :
    SSet.IsColimitCylinder
      (SSet.coneChain (T := T)
        { obj := fun t ↦ (W t).toOver
          map := fun e ↦ homOfLE (toOver_le (hW e)) }
        a (fun t ↦ toOver_le (hle t)) ≫ opensValues G M)
      ((opensValues G M).app _ (SSet.elementVertex a)) := by
  let f : T ⥤ OpensOver M :=
    { obj := fun t ↦ (W t).toOver
      map := fun e ↦ homOfLE (toOver_le (hW e)) }
  let 𝒰 : Set (Opens M) := Set.range fun t ↦ (W t).1
  have hR : ∀ U ∈ 𝒰, U ≤ opensCarrier a := by
    rintro _ ⟨t, rfl⟩
    exact hle t
  refine (SSet.isColimitCylinder_coneChain_iff (f := f) (B := diskOpensIn 𝒰)
    (fun t ↦ toOver_le (hle t)) (diskOpensIn_le hR) (opensValues G M) (fun t ↦ ?_) ?_).2
    (h a 𝒰 hR fun S hS hmem ↦ ?_)
  · have e : {b | b ∈ diskOpensIn 𝒰 ∧ b ≤ f.obj t} = diskOpensIn {(W t).1} := by
      ext b
      constructor
      · rintro ⟨⟨V, rfl, hV, -⟩, hle⟩
        exact ⟨V, rfl, hV, _, rfl, opensCarrier_mono hle⟩
      · rintro ⟨V, rfl, hV, U, hU, hVU⟩
        rw [Set.mem_singleton_iff.1 hU] at hVU
        exact ⟨⟨V, rfl, hV, _, ⟨t, rfl⟩, hVU⟩, toOver_le hVU⟩
    have h' := h (f.obj t) {(W t).1} (fun U hU ↦ (Set.mem_singleton_iff.1 hU).le)
      fun S _ hmem ↦ ⟨(W t).1, rfl, hmem⟩
    revert h'
    generalize_proofs p₁ p₂
    revert p₁ p₂
    rw [e]
    exact fun _ _ h ↦ h
  · rintro b ⟨V, rfl, hV, U, ⟨t, rfl⟩, hVU⟩
    have e : (fun t' : T ↦ V.toOver ≤ f.obj t') = fun t' ↦ V.1 ≤ (W t').1 :=
      funext fun t' ↦ propext ⟨fun hb ↦ opensCarrier_mono hb, fun hb ↦ toOver_le hb⟩
    rw [e]
    exact hcontr V hV ⟨t, hVU⟩
  · obtain ⟨t, ht⟩ := hcover S hS hmem
    exact ⟨_, ⟨t, rfl⟩, ht⟩

end HomologyTheories

end
