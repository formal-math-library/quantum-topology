/-
The disks in a cover are final in the disks over a manifold.
-/
import Canon.HomologyTheories.Proofs.Descent.OrderSlice
import Canon.HomologyTheories.Proofs.Descent.UnderlyingNerve
import Canon.HomologyTheories.Proofs.Sifted.DiscCover
import Canon.HomologyTheories.Proofs.Sifted.ManifoldCover

/-!
# The disks in a cover are final in the disks over a manifold

Let `a` be a finitary open subset of a finitary manifold, or the manifold itself, and let a
family of open subsets of `a` contain each finite subset of `a` in a member.  The disks in the
members give a map to the slice over `a` in the coherent nerve of manifolds, and colimit cylinders
on the part of the slice at disks restrict along it to colimit cylinders.

## Main results

* `HomologyTheories.exists_mem_diskOpensIn`
* `HomologyTheories.isColimitCylinder_orderSlim_diskOpensIn`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (point factorPart upPart homSpace)
open SSet.overVertex (fullSlice)
open FactorizationHomology

universe u

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {M : Mfld.{u} n}

/-- The inclusion of the manifold of a smaller element in that of a greater one, as a morphism of
the topological category of manifolds. -/
abbrev opensArrow {a b : OpensOver M} (h : a ≤ b) :
    (MfldCat.ofMfld n).obj (opensMfld a) ⟶ (MfldCat.ofMfld n).obj (opensMfld b) :=
  (MfldCat.ofMfld n).map (opensHom h)

/-- The inclusion of the manifold of an element in the manifold has the open subset as image. -/
theorem range_opensArrow_le_top (a : OpensOver M) :
    range (opensArrow (le_top : a ≤ ⊤)).1 = (opensCarrier a : Set M) :=
  match a with
  | some _ => Subtype.range_val
  | none => Set.range_id

/-- The inclusions compose. -/
theorem opensArrow_comp {a b c : OpensOver M} (h : a ≤ b) (h' : b ≤ c) :
    opensArrow h ≫ opensArrow h' = opensArrow (h.trans h') :=
  congrArg (MfldCat.ofMfld n).map (opensHom_comp h h')

/-- An open subset homeomorphic to a disjoint union of disks, inside a member of a family of
subsets of `a`, gives an element of the disks in the members. -/
theorem exists_mem_diskOpensIn {𝒰 : Set (Opens M)} {V : Opens M} (hV : IsDiskOpen V)
    (hU : ∃ U ∈ 𝒰, V ≤ U) : ∃ b ∈ diskOpensIn 𝒰, opensCarrier b = V := by
  obtain ⟨k, ⟨e⟩⟩ := hV
  let W : FinitaryOpens M := ⟨V, isFinitaryManifold_of_homeomorph_fin_prod e⟩
  exact ⟨W.toOver, ⟨W, rfl, ⟨k, ⟨e⟩⟩, hU⟩, rfl⟩

/-- The manifold of a disk is a disjoint union of disks. -/
theorem isDiskUnion_of_mem_diskOpensIn {𝒰 : Set (Opens M)} {b : OpensOver M}
    (hb : b ∈ diskOpensIn 𝒰) : MfldCat.IsDiskUnion ((MfldCat.ofMfld n).obj (opensMfld b)) := by
  obtain ⟨V, rfl, hV, -⟩ := hb
  exact hV

/-- **The disks in a cover are final.** A colimit cylinder on the disks over `a` restricts to a
colimit cylinder on the disks in the members of a family of open subsets of `a` that contains
each finite subset of `a` in a member. -/
theorem isColimitCylinder_orderSlim_diskOpensIn (a : OpensOver M) (𝒰 : Set (Opens M))
    (hle : ∀ U ∈ 𝒰, U ≤ opensCarrier a)
    (hcov : ∀ S : Set M, S.Finite → S ⊆ (opensCarrier a : Set M) → ∃ U ∈ 𝒰, S ⊆ (U : Set M))
    {Y : SSet.{u + 1}} [SSet.Quasicategory Y]
    {k : SSet.overVertex (objectVertex ((opensCat M).obj a)) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z)
    (h : SSet.IsColimitCylinder ((fullSlice (objectVertex ((opensCat M).obj a))
      MfldCat.IsNerveDiskVertex).ι ▷ Δ[1] ≫ k) z) :
    SSet.IsColimitCylinder
      (orderSlim (opensCat M) a (SSet.partIncl (diskOpensIn 𝒰))
        (fun b ↦ diskOpensIn_le hle b.1 b.2) ▷ Δ[1] ≫ k) z := by
  let B := diskOpensIn 𝒰
  let T : SSet.{u + 1} := CategoryTheory.nerve B
  let N : MfldCat.{u} n := (MfldCat.ofMfld n).obj (opensMfld a)
  have hle' : ∀ b : B, b.1 ≤ a := fun b ↦ diskOpensIn_le hle b.1 b.2
  let g : ∀ b : B, (MfldCat.ofMfld n).obj (opensMfld b.1) ⟶ N := fun b ↦ opensArrow (hle' b)
  let j : N ⟶ (MfldCat.ofMfld n).obj (opensMfld (⊤ : OpensOver M)) := opensArrow le_top
  have hj : range j.1 = (opensCarrier a : Set M) := range_opensArrow_le_top a
  have hjinj : Function.Injective j.1 := j.2.injective
  let W : B → Opens N := fun b ↦ ⟨range (g b).1, (MfldCat.Hom.isOpenEmbedding (g b)).isOpen_range⟩
  have hW : ∀ b, j.1 '' (W b : Set N) = (opensCarrier b.1 : Set M) := fun b ↦ by
    rw [← range_opensArrow_le_top b.1, ← opensArrow_comp (hle' b) le_top]
    exact (range_comp _ _).symm
  have hord : ∀ b b' : B, W b ≤ W b' ↔ b ≤ b' := fun b b' ↦ by
    show (W b : Set N) ⊆ W b' ↔ b.1 ≤ b'.1
    refine (image_subset_image_iff hjinj).symm.trans ?_
    rw [hW b, hW b']
    obtain ⟨b, V, rfl, -⟩ := b
    exact ⟨toOver_le, opensCarrier_mono⟩
  let 𝒱 : Set (Opens N) := {U' | ∃ U ∈ 𝒰, j.1 '' (U' : Set N) ⊆ (U : Set M)}
  have hdisk : ∀ b, ∃ k : ℕ, Nonempty (W b ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) := fun b ↦ by
    obtain ⟨k, ⟨e⟩⟩ := isDiskUnion_of_mem_diskOpensIn b.2
    exact ⟨k, ⟨(g b).2.toHomeomorph.symm.trans e⟩⟩
  have hsub : ∀ b, ∃ U' ∈ 𝒱, W b ≤ U' := fun b ↦ by
    obtain ⟨V, hV, -, U, hU, hVU⟩ := b.2
    refine ⟨W b, ⟨U, hU, (hW b).trans_subset ?_⟩, le_rfl⟩
    rw [hV]
    exact hVU
  have hall : ∀ V : Opens N, (∃ k : ℕ, Nonempty (V ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))) →
      (∃ U' ∈ 𝒱, V ≤ U') → ∃ b, W b = V := by
    rintro V ⟨k, ⟨e⟩⟩ ⟨U', ⟨U, hU, hU'⟩, hVU'⟩
    let V' : Opens M := ⟨j.1 '' (V : Set N), (MfldCat.Hom.isOpenEmbedding j).isOpenMap _ V.2⟩
    obtain ⟨b, hb, hbV⟩ := exists_mem_diskOpensIn (𝒰 := 𝒰) (V := V')
      ⟨k, ⟨(j.2.homeomorphImage _).symm.trans e⟩⟩
      ⟨U, hU, (image_mono hVU').trans hU'⟩
    refine ⟨⟨b, hb⟩, Opens.ext (hjinj.image_injective ?_)⟩
    exact (hW ⟨b, hb⟩).trans (congrArg SetLike.coe hbV)
  have hcov' : ∀ P : Set N, P.Finite → ∃ U' ∈ 𝒱, P ⊆ (U' : Set N) := fun P hP ↦ by
    obtain ⟨U, hU, hPU⟩ := hcov (j.1 '' P) (hP.image _) ((image_subset_range _ _).trans hj.subset)
    exact ⟨⟨j.1 ⁻¹' (U : Set M), U.2.preimage j.1.continuous⟩,
      ⟨U, hU, image_preimage_subset _ _⟩, fun x hx ↦ hPU ⟨x, hx, rfl⟩⟩
  have hinj : ∀ (b : B) (A : MfldCat.Objs.{u} n) (L : SimplexCategoryᵒᵖ), Function.Injective
      fun φ : (SimplicialCategory.sHom A ((opensCat M).obj b.1)).obj L ↦
        CoherentNerve.sComp φ
          (CoherentNerve.constSimplex ((opensCat M).map (homOfLE (hle' b))) L) :=
    fun b ↦ (MfldCat.embeddingArrow (g b)).injective
  refine (isColimitCylinder_orderSlim_iff (opensCat M) a (SSet.partIncl B) hle' hinj
    (fun b z' hz' ↦ (congrArg MfldCat.IsDiskUnion hz').mpr (isDiskUnion_of_mem_diskOpensIn b.2))
    (fun z' ↦ MfldCat.kanComplex_homSpace z' N)
    (fun t z' ↦ MfldCat.kanComplex_upPart z' (g (t.obj 0)))
    (fun z' hz' ↦ ?_) hk).2 h
  obtain ⟨m, ⟨e⟩⟩ := hz'
  have h₁ := isWeakEquivalence_snd_rangeUp_diskUnions (M := N) (W := W) hord
    (exists_chart_of_isFinitaryManifold N.2) e 𝒱 hdisk hsub hall hcov'
  exact MfldCat.isWeakEquivalence_snd_upPart _ (fun t : T _⦋0⦌ ↦ g (t.obj 0)) z' h₁

end HomologyTheories

end
