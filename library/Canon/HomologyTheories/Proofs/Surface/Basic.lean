/-
Surfaces built from disks by disjoint unions and collar-gluings.
-/
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Line.Disks
import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Lemmas.FactorizationHomology.OrthantModels

/-!
# Surfaces built from disks

A class of finitary surfaces is closed under gluings when it contains the finite disjoint unions
of planes (the disks), the finite disjoint unions of its members, and every glued surface whose
two pieces and collar it contains.  A space is built from disks when every finitary surface
homeomorphic to it lies in every such class.

## Main definitions

* `HomologyTheories.HasDiskGluing`
* `HomologyTheories.IsGluingClosed`
* `HomologyTheories.IsBuiltFromDisks`

## Main results

* `HomologyTheories.IsBuiltFromDisks.of_gluing`
* `HomologyTheories.IsBuiltFromDisks.of_hasDiskGluing`
* `HomologyTheories.IsBuiltFromDisks.of_isClopen_cover`
-/

universe u v w

open Set Topology FactorizationHomology

namespace HomologyTheories

/-- A space has a disk gluing when it has a collar-gluing whose two pieces are finite disjoint
unions of planes and whose level set over `0` is a finite disjoint union of lines. -/
def HasDiskGluing (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : C(X, ℝ), IsCollarGluing 2 f ∧
    (∃ m, Nonempty (f ⁻¹' Ico (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2))) ∧
    (∃ m, Nonempty (f ⁻¹' Ioc (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2))) ∧
    (∃ m, Nonempty (f ⁻¹' {(0 : ℝ)} ≃ₜ Fin m × ℝ))

/-- A class of finitary surfaces is closed under gluings when it contains the finite disjoint
unions of planes, the finite disjoint unions of its members, and every glued surface whose two
finitary pieces and finitary collar it contains. -/
structure IsGluingClosed (P : Mfld.{u} 2 → Prop) : Prop where
  /-- The finite disjoint unions of planes belong to the class. -/
  disk : ∀ (D : Mfld.{u} 2) (m : ℕ),
    ((D : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)) → P D
  /-- The class is closed under finite disjoint unions and homeomorphisms. -/
  sigma : ∀ {k : ℕ} (X : Fin k → Mfld.{u} 2) (M : Mfld.{u} 2),
    ((Σ i, (X i : Type u)) ≃ₜ (M : Type u)) → (∀ i, P (X i)) → P M
  /-- The class is closed under collar-gluings with finitary pieces and collar. -/
  gluing : ∀ (M : Mfld.{u} 2) (f : C(M, ℝ)), IsCollarGluing 2 f →
    ∀ (hl : IsFinitaryManifold 2 (f ⁻¹' Ico (-1 : ℝ) 1))
      (hr : IsFinitaryManifold 2 (f ⁻¹' Ioc (-1 : ℝ) 1))
      (hc : IsFinitaryManifold 2 ((f ⁻¹' {(0 : ℝ)}) × ℝ)),
      P ⟨TopCat.of (f ⁻¹' Ico (-1 : ℝ) 1), hl⟩ → P ⟨TopCat.of (f ⁻¹' Ioc (-1 : ℝ) 1), hr⟩ →
        P ⟨TopCat.of ((f ⁻¹' {(0 : ℝ)}) × ℝ), hc⟩ → P M

/-- A space is built from disks when every finitary surface homeomorphic to it belongs to every
class of finitary surfaces that is closed under gluings. -/
def IsBuiltFromDisks (X : Type v) [TopologicalSpace X] : Prop :=
  ∀ P, IsGluingClosed.{u} P → ∀ M : Mfld.{u} 2, Nonempty ((M : Type u) ≃ₜ X) → P M

/-- The composite of a collar-gluing with a homeomorphism is a collar-gluing. -/
theorem isCollarGluing_comp_homeomorph {n : ℕ} {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, ℝ)} (hf : IsCollarGluing n f) (e : Y ≃ₜ X) :
    IsCollarGluing n (f.comp (e : C(Y, X))) := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  let σ : ∀ S : Set ℝ, (f.comp (e : C(Y, X))) ⁻¹' S ≃ₜ f ⁻¹' S := fun S => e.sets rfl
  exact isCollarGluing_of_homeomorph _ (hf.1.of_homeomorph e.symm) (fun x => hf.2.1 _)
    (hf.2.2.1.of_homeomorph (σ {0}).symm).2.2
    (((σ _).trans φ).trans ((Homeomorph.prodComm _ _).trans
      ((Homeomorph.refl _).prodCongr (σ {0}).symm)))
    fun x => hφ (σ _ x)

/-- The product of a finite disjoint union of lines with the line is a finite disjoint union of
planes. -/
theorem exists_homeomorph_fin_prod_plane_of_lines {Y : Type v} [TopologicalSpace Y]
    (h : ∃ m, Nonempty (Y ≃ₜ Fin m × ℝ)) :
    ∃ m, Nonempty (Y × ℝ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨m, ⟨d⟩⟩ := h
  exact ⟨m, ⟨(d.prodCongr (Homeomorph.refl ℝ)).trans ((Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.refl _).prodCongr euclideanTwoHomeo.symm))⟩⟩

/-- Having a disk gluing is invariant under homeomorphisms. -/
theorem HasDiskGluing.congr {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : HasDiskGluing X) : HasDiskGluing Y := by
  obtain ⟨f, hf, hl, hr, h0⟩ := h
  let σ : ∀ S : Set ℝ, (f.comp (e.symm : C(Y, X))) ⁻¹' S ≃ₜ f ⁻¹' S := fun S => e.symm.sets rfl
  exact ⟨_, isCollarGluing_comp_homeomorph hf e.symm, hl.imp fun m ⟨d⟩ => ⟨(σ _).trans d⟩,
    hr.imp fun m ⟨d⟩ => ⟨(σ _).trans d⟩, h0.imp fun m ⟨d⟩ => ⟨(σ _).trans d⟩⟩

namespace IsBuiltFromDisks

variable {X : Type v} [TopologicalSpace X]

/-- Being built from disks is invariant under homeomorphisms. -/
theorem congr {Y : Type w} [TopologicalSpace Y] (e : X ≃ₜ Y) (h : IsBuiltFromDisks.{u} X) :
    IsBuiltFromDisks.{u} Y :=
  fun P hP M ⟨d⟩ => h P hP M ⟨d.trans e.symm⟩

/-- A finite disjoint union of planes is built from disks. -/
theorem of_disk {m : ℕ} (e : X ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)) :
    IsBuiltFromDisks.{u} X :=
  fun _ hP M ⟨d⟩ => hP.disk M m (d.trans e)

/-- A space with a collar-gluing whose pieces and collar are finitary and built from disks is
built from disks. -/
theorem of_gluing {f : C(X, ℝ)} (hf : IsCollarGluing 2 f)
    (hl : IsFinitaryManifold 2 (f ⁻¹' Ico (-1 : ℝ) 1))
    (hr : IsFinitaryManifold 2 (f ⁻¹' Ioc (-1 : ℝ) 1))
    (hc : IsFinitaryManifold 2 ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (Hl : IsBuiltFromDisks.{u} (f ⁻¹' Ico (-1 : ℝ) 1))
    (Hr : IsBuiltFromDisks.{u} (f ⁻¹' Ioc (-1 : ℝ) 1))
    (Hc : IsBuiltFromDisks.{u} ((f ⁻¹' {(0 : ℝ)}) × ℝ)) : IsBuiltFromDisks.{u} X := by
  intro P hP M hM
  obtain ⟨e⟩ := hM
  let g : C(M, ℝ) := f.comp (e : C(M, X))
  let σ : ∀ S : Set ℝ, g ⁻¹' S ≃ₜ f ⁻¹' S := fun S => e.sets rfl
  let τ := (σ {0}).prodCongr (Homeomorph.refl ℝ)
  exact hP.gluing M g (isCollarGluing_comp_homeomorph hf e) (hl.of_homeomorph (σ _).symm)
    (hr.of_homeomorph (σ _).symm) (hc.of_homeomorph τ.symm) (Hl P hP _ ⟨σ _⟩) (Hr P hP _ ⟨σ _⟩)
    (Hc P hP _ ⟨τ⟩)

/-- A space with a disk gluing is built from disks. -/
theorem of_hasDiskGluing (h : HasDiskGluing X) : IsBuiltFromDisks.{u} X := by
  obtain ⟨f, hf, ⟨m₁, ⟨d₁⟩⟩, ⟨m₂, ⟨d₂⟩⟩, h0⟩ := h
  obtain ⟨m₀, ⟨d₀⟩⟩ := exists_homeomorph_fin_prod_plane_of_lines h0
  exact of_gluing hf (isFinitaryManifold_of_homeomorph_fin_prod d₁)
    (isFinitaryManifold_of_homeomorph_fin_prod d₂) (isFinitaryManifold_of_homeomorph_fin_prod d₀)
    (of_disk d₁) (of_disk d₂) (of_disk d₀)

/-- A space with a finite cover by pairwise disjoint open and closed subsets that are built from
disks is built from disks. -/
theorem of_isClopen_cover {ι : Type*} [Finite ι] {V : ι → Set X} (hV : ∀ i, IsClopen (V i))
    (hd : Pairwise (Function.onFun Disjoint V)) (hc : ⋃ i, V i = univ)
    (h : ∀ i, IsBuiltFromDisks.{u} (V i)) : IsBuiltFromDisks.{u} X := by
  intro P hP M hM
  obtain ⟨e⟩ := hM
  obtain ⟨k, ⟨r⟩⟩ := Finite.exists_equiv_fin ι
  let W : Fin k → Set M := fun j => e ⁻¹' V (r.symm j)
  have hW : ∀ j, IsClopen (W j) := fun j => (hV _).preimage e.continuous
  have hWd : ∀ i j, i ≠ j → Disjoint (W i) (W j) := fun i j hij =>
    (hd fun h => hij (r.symm.injective h)).preimage e
  let g : (Σ j, W j) → (M : Type u) := fun p => p.2
  have hg : IsHomeomorph g := by
    refine ⟨continuous_sigma fun j => continuous_subtype_val,
      isOpenMap_sigma.2 fun j => (hW j).isOpen.isOpenMap_subtype_val, ?_, fun x => ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ (hxy : x.1 = y.1)
      obtain rfl : i = j :=
        by_contra fun hij => Set.disjoint_left.1 (hWd i j hij) x.2 (hxy ▸ y.2)
      exact congrArg _ (Subtype.ext hxy)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ (e x) : e x ∈ ⋃ i, V i)
      refine ⟨⟨r i, x, ?_⟩, rfl⟩
      simpa [W] using hi
  exact hP.sigma (fun j => ⟨TopCat.of (W j), M.2.of_isClopen (hW j)⟩) M hg.homeomorph
    fun j => h _ P hP _ ⟨e.sets rfl⟩

end IsBuiltFromDisks

end HomologyTheories
