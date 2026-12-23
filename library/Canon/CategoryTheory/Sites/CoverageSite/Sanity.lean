import Canon.CategoryTheory.Sites.CoverageSite
import Canon.CategoryTheory.Sites.SGA4
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

namespace CategoryTheory.CoverageSite

universe w v u

open Limits TopologicalSpace

section

variable (S : CoverageSite.{v, u})

/-- Axiom (1): the one-element family of an isomorphism is covering. -/
theorem singleton_mem_of_isIso {X Y : S.Carrier} (f : Y ⟶ X) [IsIso f] :
    Presieve.singleton f ∈ S.coverage X :=
  have := S.hasIsos
  Precoverage.mem_coverings_of_isIso f

/-- In particular every object has a covering family: the identity alone. -/
theorem singleton_id_mem (X : S.Carrier) : Presieve.singleton (𝟙 X) ∈ S.coverage X :=
  have := S.hasIsos
  Precoverage.mem_coverings_of_isIso (𝟙 X)

/-- So the assignment without any covering family is not the coverage of a site with an
object. -/
theorem coverage_ne_bot [Nonempty S.Carrier] : S.coverage ≠ ⊥ := by
  intro h
  obtain ⟨X⟩ := ‹Nonempty S.Carrier›
  have h1 := singleton_id_mem S X
  rw [h] at h1
  exact h1

/-- Axiom (2), existence: a member of a covering family has a fibre product with any morphism
into the same object. -/
theorem hasPullback_of_mem {X Y Z : S.Carrier} {R : Presieve X} (hR : R ∈ S.coverage X)
    {f : Y ⟶ X} (hf : R f) (g : Z ⟶ X) : HasPullback f g :=
  have := S.hasPullbacks
  have := S.coverage.hasPullbacks_of_mem g hR
  Presieve.hasPullback g hf

/-- Axiom (2), stability: whatever fibre products `Pᵢ = Z ×_X Yᵢ` are taken, the projections
`Pᵢ ⟶ Z` of a covering family `{fᵢ : Yᵢ ⟶ X}` along `g : Z ⟶ X` form a covering family. -/
theorem ofArrows_mem_of_isPullback {ι : Type w} {X : S.Carrier} {Y : ι → S.Carrier}
    (f : ∀ i, Y i ⟶ X) (hf : Presieve.ofArrows Y f ∈ S.coverage X) {Z : S.Carrier} (g : Z ⟶ X)
    {P : ι → S.Carrier} (p₁ : ∀ i, P i ⟶ Z) (p₂ : ∀ i, P i ⟶ Y i)
    (h : ∀ i, IsPullback (p₁ i) (p₂ i) g (f i)) :
    Presieve.ofArrows P p₁ ∈ S.coverage Z :=
  have := S.isStableUnderBaseChange
  Precoverage.mem_coverings_of_isPullback f hf g p₁ p₂ h

/-- Axiom (3): the composites of a covering family with covering families of its sources form a
covering family. -/
theorem ofArrows_comp_mem {ι : Type w} {X : S.Carrier} {Y : ι → S.Carrier}
    (f : ∀ i, Y i ⟶ X) (hf : Presieve.ofArrows Y f ∈ S.coverage X) {σ : ι → Type w}
    {Z : ∀ i, σ i → S.Carrier} (g : ∀ i j, Z i j ⟶ Y i)
    (hg : ∀ i, Presieve.ofArrows (Z i) (g i) ∈ S.coverage (Y i)) :
    Presieve.ofArrows (fun p : Σ i, σ i => Z p.1 p.2) (fun p => g p.1 p.2 ≫ f p.1) ∈
      S.coverage X :=
  have := S.isStableUnderComposition
  Precoverage.comp_mem_coverings f hf g hg

/-- A covering family composed with an isomorphism onto the target is covering. -/
theorem ofArrows_comp_iso_mem {ι : Type w} {X X' : S.Carrier} {Y : ι → S.Carrier}
    (f : ∀ i, Y i ⟶ X) (hf : Presieve.ofArrows Y f ∈ S.coverage X) (e : X ≅ X') :
    Presieve.ofArrows Y (fun i => f i ≫ e.hom) ∈ S.coverage X' := by
  have h1 : Presieve.ofArrows (fun _ : PUnit.{w + 1} => X) (fun _ => e.hom) ∈ S.coverage X' := by
    rw [Presieve.ofArrows_pUnit]
    exact singleton_mem_of_isIso S e.hom
  have h2 := ofArrows_comp_mem S (fun _ : PUnit.{w + 1} => e.hom) h1 (σ := fun _ => ι)
    (Z := fun _ i => Y i) (fun _ i => f i) (fun _ => hf)
  convert h2 using 1
  refine le_antisymm ?_ ?_
  · rintro W k ⟨i⟩
    exact Presieve.ofArrows.mk (ι := Σ _ : PUnit.{w + 1}, ι) ⟨PUnit.unit, i⟩
  · rintro W k ⟨⟨-, i⟩⟩
    exact Presieve.ofArrows.mk i

/-- The sieves containing a covering family form a Grothendieck topology: the one that the
site generates. All three axioms enter. -/
theorem exists_grothendieckTopology :
    ∃ J : GrothendieckTopology S.Carrier, ∀ (X : S.Carrier) (T : Sieve X),
      T ∈ J X ↔ ∃ R ∈ S.coverage X, R ≤ T :=
  have := S.hasIsos
  have := S.hasPullbacks
  have := S.isStableUnderBaseChange
  have := S.isStableUnderComposition
  ⟨S.coverage.toGrothendieck, fun _ _ =>
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition⟩

/-- When the category has all pullbacks, the coverage of a site is a pretopology of Mathlib. -/
theorem exists_pretopology [HasPullbacks S.Carrier] :
    ∃ K : Pretopology S.Carrier, K.toPrecoverage = S.coverage :=
  have := S.hasIsos
  have := S.isStableUnderBaseChange
  have := S.isStableUnderComposition
  ⟨S.coverage.toPretopology, rfl⟩

/-- The coverage of a site is a pretopology in the sense of the library's other notion of
covering families. -/
theorem isPretopology_coverage : S.coverage.IsPretopology :=
  ⟨S.hasPullbacks, S.isStableUnderBaseChange, S.isStableUnderComposition, by
    have := S.hasIsos
    first
      | exact S.hasIsos
      | (intros; exact Precoverage.mem_coverings_of_isIso _)⟩

end

/-- Every Grothendieck topology on a category with pullbacks gives a site: the covering families
are those generating a covering sieve. -/
def ofGrothendieckTopology {C : Type u} [Category.{v} C] [HasPullbacks C]
    (J : GrothendieckTopology C) : CoverageSite.{v, u} where
  Carrier := C
  coverage := J.toPrecoverage
  hasIsos := inferInstance
  hasPullbacks := inferInstance
  isStableUnderBaseChange := inferInstance
  isStableUnderComposition := inferInstance

/-- The site of a topological space: open sets and inclusions, with the open covers. -/
def opens (X : Type u) [TopologicalSpace X] : CoverageSite.{u, u} :=
  ofGrothendieckTopology (Opens.grothendieckTopology X)

/-- In the site of a space, a family of open subsets of `V` is covering exactly when its union
is `V`. -/
theorem ofArrows_mem_opens_iff (X : Type u) [TopologicalSpace X] {ι : Type w} (V : Opens X)
    (U : ι → Opens X) (h : ∀ i, U i ≤ V) :
    Presieve.ofArrows U (fun i => (h i).hom) ∈ (opens X).coverage V ↔
      ⨆ i, U i = V := by
  change Sieve.generate (Presieve.ofArrows U fun i => (h i).hom) ∈
    Opens.grothendieckTopology X V ↔ _
  constructor
  · intro hc
    refine le_antisymm (iSup_le h) ?_
    intro x hx
    obtain ⟨W, k, ⟨W', a, b, ⟨i⟩, -⟩, hxW⟩ := hc x hx
    exact Opens.mem_iSup.2 ⟨i, a.le hxW⟩
  · intro hV x hx
    rw [← hV] at hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact ⟨U i, (h i).hom, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk i), hi⟩

/-- The empty family covers the empty open set and no other. -/
theorem bot_mem_opens_iff (X : Type u) [TopologicalSpace X] (V : Opens X) :
    (⊥ : Presieve V) ∈ (opens X).coverage V ↔ V = ⊥ := by
  change Sieve.generate (⊥ : Presieve V) ∈ Opens.grothendieckTopology X V ↔ _
  constructor
  · intro hc
    refine le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨W, k, ⟨W', a, b, hb, -⟩, -⟩ := hc x hx
    exact hb.elim
  · rintro rfl x hx
    exact hx.elim

/-- On the real line the two half lines do not cover the line: the origin is missed. The
singleton of an inclusion of a proper open subset is therefore not covering either. -/
theorem not_mem_opens_real_halfLines :
    Presieve.ofArrows
        (fun b : Bool => (if b then ⟨Set.Iio 0, isOpen_Iio⟩ else ⟨Set.Ioi 0, isOpen_Ioi⟩ :
          Opens ℝ)) (fun _ => (le_top : _ ≤ (⊤ : Opens ℝ)).hom) ∉
      (opens ℝ).coverage (⊤ : Opens ℝ) := by
  rw [ofArrows_mem_opens_iff ℝ ⊤ _ (fun _ => le_top)]
  intro h
  have h0 : (0 : ℝ) ∈ (⊤ : Opens ℝ) := trivial
  rw [← h] at h0
  obtain ⟨b, hb⟩ := Opens.mem_iSup.1 h0
  cases b
  · exact lt_irrefl (0 : ℝ) hb
  · exact lt_irrefl (0 : ℝ) hb

/-- The line is covered by the two overlapping half lines `(-∞, 1)` and `(0, ∞)`. -/
theorem mem_opens_real_overlapping :
    Presieve.ofArrows
        (fun b : Bool => (if b then ⟨Set.Iio 1, isOpen_Iio⟩ else ⟨Set.Ioi 0, isOpen_Ioi⟩ :
          Opens ℝ)) (fun _ => (le_top : _ ≤ (⊤ : Opens ℝ)).hom) ∈
      (opens ℝ).coverage (⊤ : Opens ℝ) := by
  rw [ofArrows_mem_opens_iff ℝ ⊤ _ (fun _ => le_top)]
  refine le_antisymm le_top ?_
  intro x _
  rcases lt_or_ge x 1 with hx | hx
  · exact Opens.mem_iSup.2 ⟨true, hx⟩
  · exact Opens.mem_iSup.2 ⟨false, lt_of_lt_of_le zero_lt_one hx⟩

end CategoryTheory.CoverageSite
