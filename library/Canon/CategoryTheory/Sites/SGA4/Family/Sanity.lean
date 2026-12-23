import Canon.CategoryTheory.Sites.SGA4.Family
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Data.Finite.Sigma
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.UnitInterval

namespace SitesSGA4FamilySanity

open CategoryTheory Limits TopologicalSpace

universe u w

def opensCoverings (X : Type u) [TopologicalSpace X] (U : Opens X) :
    Set (CoveringFamily.{w} U) :=
  {𝒰 | ⨆ i, 𝒰.obj i = U}

def finiteOpensCoverings (X : Type u) [TopologicalSpace X] (U : Opens X) :
    Set (CoveringFamily.{w} U) :=
  {𝒰 | Finite 𝒰.ι ∧ ⨆ i, 𝒰.obj i = U}

theorem opens_eq_inf_of_isPullback {X : Type u} [TopologicalSpace X] {W V U' U : Opens X}
    {p : W ⟶ V} {q : W ⟶ U'} {g : V ⟶ U} {f : U' ⟶ U} (h : IsPullback p q g f) :
    W = V ⊓ U' :=
  le_antisymm (le_inf p.le q.le)
    (h.lift (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _)).le

def constIdFamily {X : Type u} [TopologicalSpace X] (U : Opens X) (ι : Type u) :
    CoveringFamily.{u} U :=
  ⟨ι, fun _ => U, fun _ => 𝟙 U⟩

theorem ofArrows_constIdFamily {X : Type u} [TopologicalSpace X] (U : Opens X) (ι : Type u)
    (i₀ : ι) :
    Presieve.ofArrows (constIdFamily U ι).obj (constIdFamily U ι).map =
      Presieve.ofArrows (constIdFamily U PUnit).obj (constIdFamily U PUnit).map :=
  le_antisymm (fun _ _ ⟨_⟩ => ⟨PUnit.unit⟩) (fun _ _ ⟨_⟩ => ⟨i₀⟩)

def halfLinesFamily : CoveringFamily.{0} (⊤ : Opens ℝ) :=
  ⟨Bool, fun b => cond b ⟨Set.Ioi 0, isOpen_Ioi⟩ ⟨Set.Iio 1, isOpen_Iio⟩,
    fun _ => homOfLE le_top⟩

theorem isFamilyPretopology_opensCoverings (X : Type u) [TopologicalSpace X] :
    IsFamilyPretopology (opensCoverings.{u, w} X) where
  hasPullback _ _ _ _ _ _ := inferInstance
  pullback_mem := by
    intro U V 𝒰 h𝒰 g W p hp
    have hW : ∀ i, W i = V ⊓ 𝒰.obj i := fun i => by
      obtain ⟨q, hq⟩ := hp i
      exact opens_eq_inf_of_isPullback hq
    change ⨆ i, W i = V
    calc ⨆ i, W i = ⨆ i, V ⊓ 𝒰.obj i := iSup_congr hW
      _ = V ⊓ ⨆ i, 𝒰.obj i := inf_iSup_eq V _ |>.symm
      _ = V := by
        rw [show ⨆ i, 𝒰.obj i = U from h𝒰]
        exact inf_eq_left.2 g.le
  comp_mem := by
    intro U 𝒰 h𝒰 𝒱 h𝒱
    have h' : ∀ i, ⨆ j, (𝒱 i).obj j = 𝒰.obj i := h𝒱
    change ⨆ p : Σ i, (𝒱 i).ι, (𝒱 p.1).obj p.2 = U
    calc ⨆ p : Σ i, (𝒱 i).ι, (𝒱 p.1).obj p.2 = ⨆ i, ⨆ j, (𝒱 i).obj j := iSup_sigma
      _ = ⨆ i, 𝒰.obj i := iSup_congr h'
      _ = U := h𝒰
  id_mem U ι _ := by
    change ⨆ _ : ι, U = U
    exact iSup_const

theorem realLine_isFamilyPretopology : IsFamilyPretopology (opensCoverings.{0, 0} ℝ) :=
  isFamilyPretopology_opensCoverings ℝ

theorem halfLinesFamily_mem : halfLinesFamily ∈ opensCoverings.{0, 0} ℝ ⊤ ∧
    ∀ b, halfLinesFamily.obj b ≠ ⊤ := by
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun b h => ?_⟩
  · rcases lt_or_ge 0 x with hx | hx
    · exact Opens.mem_iSup.2 ⟨true, hx⟩
    · exact Opens.mem_iSup.2 ⟨false, show x < 1 from lt_of_le_of_lt hx zero_lt_one⟩
  · cases b
    · have h1 : (1 : ℝ) ∈ halfLinesFamily.obj false := by
        rw [h]
        exact Opens.mem_top _
      exact lt_irrefl (1 : ℝ) h1
    · have h0 : (0 : ℝ) ∈ halfLinesFamily.obj true := by
        rw [h]
        exact Opens.mem_top _
      exact lt_irrefl (0 : ℝ) h0

theorem not_isFamilyPretopology_empty (C : Type u) [Category.{w} C] [Nonempty C] :
    ¬ IsFamilyPretopology (fun U : C => (∅ : Set (CoveringFamily.{w} U))) := fun h =>
  Set.notMem_empty _ (h.id_mem (Classical.arbitrary C) PUnit)

theorem isFamilyPretopology_finiteOpensCoverings (X : Type u) [TopologicalSpace X] :
    IsFamilyPretopology (finiteOpensCoverings.{u, w} X) where
  hasPullback _ _ _ _ _ _ := inferInstance
  pullback_mem U V 𝒰 h𝒰 g W p hp :=
    ⟨h𝒰.1, (isFamilyPretopology_opensCoverings X).pullback_mem 𝒰 h𝒰.2 g W p hp⟩
  comp_mem := by
    intro U 𝒰 h𝒰 𝒱 h𝒱
    refine ⟨?_, (isFamilyPretopology_opensCoverings X).comp_mem 𝒰 h𝒰.2 𝒱 fun i => (h𝒱 i).2⟩
    have := h𝒰.1
    have := fun i => (h𝒱 i).1
    change Finite (Σ i, (𝒱 i).ι)
    infer_instance
  id_mem U ι _ := ⟨inferInstance, (isFamilyPretopology_opensCoverings X).id_mem U ι⟩

theorem finiteOpensCoverings_ne_ofArrows (X : Type u) [TopologicalSpace X] :
    IsFamilyPretopology (finiteOpensCoverings.{u, u} X) ∧
      ¬ ∃ K : Precoverage (Opens X), ∀ U, finiteOpensCoverings.{u, u} X U =
        {𝒰 | Presieve.ofArrows 𝒰.obj 𝒰.map ∈ K U} := by
  refine ⟨isFamilyPretopology_finiteOpensCoverings X, ?_⟩
  rintro ⟨K, hK⟩
  have h₁ : constIdFamily (⊤ : Opens X) PUnit ∈ finiteOpensCoverings.{u, u} X ⊤ :=
    (isFamilyPretopology_finiteOpensCoverings X).id_mem ⊤ PUnit
  rw [hK] at h₁
  have h₂ : constIdFamily (⊤ : Opens X) (ULift.{u} ℕ) ∈ finiteOpensCoverings.{u, u} X ⊤ := by
    rw [hK]
    change Presieve.ofArrows _ _ ∈ K ⊤
    rw [ofArrows_constIdFamily ⊤ (ULift.{u} ℕ) ⟨0⟩]
    exact h₁
  have : Finite (ULift.{u} ℕ) := h₂.1
  exact not_finite (ULift.{u} ℕ)

theorem opens_isPretopology_iff (X : Type u) [TopologicalSpace X] :
    (Opens.pretopology X).toPrecoverage.IsPretopology ↔
      IsFamilyPretopology (fun U => {𝒰 : CoveringFamily.{u} U |
        Presieve.ofArrows 𝒰.obj 𝒰.map ∈ (Opens.pretopology X).toPrecoverage U}) :=
  Precoverage.isPretopology_iff_isFamilyPretopology _

end SitesSGA4FamilySanity
