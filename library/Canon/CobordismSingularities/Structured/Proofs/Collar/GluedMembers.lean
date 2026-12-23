import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWallsIdentification
import Canon.CobordismSingularities.Structured.Proofs.Collar.ForgetLocal
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedWallsGlue
import Mathlib.Topology.TietzeExtension

/-!
# Gluing the identifications read off members of collar families

A map of parameters given on a closed set extends to all parameters, and a family of classes
whose members over the set are those of another at the images has there the identifications of
the latter at the images.  Collar families with the same member over two parameters give the same
walls at the moved points over it, so the walls read off members agreeing on closed sets glue.

## Main results

* `CobordismSingularities.Collar.exists_simplex_extension`: maps into simplices extend.
* `CobordismSingularities.Collar.HasMembersAt.of_pullField`: families with the same members.
* `CobordismSingularities.Collar.collarWalls_pullField`: pullbacks.
* `CobordismSingularities.Collar.hasGluedIdentifications`: glued walls record the members.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullField)
open CobordismSingularities.Excision (isPartRestriction_pullField)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData
  IsConfig IsCollarFamily StratumRep collarType collarSub forgetCollar mem_collarSub_iff)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- **Extension.** A continuous map on a closed set into a simplex extends. -/
theorem exists_simplex_extension {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] {l : ℕ}
    {C : Set Y} (hC : IsClosed C) (r : C(C, Canon.TopologicalSimplex l)) :
    ∃ r' : C(Y, Canon.TopologicalSimplex l), ∀ s : C, r' s = r s := by
  obtain ⟨e, he⟩ :=
    (⟨_, continuous_subtype_val.comp r.continuous⟩ : C(C, Fin (l + 1) → ℝ)).exists_restrict_eq hC
  let S : Y → ℝ := fun y ↦ ∑ i, max (e y i) 0
  let M : Y → ℝ := fun y ↦ max (S y) 1
  have hM : ∀ y, 0 < M y := fun y ↦ one_pos.trans_le (le_max_right _ _)
  have hS : Continuous S := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp e.continuous).max continuous_const
  let f : Y → Fin (l + 1) → ℝ := fun y i ↦
    max (e y i) 0 / M y + if i = 0 then 1 - S y / M y else 0
  have hf : ∀ y, f y ∈ stdSimplex ℝ (Fin (l + 1)) := fun y ↦ by
    refine ⟨fun i ↦ add_nonneg (div_nonneg (le_max_right _ _) (hM y).le) ?_, ?_⟩
    · split_ifs
      · rw [sub_nonneg, div_le_one (hM y)]
        exact le_max_left _ _
      · exact le_rfl
    · simp [f, S, Finset.sum_add_distrib, Finset.sum_div]
  have hfc : Continuous f := continuous_pi fun i ↦ by
    refine ((((continuous_apply i).comp e.continuous).max continuous_const).div
      (hS.max continuous_const) fun y ↦ (hM y).ne').add ?_
    split_ifs
    · exact continuous_const.sub (hS.div (hS.max continuous_const) fun y ↦ (hM y).ne')
    · exact continuous_const
  refine ⟨⟨fun y ↦ ⟨f y, hf y⟩, hfc.subtype_mk _⟩, fun s ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  have hs : e s.1 = (r s).1 := DFunLike.congr_fun he s
  have hmax : ∀ j, max (e s.1 j) 0 = (r s).1 j := fun j ↦ by
    rw [hs]
    exact max_eq_left ((r s).2.1 j)
  have hS₁ : S s.1 = 1 := by simp only [S, hmax]; exact (r s).2.2
  show f s.1 i = (r s).1 i
  simp [f, M, hS₁, hmax]

variable {n k m : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory} {X : ConfigShape n (k + 1)}

/-- **The same members.** A family whose members over a set are those of another at the images. -/
theorem HasMembersAt.of_pullField
    {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
    {σ' : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K b}
    (c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    {Q : Set (Canon.TopologicalSimplex a.len)}
    (h : ∀ s ∈ Q,
      pullField (a := ⦋0⦌) (ContinuousMap.const (Canon.TopologicalSimplex 0) s) σ =
        pullField (a := ⦋0⦌) (ContinuousMap.const (Canon.TopologicalSimplex 0) (c s)) σ') :
    HasMembersAt σ σ' c Q := by
  refine ⟨fun q hq ↦ ?_, fun β p hp ↦ ?_, fun p hp' hp ↦ ?_⟩
  · exact (congrArg (fun F : StructuredFamily _ m K ⦋0⦌ ↦
      ((q.1, stdSimplex.vertex 0) : (Fin n → ℝ) × Canon.TopologicalSimplex 0) ∈
        F.family.intervals.box) (h q.2 hq) :).to_iff
  · exact (congrArg (fun F : StructuredFamily _ m K ⦋0⦌ ↦
      ((p.1, stdSimplex.vertex 0) : Point n 0) ∈ F.family.part β) (h p.2 hp) :).to_iff
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨β', hβ'⟩ := mem_iUnion.1 hp'
    have key : ∀ (F G : StructuredFamily
        (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K ⦋0⦌),
        F = G → ∀ x hx hx',
          CobordismLow.Opens.value F ⟨x, hx⟩ = CobordismLow.Opens.value G ⟨x, hx'⟩ := by
      rintro F _ rfl x hx hx'
      rfl
    exact key _ _ (h p.1.2 hp) (p.1.1, stdSimplex.vertex 0)
      (mem_iUnion.2 ⟨β, hβ⟩) (mem_iUnion.2 ⟨β', hβ'⟩)

/-- **Pullbacks.** The walls read off a pulled back collar family are those over the images. -/
theorem collarWalls_pullField (τ : StructuredFamily (fieldStructure (collarType X)) m K b)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) (z : Point n a.len) :
    collarWalls (pullField u τ) z = collarWalls τ (z.1, u z.2) := by
  classical
  have hrep : IsRepresentedAt (pullField u τ) z = IsRepresentedAt τ (z.1, u z.2) := by
    funext r
    refine propext (or_congr (exists_congr fun β ↦ ?_) ⟨?_, ?_⟩)
    · constructor
      · rintro ⟨p, hp, he⟩
        exact ⟨(p.1, u p.2), hp, congrArg (fun w : Point n a.len × Structured.Excision.ConfigValue X
          ↦ (((w.1.1, u w.1.2) : Point n b.len), w.2)) he⟩
      · rintro ⟨⟨y, t⟩, hp, he⟩
        obtain rfl : u z.2 = t :=
          congrArg (fun w : Point n b.len × Structured.Excision.ConfigValue X ↦ w.1.2) he
        exact ⟨(y, z.2), hp, Prod.ext (Prod.ext (congrArg
          (fun w : Point n b.len × Structured.Excision.ConfigValue X ↦ w.1.1) he :) rfl)
            (congrArg Prod.snd he :)⟩
    · rintro ⟨p, hp, hr⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
      exact ⟨⟨(p.1.1, u p.1.2), mem_iUnion.2 ⟨β, hβ⟩⟩,
        congrArg (fun w : Point n a.len ↦ ((w.1, u w.2) : Point n b.len)) hp, hr⟩
    · rintro ⟨⟨⟨y, t⟩, hyt⟩, hp, hr⟩
      obtain rfl : t = u z.2 := congrArg Prod.snd hp
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hyt
      exact ⟨⟨(y, z.2), mem_iUnion.2 ⟨β, hβ⟩⟩,
        Prod.ext (congrArg Prod.fst hp :) rfl, hr⟩
  funext v
  unfold collarWalls
  simp only [hrep]

variable (X) in
/-- **Glued walls.** When the links form families and have local projections, members of collar
families with shadows agreeing on closed sets have an identification on the union which records
them. -/
theorem hasGluedIdentifications (hk : k < n) (hX : IsLinkData X)
    (hF : Structured.Excision.IsLinkFamily X)
    (hP : Structured.Excision.HasLinkProjections X) :
    HasGluedIdentifications X := by
  intro d l y C r x hy hx hshadow hC hmem hag
  classical
  choose y' hy' hs' using hshadow
  choose r' hr' using fun j ↦ exists_simplex_extension (hC j) (r j)
  have hcx := fun j ↦ (mem_collarSub_iff (x j)).1 (hx j)
  have hpullσ : ∀ j (s : C j), pullField (a := ⦋0⦌)
      (ContinuousMap.const (Canon.TopologicalSimplex 0) s.1) (y : StructuredFamily _ _ _ ⦋l + 1⦌) =
        pullField (a := ⦋0⦌) (ContinuousMap.const (Canon.TopologicalSimplex 0) (r' j s.1))
          (y' j : StructuredFamily _ _ _ ⦋l⦌) := fun j s ↦ by
    rw [hr' j s]
    have hE := isExcisionClass_classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ)
    exact IsShadow.eq hk (hE.pull _ hy) (hE.pull _ (hy' j)) (hmem j s)
      ((hs' j).pullField (b := ⦋0⦌) _)
  have hM : ∀ j, HasMembersAt (y : StructuredFamily _ _ _ ⦋l + 1⦌)
      (y' j : StructuredFamily _ _ _ ⦋l⦌) (r' j) (C j) := fun j ↦
    .of_pullField (a := ⦋l + 1⦌) (b := ⦋l⦌) (r' j) fun s hs ↦ hpullσ j ⟨s, hs⟩
  have hrec := fun j ↦ isRecordedBy_collarWalls hX (hcx j).2 (hcx j).1
  let ω : Point n (l + 1) → X.Frame (Fin.last k).succ → Walls n := fun z ↦
    if h : z.2 ∈ ⋃ j, C j then collarWalls (x (mem_iUnion.1 h).choose : StructuredFamily _ _ _ ⦋l⦌)
      (z.1, r' (mem_iUnion.1 h).choose z.2) else fun _ _ ↦ ∅
  -- over common parameters the members and so the walls are the same
  have hω : ∀ i, ∀ z : Point n (l + 1), z.2 ∈ C i →
      ω z = collarWalls (x i : StructuredFamily _ _ _ ⦋l⦌) (z.1, r' i z.2) := by
    intro i z hi
    have h : z.2 ∈ ⋃ j, C j := mem_iUnion.2 ⟨i, hi⟩
    simp only [ω, dif_pos h]
    have hj := (mem_iUnion.1 h).choose_spec
    have hto : ∀ i' (hi' : z.2 ∈ C i'), collarWalls (x i' : StructuredFamily _ _ _ ⦋l⦌)
        (z.1, r' i' z.2) = collarWalls (pullField (a := ⦋0⦌) (ContinuousMap.const
          (Canon.TopologicalSimplex 0) (r i' ⟨_, hi'⟩)) (x i' : StructuredFamily _ _ _ ⦋l⦌))
            (z.1, stdSimplex.vertex 0) := fun i' hi' ↦ by
      refine Eq.trans ?_ (collarWalls_pullField (a := ⦋0⦌) (b := ⦋l⦌)
        (x i' : StructuredFamily _ _ _ ⦋l⦌) _ _).symm
      exact congrArg (fun t ↦ collarWalls (x i' : StructuredFamily _ _ _ ⦋l⦌) (z.1, t))
        (hr' i' ⟨_, hi'⟩)
    rw [hto _ hj, hto i hi]
    exact congrArg (fun F : StructuredFamily _ _ _ ⦋0⦌ ↦ collarWalls F (z.1, stdSimplex.vertex 0))
      (hag _ i z.2 hj hi)
  have hon : ∀ j, IsIdentificationOn (y : StructuredFamily _ _ _ ⦋l + 1⦌) ω (C j) := fun j ↦
    .of_comap (hM j) (hω j) ((isIdentificationOn_univ_iff _ _).2
      (isIdentification_collarWalls hk hX hF (hcx j).2 (hcx j).1 (hy' j) (hs' j)))
      (mapsTo_univ _ _) (hC j)
  refine ⟨ω, .of_closedCover hC hon (fun _ _ _ _ _ _ ↦ rfl)
    (fun s hs ↦ let ⟨i, hi⟩ := mem_iUnion.1 hs; ⟨i, hi, fun _ ↦ rfl⟩)
    (isRegularWalls_identifiedWalls_iUnion hk hP hy hC hon),
    fun j s ↦ ?_⟩
  have e : (fun z : Point n 0 ↦ ω (z.1, s.1)) =
      fun z ↦ collarWalls (x j : StructuredFamily _ _ _ ⦋l⦌) (z.1, r j s) := funext fun z ↦ by
    rw [hω j _ s.2, hr' j s]
  rw [e]
  exact (hrec j).pullField (b := ⦋0⦌) (ContinuousMap.const (Canon.TopologicalSimplex 0) (r j s))

end CobordismSingularities.Collar
