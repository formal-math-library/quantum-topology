import Canon.CobordismSingularities.Structured.Proofs.Collar.CompactClasses
import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameLift
import Canon.CobordismSingularities.Structured.Proofs.Collar.GluedIdentification
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowLifts
import Canon.CobordismSingularities.Structured.Proofs.Collar.TopCompressed
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandKan

/-!
# Forgetting the identifications with the links is local

A collar family whose shadow is a class configuration has its deepest stratum off the odd
coordinates.  When identifications give collar families, those of the faces glue over closed
collars and those over compact sets of classes extend from neighbourhoods of the boundary, a map
to shadows between classes for excision of collar families and class configurations with linked
frames is local.

## Main definitions

* `CobordismSingularities.Collar.HasGluedIdentifications X`: members of collar families glue.
* `CobordismSingularities.Collar.HasExtendedIdentifications X`: identifications extend.

## Main results

* `CobordismSingularities.Collar.IsShadow.isTopCompressed`: shadows force compression.
* `CobordismSingularities.Collar.isLocal_forget_of_lifts`: locality.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullPoint)
open CobordismSingularities.Excision (IsExcisionClass IsRestrictionClosed coordPart oddCollarCoords)
open CobordismSingularities.Structured.Excision (ConfigShape Walls collarType collarSub forgetCollar
  IsGlued exists_mkValue exists_eq_of_cover)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-! ### Compression -/

/-- Moved coordinates of the deepest stratum avoid its odd coordinates. -/
theorem collarMove_apply_of_mem_odd {v : ℕ → ℝ}
    (hv : ∀ p ∉ stratumCoords (k + 1) (k + 1), v p = 0) {q : ℕ} (hq : q ∈ oddCollarCoords k) :
    collarMove k v q = 0 := by
  obtain ⟨j, rfl⟩ : q ∈ range (wallCoord k) := by
    rw [range_wallCoord]
    exact mem_insert_of_mem _ hq.1
  show push (wallCoord k) (v ∘ bulkCoord k) (wallCoord k j) = 0
  rw [push_apply (wallCoord_injective k)]
  rcases j with _ | p
  · rcases hq.1 with h | h <;> simp only [wallCoord] at h <;> omega
  refine hv _ fun h ↦ hq.2 ?_
  have h2 : 2 ^ (k + 1) ∣ 2 ^ k * (p + 1) := by
    rcases h with h | h
    · omega
    · refine Eq.mp (congrArg _ ?_) h.2
      have : 0 < 2 ^ k * (p + 1) := by positivity
      simp only [bulkCoord, bulkBody] at h ⊢
      omega
  obtain ⟨e, he⟩ := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)).1 (pow_succ (2 : ℕ) k ▸ h2)
  refine ⟨e, ?_⟩
  have : 0 < 2 ^ (k + 1) * (p + 1) := by positivity
  have : 2 ^ (k + 2) * e = 2 ^ (k + 1) * (p + 1) := by rw [he]; ring
  simp only [wallCoord, bodyCoord]
  omega

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}

/-- **A collar family with a shadow is compressed.** -/
theorem IsShadow.isTopCompressed (hσ : IsClassConfig σ) (h : IsShadow σ τ) :
    IsTopCompressed (forgetCollar τ) := by
  intro p hp q hq
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨i, r, e⟩ := exists_mkValue (value (forgetCollar τ) p)
  obtain rfl : i = (Fin.last k).succ := Fin.ext <| by
    have h : Structured.Excision.codim (value (forgetCollar τ) p) = i := by rw [← e]; rfl
    simp only [Fin.val_succ, Fin.val_last]
    omega
  obtain ⟨zS, ⟨y, hy, hv, he⟩, hc, h₁, -⟩ := (h.top β).symm.subset
    (show ((((Structured.Excision.foldedCoord p.1.1.1 (value (forgetCollar τ) p), p.1.1.2),
      p.1.2) : Point n a.len), collarFrameClass r) ∈ topShadow τ β from
        ⟨r, rfl, p.1, hβ, Prod.ext rfl e⟩)
  have h₂ : Structured.Excision.foldedCoord p.1.1.1 (value (forgetCollar τ) p) q =
      collarMove k zS.1.1.1 q := congrArg (fun w : Point n a.len ↦ w.1.1 q) h₁
  rw [collarMove_apply_of_mem_odd (fun j hj ↦ ?_) hq] at h₂
  · simpa [Structured.Excision.foldedCoord, hp, Excision.fold] using h₂
  · rw [he]
    show Excision.fold _ (coordPart n y.1.1) j = 0
    have h0 : coordPart n y.1.1 j = 0 :=
      (hσ β).support ⟨y, σ.family.mem_total_of_mem_part hy⟩ hy j <| by
        rw [hv, classCodim_classMk, hc]
        exact hj
    simp [Excision.fold, h0]

variable (X) in
/-- The compressed deepest strata are glued. -/
theorem isGlued_topCompressedSub : IsGlued (topCompressedSub X) := by
  intro d l l' u x ι e v _ hmem hcov p hp
  obtain ⟨j, w, hw⟩ := exists_eq_of_cover hcov p.1.2
  let x' : StructuredFamily (fieldStructure (Structured.Excision.configType X)) _ _ ⦋l⦌ := x
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (pullPoint u x'.family p).2
  have hmem' : ((p.1.1, w) : Point n (e j)) ∈
      (DimensionOne.pullField (a := ⦋e j⦌) (b := ⦋l⦌) (v j) x').family.total := by
    refine mem_iUnion.2 ⟨β, ?_⟩
    show ((p.1.1, v j w) : Point n l) ∈ x'.family.part β
    rw [hw]
    exact hβ
  refine hmem j ⟨_, hmem'⟩ ?_
  show Structured.Excision.codim
    (value x' (pullPoint (a := ⦋e j⦌) (b := ⦋l⦌) (v j) x'.family ⟨_, hmem'⟩)) = k + 1
  rw [show pullPoint (a := ⦋e j⦌) (b := ⦋l⦌) (v j) x'.family ⟨_, hmem'⟩ =
    pullPoint (a := ⦋l'⦌) (b := ⦋l⦌) u x'.family p from Subtype.ext (Prod.ext rfl hw)]
  exact hp

variable (X) in
/-- The compressed deepest strata are kept by restrictions. -/
theorem isRestrictionClosed_topCompressedSub : IsRestrictionClosed (topCompressedSub X) := by
  rintro d d' L L' σ τ c φ h hσ p hp
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨-, γ, -, hγ⟩ := (h.part β p.1).1 hβ
  let σ' : StructuredFamily (fieldStructure (Structured.Excision.configType X)) _ _ L.unop := σ
  rw [h.value_eq p.1 p.2 (σ'.family.mem_total_of_mem_part hγ)] at hp
  exact hσ ⟨_, σ'.family.mem_total_of_mem_part hγ⟩ hp

/-! ### Locality -/

variable (X) in
/-- Members of collar families with shadows given over closed sets of parameters, agreeing on the
common ones, have an identification on the union which records them. -/
def HasGluedIdentifications : Prop :=
  ∀ {d : Local.Index n} (l : ℕ)
    (y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d) _⦋l + 1⦌)
    (C : Fin (l + 2) → Set (TopologicalSimplex (l + 1)))
    (r : ∀ j, C(C j, TopologicalSimplex l))
    (x : Fin (l + 2) → ((fieldBord (collarType X)).obj d) _⦋l⦌),
    IsClassConfig (y : StructuredFamily _ _ _ ⦋l + 1⦌) → (∀ j, (collarSub X).Mem (x j)) →
    (∀ j, ∃ y' : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d) _⦋l⦌,
      IsClassConfig (y' : StructuredFamily _ _ _ ⦋l⦌) ∧
        IsShadow (y' : StructuredFamily _ _ _ ⦋l⦌) (x j : StructuredFamily _ _ _ ⦋l⦌)) →
    (∀ j, IsClosed (C j)) →
    (∀ j (s : C j), IsShadow
      ((Stage.fieldPullbacks _).pull (ContinuousMap.const (TopologicalSimplex 0) s.1) y :
        StructuredFamily _ _ _ ⦋0⦌)
      ((Stage.fieldPullbacks _).pull (ContinuousMap.const (TopologicalSimplex 0) (r j s)) (x j) :
        StructuredFamily _ _ _ ⦋0⦌)) →
    (∀ j j' s (hs : s ∈ C j) (hs' : s ∈ C j'),
      (Stage.fieldPullbacks _).pull
          (ContinuousMap.const (TopologicalSimplex 0) (r j ⟨s, hs⟩)) (x j) =
        (Stage.fieldPullbacks _).pull
          (ContinuousMap.const (TopologicalSimplex 0) (r j' ⟨s, hs'⟩)) (x j')) →
    ∃ ω, IsIdentificationOn (y : StructuredFamily _ _ _ ⦋l + 1⦌) ω (⋃ j, C j) ∧
      ∀ j (s : C j), IsRecordedBy
        ((Stage.fieldPullbacks _).pull (ContinuousMap.const (TopologicalSimplex 0) (r j s)) (x j) :
          StructuredFamily _ _ _ ⦋0⦌) fun z ↦ ω (z.1, s.1)

variable (X) in
/-- Identifications over classes of frames in a compact set which are given on a closed
neighbourhood of the boundary extend from the boundary. -/
def HasExtendedIdentifications : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃K : Fin n → ℕ⦄ ⦃l : ℕ⦄ (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K ⦋l⦌)
    (L : Set (FrameClass X)) (Q : Set (TopologicalSimplex l))
    (ω : Point n l → X.Frame (Fin.last k).succ → Walls n),
    IsClassConfig σ → IsCompact L → (∀ p, classFrameClass X (value σ p) ∈ L) → IsClosed Q →
    (∀ s, (∃ j, s.1 j = 0) → Q ∈ nhds s) → IsIdentificationOn σ ω Q →
    ∃ ω', IsIdentification σ ω' ∧
      ∀ β c, ∀ z ∈ movedLift σ β c, (∃ j, z.1.2.1 j = 0) → ω' z.1 z.2.2 = ω z.1 z.2.2

/-- Anything is an identification on no parameters. -/
theorem isIdentificationOn_empty (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n) :
    IsIdentificationOn σ ω ∅ := by
  rw [← iUnion_of_empty fun _ : Empty ↦ (∅ : Set (TopologicalSimplex a.len))]
  exact IsIdentificationOn.of_closedCover (ω' := fun _ ↦ ω) (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun i ↦ i.elim) (by simp) fun j ↦
      ⟨⟨fun _ ↦ default, continuousOn_const, by simp [identifiedWalls]⟩,
        by simp [identifiedWalls]⟩

/-- **Forgetting is local**: a map to shadows between classes for excision of collar families and
class configurations, the former holding every collar family with shadow among the latter. -/
theorem isLocal_forget_of_lifts (hk : k < n) (hex : HasRecordedFamilies X)
    (hglue : HasGluedIdentifications X) (hext : HasExtendedIdentifications X)
    {W : Local.Sub (fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ)))}
    {E : Local.Sub (fieldBord (collarType X))}
    (hEle : E ≤ collarSub X) (hE : IsExcisionClass E)
    (hWle : W ≤ classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ))
    (hlink : ∀ {d : Local.Index n} {l : ℕ}
      (y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d) _⦋l⦌),
      W.Mem y → ∀ β, ∀ z ∈ liftStrata (y : StructuredFamily _ _ _ ⦋l⦌) β, IsLinked X z.2.2)
    (hW : IsExcisionClass W)
    (hmem : ∀ {d : Local.Index n} {l : ℕ}
      (y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d) _⦋l⦌)
      (x : ((fieldBord (collarType X)).obj d) _⦋l⦌), W.Mem y → (collarSub X).Mem x →
        IsShadow (y : StructuredFamily _ _ _ ⦋l⦌) (x : StructuredFamily _ _ _ ⦋l⦌) → E.Mem x)
    (F : E.toDiagram ⟶ W.toDiagram)
    (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : (E.set d : SSet.{0}).obj L),
      IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _)
        (x.1 : StructuredFamily _ _ _ _)) : Local.IsLocal F := by
  refine isLocal_of_compactForget F hF hE.trim hW.trim ?_
  refine isLocal_of_isShadow_of_extensions hk ((Local.Sub.inter_le_right _ E).trans hEle)
    (isExcisionClass_compactValuesSub_inter hE)
    ((Local.Sub.inter_le_right _ W).trans hWle) (isExcisionClass_compactValuesSub_inter hW) _
    (isShadow_compactForget F hF)
    (fun {_ l} y ω Q ↦ IsIdentificationOn (y.1 : StructuredFamily _ _ _ ⦋l⦌) ω Q)
    (fun {d l} y ω hω ↦ ?_) (fun {d} y ↦ ?_) (fun {d} l y C r x hC hmem' hag ↦ ?_)
    fun {d} l y Q ω hQ hnb hω ↦ ?_
  · obtain ⟨τ, hc, hr, hs, hrec⟩ :=
      hex (y.1 : StructuredFamily _ _ _ ⦋l⦌) ω (hWle _ y.2.2) (hlink _ y.2.2) hω
    exact ⟨⟨τ, (hs.mem_compactValuesSub_iff (d := d) (L := op ⦋l⦌) (y := y.1) (x := τ)).1 y.2.1,
      hmem y.1 τ y.2.2 ⟨hr, hc⟩ hs⟩, hs, hrec⟩
  · obtain ⟨⟨L, hL⟩, hyL⟩ := y.2.1
    obtain ⟨ω, hω, -⟩ := hext (y.1 : StructuredFamily _ _ _ ⦋0⦌) L ∅ (fun _ _ _ ↦ ∅)
      (hWle _ y.2.2) hL (fun p ↦ hyL p _ rfl) isClosed_empty
      (fun s ⟨j, hj⟩ ↦ absurd ((Fin.sum_univ_one _).symm.trans s.2.2)
        (by rw [show (0 : Fin 1) = j from Subsingleton.elim _ _, hj]; exact zero_ne_one))
      (isIdentificationOn_empty _)
    exact ⟨ω, hω⟩
  · exact hglue l y.1 C r (fun j ↦ (x j).1) (hWle _ y.2.2) (fun j ↦ hEle _ (x j).2.2)
      (fun j ↦ ⟨_, hWle _ (((compactForget F hF).app d).app _ (x j)).2.2,
        isShadow_compactForget F hF (x j)⟩) hC hmem'
      fun j j' s hs hs' ↦ congrArg Subtype.val (hag j j' s hs hs')
  · obtain ⟨⟨L, hL⟩, hyL⟩ := y.2.1
    exact hext (y.1 : StructuredFamily _ _ _ ⦋l + 1⦌) L Q ω (hWle _ y.2.2) hL
      (fun p ↦ hyL p _ rfl) hQ hnb hω

end CobordismSingularities.Collar
