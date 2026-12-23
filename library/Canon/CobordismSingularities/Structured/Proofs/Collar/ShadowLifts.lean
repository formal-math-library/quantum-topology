import Canon.CobordismSingularities.Proofs.Excision.Restrictions
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassKan
import Canon.CobordismSingularities.Structured.Proofs.Collar.ExtensionLifts
import Canon.CobordismSingularities.Structured.Proofs.Collar.Recorded
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowUnique

/-!
# Forgetting identifications is local

A map of collar families to class configurations which sends a family to its shadow commutes with
pullbacks, since shadows are unique.  It is local when identifications over a family of classes
give collar families recording them, exist over a single parameter and, when given over the faces
of a simplex of parameters, extend from the boundary: the collar family of an extended
identification has the given ones as faces, as a collar family is determined by its shadow and
recorded walls.

## Main results

* `CobordismSingularities.Collar.IsShadow.pullField`, `IsRecordedBy.pullField`: pullbacks.
* `CobordismSingularities.Collar.IsRecordedBy.of_members`: recorded walls are read member by member,
  and only at the moved points of the shadow.
* `CobordismSingularities.Collar.mem_collarLowerSub_of_isShadow`: no wall in the shadow, none in
  the collar family.
* `CobordismSingularities.Collar.isLocal_of_isShadow`: locality of maps to shadows.
* `CobordismSingularities.Collar.isRecordedBy_faces`: identifications given on closed collars
  and extensions from the boundary give those which record the faces.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullField)
open CobordismSingularities.Excision (IsExcisionClass isPartRestriction_pullField)
open CobordismSingularities.Structured.Excision (ConfigShape Walls collarType collarSub
  collarLowerSub forgetCollar exists_mkValue mem_collarSub_iff)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory} {X : ConfigShape n (k + 1)}

/-- Shadows pull back along maps of parameters. -/
theorem IsShadow.pullField
    {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
    {τ : StructuredFamily (fieldStructure (collarType X)) m K a} (h : IsShadow σ τ)
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    IsShadow (DimensionOne.pullField u σ) (DimensionOne.pullField u τ) := by
  classical
  have hI : (DimensionOne.pullField u τ).family.intervals =
      (DimensionOne.pullField u σ).family.intervals :=
    congrArg (DimensionOne.pullGrid u) h.intervals_eq
  have hS := fun (γ β : Fin m) ↦ show β ∈ Finset.univ.filter (fun β ↦ some β = some γ) ↔
    some β = some γ by simp
  refine h.of_pullback _ _ u (fun γ ↦ Finset.univ.filter fun β ↦ some β = some γ) hI
    (fun γ p ↦ ?_) (fun p hp ↦ (isPartRestriction_pullField σ u).value_eq p.1 p.2 hp)
    (fun γ p ↦ ?_) fun p hp ↦ (isPartRestriction_pullField τ u).value_eq p.1 p.2 hp
  · simp only [(isPartRestriction_pullField σ u).part γ p, hS]
  · simp only [(isPartRestriction_pullField τ u).part γ p, hS]

/-- Recorded walls pull back along maps of parameters. -/
theorem IsRecordedBy.pullField {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
    {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n} (h : IsRecordedBy τ ω)
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    IsRecordedBy (DimensionOne.pullField u τ) fun z ↦ ω (z.1, u z.2) := by
  classical
  refine h.of_pullback _ u (fun γ ↦ Finset.univ.filter fun β ↦ some β = some γ) (fun γ p ↦ ?_)
    fun p hp ↦ (isPartRestriction_pullField τ u).value_eq p.1 p.2 hp
  simp only [(isPartRestriction_pullField τ u).part γ p, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- **Recorded walls are read member by member** and only over the moved points of the shadow: if
each member is recorded by `ω` over its parameter and `ω'` agrees with `ω` there, `ω'` records the
family. -/
theorem IsRecordedBy.of_members
    {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K b}
    {τ : StructuredFamily (fieldStructure (collarType X)) m K b} (h : IsShadow σ τ)
    (c : C(TopologicalSimplex b.len, TopologicalSimplex a.len))
    {ω ω' : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
    (hω : ∀ t, IsRecordedBy
      (DimensionOne.pullField (a := ⦋0⦌) (ContinuousMap.const (TopologicalSimplex 0) t) τ)
      fun z ↦ ω (z.1, c t))
    (heq : ∀ β d, ∀ z ∈ movedLift σ β d, ω' (z.1.1, c z.1.2) z.2.2 = ω (z.1.1, c z.1.2) z.2.2) :
    IsRecordedBy τ fun z ↦ ω' (z.1, c z.2) where
  top β z r hz := by
    have e := heq β _ (z, collarFrameClass r) ((h.top β).symm.subset ⟨r, rfl, hz⟩)
    refine e.trans ((hω z.2).top β (z.1, stdSimplex.vertex 0) r ?_)
    obtain ⟨p, hp, he⟩ := hz
    have h₁ : z.1 = ((_, p.1.2) : Ambient n) := congrArg (fun w ↦ w.1.1) he
    have h₂ : z.2 = p.2 := congrArg (fun w ↦ w.1.2) he
    have hp' : ((p.1, stdSimplex.vertex 0) : Point n 0) ∈ (DimensionOne.pullField (a := ⦋0⦌)
        (ContinuousMap.const (TopologicalSimplex 0) z.2) τ).family.part β := by
      show ((p.1, z.2) : Point n b.len) ∈ τ.family.part β
      rw [h₂]
      exact hp
    refine ⟨_, hp', Prod.ext (Prod.ext ?_ rfl) ?_⟩
    · refine h₁.trans (congrArg (fun v ↦ ((Structured.Excision.foldedCoord p.1.1 v, p.1.2) :
        Ambient n)) ?_)
      exact congrArg (value (forgetCollar τ)) (Subtype.ext (Prod.ext rfl h₂.symm))
    · exact (congrArg Prod.snd he).trans
        (congrArg (value (forgetCollar τ)) (Subtype.ext (Prod.ext rfl h₂.symm)))
  collar p r hr := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    have e := heq β _ (Excision.collarPoint k p.1, collarFrameClass r)
      ((h.collar β).symm.subset ⟨p.1, hβ, r, hr, rfl, rfl⟩)
    exact e.trans ((hω p.1.2).collar ⟨(p.1.1, stdSimplex.vertex 0), mem_iUnion.2 ⟨β, hβ⟩⟩ r hr)

/-- A collar family whose shadow has no point on the wall has no deepest stratum. -/
theorem mem_collarLowerSub_of_isShadow {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d).obj L}
    {x : ((fieldBord (collarType X)).obj d).obj L}
    (hy : (classLowerSub (pointShape n k) (X.Frame (Fin.last k).succ)).Mem y)
    (hx : (collarSub X).Mem x)
    (h : IsShadow (y : StructuredFamily _ _ _ L.unop) (x : StructuredFamily _ _ _ L.unop)) :
    (collarLowerSub X).Mem x := by
  refine ⟨hx.1, hx.2, fun p ↦ le_of_not_gt fun hlt ↦ ?_⟩
  let x' : StructuredFamily (fieldStructure (collarType X)) _ _ L.unop := x
  obtain ⟨i, r, e⟩ := exists_mkValue (value (forgetCollar x') p)
  obtain rfl : i = (Fin.last k).succ := Fin.ext <| by
    have h : k < i.val := lt_of_lt_of_eq hlt (congrArg Structured.Excision.codim e.symm)
    have := i.isLt
    simp only [Fin.val_succ, Fin.val_last]
    omega
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨zS, ⟨q, hq, hv, -⟩, hc, -⟩ := (h.top β).symm.subset
    (show ((((Structured.Excision.foldedCoord p.1.1.1 (value (forgetCollar x') p), p.1.1.2),
      p.1.2) : Point n L.unop.len), collarFrameClass r) ∈ topShadow x' β from
        ⟨r, rfl, p.1, hβ, Prod.ext rfl e⟩)
  have := hy.2 ⟨q, BordismFamily.mem_total_of_mem_part _ hq⟩
  have hle : classCodim (classMk zS.2.1 zS.2.2) ≤ k := hv ▸ this
  rw [classCodim_classMk, hc] at hle
  omega

variable {W : Local.Sub (fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ)))}
  {E : Local.Sub (fieldBord (collarType X))}

/-- A map to shadows commutes with pullbacks along maps of parameters. -/
theorem app_pull_of_isShadow (hk : k < n) (hE : IsExcisionClass E)
    (hWle : W ≤ classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ))
    (hW : IsExcisionClass W) (F : E.toDiagram ⟶ W.toDiagram)
    (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : (E.set d : SSet.{0}).obj L),
      IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _) (x.1 : StructuredFamily _ _ _ _))
    {d : Local.Index n} {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
    (x : (E.set d : SSet.{0}) _⦋b⦌) :
    ((F.app d).app _ ⟨(Stage.fieldPullbacks (collarType X)).pull u x.1, hE.pull u x.2⟩).1 =
      (Stage.fieldPullbacks _).pull u ((F.app d).app _ x).1 :=
  IsShadow.eq hk (hWle _ ((F.app d).app _ _).2) (hWle _ (hW.pull u ((F.app d).app _ x).2))
    (hF ⟨_, hE.pull u x.2⟩) ((hF x).pullField (a := ⦋b⦌) (b := ⦋a⦌) u)

/-- **Forgetting identifications is local.** A map to shadows is local when identifications give
collar families recording them, members have identifications, and identifications given over
collars of the boundary extend. -/
theorem isLocal_of_isShadow (hk : k < n) (hEle : E ≤ collarSub X) (hE : IsExcisionClass E)
    (hWle : W ≤ classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ))
    (hW : IsExcisionClass W) (F : E.toDiagram ⟶ W.toDiagram)
    (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : (E.set d : SSet.{0}).obj L),
      IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _) (x.1 : StructuredFamily _ _ _ _))
    (hfam : ∀ {d : Local.Index n} {l : ℕ} (y : (W.set d : SSet.{0}) _⦋l⦌) ω,
      IsIdentification (y.1 : StructuredFamily _ _ _ ⦋l⦌) ω →
        ∃ x : (E.set d : SSet.{0}) _⦋l⦌,
          IsShadow (y.1 : StructuredFamily _ _ _ ⦋l⦌) (x.1 : StructuredFamily _ _ _ ⦋l⦌) ∧
            IsRecordedBy (x.1 : StructuredFamily _ _ _ ⦋l⦌) ω)
    (hpoint : ∀ {d : Local.Index n} (y : (W.set d : SSet.{0}) _⦋0⦌),
      ∃ ω, IsIdentification (y.1 : StructuredFamily _ _ _ ⦋0⦌) ω)
    (hext : ∀ {d : Local.Index n} (l : ℕ) (y : (W.set d : SSet.{0}) _⦋l + 1⦌)
      (C : Fin (l + 2) → Set (TopologicalSimplex (l + 1)))
      (r : ∀ j, C(C j, TopologicalSimplex l)) (x : Fin (l + 2) → (E.set d : SSet.{0}) _⦋l⦌),
      (∀ j, IsClosed (C j)) →
      (∀ s, (∃ j, s.1 j = 0) → (⋃ j, C j) ∈ nhds s) →
      (∀ j t, ∃ hs : TopologicalSimplex.map (SimplexCategory.δ j) t ∈ C j, r j ⟨_, hs⟩ = t) →
      (∀ j, IsShadow (((fieldBord _).obj d).map (SimplexCategory.δ j).op y.1 :
        StructuredFamily _ _ _ ⦋l⦌) ((x j).1 : StructuredFamily _ _ _ ⦋l⦌)) →
      (∀ j (s : C j), IsShadow
        ((Stage.fieldPullbacks _).pull (ContinuousMap.const (TopologicalSimplex 0) s.1) y.1 :
          StructuredFamily _ _ _ ⦋0⦌)
        ((classMember hE (x j) (r j s)).1 : StructuredFamily _ _ _ ⦋0⦌)) →
      (∀ j j' s (hs : s ∈ C j) (hs' : s ∈ C j'),
        classMember hE (x j) (r j ⟨s, hs⟩) = classMember hE (x j') (r j' ⟨s, hs'⟩)) →
      ∃ ω, IsIdentification (y.1 : StructuredFamily _ _ _ ⦋l + 1⦌) ω ∧
        ∀ j, IsRecordedBy ((x j).1 : StructuredFamily _ _ _ ⦋l⦌)
          fun z ↦ ω (z.1, TopologicalSimplex.map (SimplexCategory.δ j) z.2)) :
    Local.IsLocal F := by
  have heq : ∀ {d : Local.Index n} {l : ℕ} (y : (W.set d : SSet.{0}) _⦋l⦌)
      (x : (E.set d : SSet.{0}) _⦋l⦌),
      IsShadow (y.1 : StructuredFamily _ _ _ ⦋l⦌) (x.1 : StructuredFamily _ _ _ ⦋l⦌) →
        (F.app d).app _ x = y := fun y x h ↦
    Subtype.ext (IsShadow.eq hk (hWle _ ((F.app _).app _ x).2) (hWle _ y.2) (hF x) h)
  refine isLocal_of_collar_extensions hE hW F (app_pull_of_isShadow hk hE hWle hW F hF)
    (fun d y ↦ ?_) fun d l y C r x hC hnb hfix hface hmem hag ↦ ?_
  · obtain ⟨ω, hω⟩ := hpoint y
    obtain ⟨x, hx, -⟩ := hfam y ω hω
    exact ⟨x, heq y x hx⟩
  · obtain ⟨ω, hω, hrec⟩ := hext l y C r x hC hnb hfix (fun j ↦ hface j ▸ hF (x j))
      (fun j s ↦ hmem j s ▸ hF _) hag
    obtain ⟨x', hx', hrec'⟩ := hfam y ω hω
    refine ⟨x', heq y x' hx', fun j ↦ ?_⟩
    rw [← (Stage.fieldPullbacks (collarType X)).pull_map]
    refine eq_of_isShadow_of_isRecordedBy
      (hx'.pullField (b := ⦋l⦌) (TopologicalSimplex.map (SimplexCategory.δ j))) ?_
      (hrec'.pullField (b := ⦋l⦌) (TopologicalSimplex.map (SimplexCategory.δ j))) (hrec j)
      (hEle _ (hE.pull _ x'.2)).2 (hEle _ (x j).2).2
      (hEle _ (hE.pull _ x'.2)).1 (hEle _ (x j).2).1
    have h := hF (x j)
    rw [hface j, ← (Stage.fieldPullbacks _).pull_map] at h
    exact h

/-- Moved lifts of a pullback lie over those of the family. -/
theorem mem_movedLift_of_pullField
    {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) {β : Fin m} {c : ℕ}
    {z : Point n b.len × ((Fin n → Bordism.Ambient n) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ movedLift (DimensionOne.pullField u σ) β c) :
    ((z.1.1, u z.1.2), z.2) ∈ movedLift σ β c := by
  classical
  obtain ⟨zS, hS, hc, h₁, h₂⟩ := hz
  obtain ⟨-, β', hβ', h⟩ := (mem_liftStrata_pullback_iff (σ := σ)
    (τ := DimensionOne.pullField u σ) (c := u)
    (S := fun γ ↦ Finset.univ.filter fun β ↦ some β = some γ)
    (fun γ p ↦ by simp only [(isPartRestriction_pullField σ u).part γ p, Finset.mem_filter,
      Finset.mem_univ, true_and])
    (fun p hp ↦ (isPartRestriction_pullField σ u).value_eq p.1 p.2 hp) β zS).1 hS
  obtain rfl : β' = β := Option.some_injective _ (Finset.mem_filter.1 hβ').2
  exact ⟨_, h, hc, by rw [h₁], h₂⟩

/-- **From collars to faces.** An identification on the parameters of a closed collar recording the
members of lifts of the faces, extended with the same walls over the boundary, records the lifts of
the faces. -/
theorem isRecordedBy_faces (hE : IsExcisionClass E) {d : Local.Index n} {l : ℕ}
    {y : ((fieldBord (classType (pointShape n k) (X.Frame (Fin.last k).succ))).obj d) _⦋l + 1⦌}
    {C : Fin (l + 2) → Set (TopologicalSimplex (l + 1))}
    {r : ∀ j, C(C j, TopologicalSimplex l)} {x : Fin (l + 2) → (E.set d : SSet.{0}) _⦋l⦌}
    (hfix : ∀ j t, ∃ hs : TopologicalSimplex.map (SimplexCategory.δ j) t ∈ C j,
      r j ⟨_, hs⟩ = t)
    (hface : ∀ j, IsShadow (((fieldBord _).obj d).map (SimplexCategory.δ j).op y :
      StructuredFamily _ _ _ ⦋l⦌) ((x j).1 : StructuredFamily _ _ _ ⦋l⦌))
    {ω ω' : Point n (l + 1) → X.Frame (Fin.last k).succ → Walls n}
    (hω : ∀ j (s : C j), IsRecordedBy
      ((classMember hE (x j) (r j s)).1 : StructuredFamily _ _ _ ⦋0⦌) fun z ↦ ω (z.1, s.1))
    (heq : ∀ β c, ∀ z ∈ movedLift (y : StructuredFamily _ _ _ ⦋l + 1⦌) β c,
      (∃ j, z.1.2.1 j = 0) → ω' z.1 z.2.2 = ω z.1 z.2.2) (j : Fin (l + 2)) :
    IsRecordedBy ((x j).1 : StructuredFamily _ _ _ ⦋l⦌)
      fun z ↦ ω' (z.1, TopologicalSimplex.map (SimplexCategory.δ j) z.2) := by
  refine IsRecordedBy.of_members (hface j) (TopologicalSimplex.map (SimplexCategory.δ j))
    (fun t ↦ ?_) fun β c z hz ↦ heq β c _ (mem_movedLift_of_pullField (b := ⦋l⦌)
      (TopologicalSimplex.map (SimplexCategory.δ j)) ?_) ⟨j, ?_⟩
  · obtain ⟨hs, ht⟩ := hfix j t
    have h := hω j ⟨_, hs⟩
    rw [ht] at h
    exact h
  · rwa [← (Stage.fieldPullbacks _).pull_map] at hz
  · exact congrFun (TopologicalSimplex.map_δ_apply j z.1.2) j |>.trans
      (Fin.insertNth_apply_same (α := fun _ => ℝ) j _ _)

/-- **Locality from gluing and extension.** A map to shadows is local when identifications give
collar families, members have identifications, those of lifts of the faces glue over a closed
collar to some `P`, and what is `P` over a closed neighbourhood of the boundary extends to an
identification with the same walls over the boundary. -/
theorem isLocal_of_isShadow_of_extensions (hk : k < n) (hEle : E ≤ collarSub X)
    (hE : IsExcisionClass E)
    (hWle : W ≤ classConfigSub (pointShape n k) (X.Frame (Fin.last k).succ))
    (hW : IsExcisionClass W) (F : E.toDiagram ⟶ W.toDiagram)
    (hF : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : (E.set d : SSet.{0}).obj L),
      IsShadow (((F.app d).app L x).1 : StructuredFamily _ _ _ _) (x.1 : StructuredFamily _ _ _ _))
    (P : ∀ {d : Local.Index n} {l : ℕ}, (W.set d : SSet.{0}) _⦋l⦌ →
      (Point n l → X.Frame (Fin.last k).succ → Walls n) → Set (TopologicalSimplex l) → Prop)
    (hfam : ∀ {d : Local.Index n} {l : ℕ} (y : (W.set d : SSet.{0}) _⦋l⦌) ω,
      IsIdentification (y.1 : StructuredFamily _ _ _ ⦋l⦌) ω →
        ∃ x : (E.set d : SSet.{0}) _⦋l⦌,
          IsShadow (y.1 : StructuredFamily _ _ _ ⦋l⦌) (x.1 : StructuredFamily _ _ _ ⦋l⦌) ∧
            IsRecordedBy (x.1 : StructuredFamily _ _ _ ⦋l⦌) ω)
    (hpoint : ∀ {d : Local.Index n} (y : (W.set d : SSet.{0}) _⦋0⦌),
      ∃ ω, IsIdentification (y.1 : StructuredFamily _ _ _ ⦋0⦌) ω)
    (hglue : ∀ {d : Local.Index n} (l : ℕ) (y : (W.set d : SSet.{0}) _⦋l + 1⦌)
      (C : Fin (l + 2) → Set (TopologicalSimplex (l + 1)))
      (r : ∀ j, C(C j, TopologicalSimplex l)) (x : Fin (l + 2) → (E.set d : SSet.{0}) _⦋l⦌),
      (∀ j, IsClosed (C j)) →
      (∀ j (s : C j), IsShadow
        ((Stage.fieldPullbacks _).pull (ContinuousMap.const (TopologicalSimplex 0) s.1) y.1 :
          StructuredFamily _ _ _ ⦋0⦌)
        ((classMember hE (x j) (r j s)).1 : StructuredFamily _ _ _ ⦋0⦌)) →
      (∀ j j' s (hs : s ∈ C j) (hs' : s ∈ C j'),
        classMember hE (x j) (r j ⟨s, hs⟩) = classMember hE (x j') (r j' ⟨s, hs'⟩)) →
      ∃ ω, P y ω (⋃ j, C j) ∧ ∀ j (s : C j), IsRecordedBy
        ((classMember hE (x j) (r j s)).1 : StructuredFamily _ _ _ ⦋0⦌) fun z ↦ ω (z.1, s.1))
    (hextend : ∀ {d : Local.Index n} (l : ℕ) (y : (W.set d : SSet.{0}) _⦋l + 1⦌)
      (Q : Set (TopologicalSimplex (l + 1))) ω, IsClosed Q →
      (∀ s, (∃ j, s.1 j = 0) → Q ∈ nhds s) → P y ω Q →
      ∃ ω', IsIdentification (y.1 : StructuredFamily _ _ _ ⦋l + 1⦌) ω' ∧
        ∀ β c, ∀ z ∈ movedLift (y.1 : StructuredFamily _ _ _ ⦋l + 1⦌) β c,
          (∃ j, z.1.2.1 j = 0) → ω' z.1 z.2.2 = ω z.1 z.2.2) :
    Local.IsLocal F :=
  isLocal_of_isShadow hk hEle hE hWle hW F hF hfam hpoint
    fun l y C r x hC hnb hfix hface hmem hag ↦ by
      obtain ⟨ω, hω, hrec⟩ := hglue l y C r x hC hmem hag
      obtain ⟨ω', hω', heq⟩ := hextend l y _ ω (isClosed_iUnion_of_finite hC) hnb hω
      exact ⟨ω', hω', isRecordedBy_faces hE hfix hface hrec heq⟩

end CobordismSingularities.Collar
