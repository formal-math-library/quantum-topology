import Canon.CobordismLow.Structured.Proofs.Cuts.InsertField
import Canon.CobordismLow.Structured.Proofs.Stage.Piece

/-!
# The stage for bordisms with fields

Let a subdiagram `Y` of bordisms with fields be hereditary from the direction `i` on.  A chain of
cuts in that direction is valid on a family when the cuts are placed among its intervals and
regular on it and every slab between neighbouring cuts satisfies the condition of `Y`.  `Y`
includes locally in the families which have a valid chain near each parameter, and these form a
subdiagram hereditary from the next direction on.

## Main definitions

* `CobordismLow.Stage.validMarking Y i`, `CobordismLow.Stage.nextStage Y i`.
* `CobordismLow.Stage.insertionSystem`: insertion of valid chains.

## Main results

* `CobordismLow.Stage.isLocal_le_nextStage`: the stage is local.
* `CobordismLow.Stage.isHereditary_nextStage`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open CobordismLow.Cuts (CutChain)

noncomputable section

namespace CobordismLow.Stage

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {σ : StructuredFamily (fieldStructure D) m k a}
  {τ : StructuredFamily (fieldStructure D) m' k' b}
  {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}

/-- A regular cut stays regular on a piece. -/
theorem IsPiece.isRegularCut {j : ℕ} (h : IsPiece j σ τ c) {i : Fin n} {q : ℚ × ℚ}
    (hq : Cuts.IsRegularCut σ.family i q) : Cuts.IsRegularCut τ.family i q := fun p hp hc ↦ by
  rw [h.verticalTangent_eq hp]
  exact hq (p.1, c p.2) (h.mem_total p hp) hc

variable (Y : Local.Sub (fieldBord D)) (i : Fin n)

/-- A chain of cuts in the direction `i` is valid: placed, regular and with slabs in `Y`. -/
def IsValidChain (σ : StructuredFamily (fieldStructure D) m k a) (S : CutChain) : Prop :=
  Cuts.IsValid (Cuts.IsRegularCut σ.family i) (slabCondition Y i σ) (σ.family.intervals i) S

variable {Y i}

/-- Pieces with pulled back intervals in the direction keep a chain valid. -/
theorem IsValidChain.piece {S : CutChain} (hS : IsValidChain Y i σ S) (h : IsPiece i σ τ c)
    {θ : Fin (k' i + 1) →o Fin (k i + 1)}
    (hθ : Cuts.IsPullback (σ.family.intervals i) (τ.family.intervals i) c θ) :
    IsValidChain Y i τ S :=
  Cuts.IsValid.pullback hS hθ (fun _ hq ↦ h.isRegularCut hq) fun _ _ hP ↦ h.slabCondition hP

/-- Pieces from the next direction on keep a chain valid. -/
theorem IsValidChain.piece_succ {S : CutChain} (hS : IsValidChain Y i σ S)
    (h : IsPiece ((i : ℕ) + 1) σ τ c) : IsValidChain Y i τ S := by
  obtain ⟨θ, hθ⟩ := h.pullback i (Nat.lt_succ_self _)
  exact hS.piece (h.mono (Nat.le_succ _)) hθ

/-- The maps of the diagram keep a chain valid. -/
theorem IsValidChain.map {d d' : Local.Index n} (f : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord D).obj d).obj L} {S : CutChain}
    (hS : IsValidChain Y i (σ : StructuredFamily (fieldStructure D) _ _ _) S) :
    IsValidChain Y i
      (((fieldBord D).map f).app L σ : StructuredFamily (fieldStructure D) _ _ _) S :=
  hS.piece_succ (isPiece_map _ f σ)

variable (Y i)

/-- The valid chains, as a stable marking. -/
def validMarking : Local.StableMarking (fieldBord D) CutChain where
  Holds σ S := IsValidChain Y i (σ : StructuredFamily (fieldStructure D) _ _ _) S
  pull f _ _ h := h.piece_succ (isPiece_simplicial _ f _)
  map f _ _ _ h := h.map f

/-- The valid chains on families whose neighbouring intervals already span slabs in `Y`. -/
def slabMarking : Local.Marking (fieldBord D) CutChain where
  Holds {d _} σ S := (validMarking Y i).Holds σ S ∧
    ∀ x y : Fin ((d.2.unop i).len + 1), x ≤ y → (y : ℕ) ≤ x + 1 →
      slabCondition Y i (σ : StructuredFamily (fieldStructure D) _ _ _)
        (((StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals
          i).lo x)
        (((StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals
          i).hi y)
  pull f _ _ h := ⟨(validMarking Y i).pull f h.1,
    fun x y hx hy ↦ (isPiece_simplicial _ f _).slabCondition (h.2 x y hx hy)⟩

section Insert

variable {Y i} {d d' d'' : Local.Index n} {L : SimplexCategoryᵒᵖ} {S S' S'' : CutChain}
  {σ : ((fieldBord D).obj d).obj L} {σ' : ((fieldBord D).obj d').obj L}
  {σ'' : ((fieldBord D).obj d'').obj L}

/-- A valid chain may be inserted. -/
theorem IsValidChain.isInsertable {σ : StructuredFamily (fieldStructure D) m k a}
    (h : IsValidChain Y i σ S) : Cuts.IsInsertable σ.family (Cuts.single i S) :=
  Cuts.isInsertable_single h.placed h.regular

/-- The index of a family with a chain inserted in the direction `i`. -/
abbrev insertIdx (i : Fin n) (σ : ((fieldBord D).obj d).obj L) (S : CutChain) : Local.Index n :=
  (d.1, op fun j ↦ SimplexCategory.mk (Cuts.insertLevel
    (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)) (Cuts.single i S) j))

/-- A family with a valid chain inserted. -/
def insertFam (h : (validMarking Y i).Holds σ S) :
    ((fieldBord D).obj (insertIdx i σ S)).obj L :=
  Cuts.insertField (σ : StructuredFamily (fieldStructure D) _ _ _) h.isInsertable

/-- The insertion is a piece of the family from the direction on. -/
theorem isPiece_insertFam (h : (validMarking Y i).Holds σ S) :
    IsPiece i (σ : StructuredFamily (fieldStructure D) _ _ _)
      (insertFam h : StructuredFamily (fieldStructure D) _ _ _) (ContinuousMap.id _) where
  mem_total _ hp := hp
  eventually _ _ := Filter.Eventually.of_forall fun _ hq ↦ hq
  value_eq _ _ := rfl
  pullback j hj := by
    have hne : j ≠ i := fun e ↦ absurd hj (e ▸ lt_irrefl _)
    let I := (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j
    have hin : ∀ q, q ∉ Cuts.insideCuts I (Cuts.single i S j) := fun q hq ↦
      hne (Cuts.mem_single.1 (Cuts.mem_insideCuts.1 hq).1).1
    let e := Cuts.insertEnum I (Cuts.single i S j)
    have he : ∀ x, ∃ y, e x = Sum.inl y := fun x ↦ by
      rcases e x with y | q
      exacts [⟨y, rfl⟩, absurd q.2 (hin q.1)]
    choose θ hθ using he
    refine ⟨⟨θ, fun x x' hx ↦ ?_⟩, fun x s ↦ ?_⟩
    · have := Cuts.slotKey_insertEnum_le.2 hx
      change Cuts.slotKey (e x) ≤ Cuts.slotKey (e x') at this
      rw [hθ, hθ] at this
      exact Cuts.slotKey_inl_le.1 this
    · change Cuts.slotLo (e x) s = I.lo (θ x) s ∧ Cuts.slotHi (e x) s = I.hi (θ x) s
      rw [hθ]
      exact ⟨rfl, rfl⟩
  span j s := by
    have h₀ := Cuts.isPullback_insertDelete (h.isInsertable.placed j) 0 s
    have h₁ := Cuts.isPullback_insertDelete (h.isInsertable.placed j) (Fin.last _) s
    rw [Cuts.insertDelete_zero] at h₀
    rw [Cuts.insertDelete_last] at h₁
    exact ⟨h₀.1.le, h₁.2.ge⟩

/-- After insertion the chain is valid and the neighbouring intervals span slabs in `Y`. -/
theorem slabMarking_insertFam (h : (validMarking Y i).Holds σ S) :
    (slabMarking Y i).Holds (insertFam h) S := by
  let I := (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals i
  have key : ∀ {T : CutChain}, T = S → ∀ hT : Cuts.IsPlacedChain I T,
      Cuts.IsValid
        (Cuts.IsRegularCut (StructuredFamily.family
          (σ : StructuredFamily (fieldStructure D) _ _ _)) i)
        (slabCondition Y i (σ : StructuredFamily (fieldStructure D) _ _ _))
        (Cuts.insertedFamily hT) S ∧
      ∀ x y : Fin (Cuts.insertCount I T + 1), x ≤ y → (y : ℕ) ≤ x + 1 →
        slabCondition Y i (σ : StructuredFamily (fieldStructure D) _ _ _)
          ((Cuts.insertedFamily hT).lo x) ((Cuts.insertedFamily hT).hi y) := by
    rintro _ rfl hT
    exact ⟨h.insertedFamily, fun x y hx hy ↦ h.fine.neighbours hT hx hy⟩
  obtain ⟨hv, hs⟩ := key (Cuts.single_self i S) (h.isInsertable.placed i)
  refine ⟨⟨hv.placed, fun q hq ↦ (isPiece_insertFam h).isRegularCut (hv.regular q hq),
    fun u v huv hb ↦ (isPiece_insertFam h).slabCondition (hv.fine u v huv hb)⟩,
    fun x y hx hy ↦ (isPiece_insertFam h).slabCondition (hs x y hx hy)⟩

/-- Deleting the inserted cuts. -/
def deleteHom (σ : ((fieldBord D).obj d).obj L) (i : Fin n) (S : CutChain) :
    insertIdx i σ S ⟶ d :=
  (𝟙 d.1, Quiver.Hom.op fun j ↦ SimplexCategory.Hom.mk (Cuts.deleteMap
    (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _))
    (Cuts.single i S) j))

/-- Deleting the cuts gives back the family. -/
theorem map_deleteHom (h : (validMarking Y i).Holds σ S) :
    ((fieldBord D).map (deleteHom σ i S)).app L (insertFam h) = σ := by
  refine (fieldBord_map_apply _ _).trans ?_
  refine Eq.trans ?_ (Cuts.insertField_reindex_delete _ h.isInsertable)
  have e : (Bridge.toCanonGamma.map (deleteHom σ i S).1).toFun = some :=
    congrArg Canon.SegalGamma.Hom.toFun (Bridge.toCanonGamma.map_id d.1)
  rw [e]
  rfl

/-- The intervals of an image are pulled back. -/
theorem isPullback_map (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ') (j : Fin n) :
    Cuts.IsPullback
      ((StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j)
      ((StructuredFamily.family (σ' : StructuredFamily (fieldStructure D) _ _ _)).intervals j)
      id (u.2.unop j).toOrderHom := by
  rw [fieldBord_map_apply] at e
  subst e
  intro x s
  have := Cuts.isPullback_intervals_reindex
    (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _))
    (Bridge.toCanonGamma.map u.1).toFun (fun j ↦ (u.2.unop j).toOrderHom) (𝟙 L.unop) j x s
  simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply] at this
  exact this

/-- The map of indices between insertions. -/
def insertHom (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ')
    (h : (validMarking Y i).Holds σ S) (hS : S ≤ S') : insertIdx i σ S ⟶ insertIdx i σ' S' :=
  (u.1, Quiver.Hom.op fun j ↦ SimplexCategory.Hom.mk
    (Cuts.insertedMap (isPullback_map u e) h.isInsertable (Cuts.single_subset hS) j))

/-- The maps between insertions carry one to the other. -/
theorem map_insertHom (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ')
    (h : (validMarking Y i).Holds σ S) (h' : (validMarking Y i).Holds σ' S') (hS : S ≤ S') :
    ((fieldBord D).map (insertHom u e h hS)).app L (insertFam h) = insertFam h' := by
  refine (fieldBord_map_apply _ _).trans ?_
  have e' := (fieldBord_map_apply u σ).symm.trans e
  subst e'
  exact Cuts.insertField_reindex _ h.isInsertable _ _ (𝟙 L.unop) h'.isInsertable
    (Cuts.single_subset hS)

/-- Deleting is natural. -/
theorem insertHom_deleteHom (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ')
    (h : (validMarking Y i).Holds σ S) (hS : S ≤ S') :
    insertHom u e h hS ≫ deleteHom σ' i S' = deleteHom σ i S ≫ u :=
  Prod.ext (show u.1 ≫ 𝟙 d'.1 = 𝟙 d.1 ≫ u.1 by simp)
    (Quiver.Hom.unop_inj (funext fun j ↦ SimplexCategory.Hom.ext _ _
      (Cuts.insertedMap_comp_deleteMap (isPullback_map u e) h.isInsertable
        (Cuts.single_subset hS) j)))

/-- The identity induces the identity. -/
theorem insertHom_id (e : ((fieldBord D).map (𝟙 d)).app L σ = σ)
    (h : (validMarking Y i).Holds σ S) : insertHom (𝟙 d) e h le_rfl = 𝟙 _ :=
  Prod.ext (show (𝟙 d.1) = 𝟙 d.1 from rfl)
    (Quiver.Hom.unop_inj (funext fun j ↦ SimplexCategory.Hom.ext _ _
      (Cuts.insertMap_id (h.isInsertable.placed j) (isPullback_map (𝟙 d) e j))))

/-- Composites induce composites. -/
theorem insertHom_comp (u : d ⟶ d') (e : ((fieldBord D).map u).app L σ = σ') (v : d' ⟶ d'')
    (e' : ((fieldBord D).map v).app L σ' = σ'')
    (e'' : ((fieldBord D).map (u ≫ v)).app L σ = σ'') (h : (validMarking Y i).Holds σ S)
    (h' : (validMarking Y i).Holds σ' S') (hS : S ≤ S') (hS' : S' ≤ S'') :
    insertHom u e h hS ≫ insertHom v e' h' hS' = insertHom (u ≫ v) e'' h (hS.trans hS') :=
  Prod.ext (show u.1 ≫ v.1 = u.1 ≫ v.1 from rfl)
    (Quiver.Hom.unop_inj (funext fun j ↦ SimplexCategory.Hom.ext _ _
      (Cuts.insertMap_comp (isPullback_map u e j) (h.isInsertable.placed j)
        (h'.isInsertable.placed j) (Cuts.single_subset hS j) (isPullback_map v e' j)
        (Cuts.single_subset hS' j) (isPullback_map (u ≫ v) e'' j))))

variable (Y i) in
/-- Insertion of valid chains. -/
def insertionSystem : Local.InsertionSystem (slabMarking Y i) (validMarking Y i) where
  holds h := h.1
  idx {_ _ σ S} _ := insertIdx i σ S
  fam h := insertFam h
  source h := slabMarking_insertFam h
  delete {_ _ σ S} _ := deleteHom σ i S
  map_delete h := map_deleteHom h
  hom u e h _ hS := insertHom u e h hS
  map_hom u e h h' hS := map_insertHom u e h h' hS
  hom_delete u e h _ hS := insertHom_deleteHom u e h hS
  hom_id e h := insertHom_id e h
  hom_comp u e v e' e'' h h' _ hS hS' := insertHom_comp u e v e' e'' h h' hS hS'

end Insert

/-- The families which have a valid chain near each parameter. -/
def nextStage : Local.Sub (fieldBord D) :=
  Local.locallyMarked (validMarking Y i) (fieldPullbacks D)

variable {Y i}

/-- Valid chains stay valid along continuous maps of parameters. -/
theorem validMarking_pull {d : Local.Index n} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    {σ : ((fieldBord D).obj d) _⦋l⦌} {S : CutChain} (h : (validMarking Y i).Holds σ S) :
    (validMarking Y i).Holds ((fieldPullbacks D).pull u σ) S :=
  IsValidChain.piece_succ h (isPiece_pullField _ _ u)

/-- The next stage is hereditary from the next direction on. -/
theorem isHereditary_nextStage : IsHereditary (nextStage Y i) ((i : ℕ) + 1) := by
  intro d d' L L' σ τ c h hσ x
  obtain ⟨S, O, hO, hx, hS⟩ := hσ (c x)
  refine ⟨S, c ⁻¹' O, hO.preimage c.continuous, hx, fun {l} u hu ↦ ?_⟩
  have hcu : range (c.comp u) ⊆ O := by
    rintro _ ⟨y, rfl⟩
    exact hu ⟨y, rfl⟩
  exact IsValidChain.piece_succ (hS (c.comp u) hcu) (h.pullField u)

variable (hY : IsHereditary Y i)

include hY in
/-- A member of `Y` has the chain without cuts valid, and spans slabs in `Y`. -/
theorem slabMarking_empty {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord D).obj d).obj L} (h : Y.Mem σ) :
    (slabMarking Y i).Holds σ Cuts.CutChain.empty :=
  ⟨⟨fun q hq ↦ absurd hq (Finset.notMem_empty q), fun q hq ↦ absurd hq (Finset.notMem_empty q),
    fun _ _ _ _ ↦ hY.slabCondition h _ _⟩, fun _ _ _ _ ↦ hY.slabCondition h _ _⟩

/-- A map whose span in the direction is a unit interval carries marked families into `Y`. -/
theorem mem_of_slabMarking {r : ℕ} {q : Fin n → SimplexCategory} {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord D).obj (Local.Index.mk r q)).obj L} {S : CutChain}
    (h : (slabMarking Y i).Holds σ S) (f : Local.Index.mk r q ⟶ d)
    (hf : (Local.vertexMap f i (Fin.last _)).val ≤ (Local.vertexMap f i 0).val + 1) :
    Y.Mem (((fieldBord D).map f).app L σ) := by
  refine h.2 (Local.vertexMap f i 0) (Local.vertexMap f i (Fin.last _))
    ((Local.vertexMap f i).monotone (Fin.zero_le _)) hf _ (ContinuousMap.id _) (isPiece_map _ f σ)
    fun s ↦ ?_
  rw [fieldBord_map_apply]
  have e : Canon.TopologicalSimplex.map (𝟙 L.unop) s = s := by
    simp [Canon.TopologicalSimplex.map_id]
  exact ⟨(congrArg (((StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo _) e).ge,
    (congrArg (((StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi _) e).le⟩

include hY in
/-- The stage contains `Y`. -/
theorem le_nextStage : Y ≤ nextStage Y i :=
  Local.le_locallyMarked_of_top (insertionSystem Y i) (fieldPullbacks D) Y Cuts.CutChain.empty
    (slabMarking_empty hY) validMarking_pull

/-- Stage locality: a hereditary subdiagram includes locally in the families which have a valid
chain of cuts near each parameter. -/
theorem isLocal_le_nextStage : Local.IsLocal (Local.Sub.homOfLE (le_nextStage hY)) :=
  Local.isLocal_le_locallyMarked (insertionSystem Y i) (fieldPullbacks D) Y Cuts.CutChain.empty
    (fun S ↦ Finset.empty_subset S.cuts) (slabMarking_empty hY)
    (fun _ x ↦ Local.isLocal_imageSub hY.isSpanMonotone mem_of_slabMarking x) validMarking_pull
    fun _ S hS ↦ Cuts.isContractible_nerve_valid
      (fun _ hq _ _ hq₂ ↦ hq.mono le_rfl hq₂) (isSpanMonotone_slabCondition _) ⟨S, hS⟩

end CobordismLow.Stage
