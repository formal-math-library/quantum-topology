import Canon.CobordismLow.Structured.Proofs.Coproduct.Split
import Canon.CobordismLow.Structured.Proofs.Local.Evaluation
import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.CobordismLow.Structured.Proofs.One.Colour.Copies
import Canon.CobordismLow.Structured.Proofs.Semiadditive.Target

/-!
# Bordisms with finitely many colours

For discrete colours with a section `u` of the orbits and a finite set `T` of indices, the bordisms
all whose colours have index in `T` are, at `m` labels, the framed bordisms with labels the pairs of
a label and an element of `T`.

## Main definitions

* `CobordismLow.DimensionOne.colourSub hu T`: the bordisms with indices in `T`.
* `CobordismLow.DimensionOne.colourComp hu T i`: the framed part of one index.
* `CobordismLow.DimensionOne.sortColours hu T`: the sorting of the colours into labels.

## Main results

* `CobordismLow.DimensionOne.isIso_sortColours`: sorting is bijective at every index.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Coproduct (Colouring)
open CobordismLow.Coproduct.Colouring (pickLabel keepLabel)

namespace CobordismLow.DimensionOne

variable {S : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) S] [TopologicalSpace S]
  [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S]
  [DiscreteTopology S] {J : Type} {u : J → S}
  (hu : Function.Bijective fun x : (Matrix.orthogonalGroup (Fin 1) ℝ) × J ↦ x.1 • u x.2)

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}

/-- All colours of a family have index in a set. -/
def HasIndices (T : Finset J)
    (σ : StructuredFamily (fieldStructure (structureClassType 1 S)) m k a) : Prop :=
  ∀ p, colourIndex hu (TangentField.value (D := structureClassType 1 S) σ.str p) ∈ T

omit [DiscreteTopology S] in
/-- Reindexing adds no index. -/
theorem HasIndices.reindex {T : Finset J}
    {σ : StructuredFamily (fieldStructure (structureClassType 1 S)) m k b}
    (h : HasIndices hu T σ) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    HasIndices hu T (σ.reindex φ g f) :=
  fun _ ↦ h _

/-- The bordisms without compact pieces whose colours have index in a set. -/
noncomputable def colourSub (T : Finset J) :
    Local.Sub (openFieldBord (structureClassType 1 S)) :=
  Local.Sub.ofMem (fun z ↦ HasIndices hu T z.1) (fun _ _ h ↦ h.reindex hu _ _ _)
    fun _ _ _ h ↦ (h.reindex hu _ _ _).reindex hu _ _ _

variable (T : Finset J)

open scoped Classical in
/-- The indices in `T`, numbered, and one colour for all the others. -/
noncomputable def indexColouring : Colouring (structureClassType 1 S) (T.card + 1) where
  colour v := (finSuccEquiv T.card).symm
    (if h : colourIndex hu v ∈ T then some (T.equivFin ⟨_, h⟩) else none)
  continuous_colour := ((isLocallyConstant_colourIndex hu).comp fun j ↦ (finSuccEquiv T.card).symm
    (if h : j ∈ T then some (T.equivFin ⟨j, h⟩) else none)).continuous

/-- The colour of a class with index in the set. -/
theorem colour_indexColouring {v : (structureClassType 1 S).Value} (h : colourIndex hu v ∈ T) :
    (indexColouring hu T).colour v = (T.equivFin ⟨_, h⟩).succ := by
  show (finSuccEquiv T.card).symm _ = _
  rw [dif_pos h]
  rfl

/-- The colour determines the index. -/
theorem colour_indexColouring_eq_iff (v : (structureClassType 1 S).Value) (i : Fin T.card) :
    (indexColouring hu T).colour v = i.succ ↔ colourIndex hu v = (T.equivFin.symm i).1 := by
  by_cases h : colourIndex hu v ∈ T
  · rw [colour_indexColouring hu T h, Fin.succ_inj, ← Equiv.eq_symm_apply, Subtype.ext_iff]
  · show (finSuccEquiv T.card).symm _ = _ ↔ _
    rw [dif_neg h]
    exact ⟨fun e ↦ absurd e.symm (Fin.succ_ne_zero i),
      fun e ↦ absurd (e ▸ (T.equivFin.symm i).2) h⟩

omit [DiscreteTopology S] in
/-- A family with fields without compact pieces has none after a relabelling by colours. -/
theorem hasNoCompactPiece_relabel {c : ℕ} (χ : Colouring (structureClassType 1 S) c)
    {σ : StructuredFamily (fieldStructure (structureClassType 1 S)) m k b}
    (h : HasNoCompactPiece σ.family) (φ : Fin m → Fin c → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    HasNoCompactPiece (χ.relabel σ φ g f).family := by
  refine HasNoCompactPiece.reindex ?_ _ g f
  intro s
  rw [show memberAt (χ.colourFamily σ) s = memberAt σ.family s from
    congrArg (fibre · s) (χ.total_colourFamily σ)]
  exact h s

/-- The framed bordisms made of the points of one index. -/
noncomputable def colourComp (i : Fin T.card) :
    openFieldBord (structureClassType 1 S) ⟶ openBord where
  app d :=
    { app := fun L ↦ ↾fun z ↦
        ⟨framedField hu ((indexColouring hu T).relabel z.1 (keepLabel i.succ _)
            (fun _ ↦ OrderHom.id) (𝟙 L.unop)),
          hasNoCompactPiece_relabel _ z.2 _ _ _⟩
      naturality := fun L L' f ↦ by
        ext z
        exact Subtype.ext (congrArg (framedField hu) ((indexColouring hu T).relabel_comm_reindex
          z.1 (fun _ ↦ OrderHom.id) f.unop (keepLabel i.succ _) some some (keepLabel i.succ _)
          fun β t ↦ by
            simp only [keepLabel]
            split <;> rfl)) }
  naturality d d' v := by
    ext L z
    let χ := indexColouring hu T
    let q := (Bridge.toCanonGamma.map v.1).toFun
    let ρ := z.1.reindex q (fun _ ↦ OrderHom.id) (𝟙 L.unop)
    have h₁ := χ.relabel_comm_reindex ρ (fun i ↦ (v.2.unop i).toOrderHom) (𝟙 L.unop)
      (keepLabel i.succ _) some some (keepLabel i.succ _) fun β t ↦ by
        simp only [keepLabel]
        split <;> rfl
    have h₂ := χ.relabel_comm_reindex z.1 (fun _ ↦ OrderHom.id) (𝟙 L.unop)
      (keepLabel i.succ _) q q (keepLabel i.succ _) fun β t ↦ by
        simp only [keepLabel]
        split <;> cases h : q β <;> simp [h]
    exact Subtype.ext (congrArg (framedField hu) (h₁.trans (congrArg
      (fun ρ ↦ StructuredFamily.reindex ρ some (fun i ↦ (v.2.unop i).toOrderHom) (𝟙 L.unop)) h₂)))

/-- The labels of a point in the sorting. -/
def sortLabel (m c : ℕ) (β : Fin m) (t : Fin (c + 1)) : Option (Fin (m * c)) :=
  (finSuccEquiv c t).map fun i ↦ finProdFinEquiv (β, i)

/-- Forgetting the colour of a label. -/
def forgetLabel (m c : ℕ) (j : Fin (m * c)) : Option (Fin m) :=
  some (finProdFinEquiv.symm j).1

variable (K : (Fin 1 → SimplexCategory)ᵒᵖ) (M : ℕ)

/-- The index at `M` labels and the intervals `K`. -/
abbrev labelIndex : Index := ((show SegalGamma from M), K)

/-- The map of indices picking the labels of one colour. -/
noncomputable def pickMap {c : ℕ} (i : Fin c) : labelIndex K (M * c) ⟶ labelIndex K M :=
  (Bridge.fromCanonGamma.map (pickLabel M i), 𝟙 K)

/-- The sorting of the colours into labels, at one index. -/
noncomputable def sortColours :
    (colourSub hu T).toDiagram.obj (labelIndex K M) ⟶
      openBord.obj (labelIndex K (M * T.card)) where
  app L := ↾fun z ↦
    ⟨framedField hu ((indexColouring hu T).relabel z.1.1 (sortLabel M T.card)
        (fun _ ↦ OrderHom.id) (𝟙 L.unop)),
      hasNoCompactPiece_relabel _ z.1.2 _ _ _⟩
  naturality L L' f := by
    ext z
    exact Subtype.ext (congrArg (framedField hu) ((indexColouring hu T).relabel_comm_reindex
      z.1.1 (fun _ ↦ OrderHom.id) f.unop (sortLabel M T.card) some some (sortLabel M T.card)
      fun β t ↦ by simp))

variable {T} {M}

/-- Equal framed families have equal vectors. -/
theorem vec_congr {F G : StructuredFamily (framingStructure 1) m k a} (h : F = G)
    {p : Point 1 a.len} (hp : p ∈ F.family.total) (hp' : p ∈ G.family.total) :
    Framing.vec (T := F.family.total) F.str ⟨p, hp⟩ =
      Framing.vec (T := G.family.total) G.str ⟨p, hp'⟩ := by
  subst h
  rfl

/-- In a sorted family the colour of a point is that of its label. -/
theorem colour_sorted
    (σ : StructuredFamily (fieldStructure (structureClassType 1 S)) M k a) {j : Fin (M * T.card)}
    {p : Point 1 a.len}
    (hp : p ∈ ((indexColouring hu T).relabel σ (sortLabel M T.card) (fun _ ↦ OrderHom.id)
      (𝟙 a)).family.part j) :
    (indexColouring hu T).colourAt ((indexColouring hu T).relabel σ (sortLabel M T.card)
      (fun _ ↦ OrderHom.id) (𝟙 a)) ⟨p, BordismFamily.mem_total_of_mem_part _ hp⟩ =
        (finProdFinEquiv.symm j).2.succ := by
  obtain ⟨-, β, hq, hj⟩ := ((indexColouring hu T).mem_part_relabel σ _ _ _).1 hp
  rw [Colouring.colourAt_relabel]
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hj
  rw [Equiv.symm_apply_apply]
  exact ((finSuccEquiv T.card).eq_symm_apply.2 hi).trans (finSuccEquiv_symm_some i)

/-- A framed family with sorted labels is the framing of a family with fields, the index of a
point being that of its label. -/
theorem exists_addColours (τ : StructuredFamily (framingStructure 1) (M * T.card) k a) :
    ∃ ρ : StructuredFamily (fieldStructure (structureClassType 1 S)) (M * T.card) k a,
      framedField hu ρ = τ ∧ HasIndices hu T ρ ∧
      ∀ j p (hp : p ∈ ρ.family.part j),
        (indexColouring hu T).colourAt ρ ⟨p, ρ.family.mem_total_of_mem_part hp⟩ =
          (finProdFinEquiv.symm j).2.succ := by
  let idx : Fin (M * T.card) → J := fun j ↦ (T.equivFin.symm (finProdFinEquiv.symm j).2).1
  obtain ⟨φ, hφ⟩ := τ.family.exists_tangentField_total fun j ↦
    ((TangentialStructure.ofFraming (ContinuousMap.const _ (u (idx j))) τ.str).toTangentField :
      TangentField (structureClassType 1 S) τ.family.total).pull
        (τ.family.isOpenPullback_part j)
  have hval : ∀ j p (hp : p ∈ τ.family.part j),
      φ.value ⟨p, τ.family.mem_total_of_mem_part hp⟩ =
        Quotient.mk _ (u (idx j), Framing.vec τ.str ⟨p, τ.family.mem_total_of_mem_part hp⟩) :=
    fun j p hp ↦ (hφ j p hp).trans (congrArg (fun q ↦ Quotient.mk _ (u (idx j),
      Framing.vec τ.str q)) (Subtype.ext (by simp [IsOpenPullback.toBase])))
  refine ⟨⟨τ.family, φ⟩, ?_, fun ⟨p, hp⟩ ↦ ?_, fun j p hp ↦ ?_⟩
  · refine congrArg (Sigma.mk τ.family) (Framing.ext (funext fun ⟨p, hp⟩ ↦ ?_))
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    exact (congrArg (normalVec hu) (hval j p hj)).trans (normalVec_mk hu _ _)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    rw [show colourIndex hu (φ.value ⟨p, hp⟩) = idx j from
      (congrArg (colourIndex hu) (hval j p hj)).trans (colourIndex_mk hu _ _)]
    exact (T.equivFin.symm _).2
  · exact (colour_indexColouring_eq_iff hu T _ _).2
      ((congrArg (colourIndex hu) (hval j p hp)).trans (colourIndex_mk hu _ _))

/-- Sorting is bijective at every index. -/
theorem isIso_sortColours : IsIso (sortColours hu T K M) := by
  have : ∀ L, IsIso ((sortColours hu T K M).app L) := fun L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun τ ↦ ?_⟩
    · let χ := indexColouring hu T
      let R (x : ((colourSub hu T).toDiagram.obj ((M : SegalGamma), K)).obj L) :=
        χ.relabel x.1.1 (sortLabel M T.card) (fun _ ↦ OrderHom.id) (𝟙 L.unop)
      have hR : framedField hu (R x) = framedField hu (R y) := congrArg Subtype.val e
      have hfam : (R x).family = (R y).family :=
        congrArg (fun F : StructuredFamily (framingStructure 1) _ _ _ ↦ F.family) hR
      have back : ∀ x, (R x).reindex (forgetLabel M T.card) (fun _ ↦ OrderHom.id) (𝟙 L.unop) =
          x.1.1 := fun x ↦ by
        refine ((χ.reindex_relabel _ _ _ _ _ _ _).trans ?_).trans (χ.relabel_id x.1.1)
        rw [Category.id_comp]
        refine χ.relabel_congr x.1.1 _ _ _ fun β p hp ↦ ?_
        show (sortLabel M T.card β (χ.colourAt _ _)).bind _ = some β
        rw [show χ.colourAt x.1.1 ⟨p, _⟩ = _ from colour_indexColouring hu T (x.2 ⟨p, _⟩)]
        simp only [sortLabel, finSuccEquiv_succ, Option.map_some]
        exact congrArg some (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _))
      refine Subtype.ext (Subtype.ext ((back x).symm.trans (Eq.trans ?_ (back y))))
      refine congrArg (StructuredFamily.reindex · _ _ _)
        (StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦ ?_)
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      have hj' : p ∈ (R y).family.part j := hfam ▸ hj
      refine (mk_normalVec hu _).symm.trans (Eq.trans ?_ (mk_normalVec hu _))
      refine congrArg (Quotient.mk _) (Prod.ext (congrArg u ?_) ?_)
      · exact ((colour_indexColouring_eq_iff hu T _ _).1 (colour_sorted hu x.1.1 hj)).trans
          ((colour_indexColouring_eq_iff hu T _ _).1 (colour_sorted hu y.1.1 hj')).symm
      · exact vec_congr hR hp hp'
    · obtain ⟨ρ, hρ, hT, hlab⟩ := exists_addColours hu τ.1
      have hfam : ρ.family = τ.1.family :=
        congrArg (fun F : StructuredFamily (framingStructure 1) _ _ _ ↦ F.family) hρ
      have hopen : HasNoCompactPiece ρ.family := by
        rw [hfam]
        exact τ.2
      refine ⟨⟨⟨ρ.reindex (forgetLabel M T.card) (fun _ ↦ OrderHom.id) (𝟙 L.unop),
        hopen.reindex _ _ _⟩, hT.reindex hu _ _ _⟩, Subtype.ext (Eq.trans ?_ hρ)⟩
      refine congrArg (framedField hu) (((indexColouring hu T).relabel_reindex ρ _ _ _ _ _ _).trans
        (Eq.trans ?_ ((indexColouring hu T).relabel_id ρ)))
      rw [Category.id_comp]
      refine (indexColouring hu T).relabel_congr ρ _ _ _ fun j p hp ↦ ?_
      rw [hlab j p hp]
      simp only [forgetLabel, sortLabel, finSuccEquiv_succ, Option.map_some]
      exact congrArg some (finProdFinEquiv.apply_symm_apply j)
  exact NatIso.isIso_of_isIso_app _

/-- Sorting followed by picking a colour keeps the points of that colour. -/
theorem sortColours_pickLabel (i : Fin T.card) :
    sortColours hu T K M ≫ openBord.map (pickMap K M i) =
      ((colourSub hu T).ι ≫ colourComp hu T i).app (labelIndex K M) := by
  ext L z
  let χ := indexColouring hu T
  let q := (Bridge.toCanonGamma.map (Bridge.fromCanonGamma.map (pickLabel M i))).toFun
  let ρ := χ.relabel z.1.1 (sortLabel M T.card) (fun _ ↦ OrderHom.id) (𝟙 L.unop)
  have hq : q = (pickLabel M i).toFun :=
    congrArg Canon.SegalGamma.Hom.toFun (Bridge.toCanonGamma_map_fromCanonGamma _)
  have h : (ρ.reindex q (fun _ ↦ OrderHom.id) (𝟙 L.unop)).reindex some (fun _ ↦ OrderHom.id)
      (𝟙 L.unop) = χ.relabel z.1.1 (keepLabel i.succ M) (fun _ ↦ OrderHom.id) (𝟙 L.unop) := by
    rw [StructuredFamily.reindex_id, hq]
    refine (χ.reindex_relabel _ _ _ _ _ _ _).trans ?_
    rw [Category.id_comp]
    refine χ.relabel_congr _ _ _ _ fun β p hp ↦ ?_
    rw [show χ.colourAt z.1.1 ⟨p, _⟩ = _ from colour_indexColouring hu T (z.2 ⟨p, _⟩)]
    simp only [sortLabel, keepLabel, pickLabel, finSuccEquiv_succ, Option.map_some, Fin.succ_inj]
    change (if (finProdFinEquiv.symm (finProdFinEquiv (β, _))).2 = i
      then some (finProdFinEquiv.symm (finProdFinEquiv (β, _))).1 else none) = _
    rw [Equiv.symm_apply_apply]
    exact if_congr Iff.rfl rfl rfl
  exact Subtype.ext (congrArg (framedField hu) h)

variable (T) (M)

/-- The copy of the framed bordisms at a point of the section, inside the bordisms with indices in
the set. -/
noncomputable def colourLift (j : {j // j ∈ T}) : openBord ⟶ (colourSub hu T).toDiagram :=
  Local.Sub.lift (colourι (u j.1)) _ fun _ _ ↦ (colourIndex_mk hu _ _).symm ▸ j.2

/-- The part of index `i` of the copy at a point of the section is all or nothing. -/
theorem colourLift_colourComp (j : {j // j ∈ T}) (i : Fin T.card) (d : Index) :
    (colourLift hu T j ≫ (colourSub hu T).ι ≫ colourComp hu T i).app d =
      if T.equivFin j = i then 𝟙 (openBord.obj d)
      else openBord.map ((Semiadditive.zeroMap d.1 d.1, 𝟙 d.2) : d ⟶ d) := by
  ext L z
  let χ := indexColouring hu T
  let σ := colourField (u j.1) z.1
  have hcol : ∀ p, χ.colourAt σ p = (T.equivFin j).succ := fun p ↦
    (colour_indexColouring_eq_iff hu T _ _).2 ((colourIndex_mk hu _ _).trans
      (congrArg Subtype.val (T.equivFin.symm_apply_apply j).symm))
  have hrel : χ.relabel σ (keepLabel i.succ _) (fun _ ↦ OrderHom.id) (𝟙 L.unop) =
      σ.reindex (fun β ↦ if T.equivFin j = i then some β else none) (fun _ ↦ OrderHom.id)
        (𝟙 L.unop) := by
    rw [← χ.relabel_eq_reindex]
    exact χ.relabel_congr σ _ _ _ fun β p hp ↦ by simp only [keepLabel, hcol, Fin.succ_inj]
  have hback : framedField hu σ = z.1 := framedField_colourField hu j.1 z.1
  by_cases h : T.equivFin j = i
  · rw [if_pos h]
    refine Subtype.ext ((congrArg (framedField hu) (hrel.trans ?_)).trans hback)
    simp only [if_pos h]
    exact StructuredFamily.reindex_id _
  · rw [if_neg h]
    let q := (Bridge.toCanonGamma.map (Semiadditive.zeroMap d.1 d.1)).toFun
    have hq : q = fun _ ↦ none := funext fun β ↦ rfl
    have hh : σ.reindex (fun β ↦ if T.equivFin j = i then some β else none)
        (fun _ ↦ OrderHom.id) (𝟙 L.unop) = (σ.reindex q (fun _ ↦ OrderHom.id) (𝟙 L.unop)).reindex
          some (fun _ ↦ OrderHom.id) (𝟙 L.unop) := by
      simp only [if_neg h]
      rw [StructuredFamily.reindex_id, hq]
    exact Subtype.ext ((congrArg (framedField hu) (hrel.trans hh)).trans
      (congrArg (fun w : StructuredFamily (framingStructure 1) _ _ _ ↦ StructuredFamily.reindex
        (StructuredFamily.reindex w q (fun _ ↦ OrderHom.id) (𝟙 L.unop)) some
          (fun _ ↦ OrderHom.id) (𝟙 L.unop)) hback))

/-- A map into a power of a diagram, by its components. -/
noncomputable def powerLift {ι : Type} {W F : Diagram}
    (h : ι → (W ⟶ F)) : W ⟶ Semiadditive.prodDiagram fun _ : ι ↦ F where
  app d := Limits.Pi.lift fun j ↦ (h j).app d
  naturality d d' f := Limits.Pi.hom_ext _ _ fun j ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.lift_π _ j)).trans
      (((h j).naturality f).trans ?_))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((Semiadditive.prodProj (fun _ : ι ↦ F) j).naturality f)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Limits.Pi.lift_π (fun i ↦ (h i).app d) j))))).symm

/-- The projections of a map into a power. -/
theorem powerLift_prodProj {ι : Type} {W F : Diagram}
    (h : ι → (W ⟶ F)) (j : ι) : powerLift h ≫ Semiadditive.prodProj (fun _ : ι ↦ F) j = h j :=
  NatTrans.ext (funext fun d ↦ Limits.Pi.lift_π (fun i ↦ (h i).app d) j)

/-- The parts of the indices in the set, as a map into the product. -/
noncomputable def colourSplit :
    (colourSub hu T).toDiagram ⟶ Semiadditive.prodDiagram fun _ : {j // j ∈ T} ↦ openBord :=
  powerLift fun j : {j // j ∈ T} ↦ (colourSub hu T).ι ≫ colourComp hu T (T.equivFin j)

/-- The projections of the splitting. -/
theorem colourSplit_prodProj (j : {j // j ∈ T}) :
    colourSplit hu T ≫ Semiadditive.prodProj _ j =
      (colourSub hu T).ι ≫ colourComp hu T (T.equivFin j) :=
  powerLift_prodProj _ j

end CobordismLow.DimensionOne
