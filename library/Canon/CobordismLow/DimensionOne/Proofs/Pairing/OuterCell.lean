import Canon.CobordismLow.DimensionOne.Proofs.Pairing.InnerStep
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal

/-!
# Outer cells over a universal pairing

A pairing datum is a map out of the outer cell of least dimension: two objects `x`, `W` and an
arrow from their fold to an object `V`.  It is universal when over it the cell of the next
dimension is determined by its boundary: for every object `W'` and arrow from the fold of `x`,
`W'` to `V` the factorisations through the datum are contractible.

Then every outer cell is determined by its boundary over boundaries whose strand is degenerate
and whose last edge is a universal pairing: the cone lemma applies, the inner steps being local
and each edge into the last vertex being a copy of the cell of the universal property.

## Main definitions

* `CobordismLow.DimensionOne.collapse`: the collapse of a shape to the pairing datum.
* `CobordismLow.DimensionOne.IsUniversalPairing`: universality of a pairing datum.

## Main results

* `CobordismLow.DimensionOne.rlp_restrict_outerCell`: restriction of outer cells to their
  boundaries is a trivial fibration over boundaries on universal pairings.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {n : ℕ} {G : Diagram}

/-- All vertices but the apex go to the source. -/
def collapseVertices (n : ℕ) : Fin (n + 1 + 1) →o Fin (0 + 1 + 1) :=
  ⟨fun i ↦ if i = Fin.last (n + 1) then 1 else 0, fun i j h ↦ by
    dsimp only
    by_cases hi : i = Fin.last (n + 1)
    · rw [if_pos hi, if_pos (le_antisymm (Fin.le_last j) (hi ▸ h))]
    · rw [if_neg hi]
      exact Fin.zero_le _⟩

/-- Only the apex goes to the target. -/
theorem eq_last_of_collapseVertices {j : Fin (n + 1 + 1)}
    (h : collapseVertices n j = Fin.last (0 + 1)) : j = Fin.last (n + 1) := by
  by_contra hj
  exact absurd ((if_neg hj).symm.trans h) (by decide)

/-- The collapse of a shape onto the pairing datum. -/
def collapse (n : ℕ) (A : LowerSet (Finset (Fin (n + 1)))) :
    (outerPart n A).toDiagram ⟶ (outerCell 0).toDiagram :=
  Sub.restrictMap (vertexPull (collapseVertices n)) _ _ <| Sub.mapsInto_of_le
    (outerPart_le_preimage (fun _ ↦ eq_last_of_collapseVertices)
      (fun _ _ ↦ LowerSet.mem_Iic_iff.2 (Finset.subset_univ _)) (if_pos rfl))

/-- The data at the last vertex given by a pairing datum with degenerate strand. -/
noncomputable abbrev baseData (n : ℕ) (p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌) :
    (Δ[0] : SSet.{0}) ⟶ mapSpace (outerBase n).toDiagram G :=
  SSet.const ((mapSpace.precomp (collapse n _) G).app _ p)

/-- A pairing datum is universal when over it the cell of the next dimension is determined by
its boundary. -/
def IsUniversalPairing (p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌) : Prop :=
  ExtendsOver (isShape_outerPart 1) (baseData 1 p) (LowerSet.Iio Finset.univ)
    (LowerSet.Iic Finset.univ)

section Edge

variable (a : Fin (n + 1)) (ha : a ≠ Fin.last n)

/-- An edge into the last vertex with the apex. -/
def edgeVertices : Fin (1 + 1 + 1) →o Fin (n + 1 + 1) :=
  ⟨![a.castSucc, (Fin.last n).castSucc, Fin.last (n + 1)], Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i
    · exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a)
    · exact Fin.le_last _⟩

include ha

/-- The edge has three vertices. -/
theorem injective_edgeVertices : Function.Injective (edgeVertices a) := by
  refine StrictMono.injective (Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_)
  fin_cases i
  · exact Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last a) ha)
  · exact Fin.castSucc_lt_last _

/-- Only the apex of the edge goes to the apex. -/
theorem eq_last_of_edgeVertices {j : Fin (1 + 1 + 1)}
    (h : edgeVertices a j = Fin.last (n + 1)) : j = Fin.last (1 + 1) :=
  injective_edgeVertices a ha (h.trans (rfl : Fin.last (n + 1) = edgeVertices a (Fin.last _)))

/-- A simplex of the edge all of whose image lies over the ends lies over a proper part. -/
theorem inter_preimage_ends_le :
    Sub.inter (outerPart 1 (LowerSet.Iic Finset.univ))
      (Sub.preimage (vertexPull (edgeVertices a))
        (outerPart n (LowerSet.Iic {a} ⊔ LowerSet.Iic {Fin.last n}))) ≤
      outerPart 1 (LowerSet.Iio Finset.univ) := fun d l y hy ↦ by
  let e := edgeVertices a
  obtain ⟨hy, hy'⟩ := hy
  refine ⟨hy.1, (mem_outerPart.1 hy').2.imp id ?_⟩
  rintro (he | he)
  · refine Or.inl (Finset.eq_empty_of_forall_notMem fun j hj ↦ Finset.notMem_empty
      (![a, Fin.last n] j) (he ▸ mem_elementSpan_vertexPull hj ?_))
    fin_cases j <;> rfl
  · refine Or.inr (LowerSet.mem_Iio_iff.2 (lt_of_le_of_ne (Finset.subset_univ _) fun hu ↦ ?_))
    have ha' := mem_elementSpan_vertexPull (e := e) (z := y) (j := 0)
      (hu ▸ Finset.mem_univ _) (i := a) rfl
    have hl' := mem_elementSpan_vertexPull (e := e) (z := y) (j := 1)
      (hu ▸ Finset.mem_univ _) (i := Fin.last n) rfl
    rcases LowerSet.mem_sup_iff.1 he with he | he <;> have he := LowerSet.mem_Iic_iff.1 he
    · exact ha (Finset.mem_singleton.1 (he hl')).symm
    · exact ha (Finset.mem_singleton.1 (he ha'))

/-- A simplex over the edge lies over its ends or is the image of a simplex of the edge. -/
theorem mem_ends_or_exists_vertexPull {d : Index} {l : SimplexCategoryᵒᵖ}
    (z : ((outerAmbient n).obj d).obj l)
    (hz : (outerPart n (LowerSet.Iic {a, Fin.last n})).Mem z) :
    (outerPart n (LowerSet.Iic {a} ⊔ LowerSet.Iic {Fin.last n})).Mem z ∨
      ∃ y, (outerPart 1 (LowerSet.Iic Finset.univ)).Mem y ∧
        ((vertexPull (edgeVertices a)).app d).app l y = z := by
  let e := edgeVertices a
  obtain ⟨houter, hrest⟩ := mem_outerPart.1 hz
  rcases hrest with hk | he | he
  · exact Or.inl ⟨houter, Or.inl hk⟩
  · exact Or.inl ⟨houter, Or.inr (Or.inl he)⟩
  · obtain ⟨y, rfl⟩ := exists_vertexPull_eq (e := e) (injective_edgeVertices a ha)
      (z := z) fun x ↦ by
        by_cases hx : elementVertices z x = Fin.last (n + 1)
        · exact ⟨Fin.last _, hx.symm⟩
        · have := LowerSet.mem_Iic_iff.1 he (Finset.mem_filter.2
            ⟨Finset.mem_univ ((elementVertices z x).castPred hx), x,
              (Fin.castSucc_castPred _ hx).symm⟩)
          rcases Finset.mem_insert.1 this with h | h
          · exact ⟨0, (congrArg Fin.castSucc h).symm.trans (Fin.castSucc_castPred _ hx)⟩
          · exact ⟨1, (congrArg Fin.castSucc (Finset.mem_singleton.1 h)).symm.trans
              (Fin.castSucc_castPred _ hx)⟩
    refine Or.inr ⟨y, ⟨fun x hx ↦ houter x ?_, Or.inr (Or.inr (Finset.subset_univ _))⟩, rfl⟩
    rw [elementVertices_vertexPull, hx]
    rfl

omit ha in
/-- The data at the last vertex restrict to those of the edge. -/
theorem baseData_precomp_edge (p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌)
    (h : outerPart 1 (LowerSet.Iic {Fin.last 1}) ≤
      Sub.preimage (vertexPull (edgeVertices a)) (outerBase n)) :
    baseData n p ≫ mapSpace.precomp
        (Sub.restrictMap (vertexPull (edgeVertices a)) _ _ (Sub.mapsInto_of_le h)) G =
      baseData 1 p := by
  let e := edgeVertices a
  rw [baseData, SSet.const_comp]
  refine congrArg SSet.const ?_
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Canon.mapSpace.precomp_comp]
  refine congrArg (fun t ↦ (mapSpace.precomp t G).app _ p) (NatTrans.ext (funext fun d ↦
    NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext ?_)))
  have hc : ∀ j, collapseVertices n (e j) = collapseVertices 1 j := fun j ↦ by
    fin_cases j
    · exact (if_neg (Fin.castSucc_ne_last a)).trans rfl
    · exact (if_neg (Fin.castSucc_ne_last _)).trans rfl
    · exact (if_pos rfl).trans rfl
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  · exact rfl
  · obtain rfl := Subsingleton.elim i 0
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ hc _))

/-- An edge into the last vertex is determined by its ends over a universal pairing. -/
theorem IsUniversalPairing.extendsOver_edge {p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌}
    (hp : IsUniversalPairing p) :
    ExtendsOver (isShape_outerPart n) (baseData n p)
      (LowerSet.Iic {a} ⊔ LowerSet.Iic {Fin.last n}) (LowerSet.Iic {a, Fin.last n}) := by
  classical
  let e := edgeVertices a
  let φ := vertexPull e
  let A : LowerSet (Finset (Fin (n + 1))) := LowerSet.Iic {a} ⊔ LowerSet.Iic {Fin.last n}
  let B : LowerSet (Finset (Fin (n + 1))) := LowerSet.Iic {a, Fin.last n}
  obtain ⟨hA₁, h₁, hh⟩ := hp
  have hAB : A ≤ B := sup_le (fun U hU ↦ LowerSet.mem_Iic_iff.2
      ((LowerSet.mem_Iic_iff.1 hU).trans (by simp)))
    (fun U hU ↦ LowerSet.mem_Iic_iff.2 ((LowerSet.mem_Iic_iff.1 hU).trans (by simp)))
  have himage : ∀ (U : Finset (Fin (1 + 1))) (V : Finset (Fin (n + 1))),
      (∀ j ∈ U, ![a, Fin.last n] j ∈ V) →
        (Finset.univ.filter fun i : Fin (n + 1) ↦ ∃ j ∈ U, e j.castSucc = i.castSucc) ≤ V := by
    intro U V hV i hi
    obtain ⟨j, hj, hij⟩ := (Finset.mem_filter.1 hi).2
    have hij' : ![a, Fin.last n] j = i := by
      refine Fin.castSucc_injective _ (Eq.trans ?_ hij)
      fin_cases j <;> rfl
    exact hij' ▸ hV j hj
  have hlast : ∀ j, e j = Fin.last (n + 1) → j = Fin.last (1 + 1) :=
    fun _ ↦ eq_last_of_edgeVertices a ha
  have hAmap : outerPart 1 (LowerSet.Iio Finset.univ) ≤ Sub.preimage φ (outerPart n A) :=
    outerPart_le_preimage hlast (fun U hU ↦ by
      refine LowerSet.mem_sup_iff.2 ?_
      have hU : U ≠ Finset.univ := (LowerSet.mem_Iio_iff.1 hU).ne
      by_cases h1 : (1 : Fin 2) ∈ U
      · refine Or.inr (LowerSet.mem_Iic_iff.2 (himage U _ fun j hj ↦ ?_))
        fin_cases j
        · exact absurd (Finset.eq_univ_of_forall fun x ↦ by fin_cases x <;> assumption) hU
        · exact Finset.mem_singleton_self _
      · refine Or.inl (LowerSet.mem_Iic_iff.2 (himage U _ fun j hj ↦ ?_))
        fin_cases j
        · exact Finset.mem_singleton_self _
        · exact absurd hj h1) rfl
  have hBmap : outerPart 1 (LowerSet.Iic Finset.univ) ≤ Sub.preimage φ (outerPart n B) :=
    outerPart_le_preimage hlast (fun U _ ↦ LowerSet.mem_Iic_iff.2
      (himage U _ fun j _ ↦ by fin_cases j <;> simp)) rfl
  have hLmap : outerPart 1 (LowerSet.Iic {Fin.last 1}) ≤ Sub.preimage φ (outerBase n) :=
    outerPart_le_preimage hlast (fun U hU ↦ LowerSet.mem_Iic_iff.2 (himage U _ fun j hj ↦ by
      obtain rfl := Finset.mem_singleton.1 (LowerSet.mem_Iic_iff.1 hU hj)
      exact Finset.mem_singleton_self _)) rfl
  have sq := Sub.isPushout_restrictMap φ (injective_vertexPull e (injective_edgeVertices a ha))
    ((isShape_outerPart 1).mono h₁) ((isShape_outerPart n).mono hAB) (Sub.mapsInto_of_le hAmap)
    (Sub.mapsInto_of_le hBmap)
    (inter_preimage_ends_le a ha) fun {d l} z hz ↦ mem_ends_or_exists_vertexPull a ha z hz
  have hb : mapSpace.precomp (Sub.homOfLE ((isShape_outerPart n).mono
        (le_sup_right : LowerSet.Iic {Fin.last n} ≤ A))) G ≫
      mapSpace.precomp (Sub.restrictMap φ _ _ (Sub.mapsInto_of_le hLmap)) G =
        mapSpace.precomp (Sub.restrictMap φ _ _ (Sub.mapsInto_of_le hAmap)) G ≫
          mapSpace.precomp (Sub.homOfLE ((isShape_outerPart 1).mono hA₁)) G := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
    rfl
  have hs := baseData_precomp_edge a p hLmap
  let ψA : mapsOver (isShape_outerPart n) (baseData n p) A le_sup_right ⟶
      mapsOver (isShape_outerPart 1) (baseData 1 p) (LowerSet.Iio Finset.univ) hA₁ :=
    pullback.lift (pullback.fst _ _ ≫
        mapSpace.precomp (Sub.restrictMap φ _ _ (Sub.mapsInto_of_le hAmap)) G)
      (pullback.snd _ _) (by
        rw [Category.assoc, ← hb, ← hs, pullback.condition_assoc])
  let ψB : mapsOver (isShape_outerPart n) (baseData n p) B (le_sup_right.trans hAB) ⟶
      mapsOver (isShape_outerPart 1) (baseData 1 p) (LowerSet.Iic Finset.univ) (hA₁.trans h₁) :=
    pullback.lift (pullback.fst _ _ ≫
        mapSpace.precomp (Sub.restrictMap φ _ _ (Sub.mapsInto_of_le hBmap)) G)
      (pullback.snd _ _) (by
        have e₁ : mapSpace.precomp (Sub.restrictMap φ _ _ (Sub.mapsInto_of_le hBmap)) G ≫
            mapSpace.precomp (Sub.homOfLE ((isShape_outerPart 1).mono (hA₁.trans h₁))) G =
          mapSpace.precomp (Sub.homOfLE ((isShape_outerPart n).mono
            (le_sup_right.trans hAB))) G ≫
              mapSpace.precomp (Sub.restrictMap φ _ _ (Sub.mapsInto_of_le hLmap)) G := by
          rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
          rfl
        rw [Category.assoc, e₁, ← hs, pullback.condition_assoc])
  have key : IsPullback ψB (restrictOver (isShape_outerPart n) (baseData n p) le_sup_right hAB)
      (restrictOver (isShape_outerPart 1) (baseData 1 p) hA₁ h₁) ψA := by
    refine IsPullback.of_right ?_ ?_ (isPullback_restrictOver hA₁ h₁)
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact (isPullback_restrictOver le_sup_right hAB).paste_horiz
        (Canon.mapSpace.isPullback_precomp sq G).flip
    · apply pullback.hom_ext
      · simp only [ψA, ψB, restrictOver, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          ← Canon.mapSpace.precomp_comp]
        rfl
      · simp only [ψA, ψB, restrictOver, Category.assoc, pullback.lift_snd]
  exact ⟨le_sup_right, hAB, MorphismProperty.of_isPullback key hh⟩

end Edge

/-- Over a universal pairing an outer cell is determined by its boundary. -/
theorem IsUniversalPairing.extendsOver_outerCell (hG : IsTarget G) (hn : 0 < n)
    {p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌} (hp : IsUniversalPairing p) :
    ExtendsOver (isShape_outerPart n) (baseData n p) (LowerSet.Iio Finset.univ)
      (LowerSet.Iic Finset.univ) := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := Canon.kanComplex_point
  refine extendsOver_boundary hG (fun T a haT hT hmax ↦ ?_) (fun a ha ↦ hp.extendsOver_edge a ha) hn
  have h : LowerSet.Iic T ⊔ LowerSet.Iic {a, Fin.last n} ≤
      LowerSet.Iic (insert (Fin.last n) T) :=
    sup_le (fun U hU ↦ LowerSet.mem_Iic_iff.2
        ((LowerSet.mem_Iic_iff.1 hU).trans (Finset.subset_insert _ _)))
      fun U hU ↦ LowerSet.mem_Iic_iff.2 ((LowerSet.mem_Iic_iff.1 hU).trans
        (Finset.insert_subset (Finset.mem_insert_of_mem haT) (by simp)))
  exact ExtendsOver.of_isLocal hG (le_sup_of_le_right fun U hU ↦ LowerSet.mem_Iic_iff.2
    ((LowerSet.mem_Iic_iff.1 hU).trans (by simp))) h
    (isLocal_outerPart_inner T a haT hT hmax h)

/-- Restriction of outer cells to their boundaries is a trivial fibration over a family of
boundaries whose parts at the last vertex are universal pairings with degenerate strands. -/
theorem rlp_restrict_outerCell (hG : IsTarget G) (hn : 0 < n) {T : SSet.{0}}
    (t : T ⟶ mapSpace (outerBoundary n).toDiagram G)
    (ht : ∀ v : T _⦋0⦌, ∃ p, IsUniversalPairing p ∧
      (mapSpace.precomp (Sub.homOfLE (outerBase_le_outerBoundary hn)) G).app _ (t.app _ v) =
        (mapSpace.precomp (collapse n _) G).app _ p) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.snd (mapSpace.precomp (Sub.homOfLE (outerBoundary_le_outerCell n)) G) t) := by
  have := hG.fibration_precomp (Sub.homOfLE (outerBoundary_le_outerCell n))
  have : Fibration (pullback.snd (mapSpace.precomp
      (Sub.homOfLE (outerBoundary_le_outerCell n)) G) t) := Canon.fibration_pullback_snd _ _
  rw [SSet.rlp_monomorphisms]
  intro A₁ A₂ i hi
  obtain ⟨m⟩ := hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨r, hr, hr'⟩ := Canon.exists_lift_of_fibre u v sq.w (by
    let b : (Δ[0] : SSet.{0}) ⟶ T :=
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))) ≫ v
    obtain ⟨p, hp, he⟩ := ht (SSet.yonedaEquiv b)
    obtain ⟨hA, hh, htriv⟩ := hp.extendsOver_outerCell hG hn
    let c : (Δ[0] : SSet.{0}) ⟶
        mapsOver (isShape_outerPart n) (baseData n p) (LowerSet.Iio Finset.univ) hA :=
      pullback.lift (b ≫ t) (𝟙 _) (SSet.yonedaEquiv.injective (by
        rw [Category.id_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, baseData,
          SSet.yonedaEquiv_const]
        exact he))
    have sq₁ := (IsPullback.of_hasPullback (restrictOver (isShape_outerPart n) (baseData n p) hA hh)
      c).paste_horiz (isPullback_restrictOver hA hh)
    rw [show c ≫ pullback.fst _ _ = b ≫ t from pullback.lift_fst _ _ _] at sq₁
    have sq₂ := (IsPullback.of_hasPullback (pullback.snd (mapSpace.precomp
      (Sub.homOfLE (outerBoundary_le_outerCell n)) G) t) b).paste_horiz
      (IsPullback.of_hasPullback _ t)
    have := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ c) htriv
    exact ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk (sq₁.isoPullback ≪≫ sq₂.isoPullback.symm) (Iso.refl _) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq₂.isoPullback_inv_snd).trans ?_)
        exact sq₁.isoPullback_hom_snd.trans (Category.comp_id _).symm))).1 this)
  exact CommSq.HasLift.mk' ⟨r, hr, hr'⟩

end CobordismLow.DimensionOne
