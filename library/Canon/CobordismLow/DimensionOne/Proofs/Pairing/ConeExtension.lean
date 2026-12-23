import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Target
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.UpperLower.Principal

/-!
# Extending along cones with a terminal apex

A shape assigns a subdiagram to each downward closed family of sets of vertices `0, …, n`,
carrying unions and intersections of families to those of subdiagrams.  Fix data on the last
vertex, a map `s` into the maps out of its subdiagram into a target, and suppose that

* a face through the last vertex is spanned, locally, by the opposite face and the edge from its
  greatest other vertex;
* over `s`, the edges into the last vertex are determined by their ends.

Then over `s` the whole simplex is determined by its boundary: restriction is a trivial
fibration.  The proof is by cones, on the number of sets in the family.

## Main definitions

* `CobordismLow.DimensionOne.IsShape`: the lattice axioms of a shape.
* `CobordismLow.DimensionOne.ExtendsOver`: unique extension over given data at the last vertex.

## Main results

* `CobordismLow.DimensionOne.extendsOver_cone`, `extendsOver_boundary`: the cone lemma.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {n : ℕ} {P : Diagram}

/-- A shape in a diagram: a subdiagram for each downward closed family of sets of vertices, with
unions and intersections. -/
structure IsShape (Q : LowerSet (Finset (Fin (n + 1))) → Sub P) : Prop where
  mem_sup : ∀ (A B : LowerSet (Finset (Fin (n + 1)))) {d : Index} {l : SimplexCategoryᵒᵖ}
    (z : (P.obj d).obj l), (Q (A ⊔ B)).Mem z ↔ (Q A).Mem z ∨ (Q B).Mem z
  mem_inf : ∀ (A B : LowerSet (Finset (Fin (n + 1)))) {d : Index} {l : SimplexCategoryᵒᵖ}
    (z : (P.obj d).obj l), (Q (A ⊓ B)).Mem z ↔ (Q A).Mem z ∧ (Q B).Mem z

variable {Q : LowerSet (Finset (Fin (n + 1))) → Sub P}

/-- A shape is monotone. -/
theorem IsShape.mono (hQ : IsShape Q) {A B : LowerSet (Finset (Fin (n + 1)))} (h : A ≤ B) :
    Q A ≤ Q B := fun _ _ z hz ↦ by
  rw [← sup_eq_right.2 h]
  exact (hQ.mem_sup A B z).2 (Or.inl hz)

variable {G : Diagram} {S : SSet.{0}} {hQ : IsShape Q}
  {L : LowerSet (Finset (Fin (n + 1)))} {s : S ⟶ mapSpace (Q L).toDiagram G}

variable (hQ s) in
/-- The maps out of the subdiagram of a family containing `L` which lie over `s`. -/
noncomputable abbrev mapsOver (A : LowerSet (Finset (Fin (n + 1)))) (hA : L ≤ A) : SSet.{0} :=
  pullback (mapSpace.precomp (Sub.homOfLE (hQ.mono hA)) G) s

variable (hQ s) in
/-- Restriction of maps over `s` between nested families. -/
noncomputable abbrev restrictOver {A B : LowerSet (Finset (Fin (n + 1)))} (hA : L ≤ A)
    (h : A ≤ B) : mapsOver hQ s B (hA.trans h) ⟶ mapsOver hQ s A hA :=
  pullback.lift (pullback.fst _ _ ≫ mapSpace.precomp (Sub.homOfLE (hQ.mono h)) G)
    (pullback.snd _ _) (by
      rw [Category.assoc, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp, pullback.condition])

/-- Restriction over `s` is a base change of restriction. -/
theorem isPullback_restrictOver {A B : LowerSet (Finset (Fin (n + 1)))} (hA : L ≤ A)
    (h : A ≤ B) :
    IsPullback (pullback.fst _ _) (restrictOver hQ s hA h)
      (mapSpace.precomp (Sub.homOfLE (hQ.mono h)) G) (pullback.fst _ _) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ s)
  rw [pullback.lift_snd, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp]
  exact IsPullback.of_hasPullback _ s

/-- Restrictions over `s` compose. -/
theorem restrictOver_comp {A B C : LowerSet (Finset (Fin (n + 1)))} (hA : L ≤ A) (h : A ≤ B)
    (h' : B ≤ C) : restrictOver hQ s (hA.trans h) h' ≫ restrictOver hQ s hA h =
      restrictOver hQ s hA (h.trans h') := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      Category.assoc, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

variable (hQ s) in
/-- An inclusion of families along which maps over `s` extend uniquely up to homotopy. -/
def ExtendsOver (A B : LowerSet (Finset (Fin (n + 1)))) : Prop :=
  ∃ (hA : L ≤ A) (h : A ≤ B),
    (MorphismProperty.monomorphisms SSet.{0}).rlp (restrictOver hQ s hA h)

variable {A B C : LowerSet (Finset (Fin (n + 1)))}

/-- An equality of families extends. -/
theorem ExtendsOver.refl (hA : L ≤ A) : ExtendsOver hQ s A A := by
  refine ⟨hA, le_rfl, ?_⟩
  rw [show restrictOver hQ s hA le_rfl = 𝟙 _ from pullback.hom_ext
    (by rw [pullback.lift_fst, Category.id_comp, show Sub.homOfLE (hQ.mono (le_refl A)) = 𝟙 _
      from rfl, Canon.mapSpace.precomp_id, Category.comp_id])
    (by rw [pullback.lift_snd, Category.id_comp])]
  exact MorphismProperty.id_mem _ _

/-- Restriction along a local inclusion extends over every `s`. -/
theorem ExtendsOver.of_isLocal (hG : IsTarget G) (hA : L ≤ A) (h : A ≤ B)
    (hl : IsLocal (Sub.homOfLE (hQ.mono h))) : ExtendsOver hQ s A B :=
  ⟨hA, h, MorphismProperty.of_isPullback (isPullback_restrictOver hA h) (hG.rlp _ hl)⟩

/-- Such inclusions compose. -/
theorem ExtendsOver.trans (h : ExtendsOver hQ s A B) (h' : ExtendsOver hQ s B C) :
    ExtendsOver hQ s A C := by
  obtain ⟨hA, h, hh⟩ := h
  obtain ⟨_, h', hh'⟩ := h'
  refine ⟨hA, h.trans h', ?_⟩
  rw [← restrictOver_comp hA h h']
  exact MorphismProperty.comp_mem _ _ _ hh' hh

/-- Such inclusions are stable under unions. -/
theorem ExtendsOver.sup (hA : L ≤ A) (h : ExtendsOver hQ s (A ⊓ C) C) :
    ExtendsOver hQ s A (A ⊔ C) := by
  obtain ⟨hAC, hle, hh⟩ := h
  have sq := Sub.isPushout_of_le_union (hQ.mono (inf_le_left : A ⊓ C ≤ A))
    (hQ.mono (inf_le_right : A ⊓ C ≤ C)) (hQ.mono (le_sup_left : A ≤ A ⊔ C))
    (hQ.mono (le_sup_right : C ≤ A ⊔ C)) (fun _ _ z hz ↦ (hQ.mem_inf A C z).2 hz)
    fun _ _ z hz ↦ (hQ.mem_sup A C z).1 hz
  have key : IsPullback (restrictOver hQ s (hAC.trans hle) (le_sup_right : C ≤ A ⊔ C))
      (restrictOver hQ s hA (le_sup_left : A ≤ A ⊔ C)) (restrictOver hQ s hAC hle)
      (restrictOver hQ s hAC (inf_le_left : A ⊓ C ≤ A)) := by
    refine IsPullback.of_right ?_ ?_ (isPullback_restrictOver hAC hle)
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact (isPullback_restrictOver hA (le_sup_left : A ≤ A ⊔ C)).paste_horiz
        (Canon.mapSpace.isPullback_precomp sq G).flip
    · rw [restrictOver_comp, restrictOver_comp]
  exact ⟨hA, le_sup_left, MorphismProperty.of_isPullback key hh⟩

section Kan

variable [SSet.KanComplex S] (hG : IsTarget G)

include hG

/-- Maps over `s` form a Kan complex. -/
theorem kanComplex_mapsOver (hA : L ≤ A) : SSet.KanComplex (mapsOver hQ s A hA) := by
  have := hG.fibration_precomp (Sub.homOfLE (hQ.mono hA))
  have := Canon.fibration_pullback_snd (mapSpace.precomp (Sub.homOfLE (hQ.mono hA)) G) s
  exact isFibrant_of_fibration (pullback.snd _ s)

omit [SSet.KanComplex S] in
/-- Restriction over `s` is a fibration. -/
theorem fibration_restrictOver (hA : L ≤ A) (h : A ≤ B) :
    Fibration (restrictOver hQ s hA h) := by
  have := hG.fibration_precomp (Sub.homOfLE (hQ.mono h))
  rw [SSet.modelCategoryQuillen.fibration_iff] at this ⊢
  exact MorphismProperty.of_isPullback (P := J.rlp) (isPullback_restrictOver hA h) this

/-- Such inclusions cancel from the left. -/
theorem ExtendsOver.of_trans_right (hBC : B ≤ C) (h : ExtendsOver hQ s A B)
    (h' : ExtendsOver hQ s A C) : ExtendsOver hQ s B C := by
  obtain ⟨hA, h, hh⟩ := h
  obtain ⟨_, h', hh'⟩ := h'
  have := kanComplex_mapsOver (s := s) (hQ := hQ) hG (hA.trans h)
  have := fibration_restrictOver (s := s) (hQ := hQ) hG (hA.trans h) hBC
  refine ⟨hA.trans h, hBC, Canon.IsWeakEquivalence.rlp_of_fibration
    ((Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_rlp hh)).1 ?_)⟩
  rw [restrictOver_comp]
  exact Canon.IsWeakEquivalence.of_rlp hh'

end Kan

/-- The cone with apex the last vertex on a family. -/
def cone (A : LowerSet (Finset (Fin (n + 1)))) : LowerSet (Finset (Fin (n + 1))) :=
  ⟨{U | U.erase (Fin.last n) ∈ A ∨ U.erase (Fin.last n) = ∅}, fun _ _ hVU hU ↦
    hU.imp (A.lower (Finset.erase_subset_erase _ hVU))
      fun h ↦ Finset.subset_empty.1 ((Finset.erase_subset_erase _ hVU).trans h.le)⟩

/-- Membership in a cone. -/
theorem mem_cone {A : LowerSet (Finset (Fin (n + 1)))} {U : Finset (Fin (n + 1))} :
    U ∈ cone A ↔ U.erase (Fin.last n) ∈ A ∨ U.erase (Fin.last n) = ∅ :=
  Iff.rfl

/-- The apex lies in every cone. -/
theorem Iic_last_le_cone (A : LowerSet (Finset (Fin (n + 1)))) :
    LowerSet.Iic {Fin.last n} ≤ cone A := fun U hU ↦ by
  refine Or.inr (Finset.subset_empty.1 fun x hx ↦ ?_)
  exact absurd (Finset.mem_singleton.1 (hU (Finset.mem_of_mem_erase hx)))
    (Finset.ne_of_mem_erase hx)

/-- A family is contained in its cone. -/
theorem le_cone (A : LowerSet (Finset (Fin (n + 1)))) : A ≤ cone A :=
  fun _ hU ↦ Or.inl (A.lower (Finset.erase_subset _ _) hU)

section Cone

variable {hQ : IsShape Q} {s : S ⟶ mapSpace (Q (LowerSet.Iic {Fin.last n})).toDiagram G}
  [SSet.KanComplex S] (hG : IsTarget G)
  (hinner : ∀ (T : Finset (Fin (n + 1))) (a : Fin (n + 1)), a ∈ T → Fin.last n ∉ T →
    (∀ x ∈ T, x ≤ a) → ExtendsOver hQ s (LowerSet.Iic T ⊔ LowerSet.Iic {a, Fin.last n})
      (LowerSet.Iic (insert (Fin.last n) T)))
  (hedge : ∀ a : Fin (n + 1), a ≠ Fin.last n → ExtendsOver hQ s
    (LowerSet.Iic {a} ⊔ LowerSet.Iic {Fin.last n}) (LowerSet.Iic {a, Fin.last n}))

include hG hinner hedge

omit [SSet.KanComplex S] hG in
/-- A face through the last vertex is determined by the opposite face and the last vertex. -/
theorem extendsOver_face (T : Finset (Fin (n + 1))) (hT : Fin.last n ∉ T) :
    ExtendsOver hQ s (LowerSet.Iic T ⊔ LowerSet.Iic {Fin.last n})
      (LowerSet.Iic (insert (Fin.last n) T)) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · have e : LowerSet.Iic (∅ : Finset (Fin (n + 1))) ⊔ LowerSet.Iic {Fin.last n} =
        LowerSet.Iic (insert (Fin.last n) ∅) := by
      rw [Finset.insert_empty]
      exact sup_eq_right.2 fun U hU ↦ hU.trans (Finset.empty_subset _)
    rw [← e]
    exact ExtendsOver.refl le_sup_right
  · let a := T.max' hne
    have haT : a ∈ T := T.max'_mem hne
    have hal : a ≠ Fin.last n := fun h ↦ hT (h ▸ haT)
    have e : (LowerSet.Iic T ⊔ LowerSet.Iic {Fin.last n}) ⊓ LowerSet.Iic {a, Fin.last n} =
        LowerSet.Iic {a} ⊔ LowerSet.Iic {Fin.last n} := by
      ext U
      simp only [LowerSet.mem_inf_iff, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨h | h, hU⟩
        · refine Or.inl fun x hx ↦ ?_
          rcases Finset.mem_insert.1 (hU hx) with rfl | hx'
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_singleton.1 hx' ▸ h hx) hT
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨Or.inl (h.trans (Finset.singleton_subset_iff.2 haT)),
            h.trans (by simp)⟩
        · exact ⟨Or.inr h, h.trans (by simp)⟩
    have h₁ := (e.symm ▸ hedge a hal).sup
      (A := LowerSet.Iic T ⊔ LowerSet.Iic {Fin.last n}) le_sup_right
    have hle : LowerSet.Iic {Fin.last n} ≤ LowerSet.Iic ({a, Fin.last n} : Finset (Fin (n + 1))) :=
      fun U (hU : U ⊆ {Fin.last n}) ↦ hU.trans (by simp)
    rw [sup_assoc, sup_eq_right.2 hle] at h₁
    exact h₁.trans (hinner T a haT hT fun x hx ↦ T.le_max' x hx)

omit hinner hedge in
/-- The cone on the proper subsets of a face, with the face, is the boundary of the cone on it. -/
theorem extendsOver_face_boundary (T : Finset (Fin (n + 1))) (hT : Fin.last n ∉ T)
    (hface : ExtendsOver hQ s (LowerSet.Iic T ⊔ LowerSet.Iic {Fin.last n})
      (LowerSet.Iic (insert (Fin.last n) T)))
    (hcone : ExtendsOver hQ s (LowerSet.Iic {Fin.last n} ⊔ LowerSet.Iio T)
      (cone (LowerSet.Iio T))) :
    ExtendsOver hQ s (LowerSet.Iic T ⊔ cone (LowerSet.Iio T))
      (LowerSet.Iic (insert (Fin.last n) T)) := by
  have e : (LowerSet.Iic T ⊔ LowerSet.Iic {Fin.last n}) ⊓ cone (LowerSet.Iio T) =
      LowerSet.Iic {Fin.last n} ⊔ LowerSet.Iio T := by
    refine le_antisymm (fun U hU ↦ ?_) (sup_le (le_inf le_sup_right (Iic_last_le_cone _))
      (le_inf (fun U hU ↦ LowerSet.mem_sup_iff.2 (Or.inl (le_of_lt (LowerSet.mem_Iio_iff.1 hU) :)))
        (le_cone _)))
    obtain ⟨h, h'⟩ := LowerSet.mem_inf_iff.1 hU
    rcases LowerSet.mem_sup_iff.1 h with h | h
    · have hl : U.erase (Fin.last n) = U := Finset.erase_eq_of_notMem fun hm ↦ hT (h hm)
      rw [mem_cone, hl] at h'
      rcases h' with h' | h'
      · exact LowerSet.mem_sup_iff.2 (Or.inr h')
      · exact LowerSet.mem_sup_iff.2 (Or.inl (h' ▸ Finset.empty_subset _ : U ≤ {Fin.last n}))
    · exact LowerSet.mem_sup_iff.2 (Or.inl h)
  have h₁ := (e.symm ▸ hcone).sup (A := LowerSet.Iic T ⊔ LowerSet.Iic {Fin.last n}) le_sup_right
  rw [sup_assoc, sup_eq_right.2 (Iic_last_le_cone _)] at h₁
  refine h₁.of_trans_right hG (sup_le (fun U hU ↦ hU.trans (Finset.subset_insert _ _))
    fun U hU ↦ ?_) hface
  change U ⊆ insert (Fin.last n) T
  intro x hx
  by_cases h : x = Fin.last n
  · exact h ▸ Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    rcases hU with hU | hU
    · exact (le_of_lt hU : U.erase (Fin.last n) ≤ T) (Finset.mem_erase.2 ⟨h, hx⟩)
    · exact absurd (Finset.mem_erase.2 ⟨h, hx⟩) (hU ▸ Finset.notMem_empty x)

/-- A cone on a family away from the last vertex is determined by the family and the last
vertex. -/
theorem extendsOver_cone (A : LowerSet (Finset (Fin (n + 1))))
    (hA : ∀ U ∈ A, Fin.last n ∉ U) :
    ExtendsOver hQ s (LowerSet.Iic {Fin.last n} ⊔ A) (cone A) := by
  classical
  induction hc : (A : Set (Finset (Fin (n + 1)))).ncard using Nat.strong_induction_on
    generalizing A with
  | _ c ih =>
  rcases (A : Set (Finset (Fin (n + 1)))).eq_empty_or_nonempty with hA0 | hne
  · have e : LowerSet.Iic {Fin.last n} ⊔ A = cone A := by
      refine le_antisymm (sup_le (Iic_last_le_cone _) (le_cone _)) fun U hU ↦ ?_
      rcases hU with hU | hU
      · exact absurd hU (Set.eq_empty_iff_forall_notMem.1 hA0 _)
      · exact LowerSet.mem_sup_iff.2 (Or.inl fun x hx ↦ Finset.mem_singleton.2
          (of_not_not fun h ↦ absurd (Finset.mem_erase.2 ⟨h, hx⟩) (hU ▸ Finset.notMem_empty x)))
    exact e ▸ ExtendsOver.refl le_sup_left
  · obtain ⟨T, hTA, hTmax⟩ := Set.Finite.exists_maximal (Set.toFinite _) hne
    have hT : Fin.last n ∉ T := hA T hTA
    let A' : LowerSet (Finset (Fin (n + 1))) := ⟨{U | U ∈ A ∧ U ≠ T}, fun U V hVU hU ↦
      ⟨A.lower hVU hU.1, fun h ↦ hU.2 (le_antisymm (hTmax hU.1 (h ▸ hVU)) (h ▸ hVU))⟩⟩
    have hlt : (A' : Set (Finset (Fin (n + 1)))).ncard < c := hc ▸ Set.ncard_lt_ncard
      ⟨fun U hU ↦ hU.1, fun h ↦ (h hTA).2 rfl⟩
    have hTA' : LowerSet.Iio T ≤ A' := fun U hU ↦ ⟨A.lower (le_of_lt hU) hTA, ne_of_lt hU⟩
    have hlt' : (LowerSet.Iio T : Set (Finset (Fin (n + 1)))).ncard < c :=
      lt_of_le_of_lt (Set.ncard_le_ncard hTA') hlt
    have hAA' : A = LowerSet.Iic T ⊔ A' := by
      refine le_antisymm (fun U hU ↦ LowerSet.mem_sup_iff.2 ?_)
        (sup_le (fun U hU ↦ A.lower hU hTA) fun U hU ↦ hU.1)
      by_cases h : U = T
      · exact Or.inl (le_of_eq h)
      · exact Or.inr ⟨hU, h⟩
    -- the cone on the other sets
    have e₁ : (LowerSet.Iic {Fin.last n} ⊔ A) ⊓ cone A' = LowerSet.Iic {Fin.last n} ⊔ A' := by
      refine le_antisymm (fun U hU ↦ ?_) (le_inf (sup_le_sup_left (fun U hU ↦ hU.1) _)
        (sup_le (Iic_last_le_cone _) (le_cone _)))
      obtain ⟨h, h'⟩ := LowerSet.mem_inf_iff.1 hU
      rcases LowerSet.mem_sup_iff.1 h with h | h
      · exact LowerSet.mem_sup_iff.2 (Or.inl h)
      · rw [mem_cone, Finset.erase_eq_of_notMem (hA U h)] at h'
        rcases h' with h' | h'
        · exact LowerSet.mem_sup_iff.2 (Or.inr h')
        · exact LowerSet.mem_sup_iff.2 (Or.inl (h' ▸ Finset.empty_subset _ : U ≤ {Fin.last n}))
    have h₁ := (e₁.symm ▸ ih _ hlt A' (fun U hU ↦ hA U hU.1) rfl).sup
      (A := LowerSet.Iic {Fin.last n} ⊔ A) le_sup_left
    -- the cone on the set itself
    have hb := extendsOver_face_boundary hG T hT (extendsOver_face hinner hedge T hT)
      (ih _ hlt' (LowerSet.Iio T) (fun U hU h ↦ hT ((LowerSet.mem_Iio_iff.1 hU).le h)) rfl)
    have e₂ : ((LowerSet.Iic {Fin.last n} ⊔ A) ⊔ cone A') ⊓
        LowerSet.Iic (insert (Fin.last n) T) = LowerSet.Iic T ⊔ cone (LowerSet.Iio T) := by
      ext U
      constructor
      · intro hU
        obtain ⟨h, h'⟩ := LowerSet.mem_inf_iff.1 hU
        have h' : U ⊆ insert (Fin.last n) T := h'
        have hsub : U.erase (Fin.last n) ⊆ T := fun x hx ↦
          (Finset.mem_insert.1 (h' (Finset.mem_of_mem_erase hx))).resolve_left
            (Finset.ne_of_mem_erase hx)
        by_cases hlU : Fin.last n ∈ U
        · refine LowerSet.mem_sup_iff.2 (Or.inr ?_)
          by_cases h0 : U.erase (Fin.last n) = ∅
          · exact Or.inr h0
          refine Or.inl (lt_of_le_of_ne hsub fun he ↦ ?_)
          rcases LowerSet.mem_sup_iff.1 h with h | h
          · rcases LowerSet.mem_sup_iff.1 h with h | h
            · exact h0 (Finset.subset_empty.1 fun x hx ↦ absurd
                (Finset.mem_singleton.1 (h (Finset.mem_of_mem_erase hx)))
                (Finset.ne_of_mem_erase hx))
            · exact hA U h hlU
          · rcases h with h | h
            · exact h.2 he
            · exact h0 h
        · exact LowerSet.mem_sup_iff.2
            (Or.inl (Finset.erase_eq_of_notMem hlU ▸ hsub : U ≤ T))
      · intro hU
        refine LowerSet.mem_inf_iff.2 ?_
        rcases LowerSet.mem_sup_iff.1 hU with h | h
        · exact ⟨LowerSet.mem_sup_iff.2 (Or.inl (LowerSet.mem_sup_iff.2
            (Or.inr (A.lower h hTA)))), (h : U ⊆ T).trans (Finset.subset_insert _ _)⟩
        · refine ⟨LowerSet.mem_sup_iff.2 (Or.inr (h.imp (fun h ↦ hTA' h) id)), fun x hx ↦ ?_⟩
          by_cases hxl : x = Fin.last n
          · exact hxl ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            rcases h with h | h
            · exact (le_of_lt h : U.erase (Fin.last n) ≤ T) (Finset.mem_erase.2 ⟨hxl, hx⟩)
            · exact absurd (Finset.mem_erase.2 ⟨hxl, hx⟩) (h ▸ Finset.notMem_empty x)
    have h₂ := (e₂.symm ▸ hb).sup (A := (LowerSet.Iic {Fin.last n} ⊔ A) ⊔ cone A')
      (le_sup_of_le_left le_sup_left)
    have e₃ : ((LowerSet.Iic {Fin.last n} ⊔ A) ⊔ cone A') ⊔
        LowerSet.Iic (insert (Fin.last n) T) = cone A := by
      refine le_antisymm (sup_le (sup_le (sup_le (Iic_last_le_cone _) (le_cone _))
        fun U hU ↦ hU.imp And.left id) fun U hU ↦ ?_) fun U hU ↦ ?_
      · exact Or.inl (A.lower (fun x hx ↦ (Finset.mem_insert.1
          ((hU : U ⊆ _) (Finset.mem_of_mem_erase hx))).resolve_left
            (Finset.ne_of_mem_erase hx)) hTA)
      · rcases hU with hU | hU
        · by_cases he : U.erase (Fin.last n) = T
          · refine LowerSet.mem_sup_iff.2 (Or.inr fun x hx ↦ ?_)
            by_cases hxl : x = Fin.last n
            · exact hxl ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (he ▸ Finset.mem_erase.2 ⟨hxl, hx⟩)
          · exact LowerSet.mem_sup_iff.2 (Or.inl (LowerSet.mem_sup_iff.2
              (Or.inr (Or.inl ⟨hU, he⟩))))
        · exact LowerSet.mem_sup_iff.2 (Or.inl (LowerSet.mem_sup_iff.2 (Or.inr (Or.inr hU))))
    exact e₃ ▸ h₁.trans h₂

/-- Over data at the last vertex the simplex is determined by its boundary. -/
theorem extendsOver_boundary (hn : 0 < n) :
    ExtendsOver hQ s (LowerSet.Iio Finset.univ) (LowerSet.Iic Finset.univ) := by
  classical
  let T : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  have hT : Fin.last n ∉ T := Finset.notMem_erase _ _
  have hins : insert (Fin.last n) T = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hne : T.Nonempty := ⟨0, by simp [T, Fin.ext_iff, hn.ne]⟩
  have e : LowerSet.Iic T ⊔ cone (LowerSet.Iio T) = LowerSet.Iio Finset.univ := by
    refine le_antisymm (sup_le (fun U hU ↦ lt_of_le_of_lt hU
      (Finset.erase_ssubset (Finset.mem_univ _))) fun U hU ↦ ?_) fun U hU ↦ ?_
    · refine lt_of_le_of_ne (Finset.subset_univ _) fun hUu ↦ ?_
      subst hUu
      rcases hU with hU | hU
      · exact absurd rfl (LowerSet.mem_Iio_iff.1 hU).ne
      · exact hne.ne_empty hU
    · by_cases hl : Fin.last n ∈ U
      · refine LowerSet.mem_sup_iff.2 (Or.inr (Or.inl (lt_of_le_of_ne
          (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun h ↦
              (LowerSet.mem_Iio_iff.1 hU).ne ?_)))
        rw [← Finset.insert_erase hl, h, hins]
      · exact LowerSet.mem_sup_iff.2 (Or.inl fun x hx ↦
          Finset.mem_erase.2 ⟨fun h ↦ hl (h ▸ hx), Finset.mem_univ _⟩)
  have h := extendsOver_face_boundary hG T hT (extendsOver_face hinner hedge T hT)
    (extendsOver_cone hG hinner hedge (LowerSet.Iio T) fun U hU h ↦
        hT ((LowerSet.mem_Iio_iff.1 hU).le h))
  rwa [e, hins] at h

end Cone

end CobordismLow.DimensionOne
