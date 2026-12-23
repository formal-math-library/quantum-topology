import Canon.Lemmas.Braid.Homological.Leray.PieceHomology
import Canon.Lemmas.Braid.Homological.Leray.LabelMaps

/-!
# Classes of degree zero over the pairs of chambers as combinations of sheets

The piece of the Lawrence–Krammer cover over the pairs of chambers is a disjoint union of
contractible sheets, so a class of degree `0` of this piece is a finite integral combination
of sheets: `Braid.Leray.chamberSheets`.  This file describes, on these combinations, the
classes that occur, the classes that die when the second point is allowed to move in a whole
half plane or in a whole strip, and the action of the two covering transformations.

## Main definitions and results

* `Braid.Leray.chamberSheets`: the combination of sheets of a class, an injective map
  (`Braid.Leray.chamberSheets_injective`).
* `Braid.Leray.exists_chamberSheets_eq_iff`: the combinations that occur are those of valid
  sheets.
* `Braid.Leray.incl_half_eq_zero_iff`, `Braid.Leray.incl_strip_eq_zero_iff`: a class dies over
  `chamber × half plane`, over `chamber × strip`, exactly when its combination of sheets is
  killed by `Braid.Leray.Sheet.toHalf`, by `Braid.Leray.Sheet.toStrip`.
* `Braid.Leray.chamberSheets_shiftQ`, `Braid.Leray.chamberSheets_shiftT`: the covering
  transformations act through `Braid.Leray.Sheet.shift` and `Braid.Leray.Sheet.swap`.
-/

namespace Braid

namespace Leray

open SingularHomology

variable {n : ℕ} {p : Fin n → ℝ} (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1)

/-- The names of the sheets over the pairs of chambers are the valid names. -/
theorem isLabel_chamber_iff {j : Sheet n} :
    IsLabel (true, true) (true, true) j ↔ j.IsValid := by
  constructor
  · intro h h'
    exact h.2.2 (meets_chamber_iff.2 ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩)
  · intro h
    refine ⟨⟨fun h' => absurd h' (by simp), fun h' => absurd h' (by simp)⟩,
      ⟨fun h' => absurd h' (by simp), fun h' => absurd h' (by simp)⟩, fun h' => h ?_⟩
    exact Prod.ext (meets_chamber_iff.1 h').1 (meets_chamber_iff.1 h').2

/-- The combination of sheets of a class of degree `0` of the piece over the pairs of
chambers. -/
noncomputable def chamberSheets :
    subspaceHomology (ModuleCat.of ℤ ℤ) (piece p (true, true) (true, true)) 0 →ₗ[ℤ]
      (Sheet n →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ Subtype.val ∘ₗ
    (pieceEquiv hp hp1 (Or.inl rfl) (Or.inl rfl)).toLinearMap

/-- The combination of sheets of a class `z` is the image of `pieceEquiv hp hp1 _ _ z` under
`Finsupp.mapDomain Subtype.val`, which reads the names of the sheets of the piece as names of
sheets. -/
theorem chamberSheets_apply
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p (true, true) (true, true)) 0) :
    chamberSheets hp hp1 z =
      Finsupp.mapDomain Subtype.val (pieceEquiv hp hp1 (Or.inl rfl) (Or.inl rfl) z) :=
  rfl

/-- A class of degree `0` of the piece over the pairs of chambers is determined by its combination
of sheets. -/
theorem chamberSheets_injective : Function.Injective (chamberSheets hp hp1) := by
  intro z z' h
  rw [chamberSheets_apply, chamberSheets_apply] at h
  exact (pieceEquiv hp hp1 (Or.inl rfl) (Or.inl rfl)).injective
    (Finsupp.mapDomain_injective Subtype.val_injective h)

/-- The combinations of sheets of the classes are the combinations of valid sheets. -/
theorem exists_chamberSheets_eq_iff (c : Sheet n →₀ ℤ) :
    (∃ z, chamberSheets hp hp1 z = c) ↔ ∀ j ∈ c.support, j.IsValid := by
  classical
  constructor
  · rintro ⟨z, rfl⟩ j hj
    rw [chamberSheets_apply] at hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hj)
    exact isLabel_chamber_iff.1 i.2
  · intro h
    have hc : (c.support : Set (Sheet n)) ⊆
        Set.range (Subtype.val : {j : Sheet n // IsLabel (true, true) (true, true) j} → _) := by
      intro j hj
      exact ⟨⟨j, isLabel_chamber_iff.2 (h j hj)⟩, rfl⟩
    refine ⟨(pieceEquiv hp hp1 (Or.inl rfl) (Or.inl rfl)).symm
      (Finsupp.comapDomain Subtype.val c Subtype.val_injective.injOn), ?_⟩
    rw [chamberSheets_apply, LinearEquiv.apply_symm_apply]
    exact Finsupp.mapDomain_comapDomain _ Subtype.val_injective c hc

/-! ### The second point in a half plane or in a strip -/

/-- The name, among the names of all sheets, of a sheet over `chamber × half plane`. -/
def Sheet.ofHalf (h : HalfSheet n) : Sheet n :=
  (h.1, (h.2.1, 0), h.2.2.1, h.2.2.2)

/-- The name, among the names of all sheets, of a sheet over `chamber × strip`. -/
def Sheet.ofStrip (s : StripSheet n) : Sheet n :=
  (s.1, (true, s.2.1), s.2.2.1, s.2.2.2)

/-- Distinct sheets over `chamber × half plane` have distinct names among the names of all sheets.
-/
theorem Sheet.ofHalf_injective : Function.Injective (Sheet.ofHalf : HalfSheet n → Sheet n) := by
  rintro ⟨α, ε, a, b⟩ ⟨α', ε', a', b'⟩ h
  simp only [Sheet.ofHalf, Prod.mk.injEq] at h
  obtain ⟨h1, ⟨h2, -⟩, h3, h4⟩ := h
  rw [h1, h2, h3, h4]

/-- Distinct sheets over `chamber × strip` have distinct names among the names of all sheets. -/
theorem Sheet.ofStrip_injective :
    Function.Injective (Sheet.ofStrip : StripSheet n → Sheet n) := by
  rintro ⟨α, l, a, b⟩ ⟨α', l', a', b'⟩ h
  simp only [Sheet.ofStrip, Prod.mk.injEq] at h
  obtain ⟨h1, ⟨-, h2⟩, h3, h4⟩ := h
  rw [h1, h2, h3, h4]

/-- For every sheet `j`, the name `Sheet.ofHalf j.toHalf` occurs over the piece of the pairs of a
point of a chamber and a point of a half plane. -/
theorem isLabel_ofHalf_toHalf (j : Sheet n) :
    IsLabel (true, true) (true, false) (Sheet.ofHalf j.toHalf) := by
  refine ⟨⟨fun h' => absurd h' (by simp), fun h' => absurd h' (by simp)⟩,
    ⟨fun h' => absurd h' (by simp), fun _ => rfl⟩, fun h' => ?_⟩
  exact if_pos (meets_chamber_half_iff.1 h')

/-- For every sheet `j`, the name `Sheet.ofStrip j.toStrip` occurs over the piece of the pairs of a
point of a chamber and a point of a vertical strip. -/
theorem isLabel_ofStrip_toStrip (j : Sheet n) :
    IsLabel (true, true) (false, true) (Sheet.ofStrip j.toStrip) := by
  refine ⟨⟨fun h' => absurd h' (by simp), fun h' => absurd h' (by simp)⟩,
    ⟨fun _ => rfl, fun h' => absurd h' (by simp)⟩, fun h' => ?_⟩
  exact if_pos (meets_chamber_strip_iff.1 h')

/-- If `v ∘ φ = ψ ∘ g` with `v` and `ψ` injective, then `Finsupp.mapDomain φ` kills a finitely
supported integral function exactly when `Finsupp.mapDomain g` kills it. -/
private theorem mapDomain_eq_zero_iff_of_comp {α β γ δ : Type} (φ : α → β) (v : β → γ)
    (g : α → δ) (ψ : δ → γ) (hv : Function.Injective v) (hψ : Function.Injective ψ)
    (h : v ∘ φ = ψ ∘ g) (x : α →₀ ℤ) :
    Finsupp.mapDomain φ x = 0 ↔ Finsupp.mapDomain g x = 0 := by
  have h1 : Finsupp.mapDomain v (Finsupp.mapDomain φ x) =
      Finsupp.mapDomain ψ (Finsupp.mapDomain g x) := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, h]
  constructor
  · intro h0
    rw [h0, Finsupp.mapDomain_zero] at h1
    exact Finsupp.mapDomain_injective hψ (h1.symm.trans Finsupp.mapDomain_zero.symm)
  · intro h0
    rw [h0, Finsupp.mapDomain_zero] at h1
    exact Finsupp.mapDomain_injective hv (h1.trans Finsupp.mapDomain_zero.symm)

/-- A class dies over `chamber × half plane` exactly when its combination of sheets does. -/
theorem incl_half_eq_zero_iff
    (hsub : piece p (true, true) (true, true) ⊆ piece p (true, true) (true, false))
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p (true, true) (true, true)) 0) :
    subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hsub 0 z = 0 ↔
      (chamberSheets hp hp1 z).mapDomain Sheet.toHalf = 0 := by
  let φ : {j : Sheet n // IsLabel (true, true) (true, true) j} →
      {j : Sheet n // IsLabel (true, true) (true, false) j} :=
    fun j => ⟨Sheet.ofHalf j.1.toHalf, isLabel_ofHalf_toHalf j.1⟩
  have key := pieceEquiv_map hp hp1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (ContinuousMap.id (OrdCover p)) hsub φ (fun w hw => label_half hp hw) z
  rw [chamberSheets_apply, ← Finsupp.mapDomain_comp]
  refine Iff.trans ?_ (mapDomain_eq_zero_iff_of_comp φ Subtype.val _ Sheet.ofHalf
    Subtype.val_injective Sheet.ofHalf_injective rfl _)
  rw [← key]
  exact (LinearEquiv.map_eq_zero_iff _).symm

/-- A class dies over `chamber × strip` exactly when its combination of sheets does. -/
theorem incl_strip_eq_zero_iff
    (hsub : piece p (true, true) (true, true) ⊆ piece p (true, true) (false, true))
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p (true, true) (true, true)) 0) :
    subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hsub 0 z = 0 ↔
      (chamberSheets hp hp1 z).mapDomain Sheet.toStrip = 0 := by
  let φ : {j : Sheet n // IsLabel (true, true) (true, true) j} →
      {j : Sheet n // IsLabel (true, true) (false, true) j} :=
    fun j => ⟨Sheet.ofStrip j.1.toStrip, isLabel_ofStrip_toStrip j.1⟩
  have key := pieceEquiv_map hp hp1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    (ContinuousMap.id (OrdCover p)) hsub φ (fun w hw => label_strip hp hw) z
  rw [chamberSheets_apply, ← Finsupp.mapDomain_comp]
  refine Iff.trans ?_ (mapDomain_eq_zero_iff_of_comp φ Subtype.val _ Sheet.ofStrip
    Subtype.val_injective Sheet.ofStrip_injective rfl _)
  rw [← key]
  exact (LinearEquiv.map_eq_zero_iff _).symm

/-! ### The covering transformations -/

/-- The exchange of the two points maps valid names to valid names. -/
theorem Sheet.IsValid.swap {j : Sheet n} (h : j.IsValid) : j.swap.IsValid := by
  intro h'
  have h'' : j.1 = j.2.1 := h'.symm
  have h0 : j.2.2.2 = 0 := h h''
  show (if j.1.2 < j.2.1.2 ∨ (j.1.2 = j.2.1.2 ∧ j.1.1 = false ∧ j.2.1.1 = true)
    then j.2.2.2 + 1 else j.2.2.2) = 0
  rw [if_neg, h0]
  rw [← h'']
  rintro (h1 | ⟨-, h2, h3⟩)
  · exact lt_irrefl _ h1
  · rw [h2] at h3
    exact Bool.false_ne_true h3

/-- The covering transformation `q` shifts the combination of sheets of a class. -/
theorem chamberSheets_shiftQ
    (hQ : Set.MapsTo (⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩ : C(OrdCover p, OrdCover p))
      (piece p (true, true) (true, true)) (piece p (true, true) (true, true)))
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p (true, true) (true, true)) 0) :
    chamberSheets hp hp1 (subspaceHomologyMap (ModuleCat.of ℤ ℤ)
        ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩ hQ 0 z) =
      (chamberSheets hp hp1 z).mapDomain Sheet.shift := by
  have key := pieceEquiv_map hp hp1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩ hQ
    (fun j => ⟨j.1.shift, j.2⟩) (fun w _ => label_shiftQ _ _ w) z
  rw [chamberSheets_apply, key, chamberSheets_apply, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  rfl

/-- The covering transformation `t` swaps the combination of sheets of a class. -/
theorem chamberSheets_shiftT
    (hT : Set.MapsTo (⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ : C(OrdCover p, OrdCover p))
      (piece p (true, true) (true, true)) (piece p (true, true) (true, true)))
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p (true, true) (true, true)) 0) :
    chamberSheets hp hp1 (subspaceHomologyMap (ModuleCat.of ℤ ℤ)
        ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ hT 0 z) =
      (chamberSheets hp hp1 z).mapDomain Sheet.swap := by
  have key := pieceEquiv_map hp hp1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ hT
    (fun j => ⟨j.1.swap, isLabel_chamber_iff.2 (isLabel_chamber_iff.1 j.2).swap⟩)
    (fun w hw => label_shiftT hp hw) z
  rw [chamberSheets_apply, key, chamberSheets_apply, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  rfl

end Leray

end Braid
