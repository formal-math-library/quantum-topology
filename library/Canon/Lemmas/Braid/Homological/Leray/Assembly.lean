import Canon.Lemmas.Braid.Homological.Leray.Cover
import Canon.Lemmas.Braid.Homological.Leray.PieceMaps
import Canon.Lemmas.Braid.Homological.Leray.ShiftT

/-!
# The second homology of the Lawrence–Krammer cover as a group of combinations of sheets

The cover `Braid.Leray.OrdCover p` is covered in two ways by two open sets: the first point of a
pair is off the real axis or off the vertical lines through the punctures, and so is the second
point.  The four sets meet in the piece over the pairs of chambers, whose homology of degree `0`
is the free abelian group on the valid sheets, and every intersection of sets of the two covers
is a piece, a disjoint union of contractible sheets.  So the double boundary of the two covers
embeds the second homology of the cover into the combinations of sheets, with image the group
`Braid.Leray.sheetKernel n`, and the two covering transformations act there through the maps
`Sheet.shift` and `Sheet.swap` of sheets.

## Main definitions and results

* `Braid.Leray.sheetClass`: the combination of sheets of a class of degree `2` of the cover.
* `Braid.Leray.sheetClass_injective`, `Braid.Leray.exists_sheetClass_eq_iff`: it is injective
  with image `sheetKernel n`.
* `Braid.Leray.sheetClass_shiftQ`, `Braid.Leray.sheetClass_shiftT`: the covering
  transformations `q` and `t` act by the shift and by minus the swap of sheets.
* `Braid.Leray.exists_addEquiv_sheetKernel`: the resulting equivariant isomorphism.
-/

namespace Braid

namespace Leray

open SingularHomology AlgebraicTopology CategoryTheory

variable {n : ℕ} {p : Fin n → ℝ}

/-- Inclusions of a set into two equal sets kill the same classes. -/
theorem subspaceHomologyIncl_eq_zero_iff_of_eq {S T T' : Set (OrdCover p)} (e : T = T')
    (h : S ⊆ T) (h' : S ⊆ T') (k : ℕ) (z : subspaceHomology (ModuleCat.of ℤ ℤ) S k) :
    subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h k z = 0 ↔
      subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h' k z = 0 := by
  subst e
  rfl

variable (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1)

include hp hp1 in
/-- A set that is a piece of the cover has no homology in positive degrees. -/
theorem subsingleton_homology_of_eq_piece {S : Set (OrdCover p)} {κ κ' : Kind}
    (hS : S = piece p κ κ') (hκ : κ.1 = true ∨ κ.2 = true) (hκ' : κ'.1 = true ∨ κ'.2 = true)
    {k : ℕ} (hk : k ≠ 0) : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) S k) := by
  subst hS
  exact subsingleton_pieceHomology hp hp1 hκ hκ' hk

/-- The combination of sheets of a class of degree `2` of the cover: the combination of sheets
of its double boundary for the two covers `Braid.Leray.isDoubleCover_piece`, a class of degree
`0` of the piece over the pairs of chambers. -/
noncomputable def sheetClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (OrdCover p)) →ₗ[ℤ] (Sheet n →₀ ℤ) :=
  chamberSheets hp hp1 ∘ₗ (isDoubleCover_piece p).spaceDoubleBoundary (ModuleCat.of ℤ ℤ) 0

/-- A class of degree `2` of the cover is determined by its combination of sheets. -/
theorem sheetClass_injective : Function.Injective (sheetClass hp hp1) := by
  have h := isDoubleCover_piece p
  have hpc := @subsingleton_homology_of_eq_piece n p hp hp1
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false) ∩ piece p (false, false) (true, false)) (1 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false) ∩ piece p (false, false) (false, true)) (1 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (false, true) (false, false) ∩ piece p (false, false) (true, false)) (1 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (false, true) (false, false) ∩ piece p (false, false) (false, true)) (1 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inr rfl) (Or.inr rfl) (by norm_num)
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false) ∩ piece p (false, false) (true, false) ∩
        piece p (false, false) (false, true)) 1) :=
    hpc (by rw [piece_inter, piece_inter]; rfl : _ = piece p (true, false) (true, true))
      (Or.inl rfl) (Or.inl rfl) one_ne_zero
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (false, true) (false, false) ∩ piece p (false, false) (true, false) ∩
        piece p (false, false) (false, true)) 1) :=
    hpc (by rw [piece_inter, piece_inter]; rfl : _ = piece p (false, true) (true, true))
      (Or.inr rfl) (Or.inl rfl) one_ne_zero
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false)) (0 + 2)) :=
    h.left.subsingleton_succ (ModuleCat.of ℤ ℤ) 1
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (false, true) (false, false)) (0 + 2)) :=
    h.right.subsingleton_succ (ModuleCat.of ℤ ℤ) 1
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false) ∩ piece p (false, true) (false, false) ∩
        piece p (false, false) (true, false)) (0 + 1)) :=
    hpc (by rw [piece_inter, piece_inter]; rfl : _ = piece p (true, true) (true, false))
      (Or.inl rfl) (Or.inl rfl) one_ne_zero
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false) ∩ piece p (false, true) (false, false) ∩
        piece p (false, false) (false, true)) (0 + 1)) :=
    hpc (by rw [piece_inter, piece_inter]; rfl : _ = piece p (true, true) (false, true))
      (Or.inl rfl) (Or.inr rfl) one_ne_zero
  exact (chamberSheets_injective hp hp1).comp
    (h.spaceDoubleBoundary_injective (ModuleCat.of ℤ ℤ) 0)

/-- **The combinations of sheets of the classes of degree `2` of the cover** are the elements of
the group `sheetKernel n`. -/
theorem exists_sheetClass_eq_iff (c : Sheet n →₀ ℤ) :
    (∃ x, sheetClass hp hp1 x = c) ↔ c ∈ sheetKernel n := by
  have h := isDoubleCover_piece p
  have hpc := @subsingleton_homology_of_eq_piece n p hp hp1
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false) ∩ piece p (false, false) (true, false)) (0 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inl rfl) (Or.inl rfl) one_ne_zero
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (true, false) (false, false) ∩ piece p (false, false) (false, true)) (0 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inl rfl) (Or.inr rfl) one_ne_zero
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (false, true) (false, false) ∩ piece p (false, false) (true, false)) (0 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inr rfl) (Or.inl rfl) one_ne_zero
  have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ)
      (piece p (false, true) (false, false) ∩ piece p (false, false) (false, true)) (0 + 1)) :=
    hpc (piece_inter p _ _ _ _) (Or.inr rfl) (Or.inr rfl) one_ne_zero
  -- the four triple intersections are pieces
  have e1 : piece p (true, false) (false, false) ∩ piece p (false, true) (false, false) ∩
      piece p (false, false) (true, false) = piece p (true, true) (true, false) := by
    rw [piece_inter, piece_inter]; rfl
  have e2 : piece p (true, false) (false, false) ∩ piece p (false, true) (false, false) ∩
      piece p (false, false) (false, true) = piece p (true, true) (false, true) := by
    rw [piece_inter, piece_inter]; rfl
  have e3 : piece p (true, false) (false, false) ∩ piece p (false, false) (true, false) ∩
      piece p (false, false) (false, true) = piece p (true, false) (true, true) := by
    rw [piece_inter, piece_inter]; rfl
  have e4 : piece p (false, true) (false, false) ∩ piece p (false, false) (true, false) ∩
      piece p (false, false) (false, true) = piece p (false, true) (true, true) := by
    rw [piece_inter, piece_inter]; rfl
  have s1 : piece p (true, true) (true, true) ⊆ piece p (true, true) (true, false) :=
    piece_subset_piece p id id id (fun h => Bool.noConfusion h)
  have s2 : piece p (true, true) (true, true) ⊆ piece p (true, true) (false, true) :=
    piece_subset_piece p id id (fun h => Bool.noConfusion h) id
  have s3 : piece p (true, true) (true, true) ⊆ piece p (true, false) (true, true) :=
    piece_subset_piece p id (fun h => Bool.noConfusion h) id id
  have s4 : piece p (true, true) (true, true) ⊆ piece p (false, true) (true, true) :=
    piece_subset_piece p (fun h => Bool.noConfusion h) id id id
  have hT : Set.MapsTo
      (⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ : C(OrdCover p, OrdCover p))
      (piece p (true, true) (true, true)) (piece p (true, true) (true, true)) :=
    mapsTo_shiftT_piece p _ _
  -- the four conditions on a class of degree `0` over the pairs of chambers
  have key : ∀ z : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p (true, true) (true, true)) 0,
      (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h.second.subset_left 0 z = 0 ∧
        subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h.second.subset_right 0 z = 0 ∧
        subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h.subset_left 0 z = 0 ∧
        subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h.subset_right 0 z = 0) ↔
      ((chamberSheets hp hp1 z).mapDomain Sheet.toHalf = 0 ∧
        (chamberSheets hp hp1 z).mapDomain Sheet.toStrip = 0 ∧
        ((chamberSheets hp hp1 z).mapDomain Sheet.swap).mapDomain Sheet.toHalf = 0 ∧
        ((chamberSheets hp hp1 z).mapDomain Sheet.swap).mapDomain Sheet.toStrip = 0) := by
    intro z
    rw [subspaceHomologyIncl_eq_zero_iff_of_eq e1 h.second.subset_left s1,
      subspaceHomologyIncl_eq_zero_iff_of_eq e2 h.second.subset_right s2,
      subspaceHomologyIncl_eq_zero_iff_of_eq e3 h.subset_left s3,
      subspaceHomologyIncl_eq_zero_iff_of_eq e4 h.subset_right s4,
      incl_half_eq_zero_iff hp hp1 s1, incl_strip_eq_zero_iff hp hp1 s2,
      incl_eq_zero_iff_shiftT s3 s1 hT, incl_eq_zero_iff_shiftT s4 s2 hT,
      incl_half_eq_zero_iff hp hp1 s1, incl_strip_eq_zero_iff hp hp1 s2,
      chamberSheets_shiftT hp hp1 hT]
  constructor
  · rintro ⟨x, rfl⟩
    have hz := (h.exists_spaceDoubleBoundary_eq_iff (ModuleCat.of ℤ ℤ) 0
      (h.spaceDoubleBoundary (ModuleCat.of ℤ ℤ) 0 x)).1 ⟨x, rfl⟩
    exact ⟨(exists_chamberSheets_eq_iff hp hp1 _).1 ⟨_, rfl⟩, (key _).1 hz⟩
  · rintro ⟨hv, hc⟩
    obtain ⟨z, rfl⟩ := (exists_chamberSheets_eq_iff hp hp1 c).2 hv
    obtain ⟨x, rfl⟩ := (h.exists_spaceDoubleBoundary_eq_iff (ModuleCat.of ℤ ℤ) 0 z).2
      ((key z).2 hc)
    exact ⟨x, rfl⟩

/-- The covering transformation `q` shifts the combination of sheets of a class of degree `2`
of the cover. -/
theorem sheetClass_shiftQ
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (OrdCover p))) :
    sheetClass hp hp1 ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩)).hom x) =
      (sheetClass hp hp1 x).mapDomain Sheet.shift := by
  have h := isDoubleCover_piece p
  have e := h.spaceDoubleBoundary_map (ModuleCat.of ℤ ℤ) h
    ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩ (mapsTo_shiftQ_piece p _ _)
    (mapsTo_shiftQ_piece p _ _) (mapsTo_shiftQ_piece p _ _) (mapsTo_shiftQ_piece p _ _) 0 x
  show chamberSheets hp hp1 (h.spaceDoubleBoundary (ModuleCat.of ℤ ℤ) 0 _) = _
  rw [e, chamberSheets_shiftQ]
  rfl

/-- The covering transformation `t` swaps the combination of sheets of a class of degree `2` of
the cover and changes its sign: it exchanges the two covers. -/
theorem sheetClass_shiftT
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (OrdCover p))) :
    sheetClass hp hp1 ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩)).hom x) =
      -(sheetClass hp hp1 x).mapDomain Sheet.swap := by
  have h := isDoubleCover_piece p
  have e := h.spaceDoubleBoundary_map_symm (ModuleCat.of ℤ ℤ) h
    ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ (mapsTo_shiftT_piece p _ _)
    (mapsTo_shiftT_piece p _ _) (mapsTo_shiftT_piece p _ _) (mapsTo_shiftT_piece p _ _) 0 x
  show chamberSheets hp hp1 (h.spaceDoubleBoundary (ModuleCat.of ℤ ℤ) 0 _) = _
  rw [e, map_neg, chamberSheets_shiftT]
  rfl

include hp hp1 in
/-- **The second homology of the cover is the group of the combinations of sheets in
`sheetKernel n`**, by an isomorphism that carries the covering transformation `q` to the shift
of sheets and the covering transformation `t` to minus the swap of sheets. -/
theorem exists_addEquiv_sheetKernel :
    ∃ Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (OrdCover p)) ≃+ sheetKernel n,
      (∀ x, (Φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftQ, OrdCover.continuous_shiftQ⟩)).hom x) : Sheet n →₀ ℤ) =
        (Φ x : Sheet n →₀ ℤ).mapDomain Sheet.shift) ∧
      ∀ x, (Φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩)).hom x) : Sheet n →₀ ℤ) =
        -(Φ x : Sheet n →₀ ℤ).mapDomain Sheet.swap := by
  let f : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (OrdCover p)) →+ sheetKernel n :=
    (sheetClass hp hp1).toAddMonoidHom.codRestrict (sheetKernel n)
      fun x => (exists_sheetClass_eq_iff hp hp1 _).1 ⟨x, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => sheetClass_injective hp hp1 (congrArg Subtype.val hxy), fun c => ?_⟩
    obtain ⟨x, hx⟩ := (exists_sheetClass_eq_iff hp hp1 c.1).2 c.2
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨AddEquiv.ofBijective f hf, fun x => sheetClass_shiftQ hp hp1 x,
    fun x => sheetClass_shiftT hp hp1 x⟩

end Leray

end Braid
