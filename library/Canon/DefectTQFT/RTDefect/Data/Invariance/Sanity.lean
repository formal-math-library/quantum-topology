import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinderMul
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.CupTurns
import Canon.Lemmas.DefectTQFT.RTDefect.LikeEnds
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetryMul
import Canon.Lemmas.DefectTQFT.RTDefect.UnlikeLines
import Canon.Lemmas.DefectTQFT.RTDefect.UnlikeWalls
import Canon.Lemmas.FurtherTheory.RTDefect.ChargedLines
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon

/-!
# Tests of invariant states

* The invariant states are those that the operators of the mapping cylinders of all symmetries fix.
* The operators of mapping cylinders compose like the symmetries.
* Inside a region and inside a wall all states are invariant.
* Between two lines over the same walls the invariant states are the morphisms that commute with the
  rotations of the walls.
* The exchange of two odd lines of super vector spaces changes the states of the point from which
  they leave.  So there are states that are not invariant, and only zero is.
* The symmetries of a decorated sphere are a group: one after the other they are a symmetry, and each
  can be undone.
* Symmetries carry lines to like ones: where two unlike lines leave a point, all states are
  invariant, and of three lines that arrive only like neighbours on the equator are exchanged.
* The invariant states are a linear subspace.
* The sphere around a point in a wall can be turned around the axis through its two punctures, and
  half turns exchange the pieces of the wall behind the equator and in front of it.
* Like walls pass equally many punctures.  So a sphere is not drawn with like walls if two closed
  walls of one label pass three punctures and two: the exchange of these walls is a symmetry that does
  not act on the punctures.
-/

noncomputable section

universe v

namespace DefectTQFT.RTDefect.InvarianceSanity

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.RTDefect Braid

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- **Mapping cylinders.**  A state `x` is invariant exactly if `Z(H_f) x = x` for the mapping
cylinders `H_f` of all symmetries `f` of the sphere.  With its lower row bent up, by any left duals,
`x` is a morphism from the unit to the product of the objects on the equator.  There `Z(H_f)` acts
by the ribbon braid of `f`: by the turns `ρ` of the strands and the braidings of their objects. -/
theorem isInvariant_iff_mappingCylinder {d : SphereDrawing P E}
    [LeftRigidCategory (regionProduct E d.regions).carrier] {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back} (x : PointLabel h)
    (like : HasLikeWalls d.around d.sphere d.strand) :
    x.IsInvariant like ↔ ∀ β π r (f : IsSymmetry d.around back d.sphere d.strand β π r),
      ∀ ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj,
        (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) →
          MappingCylinder.cylinderMap (MappingCylinder.ends_toPerm f) ρ x.hom = x.hom :=
  MappingCylinder.isInvariant_iff x like

section Composition

open MappingCylinder

variable {d : SphereDrawing P E} [LeftRigidCategory (regionProduct E d.regions).carrier]
  {back : ∀ b, Fin (d.marks b).length → ℕ} {β γ : BraidGroup (size d.marks)}
  {π π' : Equiv.Perm (Puncture d.marks)} {r r' : Puncture d.marks → ℤ}
  (ρ σ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj)
  (x : (orderedTensor fun i => (d.strand false i).obj) ⟶
    orderedTensor fun i => (d.strand true i).obj)

/-- **Mapping cylinders compose.**  If one symmetry follows another, `Z(H_f)` acts by the turns and
the braid of the first one and then by the braid of the second. -/
theorem cylinderMap_mul (f : IsSymmetry d.around back d.sphere d.strand β π r)
    (g : IsSymmetry d.around back d.sphere d.strand γ π' r') :
    cylinderMap (ends_toPerm (f.mul g)) ρ x =
      cylinderMap (ends_toPerm f) (fun _ _ => Iso.refl _) (cylinderMap (ends_toPerm g) ρ x) :=
  MappingCylinder.cylinderMap_mul _ _ _ ρ x

/-- If the first symmetry only turns the strands, its turns come before those of the second. -/
theorem cylinderMap_turn (f : IsSymmetry d.around back d.sphere d.strand β π r)
    (g : IsSymmetry d.around back d.sphere d.strand 1 π' r') :
    cylinderMap (ends_toPerm f) (fun b i => σ b i ≪≫ ρ b i) x =
      cylinderMap (ends_toPerm f) ρ (cylinderMap (ends_toPerm g) σ x) :=
  MappingCylinder.cylinderMap_turn _ _ ρ σ x

end Composition

/-- Inside a region all states are invariant. -/
theorem isInvariant_region (r : ι) (y : (bulkDrawing P E r).Label) :
    ∃ like, y.IsInvariant like :=
  isInvariant_bulkPoint P E r y

/-- Inside a wall all states are invariant. -/
theorem isInvariant_wall (w : WallLabel P) (h : IsRibbon (regionProduct E (ownRegions w)).twist)
    (y : (wallDrawing E w).Label) : ∃ like, y.IsInvariant like := by
  obtain ⟨g, hg⟩ := (rowEquiv k _ _).surjective y.hom
  exact isInvariant_wallPoint w h (hg.symm.trans (rowEquiv_apply k g))

/-- **Points on lines.**  Between two lines over the same walls the invariant states are the
morphisms that commute with the rotations of the walls. -/
theorem isInvariant_line_iff (x : LineLabel P E) (M : Bool → LineModule x)
    {y : (lineDrawing x M).Label} {f : (M false).obj ⟶ (M true).obj}
    (hy : y.hom = lineEquiv x M f) : (∃ like, y.IsInvariant like) ↔
      ∀ p hp h, f ≫ ((M true).rotation p hp h).hom = ((M false).rotation p hp h).hom ≫ f :=
  isInvariant_linePoint_iff x M hy

/-- **Unlike lines.**  If two unlike lines without walls leave a point and no others meet there, all
states are invariant. -/
theorem isInvariant_unlikeLines {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {hd : IsEquator d left right back}
    (hθ : IsTwist (regionProduct E d.regions).twist)
    (h₀ : (d.marks false).length = 0) (h₁ : (d.marks true).length = 2)
    {x y : {x : LineLabel P E // loopRegions x.region ⊆ d.regions}} (hxy : x ≠ y)
    (hx : x.1.size = 0) (hy : y.1.size = 0)
    (h : ∀ i : Fin (d.marks true).length, d.strand true i = .inl (if (i : ℕ) = 0 then x else y))
    (s : PointLabel hd) : ∃ like, s.IsInvariant like :=
  isInvariant_of_unlike hθ h₀ h₁ hxy hx hy h s

/-- **The order on the equator.**  If three lines without walls arrive, of which the first two are
alike, the equator meets the third one first, so that only the exchange of the last two places is a
symmetry. -/
theorem isSymmetry_exchange_iff {L : Fin 4 → Type v} (S : StratifiedComplex L 1) {X Y : Type v}
    {x y : X} (hxy : x ≠ y) (j : Fin 2) :
    (∃ π r, IsSymmetry (marks := fun b => if b then [] else [0, 1, 2]) (fun _ _ => [])
      (fun _ _ => 0) S (Y := Y) (fun _ i => .inl (if (i : ℕ) = 2 then y else x))
        (BraidGroup.σ (n := 3) j) π r) ↔ j = 1 := by
  have hσ (j : Fin 2) : BraidGroup.toPerm 3 (BraidGroup.σ (n := 3) j) =
      Equiv.swap j.castSucc j.succ := BraidGroup.toPerm_σ_eq_swap (n := 3) j
  constructor
  · rintro ⟨π, r, h, -⟩
    obtain ⟨hb, hl, hp⟩ := h ⟨false, (2 : Fin 3)⟩
    generalize π ⟨false, (2 : Fin 3)⟩ = q at hb hl hp
    obtain ⟨b, i⟩ := q
    obtain rfl : b = false := hb
    obtain rfl : i = (2 : Fin 3) := Fin.ext (of_not_not fun hi => hxy <| Sum.inl_injective <|
      (congrArg Sum.inl (if_neg hi)).symm.trans hl)
    have hp : (0 : Fin 3) = BraidGroup.toPerm 3 (BraidGroup.σ (n := 3) j) 0 := hp
    rw [hσ] at hp
    exact (by decide : ∀ j : Fin 2, 0 = Equiv.swap j.castSucc j.succ 0 → j = 1) j hp
  · rintro rfl
    refine ⟨Equiv.swap ⟨false, (0 : Fin 3)⟩ ⟨false, (1 : Fin 3)⟩, 0, ?_, ?_⟩
    · rintro ⟨_ | _, i⟩
      · change Fin 3 at i
        have h := congrArg (· i.rev) (hσ 1)
        fin_cases i <;> exact ⟨rfl, rfl, h.symm⟩
      · exact i.elim0
    · rintro q q' m m' ⟨l, u, u', hu, -⟩
      simp at hu

section Group

variable {L : Fin 4 → Type v} {S : StratifiedComplex L 1} {marks : Bool → List ℕ}
  {around : ∀ b, Fin (marks b).length → List ℕ} {back : ∀ b, Fin (marks b).length → ℕ}
  {X Y : Type v} {strand : ∀ b, Fin (marks b).length → X ⊕ Y}
  {β β' : BraidGroup (size marks)} {π π' : Equiv.Perm (Puncture marks)} {r r' : Puncture marks → ℤ}

/-- **Symmetries compose**: first the punctures are moved by `π'` and then by `π`, along the product
of the braids, and the turns of each puncture are added. -/
theorem isSymmetry_mul (h : IsSymmetry around back S strand β π r)
    (h' : IsSymmetry around back S strand β' π' r') :
    IsSymmetry around back S strand (β * β') (π * π') fun q => r' q + r (π' q) :=
  h.mul h'

/-- Every symmetry can be undone, and nothing need move. -/
theorem isSymmetry_inv (h : IsSymmetry around back S strand β π r) :
    IsSymmetry around back S strand β⁻¹ π⁻¹ (fun q => -r (π⁻¹ q)) ∧
      IsSymmetry around back S strand 1 1 0 :=
  ⟨h.inv, isSymmetry_one⟩

end Group

/-- The invariant states are a linear subspace. -/
theorem isInvariant_smul_add {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {hd : IsEquator d left right back}
    {x y z : PointLabel hd} {a : k} {like}
    (h : x.hom = a • y.hom + z.hom) (hy : y.IsInvariant like) (hz : z.IsInvariant like) :
    x.IsInvariant like :=
  DefectTQFT.RTDefect.isInvariant_smul_add h hy hz

/-- **Half turns.**  If both punctures of a wall are drawn in one row, the sphere can be turned
around the axis through them, by the same number of walls in opposite directions. -/
theorem isSymmetry_cup_iff (w : WallLabel P) (b row : Bool)
    (r : Puncture (cupDrawing E w b row).marks → ℤ) :
    IsSymmetry (cupDrawing E w b row).around (cupDrawing E w b row).back
      (cupDrawing E w b row).sphere (cupDrawing E w b row).strand 1 1 r ↔
      ∀ q q', q ≠ q' → r q + r q' = 0 :=
  DefectTQFT.RTDefect.isSymmetry_cup_iff E w b row r

/-- Like walls pass equally many punctures, if both are closed or both end at lines. -/
theorem card_eq_of_hasLikeWalls {L : Fin 4 → Type v} {S : StratifiedComplex L 1}
    {marks : Bool → List ℕ} {around : ∀ b, Fin (marks b).length → List ℕ} {X Y : Type v}
    {strand : ∀ b, Fin (marks b).length → X ⊕ Y} (h : HasLikeWalls around S strand)
    {t t' : Finset ℕ} {w : L 2} (ht : S.label t = some ⟨2, w⟩) (ht' : S.label t' = some ⟨2, w⟩)
    (hc : (∀ q, IsOn S q t → (strand q.1 q.2).isRight) ↔
      ∀ q, IsOn S q t' → (strand q.1 q.2).isRight) :
    Nat.card {q // IsOn S q t ∧ (strand q.1 q.2).isRight} =
      Nat.card {q // IsOn S q t' ∧ (strand q.1 q.2).isRight} := by
  have key {t t' : Finset ℕ} (ht : S.label t = some ⟨2, w⟩) (ht' : S.label t' = some ⟨2, w⟩)
      (hc : (∀ q, IsOn S q t → (strand q.1 q.2).isRight) ↔
        ∀ q, IsOn S q t' → (strand q.1 q.2).isRight) :
      Nat.card {q // IsOn S q t ∧ (strand q.1 q.2).isRight} ≤
        Nat.card {q // IsOn S q t' ∧ (strand q.1 q.2).isRight} := by
    have hi (t : Finset ℕ) : (∀ q, IsOn S q t → (strand q.1 q.2).isRight) ↔
        ∀ q, IsOn S q t → IsOn S q t ∧ (strand q.1 q.2).isRight :=
      forall_congr' fun q => ⟨fun h h' => ⟨h', h h'⟩, fun h h' => (h h').2⟩
    obtain ⟨e, he⟩ := h t t' w ht ht' ((hi t).symm.trans (hc.trans (hi t')))
    exact Nat.card_le_card_of_injective (fun q => ⟨e q.1, (he q.1 q.2).1⟩) fun q q' h =>
      Subtype.ext (e.injective (congrArg Subtype.val h))
  exact (key ht ht' hc).antisymm (key ht' ht hc.symm)

/-- **Unlike walls.**  A sphere is not drawn with like walls if two closed walls of one label pass
three punctures and two. -/
theorem not_hasLikeWalls_unlikeDrawing (w : WallLabel P) :
    ¬ HasLikeWalls (unlikeDrawing E w).around (unlikeDrawing E w).sphere
      (unlikeDrawing E w).strand := by
  intro h
  have on (b : Bool) (i : Fin (unlikeMarks b).length) {c : ℕ} (hc : c < 2) :
      IsOn (unlikeDrawing E w).sphere (⟨b, i⟩ : Puncture (unlikeDrawing E w).marks) {c} ↔
        (unlikeMarks b)[i] % 2 = c := exists_onWall_iff E w b i hc
  obtain ⟨e, he⟩ := h {0} {1} w (label_unlikeDrawing E w 0 (by decide))
    (label_unlikeDrawing E w 1 (by decide))
    (iff_of_true (fun q hq => ⟨hq, rfl⟩) fun q hq => ⟨hq, rfl⟩)
  have key (i : Fin 3) (hi : (unlikeMarks true)[i] % 2 = 0) :
      e ⟨true, i⟩ = ⟨true, (1 : Fin 3)⟩ := by
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := he ⟨true, i⟩ ⟨(on true i (by decide)).2 hi, rfl⟩
    generalize e ⟨true, i⟩ = q at h₁ h₂
    obtain ⟨b, j⟩ := q
    obtain rfl : b = true := h₂
    have hj : ∀ j : Fin 3, (unlikeMarks true)[j] % 2 = 1 → j = 1 := by decide
    exact congrArg (Sigma.mk true) (hj j ((on true j (by decide)).1 h₁))
  exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 (e.injective ((key 0 rfl).trans (key 2 rfl).symm))).2)
    (by decide : (0 : Fin 3) ≠ 2)

/-- **Two odd lines.**  The point from which two odd lines of super vector spaces leave has states
that are not invariant: a symmetry exchanges the lines and changes the sign. -/
theorem exists_not_isInvariant :
    ∃ (P : ∀ _ _ : PUnit.{2}, FoldedProduct ℚ (Iso.refl (𝟭 SuperLines)) (Iso.refl (𝟭 SuperLines)))
      (E : ∀ {n : ℕ} (_ : Fin n → PUnit.{2}),
        RegionProduct ℚ (C := fun _ : Fin n => SuperLines) fun _ => Iso.refl (𝟭 SuperLines)) (h : _)
      (d : SphereDrawing (C := fun _ => SuperLines) P E) (left right : ℕ) (back : _)
      (hd : IsEquator d left right back) (y : PointLabel hd),
        (d.marks false).length = 0 ∧ (d.marks true).length = 2 ∧
        (∀ i : Fin (d.marks true).length, d.sphere.label {(d.marks true)[i]} =
          some ⟨1, bulkLine (C := fun _ => SuperLines) P E ⟨⟩ ⟨⟨1⟩⟩ h rfl⟩) ∧
        ∃ like, ¬ y.IsInvariant like := by
  have hr : IsRibbon (Iso.refl (𝟭 SuperLines)) := ⟨isTwist_superLines, fun _ => rightAdjointMate_id⟩
  let P (_ _ : PUnit.{2}) : FoldedProduct ℚ (Iso.refl (𝟭 SuperLines)) (Iso.refl (𝟭 SuperLines)) :=
    constructedFoldedProduct (k := ℚ) isTwist_superLines isTwist_superLines
      (IsSplitSemisimple.pointed _) (IsSplitSemisimple.pointed _)
  let E {n : ℕ} (_ : Fin n → PUnit.{2}) :
      RegionProduct ℚ (C := fun _ : Fin n => SuperLines) fun _ => Iso.refl (𝟭 SuperLines) :=
    constructedRegionProduct (k := ℚ) (θ := fun _ => Iso.refl (𝟭 SuperLines))
      (fun _ => isTwist_superLines) fun _ => IsSplitSemisimple.pointed _
  obtain ⟨d, left, right, back, hd, y, hw, h₀, h₁, hl, hy⟩ := exists_state_of_odd
    (C := fun _ : PUnit.{2} => SuperLines) (θ := fun _ => Iso.refl (𝟭 SuperLines)) (P := P) (E := E)
    (r := ⟨⟩) (X := ⟨⟨1⟩⟩) (isRibbon_regionProduct _ fun _ => hr) rfl
    (f := (Pointed.isoOfUnit 1 rfl).hom) fun h => one_ne_zero (congrArg Pointed.scalar h)
  refine ⟨P, E, _, d, left, right, back, hd, y, h₀, h₁, hl, fun t _ w h => (hw t w h).elim,
    fun hi => hy ?_⟩
  refine hom_eq_zero_of_odd (C := fun _ : PUnit.{2} => SuperLines)
    (θ := fun _ => Iso.refl (𝟭 SuperLines)) (P := P) (E := E) (r := ⟨⟩) (X := ⟨⟨1⟩⟩) _ rfl
    (Pointed.hom_ext ?_) two_ne_zero hi hw h₀ h₁ hl
  change ((Units.map (Int.castRingHom ℚ : ℤ →* ℚ) (Pointed.superSign 1 1) : ℚˣ) : ℚ) = -1
  simp [Pointed.superSign]

end DefectTQFT.RTDefect.InvarianceSanity

end
