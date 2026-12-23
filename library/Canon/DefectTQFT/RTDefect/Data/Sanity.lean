import Canon.DefectTQFT.RTDefect.Data
import Canon.DefectTQFT.RTDefect.Data.Sides
import Canon.DefectTQFT.RTDefect.Data.Witnesses.FramedLine
import Canon.DefectTQFT.RTDefect.Data.Witnesses.OneCategory
import Canon.DefectTQFT.RTDefect.FoldedProduct.Sanity
import Canon.Lemmas.DefectTQFT.RTDefect.EtaleFrobenius
import Canon.Lemmas.DefectTQFT.RTDefect.InvariantPoints
import Canon.Lemmas.DefectTQFT.RTDefect.LikeEnds
import Canon.Lemmas.DefectTQFT.RTDefect.PointSigns
import Canon.Lemmas.DefectTQFT.RTDefect.RegionAlgebra
import Canon.Lemmas.DefectTQFT.RTDefect.RegionLabels
import Canon.Lemmas.FurtherTheory.DefectTQFT.CircleFold
import Canon.Lemmas.FurtherTheory.RTDefect.ChargedLines
import Canon.Lemmas.FurtherTheory.RTDefect.DrawnPoints
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherTheory.RTDefect.TransparentLine
import Canon.TensorCat.LagrangianAlgebra
import Canon.Lemmas.FurtherTheory.RTDefect.EqualWalls
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Tests of the defect data of theories with surface defects

* Around a surface from `i` to `j` the point in `i` is negative and that in `j` positive, the
  other sign exchanges them, and the class of this sphere determines both regions.
* A line without walls is circled in its region alone.
* Whatever source, target and folding maps are read off the spheres, they are the two regions of
  a surface and the cyclic list of the walls of a line along its positive loop, each with the
  sign that this loop gives it; consecutive walls share a region.
* In the local model of a bordism at a point of a line, the frame of a wall followed by the
  tangent of the positive loop has the sign of the wall, and space is positively oriented.
* For modular categories the products exist and those of two members are modular; two regions
  carrying the semion category have two labels; the data of one category have one label of regions.
* A label of surfaces is a Frobenius algebra with `Δ ≫ μ = 𝟙` and `ε ∘ η = dim A`; the group
  algebra of the lines graded by `ℤ/3` and the unit label different surfaces, and every Lagrangian
  algebra with trivial twist labels one.
* If only the surfaces of a set are admitted, the lines and points are those around which there are
  no others, with the same spheres.  For one category and the surfaces `A ⊠ 1` these are the data
  that its Δ-separable symmetric Frobenius algebras `A` and the cyclic multimodules over them form.
* An object labels a line that meets no surface if and only if its twist is trivial, so the semion
  labels none.  With a transparent surface as its frame, any object with commuting actions of such
  algebras labels a line.
* The defect data of one category are a part of those of a family, and inside its region there are
  no other labels, up to the names of the algebras.
* Labels of regions are told apart and exhaust their dimension, whichever surfaces are admitted, and
  given surfaces have the same regions on their sides.
* Regions, surfaces and lines have points on them, around which the sphere is the local picture of
  the stratum; of the lines at a point those of its own sign are the target of its morphism.
* The points between two lines over the same walls are the morphisms of cyclic multimodules, which
  commute with the rotations, and no point but zero is the end of two odd lines.
* Another choice of the products gives the same labels of surfaces, up to an equivalence.
* For two regions carrying the pointed category of `2 ^ (x y)` there are labels of every
  dimension, among them a surface between the two regions, whose spheres of the two signs differ.
-/

noncomputable section

universe v

namespace DefectTQFT.RTDefect.DataSanity

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.StratifiedComplex FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- A surface from `i` to `j` has its negative point in `i` and its positive one in `j`. -/
theorem adjacency_surface_pos {i j : ι} (A : SurfaceLabel (P i j)) :
    (rtDefectData P E).adjacency 2 (⟨i, j, A⟩ : WallLabel P) 1 =
      Class.mk (twoPointSphere (bulkLabel P E i) (bulkLabel P E j)) :=
  rfl

/-- The negative sign exchanges the two regions. -/
theorem adjacency_surface_neg {i j : ι} (A : SurfaceLabel (P i j)) :
    (rtDefectData P E).adjacency 2 (⟨i, j, A⟩ : WallLabel P) (-1) =
      Class.mk (twoPointSphere (bulkLabel P E j) (bulkLabel P E i)) :=
  reverse_twoPointSphere (L := (rtDefectData P E).Label) _ _

/-- The sphere of a surface determines its two sides. -/
theorem adjacency_surface_iff {i j a b : ι} (A : SurfaceLabel (P i j)) :
    (rtDefectData P E).adjacency 2 (⟨i, j, A⟩ : WallLabel P) 1 =
        Class.mk (twoPointSphere (bulkLabel P E a) (bulkLabel P E b)) ↔ a = i ∧ b = j :=
  (leadsBetween_bulkLabel_iff P E ⟨i, j, A⟩ a b).trans (and_congr eq_comm eq_comm)

/-- Between different regions the two signs have different spheres. -/
theorem adjacency_surface_ne {i j : ι} (hij : i ≠ j) (A : SurfaceLabel (P i j)) :
    (rtDefectData P E).adjacency 2 (⟨i, j, A⟩ : WallLabel P) (-1) ≠
      (rtDefectData P E).adjacency 2 (⟨i, j, A⟩ : WallLabel P) 1 := by
  rw [adjacency_surface_neg, adjacency_surface_pos, Ne, twoPointSphere_eq_iff]
  exact fun h => hij h.2

variable {P E} in
/-- A line without walls is in one region. -/
private theorem region_eq (x : LineLabel P E) (hx : x.size = 0) (a : Fin (x.size + 1)) :
    x.region a = x.region 0 := by
  obtain ⟨_, region, _⟩ := x
  subst hx
  exact congrArg region (Subsingleton.elim (α := Fin 1) a 0)

/-- A line without walls is circled in the region of its only sector. -/
theorem adjacency_line_without_walls (x : LineLabel P E) (hx : x.size = 0)
    {S : StratifiedComplex (rtDefectData P E).Label 2}
    (hS : Class.mk S = (rtDefectData P E).adjacency 1 x 1) {s : Finset ℕ}
    {y : Σ i, (rtDefectData P E).Label i} (hy : S.label s = some y) :
    y = ⟨3, bulkLabel P E (x.region 0)⟩ := by
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hS
  obtain ⟨t, ht⟩ := e.exists_label_eq hy
  simp only [StratifiedComplex.reverse, circleSphere, circleLabel, circleVertexLabel, hx] at ht
  split_ifs at ht <;>
    first
      | (obtain rfl := Option.some.inj ht; exact congrArg _ (region_eq x hx _))
      | omega

/-- The region after the wall `a`. -/
private theorem ofNat_eq_succ {n : ℕ} (a : Fin n) : Fin.ofNat (n + 1) (a + 1) = a.succ :=
  Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ a.isLt))

/-- The sphere of a line runs against the numbering of the walls, that is against the positive
loop: the point of a wall has the opposite sign and the edge after it, which lies in the sector of
that number, is negative for increasing vertices unless it closes the circle. -/
theorem adjacency_line_wall (x : LineLabel P E) (a : Fin x.size) :
    ∃ S : StratifiedComplex (rtDefectData P E).Label 2,
      Class.mk S = (rtDefectData P E).adjacency 1 x 1 ∧
        ∃ v, S.label {v} = some ⟨2, ((x.wall a).1 : (rtDefectData P E).Label 2)⟩ ∧
          S.orient {v} = -x.sign a ∧
          S.label {v, v + 1} = some ⟨3, bulkLabel P E (x.region a.succ)⟩ ∧
          S.orient {v, v + 1} = -1 := by
  have h3 : 3 * (a : ℕ) + 2 < circleSize x.size := by
    have := a.isLt
    simp only [circleSize]
    omega
  refine ⟨_, rfl, 3 * (a : ℕ), ?_⟩
  have hw : 3 * (a : ℕ) / 3 < x.size ∧ 3 * (a : ℕ) % 3 = 0 := ⟨by omega, by omega⟩
  have ha : (⟨3 * (a : ℕ) / 3, hw.1⟩ : Fin x.size) = a := Fin.ext (by simp)
  let S : StratifiedComplex (rtDefectData P E).Label 2 :=
    circleSphere (fun i => ((x.wall i).1, x.sign i)) fun j => x.region (Fin.ofNat _ (j + 1))
  have hl : S.label {3 * (a : ℕ)} = some ⟨2, ((x.wall a).1 : (rtDefectData P E).Label 2)⟩ := by
    refine (circleLabel_singleton _ _ (by omega)).trans ?_
    simp only [circleVertexLabel, dif_pos hw, ha]
  have hne : ({3 * (a : ℕ), 3 * (a : ℕ) + 1} : Finset ℕ) ≠ {0, circleSize x.size - 1} := fun h => by
    have h' : circleSize x.size - 1 ∈ ({3 * (a : ℕ), 3 * (a : ℕ) + 1} : Finset ℕ) := by
      rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    omega
  have he : S.label {3 * (a : ℕ), 3 * (a : ℕ) + 1} =
      some ⟨3, bulkLabel P E (x.region a.succ)⟩ := by
    change circleLabel _ _ _ = _
    simp only [circleLabel, if_neg hne]
    have hs : ({3 * (a : ℕ), 3 * (a : ℕ) + 1} : Finset ℕ).sup id = 3 * (a : ℕ) + 1 := by simp
    have hc : ({3 * (a : ℕ), 3 * (a : ℕ) + 1} : Finset ℕ).card = 2 := by simp
    rw [if_neg (by rw [hc]; simp), if_pos ⟨hc, fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      exact Finset.mem_range.2 (by omega), by rw [hs]; simp⟩, hs]
    simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (show 0 < 3 by omega)]
    exact congrArg (fun j => (some ⟨3, bulkLabel P E (x.region j)⟩ :
      Option (Σ i, (rtDefectData P E).Label i))) (ofNat_eq_succ a)
  refine ⟨hl, ?_, he, ?_⟩
  · refine (orient_reverse (P := S) ⟨_, hl, rfl⟩).trans
      (congrArg Neg.neg ((isTop_circleSphere_wall _ _ (by omega) hw).trans ?_))
    simp
  · refine (orient_reverse (P := S) ⟨_, he, by simp⟩).trans
      (congrArg Neg.neg ((if_pos ⟨_, he, by simp⟩).trans ?_))
    simp [hne]

/-- **Given surfaces.**  The data with the surfaces in `W` are the part of the data with all
surfaces that has the surfaces in `W` and the lines and points around which there are no others. -/
theorem exists_part (W : Set (WallLabel P)) :
    ∃ f : ∀ i, (rtDefectData P E (some W)).Label i → (rtDefectData P E).Label i,
      (∀ i x ε, ((rtDefectData P E (some W)).adjacency i x ε).mapLabel f =
        (rtDefectData P E).adjacency i (f _ x) ε) ∧
      (∀ i, (f i).Injective) ∧ (f 3).Surjective ∧ Set.range (f 2) = W ∧
      ∀ i : Fin 3, i ≠ 2 → ∀ x, x ∈ Set.range (f i.castSucc) ↔
        ∀ S s w, Class.mk S = (rtDefectData P E).adjacency i x 1 → S.label s = some ⟨2, w⟩ →
          w ∈ W := by
  have hW := (rtDefectData P E).mapLabel_restrictedAdjacency (adjacency_mem_range_labelsWith P E W)
  refine ⟨fun _ x => x.1, hW, fun _ => Subtype.val_injective,
    fun x => ⟨⟨x, trivial⟩, rfl⟩, Subtype.range_coe, fun i hi x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, rfl⟩ S s w hS hs
    obtain ⟨K, hK⟩ := ((rtDefectData P E (some W)).adjacency i x 1).exists_rep
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS.trans ((hW i x 1).symm.trans (congrArg _ hK.symm)))
    obtain ⟨t, ht⟩ := e.exists_label_eq hs
    obtain ⟨⟨j, y⟩, -, hy⟩ := Option.map_eq_some_iff.1 ht
    cases hy
    exact y.2
  · refine ⟨⟨x, ?_⟩, rfl⟩
    match i, hi, x with
    | 0, _, x => exact fun s w hs => h _ s w rfl (congrArg (Option.map _) hs)
    | 1, _, x =>
      intro a
      obtain ⟨S, hS, v, hv, -⟩ := adjacency_line_wall P E x a
      exact h S _ _ hS hv
    | 2, hi, _ => exact absurd rfl hi

/-- Different regions have different labels, and all labels of regions are theirs, whichever
surfaces are admitted. -/
theorem bulkLabel_bijective (W : Option (Set (WallLabel P))) :
    Function.Bijective fun i => bulkLabel P E i W :=
  match W with
  | none => ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
  | some _ => ⟨fun _ _ h => congrArg Subtype.val h, fun x => ⟨x.1, rfl⟩⟩

/-- Given surfaces lead between the same regions: with the surfaces in `W` alone, the negative point
beside one of them is in its source and the positive one in its target. -/
theorem adjacency_given_surface (W : Set (WallLabel P)) {w : WallLabel P} (hw : w ∈ W) :
    (rtDefectData P E (some W)).adjacency 2 (⟨w, hw⟩ : W) 1 =
      Class.mk (twoPointSphere (bulkLabel P E w.source (some W))
        (bulkLabel P E w.target (some W))) :=
  Class.mapLabel_injective (fun _ => Subtype.val_injective)
    (((rtDefectData P E).mapLabel_restrictedAdjacency (adjacency_mem_range_labelsWith P E W) 2
      ⟨w, hw⟩ 1).trans (congrArg Class.mk (mapLabel_twoPointSphere
        (fun i (x : labelsWith P E W i) => x.1) ⟨w.source, trivial⟩ ⟨w.target, trivial⟩)).symm)

/-- Every reading of the spheres has the two regions of a surface as its source and target. -/
theorem reading_sides (A : AdjacencyReading (rtDefectData P E)) {i j : ι}
    (x : SurfaceLabel (P i j)) :
    A.source (⟨i, j, x⟩ : WallLabel P) = bulkLabel P E i ∧
      A.target (⟨i, j, x⟩ : WallLabel P) = bulkLabel P E j := by
  have h := (A.adjacency_surface (⟨i, j, x⟩ : WallLabel P)).symm.trans
    (adjacency_surface_pos P E x)
  exact twoPointSphere_eq_iff.1 h

/-- Every reading of the spheres folds a line with walls to their list in the cyclic order of
the positive loop, each with the sign that the loop gives it, and a line without walls to the
label of its region. -/
theorem reading_fold (A : AdjacencyReading (rtDefectData P E)) (x : LineLabel P E) :
    A.fold x = if x.size = 0 then .inl (bulkLabel P E (x.region 0))
      else .inr (Cycle.ofList (List.ofFn fun a =>
        (((x.wall a).1 : (rtDefectData P E).Label 2), x.sign a))) :=
  (FurtherTheory.DefectFold.fold_reversedCircle A
    (fun a => (((x.wall a).1 : (rtDefectData P E).Label 2), x.sign a))
    (fun j => bulkLabel P E (x.region (Fin.ofNat _ (j + 1)))) x rfl
    (isDefectSphere_lineCircle P E _ x).reverse).trans
      (ite_congr rfl (fun h => congrArg Sum.inl (region_eq x h _)) fun _ => rfl)

/-- Such readings exist. -/
theorem exists_reading : Nonempty (AdjacencyReading (rtDefectData P E)) :=
  exists_adjacencyReading _

/-- In that list the second region of each signed wall is the first of the next one, the two
regions of a negative wall being exchanged. -/
theorem reading_fold_chain (x : LineLabel P E) (hx : x.size ≠ 0) :
    (Cycle.ofList (List.ofFn fun a =>
        (((x.wall a).1 : (rtDefectData P E).Label 2), x.sign a))).Chain fun a b =>
      DefectData₃.signedEnd (fun w : (rtDefectData P E).Label 2 => (w : WallLabel P).source)
          (fun w => (w : WallLabel P).target) b =
        DefectData₃.signedEnd (fun w : (rtDefectData P E).Label 2 => (w : WallLabel P).target)
          (fun w => (w : WallLabel P).source) a := by
  obtain ⟨A⟩ := exists_reading P E
  have hs : A.source = fun w : (rtDefectData P E).Label 2 => (w : WallLabel P).source :=
    funext fun w => (reading_sides P E A (w : WallLabel P).surface).1
  have ht : A.target = fun w : (rtDefectData P E).Label 2 => (w : WallLabel P).target :=
    funext fun w => (reading_sides P E A (w : WallLabel P).surface).2
  have h := (A.fold_chain x _ ((reading_fold P E A x).trans (if_neg hx))).2
  rwa [hs, ht] at h

/-- The line without walls of an object of trivial twist folds to the label of its region. -/
theorem reading_fold_bulkLine (A : AdjacencyReading (rtDefectData P E)) (r : ι) (X : C r)
    (h : IsRibbon (regionProduct E (insideRegions r 0)).twist) (hX : (θ r).hom.app X = 𝟙 X) :
    A.fold (bulkLine P E r X h hX : LineLabel P E) = .inl (bulkLabel P E r) :=
  (reading_fold P E A (bulkLine P E r X h hX)).trans (if_pos rfl)

/-- **Lines without surfaces.**  Lines have no framing, so an object of a region labels a line that
meets no surface if and only if its twist is trivial. -/
theorem exists_line_without_walls_iff [∀ i, RightRigidCategory (C i)] (hθ : ∀ i, IsRibbon (θ i))
    (r : ι) (X : C r) :
    (∃ x : (rtDefectData P E).Label 1, LineLabel.size x = 0 ∧ HasObject x X) ↔
      (θ r).hom.app X = 𝟙 X :=
  ⟨fun ⟨x, hn, hX⟩ => twist_of_line_without_walls x hn hX, fun h =>
    ⟨bulkLine P E r X (isRibbon_regionProduct _ fun _ => hθ _) h, rfl, mem_insideRegions r 0,
      ⟨Iso.refl _⟩⟩⟩

open groupCohomology TensorCat.VecG in
/-- **The semion needs a frame.**  The semion category is modular.  Its simple object of nontrivial
twist labels a line at which a transparent surface ends, but none that meets no surface. -/
theorem exists_semion_line :
    ∃ X : VecG ℂ (mulAbelianCocycles₃.toCocycle semion), Simple X ∧
      ∀ (P : ∀ _ _ : PUnit.{2}, FoldedProduct ℂ (twist semion) (twist semion))
        (E : ∀ {n : ℕ} (_ : Fin n → PUnit.{2}),
          RegionProduct ℂ (C := fun _ : Fin n => VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
            fun _ => twist semion),
        let D := rtDefectData (θ := fun _ => twist semion) P E
        (∃ x : D.Label 1, LineLabel.size x = 1 ∧ HasObject (r := ⟨⟩) x X) ∧
          ¬ ∃ x : D.Label 1, LineLabel.size x = 0 ∧ HasObject (r := ⟨⟩) x X := by
  have hm := isModular_semion
  have := hm.1.1
  let X := (semionClass genTwo).out
  have hX : (twist semion).hom.app X ≠ 𝟙 X := fun h => by
    have h' := twistScalar_smul_id ℂ (twist semion)
      (IsLocallyFinite.bijective_algebraMap_end ℂ X)
    rw [twistScalar_semionClass, if_pos rfl, h] at h'
    have h₀ : (Complex.I - 1) • 𝟙 X = 0 := by rw [sub_smul, h', one_smul, sub_self]
    refine (smul_eq_zero.1 h₀).elim (fun h => ?_) (id_nonzero X)
    exact absurd (congrArg Complex.re h) (by norm_num)
  refine ⟨X, inferInstance, fun P E => ⟨?_, fun ⟨x, hn, hx⟩ =>
    hX (twist_of_line_without_walls x hn hx)⟩⟩
  obtain ⟨x, hn, hx, -⟩ := exists_line_of_root (P := P) (E := E) (fun _ => hm.1.2) ⟨⟩ 1 X
    ((twist semion).app X) (congrArg Iso.hom (pow_one (M := Aut X) _))
  exact ⟨x, hn, hx⟩

/-- The data of one category: all regions have one label. -/
theorem subsingleton_label_three [Subsingleton ι] :
    Subsingleton ((rtDefectData P E).Label 3) :=
  ⟨fun a b => eq_bulkLabel P E (b : ι) none a⟩

/-- With one category every label of regions is its label, so that every surface has it on both
sides. -/
theorem adjacency_surface_single [Unique ι] (x : (rtDefectData P E).Label 2) :
    (rtDefectData P E).adjacency 2 x 1 =
      Class.mk (twoPointSphere (bulkLabel P E default) (bulkLabel P E default)) := by
  obtain ⟨i, j, A⟩ := (x : WallLabel P)
  rw [adjacency_surface_pos, Unique.eq_default i, Unique.eq_default j]

open MonObj ComonObj in
/-- Every label of surfaces between `i` and `j` is that of an algebra in `P i j` whose
comultiplication is a section of the product and whose counit has the dimension as value at the
unit. -/
theorem surface_laws (x : (rtDefectData P E).Label 2) :
    ∃ (i j : ι) (A : SurfaceLabel (P i j)), (⟨i, j, A⟩ : WallLabel P) = x ∧
      Δ[A.obj] ≫ μ[A.obj] = 𝟙 A.obj ∧ η[A.obj] ≫ ε[A.obj] = ribbonDim (P i j).twist A.obj :=
  ⟨(x : WallLabel P).source, (x : WallLabel P).target, (x : WallLabel P).surface, rfl,
    letI := (P (x : WallLabel P).source (x : WallLabel P).target).pivotal
    (x : WallLabel P).surface.isDeltaSeparableSymmetric.comul_mul,
    one_counit_eq_ribbonDim (P _ _).isTwist _
      (x : WallLabel P).surface.isDeltaSeparableSymmetric⟩

open MonObj in
/-- Its product is associative and has a unit. -/
theorem surface_mul_assoc (x : (rtDefectData P E).Label 2) :
    ∃ (i j : ι) (A : SurfaceLabel (P i j)), (⟨i, j, A⟩ : WallLabel P) = x ∧
      μ[A.obj] ▷ A.obj ≫ μ[A.obj] = (α_ _ _ _).hom ≫ A.obj ◁ μ[A.obj] ≫ μ[A.obj] ∧
      η[A.obj] ▷ A.obj ≫ μ[A.obj] = (λ_ A.obj).hom :=
  ⟨(x : WallLabel P).source, (x : WallLabel P).target, (x : WallLabel P).surface, rfl,
    MonObj.mul_assoc _, MonObj.one_mul _⟩

open MonObj ComonObj in
/-- Its comultiplication is linear over it. -/
theorem surface_mul_comul (x : (rtDefectData P E).Label 2) :
    ∃ (i j : ι) (A : SurfaceLabel (P i j)), (⟨i, j, A⟩ : WallLabel P) = x ∧
      Δ[A.obj] ▷ A.obj ≫ (α_ _ _ _).hom ≫ A.obj ◁ μ[A.obj] = μ[A.obj] ≫ Δ[A.obj] :=
  ⟨(x : WallLabel P).source, (x : WallLabel P).target, (x : WallLabel P).surface, rfl,
    (FrobeniusObj.mul_comul _).symm⟩

/-- **Lagrangian algebras label surfaces.** In a ribbon fusion category `C ⊠ D^rev` every Lagrangian
algebra with trivial twist is the algebra of a surface that leads from the region of `C` to that of
`D`. -/
theorem exists_surface_of_isLagrangianAlgebra [IsAlgClosed k] {i j : ι}
    [IsFusion k (P i j).carrier] (h : IsRibbon (P i j).twist) (A : (P i j).carrier) [MonObj A]
    (hA : IsLagrangianAlgebra k A) (hA' : (P i j).twist.hom.app A = 𝟙 A) :
    ∃ B : SurfaceLabel (P i j), (⟨B.obj⟩ : Mon (P i j).carrier) = ⟨A⟩ ∧
      LeadsBetween (D := rtDefectData P E) ⟨i, j, B⟩ (bulkLabel P E i) (bulkLabel P E j) := by
  obtain ⟨F, hF, hs, -⟩ := exists_deltaSeparableSymmetric_of_isCondensable h hA.1 hA'
  exact ⟨⟨A, hs⟩, by rw [← hF], rfl⟩

/-- In the local model of a line along the vertical axis: a point to the east of the axis. -/
abbrev east : Fin 3 → ℝ := ![1, 0, 0]

/-- A point to the east of the axis, further along the positive loop, which runs to the north. -/
abbrev further : Fin 3 → ℝ := ![1, 1, 0]

/-- A point of the axis, below its centre `0`. -/
abbrev below : Fin 3 → ℝ := ![0, 0, -1]

/-- The vertex of the completed link at the vertex `v` of the link. -/
abbrev rim (v : ℕ) : ℕ := 2 * v + 1

variable {P E} in
/-- The link `S` of a point of the line `x`, completed by this point. -/
abbrev completed (x : LineLabel P E) (S : StratifiedComplex (rtDefectData P E).Label 2) :
    StratifiedComplex (rtDefectData P E).Label 1 :=
  joinSphere (L := (rtDefectData P E).Label) 1 ⟨1, x⟩ 1 S

/-- Both parts of the local model, that of a wall and that of the region after it. -/
private theorem line_model (x : LineLabel P E) (a : Fin x.size) :
    ∃ S : StratifiedComplex (rtDefectData P E).Label 2,
      Class.mk S = (rtDefectData P E).adjacency 1 x 1 ∧
      let J := completed x S
      let w := rim (3 * a)
      let u := rim (3 * a + 1)
      J.label {w, 2} = some ⟨2, ((x.wall a).1 : (rtDefectData P E).Label 2)⟩ ∧
        0 < ((x.sign a * (J.orient {w, 2} * shuffleSign {w} {2}) : ℤˣ) : ℝ) *
          (Matrix.of ![below - east, -east, ![0, 1, 0]]).det ∧
        J.label {w, u, 2} = some ⟨3, bulkLabel P E (x.region a.succ)⟩ ∧
        0 < ((J.orient {w, u, 2} * shuffleSign {w, u} {2} : ℤˣ) : ℝ) *
          (Matrix.of ![further - east, below - east, -east]).det := by
  let K : StratifiedComplex (rtDefectData P E).Label 2 :=
    circleSphere (fun i => (((x.wall i).1 : (rtDefectData P E).Label 2), x.sign i))
      fun j => bulkLabel P E (x.region (Fin.ofNat _ (j + 1)))
  refine ⟨K.reverse, rfl, ?_⟩
  intro J w u
  have h3 : 3 * (a : ℕ) + 2 < circleSize x.size := by
    have := a.isLt
    simp only [circleSize]
    omega
  have hlt : (3 * (a : ℕ) + 1) % circleSize x.size = 3 * (a : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
  have hd : 3 * (a : ℕ) / 3 < x.size ∧ 3 * (a : ℕ) % 3 = 0 := ⟨by omega, by omega⟩
  have ha : (⟨3 * (a : ℕ) / 3, hd.1⟩ : Fin x.size) = a := Fin.ext (by simp)
  have hl : K.label {3 * (a : ℕ)} =
      some ⟨2, ((x.wall a).1 : (rtDefectData P E).Label 2)⟩ := by
    refine (circleLabel_singleton _ _ (by omega)).trans ?_
    simp only [circleVertexLabel, dif_pos hd, ha]
  have hl' : K.label {3 * (a : ℕ), 3 * (a : ℕ) + 1} =
      some ⟨3, bulkLabel P E (x.region a.succ)⟩ := by
    refine (hlt ▸ circleLabel_edge _ _ (i := 3 * (a : ℕ)) (by omega)).trans ?_
    simp only [Nat.mul_div_cancel_left _ (show 0 < 3 by omega), ofNat_eq_succ]
  have ho : K.reverse.orient {3 * (a : ℕ)} = -x.sign a := by
    refine (orient_reverse (P := K) ⟨_, hl, rfl⟩).trans
      (congrArg Neg.neg ((isTop_circleSphere_wall _ _ (by omega) hd).trans ?_))
    simp
  have ho' : K.reverse.orient {3 * (a : ℕ), 3 * (a : ℕ) + 1} = -1 := by
    refine (orient_reverse (P := K) ⟨_, hl', by simp⟩).trans (congrArg Neg.neg ?_)
    refine (hlt ▸ orient_circleSphere_edge _ _ (i := 3 * (a : ℕ)) (by omega)).trans ?_
    simp
  obtain ⟨hw, hw'⟩ := FurtherTheory.DefectFold.joinSphere_line (L := (rtDefectData P E).Label)
    x K.reverse (v := 3 * (a : ℕ)) hl hl'
  refine ⟨hw.1, ?_, hw'.1, ?_⟩
  · rw [hw.2, ho]
    rcases Int.units_eq_one_or (x.sign a) with h | h <;>
      norm_num [h, east, below, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
  · rw [hw'.2, ho']
    norm_num [east, below, further, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]

/-- In the link of a point of a line, completed by that point as the last vertex and placed with it
at the centre: the frame of a wall followed by the tangent of the positive loop has the sign of the
wall. -/
theorem line_model_wall (x : LineLabel P E) (a : Fin x.size) :
    ∃ S : StratifiedComplex (rtDefectData P E).Label 2,
      Class.mk S = (rtDefectData P E).adjacency 1 x 1 ∧
      let J := completed x S
      let w := rim (3 * a)
      J.label {w, 2} = some ⟨2, ((x.wall a).1 : (rtDefectData P E).Label 2)⟩ ∧
        0 < ((x.sign a * (J.orient {w, 2} * shuffleSign {w} {2}) : ℤˣ) : ℝ) *
          (Matrix.of ![below - east, -east, ![0, 1, 0]]).det :=
  (line_model P E x a).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- In the same place the region after the wall has the orientation of space. -/
theorem line_model_region (x : LineLabel P E) (a : Fin x.size) :
    ∃ S : StratifiedComplex (rtDefectData P E).Label 2,
      Class.mk S = (rtDefectData P E).adjacency 1 x 1 ∧
      let J := completed x S
      let w := rim (3 * a)
      let u := rim (3 * a + 1)
      J.label {w, u, 2} = some ⟨3, bulkLabel P E (x.region a.succ)⟩ ∧
        0 < ((J.orient {w, u, 2} * shuffleSign {w, u} {2} : ℤˣ) : ℝ) *
          (Matrix.of ![further - east, below - east, -east]).det :=
  (line_model P E x a).imp fun _ h => ⟨h.1, h.2.2.2⟩

section Modular

/-- For modular categories over an algebraically closed field the products exist, and in all
choices of them the labels of a surface live in modular categories. -/
theorem regime_modular [IsAlgClosed k] [∀ i, MonoidalPreadditive (C i)]
    [∀ i, MonoidalLinear k (C i)] [∀ i, RigidCategory (C i)] (hθ : ∀ i, IsModular k (θ i)) :
    (∀ i j, Nonempty (FoldedProduct k (θ i) (θ j))) ∧
      (∀ (n : ℕ) (f : Fin n → ι), Nonempty (RegionProduct k fun a => θ (f a))) ∧
      ∀ x : (rtDefectData P E).Label 2, ∃ (i j : ι) (A : SurfaceLabel (P i j)),
        (⟨i, j, A⟩ : WallLabel P) = x ∧ IsModular k (P i j).twist := by
  refine ⟨fun i j => ⟨constructedFoldedProduct (hθ i).1.2.1 (hθ j).1.2.1
      (.of_isFusion (hθ i).1.1) (.of_isFusion (hθ j).1.1)⟩,
    fun n f => ⟨constructedRegionProduct (fun a => (hθ (f a)).1.2.1)
      fun a => .of_isFusion (hθ (f a)).1.1⟩, fun x => ?_⟩
  exact ⟨(x : WallLabel P).source, (x : WallLabel P).target, (x : WallLabel P).surface, rfl,
    FoldedProduct.isModular _ (hθ _) (hθ _)⟩

open groupCohomology TensorCat.VecG in
/-- Two regions carry the semion category, which is modular over the complex numbers; their
labels differ, surfaces between them are labelled, and every reading gives these their sides. -/
theorem exists_semion_data :
    IsModular ℂ (twist semion) ∧
      ∃ (P : ∀ _ _ : ULift.{1} Bool, FoldedProduct ℂ (twist semion) (twist semion))
        (E : ∀ {n : ℕ} (_ : Fin n → ULift.{1} Bool),
          RegionProduct ℂ (C := fun _ : Fin n => VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
            fun _ => twist semion),
        let D := rtDefectData
          (C := fun _ : ULift.{1} Bool => VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
          (θ := fun _ => twist semion) P E
        (∃ a b : D.Label 3, a ≠ b) ∧ ∃ x : D.Label 2, ∀ R : AdjacencyReading D,
          R.source x ≠ R.target x := by
  refine ⟨isModular_semion,
    fun _ _ => constructedFoldedProduct (k := ℂ) (VecG.isTwist_twist semion)
      (VecG.isTwist_twist semion) (IsSplitSemisimple.vecG _) (IsSplitSemisimple.vecG _),
    fun _ => constructedRegionProduct (k := ℂ) (θ := fun _ => twist semion)
      (fun _ => VecG.isTwist_twist semion) (fun _ => IsSplitSemisimple.vecG _), ?_⟩
  intro D
  refine ⟨⟨(⟨false⟩ : ULift.{1} Bool), (⟨true⟩ : ULift.{1} Bool),
    fun h => Bool.false_ne_true (congrArg ULift.down h)⟩,
    ⟨⟨false⟩, ⟨true⟩, unitSurface (fun _ : ULift.{1} Bool => VecG.isTwist_twist semion)
      (fun _ => IsSplitSemisimple.vecG _) ⟨false⟩ ⟨true⟩⟩, fun R h => ?_⟩
  have hs := reading_sides _ _ R (i := ⟨false⟩) (j := ⟨true⟩)
    (unitSurface (fun _ : ULift.{1} Bool => VecG.isTwist_twist semion)
      (fun _ => IsSplitSemisimple.vecG _) ⟨false⟩ ⟨true⟩)
  exact Bool.false_ne_true (congrArg ULift.down (hs.1.symm.trans (h.trans hs.2)))

end Modular

open MonObj ComonObj in
/-- The data of one category: a Δ-separable symmetric algebra of the category of a region labels a
surface with that region on both sides. -/
theorem exists_surface_of_algebra [∀ i, RightRigidCategory (C i)] (i : ι)
    (hθ : IsRibbon (θ i)) (hP : IsRibbon (P i i).twist) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) hθ.1; IsDeltaSeparableSymmetric A) :
    ∃ x : (rtDefectData P E).Label 2, (x : WallLabel P).source = i ∧
      (x : WallLabel P).target = i ∧
        HEq (x : WallLabel P).surface.obj ((P i i).pairing.obj (A, 𝟙_ (C i))) :=
  exists_wallLabel_of_regionAlgebra P i hθ hP A hA

/-- The choice of the products does not matter: for other ones `Q` the algebra of a label of
surfaces has as counterpart its image under an equivalence of the folded products that respects
pairs, which labels surfaces again. -/
theorem exists_surface_of_equivalence [∀ i, MonoidalPreadditive (C i)]
    [∀ i, MonoidalLinear k (C i)] [∀ i, RightRigidCategory (C i)] (hθ : ∀ i, IsRibbon (θ i))
    (Q : ∀ i j, FoldedProduct k (θ i) (θ j)) (x : (rtDefectData P E).Label 2) :
    ∃ (i j : ι) (A : SurfaceLabel (P i j)) (B : SurfaceLabel (Q i j))
      (F : (P i j).carrier ⥤ (Q i j).carrier) (_ : F.Braided),
      (⟨i, j, A⟩ : WallLabel P) = x ∧ F.IsEquivalence ∧
        Nonempty ((P i j).pairing ⋙ F ≅ (Q i j).pairing) ∧ B.obj = F.obj A.obj ∧
          HEq B.frobenius (FrobeniusObj.map F A.obj) := by
  obtain ⟨i, j, A⟩ := (x : WallLabel P)
  obtain ⟨F, hF, hE, hi, ht⟩ := (P i j).exists_equivalence (Q i j)
  let _ := FrobeniusObj.map F A.obj
  refine ⟨i, j, A, { obj := F.obj A.obj, isDeltaSeparableSymmetric := ?_ }, F, hF, rfl, hE,
    hi, rfl, HEq.rfl⟩
  exact isDeltaSeparableSymmetric_map ((P i j).isRibbon (hθ i) (hθ j))
    ((Q i j).isRibbon (hθ i) (hθ j)) F A.obj (ht A.obj).symm A.isDeltaSeparableSymmetric

/-- The sphere of a point of sign `ε` has a representative on which the lines of sign `ε` are in the
upper row, the target of its morphism, and those of the opposite sign in the lower one. -/
theorem adjacency_point_line (x : (rtDefectData P E).Label 0) (ε : ℤˣ) :
    ∃ S : StratifiedComplex (rtDefectData P E).Label 1,
      Class.mk S = (rtDefectData P E).adjacency 0 x ε ∧ ∀ v l, S.label {v} = some ⟨1, l⟩ →
        v ∈ (x : InvariantState P E).1.1.marks (decide (S.orient {v} = ε)) := by
  let d := (x : InvariantState P E).1.1
  let K : StratifiedComplex (rtDefectData P E).Label 1 := d.sphere.mapLabel (higherLabelIn P E _)
  have hK (v : ℕ) (l : (rtDefectData P E).Label 1) (h : K.label {v} = some ⟨1, l⟩) :
      v ∈ d.marks (decide (K.orient {v} = 1)) := by
    obtain ⟨⟨i, y⟩, hy, e⟩ := Option.map_eq_some_iff.1 h
    obtain rfl : i = 1 := congrArg (fun p : Σ i, (rtDefectData P E).Label i => p.1) e
    exact d.mem_marks v y hy
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨K, rfl, hK⟩
  · refine ⟨K.reverse, rfl, fun v l h => ?_⟩
    have ho : K.reverse.orient {v} = -K.orient {v} := orient_reverse ⟨_, h, rfl⟩
    exact (decide_eq_decide.2 ((congrArg (· = -1) ho).to_iff.trans neg_inj)).symm ▸ hK v l h

variable {P E} in
/-- A state of a sphere with an equator as a label of points. -/
private abbrev pointOf (d : EquatorialSphere P E) (y : d.Label) : rtLabel P E 0 :=
  ⟨d.toSphereDrawing, d.left, d.right, ⟨d.back, d.isEquator⟩, y⟩

/-- Every region has points in it, with a plain sphere around them. -/
theorem exists_point (i : ι) :
    ∃ x : (rtDefectData P E).Label 0, (rtDefectData P E).adjacency 0 x 1 =
      Class.mk (joinSphere 1 ⟨3, bulkLabel P E i⟩ 1 (.empty _ _)) :=
  let ⟨p, _⟩ := exists_bulkPoint P E i (𝟙 _)
  ⟨(⟨⟨_, _, _, ⟨_, (bulkDrawing P E i).isEquator⟩, p⟩, isInvariant_bulkPoint P E i p⟩ :
      InvariantState P E),
    congrArg Class.mk (joinSphere_mapLabel _ _ _ _ _)⟩

/-- The double cone over a circle is the sphere around a point of a surface. -/
private theorem equivalent_bipyramid :
    Equivalent bipyramid (joinSphere 1 wallShade 1 shadePair) := by
  refine equivalent_of_table hasSigns_bipyramid
    (HasSigns.joinSphere (c := 1) (x := wallShade) (gS := fun s => if s = {0} then -1 else 1)
      (fun _ => rfl) 1) liesIn_bipyramid
    (LiesIn.joinSphere (c := 1) (x := wallShade) (V := {0, 1})
      (fun s (hs : (shadePair.label s).isSome) => ?_) 1)
    (f := fun w => if w = 8 then 1 else if w = 6 then 3 else w) ?_ ?_ ?_
  · simp only [shadePair, twoPointSphere] at hs
    split_ifs at hs with h0 h1 <;> simp_all
  all_goals decide +kernel

/-- Every surface has points in it: the sphere around such a point is divided by a circle of the
surface into its two regions. -/
theorem exists_point_in_surface [∀ i, RightRigidCategory (C i)] (hθ : ∀ i, IsRibbon (θ i)) {i j : ι}
    (A : SurfaceLabel (P i j)) :
    ∃ y : (rtDefectData P E).Label 0, (rtDefectData P E).adjacency 0 y 1 =
      Class.mk (joinSphere 1 ⟨2, (⟨i, j, A⟩ : WallLabel P)⟩ 1
        (twoPointSphere (bulkLabel P E i) (bulkLabel P E j))) := by
  let w : WallLabel P := ⟨i, j, A⟩
  obtain ⟨p, hp⟩ := (exists_wallPoint_iff E w (𝟙 _)).2 ⟨by simp, by simp⟩
  refine ⟨(⟨⟨_, _, _, ⟨_, (wallDrawing E w).isEquator⟩, p⟩, isInvariant_wallPoint w
    (isRibbon_regionProduct _ fun _ => hθ _) hp⟩ : InvariantState P E), ?_⟩
  have h := class_mk_eq_mk_iff.2 ((equivalent_bipyramid.mapLabel
    (shadeMap (D := higherData P E) w i j)).mapLabel (higherLabelIn P E (InvariantState P E)))
  refine h.trans (congrArg Class.mk ((congrArg _ (joinSphere_mapLabel _ _ _ _ _)).trans
    ((joinSphere_mapLabel _ _ _ _ _).trans
      (congrArg (joinSphere (L := (rtDefectData P E).Label) 1 ⟨2, w⟩ 1) ?_))))
  refine StratifiedComplex.ext (funext fun s => ?_) rfl
  simp only [StratifiedComplex.mapLabel, twoPointSphere]
  split_ifs <;> rfl

/-- Every line has points on it, at which it arrives and leaves: the sphere around such a point is
the suspension of the circle around the line. -/
theorem exists_point_on_line (x : LineLabel P E) :
    ∃ (y : (rtDefectData P E).Label 0) (S : StratifiedComplex (rtDefectData P E).Label 2),
      Class.mk S = (rtDefectData P E).adjacency 1 x 1 ∧ (rtDefectData P E).adjacency 0 y 1 =
        Class.mk (joinSphere (L := (rtDefectData P E).Label) 1 ⟨1, x⟩ 1 S) := by
  let M := fun _ : Bool => x.multimodule
  obtain ⟨p, hp⟩ := (exists_linePoint_iff x M (𝟙 _)).2 fun _ =>
    (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  let S : StratifiedComplex (rtDefectData P E).Label 2 :=
    circleSphere (fun i => ((x.wall i).1, x.sign i)) fun j => x.region (Fin.ofNat _ (j + 1))
  refine ⟨(⟨⟨_, _, _, ⟨_, (lineDrawing x M).isEquator⟩, p⟩,
      isInvariant_linePoint x M hp fun _ _ _ =>
        (Category.id_comp _).trans (Category.comp_id _).symm⟩ : InvariantState P E),
    S.reverse, rfl, congrArg Class.mk ?_⟩
  have h : lineSphere x M = lineSuspension x M := StratifiedComplex.ext
    ((congrArg (Function.update (lineSuspension x M).label {2})
      (label_lineSuspension x M).symm).trans (Function.update_eq_self _ _)) rfl
  exact (congrArg (mapLabel (higherLabelIn P E _)) h).trans ((joinSphere_mapLabel _ _ _ _ _).trans
    (congrArg (joinSphere (L := (rtDefectData P E).Label) 1 ⟨1, x⟩ 1)
      ((mapLabel_reverse _ _).trans (congrArg _ (mapLabel_circleSphere _ _ _)))))

/-- **Points between two lines.**  The points at which a line arrives and a line over the same walls
leaves are the morphisms of cyclic multimodules: those that commute with the actions of the walls
and with the rotations. -/
theorem exists_point_between_iff (x : LineLabel P E) (M : Bool → LineModule x)
    (f : (M false).obj ⟶ (M true).obj) :
    (∃ (p : (rtDefectData P E).Label 0) (y : (lineDrawing x M).Label),
      Subtype.val p = (⟨_, _, _, ⟨_, (lineDrawing x M).isEquator⟩, y⟩ : rtLabel P E 0) ∧
        y.hom = lineEquiv x M f) ↔
      (∀ i, ((x.wall i).mon E).X ◁ f ≫ (withModule x (M true)).act i =
        (withModule x (M false)).act i ≫ f) ∧
      ∀ p hp h, f ≫ ((M true).rotation p hp h).hom = ((M false).rotation p hp h).hom ≫ f := by
  rw [← exists_linePoint_iff]
  constructor
  · rintro ⟨⟨p, h⟩, y, rfl, hy⟩
    exact ⟨⟨y, hy⟩, (isInvariant_linePoint_iff x M hy).1 h⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    exact ⟨(⟨⟨_, _, _, ⟨_, (lineDrawing x M).isEquator⟩, y⟩, isInvariant_linePoint x M hy h⟩ :
      InvariantState P E), y, rfl, hy⟩

/-- **Two odd lines.**  If two odd lines of super vector spaces leave a point inside a region, only
zero labels this point: a symmetry of the sphere exchanges the lines and changes the sign. -/
theorem hom_eq_zero_of_odd_lines :
    ∀ (P : ∀ _ _ : PUnit.{2}, FoldedProduct ℚ (Iso.refl (𝟭 SuperLines)) (Iso.refl (𝟭 SuperLines)))
      (E : ∀ {n : ℕ} (_ : Fin n → PUnit.{2}),
        RegionProduct ℚ (C := fun _ : Fin n => SuperLines) fun _ => Iso.refl (𝟭 SuperLines)) h
      (x : (rtDefectData (C := fun _ => SuperLines) P E).Label 0),
      let s : rtLabel (C := fun _ => SuperLines) P E 0 := Subtype.val x
      (∀ t w, s.1.sphere.label t ≠ some ⟨2, w⟩) → (s.1.marks false).length = 0 →
        (s.1.marks true).length = 2 → (∀ i : Fin (s.1.marks true).length,
          s.1.sphere.label {(s.1.marks true)[i]} =
            some ⟨1, bulkLine (C := fun _ => SuperLines) P E ⟨⟩ ⟨⟨1⟩⟩ h rfl⟩) →
          s.2.2.2.2.hom = 0 := by
  intro P E h x s hw h₀ h₁ hl
  refine hom_eq_zero_of_odd h rfl (Pointed.hom_ext ?_) two_ne_zero x.2.choose_spec hw h₀ h₁ hl
  change ((Units.map (Int.castRingHom ℚ : ℤ →* ℚ) (Pointed.superSign 1 1) : ℚˣ) : ℚ) = -1
  simp [Pointed.superSign]

section OneCategory

attribute [local instance] categoryPivotal

/-- **The data of one category.**  For one ribbon category and a suitable product, the surfaces
`A ⊠ 1` alone give back the data of this category: there is one region, the surfaces are its
Δ-separable symmetric Frobenius algebras `A`, the lines are the cyclic multimodules over lists of
them with signs, and the spheres are the same. -/
theorem exists_category_data {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)
    [Limits.HasFiniteBiproducts B.Obj] (hB : IsSplitSemisimple k B.Obj) :
    ∃ P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist,
      ∀ E : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}),
          RegionProduct k (C := fun _ : Fin n => B.Obj) fun _ => B.twist,
        let wall := FurtherNotions.RTDefect.algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩
        let K := categoryData B
        let D := rtDefectData (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E
          (some (Set.range wall))
        ∃ f : ∀ i, K.Label i → D.Label i,
          (∀ i x ε, (K.adjacency i x ε).mapLabel f = D.adjacency i (f _ x) ε) ∧
          (f 3).Bijective ∧ (f 2).Bijective ∧ (∀ A, (f 2 A).1 = wall A) ∧
          (∀ x : CategoryLine B, HasObject (r := ⟨⟩) (f 1 x).1 x.multimodule.obj) ∧
          ∀ y, ∃ x : CategoryLine B, HasObject (r := ⟨⟩) y.1 x.multimodule.obj ∧
            ∀ ε, D.adjacency 1 (f 1 x) ε = D.adjacency 1 y ε := by
  let P (_ _ : PUnit.{v + 2}) : FoldedProduct k B.twist B.twist :=
    constructedFoldedProduct B.isRibbon.1 B.isRibbon.1 hB hB
  have h (_ : PUnit.{v + 2}) : IsRibbon B.twist := B.isRibbon
  have hP : Function.Injective (FurtherNotions.RTDefect.algebraWall (C := fun _ => B.Obj) P h ⟨⟩) :=
    injective_algebraWall (C := fun _ => B.Obj) P h ⟨⟩ fun X Y e =>
      congrArg Prod.fst (congrFun (eq_of_heq (Mat_.mk.inj e).2.2) PUnit.unit)
  refine ⟨P, fun E => ?_⟩
  have hW := (rtDefectData (C := fun _ => B.Obj) (θ := fun _ => B.twist) P
    E).mapLabel_restrictedAdjacency (adjacency_mem_range_labelsWith (C := fun _ => B.Obj) P E
      (Set.range (FurtherNotions.RTDefect.algebraWall (C := fun _ => B.Obj) P h ⟨⟩)))
  refine ⟨categoryPart (C := fun _ => B.Obj) P E h ⟨⟩ hP, fun i x ε =>
      Class.mapLabel_injective (fun _ => Subtype.val_injective) ((mapLabel_mapLabel _ _ _).trans
        ((mapLabel_categoryPart (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E h ⟨⟩ hP i _
          ε).trans (hW i _ ε).symm)),
    ⟨fun _ _ _ => rfl, fun _ => ⟨⟨⟩, rfl⟩⟩,
    ⟨fun _ _ e => hP (congrArg Subtype.val e), fun ⟨_, A, hA⟩ => ⟨A, Subtype.ext hA⟩⟩,
    fun _ => rfl, fun x => ⟨_, ⟨Iso.refl _⟩⟩, fun y => ?_⟩
  let z : LineLabel (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E := y.1
  obtain ⟨x, hx, he⟩ := exists_categoryLine (C := fun _ => B.Obj) (θ := fun _ => B.twist)
    h ⟨⟩ hP z (fun _ => rfl) y.2
  exact ⟨x, hx, fun ε => Class.mapLabel_injective (fun _ => Subtype.val_injective)
    ((hW 1 _ ε).trans ((he ε).trans (hW 1 y ε).symm))⟩

open MonObj in
/-- **Framed lines.**  Where all lines are framed, a line is labelled by an object with commuting
actions of the algebras around it, which is any object if there are none.  Here it labels a line at
which one more surface ends, the frame, which is transparent. -/
theorem exists_framed_line {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)
    [Limits.HasFiniteBiproducts B.Obj] (hB : IsSplitSemisimple k B.Obj) :
    ∃ P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist,
      ∀ E : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}),
          RegionProduct k (C := fun _ : Fin n => B.Obj) fun _ => B.twist,
        let wall := FurtherNotions.RTDefect.algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩
        let D := rtDefectData (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E
          (some (Set.range wall))
        ∃ (c : D.Label 3) (f : SymmetricFrobeniusAlgebra B.Obj → D.Label 2)
            (t : SymmetricFrobeniusAlgebra B.Obj),
          (∀ x, x = c) ∧ f.Bijective ∧ (∀ A, (f A).1 = wall A) ∧ IsIso η[t.obj] ∧
          ∀ {n : ℕ} (list : Fin n → SymmetricFrobeniusAlgebra B.Obj × ℤˣ) (M : B.Obj)
            (act : ∀ i, ModObj (signedAlgebra B (fun A => ⟨A.obj⟩) (list i)).X M),
            (∀ i j, i < j → BraidCommute (act i).smul (act j).smul) →
              ∃ (ε : ℤˣ) (x : D.Label 1), HasObject (r := ⟨⟩) x.1 M ∧
                D.adjacency 1 x (-1) = Class.mk (circleSphere
                  (Fin.cons (f t, ε) fun i => (f (list i).1, (list i).2) : Fin (n + 1) → _)
                  fun _ => c) := by
  obtain ⟨P, h⟩ := exists_category_data B hB
  refine ⟨P, fun E => ?_⟩
  obtain ⟨f, hf, h3, h2, hw, h1, -⟩ := h E
  let _ : FrobeniusObj (𝟙_ B.Obj) := FrobeniusObj.instTensorUnit
  let t : SymmetricFrobeniusAlgebra B.Obj :=
    ⟨𝟙_ B.Obj, isDeltaSeparableSymmetric_tensorUnit B.isRibbon.1⟩
  have ht : IsIso η[t.obj] := inferInstanceAs (IsIso (𝟙 (𝟙_ B.Obj)))
  refine ⟨f 3 PUnit.unit, f 2, t, fun x => ?_, h2, hw, ht, fun {n} list M act comm => ?_⟩
  · obtain ⟨⟨⟩, rfl⟩ := h3.2 x
    rfl
  · obtain ⟨ε, N, rfl, -⟩ := exists_framed
      (alg := fun A : SymmetricFrobeniusAlgebra B.Obj => ⟨A.obj⟩) (u := t) ht list M act comm
    let y : CategoryLine B := ⟨n + 1, _, N⟩
    refine ⟨ε, f 1 y, h1 y, (hf 1 y (-1)).symm.trans (congrArg Class.mk
      ((mapLabel_circleSphere _ _ _).trans (congrArg (circleSphere · _) (funext fun i => ?_))))⟩
    induction i using Fin.cases <;> rfl

/-- **The data of one category are a part of those of a family.**  With suitable products every
Δ-separable symmetric Frobenius algebra `A` of a member labels a surface inside its region, as
`A ⊠ 1`, different algebras different ones, and every cyclic multimodule over a list of such
algebras with signs labels a line with the same object, the spheres of the labels being the same. -/
theorem exists_map_of_category {k : Type v} [Field k] {ι : Type (v + 1)}
    (B : ι → LinearRibbonCat.{v + 1, v} k) (hB : ∀ i, IsSplitSemisimple k (B i).Obj) :
    ∃ P : ∀ i j, FoldedProduct k (B i).twist (B j).twist,
      ∀ (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => (B (f a)).twist) (r : ι),
        let K := categoryData (B r)
        let D := rtDefectData (C := fun i => (B i).Obj) (θ := fun i => (B i).twist) P E
        ∃ f : ∀ i : Fin 4, K.Label i → D.Label i,
          (∀ i x ε, (K.adjacency i x ε).mapLabel f = D.adjacency i (f _ x) ε) ∧
          (f 2).Injective ∧
          (∀ A : SymmetricFrobeniusAlgebra (B r).Obj, ∃ a, f 2 A = (⟨r, r, a⟩ : WallLabel P) ∧
            (⟨a.obj⟩ : Mon (P r r).carrier) = (P r r).pairing.mapMon.obj (pairOne ⟨A.obj⟩)) ∧
          ∀ x : CategoryLine (B r), HasObject (f 1 x) x.multimodule.obj := by
  let h i := (B i).isRibbon
  let P i j := constructedFoldedProduct (h i).1 (h j).1 (hB i) (hB j)
  refine ⟨P, fun E r => ?_⟩
  have hP : Function.Injective (FurtherNotions.RTDefect.algebraWall (C := fun i => (B i).Obj) P h r) :=
    injective_algebraWall (C := fun i => (B i).Obj) P h r fun X Y e =>
      congrArg Prod.fst (congrFun (eq_of_heq (Mat_.mk.inj e).2.2) PUnit.unit)
  exact ⟨categoryMap (C := fun i => (B i).Obj) (θ := fun i => (B i).twist) P E h r hP,
    mapLabel_categoryAdjacency (C := fun i => (B i).Obj) (θ := fun i => (B i).twist) P E h r hP, hP,
    fun A => ⟨_, rfl, rfl⟩, fun x => ⟨_, ⟨Iso.refl _⟩⟩⟩

/-- **Inside one region the labels are those of its category.**  The surfaces are names for its
Δ-separable symmetric Frobenius algebras, each of which has one, and every line is a cyclic
multimodule over a list of them with signs, which is the circle around the line. -/
theorem exists_algebras_of_region {k : Type v} [Field k] {ι : Type (v + 1)}
    {B : ι → LinearRibbonCat.{v + 1, v} k} [∀ i, Limits.HasFiniteBiproducts (B i).Obj]
    (P : ∀ i j, FoldedProduct k (B i).twist (B j).twist)
    (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => (B (f a)).twist) (r : ι) :
    let D := rtDefectData (C := fun i => (B i).Obj) (θ := fun i => (B i).twist) P E
    ∃ A : WallAmong (C := fun i => (B i).Obj) P {r} → SymmetricFrobeniusAlgebra (B r).Obj,
      (∀ F : SymmetricFrobeniusAlgebra (B r).Obj, ∃ w,
        Nonempty ((⟨(A w).obj⟩ : Mon (B r).Obj) ≅ ⟨F.obj⟩)) ∧
      ∀ x : D.Label 1, (∀ a, LineLabel.region x a = r) →
        ∃ (n : ℕ) (list : Fin n → WallAmong P {r} × ℤˣ)
          (M : CyclicMultimodule (B r) (fun w => ⟨(A w).obj⟩) list),
          HasObject x M.obj ∧ D.adjacency 1 x (-1) =
            Class.mk (circleSphere (fun i => ((list i).1.1, (list i).2)) fun _ =>
              bulkLabel P E r) :=
  exists_regionLabels (C := fun i => (B i).Obj) (θ := fun i => (B i).twist) P E
    (fun i => (B i).isRibbon) r

end OneCategory

section Example

attribute [local instance] Pointed.fact_prime_seven

/-- The bicharacter `2 ^ (x y)` on `ℤ/3` in the universe of the objects. -/
private def cubic : Bicharacter (ULift.{1} (ZMod 3)) (ZMod 7) where
  toFun x y := Pointed.bicharThree.toFun x.down y.down
  map_add_left x y z := Pointed.bicharThree.map_add_left x.down y.down z.down
  map_add_right x y z := Pointed.bicharThree.map_add_right x.down y.down z.down

/-- The twist of the quadratic form. -/
private def cubicTwist : 𝟭 (Pointed cubic) ≅ 𝟭 (Pointed cubic) :=
  Pointed.autOfUnits fun x => cubic.toFun x x

/-- The quadratic form gives a twist. -/
private theorem isTwist_cubicTwist : IsTwist cubicTwist := fun X Y => Pointed.hom_ext (by
  rw [cubicTwist, Pointed.autOfUnits_quadratic_tensor]
  simp only [Pointed.scalar_comp, Pointed.scalar_tensorHom]
  ring)

/-- Products of this category are ribbon categories. -/
private theorem isRibbon_cubicProduct {n : ℕ}
    (R : RegionProduct (ZMod 7) fun _ : Fin n => cubicTwist) : IsRibbon R.twist :=
  isRibbon_regionProduct R fun _ => Pointed.isRibbon_quadraticTwist cubic

/-- The data of two regions that carry this category. -/
private abbrev twoRegions : DefectData.{1} 3 :=
  rtDefectData (C := fun _ : ULift.{1} Bool => Pointed cubic) (θ := fun _ => cubicTwist)
    (fun _ _ => constructedFoldedProduct (k := ZMod 7) isTwist_cubicTwist isTwist_cubicTwist
            (IsSplitSemisimple.pointed _) (IsSplitSemisimple.pointed _))
    fun _ => constructedRegionProduct (k := ZMod 7) (θ := fun _ => cubicTwist)
      (fun _ => isTwist_cubicTwist) (fun _ => IsSplitSemisimple.pointed _)

/-- Labels of every dimension exist. -/
theorem nonempty_labels : ∀ d : Fin 4, Nonempty (twoRegions.Label d) := by
  intro d
  match d with
  | 0 => exact (exists_point (C := fun _ : ULift.{1} Bool => Pointed cubic)
      (θ := fun _ => cubicTwist) _ _ ⟨false⟩).nonempty
  | 1 => exact ⟨transparentLine _ _ (n := 1) (fun _ => ⟨false⟩) rfl (fun _ => 1)
      (isRibbon_cubicProduct _)⟩
  | 2 => exact ⟨⟨false⟩, ⟨true⟩, unitSurface (fun _ : ULift.{1} Bool => isTwist_cubicTwist)
      (fun _ => IsSplitSemisimple.pointed _) ⟨false⟩ ⟨true⟩⟩
  | 3 => exact ⟨bulkLabel _ _ ⟨false⟩⟩

/-- With some products of the two regions there are labels of points. -/
theorem exists_products_point :
    ∃ (P : ∀ _ _ : ULift.{1} Bool, FoldedProduct (ZMod 7) cubicTwist cubicTwist)
      (E : ∀ {n : ℕ} (_ : Fin n → ULift.{1} Bool),
        RegionProduct (ZMod 7) (C := fun _ : Fin n => Pointed cubic) fun _ => cubicTwist),
      Nonempty ((rtDefectData (C := fun _ : ULift.{1} Bool => Pointed cubic)
        (θ := fun _ => cubicTwist) P E).Label 0) :=
  ⟨_, _, nonempty_labels 0⟩

/-- If no surface between the two regions is admitted there is none. -/
theorem isEmpty_surfaces :
    ∀ (P : ∀ _ _ : ULift.{1} Bool, FoldedProduct (ZMod 7) cubicTwist cubicTwist)
      (E : ∀ {n : ℕ} (_ : Fin n → ULift.{1} Bool),
        RegionProduct (ZMod 7) (C := fun _ : Fin n => Pointed cubic) fun _ => cubicTwist),
      IsEmpty ((rtDefectData (C := fun _ : ULift.{1} Bool => Pointed cubic)
        (θ := fun _ => cubicTwist) P E (some ∅)).Label 2) :=
  fun _ _ => ⟨fun x => x.2⟩

/-- With some products of the two regions they have different labels. -/
theorem exists_products_bulkLabel_ne :
    ∃ (P : ∀ _ _ : ULift.{1} Bool, FoldedProduct (ZMod 7) cubicTwist cubicTwist)
      (E : ∀ {n : ℕ} (_ : Fin n → ULift.{1} Bool),
        RegionProduct (ZMod 7) (C := fun _ : Fin n => Pointed cubic) fun _ => cubicTwist),
      bulkLabel (C := fun _ : ULift.{1} Bool => Pointed cubic) (θ := fun _ => cubicTwist)
          P E ⟨false⟩ ≠
        bulkLabel (C := fun _ : ULift.{1} Bool => Pointed cubic) (θ := fun _ => cubicTwist)
          P E ⟨true⟩ :=
  ⟨fun _ _ => constructedFoldedProduct (k := ZMod 7) isTwist_cubicTwist isTwist_cubicTwist
            (IsSplitSemisimple.pointed _) (IsSplitSemisimple.pointed _),
    fun _ => constructedRegionProduct (k := ZMod 7) (θ := fun _ => cubicTwist)
      (fun _ => isTwist_cubicTwist) (fun _ => IsSplitSemisimple.pointed _),
    fun h => by
      have e : (⟨false⟩ : ULift.{1} Bool) = ⟨true⟩ := h
      simp at e⟩

/-- The negative point beside a surface from the first region to the second is in the first. -/
theorem adjacency_surface_cubic :
    ∀ (P : ∀ _ _ : ULift.{1} Bool, FoldedProduct (ZMod 7) cubicTwist cubicTwist)
      (E : ∀ {n : ℕ} (_ : Fin n → ULift.{1} Bool),
        RegionProduct (ZMod 7) (C := fun _ : Fin n => Pointed cubic) fun _ => cubicTwist)
      (A : SurfaceLabel (P ⟨false⟩ ⟨true⟩)),
      (rtDefectData (C := fun _ : ULift.{1} Bool => Pointed cubic) (θ := fun _ => cubicTwist)
          P E).adjacency 2 (⟨⟨false⟩, ⟨true⟩, A⟩ : WallLabel
            (C := fun _ : ULift.{1} Bool => Pointed cubic) (θ := fun _ => cubicTwist) P) 1 =
        StratifiedComplex.Class.mk (twoPointSphere
          (bulkLabel (C := fun _ : ULift.{1} Bool => Pointed cubic) (θ := fun _ => cubicTwist)
            P E ⟨false⟩)
          (bulkLabel (C := fun _ : ULift.{1} Bool => Pointed cubic) (θ := fun _ => cubicTwist)
            P E ⟨true⟩)) :=
  fun P E A => adjacency_surface_pos (C := fun _ : ULift.{1} Bool => Pointed cubic)
    (θ := fun _ => cubicTwist) P E A

/-- Some surface separates two different regions, and reversing it changes its sphere. -/
theorem exists_surface_ne :
    ∃ x : twoRegions.Label 2, twoRegions.adjacency 2 x (-1) ≠ twoRegions.adjacency 2 x 1 :=
  ⟨_, adjacency_surface_ne _ _ (i := ⟨false⟩) (j := ⟨true⟩) (by simp)
    (unitSurface (fun _ : ULift.{1} Bool => isTwist_cubicTwist)
        (fun _ => IsSplitSemisimple.pointed _) ⟨false⟩ ⟨true⟩)⟩

/-- A line with one positive wall inside the first region. -/
private abbrev positiveLine : twoRegions.Label 1 :=
  transparentLine _ _ (n := 1) (fun _ => ⟨false⟩) rfl (fun _ => 1) (isRibbon_cubicProduct _)

/-- A positive wall at a line is read with the sign `1` by every reading. -/
theorem fold_positive_wall :
    ∀ A : AdjacencyReading twoRegions, A.fold positiveLine = .inr (Cycle.ofList
      [(((LineLabel.wall positiveLine ⟨0, Nat.one_pos⟩).1 : twoRegions.Label 2), (1 : ℤˣ))]) :=
  fun A => (reading_fold _ _ A _).trans (if_neg one_ne_zero)

end Example

section Algebra

open DefectTQFT.RTDefect.GradedAlgebra MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] GradedAlgebra.frobenius FrobeniusObj.instTensorUnit
attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map pairRightRigid
attribute [local instance] TensorCat.matCompletionLinear pairBraided pairAlgebra pairingBraided

/-- If the image of an algebra under a braided functor has `ε ∘ η = 1`, so has the functor's
image of its `ε ∘ η`. -/
theorem map_one_counit_eq_id {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type 1} [Category.{0} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : C) [FrobeniusObj A]
    (h : η[F.obj A] ≫ ε[F.obj A] = 𝟙 _) : F.map (η[A] ≫ ε[A]) = F.map (𝟙 _) := by
  simp only [Functor.obj.η_def, Functor.obj.ε_def, Category.assoc] at h
  rw [← Functor.map_comp_assoc] at h
  have h' := congrArg (fun f => Functor.OplaxMonoidal.η F ≫ f ≫ Functor.LaxMonoidal.ε F) h
  simpa using h'

/-- The image of the group algebra paired with the unit has `ε ∘ η = 3`, not `1`. -/
theorem surface_one_counit_ne_id :
    letI F := DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)
    letI := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
    letI : FrobeniusObj (F.obj pairObj) := FrobeniusObj.map F pairObj
    η[F.obj pairObj] ≫ ε[F.obj pairObj] ≠ 𝟙 _ := by
  intro h
  have h' := map_one_counit_eq_id (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded))
    pairObj h
  obtain ⟨e, he⟩ := (DeligneProduct.isDeligneProduct_box (ZMod 7) Graded
    (RevBraided Graded)).exists_homEquiv (𝟙_ Graded) (𝟙_ Graded) (𝟙_ (RevBraided Graded))
      (𝟙_ (RevBraided Graded))
  have h₂ := e.injective (((he _ _).trans h').trans (he _ _).symm)
  have h₁ := congrArg (TensorProduct.lift ((LinearMap.mul (ZMod 7) (ZMod 7)).compl₁₂
    ({ toFun := fun g => VecG.mat g PUnit.unit PUnit.unit
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (𝟙_ Graded ⟶ 𝟙_ Graded) →ₗ[ZMod 7] ZMod 7)
    ({ toFun := fun g => VecG.mat (g : 𝟙_ Graded ⟶ 𝟙_ Graded) PUnit.unit PUnit.unit
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (𝟙_ (RevBraided Graded) ⟶ 𝟙_ (RevBraided Graded)) →ₗ[ZMod 7] ZMod 7))) h₂
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply] at h₁
  revert h₁
  change VecG.mat (η[all] ≫ ε[all]) PUnit.unit PUnit.unit *
    VecG.mat (𝟙 (𝟙_ Graded) ≫ 𝟙 (𝟙_ Graded)) PUnit.unit PUnit.unit ≠
      VecG.mat (𝟙 (𝟙_ Graded)) PUnit.unit PUnit.unit *
        VecG.mat (𝟙 (𝟙_ Graded)) PUnit.unit PUnit.unit
  decide

/-- Two regions with the lines graded by `ℤ/3`: the group algebra paired with the unit and the
transparent surface are different labels of surfaces between them. -/
theorem exists_graded_surfaces_ne :
    ∃ (E : ∀ {n : ℕ} (_ : Fin n → ULift.{1} Bool),
        RegionProduct (ZMod 7) (C := fun _ : Fin n => Graded) fun _ => gradedTwist)
      (A B : SurfaceLabel gradedProduct),
      (⟨⟨false⟩, ⟨true⟩, A⟩ : (rtDefectData (C := fun _ : ULift.{1} Bool => Graded)
        (θ := fun _ => gradedTwist) (fun _ _ => gradedProduct) E).Label 2) ≠
          ⟨⟨false⟩, ⟨true⟩, B⟩ := by
  refine ⟨fun _ => constructedRegionProduct (k := ZMod 7) (θ := fun _ => gradedTwist)
      (fun _ => VecG.isTwist_twist TensorCat.CyclicLift.cocycle)
      fun _ => IsSplitSemisimple.vecG _,
    surface,
    unitSurface (C := fun _ : ULift.{1} Bool => Graded) (θ := fun _ => gradedTwist)
      (fun _ => VecG.isTwist_twist TensorCat.CyclicLift.cocycle)
      (fun _ => IsSplitSemisimple.vecG _) ⟨false⟩ ⟨true⟩,
    fun h => surface_one_counit_ne_id ?_⟩
  have h' := congrArg (fun A : SurfaceLabel gradedProduct => η[A.obj] ≫ ε[A.obj])
    (eq_of_heq (WallLabel.mk.inj h).2.2)
  exact h'.trans (Category.id_comp _)

end Algebra

end DefectTQFT.RTDefect.DataSanity

end
