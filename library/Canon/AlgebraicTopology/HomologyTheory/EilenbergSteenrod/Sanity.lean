import Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Canon.Topology.Homotopy.WellPointed
import Mathlib.Topology.Homotopy.Lifting

universe u

open CategoryTheory Limits ZeroObject unitInterval

noncomputable section

namespace TopCat

/-- The identity is a cofibration. Catches a definition with the initial condition of the given
homotopy at the wrong end (`H (a, 1) = f (i a)`), under which even `𝟙 X` fails.
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
theorem isCofibration_id (X : TopCat.{u}) : IsCofibration (𝟙 X) := by
  intro W f H hH
  exact ⟨H, fun x => by simpa using hH x, fun a t => rfl⟩

/-- The map from the two-point discrete space to the point. -/
def boolToPUnit : TopCat.of Bool ⟶ TopCat.of PUnit :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- Collapsing two points is not a cofibration: the two paths `t ↦ t` and `t ↦ 0` cannot be
extended over the point. Catches a definition that drops the requirement that the extension
restrict to the given homotopy on `A × I` (under which every map is a cofibration).
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
theorem not_isCofibration_boolToPUnit : ¬ IsCofibration boolToPUnit := by
  intro h
  have hc : Continuous fun p : Bool × unitInterval => if p.1 then p.2 else 0 := by
    rw [continuous_prod_of_discrete_left]
    intro a; cases a <;> simp <;> fun_prop
  obtain ⟨H', -, hH'⟩ := h (TopCat.of unitInterval) (ContinuousMap.const _ 0) ⟨_, hc⟩
    (fun a => by cases a <;> rfl)
  have h1 := hH' true 1
  have h0 := hH' false 1
  simp only [ContinuousMap.coe_mk, if_true, Bool.false_eq_true, if_false] at h1 h0
  have : (1 : unitInterval) = 0 := h1.symm.trans h0
  exact absurd (congrArg Subtype.val this) (by norm_num)

/-- The empty space admits a finite CW structure (no cells). Catches a definition that requires
spaces to be nonempty.
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
theorem finiteCW_empty : finiteCW.{u} (TopCat.of PEmpty.{u + 1}) :=
  ⟨TopCat.of PEmpty.{u + 1}, inferInstanceAs (T2Space PEmpty.{u + 1}),
    ⟨_, Topology.CWComplex.finite_mkFinite (X := PEmpty.{u + 1}) Set.univ (fun _ => PEmpty)
    (fun _ i => i.elim) (Filter.Eventually.of_forall fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ i => i.elim) (fun _ i => i.elim) (fun _ i => i.elim)
    (fun x _ => x.2.elim) (fun _ i => i.elim)
    (by simp [Set.univ_eq_empty_iff.mpr inferInstance])⟩,
    ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

end TopCat

open PointedTopCat TopPair

lemma ndrPair_of_eq_univ {X : Type u} [TopologicalSpace X] {A : Set X} (hA : A = Set.univ) :
    Nonempty (ContinuousMap.NDRPair A) := by
  subst hA
  exact ⟨{
    u := ContinuousMap.const _ 0
    h := ContinuousMap.snd
    preimage_u_zero := Set.eq_univ_of_forall fun _ ↦ rfl
    h_zero := fun _ ↦ rfl
    h_of_mem := fun _ _ _ ↦ rfl
    h_one_mem := fun _ _ ↦ trivial }⟩

/-- The point lies in `K*`.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
theorem point_mem : wellPointedCG point.{u} :=
  ⟨inferInstanceAs (T2Space PUnit.{u + 1}), inferInstanceAs (CompactlyGeneratedSpace PUnit.{u + 1}),
    ndrPair_of_eq_univ (Set.eq_univ_of_forall fun _ ↦ rfl)⟩

/-- `X₊` lies in `K*` when `X` is Hausdorff and compactly generated: the added point is isolated.
Discharges the hypothesis `hA` of `ReducedHomologyTheory.connecting`.
Catalogue: ht-not-disjoint-basepoint-construction-x. -/
theorem PointedTopCat.addBasepoint_mem (X : TopCat.{u}) [T2Space X] [CompactlyGeneratedSpace X] :
    wellPointedCG (addBasepoint.obj X) :=
  ⟨inferInstanceAs (T2Space (X ⊕ PUnit.{u + 1})),
    inferInstanceAs (CompactlyGeneratedSpace (X ⊕ PUnit.{u + 1})),
    ⟨{ u := ⟨Sum.elim (fun _ ↦ 1) fun _ ↦ 0, continuous_const.sumElim continuous_const⟩
       h := ContinuousMap.snd
       preimage_u_zero := by
         ext (x | x)
         · exact iff_of_false (fun (h : (1 : I) = 0) ↦ absurd (congrArg Subtype.val h) one_ne_zero)
             fun (h : (Sum.inl x : X ⊕ PUnit.{u + 1}) = .inr ⟨⟩) ↦ Sum.inl_ne_inr h
         · exact iff_of_true rfl rfl
       h_zero _ := rfl
       h_of_mem _ _ _ := rfl
       h_one_mem := by
         rintro (x | x) hx
         · exact absurd hx (lt_irrefl _)
         · rfl }⟩⟩

/-- The Sierpiński space `Prop` with a disjoint basepoint is not in `K*`: it is compactly generated
and the added point is isolated, but `False` and `True` have no disjoint neighbourhoods, so the
space is not Hausdorff (Davis–Kirk, Def. 6.1). Catches a definition that drops `T2Space`.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
theorem not_wellPointedCG_addBasepoint_prop :
    ¬ wellPointedCG.{0} (addBasepoint.obj (TopCat.of Prop)) := by
  rintro ⟨h, -, -⟩
  have h' : T2Space (Prop ⊕ PUnit.{1}) := h
  have : T2Space Prop := (Topology.IsEmbedding.inl (X := Prop) (Y := PUnit.{1})).t2Space
  have hd := disjoint_nhds_nhds.2 false_ne_true
  rw [nhds_false, nhds_true, top_disjoint] at hd
  exact (Filter.pure_neBot (a := True)).ne hd

/-- The pair `(Prop, ∅)` (Sierpiński space, empty subspace) is not in `K2`: both spaces are
compactly generated and `(Prop, ∅)` is an NDR pair, but `Prop` is not Hausdorff (Davis–Kirk,
Def. 6.1). Catches a definition that drops `T2Space` on the total space.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem not_ndrPairs_incl_prop : ¬ ndrPairs.{0} (TopPair.incl.obj (TopCat.of Prop)) := by
  rintro ⟨h, -, -, -⟩
  have : T2Space Prop := h
  have hd := disjoint_nhds_nhds.2 false_ne_true
  rw [nhds_false, nhds_true, top_disjoint] at hd
  exact (Filter.pure_neBot (a := True)).ne hd

/-- The based map `X → pt`. -/
def PointedTopCat.toPoint (X : PointedTopCat.{u}) : X ⟶ point :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by ext ⟨⟩; rfl)

/-- The based map `pt → Z`. -/
def PointedTopCat.fromPoint (Z : PointedTopCat.{u}) : point ⟶ Z :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ Z.pt)) (by ext ⟨⟩; rfl)

/-- `j : pt → C_{𝟙 pt}` is an isomorphism: the cone on the point is the point. -/
instance isIso_mappingCone_incl_point : IsIso (mappingCone.incl (𝟙 point.{u})) :=
  ⟨⟨Under.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by ext ⟨⟩; rfl),
    by ext; rfl, by
      ext q
      induction q using Quot.ind
      rename_i a
      rcases a with p | y
      · exact (Quot.sound (.inr ⟨p, .inl rfl, rfl, rfl⟩)).symm
      · rfl⟩⟩

/-- For `A = ∅` the collapse `Ci → X₊/∅₊` is an isomorphism (`i : ∅₊ → X₊`; the reduced cone on
the one-point space `∅₊` is a point). So the hypothesis `hc` of `connecting` holds on `(X, ∅)`
for every theory, and `connecting` is not vacuous.
Catalogue: ht-con-unreduced-homology-functors-hn-dn-built-from-a-reduced-homol. -/
instance TopPair.isIso_coneCollapse_incl (X : TopCat.{u}) :
    IsIso (TopPair.coneCollapse (TopPair.incl.obj X)) := by
  have hmem : ∀ x ∈ plusSet (TopPair.incl.obj X), x = .inr ⟨⟩ := by
    rintro x (⟨a, -⟩ | h)
    · exact PEmpty.elim a
    · exact h
  refine ⟨⟨Under.homMk (TopCat.ofHom ⟨Quot.lift (fun y ↦ Quot.mk _ (.inr y))
      fun a b h ↦ by rw [hmem a h.1, hmem b h.2], continuous_quot_lift _
        (continuous_quot_mk.comp continuous_inr)⟩) (by ext ⟨⟩; rfl), ?_, ?_⟩⟩
  · ext q
    induction q using Quot.ind
    rename_i a
    rcases a with p | y
    · obtain ⟨a | a, t⟩ := p
      · exact PEmpty.elim a
      · exact (Quot.sound (.inr ⟨(.inr a, t), .inl rfl, rfl, rfl⟩)).symm
    · rfl
  · ext q
    induction q using Quot.ind
    rfl

/-- An abelian group with one element is a zero object. -/
lemma isZero_of_subsingleton' (A : AddCommGrpCat.{u}) [Subsingleton A] : IsZero A :=
  (IsZero.iff_id_eq_zero _).2 (by ext x; exact Subsingleton.elim _ _)

/-- The zero group `PUnit` is a zero object. -/
lemma isZero_punit : IsZero (AddCommGrpCat.of PUnit.{u + 1}) :=
  isZero_of_subsingleton' _

/-- A map between zero objects is an isomorphism. -/
lemma isIso_of_isZero {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (hA : IsZero A) (hB : IsZero B) :
    IsIso f :=
  ⟨⟨hB.to_ A, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

/-- A coproduct of zero objects is zero. -/
lemma isZero_sigma {J : Type u} (A : J → AddCommGrpCat.{u}) (hA : ∀ j, IsZero (A j)) :
    IsZero (∐ A) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j ↦ (hA j).eq_of_src _ _)

/-- Every pair of the stand-in `TopPair.ndrPairs` is an object of `K₂` in the sense of
`TopPair.isNDRPair`: a Hausdorff total space is weak Hausdorff (the image of a compact Hausdorff
space is compact, hence closed), and compact generation of the total space and the NDR data on
the image of `A` are the same conjuncts. Pins the comparison of the two declarations of one
notion; catches a stand-in that drops the separation of the total space, under which the line
with two origins would be a pair of the stand-in but not weak Hausdorff.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
theorem TopPair.isNDRPair_of_ndrPairs (P : TopPair.{u}) (hP : ndrPairs P) : isNDRPair P := by
  first
  | exact hP
  | obtain ⟨ht2, hcg, -, hndr⟩ := hP
    exact ⟨hcg, ⟨fun _ g ↦ (isCompact_range g.continuous).isClosed⟩, hndr⟩

namespace TopCat

/-- The cells of the CW structure on a type by its points as `0`-cells (none in dimension `> 0`). -/
def cwPointCells (X : Type u) (n : ℕ) : Type u := {_x : X // n = 0}

/-- The characteristic map of the `0`-cell at a point. -/
def cwPointMap (X : Type u) (n : ℕ) (i : cwPointCells X n) : PartialEquiv (Fin n → ℝ) X :=
  PartialEquiv.single 0 i.1

/-- The unit ball of `Fin 0 → ℝ` is its one point. -/
theorem ball_zero_fin_zero : Metric.ball (0 : Fin 0 → ℝ) 1 = {0} := by
  ext x
  simp [Subsingleton.elim x 0]

/-- The unit sphere of `Fin 0 → ℝ` is empty. -/
theorem sphere_zero_fin_zero : Metric.sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
  exact zero_ne_one hx

/-- A finite space carries a finite CW structure on `Set.univ`: its points as `0`-cells. -/
theorem exists_finite_cwComplex_of_finite (X : Type u) [TopologicalSpace X] [Finite X] :
    ∃ h : Topology.CWComplex (Set.univ : Set X), letI := h;
      Topology.RelCWComplex.Finite (Set.univ : Set X) :=
  ⟨_, Topology.CWComplex.finite_mkFinite (X := X) Set.univ (cwPointCells X) (cwPointMap X)
    (Filter.eventually_atTop.2 ⟨1, fun n hn => ⟨fun i => absurd i.2 (by omega)⟩⟩)
    (fun n => Subtype.finite)
    (fun n i => by obtain ⟨x, rfl⟩ := i; exact ball_zero_fin_zero.symm)
    (fun n i => continuousOn_const)
    (fun n i => continuousOn_const)
    (by
      rintro ⟨n, x, rfl⟩ - ⟨m, y, rfl⟩ - hne
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      simp only [Function.onFun, cwPointMap, ball_zero_fin_zero, Set.image_singleton]
      exact Set.disjoint_singleton.2 hxy)
    (fun n i => by
      obtain ⟨x, rfl⟩ := i
      intro y hy
      rw [sphere_zero_fin_zero] at hy
      exact hy.elim)
    (by
      refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨⟨x, rfl⟩, ?_⟩⟩
      exact ⟨0, by simp, rfl⟩)⟩

/-- `ℝ` is homotopy equivalent to the point: `(t, x) ↦ t * x` contracts `ℝ` to `0`. -/
def realHomotopyEquivPUnit : ContinuousMap.HomotopyEquiv ℝ PUnit.{1} where
  toFun := ContinuousMap.const ℝ PUnit.unit
  invFun := ContinuousMap.const PUnit.{1} (0 : ℝ)
  left_inv := ⟨{
    toFun := fun p => (p.1 : ℝ) * p.2
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul continuous_snd
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- `ℝ` lies in `Spaces^fin`: it is homotopy equivalent to the point, a Hausdorff finite CW
complex. Distinguishes the class in the source (closed under homotopy equivalence) from the
spaces that themselves carry a finite CW structure: those are compact, and `ℝ` is not (so `ℝ`
does not lie in `finiteCWOld`).
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
theorem finiteCW_real : finiteCW.{0} (TopCat.of ℝ) :=
  ⟨TopCat.of PUnit.{1}, inferInstanceAs (T2Space PUnit.{1}),
    exists_finite_cwComplex_of_finite PUnit.{1}, ⟨realHomotopyEquivPUnit⟩⟩

/-- A Hausdorff space with a finite CW structure on `Set.univ` lies in `Spaces^fin` (itself as the
complex, by the identity). Catches a definition that loses the finite CW complexes themselves.
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
theorem finiteCW_of_t2_finite_cwComplex (X : TopCat.{u}) [T2Space X]
    (h : ∃ h : Topology.CWComplex (Set.univ : Set X), letI := h;
      Topology.RelCWComplex.Finite (Set.univ : Set X)) : finiteCW X :=
  ⟨X, inferInstance, h, ⟨ContinuousMap.HomotopyEquiv.refl X⟩⟩

/-- The discrete space `ℕ` does not lie in `Spaces^fin`. A map `g : Y → ℕ` is constant on each
closed cell of a finite CW complex `Y` (a continuous image of a ball), so has finite range; a
homotopy inverse `g` of `ℕ ≃ₕ Y` has `g ∘ f = id` (`ℕ` is discrete). Catches a definition that drops finiteness.
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
theorem not_finiteCW_nat : ¬ finiteCW.{0} (TopCat.of ℕ) := by
  rintro ⟨Y, -, ⟨h, hf⟩, ⟨e⟩⟩
  have hsub : ∀ ni : Σ n, Topology.RelCWComplex.cell (Set.univ : Set Y) n,
      (e.invFun '' Topology.RelCWComplex.closedCell ni.1 ni.2).Subsingleton := by
    rintro ⟨n, j⟩
    have hpc : _root_.IsPreconnected (Metric.closedBall (0 : Fin n → ℝ) 1) := by
      rw [closedBall_pi _ zero_le_one]
      exact isPreconnected_univ_pi fun _ => by
        rw [Real.closedBall_eq_Icc]
        exact isPreconnected_Icc
    rw [Topology.RelCWComplex.closedCell, Set.image_image]
    exact (hpc.image _
      (e.invFun.continuous.comp_continuousOn
        (Topology.RelCWComplex.continuousOn n j))).subsingleton
  have hfin := Topology.RelCWComplex.finite_cells_of_finite (C := (Set.univ : Set Y)) (D := ∅)
  have hrange : (Set.range e.invFun).Finite := by
    refine (Set.finite_iUnion fun ni => (hsub ni).finite).subset ?_
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ (Set.univ : Set Y) := Set.mem_univ y
    rw [← Topology.CWComplex.union (C := (Set.univ : Set Y))] at hy
    obtain ⟨n, j, hj⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion.2 ⟨⟨n, j⟩, y, hj, rfl⟩
  have hid : ∀ x : ℕ, e.invFun (e.toFun x) = x := by
    obtain ⟨H⟩ := e.left_inv
    intro x
    have h01 : H (0, x) = H (1, x) :=
      PreconnectedSpace.constant inferInstance (H.continuous.comp
        (continuous_id.prodMk continuous_const))
    rw [H.apply_zero, H.apply_one] at h01
    exact h01
  exact Set.infinite_univ (α := ℕ) (hrange.subset fun x _ => ⟨e.toFun x, hid x⟩)

/-- The four-point pseudocircle's topology on `Fin 4`: `0, 1` open points, `2, 3` closed points. -/
abbrev pseudocircleTop : TopologicalSpace (Fin 4) :=
  TopologicalSpace.generateFrom {{0}, {1}, {0, 1, 2}, {0, 1, 3}}

theorem isOpen_pseudocircleTop_iff (s : Set (Fin 4)) :
    @IsOpen (Fin 4) pseudocircleTop s ↔ ((2 ∈ s ∨ 3 ∈ s) → 0 ∈ s ∧ 1 ∈ s) := by
  constructor
  · intro hs
    induction hs with
    | basic t ht =>
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
    | univ => intro _; exact ⟨Set.mem_univ _, Set.mem_univ _⟩
    | inter t u _ _ iht ihu =>
      rintro (⟨h2t, h2u⟩ | ⟨h3t, h3u⟩)
      · exact ⟨⟨(iht (.inl h2t)).1, (ihu (.inl h2u)).1⟩, ⟨(iht (.inl h2t)).2, (ihu (.inl h2u)).2⟩⟩
      · exact ⟨⟨(iht (.inr h3t)).1, (ihu (.inr h3u)).1⟩, ⟨(iht (.inr h3t)).2, (ihu (.inr h3u)).2⟩⟩
    | sUnion S _ ih =>
      rintro (⟨t, htS, h2⟩ | ⟨t, htS, h3⟩)
      · exact ⟨⟨t, htS, (ih t htS (.inl h2)).1⟩, ⟨t, htS, (ih t htS (.inl h2)).2⟩⟩
      · exact ⟨⟨t, htS, (ih t htS (.inr h3)).1⟩, ⟨t, htS, (ih t htS (.inr h3)).2⟩⟩
  · intro hs
    rw [@isOpen_iff_forall_mem_open]
    intro x hx
    fin_cases x
    · exact ⟨{0}, by simpa using hx, TopologicalSpace.isOpen_generateFrom_of_mem (by simp), rfl⟩
    · exact ⟨{1}, by simpa using hx, TopologicalSpace.isOpen_generateFrom_of_mem (by simp), rfl⟩
    · obtain ⟨h0, h1⟩ := hs (.inl hx)
      refine ⟨{0, 1, 2}, ?_, TopologicalSpace.isOpen_generateFrom_of_mem (by simp), by simp⟩
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact hx
    · obtain ⟨h0, h1⟩ := hs (.inr hx)
      refine ⟨{0, 1, 3}, ?_, TopologicalSpace.isOpen_generateFrom_of_mem (by simp), by simp⟩
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact hx

/-- A point of the digital line: an integer; odd points are open, even points closed. -/
@[ext] structure DigitalLinePt where
  /-- The integer. -/
  val : ℤ

instance : TopologicalSpace DigitalLinePt where
  IsOpen s := ∀ n : ℤ, (⟨n⟩ : DigitalLinePt) ∈ s → n % 2 = 0 →
    (⟨n - 1⟩ : DigitalLinePt) ∈ s ∧ (⟨n + 1⟩ : DigitalLinePt) ∈ s
  isOpen_univ _ _ _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  isOpen_inter s t hs ht n h he :=
    ⟨⟨(hs n h.1 he).1, (ht n h.2 he).1⟩, ⟨(hs n h.1 he).2, (ht n h.2 he).2⟩⟩
  isOpen_sUnion S hS n := by
    rintro ⟨s, hsS, hn⟩ he
    exact ⟨⟨s, hsS, (hS s hsS n hn he).1⟩, ⟨s, hsS, (hS s hsS n hn he).2⟩⟩

theorem isOpen_digitalLinePt_iff (s : Set DigitalLinePt) : IsOpen s ↔
    ∀ n : ℤ, (⟨n⟩ : DigitalLinePt) ∈ s → n % 2 = 0 →
      (⟨n - 1⟩ : DigitalLinePt) ∈ s ∧ (⟨n + 1⟩ : DigitalLinePt) ∈ s :=
  Iff.rfl

instance : VAdd ℤ DigitalLinePt := ⟨fun g x => ⟨4 * g + x.val⟩⟩

theorem digitalLinePt_vadd_val (g : ℤ) (x : DigitalLinePt) : (g +ᵥ x).val = 4 * g + x.val := rfl

instance : AddAction ℤ DigitalLinePt where
  zero_vadd x := by ext; rw [digitalLinePt_vadd_val]; omega
  add_vadd g h x := by
    ext; rw [digitalLinePt_vadd_val, digitalLinePt_vadd_val, digitalLinePt_vadd_val]; omega

instance : ContinuousConstVAdd ℤ DigitalLinePt where
  continuous_const_vadd g := by
    rw [continuous_def]
    intro s hs n hn he
    have := hs (4 * g + n) hn (by omega)
    refine ⟨?_, ?_⟩
    · show (⟨4 * g + (n - 1)⟩ : DigitalLinePt) ∈ s
      rw [show 4 * g + (n - 1) = 4 * g + n - 1 by omega]
      exact this.1
    · show (⟨4 * g + (n + 1)⟩ : DigitalLinePt) ∈ s
      rw [show 4 * g + (n + 1) = 4 * g + n + 1 by omega]
      exact this.2

/-- The residue map `ℤ → Fin 4`: `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 3`, `3 ↦ 1` (mod `4`). -/
def digitalLineRes (n : ℤ) : Fin 4 :=
  if n % 4 = 0 then 2 else if n % 4 = 1 then 0 else if n % 4 = 2 then 3 else 1

/-- The covering map from the digital line onto the pseudocircle. -/
def digitalLineMap (x : DigitalLinePt) : Fin 4 := digitalLineRes x.val

theorem digitalLineMap_even (n : ℤ) (h : n % 2 = 0) :
    digitalLineMap ⟨n⟩ = 2 ∨ digitalLineMap ⟨n⟩ = 3 := by
  show digitalLineRes n = 2 ∨ digitalLineRes n = 3
  unfold digitalLineRes; split_ifs <;> first | exact .inl rfl | exact .inr rfl | (exfalso; omega)

theorem digitalLineMap_odd (n : ℤ) (h : n % 2 = 1) :
    digitalLineMap ⟨n⟩ = 0 ∨ digitalLineMap ⟨n⟩ = 1 := by
  show digitalLineRes n = 0 ∨ digitalLineRes n = 1
  unfold digitalLineRes; split_ifs <;> first | exact .inl rfl | exact .inr rfl | (exfalso; omega)

theorem digitalLineMap_eq_iff (a b : ℤ) :
    digitalLineMap ⟨a⟩ = digitalLineMap ⟨b⟩ ↔ a % 4 = b % 4 := by
  show digitalLineRes a = digitalLineRes b ↔ _
  unfold digitalLineRes
  constructor
  · intro h; split_ifs at h <;> omega
  · intro h; simp only [h]

theorem isQuotientMap_digitalLineMap :
    @Topology.IsQuotientMap DigitalLinePt (Fin 4) _ pseudocircleTop digitalLineMap := by
  let _ : TopologicalSpace (Fin 4) := pseudocircleTop
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun s => ?_⟩, fun y => ?_⟩
  swap
  · fin_cases y
    · exact ⟨⟨1⟩, rfl⟩
    · exact ⟨⟨3⟩, rfl⟩
    · exact ⟨⟨0⟩, rfl⟩
    · exact ⟨⟨2⟩, rfl⟩
  rw [isOpen_coinduced, isOpen_pseudocircleTop_iff, isOpen_digitalLinePt_iff]
  constructor
  · intro hs n hn he
    have hn' : digitalLineMap ⟨n⟩ ∈ s := hn
    have h23 : 2 ∈ s ∨ 3 ∈ s := by
      rcases digitalLineMap_even n he with h | h
      · exact .inl (h ▸ hn')
      · exact .inr (h ▸ hn')
    have h01 := hs h23
    refine ⟨?_, ?_⟩
    · show digitalLineMap ⟨n - 1⟩ ∈ s
      rcases digitalLineMap_odd (n - 1) (by omega) with h | h <;> rw [h]
      exacts [h01.1, h01.2]
    · show digitalLineMap ⟨n + 1⟩ ∈ s
      rcases digitalLineMap_odd (n + 1) (by omega) with h | h <;> rw [h]
      exacts [h01.1, h01.2]
  · intro hs h
    rcases h with h | h
    · have := hs 0 (show digitalLineMap ⟨0⟩ ∈ s from h) rfl
      exact ⟨this.2, this.1⟩
    · have := hs 2 (show digitalLineMap ⟨2⟩ ∈ s from h) rfl
      exact ⟨this.1, this.2⟩

/-- The minimal open neighbourhood of a point of the digital line. -/
def digitalLineNhd (e : DigitalLinePt) : Set DigitalLinePt :=
  {x | x.val = e.val ∨ (e.val % 2 = 0 ∧ (x.val = e.val - 1 ∨ x.val = e.val + 1))}

theorem isOpen_digitalLineNhd (e : DigitalLinePt) : IsOpen (digitalLineNhd e) := by
  intro n hn he
  simp only [digitalLineNhd, Set.mem_ofPred_eq] at hn ⊢
  omega

theorem isAddQuotientCoveringMap_digitalLineMap :
    @IsAddQuotientCoveringMap DigitalLinePt (Fin 4) _ pseudocircleTop digitalLineMap ℤ _ _ := by
  let _ : TopologicalSpace (Fin 4) := pseudocircleTop
  exact
  { toIsQuotientMap := isQuotientMap_digitalLineMap
    apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
      rw [digitalLineMap_eq_iff]
      constructor
      · intro h
        refine ⟨(e₁.val - e₂.val) / 4, ?_⟩
        ext
        rw [digitalLinePt_vadd_val]
        omega
      · rintro ⟨g, rfl⟩
        rw [digitalLinePt_vadd_val]
        omega
    disjoint := fun e => ⟨digitalLineNhd e, (isOpen_digitalLineNhd e).mem_nhds (.inl rfl),
      fun g ⟨x, ⟨y, hy, hyx⟩, hx⟩ => by
        simp only [digitalLineNhd, Set.mem_ofPred_eq] at hy hx
        have := congrArg DigitalLinePt.val hyx
        rw [digitalLinePt_vadd_val] at this
        omega⟩ }

/-- The step `k → k + 1 → k + 2` of the digital line, for even `k`. -/
def digitalLineStep (k : ℤ) (t : unitInterval) : DigitalLinePt :=
  if (t : ℝ) = 0 then ⟨k⟩ else if (t : ℝ) = 1 then ⟨k + 2⟩ else ⟨k + 1⟩

theorem isOpen_digitalLine_imp_mem (s : Set DigitalLinePt) (x : DigitalLinePt) (c : ℝ) :
    IsOpen {t : unitInterval | (t : ℝ) = c → x ∈ s} := by
  by_cases hx : x ∈ s
  · simp [hx]
  · have : {t : unitInterval | (t : ℝ) = c → x ∈ s} = {t : unitInterval | (t : ℝ) ≠ c} := by
      ext t; simp [hx]
    rw [this]
    exact isOpen_ne_fun continuous_subtype_val continuous_const

theorem continuous_digitalLineStep (k : ℤ) (hk : k % 2 = 0) : Continuous (digitalLineStep k) := by
  rw [continuous_def]
  intro s hs
  by_cases h1 : (⟨k + 1⟩ : DigitalLinePt) ∈ s
  · have : digitalLineStep k ⁻¹' s =
        {t : unitInterval | (t : ℝ) = 0 → (⟨k⟩ : DigitalLinePt) ∈ s} ∩
          {t : unitInterval | (t : ℝ) = 1 → (⟨k + 2⟩ : DigitalLinePt) ∈ s} := by
      ext t
      simp only [Set.mem_preimage, digitalLineStep, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases h0 : (t : ℝ) = 0
      · simp [h0]
      · by_cases h1' : (t : ℝ) = 1
        · simp [h1']
        · simp [h0, h1', h1]
    rw [this]
    exact (isOpen_digitalLine_imp_mem s _ 0).inter (isOpen_digitalLine_imp_mem s _ 1)
  · have : digitalLineStep k ⁻¹' s = ∅ := by
      ext t
      simp only [Set.mem_preimage, digitalLineStep, Set.mem_empty_iff_false, iff_false]
      split_ifs
      · intro hk0; exact h1 (hs k hk0 hk).2
      · intro hk2
        have := (hs (k + 2) hk2 (by omega)).1
        rw [show k + 2 - 1 = k + 1 by omega] at this
        exact h1 this
      · exact h1
    rw [this]
    exact isOpen_empty

/-- The path `k → k + 2` in the digital line, for even `k`. -/
def digitalLineStepPath (k : ℤ) (hk : k % 2 = 0) : Path (⟨k⟩ : DigitalLinePt) ⟨k + 2⟩ where
  toFun := digitalLineStep k
  continuous_toFun := continuous_digitalLineStep k hk
  source' := by simp [digitalLineStep]
  target' := by simp [digitalLineStep]

/-- The four-point pseudocircle is not contractible: the path `0 → 4` of the digital line lies over
a loop that a contraction would make homotopic to the constant loop, whose lift ends at `0`. -/
theorem not_contractibleSpace_pseudocircle : ¬ @ContractibleSpace (Fin 4) pseudocircleTop := by
  let _ : TopologicalSpace (Fin 4) := pseudocircleTop
  intro hc
  have cov : IsCoveringMap digitalLineMap := isAddQuotientCoveringMap_digitalLineMap.isCoveringMap
  let Γ : Path (⟨0⟩ : DigitalLinePt) ⟨4⟩ :=
    (digitalLineStepPath 0 rfl).trans (digitalLineStepPath 2 rfl)
  let γ : C(unitInterval, Fin 4) := ⟨digitalLineMap ∘ Γ, cov.continuous.comp Γ.continuous⟩
  have γ0 : γ 0 = digitalLineMap ⟨0⟩ := by simp [γ]
  have γ1 : γ 1 = digitalLineMap ⟨0⟩ := by simp [γ]; rfl
  have hlift : cov.liftPath γ ⟨0⟩ γ0 = Γ.toContinuousMap :=
    ((cov.eq_liftPath_iff' (γ_0 := γ0)).2 ⟨rfl, Γ.source⟩).symm
  let γp : Path (digitalLineMap ⟨0⟩) (digitalLineMap ⟨0⟩) := ⟨γ, γ0, γ1⟩
  have _ := hc
  have hrel : γ.HomotopicRel (ContinuousMap.const unitInterval (digitalLineMap ⟨0⟩)) {0, 1} :=
    SimplyConnectedSpace.paths_homotopic γp (Path.refl _)
  have hc0 : (ContinuousMap.const unitInterval (digitalLineMap ⟨0⟩)) 0 = digitalLineMap ⟨0⟩ := rfl
  have := cov.liftPath_apply_one_eq_of_homotopicRel hrel ⟨0⟩ γ0 hc0
  have hconst := (cov.eq_liftPath_iff' (γ_0 := hc0)
    (Γ := ContinuousMap.const unitInterval (⟨0⟩ : DigitalLinePt))).2 ⟨rfl, rfl⟩
  rw [hlift, ← hconst] at this
  have h4 := congrArg DigitalLinePt.val this
  simp at h4

/-- A space homotopy equivalent to a Hausdorff space is contractible if it is the pseudocircle: a
map from it to a Hausdorff space is constant (each open point specializes to its closed
neighbours). -/
theorem contractibleSpace_pseudocircle_of_homotopyEquiv (Y : Type) [TopologicalSpace Y] [T2Space Y]
    (e : @ContinuousMap.HomotopyEquiv (Fin 4) Y pseudocircleTop _) :
    @ContractibleSpace (Fin 4) pseudocircleTop := by
  let _ : TopologicalSpace (Fin 4) := pseudocircleTop
  have hsp : ∀ a b : Fin 4, (b = 2 ∨ b = 3) → (a = 0 ∨ a = 1) → e.toFun a = e.toFun b := by
    intro a b hb ha
    have hab : Specializes a b := specializes_iff_forall_open.2 fun s hs hbs => by
      have := (isOpen_pseudocircleTop_iff s).1 hs
        (by rcases hb with rfl | rfl; exacts [.inl hbs, .inr hbs])
      rcases ha with rfl | rfl
      exacts [this.1, this.2]
    exact (hab.map e.toFun.continuous).eq
  have hconst : ∀ a, e.toFun a = e.toFun 0 := by
    intro a
    fin_cases a
    · rfl
    · exact (hsp 1 2 (.inl rfl) (.inr rfl)).trans (hsp 0 2 (.inl rfl) (.inl rfl)).symm
    · exact (hsp 0 2 (.inl rfl) (.inl rfl)).symm
    · exact (hsp 0 3 (.inr rfl) (.inl rfl)).symm
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨e.invFun (e.toFun 0), ?_⟩
  have hc : e.invFun.comp e.toFun = ContinuousMap.const _ (e.invFun (e.toFun 0)) := by
    ext a
    simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, hconst a]
  exact (hc ▸ e.left_inv).symm

/-- The four-point pseudocircle (`0, 1` open points, `2, 3` closed points) does not lie in
`Spaces^fin`: it is a finite space with four `0`-cells, but not Hausdorff, and homotopy
equivalent to no Hausdorff space (it would be contractible; its covering by the digital line
shows it is not). Catches a definition that drops `T2Space` from the finite CW complex.
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
theorem not_finiteCW_pseudocircle :
    ¬ finiteCW.{0} (@TopCat.of (Fin 4)
      (TopologicalSpace.generateFrom {{0}, {1}, {0, 1, 2}, {0, 1, 3}})) := by
  rintro ⟨Y, hY, -, ⟨e⟩⟩
  exact not_contractibleSpace_pseudocircle (contractibleSpace_pseudocircle_of_homotopyEquiv Y e)

end TopCat
