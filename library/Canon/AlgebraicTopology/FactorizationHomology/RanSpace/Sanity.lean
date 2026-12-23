import Canon.AlgebraicTopology.FactorizationHomology.RanSpace

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opposite RanSpace

universe u

namespace RanSpaceSanity

/-- The point `{x}` of `Ran(M)`. -/
def sing {M : Type u} (x : M) : RanSpace M :=
  ⟨{x}, Set.finite_singleton x, Set.singleton_nonempty x⟩

/-- The point `{x, y}` of `Ran(M)`. -/
def pair {M : Type u} (x y : M) : RanSpace M :=
  ⟨{x, y}, (Set.finite_singleton y).insert x, Set.insert_nonempty x {y}⟩

/-- The underlying set of `{x}`. -/
theorem sing_val {M : Type u} (x : M) : (sing x).1 = {x} := rfl

/-- The underlying set of `{x, y}`. -/
theorem pair_val {M : Type u} (x y : M) : (pair x y).1 = {x, y} := rfl

/-- `Ran(pt)` is a single point. -/
theorem ranSpace_unit_unique : ∃ S : RanSpace Unit, ∀ T : RanSpace Unit, T = S :=
  ⟨⟨Set.univ, Set.finite_univ, Set.univ_nonempty⟩, fun T => Subtype.ext T.2.2.eq_univ⟩

/-- Degenerate: `Ran(∅)` is empty. -/
theorem ranSpace_empty_isEmpty : IsEmpty (RanSpace Empty) :=
  ⟨fun S => S.2.2.some.elim⟩

/-- The map `x ↦ {x}`, `M → Ran(M)`, is continuous (the preimage of `Ran({U_i})` is `⋂ U_i`). -/
theorem continuous_sing {M : Type u} [TopologicalSpace M] :
    Continuous (sing : M → RanSpace M) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨k, U, hU, -, rfl⟩
  have h : sing ⁻¹' basicSet U = ⋂ i, U i := by
    ext x
    constructor
    · rintro ⟨-, h⟩
      exact Set.mem_iInter.2 fun i => Set.singleton_inter_nonempty.1 (h i)
    · intro h
      have h' := Set.mem_iInter.1 h
      show (sing x).1 ⊆ ⋃ i, U i ∧ ∀ i, ((sing x).1 ∩ U i).Nonempty
      rw [sing_val]
      exact ⟨Set.singleton_subset_iff.2 (Set.mem_iUnion.2 ⟨0, h' 0⟩),
        fun i => Set.singleton_inter_nonempty.2 (h' i)⟩
  rw [h]
  exact isOpen_iInter_of_finite hU

/-- `Ran({U_i})` is open for every finite family of pairwise disjoint open sets, however many. -/
theorem isOpen_basicSet {M : Type u} [TopologicalSpace M] {k : ℕ} (U : Fin (k + 1) → Set M)
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Function.onFun Disjoint U)) :
    IsOpen (basicSet U) :=
  isOpen_generateFrom_of_mem ⟨k, U, hU, hd, rfl⟩

/-- `Ran({{0}, {1}}) = {{0, 1}}` in `Ran(ℕ)`. -/
theorem basicSet_zero_one : basicSet ![({0} : Set ℕ), {1}] = {pair 0 1} := by
  ext S
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsub, hmeet⟩
    apply Subtype.ext
    apply Set.Subset.antisymm
    · intro x hx
      have := hsub hx
      simpa [Fin.exists_fin_two, pair] using this
    · obtain ⟨a, ha, ha0⟩ := hmeet 0
      obtain ⟨b, hb, hb1⟩ := hmeet 1
      simp at ha0 hb1
      subst ha0 hb1
      exact Set.insert_subset_iff.2 ⟨ha, Set.singleton_subset_iff.2 hb⟩
  · rintro rfl
    refine ⟨fun x hx => ?_, Fin.forall_fin_two.2 ⟨⟨0, by simp [pair]⟩, ⟨1, by simp [pair]⟩⟩⟩
    have hx' : x = 0 ∨ x = 1 := by simpa [pair] using hx
    rcases hx' with rfl | rfl <;> simp [Fin.exists_fin_two]

/-- Degenerate: for the one-member family `{M}`, `Ran({M}) = Ran(M)`. -/
theorem basicSet_univ {M : Type u} : basicSet (fun _ : Fin 1 => (Set.univ : Set M)) = Set.univ :=
  Set.eq_univ_of_forall fun S => by
    simp only [basicSet, Set.mem_ofPred_eq]
    exact ⟨fun x _ => Set.mem_iUnion.2 ⟨0, trivial⟩, fun _ => by simpa using S.2.2⟩

/-- `D({0}, {1}) = 2` in `Ran(ℝ)`: the two one-sided distances are added. -/
theorem hausdorffSumDist_zero_one : hausdorffSumDist (sing (0 : ℝ)) (sing 1) = 2 := by
  simp only [hausdorffSumDist, sing, Set.image_singleton, Metric.infDist_singleton,
    csSup_singleton, Real.dist_eq]
  norm_num

/-- `D({0}, {0, 1}) = 0 + 1 = 1` in `Ran(ℝ)`: both one-sided distances enter. -/
theorem hausdorffSumDist_zero_pair : hausdorffSumDist (sing (0 : ℝ)) (pair 0 1) = 1 := by
  have h0 : Metric.infDist (0 : ℝ) {0, 1} = 0 := Metric.infDist_zero_of_mem (by simp)
  simp only [hausdorffSumDist, sing, pair, Set.image_singleton, Set.image_insert_eq, h0,
    Metric.infDist_singleton, csSup_singleton, csSup_pair, Real.dist_eq]
  norm_num

/-- `D(S, S) = 0`. -/
theorem hausdorffSumDist_self {M : Type u} [PseudoMetricSpace M] (S : RanSpace M) :
    hausdorffSumDist S S = 0 := by
  have h : (Metric.infDist · S.1) '' S.1 = {0} :=
    (Set.image_congr (g := fun _ => (0 : ℝ)) fun _ hx => Metric.infDist_zero_of_mem hx).trans
      (S.2.2.image_const 0)
  simp [hausdorffSumDist, h]

/-- Degenerate: `Ran(M)_∅ = Ran(M)`. -/
theorem containing_empty {M : Type u} : containing (∅ : Set M) = Set.univ :=
  Set.eq_univ_of_forall fun T => Set.empty_subset T.1

/-- `{0, 1} ∈ Ran(ℕ)_{{0}}` and `{1} ∉ Ran(ℕ)_{{0}}`. -/
theorem containing_zero : pair (0 : ℕ) 1 ∈ containing {0} ∧ sing (1 : ℕ) ∉ containing {0} :=
  ⟨show ({0} : Set ℕ) ⊆ {0, 1} by simp, show ¬ ({0} : Set ℕ) ⊆ {1} by simp⟩

/-- Degenerate: `Ran_{≤0}(M) = ∅` (a point of `Ran(M)` is nonempty). -/
theorem cardLE_zero {M : Type u} : cardLE (M := M) 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun S hS =>
    S.2.2.ne_empty ((Set.ncard_eq_zero S.2.1).1 (Nat.le_zero.1 hS))

/-- `{0, 1} ∈ Ran_{≤2}(ℕ)`, `{0, 1} ∉ Ran_{≤1}(ℕ)`, `{0, 1} ∈ Ran_2(ℕ)`. -/
theorem pair_mem_card :
    pair (0 : ℕ) 1 ∈ cardLE 2 ∧ pair (0 : ℕ) 1 ∉ cardLE 1 ∧ pair (0 : ℕ) 1 ∈ cardEq 2 := by
  have h : (pair (0 : ℕ) 1).1.ncard = 2 := Set.ncard_pair (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cardLE, cardEq, Set.mem_ofPred_eq, h] <;> norm_num

/-- `Ran_n(M) ⊆ Ran_{≤n}(M)`. -/
theorem cardEq_subset_cardLE {M : Type u} (n : ℕ) : cardEq (M := M) n ⊆ cardLE n :=
  fun S (h : S.1.ncard = n) => (le_of_eq h : S.1.ncard ≤ n)

/-- `U` is open in the finer topology iff `U ∩ Ran_{≤n}(M)` is open in `Ran_{≤n}(M)` for all `n`. -/
theorem isOpen_finerTopology_iff {M : Type u} [TopologicalSpace M] (U : Set (RanSpace M)) :
    IsOpen[finerTopology] U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (cardLE (M := M) n)) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- Every inclusion `Ran_{≤n}(M) → Ran(M)` is continuous for the finer topology. -/
theorem continuous_val_finerTopology {M : Type u} [TopologicalSpace M] (n : ℕ) :
    Continuous[_, finerTopology] (Subtype.val : cardLE (M := M) n → RanSpace M) :=
  continuous_iff_coinduced_le.2
    (le_iSup (fun k => coinduced (Subtype.val : cardLE (M := M) k → RanSpace M) inferInstance) n)

/-- The finer topology refines the topology of `Ran(M)`. -/
theorem finerTopology_le {M : Type u} [TopologicalSpace M] :
    (finerTopology : TopologicalSpace (RanSpace M)) ≤ instTopologicalSpace :=
  TopologicalSpace.le_def.2 fun U hU =>
    (isOpen_finerTopology_iff U).2 fun _ => hU.preimage continuous_subtype_val

/-- Degenerate: for finite `M` the finer topology is the topology of `Ran(M)`, because
`Ran_{≤|M|}(M) = Ran(M)`. -/
theorem finerTopology_eq_of_finite {M : Type u} [TopologicalSpace M] [Finite M] :
    (finerTopology : TopologicalSpace (RanSpace M)) = instTopologicalSpace := by
  refine le_antisymm finerTopology_le (TopologicalSpace.le_def.2 fun U hU => ?_)
  have hall : ∀ S : RanSpace M, S ∈ cardLE (M := M) (Nat.card M) := fun S =>
    (Set.ncard_le_ncard (Set.subset_univ S.1)).trans (Set.ncard_univ M).le
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 ((isOpen_finerTopology_iff U).1 hU (Nat.card M))
  have hV' : V = U := Set.ext fun S => Set.ext_iff.1 hVU ⟨S, hall S⟩
  exact hV' ▸ hV

/-- `Supp {{0}, {1}} = {0, 1}` in `ℕ`, and `Supp ∅ = ∅`. -/
theorem support_sing_sing :
    support ({sing 0, sing 1} : Set (RanSpace ℕ)) = {0, 1} ∧
      support (∅ : Set (RanSpace ℕ)) = ∅ := by
  refine ⟨?_, by simp [support]⟩
  simp only [support, Set.biUnion_insert, Set.biUnion_singleton, sing_val, Set.singleton_union]

/-- `{{0}}` and `{{0, 1}}` are disjoint subsets of `Ran(ℕ)` but not independent. -/
theorem not_independent_sing_pair :
    Disjoint ({sing 0} : Set (RanSpace ℕ)) {pair 0 1} ∧
      ¬ Independent ({sing 0} : Set (RanSpace ℕ)) {pair 0 1} := by
  refine ⟨Set.disjoint_singleton.2 fun h => ?_, fun h => ?_⟩
  · have h1 : (1 : ℕ) ∈ (pair (0 : ℕ) 1).1 := by simp [pair]
    rw [← h] at h1
    simp [sing] at h1
  · exact Set.disjoint_left.1 h
      (show (0 : ℕ) ∈ support {sing 0} from
        Set.mem_biUnion (Set.mem_singleton _) (Set.mem_singleton 0))
      (show (0 : ℕ) ∈ support {pair 0 1} from
        Set.mem_biUnion (Set.mem_singleton _) (Set.mem_insert 0 _))

/-- `{{0}}` and `{{1}}` are independent subsets of `Ran(ℕ)`. -/
theorem independent_sing_sing : Independent ({sing 0} : Set (RanSpace ℕ)) {sing 1} := by
  simp only [Independent, support, Set.biUnion_singleton, sing_val]
  exact Set.disjoint_singleton.2 (by norm_num)

/-- `{{0}} ⋆ {{1}} = {{0, 1}}` in `Ran(ℕ)`. -/
theorem starProd_sing_sing : starProd {sing (0 : ℕ)} {sing 1} = {pair 0 1} := by
  rw [starProd, Set.image2_singleton]
  exact Set.singleton_eq_singleton_iff.2 (Subtype.ext Set.singleton_union)

/-- `{{0}} ⋆ {{0}} = {{0}}`: the unions need not be disjoint. -/
theorem starProd_sing_self : starProd {sing (0 : ℕ)} {sing 0} = {sing 0} := by
  rw [starProd, Set.image2_singleton]
  exact Set.singleton_eq_singleton_iff.2 (Subtype.ext (Set.union_self _))

/-- Degenerate: `U ⋆ ∅ = ∅`. -/
theorem starProd_empty {M : Type u} (U : Set (RanSpace M)) : starProd U ∅ = ∅ :=
  Set.image2_empty_right

/-- On an empty space every open set is `⊥`. -/
theorem opens_eq_bot {X : TopCat.{u}} [IsEmpty X] (U : Opens X) : U = ⊥ :=
  SetLike.ext fun x => isEmptyElim x

/-- On an empty space morphisms of sheaves of sets are unique. -/
theorem sheafHom_subsingleton {X : TopCat.{u}} [IsEmpty X] (G F : X.Sheaf (Type u)) :
    Subsingleton (G ⟶ F) :=
  ⟨fun _ _ => Sheaf.hom_ext (NatTrans.ext (funext fun U =>
    (F.isTerminalOfEqEmpty (opens_eq_bot U.unop)).hom_ext _ _))⟩

/-- On an empty space there is a morphism between any two sheaves of sets. -/
theorem sheafHom_nonempty {X : TopCat.{u}} [IsEmpty X] (G F : X.Sheaf (Type u)) :
    Nonempty (G ⟶ F) :=
  ⟨ObjectProperty.homMk
    { app := fun U => (F.isTerminalOfEqEmpty (opens_eq_bot U.unop)).from _
      naturality := fun _ V _ => (F.isTerminalOfEqEmpty (opens_eq_bot V.unop)).hom_ext _ _ }⟩

/-- Degenerate: every sheaf of sets on `Ran(∅) = ∅` is constructible. -/
theorem isConstructible_empty (F : (TopCat.of (RanSpace Empty)).Sheaf (Type)) :
    IsConstructible Empty F := by
  have : IsEmpty (TopCat.of (RanSpace Empty)) := ranSpace_empty_isEmpty
  refine ⟨fun G g _ => ?_, fun n x => (ranSpace_empty_isEmpty.false x.1.1).elim⟩
  have := sheafHom_subsingleton G F
  obtain ⟨f⟩ := sheafHom_nonempty G F
  exact ⟨f, fun n => (sheafHom_subsingleton _ _).elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- The units `F → i(n)_* i(n)^* F` form a cone over the tower of condition (1):
`truncationUnit (n + 1) ≫ truncationMap n = truncationUnit n`. -/
theorem truncationUnit_succ_comp {M : Type u} [TopologicalSpace M] (n : ℕ) :
    truncationUnit M (n + 1) ≫ truncationMap M n = truncationUnit M n := by
  have h := Adjunction.unit_leftAdjointUniq_hom
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (inclLE M (n + 1))).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (inclSucc M n)))
    (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (inclLE M n))
  unfold truncationUnit
  rw [← h]
  ext F : 2
  simp only [truncationMap, NatTrans.comp_app, Adjunction.comp_unit_app,
    Functor.whiskerRight_app, Category.assoc]
  rfl

/-- The sections of a terminal sheaf of sets are terminal. -/
def isTerminalSections {X : TopCat.{u}} {F : X.Sheaf (Type u)} (hF : IsTerminal F)
    (V : Opens X) : IsTerminal (F.presheaf.obj (op V)) :=
  hF.isTerminalObj (sheafToPresheaf _ (Type u) ⋙ (evaluation _ _).obj (op V))

/-- A terminal sheaf of sets is locally constant (constant on `⊤` with value `PUnit`). -/
theorem isLocallyConstantOfSets_of_isTerminal {X : TopCat.{u}} {F : X.Sheaf (Type u)}
    (hF : IsTerminal F) : TopCat.Sheaf.IsLocallyConstantOfSets F := by
  intro x
  have hu : ∀ V : Opens X, Unique (F.presheaf.obj (op V)) := fun V =>
    Types.isTerminalEquivUnique _ (isTerminalSections hF V)
  refine ⟨⊤, trivial, PUnit, fun _ => (hu ⊤).default, fun y hy => ⟨fun _ _ _ => rfl, ?_⟩⟩
  intro t
  obtain ⟨V, hyV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf t
  refine ⟨PUnit.unit, ?_⟩
  show F.presheaf.germ ⊤ y hy default = _
  rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE le_top : V ⟶ ⊤) y hyV]
  exact congrArg _ ((hu V).uniq _ |>.trans ((hu V).uniq s).symm)

/-- The pullback of sheaves of sets is left exact. -/
theorem preservesFiniteLimits_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback (Type u) f) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

/-- The pullback of a terminal sheaf of sets is terminal. -/
def isTerminalPullback {X Y : TopCat.{u}} (f : X ⟶ Y) {F : Y.Sheaf (Type u)}
    (hF : IsTerminal F) : IsTerminal ((TopCat.Sheaf.pullback (Type u) f).obj F) :=
  have := preservesFiniteLimits_pullback f
  hF.isTerminalObj _

/-- A terminal sheaf of sets on `Ran(M)` is constructible: every `i(n)_* i(n)^* F` is
terminal, and so is every restriction to a stratum. -/
theorem isConstructible_of_isTerminal {M : Type u} [TopologicalSpace M]
    {F : (TopCat.of (RanSpace M)).Sheaf (Type u)} (hF : IsTerminal F) :
    IsConstructible M F := by
  refine ⟨fun G g _ => ⟨hF.from G, fun n => ?_, fun f _ => hF.hom_ext _ _⟩, fun n => ?_⟩
  · exact ((isTerminalPullback (inclLE M n) hF).isTerminalObj
      (TopCat.Sheaf.pushforward (Type u) (inclLE M n))).hom_ext _ _
  · exact isLocallyConstantOfSets_of_isTerminal
      (isTerminalPullback _ (isTerminalPullback _ hF))

/-- The terminal sheaf of sets on `Ran(M)` is constructible, for every space `M` (so also for
nonempty `M`, e.g. `ℝ`). -/
theorem isConstructible_terminal {M : Type u} [TopologicalSpace M] :
    IsConstructible M
      (⊤_ Sheaf (Opens.grothendieckTopology (TopCat.of (RanSpace M))) (Type u) :
        Sheaf (Opens.grothendieckTopology (TopCat.of (RanSpace M))) (Type u)) :=
  isConstructible_of_isTerminal
    (terminalIsTerminal (C := Sheaf (Opens.grothendieckTopology (TopCat.of (RanSpace M))) (Type u)))

/-- A constructible sheaf restricts to a locally constant sheaf on every open stratum
`Ran_n(M) ⊆ Ran_{≤n}(M)`. -/
theorem IsConstructible.isLocallyConstant_stratum {M : Type u} [TopologicalSpace M]
    {F : (TopCat.of (RanSpace M)).Sheaf (Type u)} (h : IsConstructible M F) (n : ℕ) :
    TopCat.Sheaf.IsLocallyConstantOfSets ((TopCat.Sheaf.pullback (Type u)
      (inclStratum M n)).obj ((TopCat.Sheaf.pullback (Type u) (inclLE M n)).obj F)) :=
  h.2 n

end RanSpaceSanity
