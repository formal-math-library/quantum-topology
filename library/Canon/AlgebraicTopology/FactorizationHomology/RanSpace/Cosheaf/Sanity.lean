import Canon.AlgebraicTopology.FactorizationHomology.RanSpace.Cosheaf
import Mathlib.Topology.Sheaves.PUnit
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite RanSpace

universe u

namespace RanSpaceCosheafSanity

/-- Degenerate: a cosheaf sends `∅` to an initial object (the sheaf condition for the empty
cover). -/
theorem isCosheaf_isInitial_bot {X : TopCat.{u}} {C : Type*} [Category.{u} C] {F : Opens X ⥤ C}
    (h : IsCosheaf F) : Nonempty (IsInitial (F.obj ⊥)) := by
  have hu : ∀ c : C, Unique (F.obj ⊥ ⟶ c) := fun c => Types.isTerminalEquivUnique _
    (TopCat.Sheaf.isTerminalOfEmpty (⟨F.op ⋙ yoneda.obj c, h c⟩ : X.Sheaf (Type u)))
  exact ⟨IsInitial.ofUniqueHom (fun c => (hu c).default) fun c m => (hu c).uniq m⟩

/-- On the point, `F` is a cosheaf iff `F(∅)` is initial (the value on the point is free). -/
theorem isCosheaf_punit_iff {C : Type*} [Category.{u} C] (F : Opens (TopCat.of PUnit.{u + 1}) ⥤ C) :
    IsCosheaf F ↔ Nonempty (IsInitial (F.obj ⊥)) :=
  ⟨isCosheaf_isInitial_bot, fun ⟨hI⟩ c => TopCat.Presheaf.isSheaf_on_punit_of_isTerminal _
    ((Types.isTerminalEquivUnique _).symm ⟨⟨hI.to c⟩, fun m => hI.hom_ext m _⟩)⟩

/-- `Ran(∅)` is empty. -/
instance : IsEmpty (RanSpace Empty) := ⟨fun S => S.2.2.some.elim⟩

/-- `Ran(∅)` is indiscrete. -/
theorem ranSpace_empty_str : (TopCat.of (RanSpace Empty)).str = ⊤ := by
  have : IsEmpty (TopCat.of (RanSpace Empty)) := inferInstanceAs (IsEmpty (RanSpace Empty))
  exact TopologicalSpace.ext (funext fun s => propext
    ⟨fun _ => by rw [Set.eq_empty_of_isEmpty s]; exact @isOpen_empty _ ⊤,
     fun _ => by
      rw [Set.eq_empty_of_isEmpty s]; exact @isOpen_empty _ (TopCat.of (RanSpace Empty)).str⟩)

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

/-- Degenerate: on `Ran(∅) = ∅`, `F` is a constructible cosheaf iff `F(∅)` is initial. -/
theorem isConstructibleCosheaf_empty_iff {C : Type*} [Category.{0} C]
    (F : Opens (RanSpace Empty) ⥤ C) :
    IsConstructibleCosheaf F ↔ Nonempty (IsInitial (F.obj ⊥)) := by
  refine ⟨fun h => isCosheaf_isInitial_bot h.fst, fun ⟨hI⟩ => ?_⟩
  have : IsEmpty (TopCat.of (RanSpace Empty)) := inferInstanceAs (IsEmpty (RanSpace Empty))
  have hc : IsCosheaf (X := TopCat.of (RanSpace Empty)) F := fun c =>
    TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete ranSpace_empty_str _
      ((Types.isTerminalEquivUnique _).symm ⟨⟨hI.to c⟩, fun m => hI.hom_ext m _⟩)
  refine ⟨hc, fun c => ⟨fun G g _ => ?_, fun n x => isEmptyElim x.1.1⟩⟩
  have := sheafHom_subsingleton G ⟨_, hc c⟩
  obtain ⟨f⟩ := sheafHom_nonempty G ⟨_, hc c⟩
  exact ⟨f, fun n => (sheafHom_subsingleton _ _).elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- The germ map from a smallest open neighbourhood `V` of `x` is bijective. -/
theorem germ_bijective_of_le {X : TopCat.{0}} (F : X.Presheaf Type) {V : Opens X} {x : X}
    (hx : x ∈ V) (hV : ∀ W : Opens X, x ∈ W → V ≤ W) : Function.Bijective (F.germ V x hx) := by
  have key : ∀ (W : Opens X) (hW : x ∈ W) (i : W ⟶ V) (s : F.obj (op V)),
      F.map (homOfLE (hV W hW)).op (F.map i.op s) = s := by
    intro W hW i s
    rw [← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (homOfLE (hV W hW) ≫ i) (𝟙 V), op_id, Functor.map_id_apply]
  refine ⟨fun s t hst => ?_, fun g => ?_⟩
  · obtain ⟨W, hW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq F x hx hx s t hst
    rw [← key W hW iU s, ← key W hW iU t, e, Subsingleton.elim iV iU]
  · obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F g
    exact ⟨F.map (homOfLE (hV W hW)).op s, TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩

/-- Maps to `Bool` out of a stalk at a point with a smallest open neighbourhood `V` are
maps out of the sections over `V`. -/
def stalkArrowEquiv {X : TopCat.{0}} (F : X.Presheaf Type) {V : Opens X} {x : X} (hx : x ∈ V)
    (hV : ∀ W : Opens X, x ∈ W → V ≤ W) : (F.stalk x ⟶ Bool) ≃ (F.obj (op V) → Bool) :=
  TypeCat.homEquiv.trans
    ((Equiv.ofBijective _ (germ_bijective_of_le F hx hV)).symm.arrowCongr (Equiv.refl Bool))

open Classical in
/-- Maps `(f^* g^* G)_x → Bool` are maps `G_{g (f x)} → Bool` (the adjunctions
`f^* ⊣ f_*`, `g^* ⊣ g_*` and stalk `⊣` skyscraper, with `g_* f_*` of the skyscraper at `x` the
skyscraper at `g (f x)`). -/
def stalkPullbackArrowEquiv {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (G : Z.Sheaf Type)
    (x : X) :
    (((TopCat.Sheaf.pullback Type g ⋙ TopCat.Sheaf.pullback Type f).obj G).presheaf.stalk x ⟶
      Bool) ≃ (G.presheaf.stalk (g (f x)) ⟶ Bool) :=
  ((stalkSkyscraperSheafAdjunction x).homEquiv _ Bool).trans
    ((((TopCat.Sheaf.pullbackPushforwardAdjunction Type g).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction Type f)).homEquiv G _).trans
        ((stalkSkyscraperSheafAdjunction (g (f x))).homEquiv G Bool).symm)

/-- The point `{False}` of `Ran(Prop)`. -/
def sierpFalse : RanSpace Prop := ⟨{False}, Set.finite_singleton _, Set.singleton_nonempty _⟩

/-- The point `{True}` of `Ran(Prop)`. -/
def sierpTrue : RanSpace Prop := ⟨{True}, Set.finite_singleton _, Set.singleton_nonempty _⟩

/-- Every open subset of `Ran(Prop)` containing `{False}` is all of `Ran(Prop)`. -/
theorem ranProp_eq_univ_of_mem {W : Set (RanSpace Prop)} (hW : IsOpen W) (h : sierpFalse ∈ W) :
    W = Set.univ := by
  induction hW with
  | basic s hs =>
    obtain ⟨k, U, hU, -, rfl⟩ := hs
    have hU' : ∀ i, U i = Set.univ := fun i => by
      obtain ⟨x, hx, hxU⟩ := h.2 i
      obtain rfl : x = False := hx
      have hN : U i ∈ nhds False := (hU i).mem_nhds hxU
      rwa [nhds_false, Filter.mem_top] at hN
    refine Set.eq_univ_of_forall fun S => ⟨fun x _ => Set.mem_iUnion.2 ⟨0, by rw [hU']; trivial⟩,
      fun i => ?_⟩
    obtain ⟨x, hx⟩ := S.2.2
    exact ⟨x, hx, by rw [hU']; trivial⟩
  | univ => rfl
  | inter s t _ _ ihs iht => rw [ihs h.1, iht h.2, Set.inter_self]
  | sUnion S _ ih =>
    obtain ⟨s, hs, hsF⟩ := Set.mem_sUnion.1 h
    exact Set.eq_univ_of_univ_subset fun x _ => Set.mem_sUnion.2 ⟨s, hs, (ih s hs hsF) ▸ trivial⟩

/-- The open set `Ran({True}) = {{True}}` of `Ran(Prop)`. -/
def ranTrue : Opens (RanSpace Prop) := ranOpen ⟨{True}, isOpen_singleton_true⟩

/-- `Ran({True})` is the one point `{True}`. -/
theorem mem_ranTrue (S : RanSpace Prop) : S ∈ ranTrue ↔ S = sierpTrue := by
  constructor
  · intro h
    have h1 := h.1
    obtain ⟨x, hx⟩ := S.2.2
    refine Subtype.ext (Set.Subset.antisymm (fun y hy => ?_) fun y hy => ?_)
    · obtain ⟨_, h⟩ := Set.mem_iUnion.1 (h1 hy); exact h
    · obtain ⟨_, h'⟩ := Set.mem_iUnion.1 (h1 hx)
      obtain rfl : y = True := hy
      rwa [show x = True from h'] at hx
  · rintro rfl
    exact ⟨fun y hy => Set.mem_iUnion.2 ⟨0, hy⟩, fun _ => ⟨True, rfl, rfl⟩⟩

/-- `{False} ∉ Ran({True})`. -/
theorem sierpFalse_not_mem_ranTrue : sierpFalse ∉ ranTrue := fun h =>
  false_ne_true (Set.singleton_eq_singleton_iff.1 (congrArg Subtype.val ((mem_ranTrue _).1 h)))

/-- The skyscraper (étalé) cosheaf at `{False}` on `Ran(Sierpiński)`,
`U ↦ {p : Unit // {False} ∈ U}`. -/
def skyFalse : Opens (RanSpace Prop) ⥤ Type where
  obj U := {_p : Unit // sierpFalse ∈ U}
  map i := ↾fun p => ⟨p.1, i.le p.2⟩

/-- `skyFalse` is a cosheaf: `Hom(skyFalse -, c)` glues uniquely. -/
theorem skyFalse_isCosheaf : IsCosheaf (X := TopCat.of (RanSpace Prop)) skyFalse := by
  intro c
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι U sf hsf
  let t : ∀ i, skyFalse.obj (U i) ⟶ c := sf
  have ht : ∀ i j (p : Unit) (hi : sierpFalse ∈ U i) (hj : sierpFalse ∈ U j),
      t i ⟨p, hi⟩ = t j ⟨p, hj⟩ :=
    fun i j p hi hj => ConcreteCategory.congr_hom (hsf i j)
      (⟨p, (⟨hi, hj⟩ : sierpFalse ∈ U i ⊓ U j)⟩ : skyFalse.obj (U i ⊓ U j))
  have hmem : ∀ p : skyFalse.obj (iSup U), ∃ i, sierpFalse ∈ U i := fun p =>
    Opens.mem_iSup.1 p.2
  refine ⟨(↾fun p => t (hmem p).choose ⟨p.1, (hmem p).choose_spec⟩ :
    skyFalse.obj (iSup U) ⟶ c), ?_, ?_⟩
  · intro i
    refine ConcreteCategory.hom_ext (C := Type) (X := skyFalse.obj (U i)) _ (t i) fun p => ?_
    exact ht _ _ _ _ _
  · intro s hs
    refine ConcreteCategory.hom_ext (C := Type) (X := skyFalse.obj (iSup U)) s _ fun p => ?_
    exact ConcreteCategory.congr_hom (hs (hmem p).choose)
      (⟨p.1, (hmem p).choose_spec⟩ : skyFalse.obj _)

/-- `Hom(skyFalse(Ran(Prop)), Bool) = Bool`. -/
def skyFalseTopEquiv : (skyFalse.obj ⊤ ⟶ Bool) ≃ Bool :=
  TypeCat.homEquiv.trans
    { toFun := fun f => f ⟨(), trivial⟩
      invFun := fun c _ => c
      left_inv := fun f => funext fun _ => congrArg f (Subtype.ext rfl)
      right_inv := fun _ => rfl }

/-- `Hom(skyFalse(Ran({True})), Bool) = pt`. -/
def skyFalseTrueEquiv : (skyFalse.obj ranTrue ⟶ Bool) ≃ Unit :=
  TypeCat.homEquiv.trans
    { toFun := fun _ => ()
      invFun := fun _ p => (sierpFalse_not_mem_ranTrue p.2).elim
      left_inv := fun _ => funext fun p => (sierpFalse_not_mem_ranTrue p.2).elim
      right_inv := fun _ => rfl }

/-- The point `S` of the stratum `Ran_1(Prop) ⊆ Ran_{≤1}(Prop)`, for a singleton `S`. -/
def stratumPt (S : RanSpace Prop) (h : S.1.ncard = 1) :
    TopCat.of (Subtype.val ⁻¹' cardEq (M := Prop) 1 : Set (cardLE (M := Prop) 1)) :=
  ⟨⟨S, h.le⟩, h⟩

/-- Non-instance: on `Ran(Sierpiński)` the skyscraper cosheaf at `{False}`,
`F(U) = {p : Unit // {False} ∈ U}`, is a cosheaf but not a constructible one: `F_Bool` restricted
to the stratum `Ran_1` has stalks `Bool` at `{False}` and `pt` at `{True}`, and `{False}` has no
neighbourhood but the whole stratum. -/
theorem isCosheaf_and_not_isConstructibleCosheaf_skyFalse :
    IsCosheaf (X := TopCat.of (RanSpace Prop)) skyFalse ∧ ¬ IsConstructibleCosheaf skyFalse := by
  refine ⟨skyFalse_isCosheaf, ?_⟩
  rintro ⟨hc, hcon⟩
  let G : (TopCat.of (RanSpace Prop)).Sheaf Type := ⟨skyFalse.op ⋙ yoneda.obj Bool, hc Bool⟩
  let a := stratumPt sierpFalse (Set.ncard_singleton _)
  let b := stratumPt sierpTrue (Set.ncard_singleton _)
  obtain ⟨U, haU, A, η, hη⟩ := (hcon Bool).2 1 a
  have hbU : b ∈ U := by
    obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 U.isOpen
    obtain ⟨t', ht', hte'⟩ := isOpen_induced_iff.1 ht
    have haU' : a ∈ (U : Set _) := haU
    rw [← hte, ← hte'] at haU'
    have hb : b ∈ Subtype.val ⁻¹' (Subtype.val ⁻¹' t') := by
      rw [ranProp_eq_univ_of_mem ht' haU']; trivial
    rw [hte', hte] at hb
    exact hb
  have eA : ∀ x (hx : x ∈ U), (A → Bool) ≃ ((((TopCat.Sheaf.pullback Type (inclLE Prop 1) ⋙
      TopCat.Sheaf.pullback Type (inclStratum Prop 1)).obj G).presheaf.stalk x ⟶ Bool)) :=
    fun x hx => ((Equiv.ofBijective _ (hη x hx)).arrowCongr (Equiv.refl Bool)).trans
      TypeCat.homEquiv.symm
  have eTop : (G.presheaf.stalk sierpFalse ⟶ Bool) ≃ (Bool → Bool) :=
    (stalkArrowEquiv G.presheaf (V := ⊤) trivial fun W hW S _ => by
      change S ∈ (W : Set _)
      rw [ranProp_eq_univ_of_mem W.isOpen hW]; trivial).trans
      (skyFalseTopEquiv.arrowCongr (Equiv.refl Bool))
  have eTrue : (G.presheaf.stalk sierpTrue ⟶ Bool) ≃ (Unit → Bool) :=
    (stalkArrowEquiv G.presheaf (V := ranTrue) ((mem_ranTrue _).2 rfl) fun W hW S hS => by
      rw [(mem_ranTrue S).1 hS]; exact hW).trans
      (skyFalseTrueEquiv.arrowCongr (Equiv.refl Bool))
  have e : (Bool → Bool) ≃ (Unit → Bool) :=
    eTop.symm.trans ((stalkPullbackArrowEquiv (inclStratum Prop 1) (inclLE Prop 1) G a).symm.trans
      ((eA a haU).symm.trans ((eA b hbU).trans
        ((stalkPullbackArrowEquiv (inclStratum Prop 1) (inclLE Prop 1) G b).trans eTrue))))
  exact absurd (Fintype.card_congr e) (by simp)

/-- `⋆` of the pair `(U, V)` is `U ⋆ V`. -/
theorem iStarProd_pair {M : Type u} (U V : Set (RanSpace M)) :
    iStarProd ![U, V] = starProd U V := by
  ext S
  constructor
  · rintro ⟨T, hT, hS⟩
    exact ⟨T 0, hT 0, T 1, hT 1, Subtype.ext (by
      rw [hS]; ext x; simp [union, Fin.exists_fin_two])⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact ⟨![A, B], fun i => by fin_cases i <;> simpa, by ext x; simp [union, Fin.exists_fin_two]⟩

/-- In a morphism `(U) → (V)` of `Fact(M)^⊗` the point `1` goes to `1`. -/
theorem single_α {M : Type u} [TopologicalSpace M] {U V : Opens (RanSpace M)}
    (f : FactTensor.single U ⟶ FactTensor.single V) : f.α (some 0) = some 0 := by
  obtain ⟨x, hx⟩ := f.surjective (some 0)
  cases x with
  | none => rw [f.map_none] at hx; cases hx
  | some j => rwa [Subsingleton.elim j 0] at hx

/-- `Fact(M)`, the fibre of `Fact(M)^⊗` over `⟨1⟩`, is the poset of open sets of `Ran(M)`:
there is a morphism `(U) → (V)` iff `U ⊆ V`. -/
theorem single_hom_iff {M : Type u} [TopologicalSpace M] (U V : Opens (RanSpace M)) :
    Nonempty (FactTensor.single U ⟶ FactTensor.single V) ↔ U ≤ V := by
  constructor
  · rintro ⟨f⟩ S hS
    have : Nonempty {j // f.α (some j) = some 0} := ⟨⟨0, single_α f⟩⟩
    exact f.starProd_subset 0 ⟨fun _ => S, fun _ => hS, (Set.iUnion_const _).symm⟩
  · intro hUV
    refine ⟨FactTensor.Hom.mk id rfl Function.surjective_id
      (fun _ j k hjk _ _ => (hjk (Subsingleton.elim j k)).elim) (fun i S hS => ?_)
      (fun _ _ _ x hx => ?_)⟩
    swap
    · obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨S, hUV hS, hxS⟩
    obtain ⟨T, hT, hS⟩ := hS
    have : S = T ⟨i, rfl⟩ := Subtype.ext (hS.trans (Set.Subset.antisymm
      (Set.iUnion_subset fun j => by obtain rfl := Subsingleton.elim j ⟨i, rfl⟩; exact subset_rfl)
      (Set.subset_iUnion (fun j => (T j).1) _)))
    rw [this]
    exact hUV (hT _)

/-- Nonunitality: there is no morphism from a one-term to a two-term sequence (`α` is
surjective). -/
theorem isEmpty_single_to_pair {M : Type u} [TopologicalSpace M] (U V W : Opens (RanSpace M)) :
    IsEmpty (FactTensor.single U ⟶ (⟨2, ![V, W]⟩ : FactTensor M)) :=
  ⟨fun f => by
    have := Fintype.card_le_of_surjective f.α f.surjective
    simp [FactTensor.single] at this⟩

/-- The point `{()}` of `Ran(pt)`. -/
def ptPoint : RanSpace Unit := ⟨{()}, Set.finite_singleton _, Set.singleton_nonempty _⟩

/-- `Ran(pt)` is not independent of itself. -/
theorem not_independent_top :
    ¬ Independent ((⊤ : Opens (RanSpace Unit)) : Set (RanSpace Unit)) (⊤ : Opens (RanSpace Unit)) :=
  fun h => Set.disjoint_left.1 h (Set.mem_iUnion₂.2 ⟨ptPoint, by simp, rfl⟩)
    (Set.mem_iUnion₂.2 ⟨ptPoint, by simp, rfl⟩)

/-- `∅ ⊆ Ran(M)` is independent of everything. -/
theorem independent_bot_left {M : Type u} [TopologicalSpace M] (V : Set (RanSpace M)) :
    Independent ((⊥ : Opens (RanSpace M)) : Set (RanSpace M)) V :=
  Set.disjoint_left.2 fun x hx => by simp [support] at hx

/-- Everything is independent of `∅ ⊆ Ran(M)`. -/
theorem independent_bot_right {M : Type u} [TopologicalSpace M] (V : Set (RanSpace M)) :
    Independent V ((⊥ : Opens (RanSpace M)) : Set (RanSpace M)) :=
  Set.disjoint_right.2 fun x hx => by simp [support] at hx

/-- Non-instance: `(Ran(pt), Ran(pt)) → (Ran(pt))` over the active `α` is not a morphism, as
`Ran(pt)` is not independent of itself. -/
theorem no_active_pair_top :
    ¬ ∃ f : (⟨2, ![⊤, ⊤]⟩ : FactTensor Unit) ⟶ FactTensor.single ⊤,
      f.α (some 0) = some 0 ∧ f.α (some 1) = some 0 :=
  fun ⟨f, h0, h1⟩ => not_independent_top (f.independent 0 0 1 (by decide) h0 h1)

/-- The support clause follows from the `⋆`-containment when the open sets of the source
are nonempty. -/
theorem support_subset_of_nonempty {M : Type u} [TopologicalSpace M] {X Y : FactTensor M}
    (hX : ∀ j, (X.U j : Set (RanSpace M)).Nonempty) (α : Option (Fin X.n) → Option (Fin Y.n))
    (hstar : ∀ i, iStarProd (fun j : {j // α (some j) = some i} => (X.U j : Set (RanSpace M))) ⊆
      Y.U i) (i : Fin Y.n) (j : Fin X.n) (hj : α (some j) = some i) :
    support (X.U j : Set (RanSpace M)) ⊆ support (Y.U i) := by
  classical
  intro x hx
  obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.1 hx
  let T : {k // α (some k) = some i} → RanSpace M := fun k =>
    if k.1 = j then S else (hX k.1).some
  have hT : ∀ k, T k ∈ (X.U k.1 : Set (RanSpace M)) := fun k => by
    by_cases h : k.1 = j
    · simp only [T, if_pos h]; rw [h]; exact hS
    · simp only [T, if_neg h]; exact (hX k.1).some_mem
  let R : RanSpace M := ⟨⋃ k, (T k).1, Set.finite_iUnion fun k => (T k).2.1,
    Set.nonempty_iUnion.2 ⟨⟨j, hj⟩, (T _).2.2⟩⟩
  have hxR : x ∈ R.1 := Set.mem_iUnion.2 ⟨⟨j, hj⟩, by simp only [T, if_pos rfl]; exact hxS⟩
  exact Set.mem_iUnion₂.2 ⟨R, hstar i ⟨T, hT, rfl⟩, hxR⟩

/-- Between sequences of nonempty open sets, the morphisms of `Fact(M)^⊗` over `α` are those of
HA 5.5.4.9: `α` is a surjective map of `Fin_*`, its fibres are pairwise independent and their `⋆`
lies in the target (the support clause is then automatic). -/
theorem exists_hom_iff_of_nonempty {M : Type u} [TopologicalSpace M] {X Y : FactTensor M}
    (hX : ∀ j, (X.U j : Set (RanSpace M)).Nonempty) (α : Option (Fin X.n) → Option (Fin Y.n)) :
    (∃ f : X ⟶ Y, f.α = α) ↔ α none = none ∧ Function.Surjective α ∧
      (∀ i j k, j ≠ k → α (some j) = some i → α (some k) = some i →
        Independent (X.U j : Set (RanSpace M)) (X.U k)) ∧
      ∀ i, iStarProd (fun j : {j // α (some j) = some i} => (X.U j : Set (RanSpace M))) ⊆ Y.U i :=
  ⟨fun ⟨f, hf⟩ => hf ▸ ⟨f.map_none, f.surjective, f.independent, f.starProd_subset⟩,
   fun ⟨h₀, hα, hind, hstar⟩ =>
    ⟨⟨α, h₀, hα, hind, hstar, support_subset_of_nonempty hX α hstar⟩, rfl⟩⟩

/-- Non-instance: the first factor `(∅, Ran(pt), Ran(pt)) → (∅, Ran(pt))` (`1, 2 ↦ 1`, `3 ↦ 2`) of
the source's non-composable pair is not a morphism: `Ran(pt)` lies in the fibre over `∅`, and
`Supp Ran(pt) = pt ⊄ ∅`. So the composite that HA 5.5.4.9 lacks does not arise. -/
theorem not_hom_compDefect_first :
    ¬ ∃ f : (⟨3, ![⊥, ⊤, ⊤]⟩ : FactTensor Unit) ⟶ ⟨2, ![⊥, ⊤]⟩,
      f.α (some 0) = some 0 ∧ f.α (some 1) = some 0 ∧ f.α (some 2) = some 1 := by
  rintro ⟨f, -, h1, -⟩
  have := f.support_subset 0 1 h1 (Set.mem_iUnion₂.2 ⟨ptPoint, trivial, rfl⟩)
  simp [support] at this

/-- `Ran(U)` is the set of finite subsets of `U`. -/
theorem mem_ranOpen {M : Type u} [TopologicalSpace M] (U : Opens M) (S : RanSpace M) :
    S ∈ ranOpen U ↔ S.1 ⊆ U :=
  ⟨fun h x hx => by obtain ⟨_, h'⟩ := Set.mem_iUnion.1 (h.1 hx); exact h',
   fun h => ⟨fun x hx => Set.mem_iUnion.2 ⟨0, h hx⟩,
     fun _ => let ⟨x, hx⟩ := S.2.2; ⟨x, hx, h hx⟩⟩⟩

/-- `Ψ(M) = Ran(M)`. -/
theorem ranOpen_top {M : Type u} [TopologicalSpace M] : ranOpen (⊤ : Opens M) = ⊤ :=
  SetLike.ext fun S => by simp [mem_ranOpen]

/-- `Supp Ran(U) = U`. -/
theorem support_ranOpen {M : Type u} [TopologicalSpace M] (U : Opens M) :
    support (ranOpen U : Set (RanSpace M)) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.1 hx
    exact (mem_ranOpen U S).1 hS hxS
  · intro hx
    exact Set.mem_iUnion₂.2 ⟨⟨{x}, Set.finite_singleton x, Set.singleton_nonempty x⟩,
      (mem_ranOpen U _).2 (Set.singleton_subset_iff.2 hx), rfl⟩

/-- `Ran(U)` and `Ran(V)` are independent iff `U` and `V` are disjoint. -/
theorem independent_ranOpen_iff {M : Type u} [TopologicalSpace M] (U V : Opens M) :
    Independent (ranOpen U : Set (RanSpace M)) (ranOpen V) ↔ Disjoint (U : Set M) V := by
  simp only [Independent, support_ranOpen]

/-- `Ψ` preserves identities: the identity data of `(U_1, …, U_n)` in `U(M)^⊗_nu` goes to
`𝟙 (Ran(U_1), …, Ran(U_n))`. -/
theorem psiHom_id {M : Type u} [TopologicalSpace M] {n : ℕ} (U : Fin n → Opens M) :
    psiHom U U id rfl Function.surjective_id
      (fun _ _ _ hjk hj hk => (hjk (Option.some_injective _ (hj.trans hk.symm))).elim)
      (fun _ _ h => by obtain rfl := Option.some_injective _ h; exact subset_rfl) =
      𝟙 (psiObj U) :=
  rfl

/-- Same-fibre disjointness of the composite of two morphisms of `U(M)^⊗_nu`. -/
theorem nuComp_disjoint {M : Type u} [TopologicalSpace M] {l m n : ℕ} {U : Fin l → Opens M}
    {V : Fin m → Opens M} {α : Option (Fin l) → Option (Fin m)}
    {β : Option (Fin m) → Option (Fin n)} (hβ0 : β none = none)
    (hdα : ∀ i j k, j ≠ k → α (some j) = some i → α (some k) = some i →
      Disjoint (U j : Set M) (U k))
    (hdβ : ∀ i j k, j ≠ k → β (some j) = some i → β (some k) = some i →
      Disjoint (V j : Set M) (V k))
    (hleα : ∀ i j, α (some j) = some i → (U j : Set M) ⊆ V i) (i : Fin n) (j k : Fin l)
    (hjk : j ≠ k) (hj : (β ∘ α) (some j) = some i) (hk : (β ∘ α) (some k) = some i) :
    Disjoint (U j : Set M) (U k) := by
  simp only [Function.comp_apply] at hj hk
  cases ha : α (some j) with
  | none => rw [ha, hβ0] at hj; cases hj
  | some a =>
    cases hb : α (some k) with
    | none => rw [hb, hβ0] at hk; cases hk
    | some b =>
      rw [ha] at hj
      rw [hb] at hk
      by_cases hab : a = b
      · subst hab
        exact hdα a j k hjk ha hb
      · exact Disjoint.mono (hleα a j ha) (hleα b k hb) (hdβ i a b hab hj hk)

/-- Containment for the composite of two morphisms of `U(M)^⊗_nu`. -/
theorem nuComp_subset {M : Type u} [TopologicalSpace M] {l m n : ℕ} {U : Fin l → Opens M}
    {V : Fin m → Opens M} {W : Fin n → Opens M} {α : Option (Fin l) → Option (Fin m)}
    {β : Option (Fin m) → Option (Fin n)} (hβ0 : β none = none)
    (hleα : ∀ i j, α (some j) = some i → (U j : Set M) ⊆ V i)
    (hleβ : ∀ i j, β (some j) = some i → (V j : Set M) ⊆ W i) (i : Fin n) (j : Fin l)
    (hj : (β ∘ α) (some j) = some i) : (U j : Set M) ⊆ W i := by
  simp only [Function.comp_apply] at hj
  cases ha : α (some j) with
  | none => rw [ha, hβ0] at hj; cases hj
  | some a =>
    rw [ha] at hj
    exact (hleα a j ha).trans (hleβ i a hj)

/-- `Ψ` preserves composition: the composite `β ∘ α` of two morphisms of `U(M)^⊗_nu` goes to
`psiHom α ≫ psiHom β`. -/
theorem psiHom_comp {M : Type u} [TopologicalSpace M] {l m n : ℕ} (U : Fin l → Opens M)
    (V : Fin m → Opens M) (W : Fin n → Opens M) (α : Option (Fin l) → Option (Fin m))
    (β : Option (Fin m) → Option (Fin n)) (hα0 : α none = none) (hβ0 : β none = none)
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hdα : ∀ i j k, j ≠ k → α (some j) = some i → α (some k) = some i →
      Disjoint (U j : Set M) (U k))
    (hdβ : ∀ i j k, j ≠ k → β (some j) = some i → β (some k) = some i →
      Disjoint (V j : Set M) (V k))
    (hleα : ∀ i j, α (some j) = some i → (U j : Set M) ⊆ V i)
    (hleβ : ∀ i j, β (some j) = some i → (V j : Set M) ⊆ W i) :
    psiHom U W (β ∘ α) (by rw [Function.comp_apply, hα0, hβ0]) (hβ.comp hα)
        (nuComp_disjoint hβ0 hdα hdβ hleα) (nuComp_subset hβ0 hleα hleβ) =
      psiHom U V α hα0 hα hdα hleα ≫ psiHom V W β hβ0 hβ hdβ hleβ :=
  rfl

/-- Degenerate: a factorizable cosheaf sends `∅` to an initial object. -/
theorem factorizable_isInitial_bot {M : Type u} [TopologicalSpace M] {C : Type*}
    [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C] (F : FactorizableCosheaf M C) :
    Nonempty (IsInitial (F.toFunctor.obj ⊥)) :=
  isCosheaf_isInitial_bot F.isConstructibleCosheaf.fst

/-- Degenerate: `∅` is independent of itself and `∅ ⋆ ∅ = ∅`, so `F(∅) ⊗ F(∅) ≅ F(∅)`. -/
theorem factorizable_tensor_bot {M : Type u} [TopologicalSpace M] {C : Type*}
    [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C] (F : FactorizableCosheaf M C) :
    Nonempty (F.toFunctor.obj ⊥ ⊗ F.toFunctor.obj ⊥ ≅ F.toFunctor.obj ⊥) := by
  have e : starProd ((⊥ : Opens (RanSpace M)) : Set (RanSpace M)) (⊥ : Opens (RanSpace M)) = ∅ := by
    simp [starProd]
  have ho : IsOpen (starProd ((⊥ : Opens (RanSpace M)) : Set (RanSpace M))
      (⊥ : Opens (RanSpace M))) := by
    rw [e]; exact isOpen_empty
  have := F.isIso_mul ⊥ ⊥ (independent_bot_left _) ho
  exact ⟨asIso (F.mul ⊥ ⊥ ⟨_, ho⟩ (independent_bot_left _) subset_rfl) ≪≫
    eqToIso (congrArg F.toFunctor.obj (Opens.ext (by simpa using e)))⟩

/-- `Ran(U) ⋆ Ran(V) = Ran({U, V})`, the finite sets inside `U ∪ V` meeting both. -/
theorem starProd_ranOpen {M : Type u} [TopologicalSpace M] (U V : Opens M) :
    starProd (ranOpen U : Set (RanSpace M)) (ranOpen V) =
      basicSet ![(U : Set M), (V : Set M)] := by
  ext R
  constructor
  · rintro ⟨S, hS, T, hT, rfl⟩
    rw [SetLike.mem_coe, mem_ranOpen] at hS hT
    refine ⟨fun x hx => ?_, fun i => ?_⟩
    · rcases hx with hx | hx
      · exact Set.mem_iUnion.2 ⟨0, hS hx⟩
      · exact Set.mem_iUnion.2 ⟨1, hT hx⟩
    · fin_cases i
      · obtain ⟨x, hx⟩ := S.2.2
        exact ⟨x, Or.inl hx, hS hx⟩
      · obtain ⟨x, hx⟩ := T.2.2
        exact ⟨x, Or.inr hx, hT hx⟩
  · rintro ⟨hR, hne⟩
    have hR' : R.1 ⊆ (U : Set M) ∪ V := fun x hx => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hR hx)
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    refine ⟨⟨R.1 ∩ U, R.2.1.inter_of_left _, hne 0⟩, (mem_ranOpen U _).2 Set.inter_subset_right,
      ⟨R.1 ∩ V, R.2.1.inter_of_left _, hne 1⟩, (mem_ranOpen V _).2 Set.inter_subset_right,
      Subtype.ext ?_⟩
    change R.1 ∩ U ∪ R.1 ∩ V = R.1
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 hR']

/-- `Ran(U) ⋆ Ran(V)` is open for disjoint open `U, V ⊆ M`. -/
theorem isOpen_starProd_ranOpen {M : Type u} [TopologicalSpace M] (U V : Opens M)
    (h : Disjoint (U : Set M) V) :
    IsOpen (starProd (ranOpen U : Set (RanSpace M)) (ranOpen V)) := by
  rw [starProd_ranOpen]
  refine isOpen_generateFrom_of_mem ⟨1, _, fun i => ?_, fun i j hij => ?_, rfl⟩
  · fin_cases i
    · exact U.2
    · exact V.2
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim

/-- Factorization on disjoint open sets of `M`: `F(Ran U) ⊗ F(Ran V) ≅ F(Ran U ⋆ Ran V)` through
the structure map, for disjoint open `U, V ⊆ M`. -/
theorem factorizable_ranOpen {M : Type u} [TopologicalSpace M] {C : Type*}
    [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C] (F : FactorizableCosheaf M C)
    (U V : Opens M) (h : Disjoint (U : Set M) V) :
    ∃ e : F.toFunctor.obj (ranOpen U) ⊗ F.toFunctor.obj (ranOpen V) ≅
      F.toFunctor.obj ⟨_, isOpen_starProd_ranOpen U V h⟩,
      e.hom = F.mul _ _ _ ((independent_ranOpen_iff U V).2 h) subset_rfl :=
  have := F.isIso_mul _ _ ((independent_ranOpen_iff U V).2 h) (isOpen_starProd_ranOpen U V h)
  ⟨asIso _, rfl⟩

/-- The étalé cosheaf `U ↦ {(S, b) : Ran(S⁰) × Bool // S ∈ U}` of the trivial double
cover of `Ran(S⁰)`. -/
def etaleBool : Opens (RanSpace Bool) ⥤ Type where
  obj U := {p : RanSpace Bool × Bool // p.1 ∈ U}
  map i := ↾fun p => ⟨p.1, i.le p.2⟩

/-- Over an open set with exactly one point `S₀`, `etaleBool` has two elements. -/
theorem card_etaleBool {U : Opens (RanSpace Bool)} (S₀ : RanSpace Bool)
    (hU : ∀ S, S ∈ U ↔ S = S₀) : Nat.card (etaleBool.obj U) = 2 := by
  change Nat.card {p : RanSpace Bool × Bool // p.1 ∈ U} = 2
  rw [← Nat.card_congr (Equiv.ofBijective (fun b : Bool => (⟨(S₀, b), (hU S₀).2 rfl⟩ :
    etaleBool.obj U)) ⟨fun a b h => congrArg (fun p : etaleBool.obj U => p.1.2) h, fun p =>
      ⟨p.1.2, Subtype.ext (Prod.ext ((hU _).1 p.2).symm rfl)⟩⟩)]
  simp

/-- The open sets `{t}` and `{f}` of `S⁰ = Bool`. -/
def boolPt (b : Bool) : Opens Bool := ⟨{b}, isOpen_discrete _⟩

/-- `Ran({b})` is the one point `{b}`. -/
theorem mem_ranOpen_boolPt (b : Bool) (S : RanSpace Bool) :
    S ∈ ranOpen (boolPt b) ↔ S = ⟨{b}, Set.finite_singleton b, Set.singleton_nonempty b⟩ := by
  rw [mem_ranOpen]
  exact ⟨fun h => Subtype.ext ((Set.Nonempty.subset_singleton_iff S.2.2).1 h),
    fun h => by rw [h]; exact subset_rfl⟩

/-- Non-instance (non-degenerate): on `Ran(S⁰)` the étalé cosheaf
`U ↦ {(S, b) : Ran(S⁰) × Bool // S ∈ U}` underlies no factorizable cosheaf of sets:
`F(Ran{t}) ⊗ F(Ran{f})` has 4 elements and `F(Ran{t} ⋆ Ran{f}) = F({{t, f}})` has 2. -/
theorem not_exists_factorizableCosheaf_etaleBool :
    ¬ ∃ F : FactorizableCosheaf Bool Type, F.toFunctor = etaleBool := by
  rintro ⟨F, hF⟩
  have hd : Disjoint ((boolPt true : Opens Bool) : Set Bool) (boolPt false) := by
    simp [boolPt]
  have hi := (independent_ranOpen_iff _ _).2 hd
  have := F.isIso_mul _ _ hi (isOpen_starProd_ranOpen _ _ hd)
  have key := Nat.card_congr
    (asIso (F.mul _ _ ⟨_, isOpen_starProd_ranOpen _ _ hd⟩ hi subset_rfl)).toEquiv
  rw [hF] at key
  change Nat.card (etaleBool.obj _ × etaleBool.obj _) = Nat.card (etaleBool.obj _) at key
  rw [Nat.card_prod, card_etaleBool _ (mem_ranOpen_boolPt true),
    card_etaleBool _ (mem_ranOpen_boolPt false),
    card_etaleBool ⟨Set.univ, Set.finite_univ, Set.univ_nonempty⟩ fun S => ?_] at key
  · exact absurd key (by norm_num)
  change S ∈ starProd _ _ ↔ _
  rw [starProd_ranOpen]
  constructor
  · rintro ⟨-, hne⟩
    refine Subtype.ext (Set.eq_univ_of_forall fun b => ?_)
    cases b
    · obtain ⟨x, hx, rfl⟩ := hne 1; exact hx
    · obtain ⟨x, hx, rfl⟩ := hne 0; exact hx
  · rintro rfl
    refine ⟨fun x _ => ?_, fun i => ?_⟩
    · cases x
      · exact Set.mem_iUnion.2 ⟨1, rfl⟩
      · exact Set.mem_iUnion.2 ⟨0, rfl⟩
    · fin_cases i
      · exact ⟨true, trivial, rfl⟩
      · exact ⟨false, trivial, rfl⟩

end RanSpaceCosheafSanity
