import Canon.CategoryTheory.Dagger.Basic
import Canon.HigherCat.SegalHorizontalComposition
import Canon.Lemmas.HigherCat.HoCatDiscrete
import Canon.Lemmas.HigherCat.MonoidNerveFibre
import Canon.Lemmas.HigherCat.ZeroLineComplete

/-!
# The 2-category of the line and the zero space

The vector spaces of dimension at most one over the field with two elements, under the tensor
product, are the 1-morphisms of a 2-category with one object whose 2-morphisms are the linear
maps. This file reads them off its double nerve: an arrow is the line or the zero space, arrows
compose by the tensor product, and the category of arrows is the category of these spaces, in
which transposition of maps is a dagger.

## Main definitions

* `ComplementaryLemmas.ZeroLine.space`: the double nerve, a 2-uple simplicial space.
* `ComplementaryLemmas.ZeroLine.isLine`: whether an arrow is the line.
* `ComplementaryLemmas.ZeroLine.dagger`: transposition of 2-morphisms.

## Main statements

* `ComplementaryLemmas.ZeroLine.isLine_horizontalComp`, `isLine_unitArrow`, `nonempty_iso_iff`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

/-- A dagger is restricted along a full and faithful functor. -/
@[instance_reducible]
noncomputable def daggerOfFunctor {C D : Type*} [Category C] [Category D] [DaggerCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] : DaggerCategory C where
  dagger u := F.preimage (F.map u)†
  dagger_id _ := F.map_injective (by simp)
  dagger_comp _ _ := F.map_injective (by simp)
  dagger_dagger _ := F.map_injective (by simp)

namespace ZeroLine

/-! ### The double nerve -/

/-- The double nerve of the line and the zero space as a bisimplicial set. -/
def nerveSet : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj k := MonoidChain (ZeroLineChain (k.unop 1).len) (k.unop 0).len
  map f := ↾fun c => MonoidChain.reindex (f.unop 0).toOrderHom
    (MonoidChain.mapHom (ZeroLineChain.reindex (f.unop 1).toOrderHom)
      (ZeroLineChain.reindex_monotone _) _ c)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 2-category with one object whose 1-morphisms are the spaces of dimension at most one over
the field with two elements. -/
abbrev space : NUpleSimplicialSpace.{0} (0 + 2) :=
  nerveSet ⋙ discrete

/-- The first direction of the double nerve at the level `l` of the second. -/
def column (l : ℕ) : SSet.{0} where
  obj k := MonoidChain (ZeroLineChain l) k.unop.len
  map θ := ↾(MonoidChain.reindex θ.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A chain in a monoid is the tuple of its steps. -/
instance column.isStrictSegal (l : ℕ) : (column l).IsStrictSegal where
  segal n := by
    refine ⟨fun c c' h => MonoidChain.ext_of_steps fun j => ?_, fun p => ?_⟩
    · exact congrArg (fun t => (show MonoidChain (ZeroLineChain l) 1 from t.arrow j).1 0 1) h
    · let s : Fin n → ZeroLineChain l := fun j =>
        (show MonoidChain (ZeroLineChain l) 1 from p.arrow j).1 0 1
      refine ⟨(MonoidChain.ofList (List.ofFn s) n : MonoidChain (ZeroLineChain l) n),
        SSet.Path.ext (funext fun a => ?_) (funext fun j => ?_)⟩
      · exact MonoidChain.ext_of_steps (n := 0) fun i => i.elim0
      · exact MonoidChain.ext_one (MonoidChain.ofList_ofFn_apply_succ s j)

/-- The double nerve has one point in every level whose first entry is `0`. -/
theorem subsingleton_nerveSet (k : Fin 2 → SimplexCategory) (h : (k 0).len = 0) :
    Subsingleton (nerveSet.obj (op k)) :=
  ⟨MonoidChain.eq_of_eq_zero h⟩

/-- The double nerve of the line and the zero space is a 2-fold Segal space. -/
theorem isNFoldSegal_space : IsNFoldSegal space := by
  refine (isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩
  · fin_cases i
    · exact column.isStrictSegal (k 1).len
    · exact zeroLineRow.isStrictSegal (k 0).len
  · fin_cases i
    · have hs := subsingleton_nerveSet ((freezeFunctor (0 : Fin 2) k).obj (zeroIndex 2)) rfl
      have ht := subsingleton_nerveSet ((freezeFunctor (0 : Fin 2) k).obj l) rfl
      exact ⟨fun a b _ => hs.elim a b, fun b => ⟨MonoidChain.unit _ _, ht.elim _ b⟩⟩
    · exact (Function.bijective_id :
        Function.Bijective (id : MonoidChain (ZeroLineChain 0) (k 0).len → _))

/-! ### The category of the two spaces -/

/-- A space of dimension at most one over the field with two elements: the line or the zero
space. -/
structure Space where
  /-- Whether the space is the line. -/
  isLine : Bool

/-- A linear map between two of the spaces is given by whether it is not zero, which needs both
to be the line. -/
instance : Category Space where
  Hom V W := {b : Bool // b = true → V.isLine = true ∧ W.isLine = true}
  id V := ⟨V.isLine, fun h => ⟨h, h⟩⟩
  comp f g := ⟨f.1 && g.1, fun h => ⟨(f.2 (Bool.and_eq_true_iff.1 h).1).1,
    (g.2 (Bool.and_eq_true_iff.1 h).2).2⟩⟩
  id_comp := by
    rintro ⟨V⟩ ⟨W⟩ ⟨f, hf⟩
    apply Subtype.ext
    revert hf
    cases V <;> cases W <;> cases f <;> simp
  comp_id := by
    rintro ⟨V⟩ ⟨W⟩ ⟨f, hf⟩
    apply Subtype.ext
    revert hf
    cases V <;> cases W <;> cases f <;> simp
  assoc f g h := Subtype.ext (Bool.and_assoc _ _ _)

/-- The transpose of a linear map between two of the spaces. -/
instance : DaggerCategory Space where
  dagger f := ⟨f.1, fun h => (f.2 h).symm⟩
  dagger_id _ := rfl
  dagger_comp _ _ := Subtype.ext (Bool.and_comm _ _)
  dagger_dagger _ := rfl

/-- An invertible map is not zero exactly when its ends are the line. -/
theorem val_eq_of_isIso {V W : Space} (u : V ⟶ W) [IsIso u] :
    u.1 = V.isLine ∧ u.1 = W.isLine := by
  have h₁ : (u.1 && (inv u).1) = V.isLine := congrArg Subtype.val (IsIso.hom_inv_id u)
  have h₂ : ((inv u).1 && u.1) = W.isLine := congrArg Subtype.val (IsIso.inv_hom_id u)
  have h₃ := u.2
  revert h₁ h₂ h₃
  cases u.1
  · exact fun h₁ h₂ _ => ⟨h₁, (Bool.and_false _).symm.trans h₂⟩
  · exact fun _ _ h => ⟨(h rfl).1.symm, (h rfl).2.symm⟩

/-- The map given by an edge of the nerve of the category of the two spaces. -/
def edgeHom (x y : (zeroLineRow 1) _⦋0⦌) (e : (zeroLineRow 1).Edge x y) :
    (⟨((show MonoidChain (ZeroLineChain 0) 1 from x).1 0 1).val 0 0⟩ : Space) ⟶
      ⟨((show MonoidChain (ZeroLineChain 0) 1 from y).1 0 1).val 0 0⟩ :=
  ⟨((show MonoidChain (ZeroLineChain 1) 1 from e.edge).1 0 1).val 0 1, fun h => by
    have hs : ((show MonoidChain (ZeroLineChain 1) 1 from e.edge).1 0 1).val 0 0 =
        ((show MonoidChain (ZeroLineChain 0) 1 from x).1 0 1).val 0 0 :=
      congrArg (fun v => ((show MonoidChain (ZeroLineChain 0) 1 from v).1 0 1).val 0 0) e.src_eq
    have ht : ((show MonoidChain (ZeroLineChain 1) 1 from e.edge).1 0 1).val 1 1 =
        ((show MonoidChain (ZeroLineChain 0) 1 from y).1 0 1).val 0 0 :=
      congrArg (fun v => ((show MonoidChain (ZeroLineChain 0) 1 from v).1 0 1).val 0 0) e.tgt_eq
    exact ⟨hs.symm.trans (ZeroLineChain.val_self_of_val _ le_rfl (by decide) h),
      ht.symm.trans (ZeroLineChain.val_self_of_val _ (by decide) le_rfl h)⟩⟩

/-- The maps of the two short edges of a triangle compose to the map of the long edge. -/
theorem edgeHom_comp (x y z : (zeroLineRow 1) _⦋0⦌) (e₀₁ : (zeroLineRow 1).Edge x y)
    (e₁₂ : (zeroLineRow 1).Edge y z) (e₀₂ : (zeroLineRow 1).Edge x z)
    (c : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    edgeHom x y e₀₁ ≫ edgeHom y z e₁₂ = edgeHom x z e₀₂ := by
  have h (i : Fin 3) {e : (zeroLineRow 1) _⦋1⦌} (he : (zeroLineRow 1).δ i c.simplex = e) :
      ((show MonoidChain (ZeroLineChain 1) 1 from e).1 0 1).val 0 1 =
        ((show MonoidChain (ZeroLineChain 2) 1 from c.simplex).1 0 1).val (i.succAbove 0)
          (i.succAbove 1) :=
    congrArg (fun v => ((show MonoidChain (ZeroLineChain 1) 1 from v).1 0 1).val 0 1) he.symm
  exact Subtype.ext ((congrArg₂ and (h 2 c.d₂) (h 0 c.d₀)).trans
    (((show MonoidChain (ZeroLineChain 2) 1 from c.simplex).1 0 1).and_val 0 1 2 (by decide)
      (by decide) |>.trans (h 1 c.d₁).symm))

/-- An edge is determined by its map, and every map between two spaces is given by an edge. -/
theorem bijective_edgeHom (x y : (zeroLineRow 1) _⦋0⦌) : Function.Bijective (edgeHom x y) := by
  constructor
  · intro e e' h
    apply SSet.Edge.ext
    refine MonoidChain.ext_one (m := (show MonoidChain (ZeroLineChain 1) 1 from e.edge))
      (m' := (show MonoidChain (ZeroLineChain 1) 1 from e'.edge))
      (ZeroLineChain.ext_steps (fun i => ?_) fun i => ?_)
    · fin_cases i
      · exact congrArg (fun v => ((show MonoidChain (ZeroLineChain 0) 1 from v).1 0 1).val 0 0)
          (e.src_eq.trans e'.src_eq.symm)
      · exact congrArg (fun v => ((show MonoidChain (ZeroLineChain 0) 1 from v).1 0 1).val 0 0)
          (e.tgt_eq.trans e'.tgt_eq.symm)
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact congrArg Subtype.val h
  · rintro ⟨b, hb⟩
    let c : ZeroLineChain 1 := ZeroLineChain.ofSteps
      ![((show MonoidChain (ZeroLineChain 0) 1 from x).1 0 1).val 0 0,
        ((show MonoidChain (ZeroLineChain 0) 1 from y).1 0 1).val 0 0] (fun _ => b)
      fun i h => by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact (hb h).2
    let m : MonoidChain (ZeroLineChain 1) 1 := MonoidChain.ofList [c] 1
    have hm : m.1 0 1 = c := MonoidChain.ofList_one_entry c
    refine ⟨SSet.Edge.mk (show (zeroLineRow 1) _⦋1⦌ from m) ?_ ?_, Subtype.ext ?_⟩
    · refine MonoidChain.ext_one (m := (show MonoidChain (ZeroLineChain 0) 1 from
        (zeroLineRow 1).δ 1 (show (zeroLineRow 1) _⦋1⦌ from m)))
        (m' := (show MonoidChain (ZeroLineChain 0) 1 from x))
        (ZeroLineChain.ext_steps (fun i => ?_) fun i => i.elim0)
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact (congrArg (fun d : ZeroLineChain 1 => d.val 0 0) hm).trans
        (ZeroLineChain.ofSteps_self _ _ _ 0)
    · refine MonoidChain.ext_one (m := (show MonoidChain (ZeroLineChain 0) 1 from
        (zeroLineRow 1).δ 0 (show (zeroLineRow 1) _⦋1⦌ from m)))
        (m' := (show MonoidChain (ZeroLineChain 0) 1 from y))
        (ZeroLineChain.ext_steps (fun i => ?_) fun i => i.elim0)
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact (congrArg (fun d : ZeroLineChain 1 => d.val 1 1) hm).trans
        (ZeroLineChain.ofSteps_self _ _ _ 1)
    · refine (congrArg (fun d : ZeroLineChain 1 => d.val 0 1) hm).trans
        (ZeroLineChain.ofSteps_step _ _ (fun i h => ?_) _ 0)
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact (hb h).1

/-- The functor from the homotopy category of the nerve of the category of the two spaces. -/
noncomputable def ofNerve : hoCat (discreteSpace.obj (zeroLineRow 1)) ⥤ Space :=
  discreteSpace.hoCatLift (zeroLineRow 1) _ edgeHom (fun _ => rfl) edgeHom_comp

/-- The functor sends the class of an edge to its map. -/
theorem ofNerve_map_homMk {x y : (zeroLineRow 1) _⦋0⦌}
    (p : ((discreteSpace.obj (zeroLineRow 1)).homSpace x y).Obj) :
    ofNerve.map (hoCat.homMk p) = edgeHom x y (discreteSpace.homObjEquiv (zeroLineRow 1) x y p) :=
  discreteSpace.hoCatLift_map_homMk (zeroLineRow 1) _ edgeHom (fun _ => rfl) edgeHom_comp p

/-- Every map between two spaces is given by an edge. -/
instance : ofNerve.Full where
  map_surjective {f g} h := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 f
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 g
    obtain ⟨e, he⟩ := (bijective_edgeHom x y).2 h
    exact ⟨hoCat.homMk ((discreteSpace.homObjEquiv (zeroLineRow 1) x y).symm e),
      (ofNerve_map_homMk _).trans
        ((congrArg (edgeHom x y) (Equiv.apply_symm_apply _ e)).trans he)⟩

/-- An edge is determined by its map. -/
instance : ofNerve.Faithful where
  map_injective {f g a b} h := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 f
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 g
    have hS : IsSegalSpace (discreteSpace.obj (zeroLineRow 1)).zeroSlice :=
      isSegalSpace_zeroSlice_of_isNFoldSegal (isNFoldSegal_ofSimplicial_zeroLineRow 1)
    obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hS a
    obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq hS b
    exact congrArg hoCat.homMk ((discreteSpace.homObjEquiv (zeroLineRow 1) x y).injective
      ((bijective_edgeHom x y).1
        ((ofNerve_map_homMk p).symm.trans (h.trans (ofNerve_map_homMk q)))))

/-- The functor from the category of components of the level of arrows to the category of the
two spaces. -/
noncomputable def ofLevel : ComponentCat (space.curry _⦋1⦌) ⥤ Space :=
  inducedFunctor _ ⋙ ofNerve

instance : ofLevel.Full := Functor.Full.comp (inducedFunctor _) ofNerve

instance : ofLevel.Faithful := Functor.Faithful.comp (inducedFunctor _) ofNerve

/-! ### The category of arrows -/

/-- The projection of the simplices with given vertices to all simplices is a weak equivalence,
there being one object. -/
theorem isWeakEquivalence_fst {m : ℕ} (a : Fin (m + 1) → space.Obj)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.fst (space.vertices m) (space.vertexPoint a)).app k) := by
  have h₀ : IsWeakEquivalence (toUnit ((space.curry _⦋0⦌).obj k)) :=
    (isWeakEquivalence_toUnit_discrete_iff _).2 ⟨{ default := MonoidChain.unit _ _
                                                   uniq := fun b =>
      (subsingleton_nerveSet ((consFunctor 1).obj (⦋0⦌, k.unop)) rfl).elim b _ }⟩
  have hK : ∀ p : ℕ, IsWeakEquivalence (toUnit ((nestedPower p (space.curry _⦋0⦌)).obj k)) := by
    intro p
    induction p with
    | zero => exact h₀
    | succ p ih =>
      have : SSet.KanComplex (𝟙_ SSet.{0}) := kanComplex_of_isTerminal isTerminalTensorUnit
      have : SSet.KanComplex ((space.curry _⦋0⦌).obj k) :=
        isNFoldSegal_space.kanComplex_nestedPower k 0
      have := isNFoldSegal_space.kanComplex_nestedPower k p
      have e : toUnit ((nestedPower (p + 1) (space.curry _⦋0⦌)).obj k) =
          (toUnit ((space.curry _⦋0⦌).obj k) ⊗ₘ
            toUnit ((nestedPower p (space.curry _⦋0⦌)).obj k)) ≫ (λ_ (𝟙_ SSet.{0})).hom :=
        toUnit_unique _ _
      rw [e]
      exact (isWeakEquivalence_tensorHom_of_kanComplex h₀ ih).comp (isWeakEquivalence_of_isIso _)
  have : SSet.KanComplex ((space.curry _⦋m⦌).obj k) := discrete_kanComplex _
  have := isNFoldSegal_space.kanComplex_nestedPower k m
  exact isWeakEquivalence_hoPullback_fst_of_toUnit (hK m) _ _

/-- The tuple of spaces under a simplex with given vertices. -/
noncomputable def chain {m : ℕ} {a : Fin (m + 1) → space.Obj} (f : FibreCat space a) :
    MonoidChain (ZeroLineChain 0) m :=
  objMap (hoPullbackFunctor.fst (space.vertices m) (space.vertexPoint a)) f

/-- Whether an arrow is the line or the zero space. -/
noncomputable def isLine {a b : space.Obj} (f : ArrowCat space a b) : Bool :=
  ((chain f).1 0 1).val 0 0

/-- The functor from the category of arrows to the category of the two spaces. -/
noncomputable def toSpace (a b : space.Obj) : ArrowCat space a b ⥤ Space :=
  componentMap (hoPullbackFunctor.fst (space.vertices 1) (space.vertexPoint ![a, b])) ⋙ ofLevel

/-- The category of arrows is a full subcategory of the category of the two spaces. -/
theorem full_and_faithful_toSpace (a b : space.Obj) :
    (toSpace a b).Full ∧ (toSpace a b).Faithful := by
  have := isEquivalence_componentMap (isNFoldSegal_space.vertexFibre ![a, b])
    (isNFoldSegal_space.curry_obj ⦋1⦌) _ (isWeakEquivalence_fst ![a, b])
  exact ⟨Functor.Full.comp _ ofLevel, Functor.Faithful.comp _ ofLevel⟩

instance (a b : space.Obj) : (toSpace a b).Full := (full_and_faithful_toSpace a b).1

instance (a b : space.Obj) : (toSpace a b).Faithful := (full_and_faithful_toSpace a b).2

/-- Monotone maps of vertices restrict the tuples. -/
theorem chain_faceFunctor {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → space.Obj}
    {b : Fin (l + 1) → space.Obj} (h : ∀ i, b i = a (φ.toOrderHom i)) (f : FibreCat space a) :
    chain ((space.faceFunctor φ h).obj f) = MonoidChain.reindex φ.toOrderHom (chain f) := by
  have e : (space.vertexFibreMap φ h).app (op (zeroIndex 1)) ≫
      hoPullback.fst ((space.vertices l).app _) ((space.vertexPoint b).app _) =
      hoPullback.fst ((space.vertices m).app _) ((space.vertexPoint a).app _) ≫
        (space.curry.map φ.op).app (op (zeroIndex 1)) := by
    dsimp only [vertexFibreMap, hoPullbackFunctor.map]
    exact hoPullback.map_fst _ _ _ _ _
  exact congrArg (fun t => t.app (op ⦋0⦌) f) e

/-- The powers of the level of objects have one point. -/
theorem subsingleton_nestedPower_obj (m : ℕ) :
    Subsingleton (nestedPower m (space.curry _⦋0⦌)).Obj := by
  have h := subsingleton_nerveSet ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) rfl
  induction m with
  | zero => exact h
  | succ m ih => exact ⟨fun x y => Prod.ext (h.elim _ _) (ih.elim _ _)⟩

/-- Every tuple of spaces lies under a simplex with any given vertices. -/
theorem exists_chain_eq {m : ℕ} (a : Fin (m + 1) → space.Obj)
    (c : MonoidChain (ZeroLineChain 0) m) : ∃ f : FibreCat space a, chain f = c := by
  let x : ((space.curry _⦋m⦌).obj (op (zeroIndex 1))) _⦋0⦌ := c
  have w : SSet.yonedaEquiv.symm x ≫ (space.vertices m).app (op (zeroIndex 1)) =
      𝟙 Δ[0] ≫ (space.vertexPoint a).app (op (zeroIndex 1)) :=
    SSet.yonedaEquiv.injective ((subsingleton_nestedPower_obj m).elim _ _)
  exact ⟨SSet.yonedaEquiv (hoPullback.lift w), (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (Equiv.apply_symm_apply _ x))⟩

/-- Both the line and the zero space are arrows. -/
theorem exists_isLine_eq (a b : space.Obj) (x : Bool) : ∃ f : ArrowCat space a b, isLine f = x := by
  let d : ZeroLineChain 0 := ⟨fun _ _ => x, fun _ _ => rfl, fun _ _ _ _ _ => Bool.and_self x⟩
  obtain ⟨f, hf⟩ := exists_chain_eq ![a, b] (MonoidChain.ofList [d] 1)
  exact ⟨f, (congrArg (fun c : MonoidChain (ZeroLineChain 0) 1 => (c.1 0 1).val 0 0) hf).trans
    (congrArg (fun e : ZeroLineChain 0 => e.val 0 0) (MonoidChain.ofList_one_entry d))⟩

/-- The unit arrow is the line. -/
theorem isLine_unitArrow (a : space.Obj) : isLine (unitArrow space a) = true := by
  have h := chain_faceFunctor (SimplexCategory.σ 0) (a := ![a]) (b := ![a, a])
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (vertexSelf space a)
  exact (congrArg (fun c : MonoidChain (ZeroLineChain 0) 1 => (c.1 0 1).val 0 0) h).trans
    (congrArg (fun d : ZeroLineChain 0 => d.val 0 0)
      ((chain (vertexSelf space a)).2.1 _ _ (Subsingleton.elim (α := Fin 1) _ _).le))

/-- Two arrows are isomorphic exactly when they are both the line or both the zero space. -/
theorem nonempty_iso_iff {a b : space.Obj} (f g : ArrowCat space a b) :
    Nonempty (f ≅ g) ↔ isLine f = isLine g := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => ⟨(toSpace a b).preimageIso (eqToIso (congrArg Space.mk h))⟩⟩
  obtain ⟨h₁, h₂⟩ := val_eq_of_isIso ((toSpace a b).map e.hom)
  exact h₁.symm.trans h₂

/-- Arrows compose by the tensor product: a composite is the line exactly when both arrows
are. -/
theorem isLine_horizontalComp (hS : IsNFoldSegal space) {a b c : space.Obj}
    (f : ArrowCat space a b) (g : ArrowCat space b c) :
    isLine ((horizontalComp hS a b c).obj (f, g)) = (isLine f && isLine g) := by
  have := isEquivalence_twoEdges hS a b c
  obtain ⟨t, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := space.twoEdges a b c) (f, g)
  have h (i j : Fin 3) (hij : i ≤ j) :
      isLine ((space.edgeFunctor ![a, b, c] i j hij).obj t) = ((chain t).1 i j).val 0 0 :=
    congrArg (fun d : MonoidChain (ZeroLineChain 0) 1 => (d.1 0 1).val 0 0)
      (chain_faceFunctor _ _ t)
  have h₀ : isLine ((space.longEdge a b c).obj t) =
      (isLine ((space.firstEdge a b c).obj t) && isLine ((space.secondEdge a b c).obj t)) :=
    (h 0 2 (by decide)).trans ((congrArg (fun d : ZeroLineChain 0 => d.val 0 0)
      ((chain t).2.2 0 1 2 (by decide) (by decide))).symm.trans
        (congrArg₂ and (h 0 1 (by decide)) (h 1 2 (by decide))).symm)
  refine ((nonempty_iso_iff _ _).1 ⟨(horizontalComp hS a b c).mapIso e.symm ≪≫
    ((triangleCell hS a b c).app t).symm⟩).trans (h₀.trans (congrArg₂ and ?_ ?_))
  · exact (nonempty_iso_iff _ _).1 ⟨(CategoryTheory.Prod.fst _ _).mapIso e⟩
  · exact (nonempty_iso_iff _ _).1 ⟨(CategoryTheory.Prod.snd _ _).mapIso e⟩

/-- The zero map is a 2-morphism between any two arrows. -/
theorem nonempty_hom {a b : space.Obj} (f g : ArrowCat space a b) : Nonempty (f ⟶ g) :=
  ⟨(toSpace a b).preimage ⟨false, fun h => absurd h (by decide)⟩⟩

/-- Between two arrows there is at most one isomorphism. -/
theorem hom_eq_of_isIso {a b : space.Obj} {f g : ArrowCat space a b} (u v : f ⟶ g) [IsIso u]
    [IsIso v] : u = v :=
  (toSpace a b).map_injective (Subtype.ext ((val_eq_of_isIso ((toSpace a b).map u)).1.trans
    (val_eq_of_isIso ((toSpace a b).map v)).1.symm))

/-- The only map from or to the zero space is the zero map. -/
theorem subsingleton_hom {a b : space.Obj} {f g : ArrowCat space a b}
    (h : isLine f = false ∨ isLine g = false) : Subsingleton (f ⟶ g) := by
  have key (u : f ⟶ g) : ((toSpace a b).map u).1 = false := by
    refine Bool.eq_false_iff.2 fun hu => ?_
    obtain ⟨h₁, h₂⟩ := ((toSpace a b).map u).2 hu
    exact h.elim (fun h => Bool.false_ne_true (h.symm.trans h₁))
      fun h => Bool.false_ne_true (h.symm.trans h₂)
  exact ⟨fun u v => (toSpace a b).map_injective (Subtype.ext ((key u).trans (key v).symm))⟩

/-- Transposition of maps, as a dagger on the category of arrows. -/
@[instance_reducible]
noncomputable def dagger (a b : space.Obj) : DaggerCategory (ArrowCat space a b) :=
  daggerOfFunctor (toSpace a b)

end ZeroLine

end ComplementaryLemmas
