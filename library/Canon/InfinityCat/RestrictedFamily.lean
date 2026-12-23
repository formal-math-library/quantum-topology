import Canon.InfinityCat.CorrespondenceFamily

/-!
# Restriction of families on correspondences to some of the colours

Let `Φ : O ⥤ O'` be a functor of categories of operators that keeps some of the positions, those
in the image of `ι`, with all the positions that go to them.  An operation of `O` whose output is
kept gives one of `O'`, and a map from the spaces over these operations of `O'` to those over `O`
gives a map of families on correspondences over `Φ`: a section on the parts of a chain restricts to
the parts with kept outputs.  For the projection of the category of operators of an algebra with a
module to that of the algebra this forgets the module.

## Main definitions

* `InfinityCat.PositionEmbedding`: the kept positions of a functor of categories of operators.
* `InfinityCat.KeptOperation ι`: the operations with kept output.
* `InfinityCat.correspondenceFamily.keep`: the map of families.
* `InfinityCat.correspondenceFamily.keep_proj`: it lies over `Φ`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}}

/-- For a functor of categories of operators, the positions of its value as some of the positions,
in their order, such that a position goes to a kept one exactly when it is kept and goes there
under the value of the map.  This is the shape
of restriction to some of the colours of an operad to which no other colour maps. -/
structure PositionEmbedding (Φ : O ⥤ O') (π : O ⥤ FinPtd.{w}) (π' : O' ⥤ FinPtd.{w}) : Type w where
  /-- The kept positions. -/
  toFun : ∀ X : O, Fin (π'.obj (Φ.obj X)).card → Fin (π.obj X).card
  strictMono : ∀ X, StrictMono (toFun X)
  map_eq_some : ∀ {X Y : O} (f : X ⟶ Y) (p : Fin (π.obj X).card)
    (b : Fin (π'.obj (Φ.obj Y)).card), positionMap π f p = some (toFun Y b) ↔
      ∃ a, toFun X a = p ∧ positionMap π' (Φ.map f) a = some b

variable {Φ : O ⥤ O'}

/-- An operation of `O` with kept output.  The
output is given by its position among the kept ones. -/
structure KeptOperation (ι : PositionEmbedding Φ π π') : Type w where
  /-- The tuple of inputs. -/
  src : O
  /-- The tuple containing the output. -/
  tgt : O
  /-- The morphism. -/
  hom : src ⟶ tgt
  /-- The output among the kept positions. -/
  root : Fin (π'.obj (Φ.obj tgt)).card

namespace KeptOperation

variable {ι : PositionEmbedding Φ π π'}

/-- The operation of `O`. -/
abbrev whole (ρ : KeptOperation ι) : Operation π :=
  ⟨ρ.src, ρ.tgt, ρ.hom, ι.toFun _ ρ.root⟩

instance category : Category.{0} (KeptOperation ι) where
  Hom ρ ρ' := ρ.whole ⟶ ρ'.whole
  id ρ := 𝟙 ρ.whole
  comp f g := CategoryStruct.comp (obj := Operation π) f g
  id_comp f := Category.id_comp (obj := Operation π) f
  comp_id f := Category.comp_id (obj := Operation π) f
  assoc f g h := Category.assoc (obj := Operation π) f g h

variable (ι) in
/-- The inclusion in the operations of `O`. -/
def toWhole : KeptOperation ι ⥤ Operation π where
  obj ρ := ρ.whole
  map f := f

variable (ι) in
/-- The operation of `O'`. -/
def toKept : KeptOperation ι ⥤ Operation π' where
  obj ρ := ⟨Φ.obj ρ.src, Φ.obj ρ.tgt, Φ.map ρ.hom, ρ.root⟩
  map {ρ ρ'} f := ⟨Φ.map f.pre, Φ.map f.post, by rw [← Φ.map_comp, ← Φ.map_comp, f.fac], by
    obtain ⟨a, ha, hb⟩ := (ι.map_eq_some f.post _ ρ.root).1 f.map_root
    obtain rfl := (ι.strictMono _).injective ha
    exact hb⟩
  map_id ρ := Operation.Hom.ext (Φ.map_id _) (Φ.map_id _)
  map_comp f g := Operation.Hom.ext (Φ.map_comp _ _) (Φ.map_comp _ _)

end KeptOperation

namespace SubOperation

variable (ι : PositionEmbedding Φ π π') {n m : ℕ}

/-- A part of the value of a chain as a part of the chain. -/
def keep (σ : ComposableArrows O n) : SubOperation π' (σ ⋙ Φ) ⥤ SubOperation π σ where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, ι.toFun _ x.root⟩
  map {x y} f := ⟨f.first_le, f.level_le, f.last_le,
    (ι.map_eq_some _ _ _).2 ⟨_, rfl, f.map_root⟩⟩

/-- A part of the value of a chain as an operation with kept output. -/
def toKeptOperation (σ : ComposableArrows O n) : SubOperation π' (σ ⋙ Φ) ⥤ KeptOperation ι where
  obj x := ⟨σ.obj x.first, σ.obj x.last, σ.map (homOfLE (x.first_le.trans x.le_last)), x.root⟩
  map f := (toOperation σ).map ((keep ι σ).map f)
  map_id x := (congrArg (toOperation σ).map ((keep ι σ).map_id x)).trans
    ((toOperation σ).map_id _)
  map_comp f g := (congrArg (toOperation σ).map ((keep ι σ).map_comp f g)).trans
    ((toOperation σ).map_comp _ _)

lemma leaves_keep (σ : ComposableArrows O n) (x : SubOperation π' (σ ⋙ Φ)) :
    ((keep ι σ).obj x).leaves = x.leaves.map ⟨_, (ι.strictMono _).injective⟩ := by
  ext p
  refine mem_leaves.trans ((ι.map_eq_some _ p x.root).trans ?_)
  constructor
  · rintro ⟨a, ha, hb⟩
    exact Finset.mem_map.2 ⟨a, mem_leaves.2 hb, ha⟩
  · intro h
    obtain ⟨a, hb, ha⟩ := Finset.mem_map.1 h
    exact ⟨a, ha, mem_leaves.1 hb⟩

lemma toKeptOperation_toWhole (σ : ComposableArrows O n) :
    toKeptOperation ι σ ⋙ KeptOperation.toWhole ι = keep ι σ ⋙ toOperation σ :=
  rfl

lemma toKeptOperation_toKept (σ : ComposableArrows O n) :
    toKeptOperation ι σ ⋙ KeptOperation.toKept ι = toOperation (σ ⋙ Φ) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Operation.Hom.ext rfl rfl)

lemma leavesMap_eq_some {σ : ComposableArrows O n} {x y : SubOperation π σ} (f : x ⟶ y)
    (i : Fin x.leaves.card) (j : Fin y.leaves.card) :
    leavesMap f i = some j ↔ positionMap π (σ.map (homOfLE f.level_le))
      (x.leaves.orderEmbOfFin rfl i) = some (y.leaves.orderEmbOfFin rfl j) := by
  rw [leavesMap, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    by_cases hm : b ∈ y.leaves
    · rw [dif_pos hm] at h
      rw [hb, ← Option.some_injective _ h]
      exact congrArg some
        (congrArg Subtype.val ((y.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨b, hm⟩)).symm
    · rw [dif_neg hm] at h
      simp at h
  · intro h
    refine ⟨_, h, ?_⟩
    rw [dif_pos (y.leaves.orderEmbOfFin_mem rfl j), orderIsoOfFin_symm_orderEmbOfFin]

/-- The positions of a part of the value of a chain and those of it as a part of the chain are as
many. -/
lemma card_leaves_keep (σ : ComposableArrows O n) (x : SubOperation π' (σ ⋙ Φ)) :
    ((keep ι σ).obj x).leaves.card = x.leaves.card := by
  exact (congrArg Finset.card (leaves_keep ι σ x)).trans (Finset.card_map _)

lemma orderEmbOfFin_keep (σ : ComposableArrows O n) (x : SubOperation π' (σ ⋙ Φ))
    (i : Fin ((keep ι σ).obj x).leaves.card) :
    ((keep ι σ).obj x).leaves.orderEmbOfFin rfl i =
      ι.toFun _ (x.leaves.orderEmbOfFin rfl (Fin.cast (card_leaves_keep ι σ x) i)) := by
  refine (congrFun (Finset.orderEmbOfFin_unique (f := fun i => ι.toFun _ (x.leaves.orderEmbOfFin
    rfl (Fin.cast (card_leaves_keep ι σ x) i))) rfl (fun i => ?_) ?_) i).symm
  · exact (Finset.ext_iff.1 (leaves_keep ι σ x) _).2
      (Finset.mem_map.2 ⟨_, x.leaves.orderEmbOfFin_mem rfl _, rfl⟩)
  · exact (ι.strictMono _).comp ((x.leaves.orderEmbOfFin rfl).strictMono.comp
      fun _ _ h => h)

lemma keep_toFinPtd (σ : ComposableArrows O n) :
    keep ι σ ⋙ toFinPtd σ = toFinPtd (σ ⋙ Φ) := by
  refine CategoryTheory.Functor.hext (fun x => congrArg FinPtd.of (card_leaves_keep ι σ x))
    fun x y f => ?_
  have key : ∀ {a a' b b' : ℕ} (h : a = a') (h' : b = b') (g : Fin a → Option (Fin b))
      (g' : Fin a' → Option (Fin b')),
      (∀ i j, g i = some j ↔ g' (Fin.cast h i) = some (Fin.cast h' j)) → HEq g g' := by
    rintro a _ b _ rfl rfl g g' H
    exact heq_of_eq (funext fun i => Option.ext fun j => H i j)
  refine key (card_leaves_keep ι σ x) (card_leaves_keep ι σ y) (leavesMap ((keep ι σ).map f))
    (leavesMap f) fun i j => ?_
  rw [leavesMap_eq_some, leavesMap_eq_some, orderEmbOfFin_keep, orderEmbOfFin_keep]
  refine (ι.map_eq_some _ _ _).trans ⟨fun ⟨a, ha, hb⟩ => ?_, fun h => ⟨_, rfl, h⟩⟩
  obtain rfl := (ι.strictMono _).injective ha
  exact hb

end SubOperation

variable {n m : ℕ} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

/-- The points over the parts of the value of a chain as points of the spaces over the operations
with kept output. -/
def partPoints.toKept (σ : ComposableArrows O n) :
    partPoints ω' (σ ⋙ Φ) ⟶ pullback (nerveMap (KeptOperation.toKept ι)) ω' :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation ι σ)) (pullback.snd _ _)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans pullback.condition)
      exact congrArg nerveMap (SubOperation.toKeptOperation_toKept ι σ))

/-- The map from the points over the parts of the value of a chain to those over the parts of the
chain. -/
def partPoints.keep (σ : ComposableArrows O n) : partPoints ω' (σ ⋙ Φ) ⟶ partPoints ω σ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (SubOperation.keep ι σ))
    (partPoints.toKept ι σ ≫ α) (by
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [hω]
      refine Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm)

include hβ in
lemma partPoints.keep_base (σ : ComposableArrows O n) :
    partPoints.keep ι α hω σ ≫ partPoints.base ω β σ = partPoints.base ω' β' (σ ⋙ Φ) := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) hβ).trans (pullback.lift_snd_assoc _ _ _ _)
  · refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (congrArg nerveMap (SubOperation.keep_toFinPtd ι σ))

lemma partPoints.keep_fst (σ : ComposableArrows O n) :
    partPoints.keep ι α hω σ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap (SubOperation.keep ι σ) :=
  pullback.lift_fst _ _ _

lemma partPoints.keep_snd (σ : ComposableArrows O n) :
    partPoints.keep ι α hω σ ≫ pullback.snd _ _ = partPoints.toKept ι σ ≫ α :=
  pullback.lift_snd _ _ _

/-- Points of the parts of a restricted value have the same kept operations as in the whole. -/
lemma partPoints.restrict_toKept (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω' (σ ⋙ Φ) τ ≫ partPoints.toKept ι σ =
      partPoints.toKept ι (σ.whiskerLeft τ.monotone.functor) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.restrict ω' (σ ⋙ Φ) τ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ nerveMap (SubOperation.toKeptOperation ι σ)) (pullback.lift_fst _ _ _)).trans ?_)))
    exact (Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.restrict ω' (σ ⋙ Φ) τ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

lemma partPoints.restrict_keep (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.keep ι α hω (σ.whiskerLeft τ.monotone.functor) ≫ partPoints.restrict ω σ τ =
      partPoints.restrict ω' (σ ⋙ Φ) τ ≫ partPoints.keep ι α hω σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.keep ι α hω
      (σ.whiskerLeft τ.monotone.functor) ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (SubOperation.restrict σ τ))
      (partPoints.keep_fst ι α hω _)).trans ?_)))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (partPoints.restrict ω' (σ ⋙ Φ) τ ≫ ·)
      (partPoints.keep_fst ι α hω σ))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ nerveMap (SubOperation.keep ι σ)) (pullback.lift_fst _ _ _))).symm
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.keep ι α hω
      (σ.whiskerLeft τ.monotone.functor) ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((partPoints.keep_snd ι α hω _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (partPoints.restrict ω' (σ ⋙ Φ) τ ≫ ·)
      (partPoints.keep_snd ι α hω σ))).symm
    exact (congrArg (· ≫ α) (partPoints.restrict_toKept ι σ τ)).symm.trans (Category.assoc _ _ _)

include hβ in
lemma IsCorrespondenceSection.comp_keep {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ E}
    (h : IsCorrespondenceSection ω β p σ s) :
    IsCorrespondenceSection ω' β' p (σ ⋙ Φ) (partPoints.keep ι α hω σ ≫ s) := by
  refine ⟨by rw [Category.assoc, h.1, partPoints.keep_base ι α hω hβ], fun e he => h.2 _ ?_⟩
  have h₁ : partPoints.keep ι α hω σ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
      pullback.fst _ ω' ≫ nerveMap (SubOperation.keep ι σ) := pullback.lift_fst _ _ _
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply] at h₂
  exact (congrArg SubOperation.IsLevelEdge h₂).mpr he

/-- The restriction of families on correspondences to kept colours: a tuple of sections goes to
the sections of its kept colours, pulled back to the points over the operations between them. -/
def correspondenceFamily.keep : correspondenceFamily ω β p ⟶ correspondenceFamily ω' β' p where
  app _ := ↾fun x => ⟨x.1 ⋙ Φ, partPoints.keep ι α hω x.1 ≫ x.2.1, x.2.2.comp_keep ι p α hω hβ⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.ext ω' β' p ?_ ?_
    · rfl
    refine Eq.trans ?_ (Category.id_comp _).symm
    change partPoints.keep ι α hω _ ≫ partPoints.restrict ω x.1 θ.unop.toOrderHom ≫ x.2.1 =
      partPoints.restrict ω' (x.1 ⋙ Φ) θ.unop.toOrderHom ≫ partPoints.keep ι α hω x.1 ≫ x.2.1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.2.1)
      (partPoints.restrict_keep ι α hω x.1 θ.unop.toOrderHom)).trans (Category.assoc _ _ _))

/-- The restriction lies over the functor of operators. -/
lemma correspondenceFamily.keep_proj :
    correspondenceFamily.keep ι p α hω hβ ≫ correspondenceFamily.proj ω' β' p =
      correspondenceFamily.proj ω β p ≫ nerveMap Φ :=
  rfl

end InfinityCat
