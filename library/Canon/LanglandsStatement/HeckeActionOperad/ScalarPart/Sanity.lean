import Canon.InfinityCat.LeftModuleOperad
import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart

/-!
# Tests for the scalar colours of Hecke actions

The scalar part of a Hecke functor with complexes is computed.  The scalars form the commutative
operad, and beside the module they are Lurie's left modules with the orders of the fibres forgotten,
the scalar part being the restriction to the algebra points.  The scalar part is determined by the
functor that keeps all positions, and forgets more than that one.  The kept positions lie between
those of the factorisation part and the module, and over the empty tuple the family has one object.
-/

namespace LanglandsStatement.HeckeActionOperad.ScalarPartSanity

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory

universe u w

variable {X Y : HeckeActionOperad.{w}} {m n k : ℕ}

/-! ### A Hecke functor with complexes -/

/-- Of two colours, three scalars and a module with a label the scalar part has the three scalars,
so neither the colours of the factorisation part nor the module. -/
theorem scalarPart_count :
    scalarPart.obj (HeckeActionOperad.mk ⟨FinPtd.of 2, fun _ => .whole 0 true⟩ (MarkedFin.of 3) 1 :
      HeckeActionOperad.{w}) = FinPtd.of 3 :=
  rfl

/-- The Hecke functor at one point with four complexes: the first two are multiplied, the third acts
on the bundles and the fourth is forgotten.  The second complex of the output is the unit. -/
def heckeWithScalars :
    (⟨⟨FinPtd.of 1, fun _ => .whole 0 true⟩, MarkedFin.of 4, 0⟩ : HeckeActionOperad.{w}) ⟶
      ⟨⟨FinPtd.of 0, Fin.elim0⟩, MarkedFin.of 2, 1⟩ where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := ![.elem 0, .elem 0, .marked (), .base]
  act _ := some fun _ => (0 : Fin 1)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The scalar part keeps the four complexes.  The first two have one image, and the one that acts
is forgotten like the last one. -/
theorem scalarPart_heckeWithScalars (i : Fin 4) :
    scalarPart.map heckeWithScalars.{w} i = ![some (0 : Fin 2), some 0, none, none] i := by
  fin_cases i <;> rfl

/-! ### The commutative operad -/

/-- Scalars beside the module without labels. -/
abbrev scalarTuple (n : ℕ) : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 0, Fin.elim0⟩
  scalars := MarkedFin.of n
  size := 0

/-- The operation that multiplies scalars, lets them act or forgets them, as `s` says. -/
noncomputable def scalarMap (s : Fin m → MarkedPos Unit n) : scalarTuple.{w} m ⟶ scalarTuple n where
  points := 𝟙 _
  scalars := s
  act a := Fin.elim0 a
  index_of_act a := Fin.elim0 a
  cluster_of_act a := Fin.elim0 a
  label := id
  before a := Fin.elim0 a
  acting_of_before a := Fin.elim0 a
  before_irrefl a := Fin.elim0 a
  before_trans a := Fin.elim0 a
  before_total a := Fin.elim0 a

lemma scalarMap_ext {f g : scalarTuple.{w} m ⟶ scalarTuple n} (h : f.scalars = g.scalars) : f = g :=
  Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
    fun a => Fin.elim0 a) h (fun a => Fin.elim0 a) (funext fun i => Fin.elim0 i)
    fun a => Fin.elim0 a

/-- **The scalars form the commutative operad**: every map of pointed finite sets is the scalar part
of an operation on scalars alone, compatibly with composition. -/
theorem exists_section_scalarPart :
    ∃ s : FinPtd.{w} ⥤ HeckeActionOperad.{w}, s ⋙ scalarPart = 𝟭 _ ∧
      ∀ n, s.obj n = scalarTuple n.card :=
  ⟨{ obj := fun n => scalarTuple n.card
     map := fun f => scalarMap fun i => (f i).map Sum.inr
     map_id := fun n => scalarMap_ext rfl
     map_comp := fun f g => scalarMap_ext (funext fun i => by
      change Option.map Sum.inr ((f i).bind g) = MarkedPos.bind ((f i).map Sum.inr) _
      rcases f i with _ | j <;> rfl) },
    CategoryTheory.Functor.hext (fun _ => rfl) fun m n f => heq_of_eq (funext fun i => by
      change MarkedPos.elem? ((f i).map Sum.inr) = f i
      rcases f i with _ | j <;> rfl), fun _ => rfl⟩

/-- A scalar that acts and one that is forgotten have the same scalar part, though the functor that
keeps all positions tells the two operations apart. -/
theorem exists_scalarPart_eq :
    ∃ f g : scalarTuple.{w} 1 ⟶ scalarTuple 0, scalarPart.map f = scalarPart.map g ∧
      toFinPtd.map f ≠ toFinPtd.map g :=
  ⟨scalarMap fun _ => .marked (), scalarMap fun _ => .base, rfl,
    fun h => nomatch (congrFun h (0 : Fin 2) : some (0 : Fin 1) = none)⟩

/-! ### Left modules -/

section LeftModules

open leftModuleOperad.Pair

/-- The pair of `LM^⊗` with `n` algebra points and a last module point. -/
abbrev leftModule (n : ℕ) : leftModuleOperad.Pair := .mk (n + 1) {Fin.last n}

/-- The last point becomes the marked one. -/
def markLast : Fin (n + 1) → Unit ⊕ Fin n := Fin.lastCases (Sum.inl ()) Sum.inr

lemma markLast_last : markLast (Fin.last n) = Sum.inl () := Fin.lastCases_last

lemma markLast_castSucc (i : Fin n) : markLast i.castSucc = Sum.inr i := Fin.lastCases_castSucc _

lemma markLast_injective : Function.Injective (markLast (n := n)) := by
  intro x y h
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => rfl
    | cast j => exact nomatch markLast_last.symm.trans (h.trans (markLast_castSucc j))
  | cast i =>
    induction y using Fin.lastCases with
    | last => exact nomatch (markLast_castSucc i).symm.trans (h.trans markLast_last)
    | cast j =>
      exact congrArg _ (Sum.inr_injective
        ((markLast_castSucc i).symm.trans (h.trans (markLast_castSucc j))))

lemma map_last (g : leftModule m ⟶ leftModule n) : Hom.map g (Fin.last m) = some (Fin.last n) := by
  obtain ⟨l, s, h, rfl, -⟩ := Hom.exists_fibre_eq g (j := Fin.last n) rfl
  exact (Hom.mem_fibre g _ _).1 (h ▸ List.mem_append_right l List.mem_cons_self)

/-- A map of left modules, with the orders of the fibres forgotten, as an operation on scalars. -/
noncomputable def ofLeftModule (g : leftModule m ⟶ leftModule n) :
    scalarTuple.{w} m ⟶ scalarTuple n :=
  scalarMap fun i => (Hom.map g i.castSucc).map markLast

/-- An operation on scalars, with the fibres ordered by number, as a map of left modules. -/
def toLeftModule (s : Fin m → MarkedPos Unit n) : leftModule m ⟶ leftModule n :=
  ⟨(MarkedPos.keepMap s, fun j => (List.finRange (m + 1)).filter
    fun x => decide (MarkedPos.keepMap s x = some j)), by
    refine ⟨fun j => (List.nodup_finRange _).filter _, fun i j => by simp, ?_, ?_⟩
    · rintro _ rfl j hj
      exact Option.some_injective _ (Eq.trans (b := MarkedPos.keepMap s (Fin.last m)) hj.symm
        Fin.lastCases_last)
    · rintro _ rfl
      refine ⟨((List.finRange m).map Fin.castSucc).filter
        fun x => decide (MarkedPos.keepMap s x = some (Fin.last n)), Fin.last m, ?_, rfl, ?_⟩
      · change List.filter _ _ = _
        rw [List.finRange_succ_last, List.filter_append]
        refine congrArg (List.filter _ _ ++ ·) ?_
        simp [MarkedPos.keepMap]
      · intro i hi (h : i = Fin.last m)
        obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.mem_filter.1 hi).1
        exact (Fin.castSucc_lt_last j).ne (hj.trans h)⟩

/-- **Scalars beside the module are left modules over a commutative algebra**: their operations are
the maps of the category `LM^⊗` between the pairs with a last module point and no other, with the
orders of the fibres forgotten.  The scalar part of such a map is its restriction to the algebra
points. -/
theorem exists_scalars_of_leftModules :
    ∃ F : ∀ m n : ℕ, (leftModuleOperad.Pair.mk (m + 1) {Fin.last m} ⟶ .mk (n + 1) {Fin.last n}) →
        (scalarTuple.{w} m ⟶ scalarTuple n),
      (∀ m n, Function.Surjective (F m n)) ∧
      (∀ m n f g, F m n f = F m n g ↔ Hom.map f = Hom.map g) ∧
      (∀ n, F n n (𝟙 _) = 𝟙 _) ∧ (∀ m n k f g, F m k (f ≫ g) = F m n f ≫ F n k g) ∧
      ∀ m n f (i : Fin m) (j : Fin n),
        scalarPart.map (F m n f) i = some j ↔ Hom.map f i.castSucc = some j.castSucc := by
  refine ⟨fun m n => ofLeftModule, fun m n f => ⟨toLeftModule f.scalars, scalarMap_ext ?_⟩,
    fun m n f g => ⟨fun h => ?_, fun h => ?_⟩, fun n => scalarMap_ext ?_,
    fun m n k f g => scalarMap_ext ?_, fun m n f i j => ?_⟩
  · funext i
    change (MarkedPos.keepMap f.scalars i.castSucc).map markLast = f.scalars i
    rw [MarkedPos.keepMap, Fin.lastCases_castSucc]
    rcases f.scalars i with _ | ⟨⟩ | j
    · rfl
    · exact congrArg some markLast_last
    · exact congrArg some (markLast_castSucc j)
  · funext x
    induction x using Fin.lastCases with
    | last => exact (map_last f).trans (map_last g).symm
    | cast i =>
      exact Option.map_injective markLast_injective (congrFun (congrArg Hom.scalars h) i)
  · exact scalarMap_ext (funext fun i : Fin m =>
      congrArg (Option.map markLast) (congrFun h i.castSucc))
  · exact funext fun i => congrArg some (markLast_castSucc i)
  · funext i
    change Option.map markLast ((Hom.map f i.castSucc).bind (Hom.map g)) =
      MarkedPos.bind ((Hom.map f i.castSucc).map markLast) _
    rcases Hom.map f i.castSucc with _ | x
    · rfl
    · induction x using Fin.lastCases with
      | last =>
        rw [Option.bind_some, map_last, Option.map_some, Option.map_some, markLast_last,
          markLast_last]
        rfl
      | cast j =>
        rw [Option.bind_some, Option.map_some, markLast_castSucc]
        rfl
  · change MarkedPos.elem? ((Hom.map f i.castSucc).map markLast) = some j ↔ _
    rcases Hom.map f i.castSucc with _ | x
    · exact iff_of_false (fun h => nomatch h) fun h => nomatch h
    · induction x using Fin.lastCases with
      | last =>
        rw [Option.map_some, markLast_last]
        exact iff_of_false (fun h => nomatch h)
          fun h => (Fin.castSucc_lt_last j).ne' (Option.some_injective _ h)
      | cast l =>
        rw [Option.map_some, markLast_castSucc]
        exact ⟨fun h => congrArg some (congrArg _ (Option.some_injective _ h)),
          fun h => congrArg some (Fin.castSucc_injective _ (Option.some_injective _ h))⟩

end LeftModules

/-! ### The kept positions -/

/-- The kept positions follow the colours of the factorisation part and precede the module. -/
theorem exists_scalarEmbedding_iff (p : Fin X.positions) :
    (∃ i, scalarEmbedding.{w}.toFun X i = p) ↔
      X.points.index.card ≤ p.val ∧ p.val < X.points.index.card + X.scalars.card := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  · rintro ⟨h, h'⟩
    exact ⟨(⟨p.val - X.points.index.card, by omega⟩ : Fin X.scalars.card),
      Fin.ext (Nat.add_sub_cancel' h)⟩

/-- A scalar that acts goes to no kept position. -/
theorem acting_not_map (f : X ⟶ Y) (i : Fin X.scalars.card)
    (h : f.scalars i = MarkedPos.marked ()) (b) :
    positionMap toFinPtd f (scalarEmbedding.{w}.toFun X i) ≠
      some (scalarEmbedding.{w}.toFun Y b) := fun h' => by
  obtain ⟨a, ha, hb⟩ := (scalarEmbedding.{w}.map_eq_some f _ b).1 h'
  obtain rfl := (scalarEmbedding.{w}.strictMono X).injective ha
  change (f.scalars a).elem? = some b at hb
  rw [h] at hb
  exact nomatch hb

/-- The pointed map that keeps the positions of the scalars. -/
def keepScalars (X : HeckeActionOperad.{w}) : toFinPtd.obj X ⟶ FinPtd.of X.scalars.card :=
  Fin.addCases (fun _ => none) (Fin.lastCases none some)

lemma keepScalars_eq_some (p : Fin X.positions) (i : Fin X.scalars.card) :
    keepScalars X p = some i ↔ scalarEmbedding.toFun X i = p := by
  induction p using Fin.addCases with
  | left a =>
    refine iff_of_false (fun h => ?_) fun h => ?_
    · rw [keepScalars, Fin.addCases_left] at h
      exact nomatch h
    · have := congrArg Fin.val h
      change X.points.index.card + i.val = a.val at this
      omega
  | right q =>
    rw [keepScalars, Fin.addCases_right]
    induction q using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      exact iff_of_false (fun h => nomatch h)
        fun h => (Fin.castSucc_lt_last i).ne (Fin.natAdd_injective _ _ h)
    | cast j =>
      rw [Fin.lastCases_castSucc, Option.some_inj]
      exact ⟨fun h => h ▸ rfl,
        fun h => (Fin.castSucc_injective _ (Fin.natAdd_injective _ _ h)).symm⟩

lemma keepScalars_natural (f : X ⟶ Y) :
    toFinPtd.map f ≫ keepScalars Y = keepScalars X ≫ scalarPart.map f := by
  funext p
  refine Option.ext fun b => ?_
  refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
  constructor
  · rintro ⟨q, hq, hb⟩
    obtain rfl := (keepScalars_eq_some q b).1 hb
    obtain ⟨a, ha, hab⟩ := (scalarEmbedding.map_eq_some f p b).1 hq
    exact ⟨a, (keepScalars_eq_some p a).2 ha, hab⟩
  · rintro ⟨a, ha, hab⟩
    exact ⟨_, (scalarEmbedding.map_eq_some f p b).2 ⟨a, (keepScalars_eq_some p a).1 ha, hab⟩,
      (keepScalars_eq_some _ b).2 rfl⟩

/-- The scalar part is determined by the functor that keeps all positions: on maps it is the only
choice for which keeping the positions of the scalars is natural. -/
theorem natural_iff_eq_scalarPart (m : ∀ {X Y : HeckeActionOperad.{w}}, (X ⟶ Y) →
      (FinPtd.of.{w} X.scalars.card ⟶ FinPtd.of Y.scalars.card)) :
    (∀ {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y),
        toFinPtd.map f ≫ keepScalars Y = keepScalars X ≫ m f) ↔
      ∀ {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y), m f = scalarPart.map f := by
  constructor
  · intro h X Y f
    funext i
    have e := congrFun ((h f).symm.trans (keepScalars_natural f)) (scalarEmbedding.toFun X i)
    change (keepScalars X _).bind (m f) = (keepScalars X _).bind (scalarPart.map f) at e
    rwa [(keepScalars_eq_some _ i).2 rfl] at e
  · exact fun h X Y f => (keepScalars_natural f).trans (congrArg (keepScalars X ≫ ·) (h f).symm)

/-- An operation with scalar output is one of the commutative operad on the scalars. -/
theorem toKept_identity :
    ((KeptOperation.toKept scalarEmbedding.{w}).obj
      ⟨scalarTuple 2, scalarTuple 2, 𝟙 _, (1 : Fin 2)⟩).src = FinPtd.of 2 :=
  rfl

variable (k : Type u) [CommRing k]

/-- Over the empty tuple of scalars the family has exactly one object. -/
theorem existsUnique_scalarFamily_empty :
    ∃! x : (scalarFamily k) _⦋0⦌, x.1 = ComposableArrows.mk₀ (FinPtd.of.{u + 1} 0) := by
  let ω := pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
    (toAnimated k) ≫ fst _ _
  let σ := ComposableArrows.mk₀ (FinPtd.of.{u + 1} 0)
  have hP : ∀ d, IsEmpty ((partPoints ω σ).obj d) := fun d => ⟨fun z =>
    let y : ComposableArrows (SubOperation (𝟭 FinPtd.{u + 1}) σ) d.unop.len :=
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z
    Fin.elim0 (y.obj 0).root⟩
  have hu : ∀ {E : SSet.{u + 1}} (f g : partPoints ω σ ⟶ E), f = g := fun f g =>
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ((hP d).false z).elim)
  refine ⟨⟨σ, ⟨{ app := fun d => ↾fun z => ((hP d).false z).elim
                 naturality := fun d _ _ =>
                  ConcreteCategory.hom_ext _ _ fun z => ((hP d).false z).elim },
      hu _ _, fun e _ => ((hP _).false e).elim⟩⟩, rfl, ?_⟩
  rintro ⟨σ', s⟩ (h : σ' = σ)
  subst h
  exact congrArg (Sigma.mk σ) (Subtype.ext (hu _ _))

end LanglandsStatement.HeckeActionOperad.ScalarPartSanity
