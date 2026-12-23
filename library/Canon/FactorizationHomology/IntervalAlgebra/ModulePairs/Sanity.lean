/-
Tests for the algebras on intervals that algebras over AssocRL give.
-/
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs.Witnesses.FirstLabel
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs.Witnesses.Triples
import Canon.FactorizationHomology.IntervalAlgebra.Sanity
import Canon.FactorizationHomology.IntervalLocallyConstant.Sanity
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Lemmas.FactorizationHomology.AssocRL.ComponentValues
import Canon.Lemmas.FactorizationHomology.AssocRL.FullyFaithful
import Canon.Lemmas.FactorizationHomology.AssocRL.Reparam
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.UnitVertexMap

/-!
# Tests for the algebras on intervals that algebras over `AssocRL` give

* Disjoint intervals in one interval lie along `J` in exactly one order, and this order is a
  multimorphism between their colours: a morphism of families of basic intervals is the same as a
  morphism of families of disc-like open subsets.
* On families of basic intervals `T` has the values of `S` at their colours, and it sends every
  inclusion of disjoint intervals to the image under `S` of the multimorphism given by their order.
* On `[-1, 1]` the values on `(a, b)`, `[-1, a)` and `(b, 1]` are equivalent to the values of the
  algebra over `AssocRL` at `M`, `L` and `R`, and the value on the empty set is a unit object.
* Every algebra over `AssocRL` gives an algebra on every `J`.  The values on the families of basic
  intervals suffice: any two algebras on `J` that the same algebra over `AssocRL` gives are
  naturally equivalent, and so are those of equivalent algebras.
* Algebras with values in truth values, where the tensor product is the disjunction: on `[-1, 1]`,
  "`-1 ∈ U`" is the algebra of the value "true" at `L` and "false" at `M` and `R`, and "`1 ∈ U`"
  that of the value "true" at `R` and "false" at `M` and `L`; they are told apart.  "`-1 ∈ U` and
  `1 ∈ U`" is "false" on every basic interval, but it is not the algebra of the three values
  "false", as it does not take disjoint unions to disjunctions.  On the line all intervals have the
  colour `M`, but `S` has to be an algebra at the colours `L` and `R` too.
* Algebras with values in sets with the cartesian product: a monoid `A` with a pointed set at each
  side, `P` and `Q`, gives an algebra with the values `A`, `P` and `Q` on basic intervals, which
  sends the inclusion of several intervals in one to the product in their order along `J`.  If `P`
  and `Q` have one element, this is the algebra of the augmented algebra `A`.  The monoid of first
  labels, with itself as a module at each side, gives the labellings of components with the product
  along the interval, and with two labels the opposite monoid does not.
-/

namespace ComparisonTheorems.IntervalAlgebra

namespace ModulePairsSanity

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat FactorizationHomology IntervalOp
  FactorizationHomology.IntervalSanity

/-! ### Families of basic intervals -/

section Families

variable {J : Set ℝ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {S S' : assocRL.{u + 1}.1 ⟶ V} {T T' : (IntervalOp.{u} J).1 ⟶ V}

/-- Disjoint intervals in one interval lie along `J` in exactly one order, and this order is a
multimorphism between their colours: the functor that forgets the order is fully faithful. -/
theorem full_faithful_toFam (J : Set ℝ) :
    (IntervalFam.toFam.{0} J).Full ∧ (IntervalFam.toFam.{0} J).Faithful :=
  ⟨(fullyFaithfulToFam J).full, (fullyFaithfulToFam J).faithful⟩

/-- On every family of basic intervals `T` is equivalent to the value of `S` at the colours.  To
every inclusion `g` of disjoint intervals in intervals belongs exactly one multimorphism, the order
along `J`, and `T` sends `g` to its image under `S`, up to these equivalences. -/
theorem existsUnique_order (h : IsAlgebraOf J q S T) :
    ∃ e : ∀ X : IntervalFam.{u} J, Edge (S.app (op ⦋0⦌) (nerveEquiv.symm X.colours))
        (T.app (op ⦋0⦌) (nerveEquiv.symm ((IntervalFam.toFam J).obj X))),
      (∀ X, IsInvertibleEdge (e X)) ∧
      ∀ (X Y : IntervalFam.{u} J) (g : (IntervalFam.toFam J).obj X ⟶ (IntervalFam.toFam J).obj Y),
        ∃! f : X ⟶ Y, (IntervalFam.toFam J).map f = g ∧ ∃ d, Nonempty (Edge.CompStruct
            ((nerve.edgeMk ((IntervalFam.toOperators J).map f)).map S) (e Y) d) ∧
          Nonempty (Edge.CompStruct (e X) ((nerve.edgeMk g).map T) d) := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.2.2.2.exists_invertibleTransformation
  refine ⟨fun X => MapEdge.component H h₀ h₁ (nerveEquiv.symm X), fun X =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH (nerveEquiv.symm X)), fun X Y g => ?_⟩
  obtain ⟨f, rfl⟩ := exists_toFam_map_eq g
  refine ⟨f, ⟨rfl, ?_⟩, fun f' hf' => toFam_map_injective hf'.1⟩
  obtain ⟨d, h₂, h₃⟩ := exists_compStruct_of_homotopy H h₀ h₁ (nerve.edgeMk f)
  have hS : (nerve.edgeMk f).map (nerveMap (IntervalFam.toOperators J) ≫ S) =
      (nerve.edgeMk ((IntervalFam.toOperators J).map f)).map S :=
    Edge.ext (congrArg (S.app (op ⦋1⦌)) (nerveMap_app_mk₁ (IntervalFam.toOperators J) f))
  have hT : (nerve.edgeMk f).map (IntervalFam.discs J ≫ T) =
      (nerve.edgeMk ((IntervalFam.toFam J).map f)).map T :=
    Edge.ext (congrArg (T.app (op ⦋1⦌)) (discs_mk₁ f))
  exact ⟨d, hS ▸ h₂, hT ▸ h₃⟩

/-- Every algebra over `AssocRL` gives an algebra on every `J`. -/
theorem exists_isAlgebraOf (J : Set ℝ) (hS : IsOperadMap assocRL.2 q S) :
    ∃ T, IsAlgebraOf J q S T :=
  exists_isAlgebraOf_of_isOperadMap J hS

/-- The values on families of basic intervals suffice: an algebra over `AssocRL` gives only one
algebra on `J` up to natural equivalence, and equivalent ones give equivalent ones. -/
theorem areNaturallyEquivalentOver_of_isAlgebraOf (h : IsAlgebraOf J q S T)
    (h' : IsAlgebraOf J q S' T') (e : AreNaturallyEquivalentOver q S S') :
    AreNaturallyEquivalentOver q T T' := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  exact areNaturallyEquivalentOver_of_discs hq h.2.1 h'.2.1
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq h.2.2.2)
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ e) h'.2.2.2))

end Families

/-! ### The values -/

section Values

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The vertices `x` and `y` of `V` are equivalent objects of the underlying ∞-category of `V`. -/
def AreEquivalentObjects (q : V ⟶ NFin.{u + 1}) (x y : V _⦋0⦌) : Prop :=
  ∃ e : (underlying q : SSet.{u + 1}) _⦋1⦌,
    InfinityCat.IsInvertibleEdge (Edge.mk' e) ∧ V.δ 1 e.1 = x ∧ V.δ 0 e.1 = y

/-- The value at the colour `c` of an algebra over `AssocRL`. -/
def valueAt (S : assocRL.{u + 1}.1 ⟶ V) (c : AssocRL.Colour) : V _⦋0⦌ :=
  S.app _ (nerveEquiv.symm (AssocRL.Operators.of fun _ : Fin 1 => c))

/-- Equivalent maps have equivalent values at a vertex over the set with one element. -/
theorem areEquivalentObjects_app {C : SSet.{u + 1}} {F G : C ⟶ V}
    (h : AreNaturallyEquivalentOver q F G) {k : C _⦋0⦌} (hk : (F ≫ q).app _ k = NFin.pt 1) :
    AreEquivalentObjects q (F.app _ k) (G.app _ k) := by
  obtain ⟨-, H, rfl, rfl, -, hH⟩ := h
  obtain ⟨e, he, hi⟩ := hH k
  generalize ((ι₀ ≫ H) ≫ q).app _ k = s at hk e he hi
  subst hk
  exact ⟨e, hi, he ▸ δ_one_component H k, he ▸ δ_zero_component H k⟩

/-- The unit vertex of the families of disc-like open subsets of `J` is the empty set. -/
theorem isUnitVertex_iff {J : Set ℝ} {x : (IntervalOp.{u} J).1 _⦋0⦌} :
    IsUnitVertex (IntervalOp J).2 x ↔ x = IntervalOp.pt (isDiscLike_empty J) := by
  constructor
  · rintro ⟨e, he, hc, rfl⟩
    obtain ⟨X, ⟨⟨n, U⟩⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hX : X.card = 0 :=
      congrArg (fun c : ComposableArrows FinPtd.{u + 1} 1 => (c.obj 0).card) he
    obtain rfl : n = 1 :=
      congrArg (fun c : ComposableArrows FinPtd.{u + 1} 1 => (c.obj 1).card) he
    refine ComposableArrows.ext₀ (congrArg Fam.of (funext fun j => Subtype.ext ?_))
    exact subset_empty_iff.1 ((FurtherNotions.LineAlgebras.subset_pushMem_of_isCoCartesianEdge hc
      j).trans (iUnion_subset fun i => (Fin.cast hX i).elim0))
  · rintro rfl
    let f : Fam.of.{u} (J := J) Fin.elim0 ⟶ Fam.single (isDiscLike_empty J) :=
      Fam.homMk (fun i : Fin 0 => i.elim0) ⟨fun i : Fin 0 => i.elim0, fun i : Fin 0 => i.elim0⟩
    exact ⟨ComposableArrows.mk₁ f, ComposableArrows.ext₁ rfl rfl (funext fun i : Fin 0 => i.elim0),
      Fam.isCoCartesianEdge_of_mem_eq f fun _ => (iUnion_of_empty (ι := Fin 0) _).symm,
      ComposableArrows.ext₀ rfl⟩

variable [IsSymmetricMonoidal q]

/-- The value of the algebra on `J` on a basic interval is equivalent to the value of `S` at the
colour of the interval. -/
theorem areEquivalentObjects_colour {J : Set ℝ} {S : assocRL.{u + 1}.1 ⟶ V}
    {T : (IntervalOp.{u} J).1 ⟶ V} (h : IsAlgebraOf J q S T) {I : Set ℝ} (hI : IsBasic J I) :
    AreEquivalentObjects q (valueAt S (IntervalFam.colour J I))
      (T.app _ (IntervalOp.pt hI.isDiscLike)) := by
  let k : (nerve (IntervalFam.{u} J)) _⦋0⦌ := nerveEquiv.symm (ULift.up ⟨1, fun _ => ⟨I, hI⟩⟩)
  exact areEquivalentObjects_app h.2.2.2 (k := k) ((congrArg (fun F : assocRL.{u + 1}.1 ⟶ _ =>
    (nerveMap (IntervalFam.toOperators J) ≫ F).app (op ⦋0⦌) k) h.1.1).trans
      (ComposableArrows.ext₀ rfl))

/-- On `[-1, 1]` the values on `(a, b)`, `[-1, a)` and `(b, 1]` are equivalent to the values of `S`
at `M`, `L` and `R`, and the value on the empty set is a unit object. -/
theorem values_of_isAlgebraOf {S : assocRL.{u + 1}.1 ⟶ V}
    {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V} (h : IsAlgebraOf (Icc (-1 : ℝ) 1) q S T) :
    (∀ a b, ∀ hI : IsBasic (Icc (-1 : ℝ) 1) (Ioo a b),
      AreEquivalentObjects q (valueAt S .M) (T.app _ (IntervalOp.pt hI.isDiscLike))) ∧
    (∀ a, ∀ hI : IsBasic (Icc (-1 : ℝ) 1) (Ico (-1) a),
      AreEquivalentObjects q (valueAt S .L) (T.app _ (IntervalOp.pt hI.isDiscLike))) ∧
    (∀ b, ∀ hI : IsBasic (Icc (-1 : ℝ) 1) (Ioc b 1),
      AreEquivalentObjects q (valueAt S .R) (T.app _ (IntervalOp.pt hI.isDiscLike))) ∧
    IsUnitVertex q (T.app _ (IntervalOp.pt (isDiscLike_empty _))) := by
  refine ⟨fun a b hI => ?_, fun a hI => ?_, fun b hI => ?_, (isUnitVertex_iff.2 rfl).map h.2.1⟩
  · refine (?_ : IntervalFam.colour (Icc (-1 : ℝ) 1) (Ioo a b) = .M) ▸
      areEquivalentObjects_colour h hI
    rcases hc : IntervalFam.colour (Icc (-1 : ℝ) 1) (Ioo a b) with _ | _ | _
    · rfl
    · obtain ⟨x, hx, hx'⟩ := colour_eq_L_iff.1 hc
      obtain ⟨y, hy, hyx⟩ := exists_between hx.1
      exact absurd (hx'.2 (hI.1 ⟨hy, hyx.trans hx.2⟩)) hyx.not_ge
    · obtain ⟨x, hx, hx'⟩ := (colour_eq_R_iff hI).1 hc
      obtain ⟨y, hxy, hy⟩ := exists_between hx.2
      exact absurd (hx'.2 (hI.1 ⟨hx.1.trans hxy, hy⟩)) hxy.not_ge
  · refine (colour_eq_L_iff.2 ⟨-1, ?_, isLeast_Icc (by norm_num : (-1 : ℝ) ≤ 1)⟩) ▸
      areEquivalentObjects_colour h hI
    exact left_mem_Ico.2 (nonempty_Ico.1 hI.2.1)
  · refine ((colour_eq_R_iff hI).2 ⟨1, ?_, isGreatest_Icc (by norm_num)⟩) ▸
      areEquivalentObjects_colour h hI
    exact right_mem_Ioc.2 (nonempty_Ioc.1 hI.2.1)

end Values

/-! ### Truth values -/

section TruthValues

open AssocRL

/-- In truth values an algebra over `AssocRL` is given by a truth value `v c` for every colour `c`,
such that `v M` implies the two others: a colouring `σ` is sent to the family `v (σ i)`. -/
def truthFunctor (v : Colour → Prop) (hv : ∀ c, v .M → v c) : Operators.{1} ⥤ PropFam.{1} where
  obj X := PropFam.of fun i => v (X.colour i)
  map {X Y} f := ⟨f.map, fun i j hij hi => by
    rcases (f.isMultimorphism j i (f.mem_fibre.2 hij)).1 with h | h
    · exact hv _ (h ▸ hi)
    · exact (congrArg v h).mp hi⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of three truth values, of which that at `M` implies the others, is an algebra over
`AssocRL`. -/
theorem isOperadMap_truthFunctor (v : Colour → Prop) (hv : ∀ c, v .M → v c) :
    IsOperadMap assocRL.2 PropFam.proj.{1} (nerveMap (truthFunctor v hv)) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf := (isInertEdgeOver_assocRL_iff f).1 he
  refine ⟨he.1, (congrArg (IsCoCartesianEdge PropFam.proj.{1})
    (nerveMap_app_mk₁ (truthFunctor v hv) f)).mpr ?_⟩
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  obtain ⟨i, hi, -⟩ := hf.1 j
  exact ⟨i, hi, (congrArg v (hf.2 i j hi)).mpr hj⟩

/-- On the families of basic intervals of `J` the map of a property is naturally equivalent to the
composite of three truth values with the colours exactly when its value on a basic interval is the
truth value at the colour. -/
theorem areNaturallyEquivalentOver_truthFunctor_iff {J : Set ℝ} (v : Colour → Prop)
    (hv : ∀ c, v .M → v c) (φ : Set ℝ → Prop) (hφ : ∀ ⦃U W : Set ℝ⦄, U ⊆ W → φ U → φ W) :
    AreNaturallyEquivalentOver PropFam.proj.{1}
      (nerveMap (IntervalFam.toOperators J) ≫ nerveMap (truthFunctor v hv))
      (IntervalFam.discs J ≫ ofPred φ hφ) ↔
        ∀ I, IsBasic J I → (φ I ↔ v (IntervalFam.colour J I)) := by
  refine (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff PropFam.index
    (F := IntervalFam.toOperators J ⋙ truthFunctor v hv)
    (G := IntervalFam.toFam J ⋙ Fam.predFunctor φ hφ)).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨e, he⟩ I hI
    let X : IntervalFam.{0} J := ULift.up ⟨1, fun _ => ⟨I, hI⟩⟩
    obtain ⟨h1, hm⟩ := he X
    have h0 : (e.hom.app X).1 (0 : Fin 1) = some (0 : Fin 1) :=
      (congrFun hm (0 : Fin 1)).trans (FinPtd.eqToHom_apply h1 (0 : Fin 1))
    have h0' : (e.inv.app X).1 (0 : Fin 1) = some (0 : Fin 1) :=
      (congrArg (fun o : Option (Fin 1) => o.bind (e.inv.app X).1) h0).symm.trans
        (congrArg (fun k => k.1 (0 : Fin 1)) (e.hom_inv_id_app X))
    exact ⟨(e.inv.app X).2 (0 : Fin 1) (0 : Fin 1) h0', (e.hom.app X).2 (0 : Fin 1) (0 : Fin 1) h0⟩
  · have h' : ∀ (X : IntervalFam.{0} J) i, φ (X.mem i) ↔ v (X.colours.colour i) := fun X i =>
      h _ (X.down.2 i).2
    exact ⟨NatIso.ofComponents (fun X =>
      { hom := ⟨some, fun i j hij hi => Option.some.inj hij ▸ (h' X i).2 hi⟩
        inv := ⟨some, fun i j hij hi => Option.some.inj hij ▸ (h' X i).1 hi⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }) fun f => Subtype.ext (funext fun i => Option.bind_fun_some _),
      fun X => ⟨rfl, rfl⟩⟩

/-- In truth values the map of a property is the algebra on `J` of three truth values exactly when
it is an algebra on `J` whose value on a basic interval is the truth value at the colour. -/
theorem isAlgebraOf_truthFunctor_iff {J : Set ℝ} (v : Colour → Prop) (hv : ∀ c, v .M → v c)
    (φ : Set ℝ → Prop) (hφ : ∀ ⦃U W : Set ℝ⦄, U ⊆ W → φ U → φ W) :
    IsAlgebraOf J PropFam.proj.{1} (nerveMap (truthFunctor v hv)) (ofPred φ hφ) ↔
      IsAlgebra J PropFam.proj.{1} (ofPred φ hφ) ∧
        ∀ I, IsBasic J I → (φ I ↔ v (IntervalFam.colour J I)) :=
  ⟨fun h => ⟨⟨inferInstance, h.2.1, h.2.2.1⟩,
      (areNaturallyEquivalentOver_truthFunctor_iff v hv φ hφ).1 h.2.2.2⟩,
    fun h => ⟨isOperadMap_truthFunctor v hv, h.1.2.1, h.1.2.2,
      (areNaturallyEquivalentOver_truthFunctor_iff v hv φ hφ).2 h.2⟩⟩

/-- "`-1 ∈ U`" on `[-1, 1]` is the algebra of the value "true" at `L` and "false" at `M` and `R`. -/
theorem isAlgebraOf_left :
    IsAlgebraOf (Icc (-1 : ℝ) 1) PropFam.proj.{1}
      (nerveMap (truthFunctor (· = Colour.L) fun _ h => absurd h (by decide)))
      (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) :=
  (isAlgebraOf_truthFunctor_iff _ _ _ _).2 ⟨isAlgebra_ofPred_left, fun I _ =>
    ⟨fun h => colour_eq_L_iff.2 ⟨-1, h, isLeast_Icc (by norm_num)⟩, fun h => by
      obtain ⟨x, hx, hx'⟩ := colour_eq_L_iff.1 h
      exact hx'.unique (isLeast_Icc (by norm_num)) ▸ hx⟩⟩

/-- "`1 ∈ U`" on `[-1, 1]` is the algebra of the value "true" at `R` and "false" at `M` and `L`. -/
theorem isAlgebraOf_right :
    IsAlgebraOf (Icc (-1 : ℝ) 1) PropFam.proj.{1}
      (nerveMap (truthFunctor (· = Colour.R) fun _ h => absurd h (by decide)))
      (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU) :=
  (isAlgebraOf_truthFunctor_iff _ _ _ _).2 ⟨isAlgebra_ofPred_right, fun I hI =>
    ⟨fun h => (colour_eq_R_iff hI).2 ⟨1, h, isGreatest_Icc (by norm_num)⟩, fun h => by
      obtain ⟨x, hx, hx'⟩ := (colour_eq_R_iff hI).1 h
      exact hx'.unique (isGreatest_Icc (by norm_num)) ▸ hx⟩⟩

/-- "`1 ∈ U`" on `[-1, 1]` is not the algebra of the value "true" at `L` and "false" at `M` and `R`:
the two ends are told apart. -/
theorem not_isAlgebraOf_right :
    ¬ IsAlgebraOf (Icc (-1 : ℝ) 1) PropFam.proj.{1}
      (nerveMap (truthFunctor (· = Colour.L) fun _ h => absurd h (by decide)))
      (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU) := fun h => by
  have hI : IsBasic (Icc (-1 : ℝ) 1) (Ico (-1) 1) :=
    isBasic_Icc_iff.2 (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩)
  exact lt_irrefl _ ((((isAlgebraOf_truthFunctor_iff _ _ _ _).1 h).2 _ hI).2
    (colour_eq_L_iff.2 ⟨-1, ⟨le_rfl, by norm_num⟩, isLeast_Icc (by norm_num)⟩)).2

/-- The values on basic intervals do not suffice.  "`-1 ∈ U` and `1 ∈ U`" on `[-1, 1]` is locally
constant, and on basic intervals it is naturally equivalent to the algebra "false", whose algebra it
is not: it does not take the disjoint union of `[-1, 0)` and `(0, 1]` to the disjunction. -/
theorem not_isAlgebraOf_both :
    IsLocallyConstant (Icc (-1 : ℝ) 1)
        (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U) fun _ _ h hU => ⟨h hU.1, h hU.2⟩) ∧
      AreNaturallyEquivalentOver PropFam.proj.{1}
        (nerveMap (IntervalFam.toOperators (Icc (-1 : ℝ) 1)) ≫
          nerveMap (truthFunctor (fun _ => False) fun _ h => h))
        (IntervalFam.discs (Icc (-1 : ℝ) 1) ≫ ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U)
          fun _ _ h hU => ⟨h hU.1, h hU.2⟩) ∧
      ¬ IsAlgebraOf (Icc (-1 : ℝ) 1) PropFam.proj.{1}
        (nerveMap (truthFunctor (fun _ => False) fun _ h => h))
        (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U)
          fun _ _ h hU => ⟨h hU.1, h hU.2⟩) := by
  refine ⟨?_, (areNaturallyEquivalentOver_truthFunctor_iff _ _ _ _).2 fun I hI => ?_, fun h => ?_⟩
  · exact (IntervalLocallyConstantSanity.isLocallyConstant_ofPred_iff _ _).2 fun U U' h hU =>
      ⟨((isAlgebra_ofPred_iff _ _).1 isAlgebra_ofPred_left).2 U U' h hU.1,
        ((isAlgebra_ofPred_iff _ _).1 isAlgebra_ofPred_right).2 U U' h hU.2⟩
  · refine iff_of_false (fun h => ?_) id
    have hL := colour_eq_L_iff.2 ⟨-1, h.1, isLeast_Icc (by norm_num : (-1 : ℝ) ≤ 1)⟩
    have hR := (colour_eq_R_iff hI).2 ⟨1, h.2, isGreatest_Icc (by norm_num)⟩
    exact absurd (hL.symm.trans hR) (by decide)
  · have hB : ∀ i : Fin 2, IsBasic (Icc (-1 : ℝ) 1) (![Ico (-1) 0, Ioc 0 1] i) := fun i => by
      fin_cases i
      · exact isBasic_Icc_iff.2 (Or.inl ⟨0, by norm_num, by norm_num, rfl⟩)
      · exact isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨0, by norm_num, by norm_num, rfl⟩))
    have hd : Disjoint (Ico (-1 : ℝ) 0) (Ioc 0 1) :=
      disjoint_left.2 fun x hx hx' => hx.2.not_gt hx'.1
    have hp : Pairwise (Function.onFun Disjoint ![Ico (-1 : ℝ) 0, Ioc 0 1]) := fun i i' hne => by
      fin_cases i <;> fin_cases i'
      exacts [absurd rfl hne, hd, hd.symm, absurd rfl hne]
    obtain ⟨i, hi⟩ := exists_of_isSymMonFunctor_ofPred h.2.1 (fun i => (hB i).isDiscLike) hp
      ⟨mem_iUnion.2 ⟨0, le_rfl, by norm_num⟩, mem_iUnion.2 ⟨1, by norm_num, le_rfl⟩⟩
    fin_cases i
    · exact absurd hi.2.2 (by norm_num)
    · exact absurd hi.1.1 (by norm_num)

/-- A map that is an algebra only at the colour `M`.  Every colouring is sent to the family of the
values "false", and the elements coloured `M` that go to one coloured `L` or `R` are dropped. -/
def dropFunctor : Operators.{1} ⥤ PropFam.{1} where
  obj X := PropFam.of fun _ : Fin X.card => False
  map {X Y} f := ⟨fun i => (f.map i).filter fun j => X.colour i = Y.colour j, fun _ _ _ h => h⟩
  map_id X := Subtype.ext (funext fun i =>
    Option.filter_some_pos (p := fun j => X.colour i = X.colour j) (decide_eq_true rfl))
  map_comp {X Y Z} f g := Subtype.ext (funext fun i => Option.ext fun k => by
    change k ∈ ((f.map i).bind g.map).filter _ ↔
      k ∈ ((f.map i).filter _).bind fun j => (g.map j).filter _
    simp only [Option.mem_def, Option.filter_eq_some_iff, Option.bind_eq_some_iff,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j, hj, hk⟩, h⟩
      have h₁ : X.colour i = Y.colour j := (f.isMultimorphism j i (f.mem_fibre.2 hj)).1.elim
        (fun h₁ => (g.isMultimorphism k j (g.mem_fibre.2 hk)).1.elim (fun h₂ => h₁.trans h₂.symm)
          fun h₂ => h.trans h₂.symm) id
      exact ⟨j, ⟨hj, h₁⟩, hk, h₁.symm.trans h⟩
    · rintro ⟨j, ⟨hj, h₁⟩, hk, h₂⟩
      exact ⟨⟨j, hj, hk⟩, h₁.trans h₂⟩)

/-- All intervals of the line have the colour `M`, but `S` has to be an algebra at the three
colours: the map that drops elements is on the line naturally equivalent to the `E₁`-algebra
"false", which is not the algebra that it gives. -/
theorem not_isAlgebraOf_drop :
    IsE1Algebra PropFam.proj.{1} (ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h) ∧
      AreNaturallyEquivalentOver PropFam.proj.{1}
        (nerveMap (IntervalFam.toOperators univ) ≫ nerveMap dropFunctor)
        (IntervalFam.discs univ ≫ ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h) ∧
      ¬ IsAlgebraOf univ PropFam.proj.{1} (nerveMap dropFunctor)
        (ofPred (fun _ : Set ℝ => False) fun _ _ _ h => h) := by
  refine ⟨(isAlgebra_ofPred_iff _ _).2 ⟨isSymMonFunctor_ofPred _ _ fun _ h => h.elim,
    fun _ _ _ h => h⟩, ?_, fun h => ?_⟩
  · have h : IntervalFam.toOperators univ ⋙ dropFunctor = IntervalFam.toOperators univ ⋙
        truthFunctor (fun _ => False) fun _ h => h :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (Subtype.ext (funext
        fun i => Option.ext fun j => Option.filter_eq_some_iff.trans (and_iff_left_of_imp fun _ =>
          decide_eq_true ((colour_univ _).trans (colour_univ _).symm))))
    exact (congrArg (fun F => AreNaturallyEquivalentOver PropFam.proj.{1} (nerveMap F) _) h).mpr
      ((areNaturallyEquivalentOver_truthFunctor_iff (fun _ => False) (fun _ h => h)
        (fun _ => False) fun _ _ _ h => h).2 fun _ _ => Iff.rfl)
  · let f : Operators.of.{1} (fun _ : Fin 1 => Colour.M) ⟶ .of fun _ : Fin 1 => Colour.L :=
      ⟨(some, fun j => [j]), fun j => ⟨List.nodup_singleton _,
        fun i => by rw [List.mem_singleton, Option.some_inj],
        fun i _ => ⟨.inl rfl, (by decide : Colour.M ≠ Colour.L).elim,
          (by decide : Colour.M ≠ Colour.R).elim⟩⟩⟩
    obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1
      ((nerveMap_app_mk₁ (dropFunctor ⋙ PropFam.index) f).symm.trans
        ((congrArg (fun F => F.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h.1.1).trans
          (nerveMap_app_mk₁ Operators.forget f)))
    exact nomatch (congrFun h' (0 : Fin 1) : (none : Option (Fin 1)) = some 0)

end TruthValues

/-! ### Monoids with a pointed set at each side -/

/-- In sets with the cartesian product let a monoid `A` act from the right on a pointed set `P` and
from the left on a pointed set `Q`.  On `J` they give an algebra with the value `A` on the basic
intervals coloured `M`, the value `P` on those coloured `L` and the value `Q` on those coloured `R`.
The inclusion of several basic intervals in one is sent to the product in their order along `J`: to
the product of `A` and the two actions. -/
theorem exists_isAlgebraOf_triples {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q]
    (p₀ : P) (q₀ : Q) (J : Set ℝ) :
    ∃ (F : Fam.{0} J ⥤ TypeProd) (e : ∀ I : {I : Set ℝ // IsBasic J I},
        (TypeProd.noMember ⟶ F.obj (Fam.single I.2.isDiscLike)) ≃
          AssocRL.Triples.Value A P Q (IntervalFam.colour J I)),
      IsAlgebraOf J TypeProd.proj (nerveMap (AssocRL.Triples.functor (A := A) p₀ q₀)) (nerveMap F) ∧
      ∀ (X : Fam.{0} J) (hX : ∀ i, IsBasic J (X.mem i)) (I : {I : Set ℝ // IsBasic J I})
        (f : X ⟶ Fam.single I.2.isDiscLike), (∀ i, f.down.1 i = some 0) →
        (∀ i j, i < j → ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y) →
        ∀ p, e I (p ≫ F.map f) = AssocRL.Triples.product p₀ q₀
          (List.ofFn fun i => ⟨_, e ⟨X.mem i, hX i⟩ (p ≫ F.map (toMember X i))⟩)
            (IntervalFam.colour J I) :=
  IntervalAlgebra.exists_isAlgebraOf_triples p₀ q₀ J

/-- The algebra on `J` of an augmented algebra, a monoid `A` with a module of one element at each
side, has the value `A` on the basic intervals coloured `M` and one element on the others. -/
theorem exists_isAlgebraOf_augmented (A : Type) [Monoid A] (J : Set ℝ) :
    ∃ F : Fam.{0} J ⥤ TypeProd, IsAlgebraOf J TypeProd.proj
        (nerveMap (AssocRL.Triples.functor (A := A) PUnit.unit PUnit.unit)) (nerveMap F) ∧
      ∀ I (hI : IsBasic J I),
        (IntervalFam.colour J I = .M →
          Nonempty ((TypeProd.noMember ⟶ F.obj (Fam.single hI.isDiscLike)) ≃ A)) ∧
        (IntervalFam.colour J I ≠ .M →
          Nonempty ((TypeProd.noMember ⟶ F.obj (Fam.single hI.isDiscLike)) ≃ Unit)) := by
  obtain ⟨F, e, hF, -⟩ := exists_isAlgebraOf_triples (A := A) PUnit.unit PUnit.unit J
  refine ⟨F, hF, fun I hI => ?_⟩
  have e' := e ⟨I, hI⟩
  cases h : IntervalFam.colour J I <;> rw [h] at e'
  exacts [⟨fun _ => ⟨e'⟩, fun h => absurd rfl h⟩, ⟨fun h => absurd h (by decide), fun _ => ⟨e'⟩⟩,
    ⟨fun h => absurd h (by decide), fun _ => ⟨e'⟩⟩]

/-! ### First labels -/

/-- The set `Option S`, for a set `S` of labels, with the product that keeps the first factor that
is not `none`, is a monoid, and a module over itself at each side.  On `J` it gives the labellings
of the components of disc-like open subsets, with the product along `J`. -/
theorem isAlgebraOf_firstLabel (S : Type) (J : Set ℝ) :
    IsAlgebraOf J TypeProd.proj (nerveMap (AssocRL.firstLabels S)) (firstLabel S J) :=
  IntervalAlgebra.isAlgebraOf_firstLabel S J

/-- With two labels, the opposite monoid, with `L` and `R` exchanged, does not give the labellings
of components with the product along `[-1, 1]`: the order of the factors matters. -/
theorem not_isAlgebraOf_firstLabel_reverse :
    ¬ IsAlgebraOf (Icc (-1 : ℝ) 1) TypeProd.proj
      (nerveMap (AssocRL.Operators.reverse ⋙ AssocRL.firstLabels Bool))
      (firstLabel Bool (Icc (-1) 1)) :=
  not_isAlgebraOf_reverse Ioo_subset_Icc_self

end ModulePairsSanity

end ComparisonTheorems.IntervalAlgebra
