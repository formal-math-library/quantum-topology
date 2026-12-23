import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.BoundaryExtension
import Canon.Lemmas.DerivedGeometry.Laft.CocycleAlgebra

/-!
# The homotopy groups of the cocycle algebras

A map from the sphere of dimension `m` to the space of elements of the algebra of cocycles sees
only the degrees up to `m`.  When all allowed degrees are below `m` it extends to the simplex, so
it is null; when `m` is allowed, the indicator of one face is a map that does not extend.  Hence
the algebra bounded by `b` has no homotopy above `b`, has some in every degree from `1` to `b`,
and the projections to lower bounds are bijective up to that bound.

## Main results

* `DerivedGeometry.CocycleAlgebra.subsingleton_homotopyGroup`: nothing above the bound.
* `DerivedGeometry.CocycleAlgebra.not_subsingleton_homotopyGroup`: something up to the bound.
* `DerivedGeometry.CocycleAlgebra.bijective_homotopyGroupMap`: the projections.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

section Chains

variable {k : Type u} [CommRing k]

/-- The simplex of animated algebras of a chain of simplicial algebras. -/
abbrev simplicialSimplex {m : SimplexCategoryᵒᵖ}
    (x : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}).obj m) :
    (animatedAlgebras k).obj m :=
  (animatedAlgebras.ofSimplicialAlgebraFunctor k).app m x

/-- A face of the simplex of a chain of simplicial algebras is that of the face of the chain. -/
theorem δ_simplicialSimplex {n : ℕ} (i : Fin (n + 2))
    (x : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋n + 1⦌) :
    (animatedAlgebras k).δ i (simplicialSimplex x) =
      simplicialSimplex ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}).δ i x) :=
  (SSet.δ_naturality_apply (animatedAlgebras.ofSimplicialAlgebraFunctor k) i x).symm

/-- The spaces of tuples along a chain of simplicial algebras. -/
abbrev chainTuples {m : ℕ} (x : ComposableArrows (SimplicialObject (CommAlgCat.{u} k)) m) :
    Fin (m + 1) × (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u} :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ AsSmall.up) (CategoryTheory.Prod.fst _ _ ⋙ x) ⋙
    simplicialPointsPair k

/-- The values of an invariant along a chain of simplicial algebras are its values on the
tuples. -/
theorem valuesFunctor_simplicial {P : InfinityCat.Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}).obj m) :
    valuesFunctor hP (simplexValues (simplicialSimplex x)) = chainTuples x ⋙ P := by
  have h : uncurry (SSet.yonedaEquiv.symm (simplicialSimplex x).1) =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm x) ≫ simplicialPointsMap k := by
    change uncurry (SSet.yonedaEquiv.symm ((curry (simplicialPointsMap k)).app m x)) = _
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry]
  refine Eq.trans (congrArg FunctorNerve.functorOfMap ?_)
    (FunctorNerve.functorOfMap_mapOfFunctor (chainTuples x ⋙ P))
  rw [simplexValues, h]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine (CoherentNerve.toNerveApp_ofOrderFunctor hP d.unop.len _).trans ?_
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => HEq.rfl

/-- The space at an object along a chain of simplicial algebras is its space of tuples. -/
theorem kanObj_simplicial {m : SimplexCategoryᵒᵖ}
    (x : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}).obj m)
    (iR : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ) :
    kanObj (simplexValues (simplicialSimplex x)) iR = (chainTuples x).obj iR := by
  have h : uncurry (SSet.yonedaEquiv.symm (simplicialSimplex x).1) =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm x) ≫ simplicialPointsMap k := by
    change uncurry (SSet.yonedaEquiv.symm ((curry (simplicialPointsMap k)).app m x)) = _
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry]
  rw [simplexValues, h]
  rfl

/-- A property of a map transfers along an equality of functors. -/
theorem property_map_of_eq {J : Type*} [Category J] {F G : J ⥤ Type u} (e : F = G)
    (Q : ∀ {α β : Type u}, (α → β) → Prop) {a b : J} (f : a ⟶ b) (h : Q (G.map f : _ → _)) :
    Q (F.map f : _ → _) := by
  subst e
  exact h

namespace animatedAlgebras

variable {n : ℕ} {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m) (i : Fin (m.unop.len + 1))

/-- A homotopy group vanishes exactly when evaluation of classes of spheres is injective. -/
theorem subsingleton_homotopyGroup_iff_injective (n : ℕ) :
    Subsingleton (homotopyGroup n σ i) ↔
      Function.Injective (evaluateClass (basePoint.{u} n)
        (X := (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj)) := by
  let f := ((sphereEvaluation n σ).app i).hom
  change Subsingleton (RingHom.ker f) ↔ Function.Injective f
  rw [RingHom.injective_iff_ker_eq_bot]
  exact ⟨fun _ => Submodule.eq_bot_of_subsingleton, fun h => h ▸ inferInstance⟩

/-- Evaluation at the base point undoes constant classes. -/
theorem sphereEvaluation_sphereConstants (n : ℕ) (a : (piZeroChain σ).obj i) :
    ((sphereEvaluation n σ).app i).hom (((sphereConstants n σ).app i).hom a) = a := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective
    (X := (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj) a
  exact (evaluateClass_classOf (basePoint.{u} n) (SSet.const x)).trans
    (congrArg π₀.mk (const_app_zero x _))

/-- A map that is bijective on all classes of maps from the sphere is bijective on the homotopy
group. -/
theorem bijective_homotopyGroupMap_of_bijective (n : ℕ) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hb : Function.Bijective ((sphereClasses n σ).map (homOfLE h)).hom) :
    Function.Bijective (homotopyGroupMap n σ h) := by
  refine ⟨fun x y e => Subtype.ext (hb.1 (congrArg Subtype.val e)), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hb.2 y.1
  refine ⟨⟨x, RingHom.mem_ker.2 ?_⟩, Subtype.ext hx⟩
  let a := ((sphereEvaluation n σ).app i).hom x
  have ha : ((piZeroChain σ).map (homOfLE h)).hom a = 0 := by
    refine ((congrArg (fun g => g.hom x) ((sphereEvaluation n σ).naturality (homOfLE h))).symm.trans
      ?_)
    exact (congrArg ((sphereEvaluation n σ).app j).hom hx).trans y.2
  have hc : ((sphereConstants n σ).app i).hom a = 0 := hb.1 <| by
    refine ((congrArg (fun g => g.hom a) ((sphereConstants n σ).naturality (homOfLE h))).symm.trans
      ?_).trans (map_zero ((sphereClasses n σ).map (homOfLE h)).hom).symm
    exact (congrArg ((sphereConstants n σ).app j).hom ha).trans
      (map_zero ((sphereConstants n σ).app j).hom)
  change a = 0
  rw [← sphereEvaluation_sphereConstants σ i n a, hc, map_zero]

end animatedAlgebras

end Chains

namespace CocycleAlgebra

open animatedAlgebras

/-- The space of elements of the algebra bounded by `b`. -/
abbrev space (b : ℕ∞) : InfinityCat.Kan.{0} :=
  ((simplicialPoints F₂).obj (algebra b)).obj (op (⟨1⟩ : PolynomialAlgebraCat F₂))

/-- The map of spaces that cuts down the degrees. -/
abbrev spaceTruncate (b b' : ℕ∞) : (space b).obj ⟶ (space b').obj :=
  (((simplicialPoints F₂).map (truncate b b')).app (op (⟨1⟩ : PolynomialAlgebraCat F₂))).hom

/-- The cocycle of an element. -/
def snd {b : ℕ∞} {d : SimplexCategoryᵒᵖ} (v : (space b).obj.obj d) :
    Finset (Fin (d.unop.len + 1)) → F₂ :=
  (show TrivSqZeroExt F₂ (cocycles b d.unop.len) from
    (show Fin 1 → (algebra b).obj d from v) 0).snd.1

/-- The scalar of an element. -/
def fst {b : ℕ∞} {d : SimplexCategoryᵒᵖ} (v : (space b).obj.obj d) : F₂ :=
  (show TrivSqZeroExt F₂ (cocycles b d.unop.len) from
    (show Fin 1 → (algebra b).obj d from v) 0).fst

/-- An element is its scalar and its cocycle. -/
theorem ext {b : ℕ∞} {d : SimplexCategoryᵒᵖ} {v w : (space b).obj.obj d} (h₁ : fst v = fst w)
    (h₂ : ∀ s, snd v s = snd w s) : v = w := by
  refine funext fun (i : Fin 1) => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact TrivSqZeroExt.ext h₁ (Subtype.ext (funext h₂))

variable {b b' : ℕ∞}

/-- A restricted element. -/
theorem snd_map {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (v : (space b).obj.obj d) :
    snd ((space b).obj.map θ v) = restrict θ.unop.toOrderHom (snd v) :=
  congrArg Subtype.val (TrivSqZeroExt.snd_map (restrictLinear θ.unop.toOrderHom) _)

/-- The scalar of a restricted element. -/
theorem fst_map {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (v : (space b).obj.obj d) :
    fst ((space b).obj.map θ v) = fst v :=
  TrivSqZeroExt.fst_map (restrictLinear θ.unop.toOrderHom) _

/-- An element cut down. -/
theorem snd_truncate {d : SimplexCategoryᵒᵖ} (v : (space b).obj.obj d)
    (s : Finset (Fin (d.unop.len + 1))) :
    snd ((spaceTruncate b b').app d v) s = if Allowed b' s.card then snd v s else 0 :=
  congrArg (fun w : cocycles b' d.unop.len => w.1 s)
    (TrivSqZeroExt.snd_map (truncateLinear b b' d.unop.len) _)

/-- The scalar of an element cut down. -/
theorem fst_truncate {d : SimplexCategoryᵒᵖ} (v : (space b).obj.obj d) :
    fst ((spaceTruncate b b').app d v) = fst v :=
  TrivSqZeroExt.fst_map (truncateLinear b b' d.unop.len) _

/-- The cocycle of an element vanishes outside the allowed degrees. -/
theorem snd_eq_zero {d : SimplexCategoryᵒᵖ} (v : (space b).obj.obj d)
    {s : Finset (Fin (d.unop.len + 1))} (h : ¬Allowed b s.card) : snd v s = 0 :=
  (show TrivSqZeroExt F₂ (cocycles b d.unop.len) from
    (show Fin 1 → (algebra b).obj d from v) 0).snd.2.1 s h

/-- The coboundary of the cocycle of an element vanishes. -/
theorem coboundary_snd {d : SimplexCategoryᵒᵖ} (v : (space b).obj.obj d) :
    coboundary (snd v) = 0 :=
  (show TrivSqZeroExt F₂ (cocycles b d.unop.len) from
    (show Fin 1 → (algebra b).obj d from v) 0).snd.2.2

/-- Maps to the space agree when their scalars and cocycles do. -/
theorem hom_ext {K : SSet.{0}} {g g' : K ⟶ (space b).obj}
    (h₁ : ∀ d (x : K.obj d), fst (g.app d x) = fst (g'.app d x))
    (h₂ : ∀ d (x : K.obj d) s, snd (g.app d x) s = snd (g'.app d x) s) : g = g' :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ext (h₁ d x) (h₂ d x)

section Sphere

variable {m : ℕ}

/-- A map from the sphere of dimension `m` has no cocycle on more than `m + 1` vertices. -/
theorem snd_eq_zero_of_card (g : sphere.{0} m ⟶ (space b).obj) {d : SimplexCategoryᵒᵖ}
    (x : (sphere.{0} m).obj d) {s : Finset (Fin (d.unop.len + 1))} (hs : m + 1 < s.card) :
    snd (g.app d x) s = 0 := by
  obtain ⟨j, q, rfl⟩ := exists_map_boundaryFace x
  rw [NatTrans.naturality_apply, snd_map, restrict, if_neg]
  intro h
  have := Finset.card_le_univ (s.image q.unop.toOrderHom)
  simp at this
  omega

/-- A map from the sphere of dimension `m` is determined by its part of degree at most `m`. -/
theorem comp_truncate_section (hm : (m : ℕ∞) ≤ b') (g : sphere.{0} m ⟶ (space b).obj) :
    g ≫ spaceTruncate b b' ≫ spaceTruncate b' b = g := by
  refine hom_ext (fun d x => ?_) fun d x s => ?_
  · exact (fst_truncate _).trans (fst_truncate _)
  · refine (snd_truncate _ s).trans ?_
    by_cases hb : Allowed b s.card
    · rw [if_pos hb]
      refine (snd_truncate (b := b) (b' := b') _ s).trans ?_
      by_cases hb' : Allowed b' s.card
      · rw [if_pos hb']
        rfl
      · rw [if_neg hb']
        refine (snd_eq_zero_of_card g x ?_).symm
        by_contra hc
        exact hb' ⟨hb.1, le_trans (Nat.cast_le.2 (by omega : s.card - 1 ≤ m)) hm⟩
    · rw [if_neg hb]
      exact (snd_eq_zero _ hb).symm

/-- The face of the simplex spanned by a proper nonempty set of vertices, in the sphere. -/
def facet (S : Finset (Fin (m + 2))) {c : ℕ} (hc : S.card = c + 1) (hS : c + 1 < m + 2) :
    (sphere.{0} m) _⦋c⦌ :=
  ⟨stdSimplex.objMk (S.orderEmbOfFin hc).toOrderHom, fun h => by
    have := Fintype.card_le_of_surjective _ h
    simp at this
    omega⟩

/-- The value that a map from the sphere puts on a proper set of vertices. -/
def faceValue (g : sphere.{0} m ⟶ (space b).obj) (S : Finset (Fin (m + 2))) : F₂ :=
  if h : 1 ≤ S.card ∧ S.card < m + 2 then
    snd (g.app _ (facet S (c := S.card - 1) (by omega) (by omega))) Finset.univ
  else 0

/-- At any simplex of the sphere the cocycle is the restriction of the values on the faces. -/
theorem snd_eq_faceValue (g : sphere.{0} m ⟶ (space b).obj) {d : SimplexCategoryᵒᵖ}
    (y : (sphere.{0} m).obj d) (s : Finset (Fin (d.unop.len + 1)))
    (hi : (s.image (stdSimplex.asOrderHom y.1)).card = s.card) :
    snd (g.app d y) s = faceValue g (s.image (stdSimplex.asOrderHom y.1)) := by
  by_cases hb : Allowed b s.card
  swap
  · rw [snd_eq_zero _ hb, faceValue]
    split_ifs with h
    · have e : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (hi ▸ h.1)
      exact (snd_eq_zero _ fun hc => hb (by simpa [hi, e] using hc)).symm
    · rfl
  have hlt : (s.image (stdSimplex.asOrderHom y.1)).card < m + 2 := by
    by_contra hc
    refine y.2 fun j => ?_
    have hu : s.image (stdSimplex.asOrderHom y.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simp; omega))
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_univ j)
    exact ⟨t, ht⟩
  rw [faceValue, dif_pos ⟨by rw [hi]; exact le_trans one_le_two hb.1, hlt⟩]
  have hc : s.card = (s.image (stdSimplex.asOrderHom y.1)).card - 1 + 1 := by
    have := hb.1; omega
  let φ : ⦋(s.image (stdSimplex.asOrderHom y.1)).card - 1⦌ ⟶ d.unop :=
    SimplexCategory.Hom.mk (s.orderEmbOfFin hc).toOrderHom
  have hy : facet (s.image (stdSimplex.asOrderHom y.1))
      (c := (s.image (stdSimplex.asOrderHom y.1)).card - 1) (by omega) (by omega) =
      (sphere.{0} m).map φ.op y := by
    refine Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ ?_)))
    have hinj : Set.InjOn (stdSimplex.asOrderHom y.1) s := Finset.card_image_iff.1 hi
    refine (Finset.orderEmbOfFin_unique
      (by omega : (s.image (stdSimplex.asOrderHom y.1)).card =
        (s.image (stdSimplex.asOrderHom y.1)).card - 1 + 1) (f := fun t => stdSimplex.asOrderHom y.1
      (s.orderEmbOfFin hc t)) (fun t => Finset.mem_image_of_mem _ (s.orderEmbOfFin_mem hc t))
      fun a a' h => ?_).symm
    refine lt_of_le_of_ne ((stdSimplex.asOrderHom y.1).monotone
      ((s.orderEmbOfFin hc).monotone h.le)) fun e => h.ne ?_
    exact (s.orderEmbOfFin hc).injective
      (hinj (s.orderEmbOfFin_mem hc a) (s.orderEmbOfFin_mem hc a') e)
  rw [hy, NatTrans.naturality_apply, snd_map, restrict, if_pos]
  · exact congrArg (snd (g.app d y)) (s.image_orderEmbOfFin_univ hc).symm
  · exact Finset.card_image_of_injective _ (s.orderEmbOfFin hc).injective

/-- The values on the faces are a cocycle when the degrees are below the dimension. -/
theorem faceValue_mem (hm : b < (m : ℕ∞)) (g : sphere.{0} m ⟶ (space b).obj) :
    faceValue g ∈ cocycles b (m + 1) := by
  have hsupp : ∀ S : Finset (Fin (m + 2)), ¬Allowed b S.card → faceValue g S = 0 := fun S hS => by
    rw [faceValue]
    split_ifs with h
    · exact snd_eq_zero _ fun hc => hS (by simpa [Nat.sub_add_cancel h.1] using hc)
    · rfl
  refine ⟨hsupp, funext fun S => ?_⟩
  by_cases hb : Allowed b (S.card - 1)
  swap
  · exact Finset.sum_eq_zero fun x hx => hsupp _ (by rwa [Finset.card_erase_of_mem hx])
  have hlt : S.card - 1 - 1 < m := Nat.cast_lt.1 (lt_of_le_of_lt hb.2 hm)
  have h2 := hb.1
  let y := facet (m := m) S (c := S.card - 1) (by omega) (by omega)
  have hy : (Finset.univ : Finset (Fin (S.card - 1 + 1))).image (stdSimplex.asOrderHom y.1) = S :=
    Finset.image_orderEmbOfFin_univ S (by omega)
  have h := congrFun (coboundary_snd (g.app _ y)) Finset.univ
  have hinj : Function.Injective (stdSimplex.asOrderHom y.1) :=
    (S.orderEmbOfFin (k := S.card - 1 + 1) (by omega)).injective
  refine Eq.trans ?_ h
  unfold coboundary
  conv_lhs => rw [← hy, Finset.sum_image fun a _ a' _ e => hinj e]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [snd_eq_faceValue g y (Finset.univ.erase t) (Finset.card_image_of_injective _ hinj),
    Finset.image_erase hinj, hy]

/-- The scalar of a map from a sphere of positive dimension is constant. -/
theorem fst_eq_base (hm : 1 ≤ m) (g : sphere.{0} m ⟶ (space b).obj) {d : SimplexCategoryᵒᵖ}
    (x : (sphere.{0} m).obj d) : fst (g.app d x) = fst (g.app _ (basePoint m)) := by
  let φ : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop 0
  have h0 : fst (g.app d x) = fst (g.app _ ((sphere.{0} m).map φ.op x)) := by
    rw [NatTrans.naturality_apply, fst_map]
  rw [h0]
  generalize (sphere.{0} m).map φ.op x = v
  by_cases hv : stdSimplex.asOrderHom v.1 0 = 0
  · refine congrArg (fun w => fst (g.app _ w)) (Subtype.ext
      (stdSimplex.obj₀Equiv.injective ?_))
    exact hv
  let S : Finset (Fin (m + 2)) := {0, stdSimplex.asOrderHom v.1 0}
  have hS : S.card = 1 + 1 := Finset.card_pair (Ne.symm hv)
  let e : (sphere.{0} m) _⦋1⦌ := facet S hS (by omega)
  have h₁ : (sphere.{0} m).δ 1 e = basePoint m := by
    refine Subtype.ext (stdSimplex.obj₀Equiv.injective ?_)
    change S.orderEmbOfFin hS 0 = 0
    refine (Finset.orderEmbOfFin_zero hS (by norm_num : 0 < 1 + 1)).trans ?_
    exact le_antisymm (Finset.min'_le _ _ (by simp [S])) (Fin.zero_le _)
  have h₀ : (sphere.{0} m).δ 0 e = v := by
    refine Subtype.ext (stdSimplex.obj₀Equiv.injective ?_)
    change S.orderEmbOfFin hS (Fin.last 1) = stdSimplex.asOrderHom v.1 0
    have hl := Finset.orderEmbOfFin_last hS (by norm_num : 0 < 1 + 1)
    refine Eq.trans (congrArg _ (Fin.ext rfl)) (hl.trans ?_)
    refine le_antisymm (Finset.max'_le _ _ _ fun a ha => ?_) (Finset.le_max' _ _ (by simp [S]))
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact Fin.zero_le _
    · exact le_of_eq (Finset.mem_singleton.1 ha)
  calc fst (g.app _ v) = fst (g.app _ e) := by
        rw [← h₀]; exact (congrArg fst (NatTrans.naturality_apply g _ e)).trans (fst_map _ _)
    _ = fst (g.app _ (basePoint m)) := by
        rw [← h₁]; exact ((congrArg fst (NatTrans.naturality_apply g _ e)).trans (fst_map _ _)).symm

/-- When all degrees are below the dimension, a map from the sphere extends to the simplex. -/
theorem extendsToSimplex (hm : b < (m : ℕ∞)) (g : sphere.{0} m ⟶ (space b).obj) :
    ExtendsToSimplex g := by
  have h1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact not_lt_bot hm
  let u : (space b).obj _⦋m + 1⦌ := fun _ : Fin 1 =>
    (TrivSqZeroExt.inl (fst (g.app _ (basePoint m))) + TrivSqZeroExt.inr ⟨_, faceValue_mem hm g⟩ :
      TrivSqZeroExt F₂ (cocycles b (m + 1)))
  have hf : fst u = fst (g.app _ (basePoint m)) := by
    change _ + (0 : F₂) = _
    exact add_zero _
  have hs : snd u = faceValue g := by
    refine congrArg Subtype.val (show (0 : cocycles b (m + 1)) + ⟨_, faceValue_mem hm g⟩ = _ from
      zero_add _)
  refine ⟨yonedaEquiv.symm u, hom_ext (fun d x => ?_) fun d x s => ?_⟩
  · rw [NatTrans.comp_app_apply, fst_eq_base h1 g x]
    exact (fst_map (stdSimplex.objEquiv x.1).op u).trans hf
  · rw [NatTrans.comp_app_apply]
    refine Eq.trans (congrFun (snd_map (stdSimplex.objEquiv x.1).op u) s) ?_
    rw [restrict, hs]
    change (if (s.image (stdSimplex.asOrderHom x.1)).card = s.card then _ else _) = _
    split_ifs with hi
    · exact (snd_eq_faceValue g x s hi).symm
    · obtain ⟨j, q, rfl⟩ := exists_map_boundaryFace x
      rw [NatTrans.naturality_apply, snd_map, restrict, if_neg]
      intro h
      refine hi ?_
      change (s.image ((stdSimplex.asOrderHom (boundaryFace.{0} m j).1) ∘ q.unop.toOrderHom)).card = _
      rw [← Finset.image_image]
      exact (Finset.card_image_of_injective _
        (Fin.succAbove_right_injective : Function.Injective (Fin.succAbove j))).trans h

/-- The indicator of the face opposite the first vertex. -/
def faceIndicator (m : ℕ) (s : Finset (Fin (m + 2))) : F₂ :=
  if s = Finset.univ.erase 0 then 1 else 0

/-- The indicator is a cocycle on every simplex of the sphere, for an allowed degree. -/
theorem restrict_faceIndicator_mem (hb : Allowed b (m + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (sphere.{0} m).obj d) :
    restrict (stdSimplex.asOrderHom x.1) (faceIndicator m) ∈ cocycles b d.unop.len := by
  refine ⟨fun s hs => ?_, funext fun s => ?_⟩
  · unfold restrict faceIndicator
    split_ifs with h₁ h₂
    · exact absurd (by rw [← h₁, h₂, Finset.card_erase_of_mem (Finset.mem_univ _)]; simpa using hb) hs
    · rfl
    · rfl
  · rw [coboundary_restrict, restrict]
    split_ifs with h
    · refine Finset.sum_eq_zero fun z hz => if_neg fun hu => ?_
      refine x.2 fun j => ?_
      have hall : s.image (stdSimplex.asOrderHom x.1) = Finset.univ := by
        have hz0 : z = 0 := by
          by_contra hne
          have : z ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0 :=
            Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
          rw [← hu] at this
          exact (Finset.mem_erase.1 this).1 rfl
        subst hz0
        exact (Finset.insert_erase hz).symm.trans (by rw [hu, Finset.insert_erase (Finset.mem_univ _)])
      obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (hall ▸ Finset.mem_univ j)
      exact ⟨t, ht⟩
    · rfl

/-- The map from the sphere given by the indicator. -/
def sphereClass (hb : Allowed b (m + 1)) : sphere.{0} m ⟶ (space b).obj where
  app d := ↾fun x => fun _ : Fin 1 =>
    (TrivSqZeroExt.inr ⟨_, restrict_faceIndicator_mem hb x⟩ :
      TrivSqZeroExt F₂ (cocycles b d.unop.len))
  naturality d e θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun (_ : Fin 1) => ?_
    refine Eq.trans ?_ (TrivSqZeroExt.map_inr (restrictLinear θ.unop.toOrderHom)
      (⟨_, restrict_faceIndicator_mem hb x⟩ : cocycles b d.unop.len)).symm
    refine congrArg TrivSqZeroExt.inr (Subtype.ext ?_)
    exact restrict_comp (stdSimplex.asOrderHom x.1) θ.unop.toOrderHom (faceIndicator m)

/-- The indicator does not extend to the simplex. -/
theorem not_extendsToSimplex_sphereClass (hb : Allowed b (m + 1)) :
    ¬ ExtendsToSimplex (sphereClass hb) := by
  rintro ⟨G, hG⟩
  let u := yonedaEquiv G
  have hface : ∀ j : Fin (m + 2), snd u ((Finset.univ : Finset (Fin (m + 2))).erase j) =
      faceIndicator m ((Finset.univ : Finset (Fin (m + 2))).erase j) := fun j => by
    have h := congrArg (fun φ => φ.app (op ⦋m⦌) (boundaryFace m j)) hG
    simp only [NatTrans.comp_app_apply] at h
    have hu : G.app _ (boundaryFace m j).1 = (space b).obj.map (SimplexCategory.δ j).op u :=
      yonedaEquiv.symm_apply_apply G ▸ rfl
    have h' := congrArg (fun w => snd w Finset.univ) (hu.symm.trans h)
    have himg : (Finset.univ : Finset (Fin (m + 1))).image (Fin.succAbove j) =
        Finset.univ.erase j := by
      ext a
      simp
    refine Eq.trans ?_ (h'.trans ?_)
    · rw [snd_map, restrict]
      exact (congrArg (snd u) himg.symm).trans (if_pos (Finset.card_image_of_injective _
        (Fin.succAbove_right_injective : Function.Injective (Fin.succAbove j)))).symm
    · change restrict (Fin.succAbove j) (faceIndicator m) Finset.univ = _
      rw [restrict, if_pos (Finset.card_image_of_injective _ Fin.succAbove_right_injective), himg]
  have h := congrFun (coboundary_snd u) Finset.univ
  unfold coboundary at h
  rw [Finset.sum_congr rfl fun j _ => hface j, Finset.sum_eq_single (0 : Fin (m + 2))] at h
  · simp [faceIndicator] at h
  · intro j _ hj
    refine if_neg fun e => hj ?_
    have : j ∉ (Finset.univ : Finset (Fin (m + 2))).erase 0 := e ▸ Finset.notMem_erase j _
    by_contra hne
    exact this (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- Contraction of the simplex to its first vertex. -/
def simplexContraction (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app d := ↾fun p => stdSimplex.objMk
    { toFun := fun i => if stdSimplex.asOrderHom p.2 i = 0 then 0 else stdSimplex.asOrderHom p.1 i
      monotone' := fun i j hij => by
        have h2 := (stdSimplex.asOrderHom p.2).monotone hij
        dsimp only
        by_cases hi : stdSimplex.asOrderHom p.2 i = 0
        · rw [if_pos hi]; exact Fin.zero_le _
        · have hj : stdSimplex.asOrderHom p.2 j ≠ 0 := fun e => hi (le_antisymm (e ▸ h2) (Fin.zero_le _))
          rw [if_neg hi, if_neg hj]
          exact (stdSimplex.asOrderHom p.1).monotone hij }
  naturality _ _ _ := rfl

/-- A map from the sphere that extends to the simplex has the class of a constant map. -/
theorem classOf_eq_of_extends {X : SSet.{0}} {g : sphere.{0} m ⟶ X} (hg : ExtendsToSimplex g) :
    classOf (sphere.{0} m) g = constantClass (sphere.{0} m) (π₀.mk (g.app _ (basePoint m))) := by
  obtain ⟨G, rfl⟩ := hg
  let H := (∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).ι ▷ Δ[1] ≫ simplexContraction (m + 1) ≫ G
  have h₀ : ι₀ ≫ H = SSet.const (G.app _ (basePoint m).1) := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply G (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
    refine congrArg (G.app d) (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_))))
    rfl
  have h₁ : ι₁ ≫ H = (∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).ι ≫ G := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg (G.app d) (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_))))
    rfl
  change classOf _ _ = classOf _ (SSet.const _)
  let H' : SSet.Homotopy (SSet.const (G.app _ (basePoint m).1) : sphere.{0} m ⟶ X)
      ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).ι ≫ G) :=
    { h := H, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  exact (classOf_eq_of_homotopy _ H').symm

end Sphere

/-- Evaluation of classes is injective above the bound. -/
theorem injective_evaluateClass {m : ℕ} (hm : b < (m : ℕ∞)) (X : InfinityCat.Kan.{0})
    (hX : X = space b) :
    Function.Injective (evaluateClass (basePoint.{0} m) (X := X.obj)) := by
  subst hX
  intro c c' h
  obtain ⟨g, rfl⟩ := classOf_surjective _ c
  obtain ⟨g', rfl⟩ := classOf_surjective _ c'
  rw [evaluateClass_classOf, evaluateClass_classOf] at h
  rw [classOf_eq_of_extends (extendsToSimplex hm g), classOf_eq_of_extends (extendsToSimplex hm g'),
    h]

/-- Evaluation of classes is not injective in an allowed degree. -/
theorem not_injective_evaluateClass {m : ℕ} (hb : Allowed b (m + 1)) (X : InfinityCat.Kan.{0})
    (hX : X = space b) :
    ¬ Function.Injective (evaluateClass (basePoint.{0} m) (X := X.obj)) := by
  subst hX
  intro h
  have : SSet.KanComplex (space b).obj := (space b).property
  let g := sphereClass hb
  have hc : classOf _ g = classOf _ (SSet.const (g.app _ (basePoint m))) := h (by
    rw [evaluateClass_classOf, evaluateClass_classOf, const_app_zero])
  exact not_extendsToSimplex_sphereClass hb ((extendsToSimplex_iff_of_classOf_eq hc).2
    ⟨SSet.const (g.app _ (basePoint m)), SSet.comp_const _ _⟩)

variable {n : SimplexCategoryᵒᵖ}
  (x : (nerve (SimplicialObject (CommAlgCat.{0} F₂)) : SSet.{1}).obj n)
  (i : Fin (n.unop.len + 1))

/-- The space at one variable at a vertex of a chain. -/
theorem kanObj_eq_space
    (h : (x : ComposableArrows (SimplicialObject (CommAlgCat.{0} F₂)) n.unop.len).obj i =
      algebra b) :
    kanObj (simplexValues (simplicialSimplex x)) (i, op (⟨1⟩ : PolynomialAlgebraCat F₂)) =
      space b :=
  (kanObj_simplicial x _).trans (congrArg
    (fun B => ((simplicialPoints F₂).obj B).obj (op (⟨1⟩ : PolynomialAlgebraCat F₂))) h)

/-- There is no homotopy above the bound. -/
theorem subsingleton_homotopyGroup
    (h : (x : ComposableArrows (SimplicialObject (CommAlgCat.{0} F₂)) n.unop.len).obj i =
      algebra b) {m : ℕ} (hm : b < (m : ℕ∞)) :
    Subsingleton (homotopyGroup m (simplicialSimplex x) i) :=
  (subsingleton_homotopyGroup_iff_injective _ i m).2
    (injective_evaluateClass hm _ (kanObj_eq_space x i h))

/-- There is homotopy in every positive degree up to the bound. -/
theorem not_subsingleton_homotopyGroup
    (h : (x : ComposableArrows (SimplicialObject (CommAlgCat.{0} F₂)) n.unop.len).obj i =
      algebra b) {m : ℕ} (hm : 1 ≤ m) (hb : (m : ℕ∞) ≤ b) :
    ¬ Subsingleton (homotopyGroup m (simplicialSimplex x) i) := fun hs =>
  not_injective_evaluateClass ⟨by omega, by simpa using hb⟩ _ (kanObj_eq_space x i h)
    ((subsingleton_homotopyGroup_iff_injective _ i m).1 hs)

/-- Cutting down is bijective on the classes of maps from spheres of dimension within both
bounds. -/
theorem bijective_classMap_spaceTruncate {m : ℕ} (hm : (m : ℕ∞) ≤ b) (hm' : (m : ℕ∞) ≤ b') :
    Function.Bijective (classMap (sphere.{0} m) (spaceTruncate b b')) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨classMap (sphere.{0} m) (spaceTruncate b' b), fun c => ?_, fun c => ?_⟩
  · obtain ⟨g, rfl⟩ := classOf_surjective _ c
    rw [classMap_classOf, classMap_classOf]
    exact congrArg (classOf _) ((Category.assoc _ _ _).trans (comp_truncate_section hm' g))
  · obtain ⟨g, rfl⟩ := classOf_surjective _ c
    rw [classMap_classOf, classMap_classOf]
    exact congrArg (classOf _) ((Category.assoc _ _ _).trans (comp_truncate_section hm g))

/-- Along the projection to a lower bound the homotopy groups map bijectively up to that
bound. -/
theorem bijective_homotopyGroupMap {m : ℕ} (hm : (m : ℕ∞) ≤ b) (hm' : (m : ℕ∞) ≤ b') :
    Function.Bijective (homotopyGroupMap m
      (simplicialSimplex (m := op ⦋1⦌) (ComposableArrows.mk₁ (truncate b b')))
      (Fin.zero_le (1 : Fin 2))) := by
  refine bijective_homotopyGroupMap_of_bijective _ m _ ?_
  refine property_map_of_eq
    (valuesFunctor_simplicial (isProductInvariant_homotopyClassesFunctor (sphere.{0} m)).constant
      (m := op ⦋1⦌) (ComposableArrows.mk₁ (truncate b b')))
    (fun f => Function.Bijective f)
    (a := ((0 : Fin 2), op (⟨1⟩ : PolynomialAlgebraCat F₂)))
    (b := ((1 : Fin 2), op (⟨1⟩ : PolynomialAlgebraCat F₂)))
    ((homOfLE (Fin.zero_le 1), 𝟙 _)) ?_
  have e : (chainTuples (ComposableArrows.mk₁ (truncate b b'))).map
      (X := ((0 : Fin 2), op (⟨1⟩ : PolynomialAlgebraCat F₂)))
      (Y := ((1 : Fin 2), op (⟨1⟩ : PolynomialAlgebraCat F₂))) (homOfLE (Fin.zero_le 1), 𝟙 _) =
      ((simplicialPoints F₂).map (truncate b b')).app (op (⟨1⟩ : PolynomialAlgebraCat F₂)) := by
    simp [chainTuples, simplicialPointsPair]
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _)
    exact congr_app ((simplicialPoints F₂).flip.map_id _) (algebra b)
  change Function.Bijective ((homotopyClassesFunctor (sphere.{0} m)).map _)
  rw [e]
  exact bijective_classMap_spaceTruncate hm hm'

/-- The arrow of the shape of a tower from the cone point to the stage `n`. -/
abbrev towerArrow (n : ℕ) : (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋1⦌ :=
  ComposableArrows.mk₁ ((AsSmall.up (C := WithInitial ℕᵒᵖ)).map (WithInitial.homTo (op n)))

/-- The edge to the stage `n` of a diagram with given bounds is the projection to its bound. -/
theorem towerOf_app_edge {f : ℕ → ℕ∞} (hf : Monotone f) (n : ℕ) :
    (towerOf hf).app _ (towerArrow n) =
      simplicialSimplex (m := op ⦋1⦌) (ComposableArrows.mk₁ (truncate ⊤ (f n))) :=
  congrArg (fun x : (nerve (SimplicialObject (CommAlgCat.{0} F₂)) : SSet.{1}) _⦋1⦌ =>
      simplicialSimplex x)
    (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The target of the edge to the stage `n` has no homotopy above its bound. -/
theorem subsingleton_towerOf_target {f : ℕ → ℕ∞} (hf : Monotone f) (n : ℕ) {i : ℕ}
    (hi : f n < (i : ℕ∞)) : Subsingleton (homotopyGroup i
      ((animatedAlgebras F₂).δ 0 ((towerOf hf).app _ (towerArrow n))) (0 : Fin 1)) := by
  erw [towerOf_app_edge, δ_simplicialSimplex]
  exact subsingleton_homotopyGroup (b := f n) _ _ rfl hi

/-- The target of the edge to the stage `n` has homotopy up to its bound. -/
theorem not_subsingleton_towerOf_target {f : ℕ → ℕ∞} (hf : Monotone f) (n : ℕ) {i : ℕ}
    (hi : 1 ≤ i) (hin : (i : ℕ∞) ≤ f n) : ¬ Subsingleton (homotopyGroup i
      ((animatedAlgebras F₂).δ 0 ((towerOf hf).app _ (towerArrow n))) (0 : Fin 1)) := by
  erw [towerOf_app_edge, δ_simplicialSimplex]
  exact not_subsingleton_homotopyGroup (b := f n) _ _ rfl hi hin

/-- The edge to the stage `n` is bijective on homotopy up to its bound. -/
theorem bijective_towerOf_edge {f : ℕ → ℕ∞} (hf : Monotone f) (n : ℕ) {i : ℕ}
    (hi : (i : ℕ∞) ≤ f n) : Function.Bijective
      (homotopyGroupMap i ((towerOf hf).app _ (towerArrow n)) (Fin.zero_le (1 : Fin 2))) := by
  rw [towerOf_app_edge]
  exact bijective_homotopyGroupMap le_top hi

/-- The edge to the stage `n` is not bijective above its bound. -/
theorem not_bijective_towerOf_edge {f : ℕ → ℕ∞} (hf : Monotone f) (n : ℕ) {i : ℕ}
    (hi : 1 ≤ i) (hin : f n < (i : ℕ∞)) : ¬ Function.Bijective
      (homotopyGroupMap i ((towerOf hf).app _ (towerArrow n)) (Fin.zero_le (1 : Fin 2))) := by
  rw [towerOf_app_edge]
  intro h
  let x : (nerve (SimplicialObject (CommAlgCat.{0} F₂)) : SSet.{1}) _⦋1⦌ :=
    ComposableArrows.mk₁ (truncate ⊤ (f n))
  have := subsingleton_homotopyGroup (n := op ⦋1⦌) x (1 : Fin 2) (b := f n) rfl hin
  exact not_subsingleton_homotopyGroup (n := op ⦋1⦌) x (0 : Fin 2) (b := ⊤) rfl hi le_top
    ⟨fun a a' => h.1 (Subsingleton.elim _ _)⟩

end CocycleAlgebra

end DerivedGeometry

end
