import Canon.CobordismLurie.SimplexSpace
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.MonoidNerveComplete
import Canon.Lemmas.HigherCat.Suspension

/-!
# Spaces of arrows of the double nerve of a preordered monoid

In the double nerve of a preordered monoid the level `0` of the first direction is a point, so a
space of arrows is the row of chains of length one. Its objects are the elements of the monoid
and its arrows the inequalities between them.

## Main results

* `CobordismLurie.isIso_fst_homSpace_of_subsingleton`: a space of arrows over a point.
* `CobordismLurie.nerveElement`, `nerveElement_le_of_homSpace`,
  `nonempty_homSpace_of_nerveElement_le`: the case of the double nerve.
-/

universe u

namespace CobordismLurie

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace
  CartesianMonoidalCategory

section Homs

/-- A homotopy fibre of a monomorphism over a point, in a space with only constant paths, has at
most one simplex in each degree. -/
theorem subsingleton_hoPullback_obj {A Z : SSet.{u}} (hZ : HasConstantPaths Z) (f : A ⟶ Z) [Mono f]
    (g : Δ[0] ⟶ Z) (j : SimplexCategoryᵒᵖ) : Subsingleton ((hoPullback f g).obj j) := by
  let p : hoPullback f g ⟶ Δ[0] :=
    (pullbackIsoHoPullback hZ f g).inv ≫ Limits.pullback.snd f g
  have hp : Function.Injective (p.app j) :=
    (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app p).1 inferInstance j)
  exact ⟨fun s t => hp (point_obj_ext _ _)⟩

/-- A space with at most one simplex in each degree has only constant paths. -/
theorem hasConstantPaths_of_subsingleton {Z : SSet.{u}} (h : ∀ j, Subsingleton (Z.obj j)) :
    HasConstantPaths Z := by
  intro K Φ
  exact NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x => (h j).elim _ _)

/-- When arrows are determined by their ends in a space with only constant paths, a space of
arrows has at most one simplex in each degree. -/
theorem subsingleton_homSpace_obj {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (a b : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (hZ : HasConstantPaths ((X.curry _⦋0⦌).obj K))
    (hmono : Mono ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K)) (j : SimplexCategoryᵒᵖ) :
    Subsingleton (((X.homSpace a b).obj K).obj j) :=
  @subsingleton_hoPullback_obj _ _ (hZ.tensor hZ) _ hmono _ j

/-- The spaces of arrows of a space with at most one simplex in each degree are such. -/
theorem subsingleton_homSpace_obj_of_subsingleton {n : ℕ} (Y : NUpleSimplicialSpace.{u} (n + 1))
    (h : ∀ K j, Subsingleton ((Y.obj K).obj j)) (a b : Y.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (j : SimplexCategoryᵒᵖ) :
    Subsingleton (((Y.homSpace a b).obj K).obj j) :=
  subsingleton_homSpace_obj Y a b K (hasConstantPaths_of_subsingleton fun j => h _ j)
    ((NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2
      fun s t _ => (h _ j).elim s t) j

/-- When the level `0` of the first direction has at most one simplex in each degree, a space
of arrows is the level `1`. -/
theorem isIso_fst_homSpace_of_subsingleton {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    (h : ∀ K j, Subsingleton (((X.curry _⦋0⦌).obj K).obj j)) (a b : X.Obj) :
    IsIso (hoPullbackFunctor.fst
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (X.objPoint a) (X.objPoint b))) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => ?_
  have hZ : HasConstantPaths ((X.curry _⦋0⦌).obj K) := hasConstantPaths_of_subsingleton (h K)
  have hg : IsIso ((lift (X.objPoint a) (X.objPoint b)).app K) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun j => (isIso_iff_bijective _).2
      ⟨fun s t _ => point_obj_ext s t, fun t => ⟨SSet.stdSimplex.objEquiv.symm
        ((unop j).const ⦋0⦌ 0), Prod.ext ((h K j).elim _ _) ((h K j).elim _ _)⟩⟩
  exact @HasConstantPaths.isIso_hoPullback_fst _ _ _ (hZ.tensor hZ) _ _ hg

/-- Ends that determine arrows in the target of an isomorphism determine them in its source. -/
theorem mono_ends_of_isIso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y) [IsIso φ]
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (hY : Mono ((lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K)) :
    Mono ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2 ?_
  intro s t h
  have hinj : Function.Injective ((((curryMap φ).app (op ⦋1⦌)).app K).app j) := fun s t h => by
    have := congrArg (((inv φ).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))).app j) h
    change ((φ ≫ inv φ).app _).app j s = ((φ ≫ inv φ).app _).app j t at this
    rwa [IsIso.hom_inv_id] at this
  refine hinj ((CategoryTheory.mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app _).1 hY j) ?_)
  have hn : ∀ (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) w,
      ((Y.curry.map θ.op).app K).app j ((((curryMap φ).app (op ⦋1⦌)).app K).app j w) =
        (((curryMap φ).app (op ⦋0⦌)).app K).app j (((X.curry.map θ.op).app K).app j w) :=
    fun θ w => (congrArg (fun t => (t.app K).app j w) ((curryMap φ).naturality θ.op)).symm
  exact Prod.ext
    ((hn _ s).trans ((congrArg
      (fun t => (((curryMap φ).app (op ⦋0⦌)).app K).app j (Prod.fst t)) h).trans (hn _ t).symm))
    ((hn _ s).trans ((congrArg
      (fun t => (((curryMap φ).app (op ⦋0⦌)).app K).app j (Prod.snd t)) h).trans (hn _ t).symm))

end Homs

section MonoidNerve

variable {M : Type u} [Monoid M] [Preorder M]

variable (M) in
/-- The double nerve of a preordered monoid, as a 2-uple simplicial space with discrete
levels. -/
abbrev doubleNerveSpace : NUpleSimplicialSpace.{u} (1 + 1) := monoidNerveSet M ⋙ discrete

/-- The space of arrows between two objects of the double nerve. -/
noncomputable abbrev nerveHom (a b : (doubleNerveSpace M).Obj) : NUpleSimplicialSpace.{u} (0 + 1) :=
  homSpace (n := 0 + 1) (doubleNerveSpace M) a b

/-- The element of a 1-morphism of the double nerve. -/
noncomputable def nerveElement {a b : (doubleNerveSpace M).Obj}
    (f : (nerveHom a b).Obj) : M :=
  ((show Fin 1 →o MonoidChain M 1 from
    objMap (hoPullbackFunctor.fst _ _ : nerveHom a b ⟶ _) f) 0).1 0 1

/-- Every element of the monoid is a 1-morphism of the double nerve. -/
theorem exists_nerveElement_eq
    (a b : (doubleNerveSpace M).Obj) (x : M) :
    ∃ f, nerveElement (a := a) (b := b) f = x := by
  let X := doubleNerveSpace M
  let c : (X.zeroSlice _⦋1⦌) _⦋0⦌ :=
    (OrderHom.const (Fin 1) (MonoidChain.ofList [x] 1) : Fin 1 →o MonoidChain M 1)
  have hs : ∀ s t : (X.zeroSlice _⦋0⦌) _⦋0⦌, s = t := fun s t =>
    (monoidNerveSet_subsingleton M ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) rfl).elim s t
  refine ⟨mapSpace.point X.zeroSlice c (hs _ _) (hs _ _), ?_⟩
  have h : objMap (hoPullbackFunctor.fst _ _ : nerveHom a b ⟶ _)
      (mapSpace.point X.zeroSlice c (x := X.objZero a) (y := X.objZero b) (hs _ _) (hs _ _)) = c :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const c))
  exact (congrArg (fun z : Fin 1 →o MonoidChain M 1 => (z 0).1 0 1) h).trans
    (MonoidChain.ofList_one_entry x)

/-- The entry between two vertices of the chain of a simplex of the double nerve. -/
noncomputable def nerveEntry {N : ℕ} {v : Fin (N + 1) → (doubleNerveSpace M).Obj}
    (w : (simplexSpace (doubleNerveSpace M) v).Obj) (i j : Fin (N + 1)) : M :=
  ((show Fin 1 →o MonoidChain M N from
    objMap (hoPullbackFunctor.fst _ _ : simplexSpace (doubleNerveSpace M) v ⟶ _) w) 0).1 i j

/-- An edge of a simplex of the double nerve has the entry between its end points. -/
theorem nerveEntry_simplexMap {s t : LabelledSimplex (doubleNerveSpace M).Obj} (e : s ⟶ t)
    (w : (simplexSpace (doubleNerveSpace M) t.vert).Obj) (i j : Fin (s.len + 1)) :
    nerveEntry (objMap (simplexMap (doubleNerveSpace M) e) w) i j =
      nerveEntry w (LabelledSimplex.pos e i) (LabelledSimplex.pos e j) := by
  have h : simplexMap (doubleNerveSpace M) e ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (doubleNerveSpace M).curry.map e.1.op :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  have h' := congrArg (fun ψ : simplexSpace (doubleNerveSpace M) t.vert ⟶ _ => objMap ψ w) h
  unfold nerveEntry
  exact congrArg (fun z : Fin 1 →o MonoidChain M s.len => (z 0).1 i j) h'

/-- The identity arrow of the double nerve has the unit as element. -/
theorem nerveElement_idHom (a : (doubleNerveSpace M).Obj) :
    nerveElement (a := a) (b := a) (idHom (n := 0 + 1) (doubleNerveSpace M) a) = 1 := by
  let d : ((doubleNerveSpace M).curry _⦋0⦌).Obj :=
    SSet.yonedaEquiv (((doubleNerveSpace M).objPoint a).app (op (zeroIndex 1)))
  have h : objMap (hoPullbackFunctor.fst _ _ : nerveHom a a ⟶ _)
      (idHom (n := 0 + 1) (doubleNerveSpace M) a) = objMap ((doubleNerveSpace M).curry.σ 0) d :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_comp _ _))
  refine (congrArg (fun z : Fin 1 →o MonoidChain M 1 => (z 0).1 0 1) h).trans ?_
  exact ((show Fin 1 →o MonoidChain M 0 from d) 0).2.1 _ _ le_rfl

/-- The space of arrows of the double nerve is the row of chains of length one. -/
theorem isIso_fst_homSpace_doubleNerveSpace (a b : (doubleNerveSpace M).Obj) :
    IsIso (hoPullbackFunctor.fst
      (lift ((doubleNerveSpace M).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((doubleNerveSpace M).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift ((doubleNerveSpace M).objPoint a) ((doubleNerveSpace M).objPoint b))) :=
  isIso_fst_homSpace_of_subsingleton (doubleNerveSpace M)
    (fun K _ => monoidNerveSet_subsingleton M ((consFunctor 1).obj (⦋0⦌, K.unop)) rfl) a b

/-- A 2-morphism of the double nerve gives an inequality of the elements. -/
theorem nerveElement_le_of_homSpace {a b : (doubleNerveSpace M).Obj}
    {f g : (nerveHom a b).Obj}
    (e : ((nerveHom a b).homSpace f g).Obj) :
    nerveElement f ≤ nerveElement g := by
  let X := doubleNerveSpace M
  let ψ : nerveHom a b ⟶ _ := hoPullbackFunctor.fst _ _
  let Y : NUpleSimplicialSpace.{u} (0 + 1) := X.curry _⦋1⦌
  obtain ⟨c, ⟨p⟩, ⟨q⟩⟩ := mapSpace.exists_edges Y.zeroSlice (objMap (homSpaceMap ψ f g) e)
  have hp := congrArg (fun z : Fin 1 →o MonoidChain M 1 => (z 0).1 0 1)
    (p.src_eq.symm.trans p.tgt_eq)
  have hq := congrArg (fun z : Fin 1 →o MonoidChain M 1 => (z 0).1 0 1)
    (q.src_eq.symm.trans q.tgt_eq)
  let c' : Fin 2 →o MonoidChain M 1 := c
  change (c' 0).1 0 1 = nerveElement f at hp
  change (c' 1).1 0 1 = nerveElement g at hq
  rw [← hp, ← hq]
  exact (c'.monotone (Fin.zero_le 1)) 0 1

/-- An inequality of elements gives a 2-morphism of the double nerve. -/
theorem nonempty_homSpace_of_nerveElement_le {a b : (doubleNerveSpace M).Obj}
    {f g : (nerveHom a b).Obj} (h : nerveElement f ≤ nerveElement g) :
    Nonempty ((nerveHom a b).homSpace f g).Obj := by
  let X := doubleNerveSpace M
  let ψ : nerveHom a b ⟶ _ := hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_doubleNerveSpace a b
  let Y : NUpleSimplicialSpace.{u} (0 + 1) := X.curry _⦋1⦌
  let cf : Fin 1 →o MonoidChain M 1 := objMap ψ f
  let cg : Fin 1 →o MonoidChain M 1 := objMap ψ g
  let c : (Y.zeroSlice _⦋1⦌) _⦋0⦌ := (⟨![cf 0, cg 0], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact (MonoidChain.le_iff_one _ _).2 h
    · exact absurd hij (by decide)
    · exact le_rfl⟩ : Fin 2 →o MonoidChain M 1)
  have hs : edgeSource Y.zeroSlice c = Y.objZero (objMap ψ f) :=
    OrderHom.ext _ _ (funext fun (i : Fin 1) => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl)
  have ht : edgeTarget Y.zeroSlice c = Y.objZero (objMap ψ g) :=
    OrderHom.ext _ _ (funext fun (i : Fin 1) => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl)
  have e : (Y.homSpace (objMap ψ f) (objMap ψ g)).Obj := mapSpace.point Y.zeroSlice c hs ht
  have hi : ∀ z, objMap (inv ψ) (objMap ψ z) = z := fun z =>
    congrArg (fun t : nerveHom a b ⟶ nerveHom a b => objMap t z) (IsIso.hom_inv_id ψ)
  have e' := objMap (homSpaceMap (inv ψ) (objMap ψ f) (objMap ψ g)) e
  rw [hi, hi] at e'
  exact ⟨e'⟩

/-- The 2-morphisms of the double nerve are at most one between two 1-morphisms. -/
theorem subsingleton_homSpace_homSpace_doubleNerveSpace {a b : (doubleNerveSpace M).Obj}
    (f g : (nerveHom a b).Obj) :
    Subsingleton ((nerveHom a b).homSpace f g).Obj := by
  let X := doubleNerveSpace M
  have := isIso_fst_homSpace_doubleNerveSpace a b
  let Y : NUpleSimplicialSpace.{u} (0 + 1) := X.curry _⦋1⦌
  refine subsingleton_homSpace_obj (nerveHom a b) f g _ ?_
    (mono_ends_of_isIso (hoPullbackFunctor.fst _ _ : nerveHom a b ⟶ Y) _ ?_) _
  · exact @HasConstantPaths.of_mono _ _
      (((curryMap (hoPullbackFunctor.fst _ _ : nerveHom a b ⟶ Y)).app (op ⦋0⦌)).app _)
      (inferInstanceAs (Mono ((hoPullbackFunctor.fst _ _ : nerveHom a b ⟶ Y).app
        (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))))
      (hasConstantPaths_discrete _)
  · refine (NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2 ?_
    intro s t h
    have h0 := congrArg (fun z : Fin 1 →o MonoidChain M 1 => z 0) (congrArg Prod.fst h)
    have h1 := congrArg (fun z : Fin 1 →o MonoidChain M 1 => z 0) (congrArg Prod.snd h)
    refine OrderHom.ext (show Fin 2 →o MonoidChain M 1 from s)
      (show Fin 2 →o MonoidChain M 1 from t) (funext fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1

end MonoidNerve

end CobordismLurie
