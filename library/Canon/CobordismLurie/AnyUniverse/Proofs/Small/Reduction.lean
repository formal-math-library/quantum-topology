import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Support
import Canon.HigherCat.MonoidalFunAction
import Canon.HigherCat.NFold
import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.EquivariantPairing

/-!
# Theories into a large target are decided on its small subdiagrams

For a small source, essential constancy of the symmetric monoidal functors into a target, the
property that evaluation at an object is a weak equivalence, and the property that restriction
along a small pairing is a weak equivalence onto equivariant maps all follow when every small
subdiagram of the target lies in one for which they hold.

## Main results

* `CobordismLurie.AnyUniverse.isEssentiallyConstant_of_subDiagrams`
* `CobordismLurie.AnyUniverse.isWeakEquivalence_evalObj_of_subDiagrams`
* `CobordismLurie.AnyUniverse.isWeakEquivalence_curry_pair_of_subDiagrams`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ} {A A' C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- All levels of all values are Kan complexes. -/
abbrev HasKanLevels (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ m K, SSet.KanComplex ((C.obj m).obj K)

/-- Symmetric monoidal functors into Kan levels form Kan complexes at every multi-index. -/
theorem kanComplex_symmMonoidalFun_obj_of_hasKanLevels
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : HasKanLevels C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((symmMonoidalFun A C).obj k) :=
  Bridge.kanComplex_coherentNat _ fun d ↦ hC d.1 d.2

/-- A map from a small simplicial set to a level of a value lifts to every subdiagram above some
small one. -/
theorem exists_level_support {K : SSet.{u}} (hK : ∀ j, Small.{0} (K.obj j)) (m : SegalGamma)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (t : K ⟶ (C.obj m).obj k) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y →
      ∃ t' : K ⟶ (Y.curried.obj m).obj k, t' ≫ (Y.curriedIncl.app m).app k = t := by
  have := hK
  obtain ⟨T, hT, hmem⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj C)
    (ι := Σ j, K.obj j) (fun p ↦ ((m, k), p.1)) fun p ↦ t.app p.1 p.2
  refine ⟨T, hT, fun Y hY ↦ ?_⟩
  obtain ⟨t', ht'⟩ := Y.exists_app_lift (m, k) t fun j a ↦ hY _ (hmem ⟨j, a⟩)
  exact ⟨t', SSet.hom_ext fun j ↦ ConcreteCategory.hom_ext _ _ fun a ↦
    congrArg (fun g : K ⟶ _ ↦ g.app j a) ht'⟩

/-- **Essential constancy is decided on small subdiagrams.** -/
theorem isEssentiallyConstant_of_subDiagrams (hA : IsSmallDiagram (Functor.uncurry.obj A))
    (hC : HasKanLevels C)
    (h : ∀ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall → ∃ Y, T ≤ Y ∧
      HasKanLevels Y.curried ∧ IsEssentiallyConstant (symmMonoidalFun A Y.curried)) :
    IsEssentiallyConstant (symmMonoidalFun A C) := fun k ↦ by
  have := kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hC (op (zeroIndex n))
  have := kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hC (op k)
  refine isWeakEquivalence_of_subDiagrams (X := Functor.uncurry.obj C) _
    (fun Y ↦ HasKanLevels Y.curried ∧ IsEssentiallyConstant (symmMonoidalFun A Y.curried))
    (fun Y _ ↦ (symmMonoidalFun A Y.curried).obj (op (zeroIndex n)))
    (fun Y _ ↦ (symmMonoidalFun A Y.curried).obj (op k))
    (fun Y _ ↦ (symmMonoidalFun A Y.curried).map (toZero k).op)
    (fun Y _ ↦ (funPostcomp A Y.curriedIncl).app _) (fun Y _ ↦ (funPostcomp A Y.curriedIncl).app _)
    (fun Y _ ↦ ((funPostcomp A Y.curriedIncl).naturality _).symm)
    (fun Y _ ↦ funPostcomp_curriedIncl_injective A Y _)
    (fun K hK s ↦ ?_) (fun K hK s ↦ ?_) fun T hT ↦ ?_
  · obtain ⟨T, hT, hY⟩ := exists_symmMonoidalFun_support hA _ hK s
    exact ⟨T, hT, fun Y _ hle ↦ hY Y hle⟩
  · obtain ⟨T, hT, hY⟩ := exists_symmMonoidalFun_support hA _ hK s
    exact ⟨T, hT, fun Y _ hle ↦ hY Y hle⟩
  · obtain ⟨Y, hle, hK, he⟩ := h T hT
    exact ⟨Y, ⟨hK, he⟩, hle, kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hK _,
      kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hK _, he k⟩

/-- Evaluation at an object is natural in the target. -/
theorem funPostcomp_evalObj {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (i : B ⟶ B')
    (p : (A.obj (1 : ℕ)).Obj) :
    (funPostcomp A i).app (op (zeroIndex n)) ≫ symmMonoidalFun.evalObj B' p =
      symmMonoidalFun.evalObj B p ≫ (i.app (1 : ℕ)).app (op (zeroIndex n)) := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  exact coherentNat.postcomp_evalAt (Functor.uncurry.map i) _ _

/-- **That evaluation at an object is a weak equivalence is decided on small subdiagrams.** -/
theorem isWeakEquivalence_evalObj_of_subDiagrams (hA : IsSmallDiagram (Functor.uncurry.obj A))
    (hC : HasKanLevels C) (p : (A.obj (1 : ℕ)).Obj)
    (h : ∀ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall → ∃ Y, T ≤ Y ∧
      HasKanLevels Y.curried ∧ IsWeakEquivalence (symmMonoidalFun.evalObj Y.curried p)) :
    IsWeakEquivalence (symmMonoidalFun.evalObj C p) := by
  have : SSet.KanComplex (symmMonoidalFun A C).core :=
    kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hC _
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := hC (1 : ℕ) _
  refine isWeakEquivalence_of_subDiagrams (X := Functor.uncurry.obj C) _
    (fun Y ↦ HasKanLevels Y.curried ∧ IsWeakEquivalence (symmMonoidalFun.evalObj Y.curried p))
    (fun Y _ ↦ (symmMonoidalFun A Y.curried).core)
    (fun Y _ ↦ NUpleSimplicialSpace.core (Y.curried.obj (1 : ℕ)))
    (fun Y _ ↦ symmMonoidalFun.evalObj Y.curried p)
    (fun Y _ ↦ (funPostcomp A Y.curriedIncl).app _)
    (fun Y _ ↦ (Y.curriedIncl.app (1 : ℕ)).app _)
    (fun Y _ ↦ funPostcomp_evalObj Y.curriedIncl p)
    (fun Y _ ↦ Y.curriedIncl_injective _ _)
    (fun K hK s ↦ ?_) (fun K hK s ↦ ?_) fun T hT ↦ ?_
  · obtain ⟨T, hT, hY⟩ := exists_symmMonoidalFun_support hA _ hK s
    exact ⟨T, hT, fun Y _ hle ↦ hY Y hle⟩
  · obtain ⟨T, hT, hY⟩ := exists_level_support hK _ _ s
    exact ⟨T, hT, fun Y _ hle ↦ hY Y hle⟩
  · obtain ⟨Y, hle, hK, he⟩ := h T hT
    exact ⟨Y, ⟨hK, he⟩, hle, kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hK _,
      hK _ _, he⟩

/-- Restriction of coherent transformations along a pairing is natural in the target. -/
theorem coherentNat_pair_postcomp {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{u}}
    {S : SSet.{u}} (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    {B B' : D ⥤ SSet.{u}} (β : B ⟶ B') (c : SimplexCategoryᵒᵖ)
    (z : (coherentNat F' B).obj c) (p : S.obj c) :
    (coherentNat.pair ι hι B').app c ((coherentNat.postcomp F' β).app c z, p) =
      (coherentNat.postcomp F β).app c ((coherentNat.pair ι hι B).app c (z, p)) :=
  Subtype.ext (funext fun _ ↦ funext fun _ ↦ (Category.assoc _ _ _).symm)

/-- Restriction of symmetric monoidal functors along a pairing is natural in the target. -/
theorem funPostcomp_pair {S : SSet.{u}}
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (i : B ⟶ B') (c : SimplexCategoryᵒᵖ)
    (z : (symmMonoidalFun A' B).core.obj c) (p : S.obj c) :
    (symmMonoidalFun.pair j hmap happ B').app c
        (((funPostcomp A' i).app (op (zeroIndex n))).app c z, p) =
      ((funPostcomp A i).app (op (zeroIndex n))).app c
        ((symmMonoidalFun.pair j hmap happ B).app c (z, p)) :=
  coherentNat_pair_postcomp _ _ (Functor.uncurry.map i) c z p

section Equivariant

variable {G S : SSet.{u}} [GrpObj G] [ModObj G S]

/-- A map to equivariant maps into `Z` lifts along an injective equivariant map to `Z` when the
underlying map out of the product does. -/
theorem exists_lift_equivariantHom {Z Z' : SSet.{u}} [ModObj G Z] [ModObj G Z'] (q : Z' ⟶ Z)
    [IsModHom G q] (hq : ∀ m, Function.Injective (q.app m)) {K : SSet.{u}}
    (s : K ⟶ (equivariantHom G S Z).toSSet) (t : K ⊗ S ⟶ Z')
    (ht : ∀ c (x : K.obj c) (p : S.obj c),
      q.app c (t.app c (x, p)) = (s.app c x).1.app c (𝟙 c) p) :
    ∃ s' : K ⟶ (equivariantHom G S Z').toSSet, s' ≫ CobordismLow.equivariantPostcomp S q = s := by
  refine ⟨equivariantHom.curry G t fun c x g p ↦ hq c ?_, ?_⟩
  · rw [CobordismLow.app_smulApp q, ht, ht]
    exact (s.app c x).2 c (𝟙 c) g p
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Subtype.ext (Functor.HomObj.ext (funext fun c ↦ funext fun b ↦ ?_))
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    show q.app c (t.app c (K.map b x, p)) = (s.app m x).1.app c b p
    rw [ht, NatTrans.naturality_apply s b x]
    show (s.app m x).1.app c (b ≫ 𝟙 c) p = _
    rw [Category.comp_id]

/-- The map to equivariant maps of a pairing is natural in the pairing. -/
theorem comp_curry_eq_curry_comp_equivariantPostcomp {W W' Z Z' : SSet.{u}} [ModObj G Z]
    [ModObj G Z'] (r : W' ⟶ W) (q : Z' ⟶ Z) [IsModHom G q] (P : W ⊗ S ⟶ Z) (P' : W' ⊗ S ⟶ Z')
    (hP : ∀ (c : SimplexCategoryᵒᵖ) (w : W.obj c) (g : G.obj c) (s : S.obj c),
      P.app c (w, smulApp G S g s) = smulApp G Z g (P.app c (w, s)))
    (hP' : ∀ (c : SimplexCategoryᵒᵖ) (w : W'.obj c) (g : G.obj c) (s : S.obj c),
      P'.app c (w, smulApp G S g s) = smulApp G Z' g (P'.app c (w, s)))
    (h : ∀ c (w : W'.obj c) (s : S.obj c),
      P.app c (r.app c w, s) = q.app c (P'.app c (w, s))) :
    r ≫ equivariantHom.curry G P hP =
      equivariantHom.curry G P' hP' ≫ CobordismLow.equivariantPostcomp S q := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c ↦ funext fun b ↦ ?_))
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  show P.app c (W.map b (r.app m x), p) = q.app c (P'.app c (W'.map b x, p))
  rw [← NatTrans.naturality_apply r b x]
  exact h c _ p

/-- Composing with an injective map is injective on equivariant maps. -/
theorem equivariantPostcomp_injective {Z Z' : SSet.{u}} [ModObj G Z] [ModObj G Z'] (q : Z' ⟶ Z)
    [IsModHom G q] (hq : ∀ m, Function.Injective (q.app m)) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((CobordismLow.equivariantPostcomp (G := G) S q).app m) := fun a a' e ↦ by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c ↦ funext fun b ↦ ?_))
  exact ConcreteCategory.hom_ext _ _ fun p ↦ hq c (congrArg (fun z ↦ z.1.app c b p) e)

variable [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A.map f).app k)]

/-- Composition with a map of targets is equivariant for the action through the source. -/
theorem isModHom_funPostcomp {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (i : B ⟶ B') :
    IsModHom G (M := (symmMonoidalFun A B).core) (N := (symmMonoidalFun A B').core)
      ((funPostcomp A i).app (op (zeroIndex n))) := by
  refine (isModHom_iff_smulApp _ _ _ _).2 fun c g z ↦ ?_
  exact Subtype.ext (funext fun k ↦ funext fun σ ↦ Category.assoc _ _ _)

/-- **That restriction along a small pairing is a weak equivalence onto equivariant maps is
decided on small subdiagrams.** -/
theorem isWeakEquivalence_curry_pair_of_subDiagrams
    (hA : IsSmallDiagram (Functor.uncurry.obj A)) (hA' : IsSmallDiagram (Functor.uncurry.obj A'))
    (hS : ∀ m, Small.{0} (S.obj m))
    (hfree : ∀ c (p : S.obj c), Function.Injective fun g : G.obj c ↦ smulApp G S g p)
    (hC : HasKanLevels C)
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (hp : ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (c : SimplexCategoryᵒᵖ)
      (w : (symmMonoidalFun A' B).core.obj c) (g : G.obj c) (s : S.obj c),
      (symmMonoidalFun.pair j hmap happ B).app c (w, smulApp G S g s) =
        smulApp G (symmMonoidalFun A B).core g
          ((symmMonoidalFun.pair j hmap happ B).app c (w, s)))
    (h : ∀ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall → ∃ Y, T ≤ Y ∧
      HasKanLevels Y.curried ∧ IsWeakEquivalence (equivariantHom.curry G
        (symmMonoidalFun.pair j hmap happ Y.curried) (hp Y.curried))) :
    IsWeakEquivalence (equivariantHom.curry G (symmMonoidalFun.pair j hmap happ C) (hp C)) := by
  have : SSet.KanComplex (symmMonoidalFun A' C).core :=
    kanComplex_symmMonoidalFun_obj_of_hasKanLevels A' hC _
  have : SSet.KanComplex (symmMonoidalFun A C).core :=
    kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hC _
  have := Equivariant.kanComplex_equivariantHom (Y := (symmMonoidalFun A C).core) hfree
  have hmod := fun Y : SubDiagram (Functor.uncurry.obj C) ↦
    isModHom_funPostcomp (G := G) (A := A) Y.curriedIncl
  refine isWeakEquivalence_of_subDiagrams (X := Functor.uncurry.obj C) _
    (fun Y ↦ HasKanLevels Y.curried ∧ IsWeakEquivalence (equivariantHom.curry G
      (symmMonoidalFun.pair j hmap happ Y.curried) (hp Y.curried)))
    (fun Y _ ↦ (symmMonoidalFun A' Y.curried).core)
    (fun Y _ ↦ (equivariantHom G S (symmMonoidalFun A Y.curried).core).toSSet)
    (fun Y _ ↦ equivariantHom.curry G (symmMonoidalFun.pair j hmap happ Y.curried) (hp Y.curried))
    (fun Y _ ↦ (funPostcomp A' Y.curriedIncl).app _)
    (fun Y _ ↦ have := hmod Y
      CobordismLow.equivariantPostcomp S ((funPostcomp A Y.curriedIncl).app (op (zeroIndex n))))
    (fun Y _ ↦ ?_) (fun Y _ m a b e ↦ ?_) (fun K hK s ↦ ?_) (fun K hK s ↦ ?_) fun T hT ↦ ?_
  · have := hmod Y
    exact comp_curry_eq_curry_comp_equivariantPostcomp _ _ _ _ _ _
      fun c w p ↦ funPostcomp_pair j hmap happ Y.curriedIncl c w p
  · have := hmod Y
    exact equivariantPostcomp_injective (G := G) (S := S) (Z := (symmMonoidalFun A C).core)
      (Z' := (symmMonoidalFun A Y.curried).core)
      ((funPostcomp A Y.curriedIncl).app (op (zeroIndex n)))
      (funPostcomp_curriedIncl_injective A Y _) m e
  · obtain ⟨T, hT, hY⟩ := exists_symmMonoidalFun_support hA' _ hK s
    exact ⟨T, hT, fun Y _ hle ↦ hY Y hle⟩
  · let u : K ⊗ S ⟶ (symmMonoidalFun A C).core :=
      { app := fun c ↦ ↾fun x ↦ (s.app c x.1).1.app c (𝟙 c) x.2
        naturality := fun c d θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          show (s.app d (K.map θ x.1)).1.app d (𝟙 d) (S.map θ x.2) =
            (symmMonoidalFun A C).core.map θ ((s.app c x.1).1.app c (𝟙 c) x.2)
          rw [NatTrans.naturality_apply s θ x.1]
          refine Eq.trans ?_ (ConcreteCategory.congr_hom ((s.app c x.1).1.naturality θ (𝟙 c)) x.2)
          show (s.app c x.1).1.app d (θ ≫ 𝟙 d) _ = (s.app c x.1).1.app d (𝟙 c ≫ θ) _
          rw [Category.comp_id, Category.id_comp]
          rfl }
    obtain ⟨T, hT, hY⟩ := exists_symmMonoidalFun_support hA (op (zeroIndex n))
      (fun c ↦ have := hK c; have := hS c; inferInstanceAs (Small.{0} (K.obj c × S.obj c))) u
    refine ⟨T, hT, fun Y _ hle ↦ ?_⟩
    obtain ⟨t, ht⟩ := hY Y hle
    have := hmod Y
    exact exists_lift_equivariantHom (G := G) (S := S)
      (Z := (symmMonoidalFun A C).core) (Z' := (symmMonoidalFun A Y.curried).core)
      ((funPostcomp A Y.curriedIncl).app (op (zeroIndex n)))
      (funPostcomp_curriedIncl_injective A Y _) s t
      fun c x p ↦ congrArg (fun g : K ⊗ S ⟶ _ ↦ g.app c (x, p)) ht
  · obtain ⟨Y, hle, hK, he⟩ := h T hT
    have : SSet.KanComplex (symmMonoidalFun A Y.curried).core :=
      kanComplex_symmMonoidalFun_obj_of_hasKanLevels A hK _
    exact ⟨Y, ⟨hK, he⟩, hle, kanComplex_symmMonoidalFun_obj_of_hasKanLevels A' hK _,
      Equivariant.kanComplex_equivariantHom (Y := (symmMonoidalFun A Y.curried).core) hfree, he⟩

end Equivariant

end CobordismLurie.AnyUniverse
