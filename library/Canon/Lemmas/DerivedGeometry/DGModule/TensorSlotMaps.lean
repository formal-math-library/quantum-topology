import Canon.Lemmas.DerivedGeometry.DGModule.SigmaMapping
import Canon.Lemmas.DerivedGeometry.DGModule.TensorSlot
import Canon.Lemmas.DerivedGeometry.DGModule.TensorStrict

/-!
# Tensoring with fixed modules keeps inclusions of cells, their pushouts and direct sums

The tensor product of a module `X` with fixed modules has for generators the pairs of a generator
of `X` and a tuple of generators of the fixed modules.  So tensoring carries an inclusion of cells
to one, a pushout along it to a pushout at every level, and a direct sum to a direct sum.

## Main definitions and results

* `DerivedGeometry.slotSplit`: the generators of the tensor product.
* `DerivedGeometry.exists_tensorSlot_map_mapBasis`: inclusions of cells.
* `DerivedGeometry.existsUnique_levelHom_tensorSlot_cellPushout`: pushouts.
* `DerivedGeometry.sComp_tensorSlot_sigmaIncl_bijective`: direct sums.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul
open CoherentNerve (underlying)

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n : ℕ}
  (i : Fin n) (M : {j : Fin n // j ≠ i} → (semifreeModules R).Obj)

/-- The tuples of generators of the fixed modules. -/
abbrev SlotRest : Type u := ∀ j, SemifreeModule.basis (M j : SemifreeModule R.1.obj)

/-- Tensoring with the fixed modules. -/
noncomputable abbrev tensorSlot :
    EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules R).Obj :=
  tensorSpaces (slotFunctors R i M)

/-- The generators of the tensor product of a module with the fixed ones. -/
noncomputable def slotSplit (X : (semifreeModules R).Obj) :
    Gens (familyTuple (slotFunctors R i M) X).obj Finset.univ ≃
      SemifreeModule.basis (X : SemifreeModule R.1.obj) × SlotRest i M :=
  (({ toFun := fun f a => f ⟨a, Finset.mem_univ a⟩
      invFun := fun f a => f a.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } :
        Gens (familyTuple (slotFunctors R i M) X).obj Finset.univ ≃
          ∀ a, ((familyTuple (slotFunctors R i M) X).obj a).basis)).trans
    ((Equiv.piSplitAt i fun a => ((familyTuple (slotFunctors R i M) X).obj a).basis).trans
      (Equiv.prodCongr
        (Equiv.cast (congrArg (fun Q :
            EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules R).Obj =>
          SemifreeModule.basis (Q.obj X : SemifreeModule R.1.obj)) (slotFunctors_self i M)))
        (Equiv.piCongrRight fun j => Equiv.cast (congrArg (fun Q :
            EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules R).Obj =>
          SemifreeModule.basis (Q.obj X : SemifreeModule R.1.obj)) (slotFunctors_ne i M j)))))

/-- A functor equal to the identity or to a constant one keeps the generators that a map keeps. -/
theorem gen_of_eq_id {Q : EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules R).Obj}
    (hQ : Q = EnrichedFunctor.id SSet _) {X Y : (semifreeModules R).Obj}
    {g : SemifreeModule.toDGModule (X : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (Y : SemifreeModule R.1.obj)}
    {q : SemifreeModule.toDGModule (Q.obj X : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (Q.obj Y : SemifreeModule R.1.obj)}
    (hq : (underlying Q).map (moduleHom g) = moduleHom q)
    {x : SemifreeModule.basis (Q.obj X : SemifreeModule R.1.obj)}
    {y : SemifreeModule.basis (Q.obj Y : SemifreeModule R.1.obj)}
    {x₀ : SemifreeModule.basis (X : SemifreeModule R.1.obj)}
    {y₀ : SemifreeModule.basis (Y : SemifreeModule R.1.obj)}
    (hx : HEq x x₀) (hy : HEq y y₀)
    (hg : g.toLinearMap (SemifreeModule.gen (X : SemifreeModule R.1.obj) x₀).val =
      (SemifreeModule.gen (Y : SemifreeModule R.1.obj) y₀).val)
    (hd : SemifreeModule.degree (Y : SemifreeModule R.1.obj) y₀ =
      SemifreeModule.degree (X : SemifreeModule R.1.obj) x₀) :
    q.toLinearMap (SemifreeModule.gen (Q.obj X : SemifreeModule R.1.obj) x).val =
        (SemifreeModule.gen (Q.obj Y : SemifreeModule R.1.obj) y).val ∧
      SemifreeModule.degree (Q.obj Y : SemifreeModule R.1.obj) y =
        SemifreeModule.degree (Q.obj X : SemifreeModule R.1.obj) x := by
  subst hQ
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl : q = g := (moduleHom_bijective _ _).1 (hq.symm.trans
    ((CoherentNerve.underlying_map _ _).trans ((homEquiv' _ _).symm_apply_apply _)))
  exact ⟨hg, hd⟩

/-- A constant functor keeps all generators. -/
theorem gen_of_eq_constant
    {Q : EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules R).Obj}
    {N : (semifreeModules R).Obj} (hQ : Q = constantModule _ N)
    {X Y : (semifreeModules R).Obj} {e : X ⟶ Y}
    {q : SemifreeModule.toDGModule (Q.obj X : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (Q.obj Y : SemifreeModule R.1.obj)}
    (hq : (underlying Q).map e = moduleHom q)
    {x : SemifreeModule.basis (Q.obj X : SemifreeModule R.1.obj)}
    {y : SemifreeModule.basis (Q.obj Y : SemifreeModule R.1.obj)}
    {z : SemifreeModule.basis (N : SemifreeModule R.1.obj)} (hx : HEq x z) (hy : HEq y z) :
    q.toLinearMap (SemifreeModule.gen (Q.obj X : SemifreeModule R.1.obj) x).val =
        (SemifreeModule.gen (Q.obj Y : SemifreeModule R.1.obj) y).val ∧
      SemifreeModule.degree (Q.obj Y : SemifreeModule R.1.obj) y =
        SemifreeModule.degree (Q.obj X : SemifreeModule R.1.obj) x := by
  subst hQ
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  have he : (underlying (constantModule (semifreeModules R).Obj N)).map e = 𝟙 N := by
    refine (CoherentNerve.underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2 ?_)
    exact (CoherentNerve.homEquiv'_id (C := (semifreeModules R).Obj) N).symm
  obtain rfl : q = 𝟙 _ := (moduleHom_bijective _ _).1
    (hq.symm.trans (he.trans (moduleHom_id N).symm))
  exact ⟨DGModule.id_apply _, rfl⟩

variable {i M}

/-- Tensoring sends a pair with a generator that a map keeps to the pair with its image. -/
theorem tensorSlot_map_gen {X Y : (semifreeModules R).Obj}
    {g : SemifreeModule.toDGModule (X : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (Y : SemifreeModule R.1.obj)}
    {g' : SemifreeModule.toDGModule (tensorValue (slotFunctors R i M) X) ⟶
      SemifreeModule.toDGModule (tensorValue (slotFunctors R i M) Y)}
    (hg' : (underlying (tensorSlot i M)).map (moduleHom g) = moduleHom g')
    {x : SemifreeModule.basis (X : SemifreeModule R.1.obj)}
    {y : SemifreeModule.basis (Y : SemifreeModule R.1.obj)}
    (hg : g.toLinearMap (SemifreeModule.gen (X : SemifreeModule R.1.obj) x).val =
      (SemifreeModule.gen (Y : SemifreeModule R.1.obj) y).val)
    (hd : SemifreeModule.degree (Y : SemifreeModule R.1.obj) y =
      SemifreeModule.degree (X : SemifreeModule R.1.obj) x) (r : SlotRest i M) :
    g'.toLinearMap ((tensorValue (slotFunctors R i M) X).gen ((slotSplit i M X).symm (x, r))).val =
        ((tensorValue (slotFunctors R i M) Y).gen ((slotSplit i M Y).symm (y, r))).val ∧
      (tensorValue (slotFunctors R i M) Y).degree ((slotSplit i M Y).symm (y, r)) =
        (tensorValue (slotFunctors R i M) X).degree ((slotSplit i M X).symm (x, r)) := by
  choose q hq using fun a => (moduleHom_bijective _ _).2
    ((underlying (slotFunctors R i M a)).map (moduleHom g))
  have hs : ∀ (Z : (semifreeModules R).Obj)
      (z : SemifreeModule.basis (Z : SemifreeModule R.1.obj))
      (a : (Finset.univ : Finset (Fin n))),
      (∀ h : a.1 = i, HEq ((slotSplit i M Z).symm (z, r) a) z) ∧
        ∀ h : a.1 ≠ i, HEq ((slotSplit i M Z).symm (z, r) a) (r ⟨a.1, h⟩) := by
    rintro Z z ⟨a, ha⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : a = i := h
      simp [slotSplit, Equiv.piSplitAt]
      exact cast_heq _ _
    · simp [slotSplit, Equiv.piSplitAt, h]
      exact cast_heq _ _
  have key : ∀ a : (Finset.univ : Finset (Fin n)),
      (q a.1).toLinearMap (SemifreeModule.gen ((slotFunctors R i M a.1).obj X :
          SemifreeModule R.1.obj) ((slotSplit i M X).symm (x, r) a)).val =
        (SemifreeModule.gen ((slotFunctors R i M a.1).obj Y : SemifreeModule R.1.obj)
          ((slotSplit i M Y).symm (y, r) a)).val ∧
      SemifreeModule.degree ((slotFunctors R i M a.1).obj Y : SemifreeModule R.1.obj)
          ((slotSplit i M Y).symm (y, r) a) =
        SemifreeModule.degree ((slotFunctors R i M a.1).obj X : SemifreeModule R.1.obj)
          ((slotSplit i M X).symm (x, r) a) := fun a => by
    by_cases h : a.1 = i
    · exact gen_of_eq_id (h ▸ slotFunctors_self i M) (hq a.1).symm ((hs X x a).1 h)
        ((hs Y y a).1 h)
        hg hd
    · exact gen_of_eq_constant (slotFunctors_ne i M ⟨a.1, h⟩) (hq a.1).symm ((hs X x a).2 h)
        ((hs Y y a).2 h)
  exact ⟨tensorSpaces_map_gen (slotFunctors R i M) _ q (fun a => (hq a).symm) hg' _ _
    (fun a => (key a).2) (fun a => (key a).1),
    degree_tensorValue_congr (slotFunctors R i M) _ _ fun a => (key a).2⟩

/-- Pairs over a disjoint union are the disjoint union of the pairs. -/
theorem bijective_sumElim_pairs {A B C X Y S : Type u} (eA : A ≃ X × S) (eB : B ≃ Y × S)
    {p : Y → Prop} (eC : C ≃ (X ⊕ {y : Y // p y}) × S) {P : B → Prop}
    (hP : ∀ b, P b ↔ p (eB b).1) :
    Function.Bijective (Sum.elim (fun a => eC.symm (Sum.inl (eA a).1, (eA a).2))
      fun q : {b : B // P b} =>
        eC.symm (Sum.inr ⟨(eB q.1).1, (hP q.1).1 q.2⟩, (eB q.1).2)) := by
  refine ⟨?_, fun c => ?_⟩
  · rintro (a | ⟨b, hb⟩) (a' | ⟨b', hb'⟩) e <;> simp at e
    · exact congrArg Sum.inl (eA.injective (Prod.ext e.1 e.2))
    · exact congrArg Sum.inr (Subtype.ext (eB.injective (Prod.ext e.1 e.2)))
  · obtain ⟨⟨x | ⟨y, hy⟩, r⟩, rfl⟩ := eC.symm.surjective c
    · exact ⟨Sum.inl (eA.symm (x, r)), by simp⟩
    · exact ⟨Sum.inr ⟨eB.symm (y, r), (hP _).2 (by simpa using hy)⟩, by simp⟩

/-- Pairs over a disjoint union of a family are the disjoint union of the pairs. -/
theorem bijective_sigma_pairs {J S C : Type u} {A X : J → Type u} (eA : ∀ j, A j ≃ X j × S)
    (eC : C ≃ (Σ j, X j) × S) :
    Function.Bijective fun p : Σ j, A j =>
      eC.symm (⟨p.1, (eA p.1 p.2).1⟩, (eA p.1 p.2).2) := by
  refine ⟨?_, fun c => ?_⟩
  · rintro ⟨j, a⟩ ⟨j', a'⟩ e
    simp at e
    obtain ⟨⟨rfl, hx⟩, hr⟩ := e
    exact congrArg (Sigma.mk j) ((eA j).injective (Prod.ext (eq_of_heq hx) hr))
  · obtain ⟨⟨⟨j, x⟩, r⟩, rfl⟩ := eC.symm.surjective c
    exact ⟨⟨j, (eA j).symm (x, r)⟩, by simp⟩

variable (i M) in
/-- The map of generators of tensor products given by a map of generators. -/
noncomputable def slotMap {X Y : (semifreeModules R).Obj}
    (h : SemifreeModule.basis (X : SemifreeModule R.1.obj) →
      SemifreeModule.basis (Y : SemifreeModule R.1.obj))
    (b : Gens (familyTuple (slotFunctors R i M) X).obj Finset.univ) :
    Gens (familyTuple (slotFunctors R i M) Y).obj Finset.univ :=
  (slotSplit i M Y).symm (h (slotSplit i M X b).1, (slotSplit i M X b).2)

/-- The pairs in the image of a map of generators. -/
theorem mem_range_slotMap_iff {X Y : (semifreeModules R).Obj}
    (h : SemifreeModule.basis (X : SemifreeModule R.1.obj) →
      SemifreeModule.basis (Y : SemifreeModule R.1.obj))
    (q : Gens (familyTuple (slotFunctors R i M) Y).obj Finset.univ) :
    q ∈ Set.range (slotMap i M h) ↔ (slotSplit i M Y q).1 ∈ Set.range h := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨(slotSplit i M X b).1, by simp [slotMap]⟩
  · rintro ⟨x, hx⟩
    refine ⟨(slotSplit i M X).symm (x, (slotSplit i M Y q).2), ?_⟩
    simp [slotMap, hx]

/-- Tensoring a map that keeps generators. -/
theorem tensorSlot_map_gen_slotMap {X Y : (semifreeModules R).Obj}
    {h : SemifreeModule.basis (X : SemifreeModule R.1.obj) →
      SemifreeModule.basis (Y : SemifreeModule R.1.obj)}
    {g : SemifreeModule.toDGModule (X : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (Y : SemifreeModule R.1.obj)}
    {g' : SemifreeModule.toDGModule (tensorValue (slotFunctors R i M) X) ⟶
      SemifreeModule.toDGModule (tensorValue (slotFunctors R i M) Y)}
    (hg' : (underlying (tensorSlot i M)).map (moduleHom g) = moduleHom g')
    (hg : ∀ x, g.toLinearMap (SemifreeModule.gen (X : SemifreeModule R.1.obj) x).val =
      (SemifreeModule.gen (Y : SemifreeModule R.1.obj) (h x)).val)
    (hd : ∀ x, SemifreeModule.degree (Y : SemifreeModule R.1.obj) (h x) =
      SemifreeModule.degree (X : SemifreeModule R.1.obj) x)
    (b : Gens (familyTuple (slotFunctors R i M) X).obj Finset.univ) :
    g'.toLinearMap ((tensorValue (slotFunctors R i M) X).gen b).val =
        ((tensorValue (slotFunctors R i M) Y).gen (slotMap i M h b)).val ∧
      (tensorValue (slotFunctors R i M) Y).degree (slotMap i M h b) =
        (tensorValue (slotFunctors R i M) X).degree b := by
  have := tensorSlot_map_gen hg' (hg (slotSplit i M X b).1) (hd (slotSplit i M X b).1)
    (slotSplit i M X b).2
  simpa only [slotMap, Prod.mk.eta, Equiv.symm_apply_apply] using this

/-- A map that sends generators to generators carries differentials to differentials. -/
theorem differential_map_of_gen {L K : SemifreeModule R.1.obj}
    (g : L.toDGModule ⟶ K.toDGModule) {h : L.basis → K.basis}
    (hg : ∀ x, g.toLinearMap (L.gen x).val = (K.gen (h x)).val) (x : L.basis) :
    K.differential (h x) = Finsupp.mapDomain h (L.differential x) := by
  have e := L.d_apply_gen g x
  rw [funext hg, hg x] at e
  exact (K.d_gen _).symm.trans (e.trans (SemifreeModule.extend_gen_comp h _))

/-- Tensoring carries an inclusion of cells to one. -/
theorem exists_tensorSlot_map_mapBasis {L K : (semifreeModules R).Obj}
    (h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
      SemifreeModule.basis (K : SemifreeModule R.1.obj))
    (hinj : Function.Injective h)
    (hdeg : ∀ x, SemifreeModule.degree (K : SemifreeModule R.1.obj) (h x) =
      SemifreeModule.degree (L : SemifreeModule R.1.obj) x)
    (hδ : ∀ x, SemifreeModule.differential (K : SemifreeModule R.1.obj) (h x) =
      Finsupp.mapDomain h (SemifreeModule.differential (L : SemifreeModule R.1.obj) x)) :
    Function.Injective (slotMap i M h) ∧
      ∃ hdeg' hδ', (underlying (tensorSlot i M)).map
          (moduleHom (M := L) (N := K) (SemifreeModule.mapBasis h hdeg hδ)) =
        moduleHom (SemifreeModule.mapBasis (M := tensorValue (slotFunctors R i M) L)
          (M' := tensorValue (slotFunctors R i M) K) (slotMap i M h) hdeg' hδ') := by
  refine ⟨fun b b' e => (slotSplit i M L).injective ?_, ?_⟩
  · have e' := congrArg (slotSplit i M K) e
    simp only [slotMap, Equiv.apply_symm_apply, Prod.mk.injEq] at e'
    exact Prod.ext (hinj e'.1) e'.2
  obtain ⟨g, hg⟩ := (moduleHom_bijective _ _).2 ((underlying (tensorSlot i M)).map
    (moduleHom (M := L) (N := K) (SemifreeModule.mapBasis h hdeg hδ)))
  let T := tensorValue (slotFunctors R i M)
  have hgen := tensorSlot_map_gen_slotMap hg.symm (SemifreeModule.mapBasis_gen h hdeg hδ) hdeg
  refine ⟨fun b => (hgen b).2, fun b => ?_, hg.symm.trans (congrArg moduleHom ?_)⟩
  · exact differential_map_of_gen g (fun b => (hgen b).1) b
  · exact (T L).hom_ext fun b => (hgen b).1.trans (SemifreeModule.mapBasis_gen _ _ _ b).symm

/-- Tensoring carries a pushout along an inclusion of cells to a pushout at every level. -/
theorem existsUnique_levelHom_tensorSlot_cellPushout {L K N T : (semifreeModules R).Obj}
    (h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
      SemifreeModule.basis (K : SemifreeModule R.1.obj))
    (hinj : Function.Injective h)
    (hdeg : ∀ x, SemifreeModule.degree (K : SemifreeModule R.1.obj) (h x) =
      SemifreeModule.degree (L : SemifreeModule R.1.obj) x)
    (hδ : ∀ x, SemifreeModule.differential (K : SemifreeModule R.1.obj) (h x) =
      Finsupp.mapDomain h (SemifreeModule.differential (L : SemifreeModule R.1.obj) x))
    (f : SemifreeModule.toDGModule (L : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj))
    {f' : (tensorValue (slotFunctors R i M) L).toDGModule ⟶
      (tensorValue (slotFunctors R i M) N).toDGModule}
    {l' : (tensorValue (slotFunctors R i M) L).toDGModule ⟶
      (tensorValue (slotFunctors R i M) K).toDGModule}
    {m' : (tensorValue (slotFunctors R i M) N).toDGModule ⟶ (tensorValue (slotFunctors R i M)
      (show (semifreeModules R).Obj from SemifreeModule.cellPushout h hinj hdeg hδ f)).toDGModule}
    {c' : (tensorValue (slotFunctors R i M) K).toDGModule ⟶ (tensorValue (slotFunctors R i M)
      (show (semifreeModules R).Obj from SemifreeModule.cellPushout h hinj hdeg hδ f)).toDGModule}
    (hl : (underlying (tensorSlot i M)).map
      (moduleHom (M := L) (N := K) (SemifreeModule.mapBasis h hdeg hδ)) = moduleHom l')
    (hm : (underlying (tensorSlot i M)).map (moduleHom (M := N)
      (N := (show (semifreeModules R).Obj from SemifreeModule.cellPushout h hinj hdeg hδ f))
      (SemifreeModule.cellPushoutInl h hinj hdeg hδ f)) = moduleHom m')
    (hc : (underlying (tensorSlot i M)).map (moduleHom (M := K)
      (N := (show (semifreeModules R).Obj from SemifreeModule.cellPushout h hinj hdeg hδ f))
      (SemifreeModule.cellPushoutInr h hinj hdeg hδ f)) = moduleHom c')
    (w : f' ≫ m' = l' ≫ c') {d : SimplexCategoryᵒᵖ}
    (a : DGModule.LevelHom (tensorValue (slotFunctors R i M) N) T d)
    (b : DGModule.LevelHom (tensorValue (slotFunctors R i M) K) T d)
    (hab : DGModule.levelHom f' d ≫ a = DGModule.levelHom l' d ≫ b) :
    ∃! p, DGModule.levelHom m' d ≫ p = a ∧ DGModule.levelHom c' d ≫ p = b := by
  let D : (semifreeModules R).Obj := SemifreeModule.cellPushout h hinj hdeg hδ f
  let q₀ : {q // q ∉ Set.range (slotMap i M h)} →
      {q : SemifreeModule.basis (K : SemifreeModule R.1.obj) // q ∉ Set.range h} := fun q =>
    ⟨(slotSplit i M K q.1).1, fun hq => q.2 ((mem_range_slotMap_iff h q.1).2 hq)⟩
  have hc' := fun q => tensorSlot_map_gen hc (SemifreeModule.cellPushoutInr_gen h hinj hdeg hδ f
    (q₀ q)) rfl (slotSplit i M K q.1).2
  refine DGModule.existsUnique_levelHom_of_gens (slotMap i M h) f' l' m' c' w
    (slotMap i M (fun x => (Sum.inl x : SemifreeModule.CellPushoutBasis h f)))
    (fun q => (slotSplit i M D).symm ((Sum.inr (q₀ q) : SemifreeModule.CellPushoutBasis h f),
      (slotSplit i M K q.1).2))
    (bijective_sumElim_pairs (slotSplit i M N) (slotSplit i M K) (slotSplit i M D)
      fun q => (mem_range_slotMap_iff h q).not)
    (fun b => (tensorSlot_map_gen_slotMap hl (SemifreeModule.mapBasis_gen h hdeg hδ) hdeg b).1)
    (fun b => (tensorSlot_map_gen_slotMap hm (SemifreeModule.cellPushoutInl_gen h hinj hdeg hδ f)
      (fun _ => rfl) b).1) (fun q => ?_)
    (fun b => (tensorSlot_map_gen_slotMap hm (SemifreeModule.cellPushoutInl_gen h hinj hdeg hδ f)
      (fun _ => rfl) b).2) (fun q => ?_) a b hab
  · simpa [q₀, D] using (hc' q).1
  · simpa [q₀, D] using (hc' q).2

/-- Tensoring carries the inclusions of a direct sum to those of one. -/
theorem sComp_tensorSlot_sigmaIncl_bijective {J : Type u} (X : J → SemifreeModule R.1.obj)
    (N : (semifreeModules R).Obj) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (F : (sHom ((tensorSlot i M).obj
        (show (semifreeModules R).Obj from SemifreeModule.sigma X)) N).obj d) j =>
      CoherentNerve.sComp (CoherentNerve.constSimplex ((underlying (tensorSlot i M)).map
        (moduleHom (M := (show (semifreeModules R).Obj from X j))
          (N := (show (semifreeModules R).Obj from SemifreeModule.sigma X))
          (SemifreeModule.sigmaIncl X j))) d) F := by
  let Q : (semifreeModules R).Obj := SemifreeModule.sigma X
  choose g hg using fun j => (moduleHom_bijective _ _).2 ((underlying (tensorSlot i M)).map
    (moduleHom (M := (show (semifreeModules R).Obj from X j)) (N := Q)
      (SemifreeModule.sigmaIncl X j)))
  have hgen := fun j => tensorSlot_map_gen_slotMap
    (h := fun x => (show SemifreeModule.basis (Q : SemifreeModule R.1.obj) from ⟨j, x⟩))
    (hg j).symm (SemifreeModule.sigmaIncl_gen X j) fun _ => rfl
  have H := sComp_bijective_of_gens (fun j => tensorValue (slotFunctors R i M)
      (show (semifreeModules R).Obj from X j)) g
    (fun p => slotMap i M (Y := Q) (fun x => ⟨p.1, x⟩) p.2)
    (bijective_sigma_pairs (fun j => slotSplit i M (show (semifreeModules R).Obj from X j))
      (slotSplit i M Q))
    (fun j b => (hgen j b).1) (fun p => (hgen p.1 p.2).2) N d
  refine (congrArg Function.Bijective (funext fun F => funext fun j => ?_)).mp H
  exact congrArg (fun e => CoherentNerve.sComp (CoherentNerve.constSimplex e d) F) (hg j)

end DerivedGeometry
