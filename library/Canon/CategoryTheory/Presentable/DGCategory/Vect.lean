import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.LeftModuleOperad
import Canon.InfinityCat.PrL
import Canon.InfinityCat.SimplicialSubcategory
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal

/-!
# Differential graded categories as modules over the category of complexes

Let `k` be a field of characteristic zero and `Vect` the symmetric monoidal stable ∞-category of
complexes of `k`-vector spaces.  A module over a symmetric monoidal ∞-category `V` among stable
presentable ∞-categories is a coCartesian fibration over the ∞-operad `LM^⊗` which satisfies the
Segal condition, restricts to `V` on the algebra colour and is compatible with small colimits; all
coherences of the action are part of the fibration.  The modules over `Vect`, with the functors
over `LM^⊗` that restrict to the identity on `Vect` and preserve colimits on the module colour,
form the ∞-category `DGCat^cont`.

## Main definitions

* `SSet.DGCatContOver.VectModule`: the modules over a symmetric monoidal ∞-category.
* `SSet.DGCatContOver.vect`: the ∞-category `Vect`.
* `SSet.DGCatContOver`: the ∞-category `DGCat^cont`.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite SimplicialCategory InfinityCat
  DerivedGeometry

namespace SSet

noncomputable section

namespace DGCatContOver

section Base

/-- The objects of `LM^⊗` in the universe of large ∞-categories. -/
def LMObj : Type (u + 1) :=
  ULift.{u + 1} leftModuleOperad.Pair

instance : Category.{0} LMObj :=
  inferInstanceAs (Category.{0} (InducedCategory leftModuleOperad.Pair
    (ULift.down : ULift.{u + 1} leftModuleOperad.Pair → leftModuleOperad.Pair)))

/-- The object `(⟨n⟩, S)` of `LM^⊗`. -/
def LMObj.mk (n : ℕ) (S : Set (Fin n)) : LMObj :=
  ULift.up (leftModuleOperad.Pair.mk n S)

/-- The forgetful functor from `LM^⊗` to pointed finite sets. -/
def LMObj.forget : LMObj ⥤ FinPtd.{u + 1} where
  obj a := FinPtd.of a.down.1
  map f := leftModuleOperad.Pair.Hom.map f.hom

/-- The nerve of `LM^⊗`, large. -/
def base : SSet.{u + 1} :=
  nerve LMObj

/-- The map from `LM^⊗` to the nerve of pointed finite sets. -/
def baseToFin : base ⟶ NFin.{u + 1} :=
  nerveMap LMObj.forget

/-- The vertex of `base` at an object. -/
def basePt (a : LMObj) : base _⦋0⦌ :=
  nerveEquiv.symm a

/-- The colour of the point `i` of an object. -/
def colour (a : LMObj) (i : Fin a.down.1) : LMObj :=
  LMObj.mk 1 {_j | i ∈ a.down.2}

/-- The inert morphism of an object to the colour of its point `i`. -/
def rho (a : LMObj) (i : Fin a.down.1) : a ⟶ colour a i :=
  InducedCategory.homMk
    (show a.down ⟶ (colour a i).down from
      ⟨(fun j => if j = i then some (0 : Fin 1) else none, fun _ => [i]), by
        refine ⟨fun _ => List.nodup_singleton _, fun j l => ?_, fun j hj l h => ?_,
          fun _ hl => ⟨[], i, rfl, hl, fun _ h => absurd h List.not_mem_nil⟩⟩
        · have hl : l = (0 : Fin 1) := Fin.fin_one_eq_zero l
          subst hl
          by_cases h : j = i <;> simp [h]
        · change (if j = i then some (0 : Fin 1) else none) = some l at h
          split_ifs at h with hji
          exact hji ▸ hj⟩)

/-- The part of `LM^⊗` on the algebra colour: the full subcomplex on the objects without a module
point. -/
def algebraPart : base.Subcomplex :=
  InfinityCat.fullSubcomplex base {x | (nerveEquiv x).down.2 = ∅}

/-- The object `(⟨1⟩, {1})`, the module colour. -/
def modulePt : base _⦋0⦌ :=
  basePt (LMObj.mk 1 Set.univ)

end Base

variable (V : SymmetricMonoidalInfinityCategory.{u + 1})

/-- `V` over the algebra part of `LM^⊗`, its underlying monoidal ∞-category. -/
def restricted : SSet.{u + 1} :=
  pullback V.proj (algebraPart.ι ≫ baseToFin)

/-- The map of `restricted V` to `LM^⊗`. -/
def restrictedProj : restricted V ⟶ base :=
  pullback.snd _ _ ≫ algebraPart.ι

/-- A module over `V` in stable cocomplete ∞-categories: an ∞-category over `LM^⊗` which is a
coCartesian fibration with the Segal condition, whose part on the algebra colour is `V`, whose
fibre over the module colour is stable and presentable, and which is compatible with small
colimits, so that the fibres over both colours are cocomplete and every operation, in particular
the action, preserves colimits in each variable.

See more: gaitsgory-rozenblyum-vol1 p.53
See more: gaitsgory-rozenblyum-vol1 p.88
Convention: for any symmetric monoidal ∞-category `V`, not `Vect` alone; cocomplete means presentable, as throughout the book (p.88); the fibration over `LM^⊗` stands for the functor that it classifies; so that maps can fix `V` strictly, its inclusion is a monomorphism, which every module satisfies up to equivalence. -/
structure VectModule : Type (u + 2) where
  /-- The total space. -/
  total : SSet.{u + 1}
  /-- The map to `LM^⊗`. -/
  proj : total ⟶ base
  /-- It is a coCartesian fibration. -/
  isCoCartesianFibration : IsCoCartesianFibration proj
  /-- The fibre over an object is the product of the fibres over its colours. -/
  segal (a : LMObj) :
    ∃ F : ∀ i, (InfinityCat.fibre proj (basePt a) : SSet.{u + 1}) ⟶
        InfinityCat.fibre proj (basePt (colour a i)),
      (∀ i, IsAssociatedFunctor proj (nerve.edgeMk (rho a i)) (F i)) ∧ IsEquivalence (Pi.lift F)
  /-- It is compatible with small colimits. -/
  isCompatibleWithColimits (K : SSet.{u + 1}) : (∀ n, Small.{u} (K.obj n)) →
    IsCompatibleWithColimitsOfShape K baseToFin proj
  /-- The module is stable. -/
  isStable : IsStableCategory (InfinityCat.fibre proj modulePt : SSet.{u + 1})
  /-- The module is presentable. -/
  isPresentable : SSet.IsPresentable.{u} (InfinityCat.fibre proj modulePt : SSet.{u + 1})
  /-- The coefficients, inside the total space. -/
  coefficients : restricted V ⟶ total
  /-- They lie over the algebra colour. -/
  coefficients_proj : coefficients ≫ proj = restrictedProj V
  /-- They form a simplicial subset, so that functors can fix them strictly. -/
  mono_coefficients : Mono coefficients
  /-- They are equivalent to the part on the algebra colour. -/
  coefficients_equivalence : ∃ e : restricted V ⟶ (algebraPart.preimage proj : SSet.{u + 1}),
    e ≫ (algebraPart.preimage proj).ι = coefficients ∧ IsEquivalence e

namespace VectModule

variable {V} (X Y Z : VectModule V)

/-- A map of total spaces is a *morphism of modules* if it sends coCartesian edges to coCartesian
edges and preserves small colimits on the module colour.  That it is over `LM^⊗` and fixes the
coefficients is asked by `VectModule.mappingSpace`. -/
def IsModuleMap (F : X.total ⟶ Y.total) : Prop :=
  (∀ e, IsCoCartesianEdge X.proj e → IsCoCartesianEdge Y.proj (F.app _ e)) ∧
    ∃ G : (InfinityCat.fibre X.proj modulePt : SSet.{u + 1}) ⟶ InfinityCat.fibre Y.proj modulePt,
      G ≫ (InfinityCat.fibre Y.proj modulePt).ι = (InfinityCat.fibre X.proj modulePt).ι ≫ F ∧
        ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → InfinityCat.PreservesColimitsOfShape K G

/-- The simplices of functors that lie strictly over `LM^⊗` and fix the coefficients. -/
def relativePart : (sHom X.total Y.total).Subcomplex where
  obj _ := {s | (∀ c a x, Y.proj.app c (s.app c a x) = X.proj.app c x) ∧
    ∀ c a v, s.app c a (X.coefficients.app c v) = Y.coefficients.app c v}
  map _ _ hs := ⟨fun c _ x => hs.1 c _ x, fun c _ v => hs.2 c _ v⟩

/-- The mapping space of modules: the components of the core of the functors over `LM^⊗` under
the coefficients at the morphisms of modules. -/
def mappingSpace : (sHom X.total Y.total).Subcomplex :=
  InfinityCat.core (sHom X.total Y.total) ⊓ relativePart X Y ⊓
    InfinityCat.fullSubcomplex (sHom X.total Y.total)
      {v | IsModuleMap X Y ((homEquiv' X.total Y.total).symm v)}

variable {X Y Z}

theorem isModuleMap_id (X : VectModule V) : IsModuleMap X X (𝟙 X.total) :=
  ⟨fun _ h => h, 𝟙 _, by rw [Category.id_comp, Category.comp_id],
    fun _ _ _ _ hx => by rwa [Category.comp_id]⟩

theorem isModuleMap_comp {f : X.total ⟶ Y.total} {g : Y.total ⟶ Z.total}
    (hf : IsModuleMap X Y f) (hg : IsModuleMap Y Z g) : IsModuleMap X Z (f ≫ g) := by
  obtain ⟨hf₁, G, hG, hG'⟩ := hf
  obtain ⟨hg₁, H, hH, hH'⟩ := hg
  refine ⟨fun e he => hg₁ _ (hf₁ e he), G ≫ H, ?_, fun K hK h x hx => ?_⟩
  · rw [Category.assoc, hH, reassoc_of% hG]
  · rw [← Category.assoc]
    exact hH' K hK _ _ (hG' K hK h x hx)

variable (V) in
/-- The simplicial category of modules over `V`. -/
def modules : SimplicialSubcategory SSet.{u + 1} (VectModule V) where
  obj := total
  hom := mappingSpace
  id_mem X := by
    refine ⟨⟨fun e => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun v => ?_⟩
    · obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
      exact isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl (isInvertibleEdge_id _)
    · obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
      simpa using isModuleMap_id X
  comp_mem {X Y Z Δ a b} ha hb := by
    refine ⟨⟨fun e => ?_, fun c t x => ?_, fun c t v => ?_⟩, fun v => ?_⟩
    · refine isInvertibleEdge_of_edge_eq ?_ ((InfinityCat.IsInvertibleEdge.of_prod
        (e := Edge.mk' (X := (sHom X.total Y.total ⊗ sHom Y.total Z.total : SSet.{u + 1}))
          ((sHom X.total Y.total).map e.op a, (sHom Y.total Z.total).map e.op b))
        (isInvertibleEdge_of_edge_eq rfl (ha.1.1 e))
        (isInvertibleEdge_of_edge_eq rfl (hb.1.1 e))).map (sHomComp X.total Y.total Z.total))
      exact (NatTrans.naturality_apply (sHomComp X.total Y.total Z.total) e.op
        (show (sHom X.total Y.total ⊗ sHom Y.total Z.total : SSet.{u + 1}).obj Δ from (a, b)))
    · exact (hb.1.2.1 c t _).trans (ha.1.2.1 c t x)
    · exact (congrArg (b.app c t) (ha.1.2.2 c t v)).trans (hb.1.2.2 c t v)
    · change IsModuleMap X Z ((homEquiv' _ _).symm _)
      have h := NatTrans.naturality_apply (sHomComp X.total Y.total Z.total) v.op
        (show (sHom X.total Y.total ⊗ sHom Y.total Z.total : SSet.{u + 1}).obj Δ from (a, b))
      have key := isModuleMap_comp (ha.2 v) (hb.2 v)
      rw [← (homEquiv' X.total Z.total).symm_apply_apply
        ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _), CoherentNerve.homEquiv'_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
      exact h ▸ key

end VectModule

/-- The stable ∞-category `Vect` of complexes of `k`-vector spaces with the tensor product over `k`,
as the modules over the ground field. -/
def vect (k : Type u) [Field k] [CharZero k] : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, vectProj k, isSymmetricMonoidal_modProj _⟩

end DGCatContOver

/-- The ∞-category `DGCat^cont` of differential graded categories over a field `k`: the modules,
among stable cocomplete ∞-categories, over the ∞-category `Vect` of complexes of `k`-vector
spaces, and the colimit-preserving exact functors compatible with the module structures.  The
mapping spaces consist of the functors over `LM^⊗` that are the identity on `Vect`, and their
invertible transformations; the ∞-category is the coherent nerve of the resulting simplicial
category.

See more: gaitsgory-rozenblyum-vol1 p.53
See more: grady-pavlov-geometric-cobordism-hypothesis p.19
See more: gaitsgory-rozenblyum-vol1 p.53
See more: gaitsgory-rozenblyum-vol1 p.49
See more: gaitsgory-rozenblyum-vol1 p.88
Convention: `k` has characteristic zero (p.49) and cocomplete means presentable (p.88), as throughout the book; a module is given as a coCartesian fibration over `LM^⊗` compatible with colimits, which stands for the functor that it classifies; colimits are those of the size of the universe of `k`. -/
def DGCatContOver (k : Type u) [Field k] [CharZero k] : SSet.{u + 2} :=
  SimplicialNerve (DGCatContOver.VectModule.modules (DGCatContOver.vect k)).Obj

end

end SSet
