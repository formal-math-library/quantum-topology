import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnMap
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.QuasiIso
import Mathlib.Order.WithBot

/-!
# Systems of complexes of modules on the intersections of affine opens

Complexes of modules over the functions on the intersections of finitely many affine opens, with
semilinear restriction maps, form diagrams of complexes of sheaves indexed by finite sets of
indices, the empty set going to zero.

## Main definitions and results

* `AlgebraicGeometry.AffineSystem`: these systems, with their category;
* `AlgebraicGeometry.AffineSystem.toModules`: the diagrams of sheaves;
* `AlgebraicGeometry.AffineSystem.isKFlatQuasicoherent_cech`: K-flatness of the Čech complexes;
* `AlgebraicGeometry.AffineSystem.quasiIso_cech_map`: they preserve levelwise quasi-isomorphisms.
-/

universe u

open CategoryTheory Limits Opposite ZeroObject

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {X : Scheme.{u}} [X.IsSeparated] {ι : Type u} {U : ι → X.Opens}

/-- On a separated scheme, a non-empty finite intersection of affine opens is affine. -/
lemma isAffineOpen_finset_inf (hU : ∀ i, IsAffineOpen (U i)) {s : Finset ι} (hs : s.Nonempty) :
    IsAffineOpen (s.inf U) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hU i
  | cons i s his hs ih =>
    rw [Finset.inf_cons]
    exact (hU i).inf ih

/-- The intersection at an index set is affine. In this form, with variables as arguments, the
proof is not abstracted inside definitions. -/
lemma isAffineOpen_index_inf (hU : ∀ i, IsAffineOpen (U i)) (s : {s : Finset ι // s.Nonempty}) :
    IsAffineOpen (s.1.inf U) :=
  isAffineOpen_finset_inf hU s.2

omit [X.IsSeparated] in
/-- Larger index sets have smaller intersections. -/
lemma inf_le_inf_of_le {s t : {s : Finset ι // s.Nonempty}} (h : s ≤ t) :
    t.1.inf U ≤ s.1.inf U :=
  Finset.inf_mono (f := U) h

variable (U) in
/-- A system of complexes of modules over the functions on the finite intersections. -/
structure AffineSystem where
  /-- The complex at an index set. -/
  obj (s : {s : Finset ι // s.Nonempty}) : CochainComplex (ModuleCat.{u} Γ(X, s.1.inf U)) ℤ
  /-- The restriction maps. -/
  map {s t : {s : Finset ι // s.Nonempty}} (h : s ≤ t) (n : ℤ) :
    (obj s).X n →ₛₗ[(X.presheaf.map (homOfLE (inf_le_inf_of_le (U := U) h)).op).hom] (obj t).X n
  map_d {s t : {s : Finset ι // s.Nonempty}} (h : s ≤ t) (n m : ℤ) (x : (obj s).X n) :
    map h m ((obj s).d n m x) = (obj t).d n m (map h n x)
  map_id (s : {s : Finset ι // s.Nonempty}) (n : ℤ) (x : (obj s).X n) :
    map (le_refl s) n x = x
  map_comp {r s t : {s : Finset ι // s.Nonempty}} (h : r ≤ s) (h' : s ≤ t) (n : ℤ)
    (x : (obj r).X n) : map (h.trans h') n x = map h' n (map h n x)

namespace AffineSystem

/-- A map of systems: maps of complexes commuting with the restrictions. -/
@[ext]
structure Hom (A B : AffineSystem U) where
  /-- The map at an index set. -/
  app (s : {s : Finset ι // s.Nonempty}) : A.obj s ⟶ B.obj s
  comm {s t : {s : Finset ι // s.Nonempty}} (h : s ≤ t) (n : ℤ) (x : (A.obj s).X n) :
    (app t).f n (A.map h n x) = B.map h n ((app s).f n x)

instance : Category (AffineSystem U) where
  Hom := Hom
  id A := ⟨fun _ ↦ 𝟙 _, fun _ _ _ ↦ rfl⟩
  comp φ ψ := ⟨fun s ↦ φ.app s ≫ ψ.app s, fun {s t} h n x ↦ by
    change (ψ.app t).f n ((φ.app t).f n _) = _
    rw [φ.comm, ψ.comm]
    rfl⟩

omit [X.IsSeparated] in
@[simp] lemma id_app (A : AffineSystem U) (s : {s : Finset ι // s.Nonempty}) :
    Hom.app (𝟙 A) s = 𝟙 (A.obj s) := rfl

omit [X.IsSeparated] in
@[simp] lemma comp_app {A B C : AffineSystem U} (φ : A ⟶ B) (ψ : B ⟶ C)
    (s : {s : Finset ι // s.Nonempty}) : Hom.app (φ ≫ ψ) s = φ.app s ≫ ψ.app s := rfl

variable (hU : ∀ i, IsAffineOpen (U i))

/-- The functor to sheaves at an index set. -/
def sheafFunctor (s : {s : Finset ι // s.Nonempty}) :
    CochainComplex (ModuleCat.{u} Γ(X, s.1.inf U)) ℤ ⥤ CochainComplex X.Modules ℤ :=
  ((isAffineOpen_index_inf hU s).moduleOn.mapHomologicalComplex _).byValue

/-- The functor to sheaves at an index set preserves quasi-isomorphisms. -/
theorem quasiIso_sheafFunctor_map (s : {s : Finset ι // s.Nonempty})
    {K L : CochainComplex (ModuleCat.{u} Γ(X, s.1.inf U)) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((sheafFunctor hU s).map f) := by
  -- replacing the functor by an equal one keeps the kernel from unfolding it at the morphism
  have key : ∀ F, F = (isAffineOpen_index_inf hU s).moduleOn.mapHomologicalComplex
      _ → QuasiIso (F.map f) := by
    rintro F rfl
    exact (isAffineOpen_index_inf hU s).quasiIso_moduleOn f
  exact key _ (Functor.byValue_eq _)

/-- The functor to sheaves at an index set sends K-flat complexes to K-flat complexes of
quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_sheafFunctor_obj (s : {s : Finset ι // s.Nonempty})
    {K : CochainComplex (ModuleCat.{u} Γ(X, s.1.inf U)) ℤ} (hK : K.IsKFlat) :
    Scheme.isKFlatQuasicoherent X ((sheafFunctor hU s).obj K) := by
  -- as above, for the value at an object
  have key : ∀ F, F = (isAffineOpen_index_inf hU s).moduleOn.mapHomologicalComplex
      _ → Scheme.isKFlatQuasicoherent X (F.obj K) := by
    rintro F rfl
    exact (isAffineOpen_index_inf hU s).isKFlatQuasicoherent_moduleOn hK
  exact key _ (Functor.byValue_eq _)

variable {hU} (A : AffineSystem U)

variable (hU) in
/-- The complexes of sheaves of a system, with zero at the bottom. -/
def indexedObj : WithBot {s : Finset ι // s.Nonempty} → CochainComplex X.Modules ℤ
  | none => 0
  | some s => (sheafFunctor hU s).obj (A.obj s)

variable (hU) in
/-- The restriction between the complexes of sheaves of a system. -/
def sheafMap {s t : {s : Finset ι // s.Nonempty}} (h : s ≤ t) :
    (sheafFunctor hU s).obj (A.obj s) ⟶ (sheafFunctor hU t).obj (A.obj t) where
  f n := (isAffineOpen_index_inf hU s).moduleOnMap (isAffineOpen_index_inf hU t)
    (inf_le_inf_of_le h) (A.map h n)
  comm' n m _ := IsAffineOpen.moduleOnMap_naturality (inf_le_inf_of_le h) (A.map h n)
    (A.map h m) _ _ (A.map_d h n m)

/-- The restriction of an index set to itself is the identity. -/
theorem sheafMap_id (s : {s : Finset ι // s.Nonempty}) :
    A.sheafMap hU (le_refl s) = 𝟙 ((sheafFunctor hU s).obj (A.obj s)) :=
  HomologicalComplex.hom_ext _ _ fun n ↦
    IsAffineOpen.moduleOnMap_id (A.map (le_refl s) n) (A.map_id s n)

/-- The restrictions compose. -/
theorem sheafMap_comp {r s t : {s : Finset ι // s.Nonempty}} (h : r ≤ s) (h' : s ≤ t) :
    A.sheafMap hU h ≫ A.sheafMap hU h' = A.sheafMap hU (h.trans h') :=
  HomologicalComplex.hom_ext _ _ fun n ↦
    IsAffineOpen.moduleOnMap_comp _ _ (A.map h n) (A.map h' n) _ (A.map_comp h h' n)

/-- The restrictions are natural in the system. -/
theorem sheafMap_naturality {A B : AffineSystem U} (φ : A ⟶ B)
    {s t : {s : Finset ι // s.Nonempty}} (h : s ≤ t) :
    A.sheafMap hU h ≫ (sheafFunctor hU t).map (φ.app t) =
      (sheafFunctor hU s).map (φ.app s) ≫ B.sheafMap hU h :=
  HomologicalComplex.hom_ext _ _ fun n ↦
    IsAffineOpen.moduleOnMap_naturality _ (A.map h n) (B.map h n) _ _
      fun x ↦ (φ.comm h n x).symm

variable (hU) in
/-- The restrictions between the complexes of sheaves of a system, with zero at the bottom. -/
def indexedMap : ∀ {a b : WithBot {s : Finset ι // s.Nonempty}}, a ≤ b →
    (A.indexedObj hU a ⟶ A.indexedObj hU b)
  | none, _, _ => 0
  | some _, some _, h => A.sheafMap hU (WithBot.coe_le_coe.1 h)
  | some s, none, h => absurd h (WithBot.not_coe_le_bot s)

variable (hU) in
/-- The diagram of sheaves of a system on index sets with a bottom. -/
def indexed : WithBot {s : Finset ι // s.Nonempty} ⥤ CochainComplex X.Modules ℤ where
  obj := A.indexedObj hU
  map f := A.indexedMap hU (leOfHom f)
  map_id := by
    rintro (_ | s)
    · exact (isZero_zero _).eq_of_src _ _
    · exact A.sheafMap_id s
  map_comp := by
    rintro (_ | r) (_ | s) (_ | t) f g
    all_goals first
      | exact (isZero_zero _).eq_of_src _ _
      | exact absurd (leOfHom f) (WithBot.not_coe_le_bot r)
      | exact absurd (leOfHom g) (WithBot.not_coe_le_bot s)
      | exact (A.sheafMap_comp (WithBot.coe_le_coe.1 (leOfHom f))
          (WithBot.coe_le_coe.1 (leOfHom g))).symm

variable (hU) in
/-- The natural map of diagrams of a map of systems. -/
def indexedNatTrans {A B : AffineSystem U} (φ : A ⟶ B) : A.indexed hU ⟶ B.indexed hU where
  app
    | none => 0
    | some s => (sheafFunctor hU s).map (φ.app s)
  naturality := by
    rintro (_ | s) (_ | t) f
    · exact (isZero_zero _).eq_of_src _ _
    · exact (isZero_zero _).eq_of_src _ _
    · exact absurd (leOfHom f) (WithBot.not_coe_le_bot s)
    · exact sheafMap_naturality φ (WithBot.coe_le_coe.1 (leOfHom f))

variable (ι) in
/-- A finite set as an index: the bottom for the empty set. -/
def index (s : Finset ι) : WithBot {s : Finset ι // s.Nonempty} :=
  if h : s.Nonempty then some ⟨s, h⟩ else none

omit [X.IsSeparated] in
lemma index_of_nonempty {s : Finset ι} (h : s.Nonempty) : index ι s = some ⟨s, h⟩ :=
  dif_pos h

omit [X.IsSeparated] in
lemma monotone_index : Monotone (index ι) := by
  intro s t h
  by_cases hs : s.Nonempty
  · rw [index_of_nonempty hs, index_of_nonempty (hs.mono h)]
    exact WithBot.coe_le_coe.2 h
  · rw [index, dif_neg hs]
    exact bot_le

variable (hU) in
/-- The diagrams of sheaves on finite sets of indices of systems. -/
def toModules : AffineSystem U ⥤ Finset ι ⥤ CochainComplex X.Modules ℤ where
  obj A := (monotone_index (ι := ι)).functor ⋙ A.indexed hU
  map φ := Functor.whiskerLeft (monotone_index (ι := ι)).functor (indexedNatTrans hU φ)
  map_id A := by
    refine NatTrans.ext (funext fun s ↦ ?_)
    change (indexedNatTrans hU (𝟙 A)).app (index ι s) = 𝟙 (A.indexedObj hU (index ι s))
    rcases index ι s with _ | s
    · exact (isZero_zero _).eq_of_src _ _
    · exact (sheafFunctor hU s).map_id _
  map_comp {A B C} φ ψ := by
    refine NatTrans.ext (funext fun s ↦ ?_)
    change (indexedNatTrans hU (φ ≫ ψ)).app (index ι s) =
      (indexedNatTrans hU φ).app (index ι s) ≫ (indexedNatTrans hU ψ).app (index ι s)
    rcases index ι s with _ | s
    · exact (isZero_zero _).eq_of_src _ _
    · exact (sheafFunctor hU s).map_comp (φ.app s) (ψ.app s)

variable [LinearOrder ι] [Fintype ι]

/-- The Čech complex of a system of K-flat complexes is a K-flat complex of quasi-coherent
sheaves. -/
theorem isKFlatQuasicoherent_cech (hA : ∀ s, (A.obj s).IsKFlat) :
    Scheme.isKFlatQuasicoherent X
      ((AlternatingCech.cech ι X.Modules).obj ((toModules hU).obj A)) := by
  refine Scheme.isKFlatQuasicoherent_total _ _ fun s hs ↦ ?_
  change Scheme.isKFlatQuasicoherent X (A.indexedObj hU (index ι s))
  have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
  rw [index_of_nonempty hs']
  exact isKFlatQuasicoherent_sheafFunctor_obj hU ⟨s, hs'⟩ (hA ⟨s, hs'⟩)

/-- A levelwise quasi-isomorphism of systems gives a quasi-isomorphism of Čech complexes. -/
theorem quasiIso_cech_map {A B : AffineSystem U} (φ : A ⟶ B) (hφ : ∀ s, QuasiIso (φ.app s)) :
    QuasiIso ((AlternatingCech.cech ι X.Modules).map ((toModules hU).map φ)) := by
  refine AlternatingCech.quasiIso_mapTotal _ _ fun s hs ↦ ?_
  change QuasiIso ((indexedNatTrans hU φ).app (index ι s))
  have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
  rw [index_of_nonempty hs']
  have := hφ ⟨s, hs'⟩
  exact quasiIso_sheafFunctor_map hU ⟨s, hs'⟩ (φ.app ⟨s, hs'⟩)

end AffineSystem

end AlgebraicGeometry
