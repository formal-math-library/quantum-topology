/-
Spaces of maps of families along functors that are homotopy equivalences on spaces of maps.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.InfinityCat.OperadicNervePush
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy equivalences on spaces of maps of families

Let `C` be a topological category with underlying sets in which all underlying maps are injective
and finite families have disjoint unions.  The space of maps between two families is the disjoint
union, over the maps `α` of pointed index sets, of the products over `j` of the spaces of maps
from the union of the members over `j` to the member `j` of the target.  So a functor to another
such category that preserves these unions and is a homotopy equivalence on spaces of maps is one
on spaces of maps of families.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_sigmaMap`: disjoint unions of homotopy equivalences.
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_familyFunctor`: the statement on families.
-/

universe u

open CategoryTheory Topology InfinityCat InfinityCat.OperadicNerve ChainFactorization
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A disjoint union of homotopy equivalences is a homotopy equivalence. -/
theorem exists_homotopyEquiv_sigmaMap {ι : Type*} {A B : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (e : ∀ i, ContinuousMap.HomotopyEquiv (A i) (B i)) :
    ∃ E : ContinuousMap.HomotopyEquiv (Σ i, A i) (Σ i, B i),
      ∀ p, E.toFun p = ⟨p.1, (e p.1).toFun p.2⟩ := by
  refine ⟨⟨⟨Sigma.map id fun i => (e i).toFun, Continuous.sigma_map fun i => map_continuous _⟩,
    ⟨Sigma.map id fun i => (e i).invFun, Continuous.sigma_map fun i => map_continuous _⟩,
    ?_, ?_⟩, fun _ => rfl⟩
  · let H := fun i => (e i).left_inv.some
    exact ⟨
      { toFun := fun q => ⟨q.2.1, H q.2.1 (q.1, q.2.2)⟩
        continuous_toFun := ProdSumDom.continuous_prod_sigma fun i =>
          continuous_sigmaMk.comp (map_continuous (H i))
        map_zero_left := fun p => congrArg (Sigma.mk p.1) ((H p.1).apply_zero p.2)
        map_one_left := fun p => congrArg (Sigma.mk p.1) ((H p.1).apply_one p.2) }⟩
  · let H := fun i => (e i).right_inv.some
    exact ⟨
      { toFun := fun q => ⟨q.2.1, H q.2.1 (q.1, q.2.2)⟩
        continuous_toFun := ProdSumDom.continuous_prod_sigma fun i =>
          continuous_sigmaMk.comp (map_continuous (H i))
        map_zero_left := fun p => congrArg (Sigma.mk p.1) ((H p.1).apply_zero p.2)
        map_one_left := fun p => congrArg (Sigma.mk p.1) ((H p.1).apply_one p.2) }⟩

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {X Y : Fam U hC}

section Memberwise

variable (hinj : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f))
  {S : Fin Y.1 → C}

/-- Maps into the members, one for each index, form a map of families. -/
def memberwise (g : ∀ j, S j ⟶ Y.2 j) : Fam.ofFn U hC S ⟶ Y :=
  ⟨fun j => Sum.inr ⟨j, g j⟩, fun _ _ f _ => hinj f, fun _ _ _ _ _ hjj' hf hf' =>
    absurd ((congrArg Sigma.fst (Sum.inr.inj hf)).trans
      (congrArg Sigma.fst (Sum.inr.inj hf')).symm) hjj'⟩

/-- The map of families given by maps into the members keeps the indices. -/
theorem index_memberwise (g : ∀ j, S j ⟶ Y.2 j) :
    Fam.Hom.index (memberwise hinj g) = some :=
  rfl

/-- The map of families depends continuously on the maps into the members. -/
theorem continuous_memberwise :
    Continuous (memberwise (hC := hC) hinj : (∀ j, S j ⟶ Y.2 j) → (Fam.ofFn U hC S ⟶ Y)) :=
  continuous_induced_rng.2 (continuous_pi fun j =>
    continuous_inr.comp (continuous_sigmaMk.comp (continuous_apply j)))

end Memberwise

section Glue

variable (hinj : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f))
  {S : (Fin X.1 → Option (Fin Y.1)) → Fin Y.1 → C}
  {inc : ∀ α j (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ S α j}
  (hS : ∀ α j, IsDisjointUnion U (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (S α j)
    (inc α j))

/-- A map of pointed index sets and maps out of the unions give a map of families. -/
def glueHom (p : Σ α, ∀ j, S α j ⟶ Y.2 j) : X ⟶ Y :=
  Fam.pushHom X p.1 (S p.1) (inc p.1) (hS p.1) ≫ memberwise hinj p.2

/-- The index map of the glued map. -/
theorem index_glueHom (p : Σ α, ∀ j, S α j ⟶ Y.2 j) :
    Fam.Hom.index (glueHom hinj hS p) = p.1 := by
  funext i
  rw [glueHom, Fam.Hom.index_comp, Fam.index_pushHom, index_memberwise]
  cases p.1 i <;> rfl

/-- Glueing is continuous. -/
theorem continuous_glueHom : Continuous (glueHom hinj hS) :=
  continuous_sigma fun α =>
    (Fam.continuous_comp_hom X (Fam.ofFn U hC (S α)) Y).comp
      (f := fun g => (Fam.pushHom X α (S α) (inc α) (hS α), memberwise hinj g))
      (continuous_const.prodMk (continuous_memberwise hinj))

/-- Glueing is injective. -/
theorem injective_glueHom : Function.Injective (glueHom hinj hS) := by
  rintro ⟨α, g⟩ ⟨α', g'⟩ h
  obtain rfl : α = α' := by
    have h' := congrArg Fam.Hom.index h
    rwa [index_glueHom, index_glueHom] at h'
  have h' : memberwise (hC := hC) hinj g = memberwise hinj g' :=
    Fam.eq_of_pushHom_comp_eq X α (S α) (inc α) (hS α) rfl h
  exact congrArg (Sigma.mk α) (funext fun j =>
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrFun (congrArg Subtype.val h') j))).2)

/-- The maps with one index map are glued from continuously varying maps out of the unions. -/
theorem exists_continuous_restrictions (α : Fin X.1 → Option (Fin Y.1)) :
    ∃ g : {F : X ⟶ Y // Fam.Hom.index F = α} → ∀ j, S α j ⟶ Y.2 j,
      Continuous g ∧ ∀ F, glueHom hinj hS ⟨α, g F⟩ = F.1 := by
  obtain ⟨y, hy, hidx, hyF⟩ := Fam.exists_pushHom_comp_eq X α (S α) (inc α) (hS α)
    (fun F : {F : X ⟶ Y // Fam.Hom.index F = α} => F.1) continuous_subtype_val some
    fun F i => (congrFun F.2 i).trans (by cases α i <;> rfl)
  choose g hg using fun F j => Fam.Hom.exists_of_index_eq_some (y F) (congrFun (hidx F) j)
  have he : ∀ F, memberwise (hC := hC) hinj (g F) = y F := fun F =>
    Subtype.ext (funext fun j => (hg F j).symm)
  refine ⟨g, continuous_pi fun j => ?_, fun F => ?_⟩
  · have hj : IsEmbedding fun f : S α j ⟶ Y.2 j =>
        (Sum.inr ⟨j, f⟩ : Fam.Component (Fam.ofFn U hC (S α)) Y j) :=
      IsEmbedding.inr.comp (@IsEmbedding.sigmaMk _ (fun m => S α j ⟶ Y.2 m) _ j)
    refine hj.continuous_iff.2 ?_
    exact (((continuous_apply j).comp (continuous_subtype_val.comp hy)).congr fun F => hg F j)
  · change Fam.pushHom X α (S α) (inc α) (hS α) ≫ memberwise hinj (g F) = F.1
    rw [he]
    exact hyF F

/-- Glueing is bijective. -/
theorem bijective_glueHom : Function.Bijective (glueHom hinj hS) :=
  ⟨injective_glueHom hinj hS, fun F =>
    let ⟨g, _, hg⟩ := exists_continuous_restrictions hinj hS (Fam.Hom.index F)
    ⟨⟨_, g ⟨F, rfl⟩⟩, hg ⟨F, rfl⟩⟩⟩

/-- Maps of families are maps of pointed index sets with maps out of the unions. -/
def glueHomeomorph : (Σ α, ∀ j, S α j ⟶ Y.2 j) ≃ₜ (X ⟶ Y) where
  toEquiv := Equiv.ofBijective _ (bijective_glueHom hinj hS)
  continuous_toFun := continuous_glueHom hinj hS
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun F₀ => ?_
    obtain ⟨g, hg, hgF⟩ := exists_continuous_restrictions hinj hS (Fam.Hom.index F₀)
    refine ContinuousOn.continuousAt (s := {F | Fam.Hom.index F = Fam.Hom.index F₀}) ?_
      (((Fam.isLocallyConstant_hom_index X Y).isOpen_fiber _).mem_nhds rfl)
    refine continuousOn_iff_continuous_domRestrict.2 (((@continuous_sigmaMk _
      (fun α => ∀ j, S α j ⟶ Y.2 j) _ (Fam.Hom.index F₀)).comp hg).congr fun F => ?_)
    exact (((Equiv.ofBijective _ (bijective_glueHom hinj hS)).symm_apply_eq
      (x := F.1) (y := ⟨_, g F⟩)).2 (hgF F).symm).symm

end Glue

variable {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G : C ⥤ C'}

/-- **A functor that preserves disjoint unions and is a homotopy equivalence on spaces of maps is
one on spaces of maps of families.** -/
theorem exists_homotopyEquiv_familyFunctor (hG : KeepsDisjoint U U' G)
    (hinj : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f))
    (hinj' : ∀ {a b : C'} (f : a ⟶ b), Function.Injective (U'.map f))
    (hU : ∀ (ι : Type) [Finite ι] (M : ι → C), ∃ (S : C) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion U M S inc ∧
        IsDisjointUnion U' (fun i => G.obj (M i)) (G.obj S) fun i => G.map (inc i))
    (he : ∀ a b : C, ∃ e : ContinuousMap.HomotopyEquiv (a ⟶ b) (G.obj a ⟶ G.obj b),
      ∀ f, e.toFun f = G.map f) (X Y : Fam U hC) :
    ∃ e : ContinuousMap.HomotopyEquiv (X ⟶ Y)
        (familyObj (U' := U') (hC' := hC') G X ⟶ familyObj G Y),
      ∀ F, e.toFun F = (familyFunctor hG).map F := by
  choose S inc hS hS' using fun (α : Fin X.1 → Option (Fin Y.1)) (j : Fin Y.1) =>
    hU {i : Fin X.1 // α i = some j} fun i => X.2 i
  choose e hee using fun α (j : Fin Y.1) => he (S α j) (Y.2 j)
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_sigmaMap
    fun α => ContinuousMap.HomotopyEquiv.piCongrRight fun j => e α j
  let g := glueHomeomorph (hC := hC) hinj hS
  let g' := glueHomeomorph (X := familyObj (U' := U') (hC' := hC') G X) (Y := familyObj G Y)
    (S := fun α j => G.obj (S α j)) (inc := fun α j i => G.map (inc α j i)) hinj' hS'
  refine ⟨(g.symm.toHomotopyEquiv.trans E).trans g'.toHomotopyEquiv, fun F => ?_⟩
  obtain ⟨⟨α, f⟩, rfl⟩ := g.surjective F
  change g' (E.toFun (g.symm (g ⟨α, f⟩))) = _
  rw [g.symm_apply_apply, hE]
  change Fam.pushHom (familyObj (U' := U') (hC' := hC') G X) α (fun j => G.obj (S α j))
      (fun j i => G.map (inc α j i)) (hS' α) ≫
        memberwise (Y := familyObj G Y) hinj' (fun j => (e α j).toFun (f j)) =
    (familyFunctor hG).map (Fam.pushHom X α (S α) (inc α) (hS α) ≫ memberwise hinj f)
  rw [Functor.map_comp]
  have hp : (familyFunctor (hC' := hC') hG).map (Fam.pushHom X α (S α) (inc α) (hS α)) =
      Fam.pushHom (familyObj G X) α (fun j => G.obj (S α j))
        (fun j i => G.map (inc α j i)) (hS' α) := by
    refine Subtype.ext (funext fun i => ?_)
    change componentMap G ((Fam.pushHom X α (S α) (inc α) (hS α)).1 i) = _
    rcases hi : α i with _ | j
    · rw [Fam.pushHom_apply_of_eq_none _ _ _ _ (hS α) hi]
      exact (Fam.pushHom_apply_of_eq_none _ _ _ _ (hS' α) hi).symm
    · rw [Fam.pushHom_apply_of_eq_some _ _ _ _ (hS α) hi]
      exact (Fam.pushHom_apply_of_eq_some _ _ _ _ (hS' α) hi).symm
  rw [hp]
  exact congrArg (_ ≫ ·) (congrArg (memberwise (Y := familyObj G Y) hinj')
    (funext fun j => hee α j (f j)))

end FieldTheoryResults.DefectTriple

end
