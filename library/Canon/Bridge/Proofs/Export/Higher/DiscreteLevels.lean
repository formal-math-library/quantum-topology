import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Lemmas.HigherCat.Discrete
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping

/-!
# Simplicial spaces with discrete levels

A simplicial space all of whose levels are discrete simplicial sets is discretely fibrant in the
sense of the older part of the library: its spaces of maps out of discrete simplicial spaces are discrete,
and every map of discrete simplicial sets is a Kan fibration.

## Main results

* `Export.isDiscretelyFibrant_of_discreteLevels`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Export

/-- A simplicial set is discrete up to isomorphism when all its structure maps are bijective. -/
theorem bijective_map_of_iso_discrete {A : SSet.{u}} {S : Type u}
    (e : A ≅ HigherCat.discrete.obj S) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    Function.Bijective (A.map f) := by
  have h : A.map f ≫ e.hom.app n = e.hom.app m := e.hom.naturality f
  have : IsIso (A.map f ≫ e.hom.app n) := h ▸ inferInstance
  exact (isIso_iff_bijective _).1 (IsIso.of_isIso_comp_right _ (e.hom.app n))

/-- In a simplicial set with bijective structure maps a structure map depends only on its
degrees. -/
theorem map_eq_of_bijective {A : SSet.{u}}
    (hA : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n), Function.Bijective (A.map f))
    {m n : SimplexCategoryᵒᵖ} (f g : m ⟶ n) : A.map f = A.map g := by
  have key : ∀ k : op (⦋0⦌ : SimplexCategory) ⟶ n,
      k = (SimplexCategory.const n.unop ⦋0⦌ 0).op := fun k =>
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  let p : op (⦋0⦌ : SimplexCategory) ⟶ m := (SimplexCategory.const m.unop ⦋0⦌ 0).op
  have := (isIso_iff_bijective _).2 (hA p)
  rw [← cancel_epi (A.map p), ← A.map_comp, ← A.map_comp, key (p ≫ f), key (p ≫ g)]

/-- A simplicial set with bijective structure maps is isomorphic to a discrete one, so a map
between two of them is a Kan fibration. -/
theorem fibration_of_bijective {A B : SSet.{u}}
    (hA : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n), Function.Bijective (A.map f))
    (hB : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n), Function.Bijective (B.map f))
    (F : A ⟶ B) : Fibration F := by
  rw [fibration_iff]
  intro P Q i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  let e : A ≅ HigherCat.discrete.obj (A _⦋0⦌) :=
    NatIso.ofComponents
      (fun k => (Equiv.ofBijective _ (hA (SimplexCategory.const ⦋0⦌ k.unop 0).op)).toIso)
      fun {k l} f => by
        change A.map f ≫ A.map (SimplexCategory.const ⦋0⦌ l.unop 0).op =
          A.map (SimplexCategory.const ⦋0⦌ k.unop 0).op ≫ 𝟙 _
        rw [Category.comp_id, ← A.map_comp]
        exact map_eq_of_bijective hA _ _
  constructor
  intro u v sq
  obtain ⟨c, hc⟩ := HigherCat.discrete_horn_const n i (u ≫ e.hom)
  let τ : (Δ[n + 1] : SSet.{u}) ⟶ A :=
    SSet.const (Y := HigherCat.discrete.obj (A _⦋0⦌)) c ≫ e.inv
  have hτ : Λ[n + 1, i].ι ≫ τ = u := by
    rw [← Category.assoc, ← hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  refine ⟨⟨{ l := τ, fac_left := hτ, fac_right := ?_ }⟩⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hδ := SSet.horn.ι_ι i j hj
  have h : SSet.stdSimplex.δ j ≫ τ ≫ F = SSet.stdSimplex.δ j ≫ v := by
    rw [← hδ, Category.assoc, Category.assoc]
    exact congrArg (SSet.horn.ι i j hj ≫ ·)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) hτ)).trans sq.w)
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
  exact SSet.yonedaEquiv.injective ((hB _).1 h')

/-- The space of maps from a discrete simplicial space to a simplicial space with bijective
structure maps in every level has bijective structure maps. -/
theorem bijective_map_mapSpace {X : SimplicialObject SSet.{u}}
    (hX : ∀ (k : SimplexCategoryᵒᵖ) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n),
      Function.Bijective ((X.obj k).map f))
    (K : SSet.{u}) {l l' : SimplexCategoryᵒᵖ} (a : l ⟶ l') :
    Function.Bijective ((Canon.mapSpace (Canon.discreteSpace K) X).map a) := by
  -- a map out of `T × Δ[l]` does not see the second coordinate
  have key : ∀ {q : SimplexCategoryᵒᵖ} (φ : (Canon.mapSpace (Canon.discreteSpace K) X).obj q)
      (k m : SimplexCategoryᵒᵖ) (t : K.obj k) (s s' : (SSet.stdSimplex.obj q.unop).obj m),
      (φ.app k).app m (t, s) = (φ.app k).app m (t, s') := by
    intro q φ k m t
    suffices h : ∀ s : (SSet.stdSimplex.obj q.unop).obj m, (φ.app k).app m (t, s) =
        (X.obj k).map ((SimplexCategory.const m.unop q.unop 0).op : q ⟶ m)
          ((φ.app k).app q (t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop))) from
      fun s s' => (h s).trans (h s').symm
    intro s
    rw [map_eq_of_bijective (hX k) ((SimplexCategory.const m.unop q.unop 0).op : q ⟶ m)
      (SSet.stdSimplex.objEquiv s).op]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      ((φ.app k).naturality ((SSet.stdSimplex.objEquiv s).op : q ⟶ m)) _)
    refine congrArg ((φ.app k).app m) (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_))
    change _ = SSet.stdSimplex.objEquiv s ≫ 𝟙 q.unop
    simp
  constructor
  · intro φ ψ h
    refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun m => ?_))
    ext ⟨t, s⟩
    let s' : (SSet.stdSimplex.obj l'.unop).obj m :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop l'.unop 0)
    refine (key φ k m t s ((SSet.stdSimplex.map a.unop).app m s')).trans (Eq.trans ?_
      (key ψ k m t s ((SSet.stdSimplex.map a.unop).app m s')).symm)
    have h₁ := NatTrans.congr_app (NatTrans.congr_app h k) m
    let z : ((Canon.discreteSpace K).obj k).obj m × (SSet.stdSimplex.obj l'.unop).obj m := (t, s')
    exact ConcreteCategory.congr_hom h₁ z
  · intro ψ
    let r : l' ⟶ l := (SimplexCategory.const l.unop l'.unop 0).op
    refine ⟨(Canon.mapSpace (Canon.discreteSpace K) X).map r ψ, ?_⟩
    rw [← Functor.map_comp_apply]
    refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun m => ?_))
    ext ⟨t, s⟩
    exact key ψ k m t _ _

/-- A simplicial space with discrete levels is discretely fibrant in the older sense. -/
theorem isDiscretelyFibrant_of_discreteLevels {X : SimplicialObject SSet.{u}}
    (hX : ∀ n : ℕ, ∃ S : Type u, Nonempty (X _⦋n⦌ ≅ HigherCat.discrete.obj S)) :
    Canon.SimplicialSpace.IsDiscretelyFibrant X := by
  have h : ∀ (k : SimplexCategoryᵒᵖ) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n),
      Function.Bijective ((X.obj k).map f) := by
    intro k
    obtain ⟨S, ⟨e⟩⟩ := hX k.unop.len
    exact fun f => bijective_map_of_iso_discrete e f
  exact fun K L c _ => fibration_of_bijective (bijective_map_mapSpace h L)
    (bijective_map_mapSpace h K) _

end Export
