/-
Simplicial sets presented as nerves of partially ordered sets.
-/
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.OrderedMonoidBar

/-!
# Nerves of partially ordered sets, by values on vertices

A valuation of the vertices of a simplicial set `Q` in a partially ordered set presents `Q` as the
nerve of a set of elements.  A map between two such nerves that keeps the values is an equivalence
exactly when the two sets are equal.

## Main results

* `ComparisonTheorems.CompositeAlgebra.IsPosetNerve`
* `ComparisonTheorems.CompositeAlgebra.IsPosetNerve.isEquivalence_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {P : Type u} [PartialOrder P]

/-- The valuation `val` of the vertices of `Q` presents `Q` as the nerve of the elements of `S`: its
values lie in `S` and increase along edges, maps to `Q` are determined by the values of their
vertices, and every increasing family of elements of `S` comes from a map. -/
structure IsPosetNerve (Q : SSet.{u}) (val : Q _⦋0⦌ → P) (S : Set P) : Prop where
  mem : ∀ z, val z ∈ S
  mono : ∀ e : Q _⦋1⦌, val (Q.δ 1 e) ≤ val (Q.δ 0 e)
  ext : ∀ {X : SSet.{u}} {f g : X ⟶ Q}, (∀ x, val (f.app _ x) = val (g.app _ x)) → f = g
  exists_map : ∀ (X : SSet.{u}) (φ : X _⦋0⦌ → P), (∀ x, φ x ∈ S) →
    (∀ e : X _⦋1⦌, φ (X.δ 1 e) ≤ φ (X.δ 0 e)) → ∃ f : X ⟶ Q, ∀ x, val (f.app _ x) = φ x

/-- The ends of the edge of a simplex between two of its vertices. -/
theorem δ_map_mkOfLe (X : SSet.{u}) {m : SimplexCategoryᵒᵖ} (x : X.obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    X.δ 1 (X.map (SimplexCategory.mkOfLe i j h).op x) =
        X.map (SimplexCategory.const ⦋0⦌ m.unop i).op x ∧
      X.δ 0 (X.map (SimplexCategory.mkOfLe i j h).op x) =
        X.map (SimplexCategory.const ⦋0⦌ m.unop j).op x := by
  constructor
  · change X.map (SimplexCategory.δ 1).op (X.map _ x) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun r : ⦋0⦌ ⟶ m.unop => X.map r.op x)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl)))
  · change X.map (SimplexCategory.δ 0).op (X.map _ x) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun r : ⦋0⦌ ⟶ m.unop => X.map r.op x)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl)))

/-- The nerve of a set of elements of a partially ordered set. -/
theorem isPosetNerve_nerve (S : Set P) :
    IsPosetNerve (nerve S) (fun z => ((nerveEquiv z : S) : P)) S where
  mem z := (nerveEquiv z).2
  mono e := by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact leOfHom f
  ext h := nerve_hom_ext_of_isThin fun v => nerveEquiv.injective (Subtype.ext (h v))
  exists_map X φ hS hφ := by
    have hle : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m),
        Monotone fun i : Fin (m.unop.len + 1) =>
          (⟨φ (X.map (SimplexCategory.const ⦋0⦌ m.unop i).op x), hS _⟩ : S) := fun x i j h => by
      have := hφ (X.map (SimplexCategory.mkOfLe i j h).op x)
      rwa [(δ_map_mkOfLe X x h).1, (δ_map_mkOfLe X x h).2] at this
    refine ⟨{ app := fun m => ↾fun x => (hle x).functor, naturality := fun m m' θ => ?_ },
      fun x => ?_⟩
    · refine ConcreteCategory.hom_ext _ _ fun x => ?_
      refine CategoryTheory.Functor.ext (F := (hle (X.map θ x)).functor) (fun i => ?_)
        fun _ _ _ => Subsingleton.elim _ _
      refine Subtype.ext (congrArg φ ?_)
      change X.map _ (X.map θ x) = X.map _ x
      rw [← Functor.map_comp_apply]
      rfl
    · exact congrArg φ ((congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => X.map r.op x)
        (Subsingleton.elim _ (𝟙 _))).trans (X.map_id_apply _ x))

namespace IsPosetNerve

variable {Q Q' : SSet.{u}} {val : Q _⦋0⦌ → P} {S : Set P} {val' : Q' _⦋0⦌ → P} {S' : Set P}

/-- The nerve of a partially ordered set is a quasicategory. -/
theorem quasicategory (hQ : IsPosetNerve Q val S) : Quasicategory Q := by
  have hS := isPosetNerve_nerve S
  obtain ⟨f, hf⟩ := hS.exists_map Q val hQ.mem hQ.mono
  obtain ⟨g, hg⟩ := hQ.exists_map (nerve S) _ hS.mem hS.mono
  exact quasicategory_of_iso (X := nerve S)
    ⟨g, f, hS.ext fun x => (hf _).trans (hg x), hQ.ext fun x => (hg _).trans (hf x)⟩

/-- A simplicial set isomorphic to the nerve of a set of elements is one. -/
theorem of_iso (hQ : IsPosetNerve Q val S) (i : Q' ≅ Q) :
    IsPosetNerve Q' (fun z => val (i.hom.app _ z)) S where
  mem _ := hQ.mem _
  mono e := by
    rw [δ_naturality_apply, δ_naturality_apply]
    exact hQ.mono _
  ext h := (cancel_mono i.hom).1 (hQ.ext h)
  exists_map X φ hS hφ := by
    obtain ⟨f, hf⟩ := hQ.exists_map X φ hS hφ
    have h : (f ≫ i.inv) ≫ i.hom = f := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ⟨f ≫ i.inv, fun x => (congrArg (fun ψ : X ⟶ Q => val (ψ.app _ x)) h).trans (hf x)⟩

/-- The elements may be read through an isomorphism of partially ordered sets. -/
theorem comp_orderIso {P' : Type u} [PartialOrder P'] (hQ : IsPosetNerve Q val S) (e : P ≃o P') :
    IsPosetNerve Q (fun z => e (val z)) (e '' S) where
  mem z := ⟨_, hQ.mem z, rfl⟩
  mono d := e.monotone (hQ.mono d)
  ext h := hQ.ext fun x => e.injective (h x)
  exists_map X φ hS hφ := by
    obtain ⟨f, hf⟩ := hQ.exists_map X (fun x => e.symm (φ x))
      (fun x => by
        obtain ⟨r, hr, h⟩ := hS x
        rw [← h, e.symm_apply_apply]
        exact hr)
      fun d => e.symm.monotone (hφ d)
    exact ⟨f, fun x => (congrArg e (hf x)).trans (e.apply_symm_apply _)⟩

/-- Naturally equivalent maps to the nerve of a partially ordered set have the same values. -/
theorem val_eq (hQ : IsPosetNerve Q val S) {X : SSet.{u}} {f g : X ⟶ Q}
    (h : AreNaturallyEquivalent f g) (x : X _⦋0⦌) : val (f.app _ x) = val (g.app _ x) := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  have h1 : Q.δ 1 (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)) = (ι₀ ≫ H).app _ x :=
    δ_one_component H x
  have h0 : Q.δ 0 (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)) = (ι₁ ≫ H).app _ x :=
    δ_zero_component H x
  refine le_antisymm ?_ ?_
  · rw [← h1, ← h0]
    exact hQ.mono _
  · obtain ⟨g', -, -, -⟩ := hH x
    have := hQ.mono g'.edge
    rw [g'.src_eq, g'.tgt_eq] at this
    rwa [← h1, ← h0]

/-- A map between the nerves of two sets of elements that keeps the values is an equivalence exactly
when every element of the second set lies in the first. -/
theorem isEquivalence_iff (hQ : IsPosetNerve Q val S) (hQ' : IsPosetNerve Q' val' S')
    {f : Q ⟶ Q'} (hf : ∀ z, val' (f.app _ z) = val z) : IsEquivalence f ↔ S' ⊆ S := by
  constructor
  · rintro ⟨-, -, g, -, hg⟩ r hr
    obtain ⟨y, hy⟩ := hQ'.exists_map Δ[0] (fun _ => r) (fun _ => hr) fun _ => le_rfl
    have h := hQ'.val_eq hg (y.app _ (stdSimplex.obj₀Equiv.symm 0))
    have h' : val (g.app _ (y.app _ (stdSimplex.obj₀Equiv.symm 0))) = r :=
      ((hf _).symm.trans h).trans (hy _)
    rw [← h']
    exact hQ.mem _
  · intro h
    obtain ⟨g, hg⟩ := hQ.exists_map Q' val' (fun y => h (hQ'.mem y)) hQ'.mono
    have : IsIso f := ⟨g, hQ.ext fun z => (hg _).trans (hf z), hQ'.ext fun y => (hf _).trans (hg y)⟩
    have := hQ.quasicategory
    exact isEquivalence_of_isIso f

end IsPosetNerve

end ComparisonTheorems.CompositeAlgebra
