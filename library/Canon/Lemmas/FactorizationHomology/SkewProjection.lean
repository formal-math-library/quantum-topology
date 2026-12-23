/-
A map from the ∞-category of surfaces to the ∞-operad of locally presentable linear categories
that misses one projection.
-/
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.PrOperad.CellMap.Cells
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# A map that forgets the wrong way

The category with two isomorphic objects and one morphism between any two of them is a zero
category, with functors into it that are isomorphic without being equal.  Over a map `α` of
pointed finite sets a family of objects goes to the conjunctions along the fibres of `α`, with
one exception: the forgetting of the first of two indices is sent to the constant `true` in place
of the projection.  As the isomorphisms between functors to this category are unique, this is a
map to `PrTensor.PrOp k`, to separate conditions on single edges.

* `PrTensor.PrCat.twin k`: the category with the two objects.
* `FactorizationHomology.skewProjection k s`: the map from `Mfld2Op s` to `PrOp k`.
* `FactorizationHomology.skewProjection_app_triangle`: its value on a triangle.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat MonoidalCategory

noncomputable section

namespace PrTensor

variable (k : Type w) [CommRing k]

namespace PrCat

/-- Two copies of the object of the zero category, with its morphisms. -/
abbrev TwinCat : Type (w + 1) :=
  InducedCategory (ZeroCat.{w} k)
    (fun _ : ULift.{w + 1} Bool => (Functor.empty _ : ZeroCat.{w} k))

/-- The morphism between two of the objects. -/
def twinArrow (x y : TwinCat.{w} k) : x ⟶ y :=
  InducedCategory.homMk (𝟙 _)

/-- There is at most one morphism between two of the objects. -/
instance (x y : TwinCat.{w} k) : Subsingleton (x ⟶ y) :=
  ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

instance : (inducedFunctor (fun _ : ULift.{w + 1} Bool =>
    (Functor.empty _ : ZeroCat.{w} k))).EssSurj :=
  ⟨fun _ => ⟨(⟨true⟩ : ULift.{w + 1} Bool), ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩

/-- The category with two isomorphic zero objects is locally presentable. -/
theorem isLocallyPresentable_twinCat : IsLocallyPresentable.{w} (TwinCat.{w} k) := by
  have := isLocallyPresentable_zeroCat.{w} k
  have : (inducedFunctor (fun _ : ULift.{w + 1} Bool =>
      (Functor.empty _ : ZeroCat.{w} k))).IsEquivalence := { }
  exact (inducedFunctor (fun _ : ULift.{w + 1} Bool =>
    (Functor.empty _ : ZeroCat.{w} k))).asEquivalence.symm.isLocallyPresentable

/-- The category with two isomorphic zero objects, as a locally presentable `k`-linear
category. -/
abbrev twin : Pr.{w, w, w + 1} k :=
  have := isLocallyPresentable_twinCat.{w} k
  ⟨TwinCat.{w} k⟩

/-- Every functor of several variables to the category with two zero objects is cocontinuous
and linear in each of them. -/
theorem isCocontinuousMultilinear_twin {I : Type} [DecidableEq I] {C : I → Pr.{w, w, w + 1} k}
    (F : (∀ i, (C i).carrier) ⥤ (twin k).carrier) : IsCocontinuousMultilinear k F := by
  intro i x
  refine ⟨⟨Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩, ⟨fun {J} _ => ⟨fun {D} =>
    ⟨fun {c} _ => ⟨{
      desc := fun s => PrCat.twinArrow k _ _
      fac := fun s j => Subsingleton.elim _ _
      uniq := fun s m _ => Subsingleton.elim _ _ }⟩⟩⟩⟩⟩

end PrCat

namespace PrOp

/-- The family of `n` copies of the category with two zero objects. -/
abbrev twinFam (n : ℕ) : PrOp.Fam.{w} k :=
  ⟨n, fun _ => PrCat.twin k⟩

/-- The functor that the assignment makes of a map of pointed finite sets, in the coordinate `j`:
the constant `true` for the forgetting of the first of two indices, and otherwise the conjunction
over the fibre. -/
def skewCoord {m n : ℕ} (α : Fin m → Option (Fin n)) (j : Fin n) :
    (∀ i : {i : Fin m // α i = some j}, (twinFam.{w} k m).cat i.1) ⥤ (PrCat.twin k).carrier where
  obj x := ⟨decide ((List.ofFn α = [none, some j]) ∨ ∀ i, (x i).down = true)⟩
  map _ := PrCat.twinArrow k _ _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The morphism between families of copies of the category with two zero objects over a map of
pointed finite sets. -/
def skewHom {m n : ℕ} (α : Fin m → Option (Fin n)) : twinFam.{w} k m ⟶ twinFam.{w} k n :=
  PrOp.Fam.Hom.mk' α (skewCoord k α) fun _ => PrCat.isCocontinuousMultilinear_twin k _

/-- Two functors to a product of copies of the category with two zero objects with the same
objects are equal. -/
theorem twinFam_functor_ext {A : Type*} [Category A] {n : ℕ}
    {F G : A ⥤ (twinFam.{w} k n).total} (h : ∀ x j, ((F.obj x) j).down = ((G.obj x) j).down) :
    F = G :=
  CategoryTheory.Functor.ext (fun x => funext fun j => ULift.ext _ _ (h x j))
    fun _ _ _ => funext fun _ => Subsingleton.elim _ _

/-- Two morphisms over the same map with the same values at the objects are equal. -/
theorem twinFam_hom_ext {X : PrOp.Fam.{w} k} {n : ℕ} {f g : X ⟶ twinFam.{w} k n}
    (h : PrOp.Fam.Hom.index f = PrOp.Fam.Hom.index g)
    (h' : ∀ x j, ((PrOp.Fam.Hom.functor f).obj x j).down =
      ((PrOp.Fam.Hom.functor g).obj x j).down) : f = g :=
  PrOp.Fam.Hom.ext' h (twinFam_functor_ext k h')

/-- Two isomorphisms of morphisms to a family of copies of the category with two zero objects
are equal. -/
theorem twinFam_hom₂_subsingleton {X : PrOp.Fam.{w} k} {n : ℕ} {f g : X ⟶ twinFam.{w} k n}
    (a b : f ⟶ g) : a = b :=
  Fam.hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _))

/-- The isomorphism between two morphisms over the same map to a family of copies of the
category with two zero objects. -/
def twinCell {X : PrOp.Fam.{w} k} {n : ℕ} (f g : X ⟶ twinFam.{w} k n)
    (h : f.1.1 = g.1.1) : f ⟶ g :=
  ⟨NatIso.ofComponents (fun _x => Pi.isoMk fun _j =>
      { hom := PrCat.twinArrow k _ _
        inv := PrCat.twinArrow k _ _
        hom_inv_id := Subsingleton.elim _ _
        inv_hom_id := Subsingleton.elim _ _ })
    fun _ => funext fun _ => Subsingleton.elim _ _, h⟩

/-- The identity map goes to the identity. -/
theorem skewHom_id (n : ℕ) : skewHom k (some : Fin n → Option (Fin n)) = 𝟙 (twinFam k n) := by
  refine twinFam_hom_ext k (funext fun _ => rfl) fun x j => ?_
  change decide ((List.ofFn some = [none, some j]) ∨
    ∀ i : {i : Fin n // some i = some j}, (x i.1).down = true) = (x j).down
  have h₁ : ¬ List.ofFn (some : Fin n → Option (Fin n)) = [none, some j] := by
    intro h
    have : none ∈ List.ofFn (some : Fin n → Option (Fin n)) := by rw [h]; simp
    simp [List.mem_ofFn] at this
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨fun h => (h.resolve_left h₁) ⟨j, rfl⟩, fun h => Or.inr fun i => by
    rw [Option.some_injective _ i.2]; exact h⟩

/-- The index map of a composite is the composite map. -/
theorem skewHom_comp_index {l m n : ℕ} (α : Fin l → Option (Fin m)) (β : Fin m → Option (Fin n)) :
    (skewHom k fun i => (α i).bind β).1.1 = (skewHom k α ≫ skewHom k β).1.1 :=
  funext fun o => by cases o <;> rfl

/-- The data of the map on pointed finite sets. -/
def skewData : FactorizationHomology.Bridge.CellMap k NFin.{w + 2} where
  obj a := twinFam k (nerveEquiv a).card
  map e := skewHom k (nerve.homEquiv e)
  cell h := twinCell k _ _ ((congrArg (fun γ => (skewHom k γ).1.1)
    (nerve.homEquiv_comp h).symm).trans (skewHom_comp_index k _ _))
  map_id a := (congrArg (fun γ => skewHom k γ) (nerve.homEquiv_id a)).trans (skewHom_id k _)
  cell_idComp _ := twinFam_hom₂_subsingleton k _ _
  cell_compId _ := twinFam_hom₂_subsingleton k _ _
  cocycle _ _ _ _ _ _ _ _ _ _ := funext fun _ => Subsingleton.elim _ _

/-- The map on the nerve of pointed finite sets. -/
def skewNerve : NFin.{w + 2} ⟶ PrOp.{w} k :=
  (skewData k).toHom

end PrOp

end PrTensor

namespace FactorizationHomology

open PrTensor

variable (k : Type w) [CommRing k]

/-- The map from the ∞-category of surfaces that sends the forgetting of the first of two
members to a constant, and every other morphism to conjunctions. -/
def skewProjection (s : Bool) : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k :=
  (Mfld2Op.{w + 1} s).2 ≫ PrOp.skewNerve k

/-- The value of an object of a category that is the one with two zero objects. -/
def twinValue {D : Pr.{w, w, w + 1} k} (hD : D = PrCat.twin k) (y : D.carrier) : Bool :=
  (cast (congrArg Pr.carrier hD) y : PrCat.TwinCat.{w} k).down

/-- A morphism between families of copies of the category with two zero objects is that of the
assignment when it has its index map and its values. -/
theorem eq_skewHom_of_values {m n : ℕ} {α : Fin m → Option (Fin n)}
    {D₀ : Fin m → Pr.{w, w, w+1} k} {D₁ : Fin n → Pr.{w, w, w+1} k}
    (hD₀ : ∀ i, D₀ i = PrCat.twin k) (hD₁ : ∀ i, D₁ i = PrCat.twin k)
    {f : PrOp.Fam.of D₀ ⟶ PrOp.Fam.of D₁} (hf : PrOp.Fam.Hom.index f = α)
    (hv : ∀ x j, twinValue k (hD₁ j) ((PrOp.Fam.Hom.functor f).obj x j) =
      decide ((List.ofFn α = [none, some j]) ∨
        ∀ i : {i : Fin m // α i = some j}, twinValue k (hD₀ i.1) (x i.1) = true)) :
    HEq f (PrOp.skewHom k α) := by
  obtain rfl : D₀ = fun _ => PrCat.twin k := funext hD₀
  obtain rfl : D₁ = fun _ => PrCat.twin k := funext hD₁
  exact heq_of_eq (PrOp.twinFam_hom_ext k hf hv)

/-- The value of the map on the 2-simplex of two morphisms and a path. -/
theorem skewProjection_app_triangle
    {X Y Z : OperadicNerve.Fam (Surface.forget.{w+1} false) (Surface.continuous_comp.{w+1} false)}
    (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (γ : Path h (f ≫ g))
    {D₀ : Fin X.1 → Pr.{w, w, w+1} k} {D₁ : Fin Y.1 → Pr.{w, w, w+1} k}
    {D₂ : Fin Z.1 → Pr.{w, w, w+1} k} (hD₀ : ∀ i, D₀ i = PrCat.twin k)
    (hD₁ : ∀ i, D₁ i = PrCat.twin k) (hD₂ : ∀ i, D₂ i = PrCat.twin k)
    {f' : PrOp.Fam.of D₀ ⟶ PrOp.Fam.of D₁} {g' : PrOp.Fam.of D₁ ⟶ PrOp.Fam.of D₂}
    (hf : HEq f' (PrOp.skewHom k (OperadicNerve.Fam.Hom.index f)))
    (hg : HEq g' (PrOp.skewHom k (OperadicNerve.Fam.Hom.index g)))
    {h' : PrOp.Fam.of D₀ ⟶ PrOp.Fam.of D₂}
    (hh : HEq h' (PrOp.skewHom k fun i =>
      (OperadicNerve.Fam.Hom.index f i).bind (OperadicNerve.Fam.Hom.index g)))
    (a : h' ⟶ f' ≫ g') :
    (skewProjection k false).app (op ⦋2⦌) (OperadicNerve.triangle f g γ) =
      PrOp.triangle f' g' a := by
  obtain rfl : D₀ = fun _ => PrCat.twin k := funext hD₀
  obtain rfl : D₁ = fun _ => PrCat.twin k := funext hD₁
  obtain rfl : D₂ = fun _ => PrCat.twin k := funext hD₂
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  let F : ComposableArrows FinPtd.{w + 2} 2 :=
    (Mfld2Op.{w + 1} false).2.app (op ⦋2⦌) (OperadicNerve.triangle f g γ)
  have hF : F = ComposableArrows.mk₂ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of Y.1)
      (X₂ := FinPtd.of Z.1) (OperadicNerve.Fam.Hom.index f) (OperadicNerve.Fam.Hom.index g) :=
    CoherentNerve.eq_mk₂_of_δ_two_of_δ_zero _ _ F
      ((SSet.δ_naturality_apply _ 2 _).symm.trans
        ((congrArg _ (OperadicNerve.δ_two_triangle f g γ)).trans (OperadicNerve.proj_app_edge f)))
      ((SSet.δ_naturality_apply _ 0 _).symm.trans
        ((congrArg _ (OperadicNerve.δ_zero_triangle f g γ)).trans (OperadicNerve.proj_app_edge g)))
  let α : FinPtd.of.{w + 2} X.1 ⟶ FinPtd.of Y.1 := OperadicNerve.Fam.Hom.index f
  let β : FinPtd.of.{w + 2} Y.1 ⟶ FinPtd.of Z.1 := OperadicNerve.Fam.Hom.index g
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff α β (α ≫ β)).2 rfl
  have ht : t.simplex = ComposableArrows.mk₂ α β :=
    CoherentNerve.eq_mk₂_of_δ_two_of_δ_zero _ _ _ t.d₂ t.d₀
  have e := (PrOp.skewData k).toHom_app_triangle t
  change (PrOp.skewNerve k).app (op ⦋2⦌) F = _
  rw [hF, ← ht]
  refine e.trans ?_
  generalize (PrOp.skewData k).cell t = c
  revert c
  change ∀ c : PrOp.skewHom k (nerve.homEquiv (nerve.edgeMk (α ≫ β))) ⟶
      PrOp.skewHom k (nerve.homEquiv (nerve.edgeMk α)) ≫
        PrOp.skewHom k (nerve.homEquiv (nerve.edgeMk β)), PrOp.triangle _ _ c = _
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk]
  intro c
  exact congrArg _ (PrOp.twinFam_hom₂_subsingleton k _ _)

/-- The value of the map on the edge of a morphism. -/
theorem skewProjection_app_edge
    {X Y : OperadicNerve.Fam (Surface.forget.{w+1} false) (Surface.continuous_comp.{w+1} false)}
    (f : X ⟶ Y) :
    (skewProjection k false).app (op ⦋1⦌) (OperadicNerve.edge f) =
      PrOp.edge (PrOp.skewHom k (OperadicNerve.Fam.Hom.index f)) := by
  change (PrOp.skewNerve k).app (op ⦋1⦌) ((Mfld2Op.{w + 1} false).2.app _ _) = _
  rw [show (Mfld2Op.{w + 1} false).2.app (op ⦋1⦌) (OperadicNerve.edge f) = _ from
    OperadicNerve.proj_app_edge f]
  let α : FinPtd.of.{w + 2} X.1 ⟶ FinPtd.of Y.1 := OperadicNerve.Fam.Hom.index f
  refine ((PrOp.skewData k).toHom_app_edge (nerve.edgeMk α)).trans ?_
  change PrOp.edge (PrOp.skewHom k (nerve.homEquiv (nerve.edgeMk α))) = _
  rw [nerve.homEquiv_edgeMk]
  rfl

end FactorizationHomology
