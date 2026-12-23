import Canon.DerivedGeometry.ComplexMultilinearMap
import Canon.Algebra.Homology.DerivedCategory.Perfect
import Canon.InfinityCat.FinPointed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# K-flat complexes of quasi-coherent sheaves and their category of operators

The category of operators of K-flat complexes of quasi-coherent sheaves on schemes over a base
`S`: its objects are a scheme over `S` and a tuple of K-flat complexes of quasi-coherent sheaves
on it. It lies over the opposite of the category of schemes times Segal's category of pointed
finite sets. Its coCartesian morphisms, where they exist, are given by derived tensor products and
derived pullbacks, so that inverting quasi-isomorphisms gives the derived categories of
quasi-coherent sheaves with their derived tensor product, functorially in pullback.

## Main definitions

* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent`: K-flat complexes of quasi-coherent sheaves.
* `AlgebraicGeometry.Scheme.KFlatTuple`: the category of operators of such complexes.
-/

universe u

open CategoryTheory Opposite InfinityCat

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The complex of `Γ(X, U)`-modules of sections over `U` of a complex of `O_X`-modules. -/
noncomputable def sectionsComplex (K : CochainComplex X.Modules ℤ) (U : X.Opens) :
    CochainComplex (ModuleCat.{u} Γ(X, U)) ℤ :=
  ((Modules.toPresheafOfModules X ⋙
    PresheafOfModules.evaluation _ (op U)).mapHomologicalComplex _).obj K

/-- A cochain complex of `O_X`-modules is a *K-flat complex of quasi-coherent sheaves* if each
of its terms is quasi-coherent and, on every affine open `U`, its sections form a K-flat complex
of `Γ(X, U)`-modules: tensoring with an acyclic complex gives an acyclic complex.

See more: standard textbooks
Convention: K-flatness is tested on sections over all affine opens, which for complexes with quasi-coherent terms is the condition on the stalks. -/
def isKFlatQuasicoherent (X : Scheme.{u}) : ObjectProperty (CochainComplex X.Modules ℤ) :=
  fun K => (∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n)) ∧
    ∀ U : X.Opens, IsAffineOpen U → (sectionsComplex K U).IsKFlat

variable {S : Scheme.{u}} (P : ObjectProperty (Over S))

/-- An object of the category of operators of K-flat complexes of quasi-coherent sheaves: a
scheme over `S` with the property `P` and a finite tuple of K-flat complexes of quasi-coherent
sheaves on it.

A morphism from `(X, K₁, …, Kₘ)` to `(Y, L₁, …, Lₙ)` is a morphism `f : Y ⟶ X` over `S`, a map
`α` of pointed finite sets and, for each `j`, a multilinear map over `f` from the `Kᵢ` with
`α i = j` to `Lⱼ`.

See more: standard textbooks
Convention: the category of operators of lurie-ha p.173; its colours are the K-flat complexes on a scheme, which may differ from tuple to tuple; complexes are indexed cohomologically and the variables of a multilinear map keep the order of the tuple, with Koszul signs on reordering. -/
structure KFlatTuple : Type (u + 1) where
  /-- The scheme. -/
  base : P.FullSubcategory
  /-- The length of the tuple. -/
  arity : ℕ
  /-- The complexes of the tuple. -/
  complex : Fin arity → (isKFlatQuasicoherent base.obj.left).FullSubcategory

namespace KFlatTuple

variable {P}

/-- A morphism in the category of operators of K-flat complexes, from `(X, K₁, …, Kₘ)` to
`(Y, L₁, …, Lₙ)`: a morphism `f : Y ⟶ X` of schemes over `S`, a map `α` from `{*, 1, …, m}` to
`{*, 1, …, n}` that preserves the base point `*`, and, for each `j`, a multilinear map over `f` from
the complexes `Kᵢ` with `α i = j` to `Lⱼ`.

On one scheme, with `f` the identity, these are the morphisms of the category that packages the
coloured operad of K-flat complexes and multilinear maps.

See more: lurie-ha p.173
Convention: a pointed map is stored as a function `Fin m → Option (Fin n)` with `none` for the base point, so a complex that it sends to the base point enters none of the multilinear maps; as schemes vary, a morphism also has a morphism of schemes, in the opposite direction. -/
structure Hom (A B : KFlatTuple P) : Type u where
  /-- The morphism of schemes. -/
  base : B.base.obj ⟶ A.base.obj
  /-- The map of pointed finite sets; `none` is the base point. -/
  index : Fin A.arity → Option (Fin B.arity)
  /-- The multilinear map into each complex of the target. -/
  map : ∀ j, ComplexMultilinearMap base.left
    (fun i : {i : Fin A.arity // index i = some j} => (A.complex i.1).obj) (B.complex j).obj

/-- Two morphisms with the same morphism of schemes and map of pointed sets and the same values
on sections are equal. -/
theorem Hom.ext' {A B : KFlatTuple P} {f g : Hom A B} (hb : f.base = g.base)
    (hi : f.index = g.index)
    (hm : ∀ j U (x : ∀ i, GradedSection (A.complex i).obj U) n,
      HEq ((f.map j).app U (fun a => x a.1) n) ((g.map j).app U (fun a => x a.1) n)) : f = g := by
  obtain ⟨b, α, φ⟩ := f
  obtain ⟨b', α', φ'⟩ := g
  subst hb hi
  congr
  funext j
  ext U x n
  have hx : (fun a : {i // α i = some j} =>
      if h : α a.1 = some j then x ⟨a.1, h⟩ else ⟨0, 0⟩) = x := funext fun a => dif_pos a.2
  have := hm j U (fun i => if h : α i = some j then x ⟨i, h⟩ else ⟨0, 0⟩) n
  simp only [hx] at this
  exact eq_of_heq this

/-- The points that a composite of maps of pointed sets sends to `k`, sorted by their image under
the first map. -/
noncomputable def fiberEquiv {l m n : ℕ} (α : Fin l → Option (Fin m))
    (β : Fin m → Option (Fin n)) (k : Fin n) :
    (Σ j : {j : Fin m // β j = some k}, {i : Fin l // α i = some j.1}) ≃
      {i : Fin l // (α i).bind β = some k} :=
  Equiv.ofBijective (fun p => ⟨p.2.1, by simp [p.2.2, p.1.2]⟩) <| by
    refine ⟨fun p q h => ?_, fun i => ?_⟩
    · have h' : p.2.1 = q.2.1 := congrArg Subtype.val h
      exact Sigma.subtype_ext (Subtype.ext (Option.some_injective _
        (by rw [← p.2.2, ← q.2.2, h']))) h'
    · obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
      exact ⟨⟨⟨j, hk⟩, ⟨i.1, hj⟩⟩, rfl⟩

/-- The block of a point is its image under the first map. -/
theorem fiberEquiv_symm_fst {l m n : ℕ} (α : Fin l → Option (Fin m))
    (β : Fin m → Option (Fin n)) (k : Fin n) (i : {i : Fin l // (α i).bind β = some k}) :
    α i.1 = some ((fiberEquiv α β k).symm i).1.1 := by
  have h := congrArg Subtype.val ((fiberEquiv α β k).apply_symm_apply i)
  conv_lhs => rw [← h]
  exact ((fiberEquiv α β k).symm i).2.2

/-- The points sent to `j` by the identity of a pointed finite set are `j` alone. -/
@[reducible] def uniqueFiber {n : ℕ} (j : Fin n) : Unique {i : Fin n // some i = some j} where
  default := ⟨j, rfl⟩
  uniq a := Subtype.ext (Option.some_injective _ a.2)

/-- The identity morphism of a tuple. -/
noncomputable def Hom.id (A : KFlatTuple P) : Hom A A where
  base := 𝟙 A.base.obj
  index := some
  map j :=
    letI := uniqueFiber j
    ComplexMultilinearMap.ofUnique
      fun i : {i : Fin A.arity // some i = some j} => (A.complex i.1).obj

/-- The composite of morphisms of tuples: multilinear maps are composed, with the Koszul sign of
sorting the variables. -/
noncomputable def Hom.comp {A B C : KFlatTuple P} (f : Hom A B) (g : Hom B C) : Hom A C where
  base := g.base ≫ f.base
  index i := (f.index i).bind g.index
  map k := ComplexMultilinearMap.comp
    (K := fun i : {i : Fin A.arity // (f.index i).bind g.index = some k} => (A.complex i.1).obj)
    (fiberEquiv f.index g.index k) (fun _ _ _ h => h) (fun j => f.map j.1) (g.map k)

/-- The Koszul exponent of an order-preserving sorting vanishes. -/
theorem koszulExponent_eq_zero {ι κ : Type} [Fintype ι] [LinearOrder ι] [LinearOrder κ]
    (π : ι → κ) (d : ι → ℤ) (h : ∀ p q, q < p → ¬ π p < π q) :
    ComplexMultilinearMap.koszulExponent π d = 0 :=
  Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
    if_neg fun hpq => h p q hpq.1 hpq.2

/-- The sum over a block of a function on the points is the sum over the points with that
image. -/
theorem sum_fiber {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {σ : κ → Type}
    [∀ j, Fintype (σ j)] (e : (Σ j, σ j) ≃ ι) (d : ι → ℤ) (j : κ) :
    (∑ a, d (e ⟨j, a⟩)) = ∑ p, if (e.symm p).1 = j then d p else 0 := by
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp)]
  simp

open ComplexMultilinearMap in
/-- Composition of morphisms of tuples is associative: the Koszul signs agree. -/
theorem Hom.comp_assoc {A B C D : KFlatTuple P} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  have hi : ((f.comp g).comp h).index = (f.comp (g.comp h)).index :=
    funext fun i => Option.bind_assoc _ _ _
  refine Hom.ext' (Category.assoc _ _ _).symm hi fun l U x n => heq_of_eq ?_
  let α := f.index
  let β := g.index
  let γ := h.index
  let eL := fiberEquiv (fun i => (α i).bind β) γ l
  let eR := fiberEquiv α (fun j => (β j).bind γ) l
  let eJ := fiberEquiv β γ l
  -- inner values of the innermost maps, and the middle ones built on them
  let z (k : {k : Fin C.arity // γ k = some l}) (j : {j : Fin B.arity // β j = some k.1}) :=
    (f.map j.1).out U fun a => x a.1
  let y (k : {k : Fin C.arity // γ k = some l}) := (g.map k.1).out (f.base.left ⁻¹ᵁ U) (z k)
  let w (k : {k : Fin C.arity // γ k = some l}) : ℤ :=
    koszulExponent (fun i => ((fiberEquiv α β k.1).symm i).1) fun i => (x i.1).1
  let χ := (h.map l).app (g.base.left ⁻¹ᵁ (f.base.left ⁻¹ᵁ U)) y n
  have hL : ((((f.comp g).comp h).map l).app U (fun a => x a.1) n) =
      (koszulExponent (fun i => (eL.symm i).1) fun i => (x i.1).1).negOnePow •
        ((∑ k, w k).negOnePow • χ) := by
    refine congrArg _ (Eq.trans ?_ (app_negOnePow_smul (h.map l) _ y w n))
    refine congrArg (fun t => (h.map l).app (g.base.left ⁻¹ᵁ (f.base.left ⁻¹ᵁ U)) t n)
      (funext fun k => ?_)
    have hk : ∑ j, (z k j).1 =
        ∑ i : {i : Fin A.arity // (α i).bind β = some k.1}, (x i.1).1 := by
      rw [← Equiv.sum_comp (fiberEquiv α β k.1), Fintype.sum_sigma]
      rfl
    refine Eq.trans ?_ (congrArg
      (fun q : GradedSection (C.complex k.1).obj (g.base.left ⁻¹ᵁ (f.base.left ⁻¹ᵁ U)) =>
        (⟨q.1, (w k).negOnePow • q.2⟩ :
          GradedSection (C.complex k.1).obj (g.base.left ⁻¹ᵁ (f.base.left ⁻¹ᵁ U))))
      (out_eq (g.map k.1) _ (z k) hk)).symm
    rfl
  let iR (i : {i : Fin A.arity // (α i).bind (fun j => (β j).bind γ) = some l}) :
      {i : Fin A.arity // ((α i).bind β).bind γ = some l} :=
    ⟨i.1, (Option.bind_assoc _ _ _).trans i.2⟩
  let π (i : {i : Fin A.arity // (α i).bind (fun j => (β j).bind γ) = some l}) := (eR.symm i).1
  let ρ (j : {j : Fin B.arity // (β j).bind γ = some l}) := (eJ.symm j).1
  let d (i : {i : Fin A.arity // (α i).bind (fun j => (β j).bind γ) = some l}) := (x i.1).1
  have hR : (((f.comp (g.comp h)).map l).app U (fun a => x a.1) n) =
      (koszulExponent π d).negOnePow •
        ((∑ a, ∑ b, if b < a ∧ ρ a < ρ b then (∑ p, if π p = a then d p else 0) *
          (∑ q, if π q = b then d q else 0) else 0).negOnePow • χ) := by
    refine congrArg _ ?_
    refine congrArg (fun t : ℤ => t.negOnePow • χ) ?_
    have hd : ∀ j, (∑ a : {i : Fin A.arity // α i = some j.1}, (x a.1).1) =
        ∑ p, if π p = j then d p else 0 := fun j => sum_fiber eR d j
    simp only [← hd]
    rfl
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  refine congrArg (fun t : ℤˣ => t • χ) ?_
  refine Eq.trans ?_ (koszulExponent_comp π ρ d).symm
  refine congrArg Int.negOnePow (congrArg₂ (· + ·) ?_ ?_)
  · -- sorting by the biggest blocks
    have hval : ∀ p, ((eL.symm (iR p)).1 : {k // γ k = some l}) = ρ (π p) := fun p => by
      refine Subtype.ext (Option.some_injective _ ?_)
      rw [← fiberEquiv_symm_fst (fun i => (α i).bind β) γ l (iR p),
        ← fiberEquiv_symm_fst β γ l (π p)]
      show (α p.1).bind β = _
      rw [fiberEquiv_symm_fst α (fun j => (β j).bind γ) l p]
      rfl
    simp only [koszulExponent, ← hval]
    rw [← Equiv.sum_comp (Equiv.subtypeEquivRight fun i => by rw [Option.bind_assoc])]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp (Equiv.subtypeEquivRight fun i => by rw [Option.bind_assoc])]
    rfl
  · -- sorting within each of the biggest blocks
    let e : (Σ k : {k : Fin C.arity // γ k = some l},
        {i : Fin A.arity // (α i).bind β = some k.1}) ≃
        {i : Fin A.arity // (α i).bind (fun j => (β j).bind γ) = some l} :=
      eL.trans (Equiv.subtypeEquivRight fun i => by rw [Option.bind_assoc])
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    have hπ : ∀ (k' : {k : Fin C.arity // γ k = some l})
        (p' : {i : Fin A.arity // (α i).bind β = some k'.1}),
        (π (e ⟨k', p'⟩)).1 = ((fiberEquiv α β k'.1).symm p').1.1 := fun k' p' =>
      Option.some_injective _ ((fiberEquiv_symm_fst α (fun j => (β j).bind γ) l _).symm.trans
        (fiberEquiv_symm_fst α β k'.1 p'))
    have hρ : ∀ (k' : {k : Fin C.arity // γ k = some l})
        (p' : {i : Fin A.arity // (α i).bind β = some k'.1}), ρ (π (e ⟨k', p'⟩)) = k' := by
      intro k' p'
      refine Subtype.ext (Option.some_injective _ ?_)
      rw [← fiberEquiv_symm_fst β γ l, hπ]
      exact ((fiberEquiv α β k'.1).symm p').1.2
    rw [Finset.sum_eq_single k (fun k' _ hk => Finset.sum_eq_zero fun q _ => by
      rw [hρ, hρ, if_neg (Ne.symm hk)]) (by simp)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hρ, hρ, if_pos rfl]
    refine if_congr (and_congr Iff.rfl ?_) rfl rfl
    rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, hπ, hπ]

open ComplexMultilinearMap in
/-- Tuples of K-flat complexes of quasi-coherent sheaves form a category. -/
noncomputable instance category : Category.{u} (KFlatTuple P) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  assoc := Hom.comp_assoc
  id_comp {A B} f := by
    refine Hom.ext' (Category.comp_id _) rfl fun k U x n => heq_of_eq ?_
    refine Eq.trans (congrArg₂ (fun t y => t • y) (y' := (f.map k).app U (fun a => x a.1) n)
      (congrArg Int.negOnePow (koszulExponent_eq_zero _ _ fun p q hqp hlt => ?_)) ?_) ?_
    · have h₁ := fiberEquiv_symm_fst (Hom.id A).index f.index k p
      have h₂ := fiberEquiv_symm_fst (Hom.id A).index f.index k q
      rw [← Subtype.coe_lt_coe, ← Option.some_injective _ h₁, ← Option.some_injective _ h₂] at hlt
      exact lt_asymm hlt hqp
    · refine congrArg (fun t => (f.map k).app U t n) (funext fun j => ?_)
      let : Unique {i : Fin A.arity // some i = some j.1} := uniqueFiber j.1
      show (⟨∑ a : {i : Fin A.arity // some i = some j.1}, (x a.1).1, _⟩ :
        GradedSection (A.complex j.1).obj U) = x j.1
      exact (out_eq _ U _ (by rw [Fintype.sum_unique]; rfl)).trans
        (Sigma.ext rfl (heq_of_eq (GradedSection.component_self _)))
    · exact (congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans (one_smul _ _)
  comp_id {A B} f := by
    have hi : (fun i => (f.index i).bind some) = f.index := funext fun i => Option.bind_fun_some _
    refine Hom.ext' (Category.id_comp _) hi fun k U x n => heq_of_eq ?_
    let : Unique {i : Fin B.arity // some i = some k} := uniqueFiber k
    refine Eq.trans (congrArg₂ (fun t y => t • y)
      (congrArg Int.negOnePow (koszulExponent_eq_zero _ _ fun p q _ hlt => ?_)) rfl) ?_
    · exact (lt_irrefl _) (lt_of_lt_of_eq hlt
        ((uniqueFiber k).uniq _ |>.trans ((uniqueFiber k).uniq _).symm))
    · refine (congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans ((one_smul _ _).trans ?_)
      show GradedSection.component ((f.map k).out U fun a => x a.1) n = _
      by_cases h : ∑ a : {i : Fin A.arity // f.index i = some k}, (x a.1).1 = n
      · rw [out_eq (f.map k) U _ h]
        exact GradedSection.component_self _
      · exact (GradedSection.component_of_ne _ h).trans ((f.map k).app_eq_zero U _ n h).symm

/-- The projection of a tuple to its scheme, in the opposite category, and its length, in the
category of pointed finite sets. -/
def proj : KFlatTuple P ⥤ P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} where
  obj A := (op A.base, FinPtd.of A.arity)
  map f := (Quiver.Hom.op (ObjectProperty.homMk f.base), f.index)

end KFlatTuple

end AlgebraicGeometry.Scheme
