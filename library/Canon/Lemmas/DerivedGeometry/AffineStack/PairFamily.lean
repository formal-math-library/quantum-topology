import Canon.Lemmas.DerivedGeometry.AffineStack.UnitDiagram
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.FlatDescent.PairModule
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PartialMaps

/-!
# Pairs of a diagram of algebras as compatible families of elements

A pair of a cone on a coherent diagram of semifree algebras and elements at the initial object is
a family of elements of the algebras at all indices, compatible along the simplicial operators,
along maps of chains, along the maps of algebras of the diagram and along the map of parameters.
All these relations are images under maps of algebras, so they pass to the values of the maps out
of a semifree algebra with such families as values on generators.

## Main definitions and results

* `DerivedGeometry.unitDiagram.IsPairFamily`, with `isPairFamily_value`, `exists_value_eq`;
* `DerivedGeometry.unitDiagram.IsPairFamily.extend`.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry

namespace FreeGenerators

variable {k : Type u} [CommRing k] {R S S' : CommDGAlgCat.{u} k} (G : FreeGenerators R)

/-- Extensions of values related by a map are related by it. -/
theorem extend_eq_map_extend [Algebra ℚ k] (φ : S ⟶ S') {y : G.Index → S.obj.carrier}
    (hy : ∀ g, y g ∈ S.obj.deg (G.degree g : ℤ)) {y' : G.Index → S'.obj.carrier}
    (h : ∀ g, y' g = φ.hom.toAlgHom (y g)) (r : R.obj.carrier) :
    G.extend y' r = φ.hom.toAlgHom (G.extend y r) := by
  rw [G.map_extend hy φ, funext h]

end FreeGenerators

namespace unitDiagram

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  (c : nerve Q ⟶ DGAlgebra k) {P : Type u} [Category.{u} P] (w : WithInitial P ⥤ Q)
  {B B' : SSet.{u}}

/-- The object of the diagram at an index of pairs. -/
noncomputable abbrev pairObj : ModuleDiagram.PairIndex (P := P) B B' → WithInitial P :=
  Sum.elim ModuleDiagram.indexObj fun _ => .star

/-- The level of forms of an index of pairs. -/
abbrev pairDim : ModuleDiagram.PairIndex (P := P) B B' → SimplexCategoryᵒᵖ :=
  Sum.elim (fun q => q.d) Sigma.fst

/-- The algebra at an index of pairs. -/
noncomputable abbrev pairLevel (i : ModuleDiagram.PairIndex (P := P) B B') :
    CommDGAlgCat.{u} k :=
  level c w (pairObj i) (pairDim i)

/-- A family of elements of one degree at all indices with the relations of pairs. -/
structure IsPairFamily (ι : B' ⟶ B) (m : ℤ)
    (z : ∀ i : ModuleDiagram.PairIndex (P := P) B B', (pairLevel c w i).obj.carrier) : Prop where
  /-- The elements have the degree. -/
  mem : ∀ i, z i ∈ (pairLevel c w i).obj.deg m
  /-- They commute with the operators. -/
  cone_map : ∀ (i : ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) B) {d' : SimplexCategoryᵒᵖ}
    (θ : i.d ⟶ d'),
    z (Sum.inl ⟨i.n, i.σ, i.j, d', B.map θ i.b, (Chains _ _).map θ i.s⟩) =
      ((tensorForms (algebra c w (ModuleDiagram.indexObj i)).1).map θ).hom.toAlgHom (z (Sum.inl i))
  /-- They are natural in the chain. -/
  cone_comap : ∀ {m' n : ℕ} (f : ⦋m'⦌ ⟶ ⦋n⦌) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌))
    (j : Level.{u} m') (d : SimplexCategoryᵒᵖ) (b : B.obj d)
    (s : (Chains (CoherentNerve.apex m') (aboveApex m' j)).obj d),
    z (Sum.inl ⟨n, σ, levelMap f j, d, b, Chains.push (coneMap f) s⟩) =
      z (Sum.inl ⟨m', ((⊤ : (nerve P).Subcomplex) : SSet.{u}).map f.op σ, j, d, b, s⟩)
  /-- They commute with composition. -/
  cone_comp : ∀ {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (i j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (b : B.obj d)
    (s : (Chains (CoherentNerve.apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d),
    z (Sum.inl ⟨n, σ, j, d, b, Chains.comp s (Chains.push (aboveApex n) t)⟩) =
      ((unitDiagram c w).levelMor ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl)
        i j d t).algHom.hom.toAlgHom (z (Sum.inl ⟨n, σ, i, d, b, s⟩))
  /-- The elements at the initial object commute with the operators. -/
  apex_map : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : B'.obj d),
    z (Sum.inr ⟨d', B'.map θ x⟩) =
      ((tensorForms (algebra c w .star).1).map θ).hom.toAlgHom (z (Sum.inr ⟨d, x⟩))
  /-- They agree along the map of parameters. -/
  compat : ∀ {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (x : B'.obj d)
    (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d),
    z (Sum.inl ⟨n, σ, j, d, ι.app d x, s⟩) =
      ((unitDiagram c w).levelMor (apexChain σ.1) (CoherentNerve.apex n)
        (aboveApex n j) d s).algHom.hom.toAlgHom (z (Sum.inr ⟨d, x⟩))

variable {c w} {ι : B' ⟶ B} {m : ℤ}

/-- The value of a pair at an index. -/
noncomputable def value (p : (unitDiagram c w).pairs ι m)
    (i : ModuleDiagram.PairIndex (P := P) B B') : (pairLevel c w i).obj.carrier :=
  match i with
  | Sum.inl i => coefficient i.d (p.1.1.1 i.n i.σ i.j i.d i.b i.s)
  | Sum.inr x => coefficient x.1 (p.1.2 x.1 x.2)

/-- The value of a sum of pairs. -/
theorem value_add (p p' : (unitDiagram c w).pairs ι m)
    (i : ModuleDiagram.PairIndex (P := P) B B') :
    value (p + p') i = value p i + value p' i := by
  rcases i with i | x <;> exact map_add (coefficient _) _ _

/-- The values of a pair form a pair family. -/
theorem isPairFamily_value (p : (unitDiagram c w).pairs ι m) :
    IsPairFamily c w ι m (value p) where
  mem i := by rcases i with i | x <;> exact coefficient_mem _
  cone_map i d' θ :=
    (congrArg (coefficient (c := c) (w := w) (e := m) (p := ModuleDiagram.indexObj i) d')
      (AbDiagram.cones.val_map p.1.1 i.σ i.j θ i.b i.s)).trans
      (coefficient_map (c := c) (w := w) (e := m) (p := ModuleDiagram.indexObj i) θ
        (p.1.1.1 i.n i.σ i.j i.d i.b i.s))
  cone_comap f σ j d b s := congrArg (coefficient d) (AbDiagram.cones.val_comap p.1.1 f σ j b s)
  cone_comp {n} σ i j d b s t :=
    (congrArg (coefficient (c := c) (w := w) (e := m)
      (p := .of ((σ.1 : ComposableArrows P n).obj j.down)) d)
        (AbDiagram.cones.val_comp p.1.1 σ i j b s t)).trans
      (coefficient_act (c := c) (w := w) (e := m)
        ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl) i j t (p.1.1.1 n σ i d b s))
  apex_map {d d'} θ x := congrArg (coefficient d') (p.2.1 d d' θ x)
  compat {n} σ j d x s :=
    (congrArg (coefficient (c := c) (w := w) (e := m)
      (p := .of ((σ.1 : ComposableArrows P n).obj j.down)) d) (p.2.2 n σ j d x s)).trans
      (coefficient_act (c := c) (w := w) (e := m) (apexChain σ.1) (CoherentNerve.apex n)
        (aboveApex n j) s (p.1.2 d x))

/-- The image of an element under compatible maps of algebras, at an index. -/
noncomputable def scalarValue {R : CommDGAlgCat.{u} k}
    (ψ : (unitDiagram c w).PairScalars ι R.obj) (r : R.obj.carrier)
    (i : ModuleDiagram.PairIndex (P := P) B B') : (pairLevel c w i).obj.carrier :=
  match i with
  | Sum.inl q => (ψ.cone q).toAlgHom r
  | Sum.inr x => (ψ.apex x.1 x.2).toAlgHom r

/-- Every pair family is the family of values of a pair. -/
theorem exists_value_eq {z : ∀ i, (pairLevel c w i).obj.carrier}
    (hz : IsPairFamily c w ι m z) :
    ∃ p : (unitDiagram c w).pairs ι m, ∀ i, value p i = z i := by
  choose a ha using fun q => exists_coefficient_eq (hz.mem (Sum.inl q))
  choose b hb using fun x => exists_coefficient_eq (hz.mem (Sum.inr x))
  have h₁ : ∀ (q : ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) B) {d' : SimplexCategoryᵒᵖ}
      (θ : q.d ⟶ d'), a ⟨q.n, q.σ, q.j, d', B.map θ q.b, (Chains _ _).map θ q.s⟩ =
        (((unitDiagram c w).elements m).obj (ModuleDiagram.indexObj q)).map θ (a q) :=
    fun q d' θ => coefficient_injective ((ha _).trans ((hz.cone_map q θ).trans
      ((congrArg _ (ha q).symm).trans (coefficient_map θ (a q)).symm)))
  have h₂ : ∀ (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (x : B'.obj d),
      b ⟨d', B'.map θ x⟩ =
        (((unitDiagram c w).elements m).obj WithInitial.star).map θ (b ⟨d, x⟩) :=
    fun d d' θ x => coefficient_injective ((hb _).trans ((hz.apex_map θ x).trans
      ((congrArg _ (hb ⟨d, x⟩).symm).trans (coefficient_map θ (b ⟨d, x⟩)).symm)))
  have h₃ : ∀ {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (i j : Level.{u} n)
      (d : SimplexCategoryᵒᵖ) (e : B.obj d)
      (s : (Chains (CoherentNerve.apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d),
      a ⟨n, σ, j, d, e, Chains.comp s (Chains.push (aboveApex n) t)⟩ =
        ((unitDiagram c w).elements m).act ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl)
          i j d t (a ⟨n, σ, i, d, e, s⟩) := fun {n} σ i j d e s t =>
    coefficient_injective ((ha _).trans ((hz.cone_comp σ i j d e s t).trans
      ((congrArg _ (ha _).symm).trans
        (coefficient_act ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl) i j t _).symm)))
  have h₄ : ∀ {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n)
      (d : SimplexCategoryᵒᵖ) (x : B'.obj d)
      (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d),
      a ⟨n, σ, j, d, ι.app d x, s⟩ = ((unitDiagram c w).elements m).act (apexChain σ.1)
        (CoherentNerve.apex n) (aboveApex n j) d s (b ⟨d, x⟩) := fun {n} σ j d x s =>
    coefficient_injective ((ha _).trans ((hz.compat σ j d x s).trans
      ((congrArg _ (hb ⟨d, x⟩).symm).trans
        (coefficient_act (apexChain σ.1) (CoherentNerve.apex n) (aboveApex n j) s _).symm)))
  have h₅ : ∀ {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌))
      (j : Level.{u} l) (d : SimplexCategoryᵒᵖ) (e : B.obj d)
      (s : (Chains (CoherentNerve.apex l) (aboveApex l j)).obj d),
      (a ⟨n, σ, levelMap f j, d, e, Chains.push (coneMap f) s⟩ :
        (((unitDiagram c w).elements m).obj (.of ((σ.1 : ComposableArrows P n).obj
          (levelMap f j).down))).obj d) =
        a ⟨l, ((⊤ : (nerve P).Subcomplex) : SSet.{u}).map f.op σ, j, d, e, s⟩ :=
    fun f σ j d e s => coefficient_injective
      ((ha _).trans ((hz.cone_comap f σ j d e s).trans (ha _).symm))
  refine ⟨⟨(⟨fun n σ j d e s => a ⟨n, σ, j, d, e, s⟩,
      fun n σ j d d' θ e s => h₁ ⟨n, σ, j, d, e, s⟩ θ,
      fun l n f σ j d e s => h₅ f σ j d e s,
      fun n σ i j d e s t => h₃ σ i j d e s t⟩, fun d x => b ⟨d, x⟩),
    h₂, fun n σ j d x s => h₄ σ j d x s⟩, ?_⟩
  rintro (i | x)
  exacts [ha i, hb x]

namespace IsPairFamily

/-- The difference of pair families. -/
theorem sub {z z' : ∀ i, (pairLevel c w i).obj.carrier} (h : IsPairFamily c w ι m z)
    (h' : IsPairFamily c w ι m z') : IsPairFamily c w ι m fun i => z i - z' i where
  mem i := sub_mem (h.mem i) (h'.mem i)
  cone_map i _ θ := (congrArg₂ (· - ·) (h.cone_map i θ) (h'.cone_map i θ)).trans
    (map_sub _ _ _).symm
  cone_comap f σ j d b s :=
    congrArg₂ (· - ·) (h.cone_comap f σ j d b s) (h'.cone_comap f σ j d b s)
  cone_comp σ i j d b s t := (congrArg₂ (· - ·) (h.cone_comp σ i j d b s t)
    (h'.cone_comp σ i j d b s t)).trans (map_sub _ _ _).symm
  apex_map θ x := (congrArg₂ (· - ·) (h.apex_map θ x) (h'.apex_map θ x)).trans
    (map_sub _ _ _).symm
  compat σ j d x s := (congrArg₂ (· - ·) (h.compat σ j d x s) (h'.compat σ j d x s)).trans
    (map_sub _ _ _).symm

/-- The differential of a pair family. -/
theorem diff {z : ∀ i, (pairLevel c w i).obj.carrier} (h : IsPairFamily c w ι m z) :
    IsPairFamily c w ι (m - 1) fun i => (pairLevel c w i).obj.d (z i) where
  mem i := (pairLevel c w i).obj.d_mem (h.mem i)
  cone_map i _ θ := (congrArg _ (h.cone_map i θ)).trans (DGAlgCat.Hom.map_d _ _).symm
  cone_comap f σ j d b s := congrArg (fun v => (level c w _ d).obj.d v) (h.cone_comap f σ j d b s)
  cone_comp σ i j d b s t := (congrArg _ (h.cone_comp σ i j d b s t)).trans
    (DGAlgCat.Hom.map_d _ _).symm
  apex_map θ x := (congrArg _ (h.apex_map θ x)).trans (DGAlgCat.Hom.map_d _ _).symm
  compat σ j d x s := (congrArg _ (h.compat σ j d x s)).trans (DGAlgCat.Hom.map_d _ _).symm

/-- The maps with pair families as values on generators have pair families as values. -/
theorem extend [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
    {y : ∀ i : ModuleDiagram.PairIndex (P := P) B B', G.Index → (pairLevel c w i).obj.carrier}
    (hy : ∀ g, IsPairFamily c w ι (G.degree g : ℤ) fun i => y i g) {r : R.obj.carrier}
    (hr : r ∈ R.obj.deg m) : IsPairFamily c w ι m fun i => G.extend (y i) r where
  mem i := G.extend_mem_deg (fun g => (hy g).mem i) hr
  cone_map i _ θ := G.extend_eq_map_extend
    ((tensorForms (algebra c w (ModuleDiagram.indexObj i)).1).map θ)
    (fun g => (hy g).mem (Sum.inl i)) (fun g => (hy g).cone_map i θ) r
  cone_comap {_ n} f σ j d b s := congrArg (fun v => G.extend
    (S := level c w (.of ((σ.1 : ComposableArrows P n).obj (levelMap f j).down)) d) v r)
    (funext fun g => (hy g).cone_comap f σ j d b s)
  cone_comp {n} σ i j d b s t := G.extend_eq_map_extend
    ((unitDiagram c w).levelMor ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl) i j d t).algHom
    (fun g => (hy g).mem (Sum.inl ⟨n, σ, i, d, b, s⟩))
    (fun g => (hy g).cone_comp σ i j d b s t) r
  apex_map {d _} θ x := G.extend_eq_map_extend ((tensorForms (algebra c w .star).1).map θ)
    (fun g => (hy g).mem (Sum.inr ⟨d, x⟩)) (fun g => (hy g).apex_map θ x) r
  compat {n} σ j d x s := G.extend_eq_map_extend
    ((unitDiagram c w).levelMor (apexChain σ.1) (CoherentNerve.apex n) (aboveApex n j) d s).algHom
    (fun g => (hy g).mem (Sum.inr ⟨d, x⟩)) (fun g => (hy g).compat σ j d x s) r

/-- Compatible maps of algebras send an element to a pair family. -/
theorem of_pairScalars {R : CommDGAlgCat.{u} k} (ψ : (unitDiagram c w).PairScalars ι R.obj)
    {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) :
    IsPairFamily c w ι m (scalarValue ψ r) where
  mem := by
    rintro (i | x)
    exacts [(ψ.cone i).map_mem hr, (ψ.apex x.1 x.2).map_mem hr]
  cone_map i _ θ := congrArg (fun φ => φ.toAlgHom r) (ψ.cone_map i θ)
  cone_comap f σ j d b s := congrArg (fun φ => φ.toAlgHom r) (ψ.cone_comap f σ j d b s)
  cone_comp σ i j d b s t := congrArg (fun φ => φ.toAlgHom r) (ψ.cone_comp σ i j d b s t)
  apex_map θ x := congrArg (fun φ => φ.toAlgHom r) (ψ.apex_map θ x)
  compat σ j d x s := congrArg (fun φ => φ.toAlgHom r) (ψ.compat σ j d x s)

end IsPairFamily

section Assembly

variable {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  (F : ∀ i : ModuleDiagram.PairIndex (P := P) B B', R ⟶ pairLevel c w i)

/-- Maps that agree on generators up to a map of algebras agree up to it. -/
theorem hom_eq_comp_of_gen {S S' : CommDGAlgCat.{u} k} {f : R ⟶ S} {f' : R ⟶ S'} (φ : S ⟶ S')
    (h : ∀ g, f'.hom.toAlgHom (G.gen g) = φ.hom.toAlgHom (f.hom.toAlgHom (G.gen g))) :
    f'.hom = f.hom ≫ φ.hom :=
  congrArg InducedCategory.Hom.hom (G.hom_ext (f := f') (f' := f ≫ φ) h)

variable (hF : ∀ g, IsPairFamily c w ι (G.degree g : ℤ) fun i => (F i).hom.toAlgHom (G.gen g))

include hF

theorem cone_map_of_gen (i : ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) B)
    {d' : SimplexCategoryᵒᵖ} (θ : i.d ⟶ d') :
    (F (Sum.inl ⟨i.n, i.σ, i.j, d', B.map θ i.b, (Chains _ _).map θ i.s⟩)).hom =
      (F (Sum.inl i)).hom ≫
        ((tensorForms (algebra c w (ModuleDiagram.indexObj i)).1).map θ).hom :=
  hom_eq_comp_of_gen G ((tensorForms (algebra c w (ModuleDiagram.indexObj i)).1).map θ)
    fun g => (hF g).cone_map i θ

theorem cone_comp_of_gen {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌))
    (i j : Level.{u} n) (d : SimplexCategoryᵒᵖ) (b : B.obj d)
    (s : (Chains (CoherentNerve.apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d) :
    (F (Sum.inl ⟨n, σ, j, d, b, Chains.comp s (Chains.push (aboveApex n) t)⟩)).hom =
      (F (Sum.inl ⟨n, σ, i, d, b, s⟩)).hom ≫ ((unitDiagram c w).levelMor
        ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl) i j d t).algHom.hom :=
  hom_eq_comp_of_gen G ((unitDiagram c w).levelMor
    ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl) i j d t).algHom
    fun g => (hF g).cone_comp σ i j d b s t

theorem apex_map_of_gen {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : B'.obj d) :
    (F (Sum.inr ⟨d', B'.map θ x⟩)).hom =
      (F (Sum.inr ⟨d, x⟩)).hom ≫ ((tensorForms (algebra c w .star).1).map θ).hom :=
  hom_eq_comp_of_gen G ((tensorForms (algebra c w .star).1).map θ) fun g => (hF g).apex_map θ x

theorem compat_of_gen {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (x : B'.obj d)
    (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d) :
    (F (Sum.inl ⟨n, σ, j, d, ι.app d x, s⟩)).hom =
      (F (Sum.inr ⟨d, x⟩)).hom ≫ ((unitDiagram c w).levelMor (apexChain σ.1)
        (CoherentNerve.apex n) (aboveApex n j) d s).algHom.hom :=
  hom_eq_comp_of_gen G ((unitDiagram c w).levelMor (apexChain σ.1) (CoherentNerve.apex n)
    (aboveApex n j) d s).algHom fun g => (hF g).compat σ j d x s

theorem cone_comap_of_gen {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌)
    (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} l) (d : SimplexCategoryᵒᵖ)
    (b : B.obj d) (s : (Chains (CoherentNerve.apex l) (aboveApex l j)).obj d) :
    (F (Sum.inl ⟨n, σ, levelMap f j, d, b, Chains.push (coneMap f) s⟩)).hom =
      (F (Sum.inl ⟨l, ((⊤ : (nerve P).Subcomplex) : SSet.{u}).map f.op σ, j, d, b, s⟩)).hom :=
  congrArg InducedCategory.Hom.hom (G.hom_ext fun g => (hF g).cone_comap f σ j d b s)

/-- Maps whose values on generators are pair families are compatible. -/
theorem exists_pairScalars_of_gen :
    ∃ ψ : (unitDiagram c w).PairScalars ι R.obj,
      (∀ q, ψ.cone q = (F (Sum.inl q)).hom) ∧
        ∀ d x, ψ.apex d x = (F (Sum.inr ⟨d, x⟩)).hom :=
  ⟨{ cone := fun q => (F (Sum.inl q)).hom
     apex := fun d x => (F (Sum.inr ⟨d, x⟩)).hom
     cone_map := cone_map_of_gen G F hF
     cone_comap := cone_comap_of_gen G F hF
     cone_comp := cone_comp_of_gen G F hF
     apex_map := apex_map_of_gen G F hF
     compat := compat_of_gen G F hF }, fun _ => rfl, fun _ _ => rfl⟩

end Assembly

end unitDiagram

end DerivedGeometry
