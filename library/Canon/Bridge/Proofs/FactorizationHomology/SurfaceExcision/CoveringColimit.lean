import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Colimits over covering diagrams in an ordered set

Let `Φ` be a map from the nerve of an ordered set `X` to a quasicategory, `B` a part of `X` below
`m` and `f` a diagram in `X` below `m`.  Let the value of `Φ` at every `f t` be the colimit of its
values at the members of `B` below `f t`, and let for each member of `B` the indices `t` with
`f t` above it form a weakly contractible category.  Then the value at `m` is the colimit of the
values of `f` exactly when it is the colimit of the values at `B`: colimits of colimits are
colimits, and the pairs of an index and a member below it are final over `B`.

## Main definitions

* `SSet.coneChain`: the cylinder of a monotone diagram below an element.

## Main results

* `SSet.isColimitCylinder_coneChain_iff`

See more: Lurie, *Higher topos theory*, Corollary 4.2.3.10.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe w

noncomputable section

namespace SSet

variable {T : Type w} [Category.{w} T] {X : Type w} [Preorder X]

/-- Chains in an ordered set are equal when their members are. -/
theorem chain_ext {A : Type*} [Category A] {s s' : A ⥤ X} (h : ∀ a, s.obj a = s'.obj a) :
    s = s' :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- The vertex of an element of an ordered set. -/
abbrev elementVertex (x : X) : (CategoryTheory.nerve X) _⦋0⦌ :=
  ComposableArrows.mk₀ x

theorem ite_le_ite {j j' : Fin 2} (hj : j ≤ j') {a a' x : X} (ha : a ≤ a') (hx : a ≤ x) :
    (if j = 0 then a else x) ≤ if j' = 0 then a' else x := by
  fin_cases j <;> fin_cases j'
  exacts [ha, hx, absurd hj (by decide), le_refl x]

/-- The cylinder of a diagram `f` in an ordered set below the element `x`. -/
def coneChain (f : T ⥤ X) (x : X) (hx : ∀ t, f.obj t ≤ x) :
    CategoryTheory.nerve T ⊗ Δ[1] ⟶ CategoryTheory.nerve X where
  app _ := ↾fun p ↦ Monotone.functor
    (f := fun i ↦ if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then f.obj (p.1.obj i) else x)
    fun _ _ h ↦ ite_le_ite ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)
      (f.map (p.1.map (homOfLE h))).le (hx _)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ chain_ext fun _ ↦ rfl

variable (f : T ⥤ X) (x : X) (hx : ∀ t, f.obj t ≤ x)

theorem ι₁_coneChain : ι₁ ≫ coneChain f x hx = SSet.const (elementVertex x) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ chain_ext fun _ ↦ by
    show (if (1 : Fin 2) = 0 then x else x) = x
    exact ite_self x

theorem ι₁_coneChain_comp {Y : SSet.{w}} (Φ : CategoryTheory.nerve X ⟶ Y) :
    ι₁ ≫ coneChain f x hx ≫ Φ = SSet.const (Φ.app _ (elementVertex x)) :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ) (ι₁_coneChain f x hx))).trans
    (const_comp _ _)

theorem ι₀_coneChain_app (t : (CategoryTheory.nerve T) _⦋0⦌) :
    (ι₀ ≫ coneChain f x hx).app _ t = elementVertex (f.obj (t.obj 0)) :=
  chain_ext fun i ↦ (show (if (0 : Fin 2) = 0 then f.obj (t.obj i) else x) = f.obj (t.obj i) from
    if_pos rfl).trans (congrArg (fun i ↦ f.obj (t.obj i)) (Subsingleton.elim (α := Fin 1) i 0))

/-- The value of a map out of a standard simplex at a simplex is a restriction of its value at
the whole simplex. -/
theorem app_yonedaEquiv_map {K : SSet.{w}} {n : ℕ} (s : (Δ[n] : SSet.{w}) ⟶ K)
    {l : SimplexCategoryᵒᵖ} (g : l.unop ⟶ ⦋n⦌) :
    s.app l (stdSimplex.objEquiv.symm g) = K.map g.op (yonedaEquiv s) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply s g.op _)
  refine congrArg (s.app l) (stdSimplex.objEquiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  exact (Category.comp_id g).symm

/-- The inclusion of a part of an ordered set. -/
abbrev partIncl (B : Set X) : B ⥤ X :=
  Monotone.functor (f := Subtype.val) fun _ _ h ↦ h

variable (B : Set X)

/-- The chains in a part lying below the value of the diagram at a vertex. -/
def belowValue (t : (CategoryTheory.nerve T) _⦋0⦌) :
    (CategoryTheory.nerve B).Subcomplex where
  obj _ := {s | ∀ i, (s.obj i).1 ≤ f.obj (t.obj 0)}
  map _ _ hs _ := hs _

/-- The chains in the part below one value as chains in a smaller part. -/
def belowValueIso (t : (CategoryTheory.nerve T) _⦋0⦌) :
    (belowValue f B t : SSet) ≅ CategoryTheory.nerve {b : X | b ∈ B ∧ b ≤ f.obj (t.obj 0)} where
  hom :=
    { app := fun _ ↦ ↾fun s ↦ Monotone.functor
        (f := fun i ↦ (⟨(s.1.obj i).1, (s.1.obj i).2, s.2 i⟩ :
          {b : X | b ∈ B ∧ b ≤ f.obj (t.obj 0)}))
        fun _ _ h ↦ (s.1.map (homOfLE h)).le
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _ }
  inv :=
    { app := fun _ ↦ ↾fun s ↦ ⟨Monotone.functor (f := fun i ↦ (⟨(s.obj i).1, (s.obj i).2.1⟩ : B))
        (fun _ _ h ↦ (s.map (homOfLE h)).le), fun i ↦ (s.obj i).2.2⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext <|
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _ }
  hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext <|
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  inv_hom_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- The chains with members in a full subcategory are those of its nerve. -/
def fullPartIso (P : ObjectProperty T) :
    CategoryTheory.nerve P.FullSubcategory ≅
      ((CategoryTheory.nerve T).fullSubcomplex_o fun t ↦ P (t.obj 0) : SSet) where
  hom :=
    { app := fun _ ↦ ↾fun s ↦ ⟨s ⋙ P.ι, fun i ↦ (s.obj i).property⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun s ↦ P.lift s.1 s.2
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem isRightFibration_belowValue (t : (CategoryTheory.nerve T) _⦋0⦌) :
    IsRightFibration_o ((belowValue f B t).ι ≫ 𝟙 _) := by
  intro n i hi
  constructor
  intro top bottom sq
  have hmem : yonedaEquiv bottom ∈ (belowValue f B t).obj (op ⦋n + 1⦌) := by
    intro j
    let last : (Λ[n + 1, i] : SSet) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
        simp only [horn, ne_eq, Set.mem_ofPred_eq]
        intro hu
        have hcard := Set.ext_iff.1 hu
        by_cases hl : i = Fin.last (n + 1)
        · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := ⟨0, fun e ↦ absurd (e ▸ hi) (lt_irrefl _)⟩
          rcases (hcard j).2 trivial with h | h
          · obtain ⟨_, rfl⟩ := h
            exact hj hl.symm
          · exact hj h
        · rcases (hcard 0).2 trivial with h | h
          · obtain ⟨_, he⟩ := h
            exact absurd (show Fin.last (n + 1) = 0 from he) (Fin.last_pos.ne')
          · exact absurd (show (0 : Fin (n + 2)) = i from h) hi.ne⟩
    have hw := (top.app (op ⦋0⦌) last).2 0
    have e : (top.app (op ⦋0⦌) last).1 =
        (CategoryTheory.nerve B).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op
          (yonedaEquiv bottom) := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) last).trans ?_
      exact app_yonedaEquiv_map bottom _
    rw [e] at hw
    exact (show ((yonedaEquiv bottom).obj j).1 ≤ ((yonedaEquiv bottom).obj (Fin.last (n + 1))).1
      from ((yonedaEquiv bottom).map (homOfLE (Fin.le_last j))).le).trans hw
  have hlift : Subcomplex.range bottom ≤ belowValue f B t := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact hmem
  refine ⟨⟨⟨Subcomplex.lift bottom hlift, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (belowValue f B t).ι, Category.assoc, Subcomplex.lift_ι]
    exact (sq.w.trans rfl).symm.trans (by rw [Category.comp_id])
  · rw [Category.comp_id, Subcomplex.lift_ι]

variable {f B} in
/-- Over a member of the part the chains below the values are indexed by the indices above it. -/
theorem indexPart_eq_of_const {n : ℕ} {K : SSet.{w}} (j : K ⟶ CategoryTheory.nerve B)
    (y : K _⦋n⦌) {b : B} (hy : ∀ i : Fin (n + 1), (j.app _ y).obj i = b) :
    indexPart (fun t ↦ (belowValue f B t).preimage j) y =
      (CategoryTheory.nerve T).fullSubcomplex_o fun t ↦ b.1 ≤ f.obj (t.obj 0) := by
  refine congrArg (CategoryTheory.nerve T).fullSubcomplex_o (funext fun t ↦ propext ?_)
  exact ⟨fun h ↦ (congrArg Subtype.val (hy 0)).symm.le.trans (h 0),
    fun hb i ↦ (congrArg Subtype.val (hy i)).le.trans hb⟩

/-- Over a member of the part the pairs of an index and a chain below its value form a weakly
contractible simplicial set if the indices above the member do. -/
theorem isWeakEquivalence_snd_belowValue (s : (Δ[0] : SSet.{w}) ⟶ CategoryTheory.nerve B)
    (h : Canon.IsWeakEquivalence (terminal.from (CategoryTheory.nerve
      (ObjectProperty.FullSubcategory fun t : T ↦ ((yonedaEquiv s).obj 0).1 ≤ f.obj t)))) :
    Canon.IsWeakEquivalence ((mappingSimplex fun t ↦ (belowValue f B t).preimage
      (vertexFibre (𝟙 (CategoryTheory.nerve B)) s).ι).ι ≫ snd (CategoryTheory.nerve T) _) := by
  let K₀ : (CategoryTheory.nerve B).Subcomplex := vertexFibre (𝟙 (CategoryTheory.nerve B)) s
  let F₀ := fun t ↦ (belowValue f B t).preimage K₀.ι
  have hconst : ∀ {n : ℕ} (y : (K₀ : SSet.{w}) _⦋n⦌) (i : Fin (n + 1)),
      y.1.obj i = (yonedaEquiv s).obj 0 := fun {n} y i ↦ by
    obtain ⟨y, z, hz⟩ := y
    obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
    refine (congrArg (fun w : (CategoryTheory.nerve B) _⦋n⦌ ↦ w.obj i) hz.symm).trans ?_
    rw [app_yonedaEquiv_map]
    exact congrArg (yonedaEquiv s).obj (Subsingleton.elim (α := Fin 1) _ _)
  have hc : ∀ {n : ℕ} (y : (K₀ : SSet.{w}) _⦋n⦌), Canon.IsWeakEquivalence
      (terminal.from (indexPart F₀ y : SSet.{w})) := fun {n} y ↦ by
    rw [indexPart_eq_of_const (f := f) K₀.ι y (hconst y)]
    have e := (Canon.IsWeakEquivalence.of_isIso
      (fullPartIso (T := T) fun t ↦ ((yonedaEquiv s).obj 0).1 ≤ f.obj t).inv).comp h
    rwa [Subsingleton.elim (_ ≫ _) (terminal.from _)] at e
  have hu : Canon.IsWeakEquivalence (mappingSimplex.toUnion F₀ ⊤ fun _ ↦ le_top) :=
    mappingSimplex.isWeakEquivalence_toUnion F₀ ⊤ (fun _ ↦ le_top) fun y _ ↦ hc y
  have e : mappingSimplex.toUnion F₀ ⊤ (fun _ ↦ le_top) ≫ (⊤ : (K₀ : SSet.{w}).Subcomplex).ι =
      (mappingSimplex F₀).ι ≫ snd (CategoryTheory.nerve T) _ := Subcomplex.lift_ι _ _
  have := hu.comp (Canon.IsWeakEquivalence.of_isIso (⊤ : (K₀ : SSet.{w}).Subcomplex).ι)
  rw [e] at this
  exact this

variable {f B} {m : X} (hf : ∀ t, f.obj t ≤ m) (hB : ∀ b ∈ B, b ≤ m)

/-- The simplices from members of the part through the values of the diagram to `m`. -/
def coverTriangle : ((mappingSimplex (belowValue f B)) : SSet) ⊗ Δ[2] ⟶
    CategoryTheory.nerve X where
  app _ := ↾fun p ↦ Monotone.functor
    (f := fun i ↦ ![(p.1.1.2.obj i).1, f.obj (p.1.1.1.obj i), m]
      ((stdSimplex.objEquiv p.2).toOrderHom i))
    fun i j h ↦ by
      have he := (stdSimplex.objEquiv p.2).toOrderHom.monotone h
      have hk : (p.1.1.2.obj i).1 ≤ (p.1.1.2.obj j).1 := (p.1.1.2.map (homOfLE h)).le
      have ht : f.obj (p.1.1.1.obj i) ≤ f.obj (p.1.1.1.obj j) :=
        (f.map (p.1.1.1.map (homOfLE h))).le
      have hkt : (p.1.1.2.obj i).1 ≤ f.obj (p.1.1.1.obj j) := p.1.2 j i
      beta_reduce
      generalize (stdSimplex.objEquiv p.2).toOrderHom i = a at he ⊢
      generalize (stdSimplex.objEquiv p.2).toOrderHom j = b at he ⊢
      fin_cases a <;> fin_cases b
      exacts [hk, hkt, hB _ (p.1.1.2.obj i).2, absurd he (by decide), ht, hf _,
        absurd he (by decide), absurd he (by decide), le_refl m]
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ chain_ext fun _ ↦ rfl

/-- **Colimits over a covering diagram.** If at each value of the diagram the members of the part
below it give a colimit and the indices above each member are weakly contractible, the diagram
has colimit at `m` exactly when the part has. -/
theorem isColimitCylinder_coneChain_iff {Y : SSet.{w}} [Quasicategory Y]
    (Φ : CategoryTheory.nerve X ⟶ Y)
    (hfib : ∀ t : T, IsColimitCylinder
      (coneChain (partIncl {b : X | b ∈ B ∧ b ≤ f.obj t}) (f.obj t)
        (fun b : {b : X | b ∈ B ∧ b ≤ f.obj t} ↦ b.2.2) ≫ Φ)
      (Φ.app _ (elementVertex (f.obj t))))
    (hcontr : ∀ b ∈ B, Canon.IsWeakEquivalence (terminal.from
      (CategoryTheory.nerve (ObjectProperty.FullSubcategory fun t : T ↦ b ≤ f.obj t)))) :
    IsColimitCylinder (coneChain f m hf ≫ Φ) (Φ.app _ (elementVertex m)) ↔
      IsColimitCylinder (coneChain (partIncl B) m (fun b : B ↦ hB b.1 b.2) ≫ Φ)
        (Φ.app _ (elementVertex m)) := by
  let F := belowValue f B
  have hmono : ∀ e : (CategoryTheory.nerve T) _⦋1⦌,
      F ((CategoryTheory.nerve T).δ 1 e) ≤ F ((CategoryTheory.nerve T).δ 0 e) :=
    fun e _ _ hs i ↦ (hs i).trans (f.map (e.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))).le
  let c := coneChain f m hf ≫ Φ
  have hc₁ : ι₁ ≫ c = SSet.const (Φ.app _ (elementVertex m)) := by
    exact ι₁_coneChain_comp f m hf Φ
  have hk₁ : ι₁ ≫ coneChain (partIncl B) m (fun b : B ↦ hB b.1 b.2) ≫ Φ =
      SSet.const (Φ.app _ (elementVertex m)) :=
    ι₁_coneChain_comp (partIncl B) m _ Φ
  let Ψ := coverTriangle (f := f) (B := B) hf hB ≫ Φ
  have hshort : (mappingSimplex F : SSet) ◁ stdSimplex.δ 0 ≫ coverTriangle hf hB =
      ((mappingSimplex F).ι ≫ fst _ _) ▷ Δ[1] ≫ coneChain f m hf := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ chain_ext fun i ↦ ?_
    show ![(p.1.1.2.obj i).1, f.obj (p.1.1.1.obj i), m]
        (Fin.succAbove 0 ((stdSimplex.objEquiv p.2).toOrderHom i)) =
      if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then f.obj (p.1.1.1.obj i) else m
    generalize (stdSimplex.objEquiv p.2).toOrderHom i = a
    fin_cases a <;> rfl
  have hlong : (mappingSimplex F : SSet) ◁ stdSimplex.δ 1 ≫ coverTriangle hf hB =
      ((mappingSimplex F).ι ≫ snd _ _) ▷ Δ[1] ≫
        coneChain (partIncl B) m (fun b : B ↦ hB b.1 b.2) := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ chain_ext fun i ↦ ?_
    show ![(p.1.1.2.obj i).1, f.obj (p.1.1.1.obj i), m]
        (Fin.succAbove 1 ((stdSimplex.objEquiv p.2).toOrderHom i)) =
      if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then (p.1.1.2.obj i).1 else m
    generalize (stdSimplex.objEquiv p.2).toOrderHom i = a
    fin_cases a <;> rfl
  have hfibre : ∀ t, mappingSimplex.fibre F t ▷ Δ[1] ≫
      (mappingSimplex F : SSet) ◁ stdSimplex.δ 2 ≫ coverTriangle hf hB =
      (belowValueIso f B t).hom ▷ Δ[1] ≫
        coneChain (partIncl {b : X | b ∈ B ∧ b ≤ f.obj (t.obj 0)}) (f.obj (t.obj 0))
          (fun b ↦ b.2.2) := fun t ↦ by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ chain_ext fun i ↦ ?_
    show ![(p.1.1.obj i).1, f.obj (t.obj _), m]
        (Fin.succAbove 2 ((stdSimplex.objEquiv p.2).toOrderHom i)) =
      if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then (p.1.1.obj i).1 else f.obj (t.obj 0)
    generalize (stdSimplex.objEquiv p.2).toOrderHom i = a
    fin_cases a <;> rfl
  refine (isColimitCylinder_mappingSimplex_iff hmono
    ((mappingSimplex F : SSet) ◁ stdSimplex.δ 2 ≫ Ψ) (fun t ↦ ?_) c rfl hc₁ Ψ rfl
    (by rw [reassoc_of% hshort])).trans ?_
  · rw [reassoc_of% hfibre]
    have e : (ι₀ ≫ c).app _ t = Φ.app _ (elementVertex (f.obj (t.obj 0))) :=
      congrArg (Φ.app _) (ι₀_coneChain_app f m hf t)
    rw [e]
    exact (IsColimitCylinder.precomp_iff_rightAnodyne (ι₁_coneChain_comp (partIncl _) _ _ Φ)
      (belowValueIso f B t).hom (rightAnodyne.of_isIso _)).2 (hfib (t.obj 0))
  rw [reassoc_of% hlong]
  exact IsColimitCylinder.precomp_iff_mappingSimplex
    (p := 𝟙 (CategoryTheory.nerve B)) (fun n i _ ↦ inferInstance) F hmono
    (isRightFibration_belowValue f B)
    (fun s ↦ isWeakEquivalence_snd_belowValue f B s (hcontr _ (Subtype.prop _))) hk₁

end SSet

end
