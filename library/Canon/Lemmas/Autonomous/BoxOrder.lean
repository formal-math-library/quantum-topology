/-
The order of two boxes, along one wire and across two wires, is an invariant of planar isotopy.
-/
import Canon.Lemmas.Autonomous.WordDiagrams
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The order of two boxes

Two distinct morphism variables `f, g : a → a` of an autonomous signature give two diagrams on
one wire: the box `f` followed by the box `g`, and `g` followed by `f`.  They have the same
domain, the same codomain and the same morphism variables on their boxes, but they are not
planar isotopic.  The proof uses the freeness theorem: the diagrams modulo planar isotopy form
a free autonomous category, which has a monoidal functor to the finite-dimensional rational
vector spaces sending `f` and `g` to two endomorphisms of the plane that do not commute.

The tensor products of these two endomorphisms in the two orders differ as well.  So of two
boxes on two parallel wires, `Autonomous.Diagram.twoBoxes`, each slides along its wire, past
the other box, but the two boxes do not exchange their wires.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Autonomous

open WordCat

universe u u₁ v₁

noncomputable section

/-- The plane `ℚ × ℚ` as a finite-dimensional vector space over `ℚ`. -/
def ratPlane : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (ℚ × ℚ)

/-- The projection `(x, y) ↦ (x, 0)` of the plane. -/
def ratPlaneProj : ratPlane ⟶ ratPlane :=
  FGModuleCat.ofHom ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))

/-- The swap `(x, y) ↦ (y, x)` of the plane. -/
def ratPlaneSwap : ratPlane ⟶ ratPlane :=
  FGModuleCat.ofHom (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

/-- The projection and the swap of the plane do not commute. -/
theorem ratPlaneProj_comp_ratPlaneSwap_ne :
    ratPlaneProj ≫ ratPlaneSwap ≠ ratPlaneSwap ≫ ratPlaneProj := by
  intro h
  have h2 := congrArg (fun m : ratPlane ⟶ ratPlane => m.hom.hom ((0, 1) : ℚ × ℚ)) h
  have h3 : (ratPlaneProj ≫ ratPlaneSwap).hom.hom ((0, 1) : ℚ × ℚ) = ((0, 0) : ℚ × ℚ) := by
    show (LinearEquiv.prodComm ℚ ℚ ℚ)
      ((LinearMap.inl ℚ ℚ ℚ) ((LinearMap.fst ℚ ℚ ℚ) ((0, 1) : ℚ × ℚ))) = _
    simp
  have h4 : (ratPlaneSwap ≫ ratPlaneProj).hom.hom ((0, 1) : ℚ × ℚ) = ((1, 0) : ℚ × ℚ) := by
    show (LinearMap.inl ℚ ℚ ℚ)
      ((LinearMap.fst ℚ ℚ ℚ) ((LinearEquiv.prodComm ℚ ℚ ℚ) ((0, 1) : ℚ × ℚ))) = _
    simp
  have h5 : ((0, 0) : ℚ × ℚ) = (1, 0) := h3.symm.trans (h2.trans h4)
  simp at h5

/-- The tensor product of the projection with the swap is not the tensor product of the swap
with the projection. -/
theorem ratPlaneProj_tensor_ratPlaneSwap_ne :
    ratPlaneProj ⊗ₘ ratPlaneSwap ≠ ratPlaneSwap ⊗ₘ ratPlaneProj := by
  intro h
  have h2 := congrArg (fun m : ratPlane ⊗ ratPlane ⟶ ratPlane ⊗ ratPlane =>
    m.hom.hom (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ))) h
  have h3 : (ratPlaneProj ⊗ₘ ratPlaneSwap).hom.hom (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) =
      (0 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) := by
    show ((LinearMap.inl ℚ ℚ ℚ) ((LinearMap.fst ℚ ℚ ℚ) ((0, 1) : ℚ × ℚ))) ⊗ₜ[ℚ]
      ((LinearEquiv.prodComm ℚ ℚ ℚ) ((1, 0) : ℚ × ℚ)) = _
    have h0 : (LinearMap.inl ℚ ℚ ℚ) ((LinearMap.fst ℚ ℚ ℚ) ((0, 1) : ℚ × ℚ)) = 0 := by simp
    rw [h0, TensorProduct.zero_tmul]
  have h4 : (ratPlaneSwap ⊗ₘ ratPlaneProj).hom.hom (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) =
      ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) := by
    show ((LinearEquiv.prodComm ℚ ℚ ℚ) ((0, 1) : ℚ × ℚ)) ⊗ₜ[ℚ]
      ((LinearMap.inl ℚ ℚ ℚ) ((LinearMap.fst ℚ ℚ ℚ) ((1, 0) : ℚ × ℚ))) = _
    simp
  have h5 : (0 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) :=
    h3.symm.trans (h2.trans h4)
  have h6 := congrArg (fun z => TensorProduct.lid ℚ ℚ
    (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) z)) h5
  simp at h6

end

section

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C]

/-- The interpretation of a morphism variable `f : a → a`, as an endomorphism of the object
that interprets the variable `a`. -/
def Interpretation.endo (i : Interpretation S C) (f : S.Mor) (a : S.Obj)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a) :
    (ObjTerm.var a).eval i.obj ⟶ (ObjTerm.var a).eval i.obj :=
  eqToHom (by rw [hf]) ≫ i.hom f ≫ eqToHom (by rw [hf'])

end

section

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] {D : Type 1} [Category.{0} D] [MonoidalCategory D] [RigidCategory D]

/-- The comparison isomorphisms of two equal object terms differ by identities given by the
equality. -/
theorem comparison_cast {i : Interpretation S C} {F : C ⥤ D} {j : Interpretation S D}
    (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj) {t t' : ObjTerm S.Obj}
    (h : t = t') :
    (φ t).hom = F.map (eqToHom (by rw [h])) ≫ (φ t').hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- A monoidal functor that carries the interpretation `i` to the interpretation `j` carries
the endomorphism interpreting a morphism variable `f : a → a` under `i` to the one under `j`,
up to the comparison isomorphism of the variable `a`. -/
theorem map_endo_of_isComparison {i : Interpretation S C} {F : C ⥤ D} [F.Monoidal]
    {j : Interpretation S D}
    {φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj} (h : i.IsComparison F j φ)
    (f : S.Mor) (a : S.Obj) (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a) :
    F.map (i.endo f a hf hf') ≫ (φ (ObjTerm.var a)).hom =
      (φ (ObjTerm.var a)).hom ≫ j.endo f a hf hf' := by
  have h1 := h.2.2.2.2 f
  rw [comparison_cast φ hf, comparison_cast φ hf'] at h1
  have h2 := congrArg (fun m => F.map (eqToHom (by rw [hf])) ≫ m ≫
    (eqToHom (by rw [hf']) : (S.cod f).eval j.obj ⟶ (ObjTerm.var a).eval j.obj)) h1
  simp only [Interpretation.endo, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at h2 ⊢
  exact h2

end

section

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C]

/-- A free autonomous category has a monoidal functor to the finite-dimensional rational vector
spaces that sends the interpretations of two distinct morphism variables `f, g : a → a` to the
projection and to the swap of the plane, up to one isomorphism of the image of the variable `a`
with the plane. -/
theorem Interpretation.exists_functor_of_isFree (i : Interpretation S C)
    (hfree : IsFree.{u, u₁, v₁, 1, 0} i) {f g : S.Mor} {a : S.Obj} (hfg : f ≠ g)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a) :
    ∃ (F : C ⥤ FGModuleCat.{0} ℚ) (_ : F.Monoidal)
      (φ : F.obj ((ObjTerm.var a).eval i.obj) ≅ ratPlane),
      F.map (i.endo f a hf hf') ≫ φ.hom = φ.hom ≫ ratPlaneProj ∧
        F.map (i.endo g a hg hg') ≫ φ.hom = φ.hom ≫ ratPlaneSwap := by
  classical
  let _ : RigidCategory (FGModuleCat.{0} ℚ) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  let j : Interpretation S (FGModuleCat.{0} ℚ) :=
    { obj := fun _ => ratPlane
      hom := fun h =>
        if hh : h = f then
          eqToHom (show (S.dom h).eval (fun _ => ratPlane) = ratPlane by rw [hh, hf]; rfl) ≫
            ratPlaneProj ≫
            eqToHom (show ratPlane = (S.cod h).eval (fun _ => ratPlane) by rw [hh, hf']; rfl)
        else if hh : h = g then
          eqToHom (show (S.dom h).eval (fun _ => ratPlane) = ratPlane by rw [hh, hg]; rfl) ≫
            ratPlaneSwap ≫
            eqToHom (show ratPlane = (S.cod h).eval (fun _ => ratPlane) by rw [hh, hg']; rfl)
        else 0 }
  have hjf : j.endo f a hf hf' = ratPlaneProj := by
    simp only [Interpretation.endo, j, dif_pos, eqToHom_trans_assoc, Category.assoc,
      eqToHom_trans]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hjg : j.endo g a hg hg' = ratPlaneSwap := by
    simp only [Interpretation.endo, j, dif_neg hfg.symm, dif_pos, eqToHom_trans_assoc,
      Category.assoc, eqToHom_trans]
    exact (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨⟨F, hF, φ, hcmp⟩, -⟩ := hfree (FGModuleCat.{0} ℚ) j
  refine ⟨F, hF, φ (ObjTerm.var a), ?_, ?_⟩
  · rw [← hjf]
    exact map_endo_of_isComparison hcmp f a hf hf'
  · rw [← hjg]
    exact map_endo_of_isComparison hcmp g a hg hg'

/-- In a free autonomous category the interpretations of two distinct morphism variables
`f, g : a → a` do not commute: they are sent to the projection and the swap of the plane by a
monoidal functor into the finite-dimensional vector spaces. -/
theorem Interpretation.endo_comp_endo_ne_of_isFree (i : Interpretation S C)
    (hfree : IsFree.{u, u₁, v₁, 1, 0} i) {f g : S.Mor} {a : S.Obj} (hfg : f ≠ g)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a) :
    i.endo f a hf hf' ≫ i.endo g a hg hg' ≠ i.endo g a hg hg' ≫ i.endo f a hf hf' := by
  obtain ⟨F, _, φ, h1, h2⟩ := i.exists_functor_of_isFree hfree hfg hf hf' hg hg'
  intro h
  have h3 : φ.hom ≫ ratPlaneProj ≫ ratPlaneSwap = φ.hom ≫ ratPlaneSwap ≫ ratPlaneProj := by
    rw [← reassoc_of% h1, ← h2, ← reassoc_of% h2, ← h1, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, h]
  rw [cancel_epi] at h3
  exact ratPlaneProj_comp_ratPlaneSwap_ne h3

/-- In a free autonomous category the tensor product of the interpretations of two distinct
morphism variables `f, g : a → a` depends on their order: a monoidal functor into the
finite-dimensional vector spaces sends the two tensor products to the tensor products of the
projection and the swap of the plane in the two orders. -/
theorem Interpretation.endo_tensor_endo_ne_of_isFree (i : Interpretation S C)
    (hfree : IsFree.{u, u₁, v₁, 1, 0} i) {f g : S.Mor} {a : S.Obj} (hfg : f ≠ g)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a) :
    i.endo f a hf hf' ⊗ₘ i.endo g a hg hg' ≠ i.endo g a hg hg' ⊗ₘ i.endo f a hf hf' := by
  obtain ⟨F, _, φ, h1, h2⟩ := i.exists_functor_of_isFree hfree hfg hf hf' hg hg'
  intro h
  have h3 : (F.map (i.endo f a hf hf') ⊗ₘ F.map (i.endo g a hg hg')) ≫
      Functor.LaxMonoidal.μ F _ _ =
      (F.map (i.endo g a hg hg') ⊗ₘ F.map (i.endo f a hf hf')) ≫
        Functor.LaxMonoidal.μ F _ _ := by
    rw [Functor.LaxMonoidal.μ_natural, Functor.LaxMonoidal.μ_natural, h]
  rw [cancel_mono] at h3
  have h4 : (φ.hom ⊗ₘ φ.hom) ≫ (ratPlaneProj ⊗ₘ ratPlaneSwap) =
      (φ.hom ⊗ₘ φ.hom) ≫ (ratPlaneSwap ⊗ₘ ratPlaneProj) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← h1, ← h2,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, h3]
  rw [cancel_epi] at h4
  exact ratPlaneProj_tensor_ratPlaneSwap_ne h4

end

namespace Diagram

variable {S : Signature.{u}}

/-- A relation between the morphisms of a category and other things is kept when a morphism is
composed with identities given by equalities of objects. -/
theorem rep_eqToHom {L : Type*} [Category L] {Dg : Type*}
    (rep : ∀ {X Y : L}, (X ⟶ Y) → Dg → Prop) {X Y X' Y' : L} (hX : X' = X) (hY : Y = Y')
    (f : X ⟶ Y) (D : Dg) (h : rep f D) : rep (eqToHom hX ≫ f ≫ eqToHom hY) D := by
  subst hX hY
  simpa using h

/-- The order of two boxes on a wire is an invariant of planar isotopy: for distinct morphism
variables `f, g : a → a`, a diagram of the box `f` followed by a diagram of the box `g` is not
planar isotopic to a diagram of `g` followed by a diagram of `f`.  The two composites have the
same domain, the same codomain and the same morphism variables on their boxes.  The proof
compares them in a category of diagrams that is free over the signature. -/
theorem not_planarIsotopic_of_isComp_swap [Category.{u} (List (S.Obj × ℤ))]
    [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
    {i : Interpretation S (List (S.Obj × ℤ))} (hdc : IsDiagramsModuloIsotopy i)
    (hfree : IsFree.{u, u, u, 1, 0} i) {f g : S.Mor} {a : S.Obj} (hfg : f ≠ g)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a)
    {D E D' E' F F' : Diagram S}
    (hD : D.boxes.map Prod.snd = [f]) (hDt : ∀ p, ¬ D.IsTurn p)
    (hDd : D.dom = [(a, 0)]) (hDc : D.cod = [(a, 0)])
    (hE : E.boxes.map Prod.snd = [g]) (hEt : ∀ p, ¬ E.IsTurn p)
    (hEd : E.dom = [(a, 0)]) (hEc : E.cod = [(a, 0)])
    (hD' : D'.boxes.map Prod.snd = [g]) (hDt' : ∀ p, ¬ D'.IsTurn p)
    (hDd' : D'.dom = [(a, 0)]) (hDc' : D'.cod = [(a, 0)])
    (hE' : E'.boxes.map Prod.snd = [f]) (hEt' : ∀ p, ¬ E'.IsTurn p)
    (hEd' : E'.dom = [(a, 0)]) (hEc' : E'.cod = [(a, 0)])
    (hF : F.IsComp D E) (hF' : F'.IsComp D' E') : ¬ F.PlanarIsotopic F' := by
  have a15 := hdc.eval_eq_wires
  obtain ⟨-, -, -, -, -, rep, -, -, -, a4, a5, a6, -, -, -, -, -, -, -, -, a16⟩ := hdc
  have hwf : (S.dom f).eval i.obj = [(a, 0)] := by rw [a15, hf]; rfl
  have hwf' : (S.cod f).eval i.obj = [(a, 0)] := by rw [a15, hf']; rfl
  have hwg : (S.dom g).eval i.obj = [(a, 0)] := by rw [a15, hg]; rfl
  have hwg' : (S.cod g).eval i.obj = [(a, 0)] := by rw [a15, hg']; rfl
  have rf : ∀ G : Diagram S, G.boxes.map Prod.snd = [f] → (∀ p, ¬ G.IsTurn p) →
      G.dom = [(a, 0)] → G.cod = [(a, 0)] → rep (i.endo f a hf hf') G := fun G h1 h2 h3 h4 =>
    rep_eqToHom @rep _ _ _ G (a16 f G h1 h2 (h3.trans hwf.symm) (h4.trans hwf'.symm))
  have rg : ∀ G : Diagram S, G.boxes.map Prod.snd = [g] → (∀ p, ¬ G.IsTurn p) →
      G.dom = [(a, 0)] → G.cod = [(a, 0)] → rep (i.endo g a hg hg') G := fun G h1 h2 h3 h4 =>
    rep_eqToHom @rep _ _ _ G (a16 g G h1 h2 (h3.trans hwg.symm) (h4.trans hwg'.symm))
  intro hiso
  have h1 := a6 _ _ D E F (rf D hD hDt hDd hDc) (rg E hE hEt hEd hEc) hF
  have h2 := a6 _ _ D' E' F' (rg D' hD' hDt' hDd' hDc') (rf E' hE' hEt' hEd' hEc') hF'
  exact i.endo_comp_endo_ne_of_isFree hfree hfg hf hf' hg hg'
    (a5 _ _ F' ((a4 _ F F' h1).2 hiso) h2)

/-- The conditions on a node piece hold for a box `f : a → a'` at the point `(ξ, y)` of a wire
drawn at the height `y` between `x = x₀` and `x = x₁`. -/
theorem nodeOK_box {f : S.Mor} {a a' : S.Obj} (hf : S.dom f = ObjTerm.var a)
    (hf' : S.cod f = ObjTerm.var a') {x₀ ξ x₁ : ℝ} (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y : ℝ) :
    NodeOK S x₀ x₁ (ξ, y) [((a, 0), y)] [((a', 0), y)] [((ξ, y), f)] :=
  ⟨h₀, h₁, by simp, by simp, Or.inl ⟨f, rfl, by rw [hf]; rfl, by rw [hf']; rfl⟩⟩

/-- A node piece with a box at its node has no turning point. -/
theorem nodeD_box_not_isTurn {x₀ x₁ : ℝ} {v : ℝ × ℝ} {L R : List ((S.Obj × ℤ) × ℝ)} {f : S.Mor}
    (h : NodeOK S x₀ x₁ v L R [(v, f)]) (p : ℝ × ℝ) :
    ¬ (nodeD x₀ x₁ v L R [(v, f)] h).IsTurn p := by
  rintro ⟨hbox, e, he, e', he', h2, h3, hne⟩
  have hpv : p = v := by
    by_contra hpv
    exact hne (congrArg Edge.num (eq_of_endsAt_of_mem_nodeEdges h.1 h.2.1 h.2.2.1 h.2.2.2.1 he he'
      hpv (Or.inr h2) (Or.inl h3)))
  rw [hpv] at hbox
  exact hbox (List.mem_singleton_self _)

/-- Two boxes on one wire in the two orders: for distinct morphism variables `f, g : a → a`, the
wire `(a, 0)` drawn from `(0, 0)` to `(4, 0)` with the box `f` at `(1, 0)` and the box `g` at
`(3, 0)` is not planar isotopic to the same wire with `g` at `(1, 0)` and `f` at `(3, 0)`.  The
two diagrams have the same edges, inputs and outputs, and the same morphism variables on their
boxes. -/
theorem exists_not_planarIsotopic_boxes_swap {f g : S.Mor} {a : S.Obj} (hfg : f ≠ g)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a) :
    ∃ F F' : Diagram S, ¬ F.PlanarIsotopic F' ∧
      F.boxes = [((1, 0), f), ((3, 0), g)] ∧ F'.boxes = [((1, 0), g), ((3, 0), f)] ∧
      F'.edges = F.edges ∧ F'.ins = F.ins ∧ F'.outs = F.outs ∧
      F.edges = [((0, 0), (1, 0), a, 0), ((1, 0), (2, 0), a, 0), ((2, 0), (3, 0), a, 0),
        ((3, 0), (4, 0), a, 0)] ∧
      F.ins = [(0, a, 0)] ∧ F.outs = [(0, a, 0)] := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h3 : (2 : ℝ) < 3 := by norm_num
  have h4 : (3 : ℝ) < 4 := by norm_num
  have he : ∀ p q : ℝ × ℝ, mkEdge ((a, 0) : S.Obj × ℤ) p q = (p, q, a, 0) := fun p q => by
    simp [mkEdge]
  refine ⟨hcomp (nodeD 0 2 (1, 0) _ _ _ (nodeOK_box hf hf' h1 h2 0))
      (nodeD 2 4 (3, 0) _ _ _ (nodeOK_box hg hg' h3 h4 0)) rfl rfl,
    hcomp (nodeD 0 2 (1, 0) _ _ _ (nodeOK_box hg hg' h1 h2 0))
      (nodeD 2 4 (3, 0) _ _ _ (nodeOK_box hf hf' h3 h4 0)) rfl rfl,
    ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · exact @not_planarIsotopic_of_isComp_swap S (inferInstanceAs (Category (Obj S.wordSig)))
      (inferInstanceAs (MonoidalCategory (Obj S.wordSig)))
      (inferInstanceAs (RigidCategory (Obj S.wordSig))) (wordInterp S)
      (isDiagramsModuloIsotopy_wordInterp S) (isFree_wordInterp S) f g a hfg hf hf' hg hg'
      _ _ _ _ _ _ rfl (nodeD_box_not_isTurn _) rfl rfl rfl (nodeD_box_not_isTurn _) rfl rfl rfl
      (nodeD_box_not_isTurn _) rfl rfl rfl (nodeD_box_not_isTurn _) rfl rfl
      (hcomp_isComp _ _ _ _) (hcomp_isComp _ _ _ _)
  · show [mkEdge ((a, 0) : S.Obj × ℤ) (0, 0) (1, 0)] ++ [mkEdge (a, 0) (1, 0) (2, 0)] ++
      ([mkEdge ((a, 0) : S.Obj × ℤ) (2, 0) (3, 0)] ++ [mkEdge (a, 0) (3, 0) (4, 0)]) = _
    simp only [he]
    rfl

/-- Which of two boxes lies on the upper wire is an invariant of planar isotopy: for distinct
morphism variables `f, g : a → a`, a diagram of the box `f` drawn above a diagram of the box `g`
is not planar isotopic to a diagram of `g` drawn above a diagram of `f`.  The two have the same
domain, the same codomain and the same morphism variables on their boxes.  The proof compares
them in a category of diagrams that is free over the signature. -/
theorem not_planarIsotopic_of_isTensor_swap [Category.{u} (List (S.Obj × ℤ))]
    [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
    {i : Interpretation S (List (S.Obj × ℤ))} (hdc : IsDiagramsModuloIsotopy i)
    (hfree : IsFree.{u, u, u, 1, 0} i) {f g : S.Mor} {a : S.Obj} (hfg : f ≠ g)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a)
    {D E D' E' F F' : Diagram S}
    (hD : D.boxes.map Prod.snd = [f]) (hDt : ∀ p, ¬ D.IsTurn p)
    (hDd : D.dom = [(a, 0)]) (hDc : D.cod = [(a, 0)])
    (hE : E.boxes.map Prod.snd = [g]) (hEt : ∀ p, ¬ E.IsTurn p)
    (hEd : E.dom = [(a, 0)]) (hEc : E.cod = [(a, 0)])
    (hD' : D'.boxes.map Prod.snd = [g]) (hDt' : ∀ p, ¬ D'.IsTurn p)
    (hDd' : D'.dom = [(a, 0)]) (hDc' : D'.cod = [(a, 0)])
    (hE' : E'.boxes.map Prod.snd = [f]) (hEt' : ∀ p, ¬ E'.IsTurn p)
    (hEd' : E'.dom = [(a, 0)]) (hEc' : E'.cod = [(a, 0)])
    (hF : F.IsTensor D E) (hF' : F'.IsTensor D' E') : ¬ F.PlanarIsotopic F' := by
  have a15 := hdc.eval_eq_wires
  obtain ⟨-, -, -, -, -, rep, -, -, -, a4, a5, -, -, a8, -, -, -, -, -, -, a16⟩ := hdc
  have hwf : (S.dom f).eval i.obj = [(a, 0)] := by rw [a15, hf]; rfl
  have hwf' : (S.cod f).eval i.obj = [(a, 0)] := by rw [a15, hf']; rfl
  have hwg : (S.dom g).eval i.obj = [(a, 0)] := by rw [a15, hg]; rfl
  have hwg' : (S.cod g).eval i.obj = [(a, 0)] := by rw [a15, hg']; rfl
  have rf : ∀ G : Diagram S, G.boxes.map Prod.snd = [f] → (∀ p, ¬ G.IsTurn p) →
      G.dom = [(a, 0)] → G.cod = [(a, 0)] → rep (i.endo f a hf hf') G := fun G h1 h2 h3 h4 =>
    rep_eqToHom @rep _ _ _ G (a16 f G h1 h2 (h3.trans hwf.symm) (h4.trans hwf'.symm))
  have rg : ∀ G : Diagram S, G.boxes.map Prod.snd = [g] → (∀ p, ¬ G.IsTurn p) →
      G.dom = [(a, 0)] → G.cod = [(a, 0)] → rep (i.endo g a hg hg') G := fun G h1 h2 h3 h4 =>
    rep_eqToHom @rep _ _ _ G (a16 g G h1 h2 (h3.trans hwg.symm) (h4.trans hwg'.symm))
  intro hiso
  have h1 := a8 _ _ D E F (rf D hD hDt hDd hDc) (rg E hE hEt hEd hEc) hF
  have h2 := a8 _ _ D' E' F' (rg D' hD' hDt' hDd' hDc') (rf E' hE' hEt' hEd' hEc') hF'
  exact i.endo_tensor_endo_ne_of_isFree hfree hfg hf hf' hg hg'
    (a5 _ _ F' ((a4 _ F F' h1).2 hiso) h2)

/-! ### Two boxes on two parallel wires -/

/-- Two boxes on two parallel wires between the sides `x = 0` and `x = 2`: the box `f` at the
point `(ξ, 3)` of a wire drawn at the height `3`, with the object variable `a` before the box
and `a'` after it, and the box `g` at the point `(ξ', 0)` of a wire drawn at the height `0`,
with the object variables `b` and `b'`. -/
noncomputable def twoBoxes (f g : S.Mor) (a a' b b' : S.Obj) (ξ ξ' : ℝ) : Diagram S :=
  (node 0 2 (ξ, 3) [((a, 0), 3)] [((a', 0), 3)] [((ξ, 3), f)]).stack
    (node 0 2 (ξ', 0) [((b, 0), 0)] [((b', 0), 0)] [((ξ', 0), g)])

section TwoBoxes

variable {f g : S.Mor} {a a' b b' : S.Obj} {ξ ξ' ζ ζ' : ℝ}

/-- The rectangle of the lower wire of `twoBoxes` lies below the rectangle of the upper wire. -/
theorem twoBoxes_top_le (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a')
    (hg : S.dom g = ObjTerm.var b) (hg' : S.cod g = ObjTerm.var b') (h₀ : 0 < ξ) (h₁ : ξ < 2)
    (h₀' : 0 < ξ') (h₁' : ξ' < 2) :
    (nodeD 0 2 (ξ', 0) _ _ _ (nodeOK_box hg hg' h₀' h₁' 0)).top ≤
      (nodeD 0 2 (ξ, 3) _ _ _ (nodeOK_box hf hf' h₀ h₁ 3)).bottom := by
  show ([(0 : ℝ)] ++ [0]).foldr max 0 + 1 ≤ ([(3 : ℝ)] ++ [3]).foldr min 3 - 1
  norm_num

/-- The diagram `twoBoxes` is the node piece of the box `f` drawn above the node piece of the
box `g`. -/
theorem twoBoxes_eq (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a')
    (hg : S.dom g = ObjTerm.var b) (hg' : S.cod g = ObjTerm.var b') (h₀ : 0 < ξ) (h₁ : ξ < 2)
    (h₀' : 0 < ξ') (h₁' : ξ' < 2) :
    twoBoxes f g a a' b b' ξ ξ' =
      vcomp (nodeD 0 2 (ξ, 3) _ _ _ (nodeOK_box hf hf' h₀ h₁ 3))
        (nodeD 0 2 (ξ', 0) _ _ _ (nodeOK_box hg hg' h₀' h₁' 0)) rfl rfl
        ⟨0, _, separated_of_top_le _ _ (twoBoxes_top_le hf hf' hg hg' h₀ h₁ h₀' h₁')⟩ := by
  rw [twoBoxes, node_eq (nodeOK_box hf hf' h₀ h₁ 3), node_eq (nodeOK_box hg hg' h₀' h₁' 0)]
  exact stack_eq _ _ _ _ _

/-- The sides, edges, boxes, inputs and outputs of `twoBoxes`. -/
theorem twoBoxes_data (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a')
    (hg : S.dom g = ObjTerm.var b) (hg' : S.cod g = ObjTerm.var b') (h₀ : 0 < ξ) (h₁ : ξ < 2)
    (h₀' : 0 < ξ') (h₁' : ξ' < 2) :
    (twoBoxes f g a a' b b' ξ ξ').left = 0 ∧ (twoBoxes f g a a' b b' ξ ξ').right = 2 ∧
      (twoBoxes f g a a' b b' ξ ξ').edges =
        [((0, 3), (ξ, 3), a, 0), ((ξ, 3), (2, 3), a', 0), ((0, 0), (ξ', 0), b, 0),
          ((ξ', 0), (2, 0), b', 0)] ∧
      (twoBoxes f g a a' b b' ξ ξ').boxes = [((ξ, 3), f), ((ξ', 0), g)] ∧
      (twoBoxes f g a a' b b' ξ ξ').ins = [(3, a, 0), (0, b, 0)] ∧
      (twoBoxes f g a a' b b' ξ ξ').outs = [(3, a', 0), (0, b', 0)] := by
  have he : ∀ (c : S.Obj) (p q : ℝ × ℝ), mkEdge ((c, 0) : S.Obj × ℤ) p q = (p, q, c, 0) :=
    fun c p q => by simp [mkEdge]
  rw [twoBoxes_eq hf hf' hg hg' h₀ h₁ h₀' h₁']
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  show [mkEdge ((a, 0) : S.Obj × ℤ) (0, 3) (ξ, 3)] ++ [mkEdge (a', 0) (ξ, 3) (2, 3)] ++
    ([mkEdge ((b, 0) : S.Obj × ℤ) (0, 0) (ξ', 0)] ++ [mkEdge (b', 0) (ξ', 0) (2, 0)]) = _
  simp only [he]
  rfl

/-- The node piece of a box on a wire drawn at the height `y` depends continuously on the
abscissa of the box. -/
theorem isContFamily_node_box {P : Type*} [TopologicalSpace P]
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a') {x : P → ℝ}
    (hx : Continuous x) (h : ∀ p, 0 < x p ∧ x p < 2) (y : ℝ) :
    IsContFamily fun p =>
      (node 0 2 (x p, y) [((a, 0), y)] [((a', 0), y)] [((x p, y), f)] : Diagram S) := by
  have he : ∀ (c : S.Obj) (p q : ℝ × ℝ), mkEdge ((c, 0) : S.Obj × ℤ) p q = (p, q, c, 0) :=
    fun c p q => by simp [mkEdge]
  simp only [fun p => node_eq (nodeOK_box hf hf' (h p).1 (h p).2 y)]
  refine ⟨continuous_const, continuous_const, ?_, ?_, ?_,
    ContFam.singleton (hx.prodMk continuous_const) f, ContFam.const _, ContFam.const _⟩
  · show Continuous fun _ : P => ([y] ++ [y]).foldr min y - 1
    exact continuous_const
  · show Continuous fun _ : P => ([y] ++ [y]).foldr max y + 1
    exact continuous_const
  · show ContFam fun p => ([mkEdge ((a, 0) : S.Obj × ℤ) (0, y) (x p, y)] ++
      [mkEdge (a', 0) (x p, y) (2, y)]).map fun e => ((e.src, e.tgt), e.obj)
    simp only [he]
    show ContFam fun p => [((((0 : ℝ), y), (x p, y)), a), (((x p, y), ((2 : ℝ), y)), a')]
    exact ContFam.cons (by fun_prop) a (ContFam.singleton (by fun_prop) a')

/-- The two boxes of `twoBoxes` may be moved to any other abscissas, independently: the diagram
moves with them.  So the upper box, on the left of the lower box at the start, may be on its
right at the end. -/
theorem twoBoxes_moves (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a')
    (hg : S.dom g = ObjTerm.var b) (hg' : S.cod g = ObjTerm.var b') (h₀ : 0 < ξ) (h₁ : ξ < 2)
    (h₀' : 0 < ξ') (h₁' : ξ' < 2) (k₀ : 0 < ζ) (k₁ : ζ < 2) (k₀' : 0 < ζ') (k₁' : ζ' < 2) :
    (twoBoxes f g a a' b b' ξ ξ').Moves (twoBoxes f g a a' b b' ζ ζ') := by
  -- the abscissas of the two boxes stay between the sides at every time
  have hb : ∀ {u v : ℝ}, 0 < u → u < 2 → 0 < v → v < 2 → ∀ t : ℝ,
      0 < (1 - clamp01 t) * u + clamp01 t * v ∧ (1 - clamp01 t) * u + clamp01 t * v < 2 := by
    intro u v hu hu' hv hv' t
    have h1 := lerp_pos (clamp01_nonneg t) (clamp01_le_one t) hu hv
    have h2 := lerp_pos (clamp01_nonneg t) (clamp01_le_one t) (sub_pos.2 hu') (sub_pos.2 hv')
    exact ⟨h1, by linarith⟩
  have hU := isContFamily_node_box hf hf' (continuous_lerp ξ ζ) (hb h₀ h₁ k₀ k₁) 3
  have hL := isContFamily_node_box hg hg' (continuous_lerp ξ' ζ') (hb h₀' h₁' k₀' k₁') 0
  have hF : IsContFamily fun t : ℝ => twoBoxes f g a a' b b'
      ((1 - clamp01 t) * ξ + clamp01 t * ζ) ((1 - clamp01 t) * ξ' + clamp01 t * ζ') := by
    refine hU.stack hL (fun t => ?_) (fun t => ?_) (fun t => ?_)
    · rw [node_eq (nodeOK_box hf hf' (hb h₀ h₁ k₀ k₁ t).1 (hb h₀ h₁ k₀ k₁ t).2 3),
        node_eq (nodeOK_box hg hg' (hb h₀' h₁' k₀' k₁' t).1 (hb h₀' h₁' k₀' k₁' t).2 0)]
      rfl
    · rw [node_eq (nodeOK_box hf hf' (hb h₀ h₁ k₀ k₁ t).1 (hb h₀ h₁ k₀ k₁ t).2 3),
        node_eq (nodeOK_box hg hg' (hb h₀' h₁' k₀' k₁' t).1 (hb h₀' h₁' k₀' k₁' t).2 0)]
      rfl
    · rw [node_eq (nodeOK_box hf hf' (hb h₀ h₁ k₀ k₁ t).1 (hb h₀ h₁ k₀ k₁ t).2 3),
        node_eq (nodeOK_box hg hg' (hb h₀' h₁' k₀' k₁' t).1 (hb h₀' h₁' k₀' k₁' t).2 0)]
      exact ⟨0, _, separated_of_top_le _ _ (twoBoxes_top_le hf hf' hg hg'
        (hb h₀ h₁ k₀ k₁ t).1 (hb h₀ h₁ k₀ k₁ t).2 (hb h₀' h₁' k₀' k₁' t).1
        (hb h₀' h₁' k₀' k₁' t).2)⟩
  have hmove := hF.moves id continuous_id
  simpa using hmove

/-- Two boxes on two parallel wires do not exchange their wires: for distinct morphism variables
`f, g : a → a`, the diagram with the box `f` on the upper wire and the box `g` on the lower wire
is not planar isotopic to the diagram with `g` on the upper wire and `f` on the lower wire,
wherever the boxes are placed along the wires.  The proof compares the two diagrams in a
category of diagrams that is free over the signature. -/
theorem not_planarIsotopic_twoBoxes_swap {f g : S.Mor} {a : S.Obj} {ξ ξ' ζ ζ' : ℝ} (hfg : f ≠ g)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a) (h₀ : 0 < ξ) (h₁ : ξ < 2)
    (h₀' : 0 < ξ') (h₁' : ξ' < 2) (k₀ : 0 < ζ) (k₁ : ζ < 2) (k₀' : 0 < ζ') (k₁' : ζ' < 2) :
    ¬ (twoBoxes f g a a a a ξ ξ').PlanarIsotopic (twoBoxes g f a a a a ζ ζ') := by
  rw [twoBoxes_eq hf hf' hg hg' h₀ h₁ h₀' h₁', twoBoxes_eq hg hg' hf hf' k₀ k₁ k₀' k₁']
  exact @not_planarIsotopic_of_isTensor_swap S (inferInstanceAs (Category (Obj S.wordSig)))
    (inferInstanceAs (MonoidalCategory (Obj S.wordSig)))
    (inferInstanceAs (RigidCategory (Obj S.wordSig))) (wordInterp S)
    (isDiagramsModuloIsotopy_wordInterp S) (isFree_wordInterp S) f g a hfg hf hf' hg hg' _ _ _ _ _ _
    rfl (nodeD_box_not_isTurn _) rfl rfl rfl (nodeD_box_not_isTurn _) rfl rfl rfl
    (nodeD_box_not_isTurn _) rfl rfl rfl (nodeD_box_not_isTurn _) rfl rfl
    (vcomp_isTensor _ _ _ _ (twoBoxes_top_le hf hf' hg hg' h₀ h₁ h₀' h₁'))
    (vcomp_isTensor _ _ _ _ (twoBoxes_top_le hg hg' hf hf' k₀ k₁ k₀' k₁'))

end TwoBoxes

/-! ### The order in which the boxes are listed -/

/-- The diagram `D` with its boxes listed in another order `l`. -/
def reorderBoxes (D : Diagram S) (l : List ((ℝ × ℝ) × S.Mor)) (h : l.Perm D.boxes) :
    Diagram S where
  left := D.left
  right := D.right
  bottom := D.bottom
  top := D.top
  edges := D.edges
  boxes := l
  ins := D.ins
  outs := D.outs
  left_lt_right := D.left_lt_right
  bottom_lt_top := D.bottom_lt_top
  edges_nodup := D.edges_nodup
  boxes_nodup := (h.map Prod.fst).nodup_iff.2 D.boxes_nodup
  edge_ne := D.edge_ne
  edge_runs := D.edge_runs
  edge_mem := D.edge_mem
  box_mem := fun b hb => D.box_mem b (h.mem_iff.1 hb)
  planar := D.planar
  box_planar := fun b hb => D.box_planar b (h.mem_iff.1 hb)
  joint_tgt := fun e he h1 h2 h3 =>
    D.joint_tgt e he h1 h2 fun h' => h3 ((h.map Prod.fst).mem_iff.2 h')
  joint_src := fun e he h1 h2 h3 =>
    D.joint_src e he h1 h2 fun h' => h3 ((h.map Prod.fst).mem_iff.2 h')
  tgt_inj := fun e he e' he' h1 h3 =>
    D.tgt_inj e he e' he' h1 fun h' => h3 ((h.map Prod.fst).mem_iff.2 h')
  src_inj := fun e he e' he' h1 h3 =>
    D.src_inj e he e' he' h1 fun h' => h3 ((h.map Prod.fst).mem_iff.2 h')
  joint_mem := D.joint_mem
  ins_sorted := D.ins_sorted
  outs_sorted := D.outs_sorted
  ins_edge := D.ins_edge
  outs_edge := D.outs_edge
  edge_ins := D.edge_ins
  edge_outs := D.edge_outs
  box_side := fun b hb => D.box_side b (h.mem_iff.1 hb)
  box_dom := fun b hb => D.box_dom b (h.mem_iff.1 hb)
  box_cod := fun b hb => D.box_cod b (h.mem_iff.1 hb)

/-- A diagram and the same diagram with its boxes listed in another order show the same
picture. -/
theorem samePicture_reorderBoxes (D : Diagram S) (l : List ((ℝ × ℝ) × S.Mor))
    (h : l.Perm D.boxes) : D.SamePicture (D.reorderBoxes l h) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => h.mem_iff.symm, fun _ _ => Iff.rfl⟩

end Diagram

end Autonomous
