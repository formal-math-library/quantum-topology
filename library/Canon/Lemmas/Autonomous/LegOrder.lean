/-
Which input leg of a box carries another box is an invariant of planar isotopy.
-/
import Canon.Lemmas.Autonomous.BoxOrder

/-!
# A box on a leg of another box

Let `f : a → a` and `m : a ⊗ a → a ⊗ a` be two morphism variables of an autonomous signature.
The box `f` can be drawn on the upper or on the lower input leg of the box `m`.  The two
diagrams have the same edges, inputs and outputs and the same morphism variables on their boxes,
but they are not planar isotopic: a free autonomous category has a monoidal functor to the
finite-dimensional rational vector spaces that sends `f` to a projection `P` of the plane and
`m` to an isomorphism, and `P ⊗ 1` is not `1 ⊗ P`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Autonomous

open WordCat

universe u u₁ v₁

noncomputable section

/-- The projection of the plane on the first factor of a tensor square is not the projection on
the second factor. -/
theorem ratPlaneProj_tensor_id_ne :
    ratPlaneProj ⊗ₘ 𝟙 ratPlane ≠ 𝟙 ratPlane ⊗ₘ ratPlaneProj := by
  intro h
  have h2 := congrArg (fun m : ratPlane ⊗ ratPlane ⟶ ratPlane ⊗ ratPlane =>
    m.hom.hom (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ))) h
  have h3 : (ratPlaneProj ⊗ₘ 𝟙 ratPlane).hom.hom (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) =
      (0 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) := by
    show ((LinearMap.inl ℚ ℚ ℚ) ((LinearMap.fst ℚ ℚ ℚ) ((0, 1) : ℚ × ℚ))) ⊗ₜ[ℚ]
      ((1, 0) : ℚ × ℚ) = _
    have h0 : (LinearMap.inl ℚ ℚ ℚ) ((LinearMap.fst ℚ ℚ ℚ) ((0, 1) : ℚ × ℚ)) = 0 := by simp
    rw [h0, TensorProduct.zero_tmul]
  have h4 : (𝟙 ratPlane ⊗ₘ ratPlaneProj).hom.hom (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) =
      ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) := by
    show ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ]
      ((LinearMap.inl ℚ ℚ ℚ) ((LinearMap.fst ℚ ℚ ℚ) ((1, 0) : ℚ × ℚ))) = _
    simp
  have h5 : (0 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) :=
    h3.symm.trans (h2.trans h4)
  have h6 := congrArg (fun z => TensorProduct.lid ℚ ℚ
    (TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) z)) h5
  simp at h6

end

section

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C]

/-- The interpretation of a morphism variable `m : a ⊗ a → a ⊗ a`, as an endomorphism of the
tensor square of the object that interprets the variable `a`. -/
def Interpretation.endoSq (i : Interpretation S C) (m : S.Mor) (a : S.Obj)
    (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)) :
    (ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)).eval i.obj ⟶
      (ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)).eval i.obj :=
  eqToHom (by rw [hm]) ≫ i.hom m ≫ eqToHom (by rw [hm'])

end

section

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] {D : Type 1} [Category.{0} D] [MonoidalCategory D] [RigidCategory D]

/-- A monoidal functor that carries the interpretation `i` to the interpretation `j` carries
the endomorphism interpreting a morphism variable `m : a ⊗ a → a ⊗ a` under `i` to the one
under `j`, up to the comparison isomorphism of the term `a ⊗ a`. -/
theorem map_endoSq_of_isComparison {i : Interpretation S C} {F : C ⥤ D} [F.Monoidal]
    {j : Interpretation S D}
    {φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj} (h : i.IsComparison F j φ)
    (m : S.Mor) (a : S.Obj) (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)) :
    F.map (i.endoSq m a hm hm') ≫ (φ (ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))).hom =
      (φ (ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))).hom ≫ j.endoSq m a hm hm' := by
  have h1 := h.2.2.2.2 m
  rw [comparison_cast φ hm, comparison_cast φ hm'] at h1
  have h2 := congrArg (fun k => F.map (eqToHom (by rw [hm])) ≫ k ≫
    (eqToHom (by rw [hm']) : (S.cod m).eval j.obj ⟶
      (ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)).eval j.obj)) h1
  simp only [Interpretation.endoSq, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at h2 ⊢
  exact h2

end

section

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C]

/-- A free autonomous category has a monoidal functor to the finite-dimensional rational vector
spaces that sends the interpretation of a morphism variable `f : a → a` to the projection of the
plane, up to an isomorphism of the image of the variable `a` with the plane, and the
interpretation of another morphism variable `m : a ⊗ a → a ⊗ a` to an identity, up to an
isomorphism of the image of `a ⊗ a`. -/
theorem Interpretation.exists_functor_endoSq_of_isFree (i : Interpretation S C)
    (hfree : IsFree.{u, u₁, v₁, 1, 0} i) {f m : S.Mor} {a : S.Obj} (hfm : f ≠ m)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)) :
    ∃ (F : C ⥤ FGModuleCat.{0} ℚ) (_ : F.Monoidal)
      (φ : F.obj ((ObjTerm.var a).eval i.obj) ≅ ratPlane)
      (ψ : F.obj ((ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)).eval i.obj) ≅
        ratPlane ⊗ ratPlane),
      F.map (i.endo f a hf hf') ≫ φ.hom = φ.hom ≫ ratPlaneProj ∧
        F.map (i.endoSq m a hm hm') ≫ ψ.hom = ψ.hom := by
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
        else if hh : h = m then
          eqToHom (show (S.dom h).eval (fun _ => ratPlane) = (S.cod h).eval (fun _ => ratPlane) by
            rw [hh, hm, hm'])
        else 0 }
  have hjf : j.endo f a hf hf' = ratPlaneProj := by
    simp only [Interpretation.endo, j, dif_pos, eqToHom_trans_assoc, Category.assoc,
      eqToHom_trans]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hjm : j.endoSq m a hm hm' = 𝟙 _ := by
    simp only [Interpretation.endoSq, j, dif_neg hfm.symm, dif_pos, eqToHom_trans,
      eqToHom_refl]
  obtain ⟨⟨F, hF, φ, hcmp⟩, -⟩ := hfree (FGModuleCat.{0} ℚ) j
  refine ⟨F, hF, φ (ObjTerm.var a), φ (ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)), ?_, ?_⟩
  · rw [← hjf]
    exact map_endo_of_isComparison hcmp f a hf hf'
  · have h2 := map_endoSq_of_isComparison hcmp m a hm hm'
    rw [hjm] at h2
    exact h2.trans (Category.comp_id _)

/-- In a free autonomous category, composing a morphism variable `m : a ⊗ a → a ⊗ a` with a
morphism variable `f : a → a` on its first factor is not composing it with `f` on its second
factor: a monoidal functor into the finite-dimensional vector spaces sends `f` to the projection
of the plane and `m` to an isomorphism. -/
theorem Interpretation.endo_tensor_id_comp_endoSq_ne_of_isFree (i : Interpretation S C)
    (hfree : IsFree.{u, u₁, v₁, 1, 0} i) {f m : S.Mor} {a : S.Obj} (hfm : f ≠ m)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)) :
    (i.endo f a hf hf' ⊗ₘ 𝟙 ((ObjTerm.var a).eval i.obj)) ≫ i.endoSq m a hm hm' ≠
      (𝟙 ((ObjTerm.var a).eval i.obj) ⊗ₘ i.endo f a hf hf') ≫ i.endoSq m a hm hm' := by
  obtain ⟨F, _, φ, ψ, h1, h2⟩ := i.exists_functor_endoSq_of_isFree hfree hfm hf hf' hm hm'
  intro h
  have key : ∀ (M : (ObjTerm.var a).eval i.obj ⊗ (ObjTerm.var a).eval i.obj ⟶
      (ObjTerm.var a).eval i.obj ⊗ (ObjTerm.var a).eval i.obj)
      (ψ' : F.obj ((ObjTerm.var a).eval i.obj ⊗ (ObjTerm.var a).eval i.obj) ≅
        ratPlane ⊗ ratPlane), F.map M ≫ ψ'.hom = ψ'.hom →
      (i.endo f a hf hf' ⊗ₘ 𝟙 ((ObjTerm.var a).eval i.obj)) ≫ M =
        (𝟙 ((ObjTerm.var a).eval i.obj) ⊗ₘ i.endo f a hf hf') ≫ M →
      F.map (i.endo f a hf hf' ⊗ₘ 𝟙 ((ObjTerm.var a).eval i.obj)) =
        F.map (𝟙 ((ObjTerm.var a).eval i.obj) ⊗ₘ i.endo f a hf hf') := by
    intro M ψ' hM hh
    have h4 : F.map ((i.endo f a hf hf' ⊗ₘ 𝟙 ((ObjTerm.var a).eval i.obj)) ≫ M) ≫ ψ'.hom =
        F.map ((𝟙 ((ObjTerm.var a).eval i.obj) ⊗ₘ i.endo f a hf hf') ≫ M) ≫ ψ'.hom := by
      rw [hh]
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hM] at h4
    exact (cancel_mono _).1 h4
  have h3 := key (i.endoSq m a hm hm') ψ h2 h
  have h5 : (F.map (i.endo f a hf hf') ⊗ₘ F.map (𝟙 ((ObjTerm.var a).eval i.obj))) ≫
      Functor.LaxMonoidal.μ F _ _ =
      (F.map (𝟙 ((ObjTerm.var a).eval i.obj)) ⊗ₘ F.map (i.endo f a hf hf')) ≫
        Functor.LaxMonoidal.μ F _ _ := by
    rw [Functor.LaxMonoidal.μ_natural, Functor.LaxMonoidal.μ_natural, h3]
  rw [cancel_mono, F.map_id] at h5
  have hL : (φ.hom ⊗ₘ φ.hom) ≫ (ratPlaneProj ⊗ₘ 𝟙 ratPlane) =
      (F.map (i.endo f a hf hf') ⊗ₘ 𝟙 (F.obj ((ObjTerm.var a).eval i.obj))) ≫
        (φ.hom ⊗ₘ φ.hom) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← h1, Category.comp_id,
      Category.id_comp]
  have hR : (φ.hom ⊗ₘ φ.hom) ≫ (𝟙 ratPlane ⊗ₘ ratPlaneProj) =
      (𝟙 (F.obj ((ObjTerm.var a).eval i.obj)) ⊗ₘ F.map (i.endo f a hf hf')) ≫
        (φ.hom ⊗ₘ φ.hom) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← h1, Category.comp_id,
      Category.id_comp]
  have h6 : (φ.hom ⊗ₘ φ.hom) ≫ (ratPlaneProj ⊗ₘ 𝟙 ratPlane) =
      (φ.hom ⊗ₘ φ.hom) ≫ (𝟙 ratPlane ⊗ₘ ratPlaneProj) := by
    rw [hL, hR, h5]
  rw [cancel_epi] at h6
  exact ratPlaneProj_tensor_id_ne h6

end

namespace Diagram

variable {S : Signature.{u}}

/-- Which input leg of a box carries another box is an invariant of planar isotopy.  Let
`f : a → a` and `m : a ⊗ a → a ⊗ a` be distinct morphism variables.  A diagram of the box `f`
drawn above a plain wire, followed by a diagram of the box `m`, is not planar isotopic to a
plain wire drawn above a diagram of `f`, followed by a diagram of `m`.  The proof compares the
two in a category of diagrams that is free over the signature. -/
theorem not_planarIsotopic_of_leg_swap [Category.{u} (List (S.Obj × ℤ))]
    [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
    {i : Interpretation S (List (S.Obj × ℤ))} (hdc : IsDiagramsModuloIsotopy i)
    (hfree : IsFree.{u, u, u, 1, 0} i) {f m : S.Mor} {a : S.Obj} (hfm : f ≠ m)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    {D W U M F D' W' U' M' F' : Diagram S}
    (hD : D.boxes.map Prod.snd = [f]) (hDt : ∀ p, ¬ D.IsTurn p)
    (hDd : D.dom = [(a, 0)]) (hDc : D.cod = [(a, 0)])
    (hW : W.boxes = []) (hWt : ∀ p, ¬ W.IsTurn p) (hWd : W.dom = [(a, 0)])
    (hM : M.boxes.map Prod.snd = [m]) (hMt : ∀ p, ¬ M.IsTurn p)
    (hMd : M.dom = [(a, 0), (a, 0)]) (hMc : M.cod = [(a, 0), (a, 0)])
    (hD' : D'.boxes.map Prod.snd = [f]) (hDt' : ∀ p, ¬ D'.IsTurn p)
    (hDd' : D'.dom = [(a, 0)]) (hDc' : D'.cod = [(a, 0)])
    (hW' : W'.boxes = []) (hWt' : ∀ p, ¬ W'.IsTurn p) (hWd' : W'.dom = [(a, 0)])
    (hM' : M'.boxes.map Prod.snd = [m]) (hMt' : ∀ p, ¬ M'.IsTurn p)
    (hMd' : M'.dom = [(a, 0), (a, 0)]) (hMc' : M'.cod = [(a, 0), (a, 0)])
    (hU : U.IsTensor D W) (hF : F.IsComp U M) (hU' : U'.IsTensor W' D')
    (hF' : F'.IsComp U' M') : ¬ F.PlanarIsotopic F' := by
  have a15 := hdc.eval_eq_wires
  obtain ⟨-, -, -, -, -, rep, -, -, -, a4, a5, a6, -, a8, -, a10, -, -, -, -, a16⟩ := hdc
  have hA : (ObjTerm.var a).eval i.obj = [(a, 0)] := by rw [a15]; rfl
  have hwf : (S.dom f).eval i.obj = [(a, 0)] := by rw [a15, hf]; rfl
  have hwf' : (S.cod f).eval i.obj = [(a, 0)] := by rw [a15, hf']; rfl
  have hwm : (S.dom m).eval i.obj = [(a, 0), (a, 0)] := by rw [a15, hm]; rfl
  have hwm' : (S.cod m).eval i.obj = [(a, 0), (a, 0)] := by rw [a15, hm']; rfl
  have rf : ∀ G : Diagram S, G.boxes.map Prod.snd = [f] → (∀ p, ¬ G.IsTurn p) →
      G.dom = [(a, 0)] → G.cod = [(a, 0)] → rep (i.endo f a hf hf') G := fun G h1 h2 h3 h4 =>
    rep_eqToHom @rep _ _ _ G (a16 f G h1 h2 (h3.trans hwf.symm) (h4.trans hwf'.symm))
  have rw' : ∀ G : Diagram S, G.boxes = [] → (∀ p, ¬ G.IsTurn p) → G.dom = [(a, 0)] →
      rep (𝟙 ((ObjTerm.var a).eval i.obj)) G := fun G h1 h2 h3 =>
    a10 _ G h1 h2 (h3.trans hA.symm)
  have rm : ∀ G : Diagram S, G.boxes.map Prod.snd = [m] → (∀ p, ¬ G.IsTurn p) →
      G.dom = [(a, 0), (a, 0)] → G.cod = [(a, 0), (a, 0)] → rep (i.endoSq m a hm hm') G :=
    fun G h1 h2 h3 h4 =>
      rep_eqToHom @rep _ _ _ G (a16 m G h1 h2 (h3.trans hwm.symm) (h4.trans hwm'.symm))
  intro hiso
  have h1 := a6 _ _ U M F (a8 _ _ D W U (rf D hD hDt hDd hDc) (rw' W hW hWt hWd) hU)
    (rm M hM hMt hMd hMc) hF
  have h2 := a6 _ _ U' M' F' (a8 _ _ W' D' U' (rw' W' hW' hWt' hWd') (rf D' hD' hDt' hDd' hDc')
    hU') (rm M' hM' hMt' hMd' hMc') hF'
  exact i.endo_tensor_id_comp_endoSq_ne_of_isFree hfree hfm hf hf' hm hm'
    (a5 _ _ F' ((a4 _ F F' h1).2 hiso) h2)

/-- The conditions on a node piece hold for a vertex at the point `(ξ, y)` of a plain wire
drawn at the height `y` between `x = x₀` and `x = x₁`. -/
theorem nodeOK_wire (a : S.Obj) {x₀ ξ x₁ : ℝ} (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y : ℝ) :
    NodeOK S x₀ x₁ (ξ, y) [((a, 0), y)] [((a, 0), y)] [] :=
  ⟨h₀, h₁, by simp, by simp, Or.inr (Or.inr (Or.inr ⟨rfl, (a, 0), y, y, rfl, rfl⟩))⟩

/-- A node piece of one wire that keeps its label at the node has no turning point. -/
theorem nodeD_wire_not_isTurn {x₀ x₁ : ℝ} {v : ℝ × ℝ} {w : S.Obj × ℤ} {y y' : ℝ}
    (h : NodeOK S x₀ x₁ v [(w, y)] [(w, y')] []) (p : ℝ × ℝ) :
    ¬ (nodeD x₀ x₁ v [(w, y)] [(w, y')] [] h).IsTurn p := by
  rintro ⟨-, e, he, e', he', -, -, hne⟩
  have key : ∀ e ∈ (nodeD x₀ x₁ v [(w, y)] [(w, y')] [] h).edges, e.num = w.2 := by
    intro e he
    have he' : e = mkEdge w (x₀, y) v ∨ e = mkEdge w v (x₁, y') := by
      simpa [nodeD] using he
    rcases he' with rfl | rfl <;> simp only [mkEdge] <;> split_ifs <;> rfl
  exact hne ((key e he).trans (key e' he').symm)

/-- The conditions on a node piece hold for a box `m : a ⊗ a → a ⊗ a` at the point `(ξ, y)`
with two legs on each side, which end at the heights `y₂ < y₁`. -/
theorem nodeOK_box_sq {m : S.Mor} {a : S.Obj}
    (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)) {x₀ ξ x₁ : ℝ}
    (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y : ℝ) {y₁ y₂ : ℝ} (hy : y₂ < y₁) :
    NodeOK S x₀ x₁ (ξ, y) [((a, 0), y₁), ((a, 0), y₂)] [((a, 0), y₁), ((a, 0), y₂)]
      [((ξ, y), m)] :=
  ⟨h₀, h₁, by simp [hy], by simp [hy], Or.inl ⟨m, rfl, by rw [hm]; rfl, by rw [hm']; rfl⟩⟩

/-- A box on the upper or on the lower input leg of another box.  Let `f : a → a` and
`m : a ⊗ a → a ⊗ a` be distinct morphism variables.  Two wires `(a, 0)` run from the left side
`x = 0`, at the heights `3` and `0`, through the vertices `(1, 3)` and `(1, 0)` to the box `m` at
the point `(3, 3/2)`, and two wires run from `m` to the right side `x = 4`.  The diagram with
the box `f` at the vertex `(1, 3)` of the upper leg is not planar isotopic to the diagram with
`f` at the vertex `(1, 0)` of the lower leg.  The two diagrams have the same edges, inputs and
outputs, and the same morphism variables on their boxes. -/
theorem exists_not_planarIsotopic_leg_swap {f m : S.Mor} {a : S.Obj} (hfm : f ≠ m)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)) :
    ∃ F F' : Diagram S, ¬ F.PlanarIsotopic F' ∧
      F.boxes = [((1, 3), f), ((3, 3 / 2), m)] ∧ F'.boxes = [((1, 0), f), ((3, 3 / 2), m)] ∧
      F'.edges = F.edges ∧ F'.ins = F.ins ∧ F'.outs = F.outs ∧
      F.edges = [((0, 3), (1, 3), a, 0), ((1, 3), (2, 3), a, 0), ((0, 0), (1, 0), a, 0),
        ((1, 0), (2, 0), a, 0), ((2, 3), (3, 3 / 2), a, 0), ((2, 0), (3, 3 / 2), a, 0),
        ((3, 3 / 2), (4, 3), a, 0), ((3, 3 / 2), (4, 0), a, 0)] ∧
      F.ins = [(3, a, 0), (0, a, 0)] ∧ F.outs = [(3, a, 0), (0, a, 0)] := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h3 : (2 : ℝ) < 3 := by norm_num
  have h4 : (3 : ℝ) < 4 := by norm_num
  have h5 : (0 : ℝ) < 3 := by norm_num
  have he : ∀ p q : ℝ × ℝ, mkEdge ((a, 0) : S.Obj × ℤ) p q = (p, q, a, 0) := fun p q => by
    simp [mkEdge]
  have ht : (nodeD 0 2 (1, 0) _ _ _ (nodeOK_wire (S := S) a h1 h2 0)).top ≤
      (nodeD 0 2 (1, 3) _ _ _ (nodeOK_box hf hf' h1 h2 3)).bottom := by
    show ([(0 : ℝ)] ++ [0]).foldr max 0 + 1 ≤ ([(3 : ℝ)] ++ [3]).foldr min 3 - 1
    norm_num
  have ht' : (nodeD 0 2 (1, 0) _ _ _ (nodeOK_box hf hf' h1 h2 0)).top ≤
      (nodeD 0 2 (1, 3) _ _ _ (nodeOK_wire (S := S) a h1 h2 3)).bottom := by
    show ([(0 : ℝ)] ++ [0]).foldr max 0 + 1 ≤ ([(3 : ℝ)] ++ [3]).foldr min 3 - 1
    norm_num
  refine ⟨hcomp (vcomp (nodeD 0 2 (1, 3) _ _ _ (nodeOK_box hf hf' h1 h2 3))
        (nodeD 0 2 (1, 0) _ _ _ (nodeOK_wire a h1 h2 0)) rfl rfl
        ⟨0, _, separated_of_top_le _ _ ht⟩)
      (nodeD 2 4 (3, 3 / 2) _ _ _ (nodeOK_box_sq hm hm' h3 h4 (3 / 2) h5)) rfl rfl,
    hcomp (vcomp (nodeD 0 2 (1, 3) _ _ _ (nodeOK_wire a h1 h2 3))
        (nodeD 0 2 (1, 0) _ _ _ (nodeOK_box hf hf' h1 h2 0)) rfl rfl
        ⟨0, _, separated_of_top_le _ _ ht'⟩)
      (nodeD 2 4 (3, 3 / 2) _ _ _ (nodeOK_box_sq hm hm' h3 h4 (3 / 2) h5)) rfl rfl,
    ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · exact @not_planarIsotopic_of_leg_swap S (inferInstanceAs (Category (Obj S.wordSig)))
      (inferInstanceAs (MonoidalCategory (Obj S.wordSig)))
      (inferInstanceAs (RigidCategory (Obj S.wordSig))) (wordInterp S)
      (isDiagramsModuloIsotopy_wordInterp S) (isFree_wordInterp S) f m a hfm hf hf' hm hm'
      _ _ _ _ _ _ _ _ _ _
      rfl (nodeD_box_not_isTurn _) rfl rfl rfl (nodeD_wire_not_isTurn _) rfl
      rfl (nodeD_box_not_isTurn _) rfl rfl
      rfl (nodeD_box_not_isTurn _) rfl rfl rfl (nodeD_wire_not_isTurn _) rfl
      rfl (nodeD_box_not_isTurn _) rfl rfl
      (vcomp_isTensor _ _ _ _ ht) (hcomp_isComp _ _ _ _) (vcomp_isTensor _ _ _ _ ht')
      (hcomp_isComp _ _ _ _)
  · show [mkEdge ((a, 0) : S.Obj × ℤ) (0, 3) (1, 3)] ++ [mkEdge (a, 0) (1, 3) (2, 3)] ++
      ([mkEdge ((a, 0) : S.Obj × ℤ) (0, 0) (1, 0)] ++ [mkEdge (a, 0) (1, 0) (2, 0)]) ++
      ([mkEdge ((a, 0) : S.Obj × ℤ) (2, 3) (3, 3 / 2), mkEdge (a, 0) (2, 0) (3, 3 / 2)] ++
        [mkEdge ((a, 0) : S.Obj × ℤ) (3, 3 / 2) (4, 3), mkEdge (a, 0) (3, 3 / 2) (4, 0)]) = _
    simp only [he]
    rfl

end Diagram

end Autonomous
