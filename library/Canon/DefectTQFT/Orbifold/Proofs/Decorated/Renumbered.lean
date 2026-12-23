/-
Decorated duals of renumbered disjoint unions of cylinders.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Decorated.Coherence

/-!
# Disjoint unions of cylinders, read through a correspondence at the outgoing end

A disjoint union of two cylinders whose outgoing end carries any ordered triangulation that keeps
the orders of the two parts has, once renumbered, as decorated dual the product of two cylinders
followed by the renumbering of the barycentres.

* `DefectTQFT.OrbifoldLabels.Decoration.exists_triangulates_relabelOut`: the general case.
* `DefectTQFT.OrbifoldLabels.Decoration.triangulates_braiding`: the symmetry.
* `DefectTQFT.OrbifoldLabels.Decoration.exists_triangulates_sumIso`: any triangulation of a
  disjoint union.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe u

namespace DefectTQFT

open FullEndsTriangulation

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D}
  {X Y P : BordismB.ClosedOrientedManifold m}

namespace OrbifoldLabels.Decoration

variable (Δ : A.Decoration)

/-- Two cylinders whose outgoing ends are read through a correspondence keeping the orders of the
parts triangulate that relabelling, as the product of two cylinders and a renumbering. -/
theorem exists_triangulates_relabelOut {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation P}
    (g : Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin m)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin m))) (X.sum Y).carrier P.carrier ∞)
    (hg : (X.sum Y).orientation.Preserves P.orientation g)
    {φ : P.carrier → (X.sum Y).carrier}
    (E : EndIso τ.toTriangulation (τ₁.sum τ₂).toTriangulation φ) (hφ : ∀ x, g.symm x = φ x)
    (hl : StrictMono fun a => E.e.symm (inlV a)) (hr : StrictMono fun a => E.e.symm (inrV a))
    {β : ℕ → ℕ} (hβ : InjOn β (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices)
    (hN : (Δ.obj τ).complex = (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.map β)
    (hβ₁ : ∀ v ∈ (Δ.obj τ₁).complex.vertices,
      β (2 * v) = partBarycentre (fun a => E.e.symm (inlV a)) v)
    (hβ₂ : ∀ v ∈ (Δ.obj τ₂).complex.vertices,
      β (2 * v + 1) = partBarycentre (fun a => E.e.symm (inrV a)) v) :
    ∃ c d, Δ.family.Triangulates (𝟙 X) τ₁ τ₁ c ∧ Δ.family.Triangulates (𝟙 Y) τ₂ τ₂ d ∧
      Δ.family.Triangulates (X := X ⊗ Y)
        (BordismB.Hom.mk (((BordismB.cylinder X).sum (BordismB.cylinder Y)).relabelOut g hg))
        (τ₁.sum τ₂) τ ((Δ.unionIso τ₁ τ₂).inv ≫ (c ⊗ₘ d) ≫ DefectObj.renameHom β hβ hN) := by
  obtain ⟨F₁, -⟩ := Δ.exists_cylinder τ₁
  obtain ⟨F₂, -⟩ := Δ.exists_cylinder τ₂
  obtain ⟨A₁, A₂, σ, s₀, s₁, sl, sr⟩ := F₁.exists_renumber_sum F₂ (Equiv.refl _) E.e
    strictMono_inlV strictMono_inrV hl hr
  let F : FullEndsTriangulation
      (((BordismB.cylinder X).sum (BordismB.cylinder Y)).relabelOut g hg)
      (τ₁.sum τ₂).toTriangulation τ.toTriangulation :=
    (A₁.sum A₂).transport (W' := ((BordismB.cylinder X).sum
      (BordismB.cylinder Y)).relabelOut g hg) (Diffeomorph.refl _ _ _)
      (EndIso.refl _ fun _ => rfl) E (fun _ => rfl)
      (fun x => congrArg ((BordismB.cylinder X).sum (BordismB.cylinder Y)).outEnd (hφ x).symm)
      σ s₀ s₁
  let u := F.toBordismTriangulation
  refine ⟨_, _, ⟨_, _, A₁.isFull_toBordismTriangulation, rfl, rfl⟩,
    ⟨_, _, A₂.isFull_toBordismTriangulation, rfl, rfl⟩,
    _, u, isFull_toBordismTriangulation _, rfl, ?_⟩
  have hfaces : ∀ s, s ∈ u.toTriangulation.faces ↔
      (∃ r ∈ A₁.T.faces, (r.image fun v => σ (inlV (T₂ := A₂.T) v)) = s) ∨
        ∃ r ∈ A₂.T.faces, (r.image fun v => σ (inrV (T₁ := A₁.T) v)) = s := fun s => by
    refine ⟨fun hs => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := exists_of_mem_reindex_faces (A₁.sum A₂).T σ hs
      rcases mem_sum_faces.1 hr with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨q, hq, Finset.image_image.symm⟩
      · exact Or.inr ⟨q, hq, Finset.image_image.symm⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact Eq.subst (motive := (· ∈ u.toTriangulation.faces)) Finset.image_image
          ((mem_reindex_faces (A₁.sum A₂).T σ).2 (image_inlV_mem.2 hr))
      · exact Eq.subst (motive := (· ∈ u.toTriangulation.faces)) Finset.image_image
          ((mem_reindex_faces (A₁.sum A₂).T σ).2 (image_inrV_mem.2 hr))
  refine Δ.toHom_eq_of_parts OrderedTriangulation.isSum_sum hβ hN hβ₁ hβ₂ sl sr
    (fun a b h => inlV_ne_inrV a b (σ.injective h)) hfaces
    (fun a => congrArg σ (sumCasesV_inlV (fun a => inlV (A₁.ι₀ a)) (fun a => inrV (A₂.ι₀ a)) a))
    (fun a => congrArg σ (sumCasesV_inrV (fun a => inlV (A₁.ι₀ a)) (fun a => inrV (A₂.ι₀ a)) a))
    (fun a => (congrArg (fun v => σ ((A₁.sum A₂).ι₁ v)) (E.e.apply_symm_apply _)).trans
      (congrArg σ
        (sumCasesV_inlV (fun a => inlV (A₁.ι₁ a)) (fun a => inrV (A₂.ι₁ a)) a)))
    (fun a => (congrArg (fun v => σ ((A₁.sum A₂).ι₁ v)) (E.e.apply_symm_apply _)).trans
      (congrArg σ
        (sumCasesV_inrV (fun a => inlV (A₁.ι₁ a)) (fun a => inrV (A₂.ι₁ a)) a)))
          (fun s s' hs => ?_) fun s s' hs => ?_
  · refine A₁.sign_eq_of_map F ContMDiff.inl Sum.inl_injective
      (Manifold.Orientation.preserves_inl _ _) sl (fun y y' hy => ?_) hs
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := (A₁.sum A₂).T) strictMono_inlV.injective (fun _ hs => image_inlV_mem.2 hs) y
    have hwv : ∀ v, w.1 (inlV v) = y.1 v := fun v =>
      (congrFun hw _).trans (strictMono_inlV.injective.extend_apply _ _ v)
    exact (reindex_apply (A₁.sum A₂).T σ w y' (TriangulationB.apply_eq_of_comp_eq
      (A := A₁.T) (T := F.T)
      σ.injective strictMono_inlV.injective y w y' hwv hy)).trans (sum_apply_inlV y w hwv)
  · refine A₂.sign_eq_of_map F ContMDiff.inr Sum.inr_injective
      (Manifold.Orientation.preserves_inr _ _) sr (fun y y' hy => ?_) hs
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := (A₁.sum A₂).T) strictMono_inrV.injective (fun _ hs => image_inrV_mem.2 hs) y
    have hwv : ∀ v, w.1 (inrV v) = y.1 v := fun v =>
      (congrFun hw _).trans (strictMono_inrV.injective.extend_apply _ _ v)
    exact (reindex_apply (A₁.sum A₂).T σ w y' (TriangulationB.apply_eq_of_comp_eq
      (A := A₂.T) (T := F.T)
      σ.injective strictMono_inrV.injective y w y' hwv hy)).trans (sum_apply_inrV y w hwv)

/-- Some cylinders composed with the braiding triangulate the braiding. -/
theorem triangulates_braiding (t : OrderedTriangulation X) (u : OrderedTriangulation Y) :
    ∃ c d, Δ.family.Triangulates (𝟙 X) t t c ∧ Δ.family.Triangulates (𝟙 Y) u u d ∧
      Δ.family.Triangulates (β_ X Y).hom (t.sum u) (u.sum t)
        ((Δ.unionIso t u).inv ≫ (β_ (Δ.obj t) (Δ.obj u)).hom ≫ (d ⊗ₘ c) ≫
          (Δ.unionIso u t).hom) := by
  obtain ⟨hi, e⟩ := Δ.obj_complex_of_isSum (OrderedTriangulation.isSum_sum (τ₁ := u) (τ₂ := t))
  have hsw : ∀ a : Fin t.toTriangulation.numVertices,
      (sumSwapEndIso u.toTriangulation t.toTriangulation).e.symm (inlV a) = inrV a :=
    fun a => (Equiv.symm_apply_eq _).2 (sumSwapEquiv_inrV a).symm
  have hsw' : ∀ a : Fin u.toTriangulation.numVertices,
      (sumSwapEndIso u.toTriangulation t.toTriangulation).e.symm (inrV a) = inlV a :=
    fun a => (Equiv.symm_apply_eq _).2 (sumSwapEquiv_inlV a).symm
  have hβ : InjOn (sumBarycentre (τ₁ := u) (τ₂ := t) (τ := (u.sum t : OrderedTriangulation (Y ⊗ X)))
      inlV inrV ∘ swapRename)
      (Δ.obj t ⊗ Δ.obj u).complex.vertices :=
    DefectObj.injOn_comp injective_swapRename.injOn
      (N := Δ.obj u ⊗ Δ.obj t) (DefectObj.complex_swap (Δ.obj t) (Δ.obj u)) hi
  have hN := DefectObj.complex_comp (P := Δ.obj (X := Y ⊗ X) (u.sum t)) injective_swapRename.injOn
    (N := Δ.obj u ⊗ Δ.obj t) (DefectObj.complex_swap (Δ.obj t) (Δ.obj u)) hi e
  obtain ⟨c, d, hc, hd, h⟩ := Δ.exists_triangulates_relabelOut (τ₁ := t) (τ₂ := u)
    (τ := (u.sum t : OrderedTriangulation (Y ⊗ X))) (BordismB.ClosedOrientedManifold.sumComm X Y)
    (BordismB.ClosedOrientedManifold.preserves_sumComm X Y)
      (sumSwapEndIso u.toTriangulation t.toTriangulation)
    (fun x => by rcases x with x | x <;> rfl)
    (fun a b hab => (hsw a).trans_lt ((strictMono_inrV hab).trans_eq (hsw b).symm))
    (fun a b hab => (hsw' a).trans_lt ((strictMono_inlV hab).trans_eq (hsw' b).symm)) hβ hN
    (fun v _ => by
      simp only [Function.comp_apply, swapRename_two_mul]
      exact (sumBarycentre_two_mul_add_one _ _ v).trans
        (congrArg (partBarycentre · v) (funext fun a => (hsw a).symm)))
    (fun v _ => by
      simp only [Function.comp_apply, swapRename_two_mul_add_one]
      exact (sumBarycentre_two_mul _ _ v).trans
        (congrArg (partBarycentre · v) (funext fun a => (hsw' a).symm)))
  refine ⟨c, d, hc, hd, ?_⟩
  have key : (c ⊗ₘ d) ≫ DefectObj.renameHom _ hβ hN =
      (β_ (Δ.obj t) (Δ.obj u)).hom ≫ (d ⊗ₘ c) ≫ (Δ.unionIso u t).hom :=
    (congrArg (_ ≫ ·) (DefectObj.renameHom_comp injective_swapRename.injOn
      (DefectObj.complex_swap (Δ.obj t) (Δ.obj u)) hi e).symm).trans
      (BraidedCategory.braiding_naturality_assoc _ _ _)
  rw [← mk_braiding]
  exact Eq.subst (motive := fun φ => Δ.family.Triangulates _ (t.sum u) (u.sum t) (_ ≫ φ)) key h

/-- The identity of a disjoint union has a triangulation between the union of two and any one
made of them whose decorated dual is a product of cylinders and the renumbering. -/
theorem exists_triangulates_sumIso {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    {τ : OrderedTriangulation (X ⊗ Y)}
    {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    ∃ c d, Δ.family.Triangulates (𝟙 X) τ₁ τ₁ c ∧ Δ.family.Triangulates (𝟙 Y) τ₂ τ₂ d ∧
      Δ.family.Triangulates (𝟙 (X ⊗ Y)) (τ₁.sum τ₂) τ
        ((Δ.unionIso τ₁ τ₂).inv ≫ (c ⊗ₘ d) ≫ (Δ.sumIso h).hom) := by
  obtain ⟨hi, e⟩ := Δ.obj_complex_of_isSum h
  obtain ⟨c, d, hc, hd, ht⟩ := Δ.exists_triangulates_relabelOut (τ₁ := τ₁) (τ₂ := τ₂) (τ := τ)
    (Diffeomorph.refl _ _ _) (BordismB.preserves_refl (X.sum Y)) (h.endIso.symm id fun _ => rfl)
    (fun _ => rfl) (fun a b hab => by
      show h.equiv (inlV a) < h.equiv (inlV b)
      simpa only [h.equiv_inlV] using h.strictMono_left hab)
    (fun a b hab => by
      show h.equiv (inrV a) < h.equiv (inrV b)
      simpa only [h.equiv_inrV] using h.strictMono_right hab) hi e
    (fun v _ => (sumBarycentre_two_mul _ _ v).trans
      (congrArg (partBarycentre · v) (funext fun a => (h.equiv_inlV a).symm)))
    (fun v _ => (sumBarycentre_two_mul_add_one _ _ v).trans
      (congrArg (partBarycentre · v) (funext fun a => (h.equiv_inrV a).symm)))
  refine ⟨c, d, hc, hd, Eq.subst (motive := fun f => Δ.family.Triangulates f _ _ _) ?_ ht⟩
  exact (congrArg (fun f => BordismB.Hom.relabelOut f (Diffeomorph.refl _ _ _)
    (BordismB.preserves_refl (X.sum Y))) (BordismB.Hom.id_tensor_id X Y)).trans
    (BordismB.Hom.ofDiffeo_refl (X.sum Y))

end OrbifoldLabels.Decoration

end DefectTQFT

end
