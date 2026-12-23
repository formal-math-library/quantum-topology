/-
Deformations of spaces of arrows along a contraction.
-/
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowsPart

/-!
# Deformations of spaces of arrows along a contraction

A contraction of a simplicial set onto a vertex that reads only the faces before a time, and is
constant after it, moves every arrow to the arrow from its source to the contraction of that
source.  So a part of the arrows given by a part of the sources and a class of images contracts
onto the sources, and evaluation at the targets is cofinal on it when the part of the sources is
weakly contractible.

## Main definitions and results

* `SSet.IsCollapse`: a contraction that reads only the faces before a time.
* `SSet.IsCollapse.isCofinal_arrowsPart`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

/-- An end of the interval. -/
abbrev intervalVertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

variable {L X : SSet.{u}}

/-- A map on a cylinder takes vertices into a set when its two ends do. -/
theorem app_mem_of_ends {J Z : SSet.{u}} (F : J ⊗ Δ[1] ⟶ Z) (S : Set (Z _⦋0⦌))
    (h₀ : ∀ x, (ι₀ ≫ F).app _ x ∈ S) (h₁ : ∀ x, (ι₁ ≫ F).app _ x ∈ S)
    (w : (J ⊗ Δ[1]).obj (op ⦋0⦌)) : F.app _ w ∈ S := by
  obtain ⟨j, hj⟩ : ∃ j, intervalVertex.{u} j = w.2 :=
    stdSimplex.obj₀Equiv.symm.surjective w.2
  fin_cases j
  · rw [show w = (ι₀ : J ⟶ J ⊗ Δ[1]).app _ w.1 from
      Prod.ext rfl (hj.symm.trans (stdSimplex.ext _ _ fun _ ↦ rfl))]
    exact h₀ w.1
  · rw [show w = (ι₁ : J ⟶ J ⊗ Δ[1]).app _ w.1 from
      Prod.ext rfl (hj.symm.trans (stdSimplex.ext _ _ fun _ ↦ rfl))]
    exact h₁ w.1

/-- A section fixed by a homotopy from the identity to its retraction has a right anodyne image. -/
theorem rightAnodyne_range_of_section {J H : SSet.{u}} (s : H ⟶ J) (q : J ⟶ H)
    (G : J ⊗ Δ[1] ⟶ J) (h₀ : ι₀ ≫ G = 𝟙 J) (h₁ : ι₁ ≫ G = q ≫ s)
    (hs : s ▷ Δ[1] ≫ G = fst _ _ ≫ s) : rightAnodyne (Subcomplex.range s).ι := by
  refine rightAnodyne_of_deformation _ G h₀ ?_
  rintro m x hz
  obtain ⟨-, he⟩ | ⟨⟨h, hh⟩, -⟩ := hz
  · refine ⟨q.app m x.1, ?_⟩
    have e₁ : x = (ι₁ : J ⟶ J ⊗ Δ[1]).app m x.1 :=
      Prod.ext rfl <| stdSimplex.ext _ _ fun i ↦ by
        by_contra hne
        refine he (Set.eq_univ_of_forall fun j ↦ ?_)
        fin_cases j
        · exact Or.inl ⟨i, ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hne).trans rfl⟩
        · exact Or.inr rfl
    rw [e₁]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x.1).symm
  · refine ⟨h, ?_⟩
    rw [show x = (s ▷ Δ[1]).app m ((h, x.2) : (H ⊗ Δ[1]).obj m) from Prod.ext hh.symm rfl]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs m)
      ((h, x.2) : (H ⊗ Δ[1]).obj m)).symm

/-- A contraction onto a vertex reads only the faces on the vertices it has not moved, and moves
nothing twice. -/
structure IsCollapse (D : L ⊗ Δ[1] ⟶ L) (a : L _⦋0⦌) : Prop where
  ι₀_comp : ι₀ ≫ D = 𝟙 L
  ι₁_comp : ι₁ ≫ D = SSet.const a
  const_comp : (SSet.const a : L ⟶ L) ▷ Δ[1] ≫ D = SSet.const a
  congr_faces : ∀ {m : SimplexCategoryᵒᵖ} (σ σ' : L.obj m) (p : (Δ[1] : SSet.{u}).obj m),
    (∀ {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m'),
      (∀ i, stdSimplex.asOrderHom p (g.unop.toOrderHom i) = 0) → L.map g σ = L.map g σ') →
      D.app m (σ, p) = D.app m (σ', p)
  idem : ∀ {m : SimplexCategoryᵒᵖ} (σ : L.obj m) (p r : (Δ[1] : SSet.{u}).obj m),
    (∀ i, stdSimplex.asOrderHom p i = 0 → stdSimplex.asOrderHom r i = 0) →
      D.app m (D.app m (σ, p), r) = D.app m (σ, p)

namespace IsCollapse

variable {D : L ⊗ Δ[1] ⟶ L} {a : L _⦋0⦌} (hD : IsCollapse D a) (H : L.Subcomplex)

/-- The arrow from a simplex to its contraction. -/
def path (D : L ⊗ Δ[1] ⟶ L) : (H : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj L :=
  curry (lift (snd _ _ ≫ H.ι) (fst _ _) ≫ D)

include hD in
theorem path_evalVertex_zero : path H D ≫ Canon.evalVertex (intervalVertex 0) L = H.ι := by
  rw [path, Canon.comp_evalVertex, uncurry_curry, CartesianMonoidalCategory.comp_lift_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have e : lift H.ι (SSet.const (intervalVertex 0)) = H.ι ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [CartesianMonoidalCategory.lift_snd, Category.assoc, ι₀_snd, comp_const]
  rw [e, Category.assoc, hD.ι₀_comp, Category.comp_id]

include hD in
theorem path_evalVertex_one :
    path H D ≫ Canon.evalVertex (intervalVertex 1) L = SSet.const a := by
  rw [path, Canon.comp_evalVertex, uncurry_curry, CartesianMonoidalCategory.comp_lift_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  have e : lift H.ι (SSet.const (intervalVertex 1)) = H.ι ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [CartesianMonoidalCategory.lift_snd, Category.assoc, ι₁_snd, comp_const]
  rw [e, Category.assoc, hD.ι₁_comp, comp_const]

variable {H} (π : L ⟶ X) (B : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex)

/-- The values of an arrow of the part. -/
abbrev value : (Δ[1] : SSet.{u}) ⊗ (arrowsPart π (intervalVertex 0) H B : SSet.{u}) ⟶ L :=
  uncurry (arrowsPart π (intervalVertex 0) H B).ι

/-- An arrow moved along the contraction from a time on. -/
def deformation (D : L ⊗ Δ[1] ⟶ L) :
    (arrowsPart π (intervalVertex 0) H B : SSet.{u}) ⊗ Δ[1] ⟶
      (ihom (Δ[1] : SSet.{u})).obj L :=
  curry (lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ value (H := H) π B)
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Canon.intervalMin) ≫ D)

include hD in
theorem deformation_evalVertex_zero :
    deformation (H := H) π B D ≫ Canon.evalVertex (intervalVertex 0) L =
      fst _ _ ≫ (arrowsPart π (intervalVertex 0) H B).ι ≫
        Canon.evalVertex (intervalVertex 0) L := by
  rw [deformation, Canon.comp_evalVertex, Canon.comp_evalVertex, uncurry_curry]
  let c : (arrowsPart π (intervalVertex 0) H B : SSet.{u}) ⊗ Δ[1] ⟶ L :=
    fst _ _ ≫ lift (SSet.const (intervalVertex 0)) (𝟙 _) ≫ value (H := H) π B
  have e : lift (SSet.const (intervalVertex 0)) (𝟙 _) ≫
      lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ value (H := H) π B)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Canon.intervalMin) = c ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [c, CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.assoc,
        CartesianMonoidalCategory.lift_fst, ι₀_fst, Category.comp_id, Category.id_comp,
        CartesianMonoidalCategory.comp_lift_assoc, comp_const]
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      exact stdSimplex.ext _ _ fun i ↦ min_eq_left (Fin.zero_le _)
  rw [reassoc_of% e, hD.ι₀_comp, Category.comp_id]

include hD in
theorem ι₀_deformation :
    ι₀ ≫ deformation (H := H) π B D = (arrowsPart π (intervalVertex 0) H B).ι := by
  rw [deformation, ← curry_natural_left, curry_eq_iff]
  have e : (Δ[1] : SSet.{u}) ◁ ι₀ ≫
      lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ value (H := H) π B)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Canon.intervalMin) =
      value (H := H) π B ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, ι₀_fst, Category.comp_id,
        ← whiskerLeft_comp_assoc, whiskerLeft_id, Category.id_comp]
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      exact stdSimplex.ext _ _ fun i ↦ min_eq_right (Fin.zero_le _)
  rw [reassoc_of% e, hD.ι₀_comp, Category.comp_id]

include hD in
theorem ι₁_deformation :
    ι₁ ≫ deformation (H := H) π B D =
      arrowsPartEval π (intervalVertex 0) H B ≫ path H D := by
  rw [deformation, path, ← curry_natural_left, ← curry_natural_left]
  refine congrArg curry ?_
  have e : (Δ[1] : SSet.{u}) ◁ ι₁ ≫
      lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ value (H := H) π B)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Canon.intervalMin) =
      lift (value (H := H) π B) (fst _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        ← whiskerLeft_comp_assoc, ι₁_fst, whiskerLeft_id, Category.id_comp]
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      exact stdSimplex.ext _ _ fun i ↦ min_eq_left (Fin.le_last _)
  have e' : (Δ[1] : SSet.{u}) ◁ arrowsPartEval π (intervalVertex 0) H B ≫
      lift (snd _ _ ≫ H.ι) (fst _ _) =
      lift (snd _ _ ≫ lift (SSet.const (intervalVertex 0)) (𝟙 _) ≫ value (H := H) π B)
        (fst _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      rw [← Canon.comp_evalVertex]
      rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst]
  rw [reassoc_of% e, reassoc_of% e']
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, x⟩ ↦ ?_
  refine hD.congr_faces _ _ p fun {m'} g hg ↦ ?_
  have hp : (Δ[1] : SSet.{u}).map g p = (Δ[1] : SSet.{u}).map g
      ((SSet.const (X := (arrowsPart π (intervalVertex 0) H B : SSet.{u}))
        (intervalVertex 0)).app m x) :=
    stdSimplex.ext _ _ fun i ↦ hg i
  refine ((NatTrans.naturality_apply (value (H := H) π B) g _).symm.trans ?_).trans
    (NatTrans.naturality_apply (value (H := H) π B) g _)
  exact congrArg (fun q ↦ (value (H := H) π B).app m'
    (q, (arrowsPart π (intervalVertex 0) H B : SSet.{u}).map g x)) hp

/-- The class of images is closed: a simplex with source over a simplex of the sources is in it
once its vertices are. -/
def IsClosedClass (H : L.Subcomplex) (π : L ⟶ X)
    (B : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex) : Prop :=
  ∀ {m : SimplexCategoryᵒᵖ} (x : ((ihom (Δ[1] : SSet.{u})).obj X).obj m) (z : (H : SSet.{u}).obj m),
    (Canon.evalVertex (intervalVertex 0) X).app m x = π.app m z.1 →
    (∀ i, ((ihom (Δ[1] : SSet.{u})).obj X).map
      (SimplexCategory.const ⦋0⦌ m.unop i).op x ∈ B.obj _) → x ∈ B.obj m

variable (hB : IsClosedClass H π B)
  (hfine : ∀ z, ((ihom _).map π).app _ ((path H D).app (op ⦋0⦌) z) ∈ B.obj _)

include hB in
/-- A family of arrows with sources in the part and vertices over the class is in the part. -/
theorem range_le_arrowsPart {Z : SSet.{u}} (P : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj L)
    (e : Z ⟶ (H : SSet.{u})) (h₀ : P ≫ Canon.evalVertex (intervalVertex 0) L = e ≫ H.ι)
    (hv : ∀ w, (P ≫ (ihom _).map π).app (op ⦋0⦌) w ∈ B.obj _) :
    Subcomplex.range P ≤ arrowsPart π (intervalVertex 0) H B := by
  rintro m - ⟨x, rfl⟩
  have hz : (Canon.evalVertex (intervalVertex 0) L).app m (P.app m x) = (e.app m x).1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) x
  refine ⟨?_, hB _ (e.app m x) ?_ fun i ↦ ?_⟩
  · show (Canon.evalVertex (intervalVertex 0) L).app m _ ∈ H.obj m
    rw [hz]
    exact (e.app m x).2
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.ihom_map_evalVertex π (intervalVertex 0)) m) _).trans ?_
    exact congrArg (π.app m) hz
  · exact Set.mem_of_eq_of_mem (NatTrans.naturality_apply (P ≫ (ihom _).map π) _ x).symm (hv _)

include hD hB hfine in
theorem range_path_le : Subcomplex.range (path H D) ≤ arrowsPart π (intervalVertex 0) H B :=
  range_le_arrowsPart π B hB (path H D) (𝟙 _)
    (by rw [hD.path_evalVertex_zero, Category.id_comp]) hfine

include hD hB hfine in
theorem range_deformation_le :
    Subcomplex.range (deformation (H := H) π B D) ≤ arrowsPart π (intervalVertex 0) H B := by
  refine range_le_arrowsPart π B hB _ (fst _ _ ≫ arrowsPartEval π (intervalVertex 0) H B)
    (by rw [hD.deformation_evalVertex_zero]; rfl) fun w ↦ ?_
  refine app_mem_of_ends _ _ ?_ ?_ w
  · rw [← Category.assoc, hD.ι₀_deformation]
    exact fun x ↦ x.2.2
  · rw [← Category.assoc, hD.ι₁_deformation, Category.assoc]
    exact fun x ↦ hfine _

/-- The arrows to the contractions, in the part. -/
abbrev pathSection : (H : SSet.{u}) ⟶ (arrowsPart π (intervalVertex 0) H B : SSet.{u}) :=
  Subcomplex.lift (path H D) (hD.range_path_le π B hB hfine)

theorem pathSection_deformation :
    hD.pathSection π B hB hfine ▷ Δ[1] ≫ deformation (H := H) π B D =
      fst _ _ ≫ path H D := by
  rw [deformation, path, ← curry_natural_left, ← curry_natural_left]
  refine congrArg curry ?_
  let c : (Δ[1] : SSet.{u}) ⊗ (H : SSet.{u}) ⟶ L := lift (snd _ _ ≫ H.ι) (fst _ _) ≫ D
  have hc : (Δ[1] : SSet.{u}) ◁ hD.pathSection π B hB hfine ≫ value (H := H) π B = c := by
    rw [← uncurry_natural_left, Subcomplex.lift_ι, path, uncurry_curry]
  have e : (Δ[1] : SSet.{u}) ◁ hD.pathSection π B hB hfine ▷ Δ[1] ≫
      lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ value (H := H) π B)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Canon.intervalMin) =
      lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ c)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Canon.intervalMin) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, ← hc,
        ← whiskerLeft_comp_assoc, CartesianMonoidalCategory.whiskerRight_fst]
    · exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [reassoc_of% e]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, h, r⟩ ↦ ?_
  refine hD.idem h.1 p _ fun i hi ↦ ?_
  show stdSimplex.asOrderHom p i ⊓ stdSimplex.asOrderHom r i = 0
  rw [hi]
  exact min_eq_left (Fin.zero_le _)

include hD in
/-- The vertex of a contraction is cofinal. -/
theorem isCofinal_vertex : IsCofinal (SSet.const a : (Δ[0] : SSet.{u}) ⟶ L) := by
  let c : (Δ[0] : SSet.{u}) ⟶ L := SSet.const a
  have hc : c ≫ (SSet.const a : L ⟶ L) = c := comp_const _ _
  have : Mono c := stdSimplex.isTerminalObj₀.mono_from _
  have hr : rightAnodyne (Subcomplex.range c).ι := by
    refine rightAnodyne_range_of_section c (toPt_o L) D hD.ι₀_comp ?_ ?_
    · rw [hD.ι₁_comp]
      exact (comp_const _ _).symm
    · nth_rw 1 [← hc]
      rw [comp_whiskerRight, Category.assoc, hD.const_comp, comp_const, comp_const]
  refine isCofinal_of_rightAnodyne ?_
  show rightAnodyne c
  rw [← Subfunctor.toRange_ι c]
  exact (rightAnodyne.cancel_left_of_respectsIso _ _).2 hr

include hD hB hfine in
/-- On the part of the arrows with source in a weakly contractible part, evaluation at the
targets is cofinal. -/
theorem isCofinal_arrowsPart (hH : Canon.IsWeakEquivalence (toPt_o (H : SSet.{u}))) :
    IsCofinal ((arrowsPart π (intervalVertex 0) H B).ι ≫
      Canon.evalVertex (intervalVertex 1) L) := by
  let J := arrowsPart π (intervalVertex 0) H B
  let s := hD.pathSection π B hB hfine
  let D' : (J : SSet.{u}) ⊗ Δ[1] ⟶ (J : SSet.{u}) :=
    Subcomplex.lift (deformation (H := H) π B D) (hD.range_deformation_le π B hB hfine)
  have hs : s ≫ arrowsPartEval π (intervalVertex 0) H B = 𝟙 _ := by
    rw [← cancel_mono H.ι, Category.id_comp]
    exact hD.path_evalVertex_zero H
  have : Mono s := (SplitMono.mk _ hs).mono
  have hr : rightAnodyne (Subcomplex.range s).ι := by
    refine rightAnodyne_range_of_section s (arrowsPartEval π (intervalVertex 0) H B) D' ?_ ?_ ?_
    · rw [← cancel_mono J.ι, Category.assoc, Category.id_comp, Subcomplex.lift_ι]
      exact hD.ι₀_deformation (H := H) π B
    · rw [← cancel_mono J.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι]
      exact hD.ι₁_deformation (H := H) π B
    · rw [← cancel_mono J.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι]
      exact hD.pathSection_deformation π B hB hfine
  have hsc : rightAnodyne s := by
    rw [← Subfunctor.toRange_ι s]
    exact (rightAnodyne.cancel_left_of_respectsIso _ _).2 hr
  refine (isCofinal_of_rightAnodyne hsc).of_comp ?_
  rw [show s ≫ J.ι ≫ Canon.evalVertex (intervalVertex 1) L =
      toPt_o (H : SSet.{u}) ≫ SSet.const a from
    (hD.path_evalVertex_one H).trans (comp_const _ _).symm]
  exact (isCofinal_toPt_of_isWeakEquivalence hH).comp hD.isCofinal_vertex

end IsCollapse

end SSet
