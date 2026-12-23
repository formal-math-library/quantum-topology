import Canon.Bridge.Proofs.InfinityCat.CatLimits.RelativeLifts
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EdgeLifting

/-!
# Induction on cells for infinity-categories that depend on a shape

Let `F` and `G` give a quasicategory for every simplicial set over `K`, contravariantly, so that
maps into the values are glued from their restrictions to simplices and restriction to the
boundary of a simplex is an isofibration.  A natural map from `F` to `G` that is an equivalence
on every simplex is an equivalence everywhere.

## Main definitions and results

* `InfinityCat.CatLimits.IsGluedOnSimplices`.
* `InfinityCat.CatLimits.IsGluedOnSimplices.isEquivalenceEdge_of_simplices`: invertibility of an
  edge is checked on simplices.
* `InfinityCat.CatLimits.isEquivalence_app_of_simplices`: equivalences are checked on simplices.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.CatLimits

variable {K : SSet.{u}}

/-- A contravariant functor of simplicial sets over `K` with values in simplicial sets is *glued
on simplices* if maps into its values are compatible families of maps into the values at
simplices. -/
def IsGluedOnSimplices (F : (Over K)ᵒᵖ ⥤ SSet.{v}) : Prop :=
  ∀ W : SSet.{v}, IsSheafOnSimplicesOver (F ⋙ coyoneda.obj (op W))

/-- The inclusion of the boundary of a simplex over `K`. -/
noncomputable abbrev boundaryOver {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    Over.mk (∂Δ[n].ι ≫ s) ⟶ Over.mk s :=
  Over.homMk ∂Δ[n].ι

/-- An inner fibration lifts a triangle, given lifts of the two edges at its first vertex the
first of which is invertible. -/
theorem exists_triangle_over {P Q : SSet.{v}} {p : P ⟶ Q} [InnerFibration p] [Quasicategory Q]
    (a c : P _⦋1⦌) (w : Q _⦋2⦌) (hac : P.δ 1 a = P.δ 1 c)
    (ha : IsEquivalenceEdge_o (Edge.mk' a)) (h₂ : Q.δ 2 w = p.app _ a)
    (h₁ : Q.δ 1 w = p.app _ c) :
    ∃ s : P _⦋2⦌, P.δ 2 s = a ∧ P.δ 1 s = c ∧ p.app _ s = w := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm a =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm c := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hac]
  let σ := horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm c) h
  have hσ : σ ≫ p = (Λ[2, 0] : (Δ[2] : SSet.{v}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm w := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        h₂, yonedaEquiv_symm_comp]
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        h₁, yonedaEquiv_symm_comp]
  obtain ⟨τ, hτ, hτp⟩ := hasEquivalenceHornLifts (F := p) σ _ hσ (by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' a) ?_ ha
    have h' := congrArg SSet.yonedaEquiv
      (horn₂₀.isPushout.inl_desc (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm c) h)
    rw [Equiv.apply_symm_apply] at h'
    refine h'.symm.trans ((congrArg (σ.app _) (Subtype.ext ?_)))
    exact stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  refine ⟨SSet.yonedaEquiv τ, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 0 2 (by decide), hτ,
      horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 0 1 (by decide), hτ,
      horn₂₀.isPushout.inr_desc, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hτp, Equiv.apply_symm_apply]

namespace IsGluedOnSimplices

variable {F : (Over K)ᵒᵖ ⥤ SSet.{v}} (hF : IsGluedOnSimplices F)

include hF

/-- Simplices of a value are determined by their restrictions to simplices. -/
theorem simplex_ext {C : Over K} {m : ℕ} {y y' : (F.obj (op C)) _⦋m⦌}
    (h : ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
      (F.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op).app _ y =
        (F.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op).app _ y') : y = y' :=
  SSet.yonedaEquiv.symm.injective <| (hF Δ[m]).hom_ext fun n t =>
    (yonedaEquiv_symm_comp y _).trans
      ((congrArg SSet.yonedaEquiv.symm (h n t)).trans (yonedaEquiv_symm_comp y' _).symm)

/-- An edge whose restrictions to simplices are invertible is the first edge of a triangle whose
middle edge is degenerate. -/
theorem exists_triangle [∀ C, Quasicategory (F.obj C)]
    (hb : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), InnerFibration (F.map (boundaryOver s).op))
    {L : Over K} (e : (F.obj (op L)) _⦋1⦌)
    (he : ∀ (n : ℕ) (t : Δ[n] ⟶ L.left), IsEquivalenceEdge_o
      (Edge.mk' ((F.map (Over.homMk t : Over.mk (t ≫ L.hom) ⟶ L).op).app _ e))) :
    ∃ s : (F.obj (op L)) _⦋2⦌, (F.obj (op L)).δ 2 s = e ∧
      (F.obj (op L)).δ 1 s = (F.obj (op L)).σ 0 ((F.obj (op L)).δ 1 e) := by
  let c := (F.obj (op L)).σ 0 ((F.obj (op L)).δ 1 e)
  have hmap : ∀ {C D : Over K} (g : C ⟶ D) (q : Δ[2] ⟶ F.obj (op D)) (i : Fin 3),
      (F.obj (op C)).δ i (SSet.yonedaEquiv (q ≫ F.map g.op)) =
        (F.map g.op).app _ ((F.obj (op D)).δ i (SSet.yonedaEquiv q)) := fun g q i => by
    rw [SSet.yonedaEquiv_comp, δ_naturality_apply]
  have hcomp : ∀ {C D : Over K} (g : C ⟶ D) (w : D ⟶ L) (y : (F.obj (op L)) _⦋1⦌),
      (F.map (g ≫ w).op).app _ y = (F.map g.op).app _ ((F.map w.op).app _ y) := fun g w y => by
    rw [op_comp, Functor.map_comp]
    rfl
  obtain ⟨q, hq, hq'⟩ := (hF Δ[2]).exists_of_local (L := L)
    (fun C w q => (F.obj (op C)).δ 2 (SSet.yonedaEquiv q) = (F.map w.op).app _ e ∧
      (F.obj (op C)).δ 1 (SSet.yonedaEquiv q) = (F.map w.op).app _ c)
    (fun {C D} g w q hq => ⟨(hmap g q 2).trans ((congrArg _ hq.1).trans (hcomp g w e).symm),
      (hmap g q 1).trans ((congrArg _ hq.2).trans (hcomp g w c).symm)⟩)
    (fun C w q hq => ⟨hF.simplex_ext fun n t =>
        (hmap _ q 2).symm.trans ((hq n t).1.trans (hcomp _ w e)),
      hF.simplex_ext fun n t => (hmap _ q 1).symm.trans ((hq n t).2.trans (hcomp _ w c))⟩)
    (fun n x _ s w hw b hbd => by
      have := hb n s
      obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := exists_triangle_over (p := F.map (boundaryOver s).op)
        ((F.map w.op).app _ e) ((F.map w.op).app _ c) (SSet.yonedaEquiv b) (by
          rw [← δ_naturality_apply, ← δ_naturality_apply]
          exact congrArg _ ((F.obj (op L)).δ_comp_σ_succ_apply (i := 0) _).symm)
        (by
          obtain rfl : (SSet.yonedaEquiv.symm x) ≫ L.hom = s :=
            ((congrArg (· ≫ L.hom) hw.symm).trans (Over.w w))
          rw [show w = Over.homMk (SSet.yonedaEquiv.symm x) from Over.OverMorphism.ext hw]
          exact he n _)
        (hbd.1.trans (hcomp _ w e)) (hbd.2.trans (hcomp _ w c))
      exact ⟨SSet.yonedaEquiv.symm τ, (yonedaEquiv_symm_comp τ _).trans
        ((congrArg SSet.yonedaEquiv.symm hτ).trans (SSet.yonedaEquiv.symm_apply_apply b)),
        by rw [Equiv.apply_symm_apply]; exact ⟨hτ₂, hτ₁⟩⟩)
  refine ⟨SSet.yonedaEquiv q, ?_, ?_⟩
  · rw [hq, op_id, CategoryTheory.Functor.map_id]; rfl
  · rw [hq', op_id, CategoryTheory.Functor.map_id]; rfl

/-- An edge is invertible if its restrictions to simplices are. -/
theorem isEquivalenceEdge_of_simplices [∀ C, Quasicategory (F.obj C)]
    (hb : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), InnerFibration (F.map (boundaryOver s).op))
    {L : Over K} (e : (F.obj (op L)) _⦋1⦌)
    (he : ∀ (n : ℕ) (t : Δ[n] ⟶ L.left), IsEquivalenceEdge_o
      (Edge.mk' ((F.map (Over.homMk t : Over.mk (t ≫ L.hom) ⟶ L).op).app _ e))) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  obtain ⟨s, hs₂, hs₁⟩ := hF.exists_triangle hb e he
  have hg : ∀ (n : ℕ) (t : Δ[n] ⟶ L.left), IsEquivalenceEdge_o (Edge.mk'
      ((F.map (Over.homMk t : Over.mk (t ≫ L.hom) ⟶ L).op).app _ ((F.obj (op L)).δ 0 s))) := by
    intro n t
    let f := F.map (Over.homMk t : Over.mk (t ≫ L.hom) ⟶ L).op
    rw [δ_naturality_apply]
    refine (Canon.isEquivalenceEdge_triangle_left (f.app _ s) ?_).2 ?_
    · rw [← δ_naturality_apply, hs₂]
      exact he n t
    · rw [← δ_naturality_apply, hs₁, σ_naturality_apply]
      exact isEquivalenceEdge_σ _
  obtain ⟨s', hs₂', hs₁'⟩ := hF.exists_triangle hb _ hg
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((F.obj (op L)).δ 2 s)) hs₂ ?_
  refine (Canon.isEquivalenceEdge_triangle s ?_).2 ?_
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((F.obj (op L)).δ 2 s')) hs₂' ?_
    refine (Canon.isEquivalenceEdge_triangle s' ?_).2 ?_
    · exact Canon.isEquivalenceEdge_twoOutOfSix s s' hs₂'.symm
        (hs₁ ▸ isEquivalenceEdge_σ _) (hs₁' ▸ isEquivalenceEdge_σ _)
    · rw [hs₁']
      exact isEquivalenceEdge_σ _
  · rw [hs₁]
    exact isEquivalenceEdge_σ _

end IsGluedOnSimplices

variable {F G : (Over K)ᵒᵖ ⥤ SSet.{v}} (φ : F ⟶ G) (hF : IsGluedOnSimplices F)
  (hG : IsGluedOnSimplices G) [∀ C, Quasicategory (G.obj C)]
  (hFb : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), IsIsofibration (F.map (boundaryOver s).op))
  (hGb : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), IsIsofibration (G.map (boundaryOver s).op))
  (hφ : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K), IsEquivalence (φ.app (op (Over.mk s))))

include hF hG hFb hGb hφ

/-- The step of the induction: lifts up to homotopy over an object follow from those over the
boundaries of its non-degenerate simplices. -/
theorem hasHomotopyLifts_app_of_boundaries (L : Over K)
    (hL : ∀ n : ℕ, (L.left.nonDegenerate n).Nonempty → ∀ s : (Δ[n] : SSet.{u}) ⟶ K,
      HasHomotopyLifts (φ.app (op (Over.mk (∂Δ[n].ι ≫ s))))) :
    HasHomotopyLifts (φ.app (op L)) := by
  intro A W i _ a b H hH
  let R := Subcomplex.range i
  have : IsIso (Subfunctor.toRange i) := by infer_instance
  let e : A ⟶ (R : SSet.{v}) := Subfunctor.toRange i
  have : IsIso e := ‹_›
  have hei : inv e ≫ i = R.ι := (IsIso.inv_comp_eq e).2 (Subfunctor.toRange_ι i).symm
  let H' : Δ[1] ⊗ (R : SSet.{v}) ⟶ G.obj (op L) :=
    (Δ[1] : SSet.{v}) ◁ inv e ≫ (β_ _ _).hom ≫ H.h
  have hH' : IsPointwiseInvertible H' := hH.isPointwiseInvertible.whiskerLeft _
  have hH₀ : atTime 0 _ ≫ H' = (inv e ≫ a) ≫ φ.app (op L) :=
    ((congrArg (inv e ≫ ·) H.atTime_zero :) : _).trans (Category.assoc _ _ _).symm
  have hH₁ : atTime 1 _ ≫ H' = R.ι ≫ b :=
    ((congrArg (inv e ≫ ·) H.atTime_one :) : _).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hei))
  let Ψ : (Over K)ᵒᵖ ⥤ Type v :=
    { obj := fun C => (W ⟶ F.obj C) × (Δ[1] ⊗ W ⟶ G.obj C)
      map := fun g => ↾fun q => (q.1 ≫ F.map g, q.2 ≫ G.map g) }
  have hΨ : IsSheafOnSimplicesOver Ψ := fun C x hx => by
    obtain ⟨z, hz, hz'⟩ := hF W C (fun n t => (x n t).1)
      fun m n θ t => congrArg Prod.fst (hx m n θ t)
    obtain ⟨M, hM, hM'⟩ := hG (Δ[1] ⊗ W) C (fun n t => (x n t).2)
      fun m n θ t => congrArg Prod.snd (hx m n θ t)
    exact ⟨(z, M), fun n t => Prod.ext (hz n t) (hM n t), fun q hq => Prod.ext
      (hz' _ fun n t => congrArg Prod.fst (hq n t)) (hM' _ fun n t => congrArg Prod.snd (hq n t))⟩
  obtain ⟨⟨z, M⟩, hz, hzM, hM₀, hM₁, hM⟩ := hΨ.exists_of_local (L := L)
    (fun C w q => R.ι ≫ q.1 = (inv e ≫ a) ≫ F.map w.op ∧
      (Δ[1] : SSet.{v}) ◁ R.ι ≫ q.2 = H' ≫ G.map w.op ∧
      atTime 0 W ≫ q.2 = q.1 ≫ φ.app (op C) ∧
      atTime 1 W ≫ q.2 = b ≫ G.map w.op ∧ IsPointwiseInvertible q.2)
    (by
      rintro C D g w q ⟨h₁, h₂, h₃, h₄, h₅⟩
      refine ⟨?_, ?_, ?_, ?_, isPointwiseInvertible_comp h₅ _⟩
      · rw [op_comp, F.map_comp, ← Category.assoc (inv e ≫ a), ← h₁, Category.assoc]
        rfl
      · rw [op_comp, G.map_comp, ← Category.assoc H', ← h₂, Category.assoc]
        rfl
      · change atTime 0 W ≫ q.2 ≫ G.map g.op = (q.1 ≫ F.map g.op) ≫ _
        rw [← Category.assoc, h₃, Category.assoc, Category.assoc, φ.naturality]
      · rw [op_comp, G.map_comp, ← Category.assoc b, ← h₄, Category.assoc]
        rfl)
    (by
      intro C w q hq
      refine ⟨?_, ?_, ?_, ?_, fun c => ?_⟩
      · refine (hF _).hom_ext fun n t => ?_
        refine (Category.assoc _ _ _).trans ((hq n t).1.trans ?_)
        rw [op_comp, F.map_comp, ← Category.assoc]
        rfl
      · refine (hG _).hom_ext fun n t => ?_
        refine (Category.assoc _ _ _).trans ((hq n t).2.1.trans ?_)
        rw [op_comp, G.map_comp, ← Category.assoc]
        rfl
      · refine (hG _).hom_ext fun n t => ?_
        refine (Category.assoc _ _ _).trans ((hq n t).2.2.1.trans ?_)
        change (q.1 ≫ F.map _) ≫ _ = (q.1 ≫ _) ≫ G.map _
        rw [Category.assoc, Category.assoc, φ.naturality]
      · refine (hG _).hom_ext fun n t => ?_
        refine (Category.assoc _ _ _).trans ((hq n t).2.2.2.1.trans ?_)
        rw [op_comp, G.map_comp, ← Category.assoc]
        rfl
      · exact hG.isEquivalenceEdge_of_simplices (fun n s => (hGb n s).2.2.1) _
          fun n t => (hq n t).2.2.2.2 c)
    (by
      rintro n x hx s w - ⟨z', M'⟩ ⟨h₁, h₂, h₃, h₄, h₅⟩
      have := (hFb n s).1
      have := (hGb n s).1
      obtain ⟨z, M, hM, hM₀, hM₁, hz, hzM, hzp, hMq⟩ := exists_lift_over
        (p := F.map (boundaryOver s).op) (q := G.map (boundaryOver s).op)
        (φ.naturality _).symm (hFb n s) (hGb n s)
        ((isEquivalence_iff_isCategoricalEquivalence _).1 (hφ n s)).hasHomotopyLifts
        (hL n ⟨x, hx⟩ s) R ((inv e ≫ a) ≫ F.map w.op) (b ≫ G.map w.op) (H' ≫ G.map w.op)
        (isPointwiseInvertible_comp hH' _)
        (by rw [← Category.assoc, hH₀, Category.assoc, ← φ.naturality, ← Category.assoc])
        (by rw [← Category.assoc, hH₁, Category.assoc])
        z' M' h₅ h₃ (by rw [h₄, op_comp, G.map_comp, Category.assoc])
        (h₁.trans (by rw [op_comp, F.map_comp]; exact (Category.assoc _ _ _).symm))
        (h₂.trans (by rw [op_comp, G.map_comp]; exact (Category.assoc _ _ _).symm))
      exact ⟨(z, M), Prod.ext hzp hMq, hz, hzM, hM₀, hM₁, hM⟩)
  rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at hz hzM hM₁
  refine ⟨z, Homotopy.ofCylinder ((β_ _ _).hom ≫ M) hM₀ hM₁,
    Homotopy.isInvertible_of_isPointwiseInvertible (by
      change IsPointwiseInvertible ((β_ _ _).hom ≫ (β_ _ _).hom ≫ M)
      rwa [SymmetricCategory.symmetry_assoc]), ?_, ?_⟩
  · rw [← Subfunctor.toRange_ι i]
    refine (Category.assoc _ _ _).trans ?_
    rw [hz]
    exact IsIso.hom_inv_id_assoc e a
  · change i ▷ Δ[1] ≫ (β_ _ _).hom ≫ M = H.h
    have hi : (Δ[1] : SSet.{v}) ◁ i ≫ M = (β_ _ _).hom ≫ H.h := by
      refine (congrArg (fun j : A ⟶ W => (Δ[1] : SSet.{v}) ◁ j ≫ M)
        (Subfunctor.toRange_ι i).symm).trans ?_
      change (Δ[1] : SSet.{v}) ◁ (e ≫ R.ι) ≫ M = _
      rw [MonoidalCategory.whiskerLeft_comp_assoc, hzM, ← MonoidalCategory.whiskerLeft_comp_assoc,
        IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [BraidedCategory.braiding_naturality_left_assoc, hi, SymmetricCategory.symmetry_assoc]

/-- Maps that are equivalences over every simplex lift up to homotopy over every object. -/
theorem hasHomotopyLifts_app (L : Over K) : HasHomotopyLifts (φ.app (op L)) := by
  suffices h : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ K),
      HasHomotopyLifts (φ.app (op (Over.mk (∂Δ[n].ι ≫ s)))) from
    hasHomotopyLifts_app_of_boundaries φ hF hG hFb hGb hφ L fun n _ => h n
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine fun s => hasHomotopyLifts_app_of_boundaries φ hF hG hFb hGb hφ _ fun m ⟨y, hy⟩ => ?_
    refine ih m (Nat.lt_of_not_le fun hm => ?_)
    rw [mem_nonDegenerate_iff_notMem_degenerate] at hy
    exact hy ((Set.ext_iff.1
      (degenerate_eq_univ_of_hasDimensionLT (∂Δ[n] : SSet.{u}) n m hm) y).2 trivial)

/-- A natural map that is an equivalence over every simplex is one over every object. -/
theorem isEquivalence_app_of_simplices [∀ C, Quasicategory (F.obj C)] (L : Over K) :
    IsEquivalence (φ.app (op L)) :=
  (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_of_hasHomotopyLifts (hasHomotopyLifts_app φ hF hG hFb hGb hφ L))

end InfinityCat.CatLimits
