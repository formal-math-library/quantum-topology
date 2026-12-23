/-
A loop of loops whose cell is that of the unit.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DoubleLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Target
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.VectUnitLoops
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.HigherCat.ClosedCellsResolution
import Canon.Lemmas.HigherCat.LoopComparisonCell
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.LoopingContraction

/-!
# Loops of loops with the cell of the unit

In a fold Segal space a level with first index zero does not depend on the later indices.  When
the loops of arrows at the identity of an object are connected, a loop of loops there lies in
the component of the identity as soon as its cell lies in that of the cell of the identity.  In
a presentation of the 3-category of finite tensor categories this applies at the unit, so a
closed cell of dimension two of the resolution with the cell of the unit is the unit.

## Main results

* `FusionFieldTheory.Normalisation.π₀_mk_eq_of_π₀_mk_fst`: **the fibre over a connected loop
  space.**
* `FusionFieldTheory.Normalisation.π₀_mk_loop_eq_of_cell`: **loops of loops.**
* `FusionFieldTheory.Normalisation.π₀_mk_closedCell_eq_of_toCell`: **closed cells.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Converse

noncomputable section

universe u

namespace FusionFieldTheory.Normalisation

section Fibre

variable {K K' Z Z' : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex Z]

omit [SSet.KanComplex K] in
/-- Paths into a point with connected loops are all joined. -/
theorem subsingleton_paths {b : Z _⦋0⦌} (h : LoopsConnected Z b) (a : Z _⦋0⦌) :
    Subsingleton (SSet.π₀ (hoPullback (SSet.const a : Δ[0] ⟶ Z) (SSet.const b : Δ[0] ⟶ Z))) := by
  constructor
  intro c d
  obtain ⟨p, -⟩ := SSet.π₀.mk_surjective c
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_pathSpace Z
  let P := SSet.yonedaEquiv.symm p
  let γ : Δ[0] ⟶ pathSpace Z := P ≫ hoPullback.path _ _
  have h₀ : γ ≫ pathSpace.ev Z 0 = SSet.const a := by
    rw [Category.assoc, ← hoPullback.condition₀, ← Category.assoc, SSet.comp_const]
  have h₁ : γ ≫ pathSpace.ev Z 1 = SSet.const b := by
    rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc, SSet.comp_const]
  obtain ⟨e, he₀, he₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge b b).2 (nonempty_edge_of_π₀_mk_eq _ rfl)
  let F₁ : hoPullback γ e ⟶ hoPullback (SSet.const b : Δ[0] ⟶ Z) (SSet.const b : Δ[0] ⟶ Z) :=
    hoPullback.map (𝟙 _) (𝟙 _) (pathSpace.ev Z 1) (by rw [h₁, Category.id_comp])
      (by rw [he₁, Category.id_comp])
  let F₀ : hoPullback γ e ⟶ hoPullback (SSet.const a : Δ[0] ⟶ Z) (SSet.const b : Δ[0] ⟶ Z) :=
    hoPullback.map (𝟙 _) (𝟙 _) (pathSpace.ev Z 0) (by rw [h₀, Category.id_comp])
      (by rw [he₀, Category.id_comp])
  have w₁ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z 1) _ _ :
      HigherCat.IsWeakEquivalence F₁)
  have w₀ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z 0) _ _ :
      HigherCat.IsWeakEquivalence F₀)
  obtain ⟨c', rfl⟩ := w₀.bijective_mapπ₀.2 c
  obtain ⟨d', rfl⟩ := w₀.bijective_mapπ₀.2 d
  exact congrArg _ (w₁.bijective_mapπ₀.1 (h.elim _ _))

/-- **The fibre over a connected loop space.** Points of a homotopy fibre over a point with
connected loops lie in one component when their images in the source do. -/
theorem π₀_mk_eq_of_π₀_mk_fst {f : K ⟶ Z} {g : Δ[0] ⟶ Z}
    (h : LoopsConnected Z (SSet.yonedaEquiv g)) (p q : (hoPullback f g) _⦋0⦌)
    (hpq : SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) q)) :
    SSet.π₀.mk p = SSet.π₀.mk q := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨b, rfl⟩ : ∃ b, g = SSet.const b :=
    ⟨SSet.yonedaEquiv g, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  rw [SSet.yonedaEquiv_const] at h
  let Q := SSet.yonedaEquiv.symm q
  obtain ⟨P, hP, -, hPp⟩ := exists_point_of_π₀_eq (SSet.yonedaEquiv.symm p)
    ((hoPullback.fst f (SSet.const b : Δ[0] ⟶ Z)).app (op ⦋0⦌) q)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hpq)
    (congrArg SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  rw [Equiv.apply_symm_apply] at hPp
  have hQ : Q ≫ hoPullback.fst f _ =
      SSet.const ((hoPullback.fst f (SSet.const b : Δ[0] ⟶ Z)).app (op ⦋0⦌) q) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  let x := (hoPullback.fst f (SSet.const b : Δ[0] ⟶ Z)).app (op ⦋0⦌) q
  let j : hoPullback (SSet.const (f.app (op ⦋0⦌) x) : Δ[0] ⟶ Z) (SSet.const b : Δ[0] ⟶ Z) ⟶
      hoPullback f (SSet.const b : Δ[0] ⟶ Z) :=
    hoPullback.map (SSet.const x) (𝟙 _) (𝟙 Z) (by rw [Category.comp_id, SSet.const_comp])
      (by rw [Category.comp_id, Category.id_comp])
  have key : ∀ R : Δ[0] ⟶ hoPullback f (SSet.const b : Δ[0] ⟶ Z),
      R ≫ hoPullback.fst f _ = SSet.const x → ∃ S, S ≫ j = R := fun R hR => by
    refine ⟨hoPullback.mk (𝟙 _) (R ≫ hoPullback.snd _ _) (R ≫ hoPullback.path _ _) ?_ ?_, ?_⟩
    · rw [Category.id_comp, Category.assoc, ← hoPullback.condition₀, ← Category.assoc, hR,
        SSet.const_comp]
    · rw [Category.assoc, Category.assoc, hoPullback.condition₁]
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, Category.id_comp, hR]
      · rw [Category.assoc, hoPullback.map_snd, Category.comp_id, hoPullback.mk_snd]
      · rw [Category.assoc, hoPullback.map_path, CategoryTheory.Functor.map_id, Category.comp_id,
          hoPullback.mk_path]
  obtain ⟨S, hS⟩ := key P hP
  obtain ⟨S', hS'⟩ := key Q hQ
  rw [← hPp, ← SSet.yonedaEquiv.apply_symm_apply q]
  change SSet.π₀.mk (SSet.yonedaEquiv P) = SSet.π₀.mk (SSet.yonedaEquiv Q)
  rw [← hS, ← hS', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk,
    ← SSet.mapπ₀_mk]
  exact congrArg _ ((subsingleton_paths h _).elim _ _)

/-- Along an equivalence of the bases, a point of a homotopy fibre over the image of a point is
the image of one, up to a path. -/
theorem exists_π₀_mk_map_eq [SSet.KanComplex K'] [SSet.KanComplex Z'] {f : K ⟶ Z} {g : Δ[0] ⟶ Z}
    {f' : K' ⟶ Z'} {g' : Δ[0] ⟶ Z'} (α : K ⟶ K') (γ : Z ⟶ Z') (hγ : HigherCat.IsWeakEquivalence γ)
    (hf : f ≫ γ = α ≫ f')
    (hb : g ≫ γ = 𝟙 Δ[0] ≫ g') (a : K _⦋0⦌)
    (p' : (hoPullback f' g') _⦋0⦌)
    (hp : SSet.π₀.mk ((hoPullback.fst f' g').app (op ⦋0⦌) p') =
      SSet.π₀.mk (α.app (op ⦋0⦌) a)) :
    ∃ p, SSet.π₀.mk ((hoPullback.map α (𝟙 Δ[0]) γ hf hb).app (op ⦋0⦌) p) = SSet.π₀.mk p' := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨P, hP, -, hPp⟩ := exists_point_of_π₀_eq (SSet.yonedaEquiv.symm p') (α.app (op ⦋0⦌) a)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hp)
    (congrArg SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  rw [Equiv.apply_symm_apply] at hPp
  let Ψ : hoPullback f g ⟶
      hoPullback (f ≫ γ) g' :=
    hoPullback.map (𝟙 K) (𝟙 _) γ (Category.id_comp _).symm hb
  let Θ : hoPullback (f ≫ γ) g' ⟶
      hoPullback f' g' :=
    hoPullback.map α (𝟙 _) (𝟙 Z') (by rw [Category.comp_id, hf])
      (by rw [Category.comp_id, Category.id_comp])
  have hΨ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hγ _ _ : HigherCat.IsWeakEquivalence Ψ)
  let R : Δ[0] ⟶ hoPullback (f ≫ γ) g' :=
    hoPullback.mk (SSet.const a) (P ≫ hoPullback.snd _ _) (P ≫ hoPullback.path _ _)
      (by rw [hf, Category.assoc, ← hoPullback.condition₀, ← Category.assoc, ← Category.assoc,
        hP, SSet.const_comp])
      (by rw [Category.assoc, Category.assoc, hoPullback.condition₁])
  have hR : R ≫ Θ = P := hoPullback.hom_ext
    (by rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, SSet.const_comp, hP])
    (by rw [Category.assoc, hoPullback.map_snd, Category.comp_id, hoPullback.mk_snd])
    (by rw [Category.assoc, hoPullback.map_path, CategoryTheory.Functor.map_id, Category.comp_id,
      hoPullback.mk_path])
  obtain ⟨c, hc⟩ := hΨ.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv R))
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨p, ?_⟩
  have e : hoPullback.map α (𝟙 Δ[0]) γ hf hb = Ψ ≫ Θ := hoPullback.hom_ext
    (by simp [Ψ, Θ]) (by simp [Ψ, Θ]) (by simp [Ψ, Θ])
  rw [← hPp, ← hR, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk Θ, ← hc, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    e]
  rfl

/-- A point whose image has an image in a given component has its composite image there. -/
theorem π₀_mk_comp_eq {A B C : SSet.{u}} (a : A ⟶ B) (e : B ⟶ C) (c : A ⟶ C) (he : a ≫ e = c)
    {y : A _⦋0⦌} {z : B _⦋0⦌} {w : C _⦋0⦌}
    (h : SSet.π₀.mk (a.app (op ⦋0⦌) y) = SSet.π₀.mk z)
    (hz : SSet.π₀.mk (e.app (op ⦋0⦌) z) = SSet.π₀.mk w) :
    SSet.π₀.mk (c.app (op ⦋0⦌) y) = SSet.π₀.mk w := by
  subst he
  exact ((SSet.mapπ₀_mk e _).symm.trans ((congrArg (SSet.mapπ₀ e) h).trans
    (SSet.mapπ₀_mk e _))).trans hz

/-- A map carries points of one component to points of one component. -/
theorem π₀_mk_app_eq {A B : SSet.{u}} (φ : A ⟶ B) {y z : A _⦋0⦌}
    (h : SSet.π₀.mk y = SSet.π₀.mk z) :
    SSet.π₀.mk (φ.app (op ⦋0⦌) y) = SSet.π₀.mk (φ.app (op ⦋0⦌) z) :=
  (SSet.mapπ₀_mk φ y).symm.trans ((congrArg (SSet.mapπ₀ φ) h).trans (SSet.mapπ₀_mk φ z))

end Fibre

variable {n : ℕ}

/-- Under complete fold Segal hypotheses, the arrow below a loop of loops with the cell of the
identity is, up to a path, the degenerate arrow on the identity. -/
theorem π₀_mk_fst_loop_eq_of_cell {X : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (l : ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).Obj)
    (hl : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) l)) =
      SSet.π₀.mk (((X.curry _⦋1⦌).map (toZero ((consFunctor n).obj (⦋1⦌, zeroIndex n))).op).app
        (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) (X.idHom x)))) :
    SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) l) =
      SSet.π₀.mk (((X.homSpace x x).map
        (toZero ((consFunctor n).obj (⦋1⦌, zeroIndex n))).op).app (op ⦋0⦌) (X.idHom x)) := by
  let H := X.homSpace x x
  let t₁ := toZero ((consFunctor n).obj (⦋1⦌, zeroIndex n))
  let t₀ := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  let s₀ : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun m => SimplexCategory.const _ _ 0
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have kH : ∀ M, SSet.KanComplex (H.obj M) := kanComplex_homSpace_obj kX x x
  have : ∀ K, SSet.KanComplex ((X.curry _⦋1⦌).obj K) := fun _ => kX _
  have : ∀ K, SSet.KanComplex ((X.curry _⦋0⦌).obj K) := fun _ => kX _
  have : ∀ K, SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) := fun K =>
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have hw : HigherCat.IsWeakEquivalence ((X.curry _⦋0⦌).map t₁.op) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.1.2 0) _
      (fun m hm => absurd hm m.not_lt_zero) rfl rfl
  have : SSet.KanComplex
      ((X.curry _⦋0⦌).obj (op (zeroIndex (n + 1))) ⊗
        (X.curry _⦋0⦌).obj (op (zeroIndex (n + 1)))) :=
    kanComplex_tensor _ _
  obtain ⟨h, hh⟩ := exists_π₀_mk_map_eq (g := (lift (X.objPoint x) (X.objPoint x)).app _)
    ((X.curry _⦋1⦌).map t₁.op) ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map t₁.op)
    (isWeakEquivalence_tensorHom_of_kanComplex hw hw) (X.ends.naturality t₁.op).symm
    ((lift (X.objPoint x) (X.objPoint x)).naturality t₁.op).symm
    ((hoPullback.fst _ _).app (op ⦋0⦌) (X.idHom x)) _ hl
  replace hh : SSet.π₀.mk ((H.map t₁.op).app (op ⦋0⦌) h) =
      SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) l) := hh
  refine hh.symm.trans ?_
  suffices he : SSet.π₀.mk h = SSet.π₀.mk (X.idHom x) by
    exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (H.map t₁.op)) he).trans
      (SSet.mapπ₀_mk _ _))
  have hends := hoPullback.π₀_mk_app_fst_eq _ _ l
  let E : H.obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n))) ⟶
      H.obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) :=
    (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex n))
  have hE : SSet.π₀.mk (E.app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) l)) =
      SSet.π₀.mk ((H.map t₀.op).app (op ⦋0⦌) (X.idHom x)) := by
    refine ((SSet.mapπ₀_mk (fst _ _) _).symm.trans ((congrArg (SSet.mapπ₀ (fst _ _)) hends).trans
      (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk ?_)
    exact const_app_vertex (K := Δ[0]) _ ((hoPullback.snd _ _).app (op ⦋0⦌) l)
  have hD : H.map t₁.op ≫ E = H.map t₀.op := by
    change H.map t₁.op ≫ H.map ((consFunctor n).map _).op = _
    rw [← Functor.map_comp, ← op_comp]
    exact congrArg (fun f : (consFunctor n).obj (⦋0⦌, zeroIndex n) ⟶ zeroIndex (n + 1) =>
      H.map f.op) (hom_zeroIndex_ext (_ ≫ t₁) t₀)
  have h₁ : SSet.π₀.mk ((H.map t₀.op).app (op ⦋0⦌) h) =
      SSet.π₀.mk ((H.map t₀.op).app (op ⦋0⦌) (X.idHom x)) :=
    π₀_mk_comp_eq (H.map t₁.op) E (H.map t₀.op) hD hh hE
  have hs : H.map t₀.op ≫ H.map s₀.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, show s₀ ≫ t₀ = 𝟙 _ from hom_zeroIndex_ext _ _, op_id,
      CategoryTheory.Functor.map_id]
  have hs' : ∀ y, (H.map s₀.op).app (op ⦋0⦌) ((H.map t₀.op).app (op ⦋0⦌) y) = y := fun y =>
    congrArg (fun φ => φ.app (op ⦋0⦌) y) hs
  have h₂ := (SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (H.map s₀.op)) h₁).trans (SSet.mapπ₀_mk _ _))
  exact ((congrArg SSet.π₀.mk (hs' h)).symm.trans h₂).trans (congrArg SSet.π₀.mk (hs' _))

/-- **Loops of loops.** In a complete fold Segal space, where the loops of arrows at the identity
of `x` are connected, a loop of loops at `x` is in the component of the identity when its cell is
in that of the degenerate cell on `x`. -/
theorem π₀_mk_loop_eq_of_cell {X : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (hL : LoopsConnected (X.homSpace x x).core (X.idHom x))
    (l : ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).Obj)
    (hl : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) l)) =
      SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) ((X.homSpace x x).idHom (X.idHom x))))) :
    SSet.π₀.mk l = SSet.π₀.mk ((X.homSpace x x).idHom (X.idHom x)) := by
  let H := X.homSpace x x
  let t₀ := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  have kH : ∀ M, SSet.KanComplex (H.obj M) :=
    kanComplex_homSpace_obj (fun M => hX.2.1 M.unop) x x
  have : SSet.KanComplex (H.obj (op (zeroIndex (n + 1)))) := kH _
  have : SSet.KanComplex ((H.curry _⦋0⦌).obj (op (zeroIndex n))) := kH _
  have : SSet.KanComplex ((H.curry _⦋1⦌).obj (op (zeroIndex n))) := kH _
  have : SSet.KanComplex ((H.curry _⦋0⦌ ⊗ H.curry _⦋0⦌).obj (op (zeroIndex n))) :=
    kanComplex_tensor ((H.curry _⦋0⦌).obj (op (zeroIndex n)))
      ((H.curry _⦋0⦌).obj (op (zeroIndex n)))
  have : IsIso t₀ := by
    refine ⟨fun m => SimplexCategory.const _ _ 0, funext fun m => ?_, hom_zeroIndex_ext _ _⟩
    induction m using Fin.cases with
    | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
    | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _
  have h₀ : LoopsConnected ((H.curry _⦋0⦌).obj (op (zeroIndex n)))
      ((H.map t₀.op).app (op ⦋0⦌) (X.idHom x)) :=
    (loopsConnected_iff_of_isWeakEquivalence _
      (isWeakEquivalence_of_isIso (H.map t₀.op)) rfl).1 hL
  have hcell : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌)
      ((hoPullback.fst _ _).app (op ⦋0⦌) (H.idHom (X.idHom x)))) =
      SSet.π₀.mk (((X.curry _⦋1⦌).map (toZero ((consFunctor n).obj (⦋1⦌, zeroIndex n))).op).app
        (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) (X.idHom x))) := by
    have e : (hoPullback.fst _ _).app (op ⦋0⦌) (H.idHom (X.idHom x)) =
        (H.map (toZero ((consFunctor n).obj (⦋1⦌, zeroIndex n))).op).app (op ⦋0⦌)
          (X.idHom x) := by
      refine (SSet.yonedaEquiv_comp _ (hoPullback.fst _ _)).symm.trans ?_
      erw [hoPullback.lift_fst]
      refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (SSet.yonedaEquiv_const _)).trans ?_)
      refine (congrArg (fun φ => φ.app (op ⦋0⦌) (X.idHom x)) (H.map_comp t₀.op
        ((consFunctor n).map ((SimplexCategory.σ 0, 𝟙 (zeroIndex n)) :
          ((⦋1⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
            (⦋0⦌, zeroIndex n))).op)).symm.trans ?_
      rw [← op_comp]
      exact congrArg (fun f : (consFunctor n).obj (⦋1⦌, zeroIndex n) ⟶ zeroIndex (n + 1) =>
        (H.map f.op).app (op ⦋0⦌) (X.idHom x)) (hom_zeroIndex_ext _ _)
    exact congrArg SSet.π₀.mk ((congrArg _ e).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (homSpace_map_fst x x
        (toZero ((consFunctor n).obj (⦋1⦌, zeroIndex n))).op) (op ⦋0⦌)) (X.idHom x)))
  refine π₀_mk_eq_of_π₀_mk_fst ?_ _ _
    ((π₀_mk_fst_loop_eq_of_cell hX x l (hl.trans hcell)).trans
      (π₀_mk_fst_loop_eq_of_cell hX x _ hcell).symm)
  exact (h₀.prod h₀).congr (congrArg SSet.π₀.mk (Prod.ext (const_app_vertex (K := Δ[0]) _
    (SSet.yonedaEquiv (𝟙 _))).symm (const_app_vertex (K := Δ[0]) _
    (SSet.yonedaEquiv (𝟙 _))).symm))

/-- A property of one step less of the iterated looping, its base and its cell map, is one of the
iterated looping. -/
theorem iteratedLooping_succ_of (j : ℕ) {X : NUpleSimplicialSpace.{u} (n + j + 1)} (x : X.Obj)
    {T : SSet.{u}} (g : X.obj (op (loopIndex (j + 1) (zeroIndex n))) ⟶ T)
    (Q : ∀ L : NUpleSimplicialSpace.{u} n, L.Obj → (L.obj (op (zeroIndex n)) ⟶ T) → Prop)
    (h : Q (iteratedLooping j (X.homSpace x x) (X.idHom x))
      (iteratedLooping.base j (X.homSpace x x) (X.idHom x))
      (iteratedLooping.toCell j (X.homSpace x x) (X.idHom x) (zeroIndex n) ≫
        (hoPullback.fst _ _ ≫ g))) :
    Q (iteratedLooping (j + 1) X x) (iteratedLooping.base (j + 1) X x)
      (iteratedLooping.toCell (j + 1) X x (zeroIndex n) ≫ g) :=
  Eq.subst (motive := fun φ => Q (iteratedLooping j (X.homSpace x x) (X.idHom x))
    (iteratedLooping.base j (X.homSpace x x) (X.idHom x)) φ) (Category.assoc _ _ _).symm h

/-- A property of a space, a point and a map is one of no looping. -/
theorem iteratedLooping_zero_of {X : NUpleSimplicialSpace.{u} n} (x : X.Obj) {T : SSet.{u}}
    (g : X.obj (op (loopIndex 0 (zeroIndex n))) ⟶ T)
    (Q : ∀ L : NUpleSimplicialSpace.{u} n, L.Obj → (L.obj (op (zeroIndex n)) ⟶ T) → Prop)
    (h : Q X x g) :
    Q (iteratedLooping 0 X x) (iteratedLooping.base 0 X x)
      (iteratedLooping.toCell 0 X x (zeroIndex n) ≫ g) :=
  Eq.subst (motive := fun φ => Q X x φ) (Category.id_comp g).symm h

/-- `π₀_mk_loop_eq_of_cell`, for the twofold looping of a threefold space and its cell. -/
theorem π₀_mk_iteratedLooping_two_eq {X : NUpleSimplicialSpace.{u} 3}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (hL : LoopsConnected (X.homSpace x x).core (X.idHom x)) :
    ∀ l : (iteratedLooping 2 (n := 1) X x).Obj,
      SSet.π₀.mk ((iteratedLooping.toCell 2 (n := 1) X x (zeroIndex 1)).app (op ⦋0⦌) l) =
        SSet.π₀.mk ((iteratedLooping.toCell 2 (n := 1) X x (zeroIndex 1)).app (op ⦋0⦌)
          (iteratedLooping.base 2 (n := 1) X x)) →
      SSet.π₀.mk l = SSet.π₀.mk (iteratedLooping.base 2 (n := 1) X x) := by
  rw [← Category.comp_id (iteratedLooping.toCell 2 (n := 1) X x (zeroIndex 1))]
  refine iteratedLooping_succ_of (n := 1) 1 x (𝟙 _) (fun L b φ => ∀ l : L.Obj,
    SSet.π₀.mk (φ.app (op ⦋0⦌) l) = SSet.π₀.mk (φ.app (op ⦋0⦌) b) →
      SSet.π₀.mk l = SSet.π₀.mk b) ?_
  refine iteratedLooping_succ_of (n := 1) 0 (X.idHom x) _ (fun L b φ => ∀ l : L.Obj,
    SSet.π₀.mk (φ.app (op ⦋0⦌) l) = SSet.π₀.mk (φ.app (op ⦋0⦌) b) →
      SSet.π₀.mk l = SSet.π₀.mk b) ?_
  refine iteratedLooping_zero_of (n := 1) _ _
    (fun L b φ => ∀ l : L.Obj, SSet.π₀.mk (φ.app (op ⦋0⦌) l) = SSet.π₀.mk (φ.app (op ⦋0⦌) b) →
      SSet.π₀.mk l = SSet.π₀.mk b) ?_
  intro l hl
  dsimp only [Nat.add_zero, Nat.reduceAdd] at l hl ⊢
  have H := π₀_mk_loop_eq_of_cell (n := 1) hX x hL
  dsimp only [Nat.reduceAdd] at H
  refine H l ?_
  dsimp only [loopIndex, Nat.reduceAdd, NatTrans.comp_app, NatTrans.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hl
  exact hl

/-- Two loops whose images in the closed cells of the resolution have cells in one component
have cells in one component. -/
theorem π₀_mk_toCell_eq (j : ℕ) {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + j)}
    (kB : ∀ (m : SegalGamma) M, SSet.KanComplex ((B.obj m).obj M)) (e : (B.obj (0 : ℕ)).Obj)
    (l b : (iteratedLooping j (B.obj (1 : ℕ)) (gammaBase B e (1 : ℕ))).Obj)
    (h : SSet.π₀.mk ((closedCells.toCell j (symmMonoidalFun.resolution B) (zeroIndex n)).app
        (op ⦋0⦌) (objMap (closedCellsMap j (symmMonoidalFun.resolutionUnit B))
          (objMap (closedCells.ofLoop j B e) l))) =
      SSet.π₀.mk ((closedCells.toCell j (symmMonoidalFun.resolution B) (zeroIndex n)).app
        (op ⦋0⦌) (objMap (closedCellsMap j (symmMonoidalFun.resolutionUnit B))
          (objMap (closedCells.ofLoop j B e) b)))) :
    SSet.π₀.mk ((iteratedLooping.toCell j (B.obj (1 : ℕ)) (gammaBase B e (1 : ℕ))
        (zeroIndex n)).app (op ⦋0⦌) l) =
      SSet.π₀.mk ((iteratedLooping.toCell j (B.obj (1 : ℕ)) (gammaBase B e (1 : ℕ))
        (zeroIndex n)).app (op ⦋0⦌) b) := by
  have : ∀ M, SSet.KanComplex ((B.obj (1 : ℕ)).obj M) := kB _
  have hcomp : ((closedCells.ofLoop j B e).app (op (zeroIndex n)) ≫
      (closedCellsMap j (symmMonoidalFun.resolutionUnit B)).app (op (zeroIndex n))) ≫
      closedCells.toCell j (symmMonoidalFun.resolution B) (zeroIndex n) =
        iteratedLooping.toCell j (B.obj (1 : ℕ)) (gammaBase B e (1 : ℕ)) (zeroIndex n) ≫
          ((symmMonoidalFun.resolutionUnit B).app (1 : ℕ)).app
            (op (loopIndex j (zeroIndex n))) := by
    rw [Category.assoc, closedCellsMap_app_toCell, ← Category.assoc,
      closedCells.ofLoop_app_toCell]
  have hc := fun c => ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) c
  refine (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app B (1 : ℕ)
    (op (loopIndex j (zeroIndex n)))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact ((congrArg SSet.π₀.mk (hc l)).symm.trans h).trans (congrArg SSet.π₀.mk (hc b))

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **Closed cells.** A closed cell of dimension two of the resolution of a presentation whose
cell is in the component of that of the iterated identity of the unit is itself in the component
of that identity. -/
theorem π₀_mk_closedCell_eq_of_toCell (P : TensorCat.TCPresentation k A) (e : (A.obj (0 : ℕ)).Obj)
    (c : (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)).Obj)
    (hc : SSet.π₀.mk ((closedCells.toCell 2 (n := 1) (symmMonoidalFun.resolution A)
        (zeroIndex 1)).app (op ⦋0⦌) c) =
      SSet.π₀.mk ((closedCells.toCell 2 (n := 1) (symmMonoidalFun.resolution A)
        (zeroIndex 1)).app (op ⦋0⦌) (objMap (loopToResolution A e)
          (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))))) :
    SSet.π₀.mk c = SSet.π₀.mk (objMap (loopToResolution A e)
      (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))) := by
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
    fun m M => (P.monoidal.1.1 m).1.kanComplex_obj 0 M.unop
  obtain ⟨ω, hω⟩ :=
    closedCells.exists_π₀_mk_closedCellsMap_resolutionUnit_eq 2 (n := 1) A kA c
  obtain ⟨a, ha⟩ := (closedCells.bijective_mapπ₀_ofLoop 2 (n := 1) A e kA
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex 1))).2 (SSet.π₀.mk ω)
  obtain ⟨l, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  replace hω : SSet.π₀.mk (objMap (loopToResolution A e) l) = SSet.π₀.mk c := by
    rw [objMap_loopToResolution]
    exact (π₀_mk_app_eq ((closedCellsMap 2 (n := 1)
        (symmMonoidalFun.resolutionUnit (n := 1 + 2) A)).app
      (op (zeroIndex 1))) ha).trans hω
  refine hω.symm.trans (π₀_mk_app_eq ((loopToResolution A e).app (op (zeroIndex 1))) ?_)
  have h' := (π₀_mk_app_eq
    (closedCells.toCell 2 (n := 1) (symmMonoidalFun.resolution A) (zeroIndex 1)) hω).trans hc
  rw [objMap_loopToResolution, objMap_loopToResolution] at h'
  exact π₀_mk_iteratedLooping_two_eq (P.monoidal.2 (1 : ℕ)) (gammaBase A e (1 : ℕ))
    (Extension.loopsConnected_idHom_unit P (ι := 𝟙 A)
      (fun _ _ => CobordismLow.DualLink.IsComponentInclusion.of_isIso _) e) l
    (π₀_mk_toCell_eq (n := 1) 2 kA e l _ h')

end FusionFieldTheory.Normalisation
