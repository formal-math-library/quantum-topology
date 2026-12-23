/-
Homotopies of homotopy fibre products which are fixed on strict points.
-/
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.TangleGeneral.Fibration.Anodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Relative homotopies of homotopy fibre products

A homotopy of two maps of cospans gives one of the maps of homotopy fibre products, which on
strict points is the strict one.  When the first leg is a fibration the strict points are a
deformation retract of the homotopy fibre product, so a map with strict values on a part is moved,
relative to that part, to a strict one, and so are homotopies.  Homotopies relative to a part
conjugate homotopies with any values there.

## Main results

* `HigherCat.hoPullbackCylinder`: homotopy fibre products of cylinders.
* `HigherCat.exists_homotopy_conjugate`: **conjugation relative to a part.**
* `HigherCat.exists_strictRetraction`: **the retraction onto strict points.**
-/

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Limits Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherCat

variable {X Y Z W A : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Paths in a space times a parameter. -/
abbrev pathStrength (K : SSet.{u}) (p : W ⟶ pathSpace Z) : W ⊗ K ⟶ pathSpace (Z ⊗ K) :=
  curry ((α_ _ _ _).inv ≫ uncurry p ▷ K)

/-- Their ends. -/
theorem pathStrength_ev (K : SSet.{u}) (p : W ⟶ pathSpace Z) (i : Fin 2) :
    pathStrength K p ≫ pathSpace.ev _ i = (p ≫ pathSpace.ev Z i) ▷ K := by
  rw [pathSpace.comp_ev, pathSpace.comp_ev, uncurry_curry, ← Category.assoc,
    MonoidalCategory.comp_whiskerRight]
  refine congrArg (· ≫ _) ?_
  ext : 2 <;> simp [pathSpace.incl, SSet.comp_const]

variable (f g) in
/-- **The homotopy fibre product times a parameter**, in that of the products. -/
def hoPullbackCylinder (K : SSet.{u}) : hoPullback f g ⊗ K ⟶ hoPullback (f ▷ K) (g ▷ K) :=
  hoPullback.mk (hoPullback.fst f g ▷ K) (hoPullback.snd f g ▷ K)
    (pathStrength K (hoPullback.path f g))
    (by rw [pathStrength_ev, ← hoPullback.condition₀, MonoidalCategory.comp_whiskerRight])
    (by rw [pathStrength_ev, ← hoPullback.condition₁, MonoidalCategory.comp_whiskerRight])

/-- On strict points it is strict. -/
theorem lift_whiskerRight_cylinder (K : SSet.{u}) {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g) :
    hoPullback.lift w ▷ K ≫ hoPullbackCylinder f g K =
      hoPullback.lift (f := f ▷ K) (g := g ▷ K) (a := a ▷ K) (b := b ▷ K)
        (by rw [← MonoidalCategory.comp_whiskerRight, w, MonoidalCategory.comp_whiskerRight]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullbackCylinder, hoPullback.mk_fst, hoPullback.lift_fst,
      ← MonoidalCategory.comp_whiskerRight, hoPullback.lift_fst]
  · rw [Category.assoc, hoPullbackCylinder, hoPullback.mk_snd, hoPullback.lift_snd,
      ← MonoidalCategory.comp_whiskerRight, hoPullback.lift_snd]
  · rw [Category.assoc, hoPullbackCylinder, hoPullback.mk_path, hoPullback.lift_path,
      pathStrength, ← curry_natural_left, pathSpace.const, ← Category.assoc (a ▷ K),
      ← curry_natural_left]
    refine congrArg curry ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) (associator_inv_naturality_middle _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [← MonoidalCategory.comp_whiskerRight, ← uncurry_natural_left, hoPullback.lift_path,
      pathSpace.const, ← Category.assoc a, uncurry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd, ← MonoidalCategory.comp_whiskerRight,
      CartesianMonoidalCategory.whiskerLeft_snd]
    ext : 1 <;> simp

/-- At an end it is the map of that end. -/
theorem incl_cylinder {K : SSet.{u}} (k : ∀ S : SSet.{u}, S ⟶ S ⊗ K)
    (hk : ∀ {S T : SSet.{u}} (φ : S ⟶ T), k S ≫ φ ▷ K = φ ≫ k T)
    (hk' : ∀ S, (Δ[1] : SSet.{u}) ◁ k S ≫ (α_ _ _ _).inv = k (Δ[1] ⊗ S)) :
    k _ ≫ hoPullbackCylinder f g K =
      hoPullback.map (k X) (k Y) (k Z) (hk f).symm (hk g).symm := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullbackCylinder, hoPullback.mk_fst, hoPullback.map_fst, hk]
  · rw [Category.assoc, hoPullbackCylinder, hoPullback.mk_snd, hoPullback.map_snd, hk]
  · rw [Category.assoc, hoPullbackCylinder, hoPullback.mk_path, hoPullback.map_path,
      pathStrength, ← curry_natural_left, ← Category.assoc, hk', hk]
    exact curry_uncurry (hoPullback.path f g ≫ (ihom Δ[1]).map (k Z)) ▸
      congrArg curry (uncurry_natural_right _ _).symm

/-- A vertex of the interval. -/
abbrev intervalEnd (v : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)

/-- **Conjugation of edges over the base**: an edge moved at both ends by edges over degenerate
ones has a conjugate with the same image. -/
theorem exists_edge_conjugate {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ E) (k : Fin 2 → ((Δ[1] : SSet.{u}) ⟶ E))
    (hk : ∀ v, intervalEnd 0 ≫ k v = intervalEnd v ≫ e)
    (hp : ∀ v, k v ≫ p = SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalEnd v ≫ e ≫ p) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ E, (∀ v, intervalEnd v ≫ d = intervalEnd 1 ≫ k v) ∧
      d ≫ p = e ≫ p := by
  let t := fun X : SSet.{u} ↦ SSet.stdSimplex.isTerminalObj₀.from X
  let top : (∂Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E := boundaryOneTensorDesc (k 0) (k 1)
  have htop : top ≫ p = (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ fst _ _ ≫ e ≫ p := by
    rw [boundary_ι_whiskerRight_comp]
    have h : ∀ v, pathSpace.incl Δ[1] v ≫ fst _ _ = t _ ≫ intervalEnd v := fun v ↦ by
      rw [pathSpace.incl, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
    have h' : ∀ v, pathSpace.incl Δ[1] v ≫ fst _ _ ≫ e ≫ p = k v ≫ p := fun v ↦
      (reassoc_of% (h v)) (e ≫ p) |>.trans (hp v).symm
    rw [h' 0, h' 1]
    ext n s
    change p.app n (if _ then _ else _) = if _ then _ else _
    split_ifs <;> rfl
  have he : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ e =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ top := by
    ext n ⟨s, hs⟩
    obtain ⟨v, hv⟩ : ∃ v, v = SSet.stdSimplex.asOrderHom s 0 := ⟨_, rfl⟩
    have hs' : s = (intervalEnd v).app n ((t Δ[1]).app n s) := by
      induction n using Opposite.rec with | _ n => ?_
      induction n using SimplexCategory.rec with | _ n => ?_
      ext a
      exact congrArg Fin.val ((boundaryOne_asOrderHom_eq ⟨s, hs⟩ a 0).trans hv.symm)
    have hk' : (k v).app n ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]).app n ((t Δ[1]).app n s)) = e.app n s := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hk v) n) _).trans ?_
      exact congrArg (e.app n) hs'.symm
    change e.app n s = if SSet.stdSimplex.asOrderHom s 0 = 0 then _ else _
    rw [← hv]
    fin_cases v
    · exact hk'.symm.trans (if_pos rfl).symm
    · exact hk'.symm.trans (if_neg one_ne_zero).symm
  obtain ⟨G, hG, hj, hl⟩ := exists_lift_cylinder_of_mono
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (p := p) (fst _ _ ≫ e ≫ p) top 0 e htop
    (by rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) he
  refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G, fun v ↦ ?_, ?_⟩
  · have hL := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hj
    have hv : pathSpace.incl Δ[1] v ≫ G = k v := by fin_cases v <;> [exact hL.1; exact hL.2]
    rw [← hv, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ G) ?_
    ext : 1 <;> simp [intervalEnd, pathSpace.incl, SSet.comp_const]
  · rw [Category.assoc, hG, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- **Homotopies conjugate relative to a part**: a homotopy moved at both ends by homotopies
fixed on a part has a conjugate with the same values on that part. -/
theorem exists_homotopy_conjugate [SSet.KanComplex Y] (i : A ⟶ W) [Mono i]
    (Q : W ⊗ Δ[1] ⟶ Y) (K : Fin 2 → (W ⊗ Δ[1] ⟶ Y))
    (hK₀ : SSet.ι₀ ≫ K 0 = SSet.ι₀ ≫ Q) (hK₁ : SSet.ι₀ ≫ K 1 = SSet.ι₁ ≫ Q)
    (hi : ∀ v, i ▷ Δ[1] ≫ K v = fst _ _ ≫ i ≫ SSet.ι₀ ≫ K v) :
    ∃ H : W ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = SSet.ι₁ ≫ K 0 ∧ SSet.ι₁ ≫ H = SSet.ι₁ ≫ K 1 ∧
      i ▷ Δ[1] ≫ H = i ▷ Δ[1] ≫ Q := by
  have := fibration_pre_app i Y
  have hv : ∀ (v : Fin 2) (H : W ⊗ Δ[1] ⟶ Y), intervalEnd v ≫ curry H = Canon.homVertexEquiv
      (lift (𝟙 W) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ H) := fun v H ↦ by
    change _ = curry _
    rw [← curry_natural_left, ← Category.assoc]
    refine congrArg (fun t ↦ curry (t ≫ H)) ?_
    ext : 1 <;> simp [intervalEnd, SSet.comp_const]
  have hQ : ∀ v, SSet.ι₀ ≫ K v =
      lift (𝟙 W) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ Q := fun v ↦ by
    fin_cases v <;> [exact hK₀; exact hK₁]
  obtain ⟨d, hd, hdp⟩ := exists_edge_conjugate ((MonoidalClosed.pre i).app Y) (curry Q)
    (fun v ↦ curry (K v))
    (fun v ↦ (hv 0 (K v)).trans ((congrArg _ (hQ v)).trans (hv v Q).symm))
    (fun v ↦ by
      rw [curry_pre_app, hi, ← Category.assoc (intervalEnd v), hv, Canon.homVertexEquiv_precomp,
        hQ]
      change curry _ = _ ≫ curry _
      rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
  have hd' : ∀ v, lift (𝟙 W) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ uncurry d =
      SSet.ι₁ ≫ K v := fun v ↦ Canon.homVertexEquiv.injective (by
    rw [← hv, curry_uncurry, hd]
    exact hv 1 (K v))
  refine ⟨uncurry d, hd' 0, hd' 1, ?_⟩
  rw [curry_pre_app] at hdp
  rw [← uncurry_pre_app, hdp, uncurry_curry]

/-- **The retraction onto strict points**: for a fibration of Kan complexes the strict points of
the homotopy fibre product are a deformation retract. -/
theorem exists_strictRetraction [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [Fibration f] (g : Y ⟶ Z) :
    ∃ (r : hoPullback f g ⟶ pullback f g) (D : hoPullback f g ⊗ Δ[1] ⟶ hoPullback f g),
      hoPullback.lift (pullback.condition (f := f) (g := g)) ≫ r = 𝟙 _ ∧
        SSet.ι₀ ≫ D = 𝟙 _ ∧
        SSet.ι₁ ≫ D = r ≫ hoPullback.lift (pullback.condition (f := f) (g := g)) ∧
        hoPullback.lift (pullback.condition (f := f) (g := g)) ▷ Δ[1] ≫ D =
          fst _ _ ≫ hoPullback.lift (pullback.condition (f := f) (g := g)) := by
  have sq := IsPullback.of_hasPullback f g
  have := fibration_of_isPullback sq
  have : SSet.KanComplex (pullback f g) := isFibrant_of_fibration (pullback.snd f g)
  have : SSet.KanComplex (hoPullback f g) := kanComplex_hoPullback f g
  have : Mono (hoPullback.lift (pullback.condition (f := f) (g := g))) := ⟨fun a b h ↦
    pullback.hom_ext
      (by simpa only [Category.assoc, hoPullback.lift_fst] using congrArg (· ≫ hoPullback.fst _ _) h)
      (by simpa only [Category.assoc, hoPullback.lift_snd] using congrArg (· ≫ hoPullback.snd _ _) h)⟩
  exact Canon.exists_deformation_retraction_of_anodyne
    (TangleGeneral.anodyneExtensions_of_isWeakEquivalence
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq))

end HigherCat
