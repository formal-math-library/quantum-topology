/-
Families whose loops are null, trivialised on a homotopy fibre.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.EdgeLoops
import Canon.FusionFieldTheory.Proofs.Powers.CircleLoop
import Canon.FusionFieldTheory.Proofs.Powers.ColourSpace
import Canon.FusionFieldTheory.Proofs.Powers.NerveMaps
import Canon.FusionFieldTheory.Proofs.Powers.CircleConstant

/-!
# Families with null loops

Let a family over parameters `S` in a complete Segal space have value `κ` at a point and let loops
of parameters at the point have identities as arrows of their values. On the homotopy fibre of the
family at `κ` it is homotopic to the constant family, and the loops lift there to loops at one
point.

## Main results

* `FusionFieldTheory.Powers.π₀_mk_ihomVertex_ev`: families joined by a family of paths.
* `FusionFieldTheory.Powers.exists_hoFiber_circle`: loops with null image lift to the fibre.
* `FusionFieldTheory.Powers.exists_trivialising_parameters`: **the parameters where the family is
  constant.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Powers

open Canon.PathGroupoid (cls)

/-- The two ends of a family of paths lie in one component of the maps. -/
theorem π₀_mk_ihomVertex_ev {K Z : SSet.{0}} (φ : K ⟶ pathSpace Z) :
    SSet.π₀.mk (Canon.ihomVertex (φ ≫ pathSpace.ev Z 0)) =
      SSet.π₀.mk (Canon.ihomVertex (φ ≫ pathSpace.ev Z 1)) := by
  let H : Δ[1] ⟶ (ihom K).obj Z :=
    MonoidalClosed.curry ((β_ K Δ[1]).hom ≫ MonoidalClosed.uncurry φ)
  have hv : ∀ i, SSet.yonedaEquiv (intervalVertex i ≫ H) =
      Canon.ihomVertex (φ ≫ pathSpace.ev Z i) := fun i ↦ by
    refine congrArg SSet.yonedaEquiv ((MonoidalClosed.curry_natural_left _ _).symm.trans
      (congrArg MonoidalClosed.curry ?_))
    rw [pathSpace.comp_ev, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry φ) ?_
    ext <;> simp [pathSpace.incl]
  rw [← hv 0, ← hv 1]
  exact SSet.π₀.sound (edgeOfEndpoints H rfl rfl)

section Fibre

variable {S T : SSet.{0}} [SSet.KanComplex T]

/-- The point of the fibre at a value with its constant path. -/
def fibreBase (q : S ⟶ T) (s : S _⦋0⦌) : (hoFiber q (q.app (op ⦋0⦌) s)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := (SSet.const s : Δ[0] ⟶ S)) (b := 𝟙 _) (f := q)
    (g := SSet.const (q.app (op ⦋0⦌) s)) (by rw [SSet.const_comp, Category.id_comp]))

omit [SSet.KanComplex T] in
/-- The point of the fibre lies over its parameter. -/
theorem ι_fibreBase (q : S ⟶ T) (s : S _⦋0⦌) :
    (hoFiber.ι q (q.app (op ⦋0⦌) s)).app (op ⦋0⦌) (fibreBase q s) = s :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const s))

/-- **A loop with null image lifts to the fibre** at the constant path. -/
theorem exists_hoFiber_circle (q : S ⟶ T) (s : S _⦋0⦌) (l : circle ⟶ S)
    (hl : l.app (op ⦋0⦌) circleBase = s)
    (h : pathArrow (circleProj ≫ l ≫ q) = HoArrow.id (q.app (op ⦋0⦌) s)) :
    ∃ L : circle ⟶ hoFiber q (q.app (op ⦋0⦌) s),
      L.app (op ⦋0⦌) circleBase = fibreBase q s ∧ L ≫ hoFiber.ι q _ = l := by
  let t := q.app (op ⦋0⦌) s
  let P : Δ[1] ⟶ T := circleProj ≫ l ≫ q
  have hl₁ : ∀ i, intervalVertex i ≫ circleProj ≫ l = SSet.const s := fun i ↦ by
    rw [← Category.assoc, intervalVertex, SSet.const_comp, SSet.const_comp, ← hl]
    exact congrArg SSet.const (congrArg (l.app _) (circleProj_app_vertex i))
  have hP : ∀ i, intervalVertex i ≫ P = SSet.const t := fun i ↦ by
    rw [show P = (circleProj ≫ l) ≫ q from (Category.assoc _ _ _).symm, ← Category.assoc, hl₁,
      SSet.const_comp]
  let e : SSet.Edge t t := (edgeOfEndpoints P (hP 0) (hP 1)).ofEq
    (SSet.yonedaEquiv_const t) (SSet.yonedaEquiv_const t)
  have hid : SSet.yonedaEquiv.symm (SSet.Edge.id t).edge = (SSet.const t : Δ[1] ⟶ T) :=
    ((Equiv.symm_apply_apply _ _).symm.trans (congrArg SSet.yonedaEquiv.symm (by
      exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => T.map k.op t) (Subsingleton.elim _ _)))).symm
  have he : SSet.yonedaEquiv.symm e.edge = P := Equiv.symm_apply_apply _ _
  have hc : cls e = cls (SSet.Edge.id t) := (pathArrow_eq_iff_cls_eq _ _).1 (by
    rw [he, hid, pathArrow_const]
    exact h)
  obtain ⟨c⟩ := Canon.PathGroupoid.nonempty_compStruct
    (a := SSet.Edge.id t) (b := SSet.Edge.id t) (c := e)
    (by rw [hc, Canon.PathGroupoid.cls_id, Category.id_comp])
  let u : Δ[2] ⟶ T := SSet.yonedaEquiv.symm c.simplex
  have hu : ∀ (k : Fin 3) (w : T _⦋1⦌), T.δ k c.simplex = w →
      SSet.stdSimplex.δ k ≫ u = SSet.yonedaEquiv.symm w := fun k w hw ↦ by
    rw [← hw]
    exact SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _
  have hu₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ u = SSet.const t := (hu 0 _ c.d₀).trans hid
  have hu₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ u = P := (hu 1 _ c.d₁).trans he
  have hu₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ u = SSet.const t := (hu 2 _ c.d₂).trans hid
  have hside₀ : pathSpace.incl (Δ[1] : SSet.{0}) 0 ≫ SSet.squareMap =
      SSet.stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i <;> rfl
  have hside₁ : pathSpace.incl (Δ[1] : SSet.{0}) 1 ≫ SSet.squareMap =
      SSet.stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i <;> rfl
  have hbot : (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :
      (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1]) ≫ SSet.squareMap = SSet.stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i <;> rfl
  let M : Δ[1] ⟶ hoFiber q t := hoPullback.mk (f := q) (g := (SSet.const t : Δ[0] ⟶ T))
    (circleProj ≫ l) (SSet.stdSimplex.isTerminalObj₀.from _)
    (MonoidalClosed.curry (SSet.squareMap ≫ u))
    (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc (pathSpace.incl _ _),
      hside₀, hu₁]; exact Category.assoc _ _ _)
    (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc, hside₁, hu₀,
      SSet.comp_const])
  have hM : ∀ i, intervalVertex i ≫ M = SSet.const (fibreBase q s) := fun i ↦ by
    refine Eq.trans ?_ (SSet.yonedaEquiv_symm_zero _)
    refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · exact (Category.assoc _ _ _).trans ((congrArg _ (hoPullback.mk_fst ..)).trans
        ((hl₁ i).trans (hoPullback.lift_fst _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg _ (hoPullback.mk_path ..)).trans
        (Eq.trans ?_ (hoPullback.lift_path _).symm))
      refine Eq.trans ?_ ((congrArg (· ≫ pathSpace.const T) (SSet.const_comp s q)).symm.trans
        (Category.assoc _ _ _))
      refine (MonoidalClosed.curry_natural_left _ _).symm.trans
        (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
      rw [whiskerLeft_snd, intervalVertex, whiskerLeft_intervalVertex, Category.assoc,
        ← Category.assoc (lift _ _)]
      fin_cases i
      · exact (congrArg (fun z ↦ fst _ _ ≫ z ≫ u) hbot).trans
          ((congrArg (_ ≫ ·) hu₂).trans ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm))
      · refine (congrArg (fun z ↦ fst _ _ ≫ z ≫ u) SSet.lift_const_one_squareMap).trans
          ((congrArg (_ ≫ ·) ((SSet.const_comp _ u).trans (congrArg SSet.const ?_))).trans
            ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm))
        refine Eq.trans ?_ (const_app_vertex t (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        rw [← hu₀]
        refine congrArg (u.app (op ⦋0⦌)) ?_
        ext i
        fin_cases i
        rfl
  obtain ⟨L, hL, hLb⟩ := exists_circle_desc M hM
  refine ⟨L, hLb, Limits.pushout.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ hoFiber.ι q t) hL).trans (hoPullback.mk_fst ..))
  · refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    refine (fun h' => h' _) (fun k => ?_ : ∀ k, (L ≫ hoFiber.ι q t).app (op ⦋0⦌) k =
      l.app (op ⦋0⦌) k)
    obtain rfl := eq_circleBase k
    exact ((NatTrans.comp_app_apply _ _ _ _).trans (congrArg ((hoFiber.ι q t).app _) hLb)).trans
      ((ι_fibreBase q s).trans hl.symm)

end Fibre

/-- The first level of the objects of a fold simplicial space is all of them. -/
theorem isIso_map_toZero {m : ℕ} (W : NUpleSimplicialSpace.{0} (m + 1)) :
    IsIso (W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op) := by
  have h : (consFunctor m).obj (⦋0⦌, zeroIndex m) = zeroIndex (m + 1) :=
    funext fun i => by cases i using Fin.cases <;> rfl
  have : toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m)) = eqToHom h :=
    funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
  rw [this]
  infer_instance

/-- **The parameters where the family is constant.** A family of objects of a complete Segal space
whose loops at a point have identities as arrows is, on parameters over its own with a point over
that one, homotopic to the constant family at the value there, and the loops lift to loops at this
point. -/
theorem exists_trivialising_parameters {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)}
    (hW : IsCompleteNFoldSegal W) {S : SSet.{0}} (w : S ⟶ W.core) (s : S _⦋0⦌)
    {ι : Type*} (r : ι → (circle ⟶ S)) (hr : ∀ i, (r i).app (op ⦋0⦌) circleBase = s)
    (h : ∀ i, (pathArrow (circleProj ≫ (r i ≫ w) ≫
        W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op)).map (constMap W.zeroSlice) =
      HoArrow.id (W.objZero (w.app (op ⦋0⦌) s))) :
    ∃ (S' : SSet.{0}) (π : S' ⟶ S) (s' : S' _⦋0⦌), π.app (op ⦋0⦌) s' = s ∧
      (∀ i, ∃ r' : circle ⟶ S', r'.app (op ⦋0⦌) circleBase = s' ∧ r' ≫ π = r i) ∧
      SSet.π₀.mk (Canon.ihomVertex (π ≫ w)) =
        SSet.π₀.mk (Canon.ihomVertex (SSet.const (w.app (op ⦋0⦌) s) : S' ⟶ W.core)) := by
  have hZ := isCompleteSegalSpace_zeroSlice hW
  have := hZ.1.1 0
  let j : W.core ⟶ W.zeroSlice _⦋0⦌ := W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op
  have hj : IsIso j := isIso_map_toZero W
  let q : S ⟶ W.zeroSlice _⦋0⦌ := w ≫ j
  let t := q.app (op ⦋0⦌) s
  have ht : W.objZero (w.app (op ⦋0⦌) s) = t := rfl
  have hnull : ∀ i, pathArrow (circleProj ≫ r i ≫ q) =
      HoArrow.id (X := constSimplicialSpace (W.zeroSlice _⦋0⦌)) t := fun i ↦ by
    have hb : ∀ e, intervalVertex e ≫ circleProj ≫ r i ≫ q =
        intervalVertex e ≫ (SSet.const t : Δ[1] ⟶ _) := fun e ↦ by
      rw [SSet.comp_const, intervalVertex, SSet.const_comp]
      refine congrArg SSet.const ?_
      refine Eq.trans ?_ (congrArg (q.app (op ⦋0⦌)) (hr i))
      exact congrArg (fun z ↦ (r i ≫ q).app (op ⦋0⦌) z) (circleProj_app_vertex e)
    refine (pathArrow_eq_of_map_constMap hZ (hb 0) (hb 1) ?_).trans (pathArrow_const t)
    rw [pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
    refine Eq.trans ?_ ((h i).trans (congrArg HoArrow.id ht))
    exact congrArg (fun z ↦ (pathArrow (circleProj ≫ z)).map (constMap W.zeroSlice))
      (Category.assoc _ _ _).symm
  refine ⟨hoFiber q t, hoFiber.ι q t, fibreBase q s, ι_fibreBase q s, fun i ↦ ?_, ?_⟩
  · obtain ⟨L, hL, hL'⟩ := exists_hoFiber_circle q s (r i) (hr i) (hnull i)
    exact ⟨L, hL, hL'⟩
  · have h₀ : hoFiber.ι q t ≫ w =
        (hoPullback.path q (SSet.const t : Δ[0] ⟶ _) ≫ (ihom Δ[1]).map (inv j)) ≫
          pathSpace.ev W.core 0 := by
      rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₀]
      simp [q, hoFiber.ι]
      rfl
    have h₁ : (SSet.const (w.app (op ⦋0⦌) s) : hoFiber q t ⟶ W.core) =
        (hoPullback.path q (SSet.const t : Δ[0] ⟶ _) ≫ (ihom Δ[1]).map (inv j)) ≫
          pathSpace.ev W.core 1 := by
      rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₁,
        SSet.comp_const, SSet.const_comp]
      refine congrArg SSet.const ?_
      exact (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (w.app (op ⦋0⦌) s)) (IsIso.hom_inv_id j)).symm
    rw [h₀, h₁]
    exact π₀_mk_ihomVertex_ev _

end FusionFieldTheory.Powers
