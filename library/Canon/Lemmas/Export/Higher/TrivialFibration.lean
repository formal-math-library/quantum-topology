import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Trivial fibrations and homotopy categories of maps

A trivial fibration has a section, and the composite back is joined to the identity by a
homotopy over the base on any interval with two ends.  Restriction along it is therefore an
equivalence of homotopy categories of maps into a quasicategory.

## Main results

* `Export.exists_interval_homotopy`
* `Export.isEquivalence_hoFunctor_pre_of_trivialFibrations`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace Export

variable {X Y : SSet.{u}} {p : X ⟶ Y}

/-- Two constant simplices of different vertices differ. -/
theorem const_map_ne {J : SSet.{u}} {v₀ v₁ : J _⦋0⦌} (hv : v₀ ≠ v₁) (m : SimplexCategory) :
    J.map (SimplexCategory.const m ⦋0⦌ 0).op v₀ ≠
      J.map (SimplexCategory.const m ⦋0⦌ 0).op v₁ := fun h ↦ by
  have := congrArg (J.map (SimplexCategory.const ⦋0⦌ m 0).op) h
  simp only [← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ m 0 ≫ SimplexCategory.const m ⦋0⦌ 0) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id_apply] at this
  exact hv this

/-- Two maps into the source of a trivial fibration with the same image are joined over the base
along any interval with two different ends. -/
theorem exists_interval_homotopy (hp : SSet.trivialFibrations p) {J A : SSet.{u}}
    {v₀ v₁ : J _⦋0⦌} (hv : v₀ ≠ v₁) (f g : A ⟶ X) (h : f ≫ p = g ≫ p) :
    ∃ H : J ⊗ A ⟶ X, lift (SSet.const v₀) (𝟙 A) ≫ H = f ∧
      lift (SSet.const v₁) (𝟙 A) ≫ H = g ∧ H ≫ p = snd J A ≫ f ≫ p := by
  classical
  let S : (J ⊗ A).Subcomplex :=
    { obj := fun m ↦ {w | w.1 = J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₀ ∨
        w.1 = J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₁}
      map := fun {m m'} θ w hw ↦ by
        have e : ∀ v : J _⦋0⦌, w.1 = J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v →
            J.map θ w.1 = J.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op v := fun v hv ↦ by
          rw [hv, ← Functor.map_comp_apply]
          rfl
        exact hw.imp (e v₀) (e v₁) }
  let k : (S : SSet.{u}) ⟶ X :=
    { app := fun m ↦ ↾fun w ↦
        if w.1.1 = J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₀ then f.app m w.1.2
        else g.app m w.1.2
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have hc : ∀ v : J _⦋0⦌, J.map θ (J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) =
            J.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op v := fun v ↦ by
          rw [← Functor.map_comp_apply]
          rfl
        change (if J.map θ w.1.1 = _ then f.app m' (A.map θ w.1.2) else g.app m' (A.map θ w.1.2)) =
          X.map θ (if _ then _ else _)
        rcases w.2 with h0 | h1
        · rw [if_pos h0, if_pos (by rw [h0, hc]), NatTrans.naturality_apply]
        · have n0 := (const_map_ne hv m.unop).symm
          have n1 : w.1.1 ≠ J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₀ := h1 ▸ n0
          have n2 : J.map θ w.1.1 ≠ J.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op v₀ := by
            rw [h1, hc]
            exact (const_map_ne hv m'.unop).symm
          rw [if_neg n2, if_neg n1, NatTrans.naturality_apply] }
  have sq : CommSq k S.ι p (snd J A ≫ f ≫ p) := ⟨by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    show p.app m (if _ then _ else _) = p.app m (f.app m w.1.2)
    split_ifs
    · rfl
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) w.1.2).symm⟩
  have := hp S.ι (MorphismProperty.monomorphisms.infer_property S.ι)
  have hk : ∀ (m : SimplexCategoryᵒᵖ) (w : (S : SSet.{u}).obj m), sq.lift.app m w.1 = k.app m w :=
    fun m w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) w
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    refine (hk m ⟨(_, a), Or.inl rfl⟩).trans ?_
    show (if _ then _ else _) = _
    exact if_pos rfl
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    refine (hk m ⟨(_, a), Or.inr rfl⟩).trans ?_
    show (if _ then _ else _) = _
    exact if_neg (const_map_ne hv m.unop).symm

/-- The two ends of the free isomorphism differ. -/
theorem coherentIso_x₀_ne_x₁ : (coherentIso.x₀ : coherentIso.{u} _⦋0⦌) ≠ coherentIso.x₁ := by
  intro h
  have e := congrArg (fun F : ComposableArrows WalkingIso 0 ↦ WalkingIso.equivBool (F.obj 0)) h
  exact Bool.false_ne_true e

/-- The transpose of a homotopy on any interval, as a family of maps of functor complexes. -/
noncomputable def intervalRestriction {J A B Q : SSet.{u}} (H : J ⊗ A ⟶ B) :
    J ⊗ (ihom B).obj Q ⟶ (ihom A).obj Q :=
  curry (lift (lift (snd A (J ⊗ (ihom B).obj Q) ≫ fst _ _) (fst _ _) ≫ H) (snd _ _ ≫ snd _ _) ≫
    (ihom.ev B).app Q)

/-- At a vertex of the interval, the family is restriction along the map at that vertex. -/
theorem lift_const_intervalRestriction {J A B Q : SSet.{u}} (H : J ⊗ A ⟶ B) (v : J _⦋0⦌) :
    lift (SSet.const v) (𝟙 ((ihom B).obj Q)) ≫ intervalRestriction H =
      (pre (lift (SSet.const v) (𝟙 A) ≫ H)).app Q := by
  apply uncurry_injective
  rw [intervalRestriction, uncurry_natural_left, uncurry_curry, uncurry_pre, ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev B).app Q) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
  simp only [Category.assoc, lift_fst, whiskerRight_fst]
  rw [← Category.assoc, ← Category.assoc (fst A _)]
  refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
  simp

/-- A map out of a product, evaluated at a constant simplex in the first factor. -/
theorem app_const_fst {J F E : SSet.{u}} (K : J ⊗ F ⟶ E) {v : J _⦋0⦌} {k : F ⟶ E}
    (hK : lift (SSet.const v) (𝟙 F) ≫ K = k) (m : SimplexCategory) (z : F.obj (op m)) :
    K.app (op m) (J.map (SimplexCategory.const m ⦋0⦌ 0).op v, z) = k.app (op m) z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hK (op m)) z

/-- The ends of a family of maps along an edge with an inverse give naturally isomorphic functors
of homotopy categories. -/
theorem nonempty_iso_hoFunctor_of_edge {J F E : SSet.{u}} [SSet.Quasicategory F]
    [SSet.Quasicategory E] (K : J ⊗ F ⟶ E)
    {v₀ v₁ : J _⦋0⦌} {k₀ k₁ : F ⟶ E} (h₀ : lift (SSet.const v₀) (𝟙 F) ≫ K = k₀)
    (h₁ : lift (SSet.const v₁) (𝟙 F) ≫ K = k₁) (e : Edge v₀ v₁) (I : e.InvStruct) :
    Nonempty ((hoFunctor.map k₀).toFunctor ≅ (hoFunctor.map k₁).toFunctor) := by
  have hid : ∀ v : J _⦋0⦌,
      J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v = (Edge.id v).edge := fun v ↦ by
    change _ = J.map (SimplexCategory.σ (0 : Fin 1)).op _
    rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  have hv : ∀ (v : J _⦋0⦌) (k : F ⟶ E), lift (SSet.const v) (𝟙 F) ≫ K = k →
      ∀ w : F _⦋0⦌, K.app (op ⦋0⦌) (v, w) = k.app (op ⦋0⦌) w := fun v k hk w ↦ by
    refine Eq.trans ?_ (app_const_fst K hk ⦋0⦌ w)
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  let η : ∀ w : F _⦋0⦌, Edge (k₀.app (op ⦋0⦌) w) (k₁.app (op ⦋0⦌) w) := fun w ↦
    ((InfinityCat.LocalizationExistence.pairEdge e (Edge.id w)).map K).ofEq
      (hv v₀ k₀ h₀ w) (hv v₁ k₁ h₁ w)
  have hη : ∀ w, IsIso (Truncated.HomotopyCategory.homMk (η w).toTruncated) := fun w ↦ by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk (η w)).1
      (InfinityCat.LocalizationExistence.isInvertibleEdge_app K ⟨Edge.InvStruct.ofEq
        (hom := InfinityCat.LocalizationExistence.pairEdge e (Edge.id w))
        { inv := InfinityCat.LocalizationExistence.pairEdge I.inv (Edge.id w)
          homInvId := Edge.CompStruct.ofEq (InfinityCat.LocalizationExistence.pairCompStruct
            I.homInvId (Edge.CompStruct.idCompId w)) rfl rfl rfl
          invHomId := Edge.CompStruct.ofEq (InfinityCat.LocalizationExistence.pairCompStruct
            I.invHomId (Edge.CompStruct.idCompId w)) rfl rfl rfl } rfl⟩)
  refine ⟨NatIso.ofComponents
    (fun c ↦ @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk (η c.as.as).toTruncated) (hη _)) ?_⟩
  intro a b m
  obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ a
  obtain ⟨w', rfl⟩ := exists_hoFunctor_obj_eq _ b
  obtain ⟨q, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  refine InfinityCat.LocalizationExistence.comp_eq_of_edge_eq (p := q.map k₀) (q := η w')
    (r := η w) (s := q.map k₁)
    (p' := (InfinityCat.LocalizationExistence.pairEdge (Edge.id v₀) q).map K)
    (q' := (InfinityCat.LocalizationExistence.pairEdge e (Edge.id w')).map K)
    (r' := (InfinityCat.LocalizationExistence.pairEdge e (Edge.id w)).map K)
    (s' := (InfinityCat.LocalizationExistence.pairEdge (Edge.id v₁) q).map K) ?_ rfl rfl ?_
    (InfinityCat.LocalizationExistence.homMk_square K e q).symm
  · exact (app_const_fst K h₀ ⦋1⦌ q.edge).symm.trans
      (congrArg (fun z ↦ K.app (op ⦋1⦌) (z, q.edge)) (hid v₀))
  · exact (app_const_fst K h₁ ⦋1⦌ q.edge).symm.trans
      (congrArg (fun z ↦ K.app (op ⦋1⦌) (z, q.edge)) (hid v₁))

/-- Restriction along a trivial fibration is an equivalence of homotopy categories of maps into a
quasicategory. -/
theorem isEquivalence_hoFunctor_pre_of_trivialFibrations (hp : SSet.trivialFibrations p)
    (Q : SSet.{u}) [SSet.Quasicategory Q] :
    (hoFunctor.map ((pre p).app Q)).toFunctor.IsEquivalence := by
  have : CategoryTheory.Mono ((⊥ : Y.Subcomplex).ι) := inferInstance
  have := hp _ (MorphismProperty.monomorphisms.infer_property ((⊥ : Y.Subcomplex).ι))
  have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι p (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨H, h₀, h₁, -⟩ := exists_interval_homotopy hp coherentIso_x₀_ne_x₁ (𝟙 X) (p ≫ sq.lift)
    (by rw [Category.assoc, sq.fac_right]; simp)
  obtain ⟨η⟩ := nonempty_iso_hoFunctor_of_edge (intervalRestriction (Q := Q) H)
    (lift_const_intervalRestriction H coherentIso.x₀) (lift_const_intervalRestriction H coherentIso.x₁)
    coherentIso.hom
    (coherentIso.invStructOfEqMapHom (g := 𝟙 coherentIso.{u}) (f := coherentIso.hom) rfl)
  rw [h₀, h₁] at η
  have hcomp : ∀ {A B C : SSet.{u}} (k : A ⟶ B) (l : B ⟶ C),
      (hoFunctor.map ((pre (k ≫ l)).app Q)).toFunctor =
        (hoFunctor.map ((pre l).app Q)).toFunctor ⋙ (hoFunctor.map ((pre k).app Q)).toFunctor :=
    fun k l => by rw [MonoidalClosed.pre_map]; simp
  have hid : ∀ A : SSet.{u}, (hoFunctor.map ((pre (𝟙 A)).app Q)).toFunctor = 𝟭 _ :=
    fun A => by rw [MonoidalClosed.pre_id]; simp
  exact CategoryTheory.Functor.IsEquivalence.mk' (hoFunctor.map ((pre sq.lift).app Q)).toFunctor
    (eqToIso ((hid Y).symm.trans ((congrArg (fun k ↦ (hoFunctor.map ((pre k).app Q)).toFunctor)
      sq.fac_right.symm).trans (hcomp sq.lift p))))
    ((eqToIso (hcomp p sq.lift)).symm ≪≫ η.symm ≪≫ eqToIso (hid X))

end Export
