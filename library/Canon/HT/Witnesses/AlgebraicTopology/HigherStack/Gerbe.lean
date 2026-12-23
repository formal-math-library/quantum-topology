import Canon.AlgebraicTopology.HigherStack.Gerbe
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Connected.TotallyDisconnected

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicTopology.DoldKan

namespace HT.Witnesses.AlgebraicTopology.HigherStack.Gerbe

/-- The presheaf of groups `U ↦ C(U, G)` of continuous `G`-valued functions on `X`. -/
def continuousPresheaf (X : TopCat.{u}) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    X.Presheaf GrpCat.{u} where
  obj U := GrpCat.of C((unop U : Opens X), G)
  map i := GrpCat.ofHom (ContinuousMap.compMonoidHom' ((Opens.toTopCat X).map i.unop).hom)

/-- Underlying `C(-, G)` is Mathlib's sheaf of continuous functions `presheafToTop`. -/
def continuousPresheafForgetIso (X : TopCat.{u}) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    continuousPresheaf X G ⋙ forget GrpCat.{u} ≅ TopCat.presheafToTop X (TopCat.of G) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun f => TopCat.ofHom f
      invFun := fun f => f.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)

theorem continuousPresheaf_isSheaf (X : TopCat.{u}) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    (continuousPresheaf X G).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget GrpCat.{u}) _).2
    (TopCat.Presheaf.isSheaf_of_iso (continuousPresheafForgetIso X G).symm
      (TopCat.sheafToTop (X := X) (TopCat.of G)).property)

/-- The sheaf of groups `U ↦ C(U, G)`. -/
def continuousSheaf (X : TopCat.{u}) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    TopCat.Sheaf GrpCat.{u} X :=
  ⟨continuousPresheaf X G, continuousPresheaf_isSheaf X G⟩

/-- The sheaf of groups `ℤ_{S¹}` on the circle: sections over `U` are the continuous maps
`U → ℤ` (`ℤ` discrete), i.e. the locally constant ones, so this is the constant sheaf `ℤ`,
written multiplicatively. -/
noncomputable def circleIntSheaf : TopCat.Sheaf GrpCat.{0} (TopCat.of Circle) :=
  continuousSheaf (TopCat.of Circle) (Multiplicative ℤ)

/-- The trivial `ℤ`-torsor on the circle: the constant sheaf `ℤ` acting on itself by
translation, `g • s = g * s` on `C(U, ℤ)`. It is the sheaf of sections of the trivial covering
`S¹ × ℤ → S¹`, the standard torsor `F ≃ G` of the definition. -/
noncomputable def circleIntTorsor : Sheaf.Torsor circleIntSheaf where
  sheaf := (sheafCompose _ (forget GrpCat.{0})).obj circleIntSheaf
  smul U g s := g * (id s : circleIntSheaf.obj.obj U)
  one_smul U s := one_mul (id s : circleIntSheaf.obj.obj U)
  mul_smul U g h s := mul_assoc g h (id s : circleIntSheaf.obj.obj U)
  map_smul f g s := map_mul (circleIntSheaf.obj.map f).hom g (id s)
  existsUnique_smul_eq U s t :=
    ⟨(id t : circleIntSheaf.obj.obj U) * (id s : circleIntSheaf.obj.obj U)⁻¹,
      inv_mul_cancel_right (id t : circleIntSheaf.obj.obj U) (id s : circleIntSheaf.obj.obj U),
      fun g hg => @eq_mul_inv_of_mul_eq (circleIntSheaf.obj.obj U) _ g (id t) (id s) hg⟩
  locallyNonempty U :=
    ⟨⊤, GrothendieckTopology.top_mem _ U, fun _ _ _ => ⟨(1 : circleIntSheaf.obj.obj _)⟩⟩

/-- The torsor is not the zero object: the group of global sections `C(S¹, ℤ)` is nontrivial,
and so is the set of global sections of the torsor. -/
theorem circleIntTorsor_nontrivial :
    Nontrivial (circleIntTorsor.sheaf.obj.obj (op ⊤)) :=
  ⟨⟨(ContinuousMap.const _ 1 : C((⊤ : Opens (TopCat.of Circle)), Multiplicative ℤ)),
    (ContinuousMap.const _ (Multiplicative.ofAdd 1) :
      C((⊤ : Opens (TopCat.of Circle)), Multiplicative ℤ)), fun h => by
      have := congrArg (fun f : C((⊤ : Opens (TopCat.of Circle)), Multiplicative ℤ) =>
        f ⟨(1 : Circle), trivial⟩) h
      simpa using congrArg Multiplicative.toAdd this⟩⟩

/-- The constant section `1 ∈ ℤ` of `ℤ_{S¹}` over `U` (written multiplicatively). -/
noncomputable def circleIntOne (U : (Opens (TopCat.of Circle))ᵒᵖ) :
    circleIntSheaf.obj.obj U :=
  (ContinuousMap.const _ (Multiplicative.ofAdd (1 : ℤ)) :
    C((unop U : Opens (TopCat.of Circle)), Multiplicative ℤ))

/-- The automorphism `s ↦ s + 1` of the trivial `ℤ`-torsor on the circle: right translation by
the constant section `1`, which commutes with the left translation action, so it is a morphism
of `ℤ_{S¹}`-torsors (a deck transformation of the trivial covering `S¹ × ℤ → S¹`). -/
noncomputable def circleIntShift :
    Sheaf.Torsor.Hom circleIntTorsor circleIntTorsor where
  hom := ⟨{ app U := TypeCat.ofHom fun s => (id s : circleIntSheaf.obj.obj U) * circleIntOne U
            naturality U V f := by
              ext s
              have h := map_mul (circleIntSheaf.obj.map f).hom
                (id s : circleIntSheaf.obj.obj U) (circleIntOne U)
              exact h }⟩
  map_smul U g s := @mul_assoc (circleIntSheaf.obj.obj U) _ g (id s) (circleIntOne U)

section EilenbergMacLane

variable {C : Type u} [SmallCategory C]

/-- `K(G, n)` acting on itself by addition, `a • s = a + s`, in every simplicial degree: the
band of the trivial `n`-gerbe `K(G, n)`. -/
noncomputable def emAddAction (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SimplicialPresheaf.EilenbergMacLaneAction G n
      (SimplicialPresheaf.eilenbergMacLane G n) where
  act :=
    { app U :=
        { app m := TypeCat.ofHom fun p =>
            (id p.1 : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
              (ComplexShape.down ℕ) n).obj (G.obj U))).obj m) +
              (id p.2 : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
              (ComplexShape.down ℕ) n).obj (G.obj U))).obj m)
          naturality m m' f := by
            ext p
            exact ((Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
              (ComplexShape.down ℕ) n).obj (G.obj U))).map f).hom.map_add p.1 p.2 |>.symm }
      naturality U V f := by
        ext m p
        exact ((Γ₀.map ((HomologicalComplex.single AddCommGrpCat.{u}
              (ComplexShape.down ℕ) n).map (G.map f))).app m).hom.map_add p.1 p.2 |>.symm }
  zero_act U m s := @zero_add ((Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
      (ComplexShape.down ℕ) n).obj (G.obj U))).obj m) _ s
  add_act U m a b s := @add_assoc ((Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
      (ComplexShape.down ℕ) n).obj (G.obj U))).obj m) _ a b s

end EilenbergMacLane

/-- The presheaf of abelian groups `ℤ_{S¹}`, `U ↦ C(U, ℤ)` (`ℤ` discrete): the constant sheaf
`ℤ` on the circle, written additively. -/
noncomputable def circleIntAddPresheaf : (Opens (TopCat.of Circle))ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of C((unop U : Opens (TopCat.of Circle)), ℤ)
  map i := AddCommGrpCat.ofHom
    (ContinuousMap.compAddMonoidHom' ((Opens.toTopCat (TopCat.of Circle)).map i.unop).hom)

/-- The band of the trivial gerbe banded by `ℤ` on the circle: `K(ℤ_{S¹}, 1)` acting on itself
by addition. -/
noncomputable def circleIntEMAction :
    SimplicialPresheaf.EilenbergMacLaneAction circleIntAddPresheaf 1
      (SimplicialPresheaf.eilenbergMacLane circleIntAddPresheaf 1) :=
  emAddAction circleIntAddPresheaf 1

section ZeroGerbe

open Simplicial Topology MonoidalCategory

/-- The unique map `Δ ⟶ ⦋0⦌` of the simplex category. -/
noncomputable abbrev toZero (Δ : SimplexCategory) : Δ ⟶ ⦋0⦌ :=
  SimplexCategory.isTerminalZero.from Δ

/-- The simplicial abelian group `Γ₀(A[0])`. -/
noncomputable abbrev emZeroGroup (A : AddCommGrpCat.{u}) : SimplicialObject AddCommGrpCat.{u} :=
  Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj A)

theorem emZeroGroup_map_comp_map (A : AddCommGrpCat.{u}) (Δ : SimplexCategory) :
    (emZeroGroup A).map (toZero Δ).op ≫
      (emZeroGroup A).map (SimplexCategory.const ⦋0⦌ Δ 0).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, SimplexCategory.isTerminalZero.hom_ext
    (SimplexCategory.const ⦋0⦌ Δ 0 ≫ toZero Δ) (𝟙 _), op_id, CategoryTheory.Functor.map_id]

theorem emZeroGroup_map_comp_map' (A : AddCommGrpCat.{u}) (Δ : SimplexCategory) :
    (emZeroGroup A).map (SimplexCategory.const ⦋0⦌ Δ 0).op ≫
      (emZeroGroup A).map (toZero Δ).op = 𝟙 _ := by
  apply (Γ₀.splitting _).hom_ext'
  rintro ⟨⟨⟨k⟩⟩, e, he⟩
  rcases k with _ | k
  · have : Epi e := he
    have h := Γ₀.Obj.map_epi_on_summand_id
      ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj A) e
    refine (?_ : _ = _).trans (Category.comp_id _).symm
    change ((Γ₀.splitting _).cofan _).inj (SimplicialObject.Splitting.IndexSet.mk e) ≫ _ =
      ((Γ₀.splitting _).cofan _).inj (SimplicialObject.Splitting.IndexSet.mk e)
    rw [← h]
    simp only [← Functor.map_comp, ← op_comp]
    have key : e.op ≫ (toZero Δ ≫ SimplexCategory.const ⦋0⦌ Δ 0).op = e.op := by
      rw [← op_comp, SimplexCategory.isTerminalZero.hom_ext
        ((toZero Δ ≫ SimplexCategory.const ⦋0⦌ Δ 0) ≫ e) e]
    erw [Category.assoc, ← Functor.map_comp, key]
    rfl
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 A (k + 1)
      (by omega)).eq_of_src _ _

/-- `Γ₀(A[0])` is the constant simplicial object on its vertices: the degeneracy
`Γ₀(A[0])_0 ⟶ Γ₀(A[0])_Δ` is an isomorphism in every degree. -/
noncomputable def emZeroGroupIso (A : AddCommGrpCat.{u}) :
    (SimplicialObject.const AddCommGrpCat.{u}).obj ((emZeroGroup A).obj (op ⦋0⦌)) ≅
      emZeroGroup A :=
  NatIso.ofComponents
    (fun Δ => ⟨(emZeroGroup A).map (toZero Δ.unop).op,
      (emZeroGroup A).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op,
      emZeroGroup_map_comp_map A Δ.unop, emZeroGroup_map_comp_map' A Δ.unop⟩)
    (fun {Δ Δ'} θ => by
      change 𝟙 _ ≫ (emZeroGroup A).map (toZero Δ'.unop).op = _
      rw [Category.id_comp, ← Functor.map_comp]
      congr 1
      )

/-- `K(A, 0)` is the constant simplicial set on its vertices. -/
noncomputable def emZeroIso (A : AddCommGrpCat.{u}) :
    SSet.eilenbergMacLane A 0 ≅
      (Functor.const SimplexCategoryᵒᵖ).obj ((SSet.eilenbergMacLane A 0) _⦋0⦌) :=
  Functor.isoWhiskerRight (emZeroGroupIso A).symm (forget AddCommGrpCat.{u}) ≪≫
    Functor.constComp _ _ _

/-- A map from a standard simplex to a constant simplicial set is constant. -/
theorem app_eq_yonedaEquiv_const {S : Type u} {m : ℕ}
    (g : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) (k : SimplexCategoryᵒᵖ)
    (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_const (S : Type u) :
    SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [app_eq_yonedaEquiv_const, app_eq_yonedaEquiv_const] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : S := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := (Functor.const _).obj S) (n := ⦋n + 1⦌)).symm x,
    fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_yonedaEquiv_const (SSet.stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_yonedaEquiv_const, Equiv.apply_symm_apply, key]

/-- Being a Kan complex is invariant under isomorphism. -/
theorem kanComplex_of_iso {Z Z' : SSet.{u}} (e : Z ≅ Z') (h : SSet.KanComplex Z') :
    SSet.KanComplex Z := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have hf' : SSet.horn.IsCompatible (fun j hj => f j hj ≫ e.hom) := by
    obtain _ | n := n
    · trivial
    · rw [SSet.horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, hf j k hj hk hjk, Category.assoc]
  obtain ⟨φ, hφ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex hf'
  exact ⟨φ ≫ e.inv, fun j hj => by rw [← Category.assoc, hφ j hj, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]⟩

/-- `K(A, 0)` is a Kan complex. -/
theorem kanComplex_eilenbergMacLane_zero (A : AddCommGrpCat.{u}) :
    SSet.KanComplex (SSet.eilenbergMacLane A 0) :=
  kanComplex_of_iso (emZeroIso A) (kanComplex_const _)

theorem subsingleton_stdSimplex_zero (m : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj m) :=
  ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The constant simplicial set `S` is the coproduct of copies of `Δ[0]` indexed by `S`. -/
noncomputable def constCofan (S : Type u) : Cofan (fun _ : S => (Δ[0] : SSet.{u})) :=
  Cofan.mk ((Functor.const SimplexCategoryᵒᵖ).obj S) fun s =>
    { app _ := TypeCat.ofHom fun _ => s }

/-- The cofan `constCofan S` is a coproduct. -/
noncomputable def constCofanIsColimit (S : Type u) : IsColimit (constCofan S) :=
  Cofan.IsColimit.mk _
    (fun t => { app m := TypeCat.ofHom fun s => (t.inj s).app m (SSet.stdSimplex.const 0 0 m)
                naturality m m' θ := by
                  ext s
                  have h := ConcreteCategory.congr_hom ((t.inj s).naturality θ)
                    (SSet.stdSimplex.const 0 0 m)
                  change (t.inj s).app m' (SSet.stdSimplex.const 0 0 m') =
                    t.pt.map θ ((t.inj s).app m (SSet.stdSimplex.const 0 0 m))
                  refine Eq.trans ?_ h
                  change _ = (t.inj s).app m' (Δ[0].map θ (SSet.stdSimplex.const 0 0 m))
                  rw [(subsingleton_stdSimplex_zero m').elim (Δ[0].map θ _)
                    (SSet.stdSimplex.const 0 0 m')] })
    (fun t s => by
      ext m x
      change (t.inj s).app m (SSet.stdSimplex.const 0 0 m) = (t.inj s).app m x
      rw [(subsingleton_stdSimplex_zero m).elim x (SSet.stdSimplex.const 0 0 m)])
    (fun t g hg => by
      ext m s
      change g.app m s = (t.inj s).app m (SSet.stdSimplex.const 0 0 m)
      rw [← hg s]
      rfl)

/-- The realisation of `Δ[0]` is a point. -/
theorem subsingleton_toTop_stdSimplex_zero :
    Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
  (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app ⦋0⦌)).injective.subsingleton

/-- The realisation of a constant simplicial set is discrete. -/
theorem discreteTopology_toTop_const (S : Type u) :
    DiscreteTopology (SSet.toTop.obj ((Functor.const SimplexCategoryᵒᵖ).obj S)) := by
  have hc := isColimitCofanMkObjOfIsColimit SSet.toTop _ _ (constCofanIsColimit S)
  let e := hc.coconePointUniqueUpToIso
    (TopCat.sigmaCofanIsColimit.{u, u} (fun _ : S => SSet.toTop.obj (Δ[0] : SSet.{u})))
  have : DiscreteTopology (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
    @Subsingleton.discreteTopology _ _ subsingleton_toTop_stdSimplex_zero
  let _ : DiscreteTopology
      (TopCat.sigmaCofan.{u, u} (fun _ : S => SSet.toTop.obj (Δ[0] : SSet.{u}))).pt :=
    (inferInstance : DiscreteTopology (Σ _ : S, SSet.toTop.obj (Δ[0] : SSet.{u})))
  exact (TopCat.homeoOfIso e).isEmbedding.discreteTopology

/-- In a discrete space every generalised loop of positive dimension is constant. -/
theorem subsingleton_pi_of_discrete {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    (i : ℕ) (hi : 0 < i) (y : Y) : Subsingleton (π_ i Y y) := by
  have hconst : ∀ p : GenLoop (Fin i) Y y, ∀ t, p t = y := by
    intro p t
    have h0 : (fun _ => 0 : Fin i → unitInterval) ∈ Cube.boundary (Fin i) :=
      ⟨⟨0, hi⟩, Or.inl rfl⟩
    have := (isPreconnected_range p.1.continuous).subsingleton ⟨t, rfl⟩
      ⟨(fun _ => 0 : Fin i → unitInterval), rfl⟩
    exact this.trans (p.2 _ h0)
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    rw [GenLoop.ext p q fun t => (hconst p t).trans (hconst q t).symm]⟩

/-- `|K(A, 0)|` is discrete, so its homotopy groups in positive degree vanish. -/
theorem subsingleton_pi_eilenbergMacLane_zero (A : AddCommGrpCat.{u}) (i : ℕ) (hi : 0 < i)
    (x : SSet.toTop.obj (SSet.eilenbergMacLane A 0)) :
    Subsingleton (π_ i (SSet.toTop.obj (SSet.eilenbergMacLane A 0)) x) := by
  have := discreteTopology_toTop_const ((SSet.eilenbergMacLane A 0) _⦋0⦌)
  have : DiscreteTopology (SSet.toTop.obj (SSet.eilenbergMacLane A 0)) :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso (emZeroIso A))).isEmbedding.discreteTopology
  exact subsingleton_pi_of_discrete i hi x

section Replacement

variable {C : Type u} [SmallCategory C]

theorem hocolimReplacement_map_comp {P P' P'' : Cᵒᵖ ⥤ Type u} (α : P ⟶ P') (β : P' ⟶ P'') :
    SimplicialPresheaf.hocolimReplacement.map (α ≫ β) =
      SimplicialPresheaf.hocolimReplacement.map α ≫
        SimplicialPresheaf.hocolimReplacement.map β := rfl

theorem hocolimReplacement_map_id (P : Cᵒᵖ ⥤ Type u) :
    SimplicialPresheaf.hocolimReplacement.map (𝟙 P) = 𝟙 _ := rfl

theorem mapSpacePre_comp {Q Q' Q'' : SimplicialPresheaf C} (g : Q ⟶ Q') (g' : Q' ⟶ Q'')
    (F : SimplicialPresheaf C) :
    SimplicialPresheaf.mapSpacePre (g ≫ g') F =
      SimplicialPresheaf.mapSpacePre g' F ≫ SimplicialPresheaf.mapSpacePre g F := rfl

theorem mapSpacePre_id (Q F : SimplicialPresheaf C) :
    SimplicialPresheaf.mapSpacePre (𝟙 Q) F = 𝟙 _ := rfl

/-- A simplex of Dugger's replacement `Q P` at `V` gives a section `p ∈ P(W)` and `V ⟶ W`. -/
theorem exists_of_hocolimReplacement {P : Cᵒᵖ ⥤ Type u} {V : Cᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (x : ((SimplicialPresheaf.hocolimReplacement P).obj V).obj m) :
    ∃ (W : Cᵒᵖ) (_ : P.obj W), Nonempty (V.unop ⟶ W.unop) :=
  ⟨(x.obj 0).1.unop.1, (x.obj 0).1.unop.2, ⟨(x.obj 0).2⟩⟩

/-- A mapping space into `F` is subsingleton in each degree if `F` is, wherever the source has a
simplex. -/
theorem subsingleton_mapSpace {Q F : SimplicialPresheaf C}
    (h : ∀ V k, Nonempty ((Q.obj V).obj k) → Subsingleton ((F.obj V).obj k))
    (m : SimplexCategoryᵒᵖ) : Subsingleton ((SimplicialPresheaf.mapSpace Q F).obj m) := by
  refine ⟨?_⟩
  change ∀ a b : (Q ⋙ MonoidalCategory.tensorRight (SSet.stdSimplex.obj m.unop)) ⟶ F, a = b
  intro a b
  ext V k ⟨x, y⟩
  exact (h V k ⟨x⟩).elim _ _

/-- The zero section `P ⟶ K(G, n)`. -/
noncomputable def emZeroSection (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (P : SimplicialPresheaf C) : P ⟶ SimplicialPresheaf.eilenbergMacLane G n where
  app U :=
    { app m := TypeCat.ofHom fun _ =>
        (0 : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.down ℕ) n).obj (G.obj U))).obj m)
      naturality m m' f := by
        ext p
        exact ((Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.down ℕ) n).obj (G.obj U))).map f).hom.map_zero.symm }
  naturality U V f := by
    ext m p
    exact ((Γ₀.map ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.down ℕ) n).map (G.map f))).app m).hom.map_zero.symm

theorem nonempty_mapSpace_eilenbergMacLane (Q : SimplicialPresheaf C)
    (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Nonempty ((SimplicialPresheaf.mapSpace Q (SimplicialPresheaf.eilenbergMacLane G n)).obj m) :=
  ⟨emZeroSection G n (Q ⋙ MonoidalCategory.tensorRight (SSet.stdSimplex.obj m.unop))⟩

end Replacement

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K,
        Relation.EqvGen (fun a b : X ⟶ K => Nonempty (SSet.Homotopy a b)) a b →
          Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (SSet.Homotopy a b))
            (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨SSet.RelativeMorphism.Homotopy.precomp hab.some
          (SSet.RelativeMorphism.botEquiv.symm (inv f))
          (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- A map of simplicial sets whose source and target have exactly one simplex in each degree is
an isomorphism. -/
theorem isIso_of_subsingleton {A B : SSet.{u}} (f : A ⟶ B)
    (hA : ∀ m, Subsingleton (A.obj m)) (hA' : ∀ m, Nonempty (A.obj m))
    (hB : ∀ m, Subsingleton (B.obj m)) : IsIso f := by
  have : ∀ m, IsIso (f.app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun _ _ _ => (hA m).elim _ _, fun b => ⟨(hA' m).some, (hB m).elim _ _⟩⟩
  exact NatIso.isIso_of_isIso_app f

/-- `Splitting.IndexSet ⦋0⦌` has exactly one element, the identity. -/
instance : Unique (SimplicialObject.Splitting.IndexSet (op ⦋0⦌)) where
  default := SimplicialObject.Splitting.IndexSet.id _
  uniq A := (SimplicialObject.Splitting.IndexSet.eqId_iff_len_le A).2 (Nat.zero_le _)

/-- `K(A, 0)` has one simplex in each degree when `A` is zero. -/
theorem subsingleton_eilenbergMacLane_zero {A : AddCommGrpCat.{u}} (hA : IsZero A)
    (m : SimplexCategoryᵒᵖ) : Subsingleton ((SSet.eilenbergMacLane A 0).obj m) := by
  have h0 : Subsingleton ((SSet.eilenbergMacLane A 0) _⦋0⦌) :=
    AddCommGrpCat.subsingleton_of_isZero ((hA.of_iso
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 A)).of_iso
        (coproductUniqueIso _))
  have : Subsingleton (((Functor.const SimplexCategoryᵒᵖ).obj
      ((SSet.eilenbergMacLane A 0) _⦋0⦌)).obj m) := h0
  exact ((emZeroIso A).app m).toEquiv.injective.subsingleton

section Site

variable {X : TopCat.{u}}

/-- If every nonempty open `U` has a point all of whose open neighbourhoods contain `U`, every
covering sieve of a nonempty open contains the identity. -/
theorem id_mem_of_generic (hX : ∀ U : Opens X, U ≠ ⊥ → ∃ x ∈ U, ∀ V : Opens X, x ∈ V → U ≤ V)
    {U : Opens X} (hU : U ≠ ⊥) {S : Sieve U} (hS : S ∈ Opens.grothendieckTopology X U) :
    S (𝟙 U) := by
  obtain ⟨x, hx, hgen⟩ := hX U hU
  obtain ⟨V, f, hf, hxV⟩ := hS x hx
  have := S.downward_closed hf (homOfLE (hgen V hxV))
  rwa [Subsingleton.elim (homOfLE (hgen V hxV) ≫ f) (𝟙 U)] at this

/-- Under the same hypothesis, `K(G, 0)` is a sheaf of spaces: the only covering sieves are the
maximal ones and the empty sieve of `∅`, where `K(G(∅), 0)` is a point. -/
theorem isSheafOfSpaces_eilenbergMacLane_zero
    (hX : ∀ U : Opens X, U ≠ ⊥ → ∃ x ∈ U, ∀ V : Opens X, x ∈ V → U ≤ V)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) :
    SimplicialPresheaf.IsSheafOfSpaces (Opens.grothendieckTopology X)
      (SimplicialPresheaf.eilenbergMacLane G.presheaf 0) := by
  refine ⟨fun U => kanComplex_eilenbergMacLane_zero _, fun U S hS => ?_⟩
  by_cases h : S (𝟙 U)
  · obtain rfl := (Sieve.id_mem_iff_eq_top).1 h
    have : IsIso (SimplicialPresheaf.mapSpacePre (SimplicialPresheaf.hocolimReplacement.map
        (⊤ : Sieve U).functorInclusion) (SimplicialPresheaf.eilenbergMacLane G.presheaf 0)) :=
      ⟨⟨SimplicialPresheaf.mapSpacePre (SimplicialPresheaf.hocolimReplacement.map
        (inv (⊤ : Sieve U).functorInclusion)) _, by
          rw [← mapSpacePre_comp, ← hocolimReplacement_map_comp, IsIso.inv_hom_id,
            hocolimReplacement_map_id, mapSpacePre_id], by
          rw [← mapSpacePre_comp, ← hocolimReplacement_map_comp, IsIso.hom_inv_id,
            hocolimReplacement_map_id, mapSpacePre_id]⟩⟩
    exact isWeakEquivalence_of_isIso _
  · have hU : U = ⊥ := by
      by_contra hU
      exact h (id_mem_of_generic hX hU hS)
    subst hU
    refine @isWeakEquivalence_of_isIso _ _ _ (isIso_of_subsingleton _
      (subsingleton_mapSpace ?_) (nonempty_mapSpace_eilenbergMacLane _ _ _)
      (subsingleton_mapSpace ?_))
    · intro V k ⟨x⟩
      obtain ⟨W, p, ⟨a⟩⟩ := exists_of_hocolimReplacement (P := yoneda.obj ⊥) x
      have hV : V.unop = ⊥ := le_bot_iff.1 (a.le.trans p.le)
      exact subsingleton_eilenbergMacLane_zero (G.isTerminalOfEqEmpty hV).isZero k
    · intro V k ⟨x⟩
      obtain ⟨W, p, -⟩ := exists_of_hocolimReplacement (P := S.functor) x
      exact (h (by
        have := S.downward_closed p.2 (homOfLE bot_le : (⊥ : Opens X) ⟶ W.unop)
        rwa [Subsingleton.elim (homOfLE bot_le ≫ p.1) (𝟙 ⊥)] at this)).elim

end Site

section Shear

variable {C : Type u} [SmallCategory C]

/-- Subtraction `K(G, n) × K(G, n) ⟶ K(G, n)`, `(t, s) ↦ t - s`. -/
noncomputable def emSub (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SimplicialPresheaf.eilenbergMacLane G n ⊗ SimplicialPresheaf.eilenbergMacLane G n ⟶
      SimplicialPresheaf.eilenbergMacLane G n where
  app U :=
    { app m := TypeCat.ofHom fun p =>
        (id p.1 : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.down ℕ) n).obj (G.obj U))).obj m) -
          (id p.2 : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.down ℕ) n).obj (G.obj U))).obj m)
      naturality m m' f := by
        ext p
        exact ((Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.down ℕ) n).obj (G.obj U))).map f).hom.map_sub p.1 p.2 |>.symm }
  naturality U V f := by
    ext m p
    exact ((Γ₀.map ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.down ℕ) n).map (G.map f))).app m).hom.map_sub p.1 p.2 |>.symm

/-- The shear map `(a, s) ↦ (a + s, s)` of `K(G, n)` acting on itself is an isomorphism, with
inverse `(t, s) ↦ (t - s, s)`. -/
instance isIso_emAddAction_shear (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    IsIso (emAddAction G n).shear :=
  ⟨⟨CartesianMonoidalCategory.lift (emSub G n) (CartesianMonoidalCategory.snd _ _), by
      ext U m p
      · exact add_sub_cancel_right (G := (Γ₀.obj ((HomologicalComplex.single
          AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj (G.obj U))).obj m) p.1 p.2
      · rfl, by
      ext U m p
      · exact sub_add_cancel (G := (Γ₀.obj ((HomologicalComplex.single
          AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj (G.obj U))).obj m) p.1 p.2
      · rfl⟩⟩

end Shear

end ZeroGerbe

section Sierpinski

open Simplicial Topology MonoidalCategory

/-- The presheaf of abelian groups `U ↦ C(U, A)` of continuous `A`-valued functions on `X`. -/
def continuousAddPresheaf (X : TopCat.{u}) (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of C((unop U : Opens X), A)
  map i := AddCommGrpCat.ofHom
    (ContinuousMap.compAddMonoidHom' ((Opens.toTopCat X).map i.unop).hom)

/-- Underlying `C(-, A)` is Mathlib's sheaf of continuous functions `presheafToTop`. -/
def continuousAddPresheafForgetIso (X : TopCat.{u}) (A : Type u) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] :
    continuousAddPresheaf X A ⋙ forget AddCommGrpCat.{u} ≅
      TopCat.presheafToTop X (TopCat.of A) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun f => TopCat.ofHom f
      invFun := fun f => f.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)

/-- The sheaf of abelian groups `U ↦ C(U, A)`. -/
def continuousAddSheaf (X : TopCat.{u}) (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨continuousAddPresheaf X A,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{u}) _).2
      (TopCat.Presheaf.isSheaf_of_iso (continuousAddPresheafForgetIso X A).symm
        (TopCat.sheafToTop (X := X) (TopCat.of A)).property)⟩

/-- The Sierpiński space `{⊥, ⊤}` (`Prop`, with `{True}` the only nontrivial open). -/
abbrev sierpinski : TopCat.{0} := TopCat.of Prop

/-- Every nonempty open of the Sierpiński space has a point (`False` if it is the whole space,
`True` otherwise) whose open neighbourhoods all contain it. -/
theorem sierpinski_generic (U : Opens sierpinski) (hU : U ≠ ⊥) :
    ∃ x ∈ U, ∀ V : Opens sierpinski, x ∈ V → U ≤ V := by
  have hF : ∀ V : Opens sierpinski, False ∈ V → ∀ y : Prop, y ∈ V := fun V h y => by
    have := V.isOpen.mem_nhds h
    rw [nhds_false, Filter.mem_top] at this
    change y ∈ (V : Set Prop)
    rw [this]
    trivial
  by_cases h : False ∈ U
  · exact ⟨False, h, fun V hV y _ => hF V hV y⟩
  · obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty U).1 hU
    have key : ∀ z : Prop, z ∈ U → z = True := fun z hz => by
      by_cases hz' : z
      · exact eq_true hz'
      · exact absurd (eq_false hz' ▸ hz) h
    refine ⟨True, key y hy ▸ hy, fun V hV z hz => ?_⟩
    exact (key z hz).symm ▸ hV

/-- The sheaf `ℤ` on the Sierpiński space: sections over `U` are the continuous maps `U → ℤ`
(`ℤ` discrete), i.e. the locally constant ones. Every nonempty open is connected, so this is
the constant sheaf `ℤ`. -/
def sierpinskiIntSheaf : TopCat.Sheaf AddCommGrpCat.{0} sierpinski :=
  continuousAddSheaf sierpinski ℤ

/-- The sheaf is not zero: its global sections `C(S, ℤ)` are nontrivial. -/
theorem sierpinskiIntSheaf_nontrivial :
    Nontrivial (sierpinskiIntSheaf.presheaf.obj (op ⊤)) :=
  ⟨⟨(ContinuousMap.const _ 0 : C((⊤ : Opens sierpinski), ℤ)),
    (ContinuousMap.const _ 1 : C((⊤ : Opens sierpinski), ℤ)), fun h => by
      have := congrArg (fun f : C((⊤ : Opens sierpinski), ℤ) => f ⟨True, trivial⟩) h
      simp at this⟩⟩

/-- The trivial `0`-gerbe banded by a sheaf `G` on a space in which every nonempty open has a
point whose open neighbourhoods all contain it: `K(G, 0)` acting on itself by addition. -/
noncomputable def emZeroNGerbe {X : TopCat.{u}}
    (hX : ∀ U : Opens X, U ≠ ⊥ → ∃ x ∈ U, ∀ V : Opens X, x ∈ V → U ≤ V)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) : SimplicialPresheaf.NGerbe 0 G where
  presheaf := SimplicialPresheaf.eilenbergMacLane G.presheaf 0
  band := emAddAction G.presheaf 0
  isNStack := ⟨isSheafOfSpaces_eilenbergMacLane_zero hX G, fun U i hi x =>
    subsingleton_pi_eilenbergMacLane_zero _ i (by exact_mod_cast hi) x⟩
  isWeakEquivalence_shear x := by
    have := isIso_emAddAction_shear G.presheaf 0
    exact isWeakEquivalence_of_isIso _
  nonempty_stalk x := ⟨(TopCat.Presheaf.germ (SimplicialPresheaf.eilenbergMacLane G.presheaf 0)
      ⊤ x trivial).app (op ⦋0⦌)
    (0 : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj
      (G.presheaf.obj (op ⊤)))).obj (op ⦋0⦌))⟩
  subsingleton_homotopyGroup x i hi := absurd hi (Nat.not_lt_zero i)

/-- The trivial `0`-gerbe banded by `ℤ` on the Sierpiński space: the `ℤ`-torsor `K(ℤ, 0)`,
i.e. the sheaf `U ↦ C(U, ℤ)` as a discrete simplicial presheaf, acting on itself by addition.
It is a `0`-stack (objectwise Kan and discrete, satisfying descent), its shear map is an
isomorphism, and every stalk is `ℤ` (nonempty). For `n = 0` an `n`-gerbe is a `G`-torsor. -/
noncomputable def sierpinskiIntGerbe : SimplicialPresheaf.NGerbe 0 sierpinskiIntSheaf :=
  emZeroNGerbe sierpinski_generic sierpinskiIntSheaf

end Sierpinski

section Shift

open Simplicial Topology MonoidalCategory

variable {X : TopCat.{u}} (G : TopCat.Sheaf AddCommGrpCat.{u} X)

/-- The simplicial abelian group `Γ₀(G(U)[0])`. -/
noncomputable abbrev emY (U : (Opens X)ᵒᵖ) : SimplicialObject AddCommGrpCat.{u} :=
  Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj
    (G.presheaf.obj U))

/-- The restriction `Γ₀(G(U)[0]) ⟶ Γ₀(G(V)[0])` along `f : U ⟶ V`. -/
noncomputable abbrev emRes {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) : emY G U ⟶ emY G V :=
  Γ₀.map ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).map
    (G.presheaf.map f))

theorem emRes_comp {U V W : (Opens X)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (m : SimplexCategoryᵒᵖ) :
    (emRes G f).app m ≫ (emRes G g).app m = (emRes G (f ≫ g)).app m := by
  rw [← NatTrans.comp_app]
  simp only [emRes, Functor.map_comp]
  exact (congrArg (fun φ => NatTrans.app φ m) (Γ₀.map_comp _ _)).symm

/-- The section of `K(G, 0)` over `(U, m)` spread out from a vertex `v` of `K(G(X), 0)`. -/
noncomputable def emSpread (v : (emY G (op ⊤)).obj (op ⦋0⦌)) (U : (Opens X)ᵒᵖ)
    (m : SimplexCategoryᵒᵖ) : (emY G U).obj m :=
  ((emY G (op ⊤)).map (toZero m.unop).op ≫ (emRes G (homOfLE le_top).op).app m).hom v

theorem emSpread_map (v : (emY G (op ⊤)).obj (op ⦋0⦌)) (U : (Opens X)ᵒᵖ)
    {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    ((emY G U).map θ).hom (emSpread G v U m) = emSpread G v U m' := by
  have h1 := ((emRes G (homOfLE (le_top (a := U.unop))).op).naturality θ).symm
  have h2 : (emY G (op ⊤)).map (toZero m.unop).op ≫ (emY G (op ⊤)).map θ =
      (emY G (op ⊤)).map (toZero m'.unop).op := by
    rw [← Functor.map_comp]
    congr 1
  change (((emY G (op ⊤)).map (toZero m.unop).op ≫ (emRes G (homOfLE le_top).op).app m) ≫
    (emY G U).map θ).hom v = _
  rw [Category.assoc, h1, ← Category.assoc, h2]
  rfl

theorem emSpread_res (v : (emY G (op ⊤)).obj (op ⦋0⦌)) {U V : (Opens X)ᵒᵖ} (f : U ⟶ V)
    (m : SimplexCategoryᵒᵖ) :
    ((emRes G f).app m).hom (emSpread G v U m) = emSpread G v V m := by
  change (((emY G (op ⊤)).map (toZero m.unop).op ≫ (emRes G (homOfLE le_top).op).app m) ≫
    (emRes G f).app m).hom v = _
  rw [Category.assoc, emRes_comp]
  rfl

/-- Translation `s ↦ v + s` of `K(G, 0)` by the global section spread out from a vertex `v`. -/
noncomputable def emShift (v : (emY G (op ⊤)).obj (op ⦋0⦌)) :
    SimplicialPresheaf.eilenbergMacLane G.presheaf 0 ⟶
      SimplicialPresheaf.eilenbergMacLane G.presheaf 0 where
  app U :=
    { app m := TypeCat.ofHom fun s => emSpread G v U m + (id s : (emY G U).obj m)
      naturality m m' θ := by
        ext s
        have h := ((emY G U).map θ).hom.map_add (emSpread G v U m) (id s : (emY G U).obj m)
        rw [emSpread_map] at h
        exact h.symm }
  naturality U V f := by
    ext m s
    have h := ((emRes G f).app m).hom.map_add (emSpread G v U m) (id s : (emY G U).obj m)
    rw [emSpread_res] at h
    exact h.symm

/-- Translation by a global section preserves the band `K(G, 0) × K(G, 0) ⟶ K(G, 0)`. -/
noncomputable def emZeroNGerbeShift {X : TopCat.{u}}
    (hX : ∀ U : Opens X, U ≠ ⊥ → ∃ x ∈ U, ∀ V : Opens X, x ∈ V → U ≤ V)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) (v : (emY G (op ⊤)).obj (op ⦋0⦌)) :
    SimplicialPresheaf.NGerbe.Hom (emZeroNGerbe hX G) (emZeroNGerbe hX G) where
  hom := emShift G v
  comm := by
    ext U m p
    exact add_left_comm (G := (emY G U).obj m) _ _ _

/-- The vertices of `Γ₀(A[0])` are `A`. -/
noncomputable def emVertexIso (A : AddCommGrpCat.{u}) :
    (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj A)).obj
        (op ⦋0⦌) ≅ A :=
  coproductUniqueIso _ ≪≫ HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 A

/-- The vertex `1 ∈ ℤ = K(C(S, ℤ), 0)_0` of the global sections over the Sierpiński space. -/
noncomputable def sierpinskiIntOne : (emY sierpinskiIntSheaf (op ⊤)).obj (op ⦋0⦌) :=
  (emVertexIso (sierpinskiIntSheaf.presheaf.obj (op ⊤))).inv.hom
    (ContinuousMap.const _ 1 : C((⊤ : Opens sierpinski), ℤ))

/-- The vertex `sierpinskiIntOne` is not zero, so `sierpinskiIntGerbeShift` is not the
identity. -/
theorem sierpinskiIntOne_ne_zero : sierpinskiIntOne ≠ 0 := fun h => by
  have := congrArg (emVertexIso (sierpinskiIntSheaf.presheaf.obj (op ⊤))).hom.hom h
  have key : (emVertexIso (sierpinskiIntSheaf.presheaf.obj (op ⊤))).hom.hom
      ((emVertexIso (sierpinskiIntSheaf.presheaf.obj (op ⊤))).inv.hom
        (ContinuousMap.const _ 1 : C((⊤ : Opens sierpinski), ℤ))) =
      (ContinuousMap.const _ 1 : C((⊤ : Opens sierpinski), ℤ)) :=
    congrArg (fun φ => AddCommGrpCat.Hom.hom φ
      (ContinuousMap.const _ 1 : C((⊤ : Opens sierpinski), ℤ)))
      (emVertexIso (sierpinskiIntSheaf.presheaf.obj (op ⊤))).inv_hom_id
  simp only [sierpinskiIntOne, map_zero] at this
  rw [key] at this
  have := congrArg (fun f : C((⊤ : Opens sierpinski), ℤ) => f ⟨True, trivial⟩) this
  exact one_ne_zero (this.trans (ContinuousMap.zero_apply _))

/-- The automorphism `s ↦ s + 1` of the trivial `0`-gerbe banded by `ℤ` on the Sierpiński space:
translation by the constant global section `1`, which commutes with the band (the action by
addition), so it is a band-preserving morphism of `0`-gerbes — the deck transformation of the
trivial `ℤ`-torsor. -/
noncomputable def sierpinskiIntGerbeShift :
    SimplicialPresheaf.NGerbe.Hom sierpinskiIntGerbe sierpinskiIntGerbe :=
  emZeroNGerbeShift sierpinski_generic sierpinskiIntSheaf sierpinskiIntOne

end Shift

end HT.Witnesses.AlgebraicTopology.HigherStack.Gerbe
