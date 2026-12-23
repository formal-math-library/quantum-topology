import Canon.Lemmas.SSet.HornStdSimplex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  Opposite SSet SSet.HornStdSimplex

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

/-- `Δ[n]` is a quasi-category (it is isomorphic to the nerve of `Fin (n + 1)`). -/
instance quasicategory_stdSimplex (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{u} n).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve.{u} n).inv, by rw [← Category.assoc, ← hσ, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩

/-- The projection `Q ⊗ X ⟶ X` away from a quasi-category `Q` is an inner fibration. -/
instance innerFibration_snd (Q X : SSet.{u}) [Quasicategory Q] : InnerFibration (snd Q X) := by
  have hQ := mem_innerFibrations (terminal.from Q)
  refine ⟨fun A B i hi => ⟨fun {a b} sq => ?_⟩⟩
  have := hQ i hi
  have sq' : CommSq (a ≫ fst Q X) i (terminal.from Q) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨⟨l⟩⟩ := HasLiftingProperty.sq_hasLift sq'
  exact ⟨⟨{ l := lift l.l b
            fac_left := by
              refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
              · rw [Category.assoc, lift_fst, l.fac_left]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

/-- The vertex `k` of `Δ[1]`. -/
noncomputable abbrev vtx (k : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k

/-- The nondegenerate edge `0 ⟶ 1` of `Δ[1]`. -/
noncomputable def edge01 : Edge (vtx.{u} 0) (vtx.{u} 1) :=
  Edge.mk (stdSimplex.edge 1 0 1 (Fin.zero_le _))
    (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- The projection `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` onto the second factor, the base. -/
noncomputable abbrev proj : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] := snd _ _

/-- The edge `0 ⟶ 1`, as a map `Δ[1] ⟶ Δ[1]`, sends the vertex `k` to `k`. -/
theorem const_comp_edge01 {K : SSet.{u}} (k : Fin 2) :
    const (X := K) (stdSimplex.obj₀Equiv.symm k) ≫ yonedaEquiv.symm edge01.{u}.edge =
      const (vtx k) := by
  rw [const_comp]
  exact congrArg _ (stdSimplex.ext _ _ fun i => by fin_cases i; fin_cases k <;> rfl)

/-- The inclusion of the fiber over `x` is `(c, x)` on its `Δ[1]`-coordinate `c`. -/
theorem fiber_fst_eq (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    pullback.fst proj.{u} (const (X := Δ[0]) x) = lift (pullback.fst _ _ ≫ fst _ _) (const x) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst]
  · rw [lift_snd]
    exact pullback.condition

/-- The identification of the fibers over `x` and `y`: keep the `Δ[1]`-coordinate. -/
noncomputable def transport (x y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    fiber proj.{u} x ⟶ fiber proj.{u} y :=
  pullback.lift (lift (pullback.fst _ _ ≫ fst _ _) (const y)) (pullback.snd _ _)
    (by rw [lift_snd]; rfl)

theorem transport_fst (x y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    transport x y ≫ pullback.fst _ _ = lift (pullback.fst _ _ ≫ fst _ _) (const y) :=
  pullback.lift_fst _ _ _

theorem transport_transport (x y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    transport x y ≫ transport y x = 𝟙 _ := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, transport_fst, Category.id_comp, comp_lift, ← Category.assoc,
    transport_fst, lift_fst, comp_const]
  exact (fiber_fst_eq x).symm

/-- The (co)Cartesian transport homotopy `(c, t) ↦ (c, f t)` on the fiber over `x`. -/
noncomputable def transportHomotopy (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    fiber proj.{u} x ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] :=
  lift (fst _ _ ≫ pullback.fst _ _ ≫ fst _ _) (snd _ _ ≫ yonedaEquiv.symm edge01.{u}.edge)

theorem transportHomotopy_at (x : (Δ[1] : SSet.{u}) _⦋0⦌) (k : Fin 2) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm k)) ≫ transportHomotopy x =
      lift (pullback.fst _ _ ≫ fst _ _) (const (vtx k)) := by
  rw [transportHomotopy, comp_lift, ← Category.assoc, lift_fst, Category.id_comp,
    ← Category.assoc, lift_snd, const_comp_edge01]

theorem transportHomotopy_degenerate (x : (Δ[1] : SSet.{u}) _⦋0⦌) (c : (fiber proj x) _⦋0⦌) :
    (fst (Δ[1] : SSet.{u}) Δ[1]).app _
        (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ transportHomotopy x)) 0 =
      (fst (Δ[1] : SSet.{u}) Δ[1]).app _
        (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ transportHomotopy x)) 1 := by
  rw [← yonedaEquiv_comp, transportHomotopy, Category.assoc, lift_fst, ← Category.assoc, lift_fst,
    const_comp]
  rfl

/-- The pushforward–pullback adjunction `f_! ⊣ f^*` of the product bifibration
`snd : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` along the edge `f : 0 ⟶ 1`: both fibers are the walking arrow `Δ[1]`,
the transports `(c, t) ↦ (c, f t)` consist of the (co)Cartesian edges `(id_c, f)`, and `f_!`,
`f^*` are mutually inverse identifications of the fibers, an adjoint equivalence in `SSet.QCat`.
Catalogue: ht-not-adjunction-between-pushforward-and-pullback-functors-f-f-of. -/
noncomputable def fiberAdjunction : FiberAdjunction proj.{u} edge01.{u} where
  push := ObjectProperty.homMk (transport _ _)
  pull := ObjectProperty.homMk (transport _ _)
  pushHomotopy := transportHomotopy _
  pushHomotopy_over := lift_snd _ _
  pushHomotopy_zero := by
    rw [transportHomotopy_at]
    exact (fiber_fst_eq _).symm
  pushHomotopy_one := by
    rw [transportHomotopy_at]
    exact (transport_fst _ _).symm
  pushHomotopy_cocartesian c := isCocartesianEdge_snd _ (transportHomotopy_degenerate _ c)
  pullHomotopy := transportHomotopy _
  pullHomotopy_over := lift_snd _ _
  pullHomotopy_zero := by
    rw [transportHomotopy_at]
    exact (transport_fst _ _).symm
  pullHomotopy_one := by
    rw [transportHomotopy_at]
    exact (fiber_fst_eq _).symm
  pullHomotopy_cartesian d := isCartesianEdge_snd _ (transportHomotopy_degenerate _ d)
  adj :=
    let e := Bicategory.Equivalence.mkOfAdjointifyCounit
      (eqToIso (ObjectProperty.hom_ext _ (transport_transport _ _)).symm)
      (eqToIso (ObjectProperty.hom_ext _ (transport_transport _ _)))
    { unit := e.unit.hom
      counit := e.counit.hom
      left_triangle := e.left_triangle_hom
      right_triangle := e.right_triangle_hom }
  unit_transport := by
    obtain ⟨P, hP⟩ := exists_isHomotopyClass (𝟙 (fiberQCat proj.{u} (vtx 0)))
      (ObjectProperty.homMk (transport (vtx 0) (vtx 1)) :
        fiberQCat proj.{u} (vtx 0) ⟶ fiberQCat proj.{u} (vtx 1))
      (overEdgeSrc _ _) (overEdgeTgt _ _) _
      (overEdgeLift_zero _ _ (transportHomotopy (vtx 0)) (lift_snd _ _) _
        (by rw [transportHomotopy_at]; exact (fiber_fst_eq _).symm))
      (overEdgeLift_one _ _ (transportHomotopy (vtx 0)) (lift_snd _ _) _
        (by rw [transportHomotopy_at]; exact (transport_fst _ _).symm))
    obtain ⟨Q, hQ⟩ := exists_isHomotopyClass
      (ObjectProperty.homMk (transport (vtx 1) (vtx 0)) :
        fiberQCat proj.{u} (vtx 1) ⟶ fiberQCat proj.{u} (vtx 0))
      (𝟙 (fiberQCat proj.{u} (vtx 1)))
      (overEdgeSrc _ _) (overEdgeTgt _ _) _
      (overEdgeLift_zero _ _ (transportHomotopy (vtx 1)) (lift_snd _ _) _
        (by rw [transportHomotopy_at]; exact (transport_fst _ _).symm))
      (overEdgeLift_one _ _ (transportHomotopy (vtx 1)) (lift_snd _ _) _
        (by rw [transportHomotopy_at]; exact (fiber_fst_eq _).symm))
    refine ⟨P, Q, hP, hQ, hP.eq ?_⟩
    dsimp only [Bicategory.Equivalence.mkOfAdjointifyCounit]
    erw [eqToIso.hom, base_eqToHom, eqToHom_map]
    have hw : transportHomotopy (vtx 0) =
        transport (vtx 0) (vtx 1) ▷ Δ[1] ≫ transportHomotopy.{u} (vtx 1) := by
      rw [transportHomotopy, transportHomotopy, comp_lift, whiskerRight_snd_assoc]
      congr 1
      rw [whiskerRight_fst_assoc, ← Category.assoc (transport _ _), transport_fst, lift_fst]
    rw [overEdgeLift_whisker _ _ _ (transportHomotopy (vtx 1)) (lift_snd _ _)
      (transportHomotopy (vtx 0)) (lift_snd _ _) hw]
    exact (hQ.hoPre _).eqToHom_comp _

end HT.Witnesses.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

