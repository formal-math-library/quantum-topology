import Canon.AlgebraicTopology.Quasicategory.Presentable.Cofree

universe u

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed Simplicial
open CartesianMonoidalCategory

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)ᵒᵖ" => nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ

namespace CofreeSanity

open EInfinityRingSpace SSet

variable {P : Operad.EInfinityPair.{u}}

/-- The zero ideal is an ideal of definition of an `E∞`-ring regarded as a discrete adic
`E∞`-ring (a discrete ring sits in `CAlg^ad` with `(0)` as ideal of definition). -/
theorem discreteAdic_isIdealOfDefinition_bot (A : EInfinityRingSpace P) (R : A.Pi0Ring) :
    IsIdealOfDefinition (⊥ : Ideal (A.discreteAdic R).pi0.ring) := by
  have : DiscreteTopology (A.discreteAdic R).pi0.ring := ⟨rfl⟩
  have : IsTopologicalRing (A.discreteAdic R).pi0.ring := {}
  exact ⟨Submodule.fg_bot, is_bot_adic_iff.2 inferInstance⟩

/-- A discrete adic `E∞`-ring has no nontrivial ideal of definition: every ideal of
definition is nilpotent. -/
theorem discreteAdic_exists_pow_eq_bot (A : EInfinityRingSpace P) (R : A.Pi0Ring)
    (I : Ideal (A.discreteAdic R).pi0.ring) (hI : IsIdealOfDefinition I) : ∃ n : ℕ, I ^ n = ⊥ := by
  have : DiscreteTopology (A.discreteAdic R).pi0.ring := ⟨rfl⟩
  have h0 : ({0} : Set (A.discreteAdic R).pi0.ring) ∈ @nhds _ I.adicTopology 0 := by
    have h : IsAdic I := hI.2
    unfold IsAdic at h
    rw [← h]
    exact (isOpen_discrete _).mem_nhds rfl
  obtain ⟨n, -, hn⟩ := (Ideal.hasBasis_nhds_zero_adic I).mem_iff.1 h0
  exact ⟨n, eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 (hn hx)⟩

/-- Non-instance: for `π₀A ≠ 0` the unit ideal is not an ideal of definition of the discrete
adic `E∞`-ring (its topology is not the indiscrete one). -/
theorem discreteAdic_not_isIdealOfDefinition_top (A : EInfinityRingSpace P) (R : A.Pi0Ring)
    [Nontrivial R.ring] : ¬ IsIdealOfDefinition (⊤ : Ideal (A.discreteAdic R).pi0.ring) := by
  intro h
  obtain ⟨n, hn⟩ := discreteAdic_exists_pow_eq_bot A R ⊤ h
  rw [Ideal.top_pow] at hn
  exact top_ne_bot (α := Ideal R.ring) hn

/-- Characterisation (fullness): the maps `A → B` of discrete adic `E∞`-rings are exactly the
maps of `E∞`-rings. -/
theorem discreteAdic_hom_bijective {A B : EInfinityRingSpace P} (R : A.Pi0Ring) (S : B.Pi0Ring) :
    Function.Bijective fun g : (A.discreteAdic R).Hom (B.discreteAdic S) => g.1 :=
  ⟨fun _ _ e => Subtype.ext e, fun f => ⟨f.discreteAdic R S, rfl⟩⟩

/-- Evaluating a vertex `F` of `Fun(K, C)` at `k` is the value of the map `F` at `k`. -/
theorem const_comp_evalAt {K C : SSet.{u}} (F : ((ihom K).obj C) _⦋0⦌) (k : K _⦋0⦌) :
    const (X := Δ[0]) F ≫ evalAt C k = const (X := Δ[0]) k ≫ homOfVertex F := by
  simp only [evalAt, homOfVertex, yonedaEquiv_symm_zero, comp_lift_assoc, comp_const,
    Category.comp_id, uncurry_eq, lift_whiskerLeft_assoc]

variable {E : SSet.{u}}

/-- Agreement: the forgetful functor `cCAlg(C) → C` sends a coalgebra object, a section `A` of
`q`, to its value `A⟨1⟩` at `⟨1⟩` (not at the unit vertex `⟨0⟩`). -/
theorem commCoalgebraForget_eq_value_one (q : E ⟶ N(Fin∗)ᵒᵖ)
    (v : (commCoalgebraObjects q : SSet.{u}) _⦋0⦌) :
    const (X := Δ[0]) v ≫ commCoalgebraForget q ≫ pullback.fst _ _ =
      const (X := Δ[0]) (nerveEquiv.symm (op (AsSmall.up.obj
        (show FinBasedSet.Skel from (1 : ℕ))))) ≫
        homOfVertex (((commCoalgebraObjects q).ι ≫ pullback.fst _ _).app _ v) := by
  have := const_comp_evalAt (((commCoalgebraObjects q).ι ≫ pullback.fst _ _).app _ v)
    finBasedOneVertex
  rw [← const_comp (X := Δ[0]) v ((commCoalgebraObjects q).ι ≫ pullback.fst _ _)] at this
  simp only [commCoalgebraForget, pullback.lift_fst, Category.assoc] at this ⊢
  exact this

/-- Characterisation: a cofree coalgebra functor exhibits the forgetful functor `cCAlg(C) → C`
as a left adjoint (`V` is its right adjoint, not its left adjoint). -/
theorem commCoalgebraForget_isLeftAdjoint (q : E ⟶ N(Fin∗)ᵒᵖ) [InnerFibration q]
    [(commCoalgebraObjects q : SSet.{u}).Quasicategory] (V : CofreeCoalgebraFunctor q) :
    Bicategory.IsLeftAdjoint (commCoalgebraForgetQCat q) :=
  .mk V.adj

/-- The identity of `N(Fin∗)ᵒᵖ` is an inner fibration. -/
instance innerFibration_id : InnerFibration (𝟙 N(Fin∗)ᵒᵖ) := ⟨innerFibrations.id_mem _⟩

/-- Every edge is Cartesian for an identity map (a horn over `τ` extends by `τ`). -/
theorem isCartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The ∞-category of sections of `𝟙 N(Fin∗)ᵒᵖ`, the fibre of
`Fun(N(Fin∗)ᵒᵖ, 𝟙)` over the identity, is terminal. -/
def isTerminalSectionsId :
    IsTerminal (fiber ((ihom N(Fin∗)ᵒᵖ).map (𝟙 N(Fin∗)ᵒᵖ)) (diagramVertex (𝟙 N(Fin∗)ᵒᵖ))) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd _ _)).symm

/-- For `q = 𝟙` every section is a coalgebra object. -/
theorem top_le_commCoalgebraObjects_id : ⊤ ≤ commCoalgebraObjects (𝟙 N(Fin∗)ᵒᵖ) :=
  fun _ _ _ _ _ _ => isCartesianEdge_id _

/-- `cCAlg(Δ[0])` is terminal, `≅ Δ[0]`. -/
def isTerminalCommCoalgebraObjectsId :
    IsTerminal (commCoalgebraObjects (𝟙 N(Fin∗)ᵒᵖ) : SSet.{u}) :=
  IsTerminal.ofUniqueHom
    (fun K => Subcomplex.lift (isTerminalSectionsId.from K)
      (le_top.trans top_le_commCoalgebraObjects_id))
    (fun _ _ => (cancel_mono (commCoalgebraObjects _).ι).1 (isTerminalSectionsId.hom_ext _ _))

/-- `cCAlg(Δ[0])` is a quasi-category. -/
instance quasicategory_commCoalgebraObjects_id :
    (commCoalgebraObjects (𝟙 N(Fin∗)ᵒᵖ) : SSet.{u}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) isTerminalCommCoalgebraObjectsId).2
    ⟨innerFibrations.id_mem _⟩

/-- The fibre `C = Δ[0]` of `𝟙 N(Fin∗)ᵒᵖ` over `⟨1⟩` is terminal. -/
def isTerminalFiberId : IsTerminal (fiber (𝟙 N(Fin∗)ᵒᵖ) finBasedOneVertex) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd _ _)).symm

/-- Degenerate case: for the unit symmetric monoidal ∞-category `C = Δ[0]` (presented by
`q = 𝟙 N(Fin∗)ᵒᵖ`) the forgetful functor `cCAlg(C) → C` is an equivalence, and a cofree coalgebra
functor exists (its inverse). -/
theorem nonempty_cofreeCoalgebraFunctor_id :
    Nonempty (CofreeCoalgebraFunctor (𝟙 N(Fin∗)ᵒᵖ)) := by
  let g : fiberQCat (𝟙 N(Fin∗)ᵒᵖ) finBasedOneVertex ⟶
      ⟨commCoalgebraObjects (𝟙 N(Fin∗)ᵒᵖ), inferInstance⟩ :=
    ObjectProperty.homMk (isTerminalCommCoalgebraObjectsId.from _)
  have h₁ : 𝟙 _ = commCoalgebraForgetQCat (𝟙 N(Fin∗)ᵒᵖ) ≫ g :=
    ObjectProperty.hom_ext _ (isTerminalCommCoalgebraObjectsId.hom_ext _ _)
  have h₂ : g ≫ commCoalgebraForgetQCat (𝟙 N(Fin∗)ᵒᵖ) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (isTerminalFiberId.hom_ext _ _)
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso h₁) (eqToIso h₂)
  exact ⟨⟨g, ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩

end CofreeSanity
