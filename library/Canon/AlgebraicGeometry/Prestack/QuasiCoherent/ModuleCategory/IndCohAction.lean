import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.ModuleCategory

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

namespace AlgebraicGeometry

variable {V : SSet.{u + 1}} {μ : V.MonoidalData}

/-- The dualizing sheaves `ω_S ∈ QC^!(S)`: two-sided units of `⊗^!` (invertible `ω_S ⊗^! M → M` and
`M ⊗^! ω_S → M`), strictly stable under `f^!`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.1.1, unnumbered.
Catalogue: rt-not-tensor-product-qc-qc-module-structure-qc. -/
structure AffineIndCoh.DualizingSheaf {C : Type (u + 1)} [Category.{u} C] [HasBinaryProducts C]
    (D : AffineIndCoh.{w} C V μ) where
  /-- `ω_S`. -/
  omega (S : C) : (D.cat S).carrier _⦋0⦌
  shriek_omega {S T : C} (f : S ⟶ T) : (D.shriek f).app _ (omega T) = omega S
  /-- The left unit constraint `ω_S ⊗^! M → M`. -/
  unitor (S : C) : SSet.Homotopy (lift (const (omega S)) (𝟙 _) ≫ D.tensorShriek S) (𝟙 _)
  unitor_invertible (S : C) : (unitor S).ComponentwiseInvertible
  /-- The right unit constraint `M ⊗^! ω_S → M`. -/
  unitor_right (S : C) : SSet.Homotopy (lift (𝟙 _) (const (omega S)) ≫ D.tensorShriek S) (𝟙 _)
  unitor_right_invertible (S : C) : (unitor_right S).ComponentwiseInvertible

/-- `ω_Y ∈ QC^!(Y)`, the family of the `ω_S`: `y^! ω_Y = ω_S`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.1.1, unnumbered.
Catalogue: rt-not-tensor-product-qc-qc-module-structure-qc. -/
def AffineIndCoh.DualizingSheaf.onPrestack {C : Type (u + 1)} [Category.{u} C]
    [HasBinaryProducts C] {D : AffineIndCoh.{w} C V μ} (ω : D.DualizingSheaf)
    (Y : Cᵒᵖ ⥤ Type u) : D.qcohShriek Y _⦋0⦌ :=
  ⟨{ app i := const (ω.omega i.1.unop)
     naturality _ _ u := (comp_const _ _).trans ((congrArg const
       (ω.shriek_omega u.1.unop).symm).trans (const_comp _ _).symm) },
    fun i _ _ => ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ =>
      ((D.diagram Y).obj i).map f.op (ω.omega i.1.unop)) (Subsingleton.elim _ _))⟩⟩

/-- The `(QC, ⊗)`-module structure on `QC^!`, on affine test schemes: a left action
`QCoh(S) × QC^!(S) → QC^!(S)`, `(F, M) ↦ F ⊗ M`, of `(QCoh(S), ⊗)` with invertible associativity
and unit constraints, `V`-bilinear (`DGCat.IsBilinear`: continuous in each variable, with an
invertible balancing `(v · F) ⊗ M ≃ F ⊗ (v · M)`), so that `QC^!(S)` is a `QCoh(S)`-module in
`DGCat`, with `f^!(F ⊗ M) = f^*F ⊗ f^!M` strictly.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered (cited as
[GR17, II.6]).
Catalogue: rt-def-qc-module-category. -/
structure AffineQCohAction (Q : AffineQCoh.{w} V μ)
    (D : AffineIndCoh.{w} AffineScheme.{u} V μ) where
  /-- The action `(F, M) ↦ F ⊗ M` with its constraints. -/
  action (S : AffineScheme.{u}) : (Q.monoidal S).LeftAction (D.cat S).carrier
  bilinear (S : AffineScheme.{u}) : (Q.modules S).cat.IsBilinear (D.cat S) (action S).act
  shriek_act {S T : AffineScheme.{u}} (f : S ⟶ T) :
    (action T).act ≫ D.shriek f = (Q.pullback f ⊗ₘ D.shriek f) ≫ (action S).act

namespace AffineQCohAction

variable {Q : AffineQCoh.{w} V μ} {D : AffineIndCoh.{w} AffineScheme.{u} V μ}
  (A : AffineQCohAction Q D) (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The action `QC(Y) × QC^!(Y) → QC^!(Y)` of `(QC(Y), ⊗)`, pointwise: `(F ⊗ M)_S = F_S ⊗ M_S`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered (cited as
[GR17, II.6]).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.1.1, unnumbered.
Catalogue: rt-def-qc-module-category. -/
def act : Q.qcoh Y ⊗ D.qcohShriek Y ⟶ D.qcohShriek Y where
  app n := ↾fun p => ⟨
    { app i := lift (p.1.1.app i) (p.2.1.app i) ≫ (A.action i.1.unop).act
      naturality i j u := (comp_lift_assoc _ _ _ _).trans <| (congrArg₂ (fun c d => lift c d ≫ _)
        (p.1.1.naturality u) (p.2.1.naturality u)).trans <| (lift_map_assoc _ _ _ _ _).symm.trans
        ((congrArg (lift _ _ ≫ ·) (A.shriek_act u.1.unop).symm).trans
          (Category.assoc _ _ _).symm) },
    fun i x e => ⟨(((p.1.2 i x e).some.prod (p.2.2 i x e).some).map
      (A.action i.1.unop).act).ofEq rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.ext_apply fun p => Subtype.ext <| NatTrans.ext <|
    funext fun i => by
      change lift (_ ≫ p.1.1.app i) (_ ≫ p.2.1.app i) ≫ _ =
        _ ≫ lift (p.1.1.app i) (p.2.1.app i) ≫ _
      exact (comp_lift_assoc _ _ _ _).symm

/-- `Υ_Y : QC(Y) → QC^!(Y)`, `F ↦ F ⊗ ω_Y`, acting on the dualizing sheaf.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered.
Catalogue: rt-con-functor-x-qc-qc-2. -/
def upsilon (ω : D.DualizingSheaf) : Q.qcoh Y ⟶ D.qcohShriek Y :=
  lift (𝟙 _) (const (ω.onPrestack Y)) ≫ A.act Y

end AffineQCohAction

end AlgebraicGeometry

end
