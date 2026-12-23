import Canon.AlgebraicGeometry.FormalLieVariety.Basic
import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Functor.OfSequence

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The zero section `0 : S → G` of a presheaf of abelian groups `G` on schemes over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group. -/
def zeroSection (G : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    yoneda.obj (Over.mk (𝟙 S)) ⟶ G ⋙ CategoryTheory.forget AddCommGrpCat where
  app U := TypeCat.ofHom fun _ => (0 : G.obj U)
  naturality U V f := by
    ext
    exact (map_zero (G.map f).hom).symm

variable (S) in
/-- A formal group over `S`: an fpqc sheaf of abelian groups `G` on schemes over `S` such that
`(G, 0)` is a formal Lie variety and `ω_G = ω_0` is locally free of rank `1`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.2, prose.
Catalogue: ht-def-formal-group. -/
structure FormalGroup where
  /-- The sheaf of abelian groups `G`. -/
  sheaf : Sheaf (Scheme.fpqcTopology.over S) AddCommGrpCat.{u}
  /-- `(G, 0)` is a formal Lie variety over `S`. -/
  isFormalLieVariety : IsFormalLieVariety (zeroSection sheaf.obj)
  /-- `ω_G` is locally free of rank `1`, computed from any representation of `G₁`. -/
  conormal_rank_one {T : Over S}
    (r : ((Subfunctor.range (zeroSection sheaf.obj)).infinitesimalNeighborhood
      1).toFunctor.RepresentableBy T) (s : Over.mk (𝟙 S) ⟶ T)
    (hs : (r.homEquiv s).1 = (zeroSection sheaf.obj).app _ (𝟙 _)) :
    (conormalSheafOfSection _ r s hs).IsLocallyFreeOfRank 1

/-- `π : X → S` with section `e` is an `n`-germ of a formal Lie variety: `π` is affine, `e` a
closed immersion, (1) `X = Inf^n_S(X)`, (2) `ω_e` locally free of finite rank, (3)
`Sym(ω_e)/J^{n+1} ≅ gr_*(X)`, as local coordinates `X = Spec A[x₁, …, x_t]/(x)^{n+1}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.24.
Catalogue: ht-def-n-germ-of-a-formal-lie-variety. -/
structure Hom.IsFormalLieGerm {X : Scheme.{u}} (π : X ⟶ S) (e : S ⟶ X) (n : ℕ) : Prop where
  section_comp : e ≫ π = 𝟙 S
  isAffineHom : IsAffineHom π
  isClosedImmersion : IsClosedImmersion e
  ker_pow_eq_bot : e.ker ^ (n + 1) = ⊥
  isLocallyFree : SheafOfModules.IsLocallyFree (R := S.ringCatSheaf) e.conormalSheaf
  isFiniteType : SheafOfModules.IsFiniteType (R := S.ringCatSheaf) e.conormalSheaf
  hasLocalCoordinates : e.HasLocalCoordinates π n

/-- `Inf^n_S(X ×_S X)`: the `n`-th infinitesimal neighbourhood of `(e, e) : S → X ×_S X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.24.
Catalogue: ht-def-n-bud-of-a-formal-group-law. -/
noncomputable abbrev Hom.pairNbhd {X : Scheme.{u}} (π : X ⟶ S) (e : S ⟶ X) (n : ℕ) :
    Scheme.{u} :=
  (pullback.lift e e rfl : S ⟶ pullback π π).infinitesimalNeighborhood n

/-- The closed immersion `ι : Inf^n_S(X ×_S X) → X ×_S X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.24.
Catalogue: ht-def-n-bud-of-a-formal-group-law. -/
noncomputable abbrev Hom.pairNbhdι {X : Scheme.{u}} (π : X ⟶ S) (e : S ⟶ X) (n : ℕ) :
    π.pairNbhd e n ⟶ pullback π π :=
  (pullback.lift e e rfl : S ⟶ pullback π π).infinitesimalNeighborhoodι n

/-- `Inf^n_S(X ×_S X ×_S X)`, the `n`-th infinitesimal neighbourhood of
`(e, e, e) : S → (X ×_S X) ×_S X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.24.
Catalogue: ht-def-n-bud-of-a-formal-group-law. -/
noncomputable abbrev Hom.tripleNbhd {X : Scheme.{u}} (π : X ⟶ S) (e : S ⟶ X) (n : ℕ) :=
  (pullback.lift (pullback.lift e e rfl) e (by rw [pullback.lift_fst_assoc]) :
    S ⟶ pullback (pullback.fst π π ≫ π) π).infinitesimalNeighborhood n

/-- The closed immersion `Inf^n_S(X ×_S X ×_S X) → (X ×_S X) ×_S X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.24.
Catalogue: ht-def-n-bud-of-a-formal-group-law. -/
noncomputable abbrev Hom.tripleNbhdι {X : Scheme.{u}} (π : X ⟶ S) (e : S ⟶ X) (n : ℕ) :
    π.tripleNbhd e n ⟶ pullback (pullback.fst π π ≫ π) π :=
  (pullback.lift (pullback.lift e e rfl) e (by rw [pullback.lift_fst_assoc]) :
    S ⟶ pullback (pullback.fst π π ≫ π) π).infinitesimalNeighborhoodι n

variable (S) in
/-- An `n`-bud of a formal group over `S`: an `n`-germ `(X, e)` with `ω_e` locally free of rank
`1`, and `m : Inf^n_S(X ×_S X) → X` over `S` with `m(x, e) = x`, `m(y, x) = m(x, y)` and
`m(m(x, y), z) = m(x, m(y, z))`, the points being lifted through the closed immersions.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.24.
Catalogue: ht-def-n-bud-of-a-formal-group-law. -/
structure FormalGroupBud (n : ℕ) where
  /-- The scheme `X`. -/
  X : Scheme.{u}
  /-- The projection `π : X → S`. -/
  π : X ⟶ S
  /-- The unit section `e : S → X`. -/
  e : S ⟶ X
  isFormalLieGerm : π.IsFormalLieGerm e n
  conormal_rank_one : e.conormalSheaf.IsLocallyFreeOfRank 1
  /-- The multiplication `m : Inf^n_S(X ×_S X) → X`. -/
  mul : π.pairNbhd e n ⟶ X
  mul_π : mul ≫ π = π.pairNbhdι e n ≫ pullback.fst π π ≫ π
  /-- `x ↦ (x, e)`. -/
  unitRight : X ⟶ π.pairNbhd e n
  unitRight_fst : unitRight ≫ π.pairNbhdι e n ≫ pullback.fst π π = 𝟙 X
  unitRight_snd : unitRight ≫ π.pairNbhdι e n ≫ pullback.snd π π = π ≫ e
  unitRight_mul : unitRight ≫ mul = 𝟙 X
  /-- `(x, y) ↦ (y, x)`. -/
  swap : π.pairNbhd e n ⟶ π.pairNbhd e n
  swap_fst : swap ≫ π.pairNbhdι e n ≫ pullback.fst π π = π.pairNbhdι e n ≫ pullback.snd π π
  swap_snd : swap ≫ π.pairNbhdι e n ≫ pullback.snd π π = π.pairNbhdι e n ≫ pullback.fst π π
  swap_mul : swap ≫ mul = mul
  /-- `(x, y, z) ↦ (x, y)`. -/
  assocFst : π.tripleNbhd e n ⟶ π.pairNbhd e n
  assocFst_ι : assocFst ≫ π.pairNbhdι e n = π.tripleNbhdι e n ≫ pullback.fst _ _
  /-- `(x, y, z) ↦ (y, z)`. -/
  assocSnd : π.tripleNbhd e n ⟶ π.pairNbhd e n
  assocSnd_fst : assocSnd ≫ π.pairNbhdι e n ≫ pullback.fst π π =
    π.tripleNbhdι e n ≫ pullback.fst _ _ ≫ pullback.snd π π
  assocSnd_snd : assocSnd ≫ π.pairNbhdι e n ≫ pullback.snd π π =
    π.tripleNbhdι e n ≫ pullback.snd _ _
  /-- `(x, y, z) ↦ (m(x, y), z)`. -/
  assocLeft : π.tripleNbhd e n ⟶ π.pairNbhd e n
  assocLeft_fst : assocLeft ≫ π.pairNbhdι e n ≫ pullback.fst π π = assocFst ≫ mul
  assocLeft_snd : assocLeft ≫ π.pairNbhdι e n ≫ pullback.snd π π =
    π.tripleNbhdι e n ≫ pullback.snd _ _
  /-- `(x, y, z) ↦ (x, m(y, z))`. -/
  assocRight : π.tripleNbhd e n ⟶ π.pairNbhd e n
  assocRight_fst : assocRight ≫ π.pairNbhdι e n ≫ pullback.fst π π =
    π.tripleNbhdι e n ≫ pullback.fst _ _ ≫ pullback.fst π π
  assocRight_snd : assocRight ≫ π.pairNbhdι e n ≫ pullback.snd π π = assocSnd ≫ mul
  mul_assoc : assocLeft ≫ mul = assocRight ≫ mul

/-- `q_*Ω_{T/S}` for `q : T → S`, as a presheaf of `O_S`-modules on `S`:
`U ↦ Ω_{Γ(T, q⁻¹U)/Γ(S, U)}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def Hom.pushforwardDifferentials {T : Scheme.{u}} (q : T ⟶ S) :
    _root_.PresheafOfModules.{u} (S.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  (PresheafOfModules.restrictScalars (Functor.whiskerRight q.c (forget₂ CommRingCat RingCat))).obj
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' q.c)

/-- On `U`, the map `Ω_{Γ(T, q⁻¹U)/Γ(S, U)} → Ω_{Γ(T', q'⁻¹U)/Γ(S, U)}`, `db ↦ d(j^* b)`, induced
by `j : T' → T` over `S` (linear along `j^*`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable abbrev mapPushforwardDifferentialsApp {T T' : Over S} (j : T' ⟶ T)
    (U : S.Opensᵒᵖ) :=
  CommRingCat.KaehlerDifferential.map (f := T.hom.c.app U) (f' := T'.hom.c.app U) (g := 𝟙 _)
    (g' := (j.left.pushforwardRingMap T.hom T'.hom (Over.w j)).app U) (by
      have key : ∀ (π : T'.left ⟶ S) (h : j.left ≫ T.hom = π),
          π.c.app U = T.hom.c.app U ≫ (j.left.pushforwardRingMap T.hom π h).app U := by
        intro π h
        subst h
        change (j.left ≫ T.hom).app U.unop = T.hom.app U.unop ≫ j.left.appLE _ _ _
        rw [Hom.comp_app]
        congr 1
        rw [Hom.app_eq_appLE]
        rfl
      rw [Category.id_comp]
      exact key _ _)

open PresheafOfModules.DifferentialsConstruction in
/-- The map `q_*Ω_{T/S} → q'_*Ω_{T'/S}` of presheaves of `O_S`-modules induced by `j : T' → T`
over `S`: on `U`, `Ω_{Γ(T, q⁻¹U)/Γ(S, U)} → Ω_{Γ(T', q'⁻¹U)/Γ(S, U)}`, `db ↦ d(j^* b)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def mapPushforwardDifferentials {T T' : Over S} (j : T' ⟶ T) :
    T.hom.pushforwardDifferentials ⟶ T'.hom.pushforwardDifferentials where
  app U := ModuleCat.ofHom (X := T.hom.pushforwardDifferentials.obj U)
    (Y := T'.hom.pushforwardDifferentials.obj U)
    { toFun := (mapPushforwardDifferentialsApp j U).hom
      map_add' := map_add _
      map_smul' := fun a x => by
        have key : ∀ (π : T'.left ⟶ S) (h : j.left ≫ T.hom = π),
            π.c.app U = T.hom.c.app U ≫ (j.left.pushforwardRingMap T.hom π h).app U := by
          intro π h
          subst h
          change (j.left ≫ T.hom).app U.unop = T.hom.app U.unop ≫ j.left.appLE _ _ _
          rw [Hom.comp_app]
          congr 1
          rw [Hom.app_eq_appLE]
          rfl
        have h := congrArg (fun φ => φ.hom a) (key T'.hom (Over.w j))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
        change (mapPushforwardDifferentialsApp j U).hom (T.hom.c.app U a •
          @id (CommRingCat.KaehlerDifferential (T.hom.c.app U)) x) = T'.hom.c.app U a •
          @id (CommRingCat.KaehlerDifferential (T'.hom.c.app U))
            ((mapPushforwardDifferentialsApp j U).hom x)
        rw [(mapPushforwardDifferentialsApp j U).hom.map_smul, h]
        rfl }
  naturality {U V} f := by
    ext x
    have kind : ∀ {A B : CommRingCat.{u}} (g : A ⟶ B)
        {P : CommRingCat.KaehlerDifferential g → Prop} (x : CommRingCat.KaehlerDifferential g),
        (∀ b, P (CommRingCat.KaehlerDifferential.d b)) → (∀ x y, P x → P y → P (x + y)) →
        (∀ (a : B) x, P x → P (a • x)) → P x := by
      intro A B g P x hd hadd hsmul
      let := g.hom.toAlgebra
      have hx : x ∈ (⊤ : Submodule B (_root_.KaehlerDifferential A B)) := trivial
      rw [← KaehlerDifferential.span_range_derivation] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact hd b
      | zero =>
        have := hsmul 0 _ (hd 0)
        rwa [zero_smul] at this
      | add y z _ _ hy hz => exact hadd y z hy hz
      | smul a y _ hy => exact hsmul a y hy
    have hnat : ∀ b, (j.left.pushforwardRingMap T.hom T'.hom (Over.w j)).app V
        (T.left.presheaf.map _ b) = T'.left.presheaf.map _
          ((j.left.pushforwardRingMap T.hom T'.hom (Over.w j)).app U b) := fun b =>
      congrArg (fun φ => φ.hom b) ((j.left.pushforwardRingMap T.hom T'.hom (Over.w j)).naturality f)
    have relD : ∀ {R R' : S.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : R ⟶ R') (b : R'.obj U),
        ((relativeDifferentials' φ).map f).hom (CommRingCat.KaehlerDifferential.d b) =
          CommRingCat.KaehlerDifferential.d (R'.map f b) := fun φ b =>
      relativeDifferentials'_map_d φ f b
    have relSmul : ∀ {R R' : S.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : R ⟶ R') (a : R'.obj U)
        (x : CommRingCat.KaehlerDifferential (φ.app U)),
        ((relativeDifferentials' φ).map f).hom (a • x) = R'.map f a •
          @id (CommRingCat.KaehlerDifferential (φ.app V))
            (((relativeDifferentials' φ).map f).hom x) := fun φ a x =>
      ((relativeDifferentials' φ).map f).hom.map_smul a x
    have relAdd : ∀ {R R' : S.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : R ⟶ R')
        (x y : CommRingCat.KaehlerDifferential (φ.app U)),
        ((relativeDifferentials' φ).map f).hom (x + y) =
          @id (CommRingCat.KaehlerDifferential (φ.app V))
            (((relativeDifferentials' φ).map f).hom x) +
          @id (CommRingCat.KaehlerDifferential (φ.app V))
            (((relativeDifferentials' φ).map f).hom y) :=
      fun φ x y => ((relativeDifferentials' φ).map f).hom.map_add x y
    have appD : ∀ (W : S.Opensᵒᵖ) (b : _),
        (mapPushforwardDifferentialsApp j W).hom (CommRingCat.KaehlerDifferential.d b) =
        CommRingCat.KaehlerDifferential.d
          ((j.left.pushforwardRingMap T.hom T'.hom (Over.w j)).app W b) := fun W b =>
      CommRingCat.KaehlerDifferential.map_d _ b
    have appSmul : ∀ (W : S.Opensᵒᵖ) (a : _)
        (x : CommRingCat.KaehlerDifferential (T.hom.c.app W)),
        (mapPushforwardDifferentialsApp j W).hom (a • x) =
          (j.left.pushforwardRingMap T.hom T'.hom (Over.w j)).app W a •
          @id (CommRingCat.KaehlerDifferential (T'.hom.c.app W))
            ((mapPushforwardDifferentialsApp j W).hom x) := fun W a x =>
      (mapPushforwardDifferentialsApp j W).hom.map_smul a x
    let P : CommRingCat.KaehlerDifferential (T.hom.c.app U) → Prop := fun x =>
      (mapPushforwardDifferentialsApp j V).hom (((relativeDifferentials' T.hom.c).map f).hom x) =
        ((relativeDifferentials' T'.hom.c).map f).hom ((mapPushforwardDifferentialsApp j U).hom x)
    change P x
    refine kind (T.hom.c.app U) (P := P) x (fun b => ?_)
      (fun x y hx hy => ?_) (fun a x hx => ?_)
    · dsimp only [P]
      rw [relD, appD, appD, relD]
      exact congrArg _ (hnat b)
    · dsimp only [P] at hx hy ⊢
      rw [relAdd, map_add, map_add]
      exact (congrArg₂ (· + ·) hx hy).trans (relAdd _ _ _).symm
    · dsimp only [P] at hx ⊢
      rw [relSmul, appSmul, appSmul, relSmul]
      exact congrArg₂ (· • ·) (hnat a) hx

variable {Y : (Over S)ᵒᵖ ⥤ Type u} (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
  (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))

/-- The inverse system `n ↦ q_*Ω_{G_n/S}` of a sheaf `G` over `S` with section `e`, each
`G_n = Inf^n_S(G)` represented by `T n`: the maps `τₙ : q_*Ω_{G_{n+1}/S} → q_*Ω_{G_n/S}` induced
by `jₙ : G_n → G_{n+1}`, with the laws `τ(db) = d(jₙ^* b)` and `τ(a x) = jₙ^*(a) τ(x)` that
determine them (the `db` generate `Ω` over `O_{G_{n+1}}`). The system itself is
`PushforwardDifferentialsSystem.ofSection`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
structure PushforwardDifferentialsSystem where
  /-- The transition maps `τₙ`. -/
  τ : ∀ n, (T (n + 1)).hom.pushforwardDifferentials ⟶ (T n).hom.pushforwardDifferentials
  τ_d : ∀ n (U : S.Opens) (b : Γ((T (n + 1)).left, (T (n + 1)).hom ⁻¹ᵁ U)),
    ((τ n).app (op U)).hom
        (CommRingCat.KaehlerDifferential.d (f := (T (n + 1)).hom.c.app (op U)) b) =
      CommRingCat.KaehlerDifferential.d (f := (T n).hom.c.app (op U))
        (((infinitesimalInclusionOfSection e r n).left.pushforwardRingMap _ _
          (Over.w _)).app (op U) b)
  τ_smul : ∀ n (U : S.Opens) (a : Γ((T (n + 1)).left, (T (n + 1)).hom ⁻¹ᵁ U))
    (x : CommRingCat.KaehlerDifferential ((T (n + 1)).hom.c.app (op U))),
    ((τ n).app (op U)).hom (a • x) =
      ((infinitesimalInclusionOfSection e r n).left.pushforwardRingMap _ _
          (Over.w _)).app (op U) a •
        @id (CommRingCat.KaehlerDifferential ((T n).hom.c.app (op U))) (((τ n).app (op U)).hom x)

/-- The system `n ↦ q_*Ω_{G_n/S}` of `(e, r)`: `τₙ` is induced on differentials by
`jₙ : G_n → G_{n+1}` (`mapPushforwardDifferentials`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def PushforwardDifferentialsSystem.ofSection :
    PushforwardDifferentialsSystem e r where
  τ n := mapPushforwardDifferentials (infinitesimalInclusionOfSection e r n)
  τ_d _ U b := show (mapPushforwardDifferentialsApp _ (op U)).hom _ = _ from
    CommRingCat.KaehlerDifferential.map_d _ b
  τ_smul n U a x := (mapPushforwardDifferentialsApp (infinitesimalInclusionOfSection e r n)
    (op U)).hom.map_smul a x

/-- `q^*Ω_{G/S} = lim_n q_*Ω_{G_n/S}` for `G` with section `e` and representations `r` of its
neighbourhoods: the limit in `O_S`-modules of the system `PushforwardDifferentialsSystem.ofSection`,
each term sheafified; `q : G_n → S` the projections.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def PushforwardDifferentialsSystem.lim : S.Modules :=
  limit (Functor.ofOpSequence (X := fun n => (PresheafOfModules.sheafification
      (R := S.ringCatSheaf) (𝟙 _)).obj (T n).hom.pushforwardDifferentials) fun n =>
    (PresheafOfModules.sheafification (R := S.ringCatSheaf) (𝟙 _)).map
      ((PushforwardDifferentialsSystem.ofSection e r).τ n))

/-- For `q : T → S`, the map `q_*O_T → (pr₁ ≫ q)_*O_{T ×_S T}` of presheaves of rings on `S`
induced by the first projection `pr₁ : T ×_S T → T`: on `U`, `Γ(T, q⁻¹U) → Γ(T ×_S T, q⁻¹U)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable abbrev Hom.fstRingMap {T : Scheme.{u}} (q : T ⟶ S) :=
  (pullback.fst q q).pushforwardRingMap q (pullback.fst q q ≫ q) rfl

/-- `q_*Ω_{(T ×_S T)/T}` for `q : T → S`, as a presheaf of `O_S`-modules on `S`: the relative
differentials of the first projection `pr₁ : T ×_S T → T` pushed to `S`,
`U ↦ Ω_{Γ(T ×_S T, q⁻¹U)/Γ(T, q⁻¹U)}`, scalars restricted along `O_S → (pr₁ ≫ q)_*O_{T ×_S T}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def Hom.pushforwardFstDifferentials {T : Scheme.{u}} (q : T ⟶ S) :
    _root_.PresheafOfModules.{u} (S.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  (PresheafOfModules.restrictScalars
    (Functor.whiskerRight (pullback.fst q q ≫ q).c (forget₂ CommRingCat RingCat))).obj
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' q.fstRingMap)

/-- `j ×_S j : T' ×_S T' → T ×_S T` for `j : T' → T` over `S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable abbrev pairMap {T T' : Over S} (j : T' ⟶ T) :
    pullback T'.hom T'.hom ⟶ pullback T.hom T.hom :=
  pullback.map _ _ _ _ j.left j.left (𝟙 S) (by simp only [Category.comp_id, Over.w])
    (by simp only [Category.comp_id, Over.w])

/-- `(j ×_S j)^* : Γ(T ×_S T, q⁻¹U) → Γ(T' ×_S T', q'⁻¹U)` for `j : T' → T` over `S`, as a map of
presheaves of rings on `S`, `q` and `q'` the composites of the first projections with `T → S`
and `T' → S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable abbrev pairRingMap {T T' : Over S} (j : T' ⟶ T) :=
  (pairMap j).pushforwardRingMap (pullback.fst T.hom T.hom ≫ T.hom)
    (pullback.fst T'.hom T'.hom ≫ T'.hom)
    (by simp only [pairMap, pullback.lift_fst_assoc, Category.assoc, Over.w])

/-- On `U`, the map `Ω_{Γ(T ×_S T, q⁻¹U)/Γ(T, q⁻¹U)} → Ω_{Γ(T' ×_S T', q'⁻¹U)/Γ(T', q'⁻¹U)}`,
`db ↦ d((j ×_S j)^* b)`, induced by `j : T' → T` over `S` (linear along `(j ×_S j)^*`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable abbrev mapPushforwardFstDifferentialsApp {T T' : Over S} (j : T' ⟶ T)
    (U : S.Opensᵒᵖ) :=
  CommRingCat.KaehlerDifferential.map (f := T.hom.fstRingMap.app U)
    (f' := T'.hom.fstRingMap.app U)
    (g := (j.left.pushforwardRingMap T.hom T'.hom (Over.w j)).app U)
    (g' := (pairRingMap j).app U) (by
      have h : pullback.fst T'.hom T'.hom ≫ j.left = pairMap j ≫ pullback.fst T.hom T.hom :=
        (pullback.lift_fst _ _ _).symm
      simp only [Hom.fstRingMap, pairRingMap, Hom.pushforwardRingMap, Hom.appLE_comp_appLE]
      congr 1)

open PresheafOfModules.DifferentialsConstruction in
/-- The map `q_*Ω_{(T ×_S T)/T} → q'_*Ω_{(T' ×_S T')/T'}` of presheaves of `O_S`-modules
induced by `j ×_S j` for `j : T' → T` over `S`: on `U`, `db ↦ d((j ×_S j)^* b)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def mapPushforwardFstDifferentials {T T' : Over S} (j : T' ⟶ T) :
    T.hom.pushforwardFstDifferentials ⟶ T'.hom.pushforwardFstDifferentials where
  app U := ModuleCat.ofHom (X := T.hom.pushforwardFstDifferentials.obj U)
    (Y := T'.hom.pushforwardFstDifferentials.obj U)
    { toFun := (mapPushforwardFstDifferentialsApp j U).hom
      map_add' := map_add _
      map_smul' := fun a x => by
        have key : ∀ (π : pullback T'.hom T'.hom ⟶ S) (h : pairMap j ≫
            pullback.fst T.hom T.hom ≫ T.hom = π),
            π.c.app U = (pullback.fst T.hom T.hom ≫ T.hom).c.app U ≫
              ((pairMap j).pushforwardRingMap (pullback.fst T.hom T.hom ≫ T.hom) π h).app U := by
          intro π h
          subst h
          change (pairMap j ≫ pullback.fst T.hom T.hom ≫ T.hom).app U.unop =
            (pullback.fst T.hom T.hom ≫ T.hom).app U.unop ≫ (pairMap j).appLE _ _ _
          rw [Hom.comp_app]
          congr 1
          rw [Hom.app_eq_appLE]
          rfl
        have h := congrArg (fun φ => φ.hom a) (key (pullback.fst T'.hom T'.hom ≫ T'.hom)
          (by simp only [pairMap, pullback.lift_fst_assoc, Category.assoc, Over.w]))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
        change (mapPushforwardFstDifferentialsApp j U).hom
          ((pullback.fst T.hom T.hom ≫ T.hom).c.app U a •
            @id (CommRingCat.KaehlerDifferential (T.hom.fstRingMap.app U)) x) =
          (pullback.fst T'.hom T'.hom ≫ T'.hom).c.app U a •
            @id (CommRingCat.KaehlerDifferential (T'.hom.fstRingMap.app U))
              ((mapPushforwardFstDifferentialsApp j U).hom x)
        rw [(mapPushforwardFstDifferentialsApp j U).hom.map_smul, h]
        rfl }
  naturality {U V} f := by
    ext x
    have kind : ∀ {A B : CommRingCat.{u}} (g : A ⟶ B)
        {P : CommRingCat.KaehlerDifferential g → Prop} (x : CommRingCat.KaehlerDifferential g),
        (∀ b, P (CommRingCat.KaehlerDifferential.d b)) → (∀ x y, P x → P y → P (x + y)) →
        (∀ (a : B) x, P x → P (a • x)) → P x := by
      intro A B g P x hd hadd hsmul
      let := g.hom.toAlgebra
      have hx : x ∈ (⊤ : Submodule B (_root_.KaehlerDifferential A B)) := trivial
      rw [← KaehlerDifferential.span_range_derivation] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact hd b
      | zero =>
        have := hsmul 0 _ (hd 0)
        rwa [zero_smul] at this
      | add y z _ _ hy hz => exact hadd y z hy hz
      | smul a y _ hy => exact hsmul a y hy
    have hnat : ∀ b, (pairRingMap j).app V ((pullback T.hom T.hom).presheaf.map _ b) =
        (pullback T'.hom T'.hom).presheaf.map _ ((pairRingMap j).app U b) := fun b =>
      congrArg (fun φ => φ.hom b) ((pairRingMap j).naturality f)
    have relD : ∀ {R R' : S.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : R ⟶ R') (b : R'.obj U),
        ((relativeDifferentials' φ).map f).hom (CommRingCat.KaehlerDifferential.d b) =
          CommRingCat.KaehlerDifferential.d (R'.map f b) := fun φ b =>
      relativeDifferentials'_map_d φ f b
    have relSmul : ∀ {R R' : S.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : R ⟶ R') (a : R'.obj U)
        (x : CommRingCat.KaehlerDifferential (φ.app U)),
        ((relativeDifferentials' φ).map f).hom (a • x) = R'.map f a •
          @id (CommRingCat.KaehlerDifferential (φ.app V))
            (((relativeDifferentials' φ).map f).hom x) := fun φ a x =>
      ((relativeDifferentials' φ).map f).hom.map_smul a x
    have relAdd : ∀ {R R' : S.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : R ⟶ R')
        (x y : CommRingCat.KaehlerDifferential (φ.app U)),
        ((relativeDifferentials' φ).map f).hom (x + y) =
          @id (CommRingCat.KaehlerDifferential (φ.app V))
            (((relativeDifferentials' φ).map f).hom x) +
          @id (CommRingCat.KaehlerDifferential (φ.app V))
            (((relativeDifferentials' φ).map f).hom y) :=
      fun φ x y => ((relativeDifferentials' φ).map f).hom.map_add x y
    have appD : ∀ (W : S.Opensᵒᵖ) (b : _),
        (mapPushforwardFstDifferentialsApp j W).hom (CommRingCat.KaehlerDifferential.d b) =
        CommRingCat.KaehlerDifferential.d ((pairRingMap j).app W b) := fun W b =>
      CommRingCat.KaehlerDifferential.map_d _ b
    have appSmul : ∀ (W : S.Opensᵒᵖ) (a : _)
        (x : CommRingCat.KaehlerDifferential (T.hom.fstRingMap.app W)),
        (mapPushforwardFstDifferentialsApp j W).hom (a • x) = (pairRingMap j).app W a •
          @id (CommRingCat.KaehlerDifferential (T'.hom.fstRingMap.app W))
            ((mapPushforwardFstDifferentialsApp j W).hom x) := fun W a x =>
      (mapPushforwardFstDifferentialsApp j W).hom.map_smul a x
    let P : CommRingCat.KaehlerDifferential (T.hom.fstRingMap.app U) → Prop := fun x =>
      (mapPushforwardFstDifferentialsApp j V).hom
          (((relativeDifferentials' T.hom.fstRingMap).map f).hom x) =
        ((relativeDifferentials' T'.hom.fstRingMap).map f).hom
          ((mapPushforwardFstDifferentialsApp j U).hom x)
    change P x
    refine kind (T.hom.fstRingMap.app U) (P := P) x (fun b => ?_)
      (fun x y hx hy => ?_) (fun a x hx => ?_)
    · dsimp only [P]
      rw [relD, appD, appD, relD]
      exact congrArg _ (hnat b)
    · dsimp only [P] at hx hy ⊢
      rw [relAdd, map_add, map_add]
      exact (congrArg₂ (· + ·) hx hy).trans (relAdd _ _ _).symm
    · dsimp only [P] at hx ⊢
      rw [relSmul, appSmul, appSmul, relSmul]
      exact congrArg₂ (· • ·) (hnat a) hx

/-- The inverse system `n ↦ q_*Ω_{(G_n ×_S G_n)/G_n}` of a sheaf `G` over `S` with section `e`,
each `G_n = Inf^n_S(G)` represented by `T n`: the maps
`τₙ : q_*Ω_{(G_{n+1} ×_S G_{n+1})/G_{n+1}} → q_*Ω_{(G_n ×_S G_n)/G_n}` induced by
`jₙ ×_S jₙ`, with the laws `τ(db) = d((jₙ ×_S jₙ)^* b)` and `τ(a x) = (jₙ ×_S jₙ)^*(a) τ(x)` that
determine them (the `db` generate `Ω` over `O_{G_{n+1} ×_S G_{n+1}}`). The system itself is
`PushforwardFstDifferentialsSystem.ofSection`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
structure PushforwardFstDifferentialsSystem where
  /-- The transition maps `τₙ`. -/
  τ : ∀ n, (T (n + 1)).hom.pushforwardFstDifferentials ⟶ (T n).hom.pushforwardFstDifferentials
  τ_d : ∀ n (U : S.Opens)
      (b : Γ(pullback (T (n + 1)).hom (T (n + 1)).hom,
        (pullback.fst (T (n + 1)).hom (T (n + 1)).hom ≫ (T (n + 1)).hom) ⁻¹ᵁ U)),
    ((τ n).app (op U)).hom
        (CommRingCat.KaehlerDifferential.d (f := (T (n + 1)).hom.fstRingMap.app (op U)) b) =
      CommRingCat.KaehlerDifferential.d (f := (T n).hom.fstRingMap.app (op U))
        ((pairRingMap (infinitesimalInclusionOfSection e r n)).app (op U) b)
  τ_smul : ∀ n (U : S.Opens)
      (a : Γ(pullback (T (n + 1)).hom (T (n + 1)).hom,
        (pullback.fst (T (n + 1)).hom (T (n + 1)).hom ≫ (T (n + 1)).hom) ⁻¹ᵁ U))
      (x : CommRingCat.KaehlerDifferential ((T (n + 1)).hom.fstRingMap.app (op U))),
    ((τ n).app (op U)).hom (a • x) =
      (pairRingMap (infinitesimalInclusionOfSection e r n)).app (op U) a •
        @id (CommRingCat.KaehlerDifferential ((T n).hom.fstRingMap.app (op U)))
          (((τ n).app (op U)).hom x)

/-- The system `n ↦ q_*Ω_{(G_n ×_S G_n)/G_n}` of `(e, r)`: `τₙ` is induced on differentials by
`jₙ ×_S jₙ` (`mapPushforwardFstDifferentials`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def PushforwardFstDifferentialsSystem.ofSection :
    PushforwardFstDifferentialsSystem e r where
  τ n := mapPushforwardFstDifferentials (infinitesimalInclusionOfSection e r n)
  τ_d _ U b := show (mapPushforwardFstDifferentialsApp _ (op U)).hom _ = _ from
    CommRingCat.KaehlerDifferential.map_d _ b
  τ_smul n U a x := (mapPushforwardFstDifferentialsApp (infinitesimalInclusionOfSection e r n)
    (op U)).hom.map_smul a x

/-- `q_*Ω_{(G ×_S G)/G} = lim_n q_*Ω_{(G_n ×_S G_n)/G_n}` for `G` with section `e` and
representations `r` of its neighbourhoods: the limit in `O_S`-modules of the system
`PushforwardFstDifferentialsSystem.ofSection`, each term sheafified; `q : G_n ×_S G_n → S` the
projections.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 72, prose.
Catalogue: ht-con-q-omega-g-s-and-q-omega-g-hat-x-g-g-for-a-formal-group-g. -/
noncomputable def PushforwardFstDifferentialsSystem.lim : S.Modules :=
  limit (Functor.ofOpSequence (X := fun n => (PresheafOfModules.sheafification
      (R := S.ringCatSheaf) (𝟙 _)).obj (T n).hom.pushforwardFstDifferentials) fun n =>
    (PresheafOfModules.sheafification (R := S.ringCatSheaf) (𝟙 _)).map
      ((PushforwardFstDifferentialsSystem.ofSection e r).τ n))

end AlgebraicGeometry.Scheme
