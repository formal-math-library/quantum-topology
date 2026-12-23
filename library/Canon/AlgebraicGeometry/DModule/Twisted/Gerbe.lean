import Canon.AlgebraicGeometry.DModule.Twisted
import Canon.AlgebraicGeometry.DModule.Crystal
import Canon.AlgebraicGeometry.DModule.DifferentialOperator
import Canon.AlgebraicGeometry.GIT.Stability
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.PicardGroup

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory Simplicial
open scoped TensorProduct

namespace CategoryTheory.CosimplicialObject

variable (A : CosimplicialObject CommRingCat.{u})

/-- Pullback `M ↦ A_n ⊗_{A_m} M` along `Spec A_n → Spec A_m`, i.e. along `A(f)`.
See more: beilinson-drinfeld-hitchin, §7.10.19, unnumbered, display (343).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
abbrev baseChange {m n : SimplexCategory} (f : m ⟶ n) :
    ModuleCat.{u} (A.obj m) ⥤ ModuleCat.{u} (A.obj n) :=
  ModuleCat.extendScalars (A.map f).hom

/-- `g^* f^* M ≅ h^* M` for `f ≫ g = h`.
See more: beilinson-drinfeld-hitchin, §7.10.19, unnumbered, display (343).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
def baseChangeComp {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n} (w : f ≫ g = h)
    (M : ModuleCat.{u} (A.obj l)) :
    (A.baseChange g).obj ((A.baseChange f).obj M) ≅ (A.baseChange h).obj M :=
  (ModuleCat.extendScalarsComp (A.map f).hom (A.map g).hom).symm.app M ≪≫
    CategoryTheory.eqToIso (by
      subst w
      exact congrArg (fun φ => (ModuleCat.extendScalars φ).obj M)
        (congrArg CommRingCat.Hom.hom ((A : SimplexCategory ⥤ CommRingCat).map_comp f g)).symm)

/-- The edge `i ≤ j` of `Δ^3`, i.e. the projection `p_{ij} : V⟨4⟩ → V⟨2⟩`.
See more: beilinson-drinfeld-hitchin, §7.10.19, unnumbered, display (343).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
abbrev tetraEdge (i j : Fin 4) (h : i ≤ j := by decide) : ⦋1⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.mkOfLe i j h

/-- The pullback along `f : ⦋2⦌ ⟶ n` of `β : p_{12}^* R ⊗ p_{23}^* R ≅ p_{13}^* R`.
See more: beilinson-drinfeld-hitchin, §7.10.19, unnumbered, display (343).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
def mulAt {R : ModuleCat.{u} (A.obj ⦋1⦌)}
    (β : (A.baseChange (SimplexCategory.δ 2)).obj R ⊗ (A.baseChange (SimplexCategory.δ 0)).obj R ≅
      (A.baseChange (SimplexCategory.δ 1)).obj R) {n : SimplexCategory} (f : ⦋2⦌ ⟶ n)
    {a b c : ⦋1⦌ ⟶ n} (ha : SimplexCategory.δ 2 ≫ f = a)
    (hb : SimplexCategory.δ 0 ≫ f = b) (hc : SimplexCategory.δ 1 ≫ f = c) :
    (A.baseChange a).obj R ⊗ (A.baseChange b).obj R ≅ (A.baseChange c).obj R :=
  ((A.baseChangeComp ha R).symm ⊗ᵢ (A.baseChangeComp hb R).symm) ≪≫
    Functor.Monoidal.μIso (A.baseChange f) _ _ ≪≫ (A.baseChange f).mapIso β ≪≫
      A.baseChangeComp hc R

/-- BD's `G(V)` for `V⟨•⟩ = Spec A_•`: a line bundle `R` on `V⟨2⟩` and
`β : p_{12}^* R ⊗ p_{23}^* R ≅ p_{13}^* R` on `V⟨3⟩` whose two composites
`R_{12} ⊗ R_{23} ⊗ R_{34} → R_{14}` on `V⟨4⟩` agree (343).
See more: beilinson-drinfeld-hitchin, §7.10.19, unnumbered, display (343).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
structure MultiplicativeLineBundle where
  /-- The line bundle `R` on `V⟨2⟩`. -/
  R : ModuleCat.{u} (A.obj ⦋1⦌)
  invertible : Module.Invertible (A.obj ⦋1⦌) R
  /-- The multiplication `β`. -/
  β : (A.baseChange (SimplexCategory.δ 2)).obj R ⊗ (A.baseChange (SimplexCategory.δ 0)).obj R ≅
    (A.baseChange (SimplexCategory.δ 1)).obj R
  assoc :
    (A.mulAt β (SimplexCategory.δ 3) (a := tetraEdge 0 1) (b := tetraEdge 1 2)
        (c := tetraEdge 0 2) (by decide) (by decide) (by decide)).hom ▷
        (A.baseChange (tetraEdge 2 3)).obj R ≫
      (A.mulAt β (SimplexCategory.δ 1) (a := tetraEdge 0 2) (b := tetraEdge 2 3)
        (c := tetraEdge 0 3) (by decide) (by decide) (by decide)).hom =
    (α_ _ _ _).hom ≫ (A.baseChange (tetraEdge 0 1)).obj R ◁
      (A.mulAt β (SimplexCategory.δ 0) (a := tetraEdge 1 2) (b := tetraEdge 2 3)
        (c := tetraEdge 1 3) (by decide) (by decide) (by decide)).hom ≫
      (A.mulAt β (SimplexCategory.δ 2) (a := tetraEdge 0 1) (b := tetraEdge 1 3)
        (c := tetraEdge 0 3) (by decide) (by decide) (by decide)).hom

/-- A morphism of `G(V)`: an isomorphism `R ≅ R'` of line bundles on `V⟨2⟩` intertwining the
multiplications `β` and `β'`.
See more: beilinson-drinfeld-hitchin, §7.10.19, unnumbered, display (343).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
@[ext]
structure MultiplicativeLineBundle.Hom (P P' : A.MultiplicativeLineBundle) where
  /-- The isomorphism `R ≅ R'`. -/
  iso : P.R ≅ P'.R
  comm : ((A.baseChange (SimplexCategory.δ 2)).map iso.hom ⊗ₘ
      (A.baseChange (SimplexCategory.δ 0)).map iso.hom) ≫ P'.β.hom =
    P.β.hom ≫ (A.baseChange (SimplexCategory.δ 1)).map iso.hom

/-- The groupoid `G(V)`: objects `MultiplicativeLineBundle`, morphisms
`MultiplicativeLineBundle.Hom`.
See more: beilinson-drinfeld-hitchin, §7.10.19, unnumbered, display (343). -/
instance : Category A.MultiplicativeLineBundle where
  Hom := MultiplicativeLineBundle.Hom A
  id P := ⟨Iso.refl _, by
    simp only [Iso.refl_hom, Functor.map_id, id_tensorHom_id, Category.id_comp,
      Category.comp_id]⟩
  comp f g := ⟨f.iso ≪≫ g.iso, by
    simp only [Iso.trans_hom, Functor.map_comp, ← tensorHom_comp_tensorHom, Category.assoc,
      g.comm, reassoc_of% f.comm]⟩
  id_comp f := MultiplicativeLineBundle.Hom.ext (Iso.refl_trans f.iso)
  comp_id f := MultiplicativeLineBundle.Hom.ext (Iso.trans_refl f.iso)
  assoc f g h := MultiplicativeLineBundle.Hom.ext (Iso.trans_assoc f.iso g.iso h.iso)

end CategoryTheory.CosimplicialObject

namespace AlgebraicGeometry

open Limits CartesianMonoidalCategory MonObj

/-- A `G`-linearized invertible sheaf on `Z`, for a group object `G` acting on `Z` in `Over S`: an
`𝒪_Z`-module `L` locally isomorphic to `𝒪_Z`, with an isomorphism `φ : σ^* L ≅ pr₂^* L` on
`G ×_S Z` satisfying the unit law `(e × id)^* φ = id` on `Z` and the cocycle law
`(m × id)^* φ = pr₂₃^* φ ∘ (id × σ)^* φ` on `G ×_S G ×_S Z`. One sheaf with one action; GIT's
`AlgebraicGeometry.Linearization` records instead the powers `L^{⊗n}`, each linearized separately.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-g-linearized-invertible-sheaf. -/
structure LinearizedInvertibleSheaf {S : Scheme.{u}} (G Z : Over S) [GrpObj G] [ModObj G Z] where
  /-- The invertible sheaf `L` on `Z`. -/
  L : Z.left.Modules
  /-- `L` is locally isomorphic to `𝒪_Z`. -/
  locallyTrivial (x : Z.left) : ∃ U : Z.left.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit (U : Scheme).ringCatSheaf)
  /-- The linearization `φ : σ^* L ≅ pr₂^* L` on `G ×_S Z`. -/
  iso : (Scheme.Modules.pullback (γ[G, Z] : G ⊗ Z ⟶ Z).left).obj L ≅
    (Scheme.Modules.pullback (snd G Z).left).obj L
  /-- The unit law: the pullback of `φ` along `(e, id) : Z ⟶ G ×_S Z` is the identity of `L`. -/
  iso_unit : Scheme.Modules.pullbackIsoComp ((λ_ Z).inv ≫ η[G] ▷ Z).left iso =
    (Scheme.Modules.pullbackCongr (unitSection_smul_left G Z)).app L
  /-- The cocycle law `(m × id)^* φ = pr₂₃^* φ ∘ (id × σ)^* φ` on `G ×_S G ×_S Z`. -/
  iso_cocycle : Scheme.Modules.pullbackIsoComp ((α_ G G Z).inv ≫ μ[G] ▷ Z).left iso =
    (Scheme.Modules.pullbackCongr (mul_smul_left G Z)).app L ≪≫
      Scheme.Modules.pullbackIsoComp (G ◁ γ[G, Z]).left iso ≪≫
      (Scheme.Modules.pullbackCongr (whiskerLeft_smul_snd_left G Z)).app L ≪≫
      Scheme.Modules.pullbackIsoComp (snd G (G ⊗ Z)).left iso ≪≫
      (Scheme.Modules.pullbackCongr (snd_snd_left G Z)).app L

end AlgebraicGeometry

namespace CategoryTheory

/-- A gerbe on `(C, J)` banded by the abelian presheaf `𝒜` (Giraud; Deligne–Milne): a stack in
groupoids `F` (cloven, as a pseudofunctor), locally nonempty and locally connected, with
`𝒜(U) ≃ Aut(E)` for every `E ∈ F(U)`, compatible with isomorphisms and with pullback.
See more: beilinson-drinfeld-hitchin, Definition 7.10.17.
Catalogue: rt-def-gerbe-banded-sheaf-units. -/
structure BandedGerbe.{u₁, v₁, w₁, v₂} {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) (𝒜 : Cᵒᵖ ⥤ CommGrpCat.{w₁}) where
  /-- The fibered category `U ↦ F(U)`. -/
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₂, v₂ + 1}
  isStack : F.IsStack J
  isGroupoid (U : C) : IsGroupoid (F.obj ⟨op U⟩)
  /-- The band `𝒜(U) ≃ Aut(E)`. -/
  band (U : C) (E : F.obj ⟨op U⟩) : 𝒜.obj (op U) ≃* Aut E
  band_natural (U : C) {E E' : F.obj ⟨op U⟩} (e : E ≅ E') (a : 𝒜.obj (op U)) :
    band U E' a = e.symm ≪≫ band U E a ≪≫ e
  band_map {U V : C} (f : U ⟶ V) (E : F.obj ⟨op V⟩) (a : 𝒜.obj (op V)) :
    (F.map f.op.toLoc).toFunctor.mapIso (band V E a) = band U _ ((𝒜.map f.op).hom a)
  locally_nonempty (U : C) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S.arrows f → Nonempty (F.obj ⟨op V⟩)
  locally_connected (U : C) (E E' : F.obj ⟨op U⟩) : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U),
    S.arrows f → Nonempty ((F.map f.op.toLoc).toFunctor.obj E ≅ (F.map f.op.toLoc).toFunctor.obj E')

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {k : CommRingCat.{u}} (X : Scheme.{u}) (π : X ⟶ Spec k)

/-- A crystalline `O*`-gerbe: a gerbe on `X_cr` banded by `O*_cr`.
See more: beilinson-drinfeld-hitchin, Definition 7.10.17.
Catalogue: rt-def-gerbe-banded-sheaf-units. -/
abbrev CrystallineGerbe :=
  BandedGerbe.{u + 1, u, u, u} (crystallineTopology X π) (crystallineUnits X π)

/-- The Zariski crystalline topology `X_Zar,cr` on BD's `X_cr^(ii)` (the pairs `(S, Ŝ)` with
`S → X` an open embedding, `Crystalline.variant X π @IsOpenImmersion`): `{(S_i, Ŝ_i) → (S, Ŝ)}`
covers if `{Ŝ_i → Ŝ}` is a Zariski covering.
See more: beilinson-drinfeld-hitchin, §7.10.18(iv), unnumbered.
Catalogue: rt-def-zariski-crystalline-site-picard-2-groupoid-gerbes. -/
def zariskiCrystallineTopology :
    GrothendieckTopology (Crystalline.variant X π @IsOpenImmersion) :=
  (zariskiPrecoverage.comap
    (ObjectProperty.ι _ ⋙ Crystalline.toScheme X π)).toGrothendieck

/-- The objects of `G_Zar,cr(X)`: gerbes on `X_Zar,cr` (over `X_cr^(ii)`) banded by `O*_cr`.
See more: beilinson-drinfeld-hitchin, §7.10.18(iv), unnumbered.
Catalogue: rt-def-zariski-crystalline-site-picard-2-groupoid-gerbes. -/
abbrev ZariskiCrystallineGerbe :=
  BandedGerbe.{u + 1, u, u, u} (zariskiCrystallineTopology X π)
    ((ObjectProperty.ι (fun T : X.Crystalline π => IsOpenImmersion T.obj.toX)).op ⋙
      crystallineUnits X π)

/-- `I_cr(S, Ŝ) = I`, the ideal of `S` in `Ŝ`, as a (multiplicatively written) abelian group.
See more: beilinson-drinfeld-hitchin, §7.10.28, display (345).
Catalogue: rt-con-rigidified-crystalline-gerbes-x-via-i-cr-gerbes. -/
def crystallineIdeal : (X.Crystalline π)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := CommGrpCat.of (Multiplicative T.unop.obj.ideal)
  map φ := CommGrpCat.ofHom (AddMonoidHom.toMultiplicative
    { toFun := fun x => ⟨φ.unop.hom.ringHom.hom x, φ.unop.hom.le_comap x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add φ.unop.hom.ringHom.hom x.1 y.1) })
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X π} in
/-- `O(Ŝ)` is a `ℚ`-module through `k → O(Ŝ)`.
See more: beilinson-drinfeld-hitchin, §7.10.28, display (345).
Catalogue: rt-con-rigidified-crystalline-gerbes-x-via-i-cr-gerbes. -/
abbrev Crystalline.ratModule [Algebra ℚ k] (T : X.Crystalline π) : Module ℚ T.obj.ring :=
  (T.obj.structureMap.hom.comp (algebraMap ℚ k)).toModule

/-- The exponential `exp : I_cr → O*_cr` of (342) (`I` is nilpotent and `k ⊇ ℚ`), the band
morphism inducing `exp : GI_cr(X) → G_cr(X)`.
See more: beilinson-drinfeld-hitchin, §7.10.28, display (345).
Catalogue: rt-con-rigidified-crystalline-gerbes-x-via-i-cr-gerbes. -/
def crystallineExp [Algebra ℚ k] : crystallineIdeal X π ⟶ crystallineUnits X π where
  app T :=
    letI := T.unop.ratModule
    have nil (x : Multiplicative T.unop.obj.ideal) : IsNilpotent (x.toAdd : T.unop.obj.ring) := by
      obtain ⟨n, hn⟩ := T.unop.property
      exact ⟨n, by
        simpa only [hn, Ideal.zero_eq_bot, Ideal.mem_bot] using Ideal.pow_mem_pow x.toAdd.2 n⟩
    CommGrpCat.ofHom (X := Multiplicative T.unop.obj.ideal) (Y := (T.unop.obj.ring)ˣ)
      { toFun := fun x => (IsNilpotent.isUnit_exp (nil x)).unit
        map_one' := Units.ext IsNilpotent.exp_zero
        map_mul' := fun x y => Units.ext
          (IsNilpotent.exp_add_of_commute (Commute.all _ _) (nil x) (nil y)) }
  naturality T T' φ := by
    let _ := T.unop.ratModule
    let _ := T'.unop.ratModule
    refine CommGrpCat.hom_ext (MonoidHom.ext fun (x : Multiplicative T.unop.obj.ideal) => ?_)
    obtain ⟨n, hn⟩ := T.unop.property
    have hx : IsNilpotent (x.toAdd : T.unop.obj.ring) :=
      ⟨n, by
        simpa only [hn, Ideal.zero_eq_bot, Ideal.mem_bot] using Ideal.pow_mem_pow x.toAdd.2 n⟩
    exact Units.ext (IsNilpotent.map_exp (B := T'.unop.obj.ring) hx φ.unop.hom.ringHom.hom).symm

/-- A `C`-twisted D-crystal, `C ∈ G_cr(X)`: a Cartesian functor `M : C → M^!(X_cr, O)`, i.e.
functors `C(Ŝ) → O(Ŝ)`-mod with `M(φ^* E) ≅ φ^! M(E)` natural and compatible with composition,
such that `f ∈ O*(Ŝ)` acting on `E` acts on `M(E)` as multiplication by `f`.
See more: beilinson-drinfeld-hitchin, Definition 7.10.24.
Catalogue: rt-def-twisted-d-module. -/
structure TwistedDCrystal [IsLocallyNoetherian X] (sh : CommRingCat.UpperShriek.{u})
    (C : X.CrystallineGerbe π) where
  /-- `E ↦ M(E)`. -/
  obj (T : X.Crystalline π) : C.F.obj ⟨op T⟩ ⥤ ModuleCat.{u} T.obj.ring
  map_band (T : X.Crystalline π) (E : C.F.obj ⟨op T⟩) (f : (T.obj.ring)ˣ) :
    (obj T).map (C.band T E f).hom = (f : T.obj.ring) • 𝟙 _
  /-- The Cartesian structure `M(φ^* E) ≅ φ^! M(E)`. -/
  iso {T T' : X.Crystalline π} (φ : T ⟶ T') (E : C.F.obj ⟨op T'⟩) :
    (obj T).obj ((C.F.map φ.op.toLoc).toFunctor.obj E) ≅
      (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).obj ((obj T').obj E)
  iso_natural {T T' : X.Crystalline π} (φ : T ⟶ T') {E E' : C.F.obj ⟨op T'⟩} (e : E ⟶ E') :
    (obj T).map ((C.F.map φ.op.toLoc).toFunctor.map e) ≫ (iso φ E').hom =
      (iso φ E).hom ≫ (sh.functor φ.hom.ringHom _ _).map ((obj T').map e)
  iso_comp {T T' T'' : X.Crystalline π} (φ : T ⟶ T') (ψ : T' ⟶ T'') (E : C.F.obj ⟨op T''⟩) :
    (iso (φ ≫ ψ) E).hom ≫ (sh.compIso ψ.hom.ringHom φ.hom.ringHom ψ.hom.quasiFinite
      ψ.hom.finiteType φ.hom.quasiFinite φ.hom.finiteType).hom.app _ =
    (obj T).map ((C.F.mapComp ψ.op.toLoc φ.op.toLoc).hom.toNatTrans.app E) ≫ (iso φ _).hom ≫
      (sh.functor φ.hom.ringHom _ _).map (iso ψ E).hom

variable {X π} [IsLocallyNoetherian X] {sh : CommRingCat.UpperShriek.{u}}
  {C : X.CrystallineGerbe π}

/-- A morphism of `C`-twisted D-crystals: for each `(S, Ŝ)` a natural transformation
`M(E) → N(E)` (module maps natural in `E ∈ C(Ŝ)`) commuting with the Cartesian structures.
See more: beilinson-drinfeld-hitchin, Definition 7.10.24.
Catalogue: rt-def-twisted-d-module. -/
@[ext]
structure TwistedDCrystal.Hom (M N : TwistedDCrystal X π sh C) where
  /-- The component `M(E) → N(E)` at `(S, Ŝ)`, natural in `E`. -/
  app (T : X.Crystalline π) : M.obj T ⟶ N.obj T
  naturality {T T' : X.Crystalline π} (φ : T ⟶ T') (E : C.F.obj ⟨op T'⟩) :
    (app T).app _ ≫ (N.iso φ E).hom =
      (M.iso φ E).hom ≫ (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).map
        ((app T').app E)

/-- The category `M_C(X)` of `C`-twisted D-crystals.
See more: beilinson-drinfeld-hitchin, Definition 7.10.24. -/
instance : Category (TwistedDCrystal X π sh C) where
  Hom := TwistedDCrystal.Hom
  id M := ⟨fun T => 𝟙 (M.obj T), fun φ E => by
    simp only [NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_id,
      Category.comp_id]⟩
  comp f g := ⟨fun T => f.app T ≫ g.app T, fun φ E => by
    rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, g.naturality,
      reassoc_of% f.naturality, Functor.map_comp]⟩
  id_comp f := TwistedDCrystal.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := TwistedDCrystal.Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := TwistedDCrystal.Hom.ext (funext fun _ => Category.assoc _ _ _)

end AlgebraicGeometry.Scheme

/-- (347): a `B`-linear `τ : N → p^! M ⊆ Hom_A(B, M)` (`p : A → B`) corresponds by adjunction to
the `A`-linear `N → M`, `n ↦ τ(n)(1)`; for `N = M_X ⊗_{O_X} D_R` on `X⟨2⟩` and `p = p_2` this is
the action `M_X ⊗_{O_X} D_R → M_X` of a twisted D-crystal. `X⟨2⟩` is the formal completion of the
diagonal and `p_2` is ind-finite, so `p_2^! M` is the continuous (`I`-power-torsion) part of
`Hom_A(B, M)`; `τ` is BD's isomorphism `N ≅ p_2^! M` followed by that inclusion, hence a morphism
into `Hom_A(B, M)`, not an isomorphism onto it.
See more: beilinson-drinfeld-hitchin, §7.10.31, unnumbered, displays (346)-(347).
Catalogue: rt-con-rewriting-twisted-d-crystal-d-r-module-datum. -/
def ModuleCat.twistedAction {A B : CommRingCat.{u}} (p : A ⟶ B) {N : ModuleCat.{u} B}
    {M : ModuleCat.{u} A} (τ : N ⟶ (ModuleCat.coextendScalars p.hom).obj M) :
    (ModuleCat.restrictScalars p.hom).obj N ⟶ M :=
  ((ModuleCat.restrictCoextendScalarsAdj p.hom).homEquiv N M).symm τ

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

attribute [local instance] Bimod.monBicategory

/-- The left `O_X`-action `a ↦ actLeft (a ⊗ -)` on an `O_X`-bimodule, `X = Spec R`, as a ring map
`R →+* End_k(M)`: the `O_X`-module kept by BD's forgetful functor `Mdi(X, O) → Mp(X, O)`.
See more: beilinson-drinfeld-hitchin, §7.11.9, Remark (ii).
Catalogue: rt-def-flat-diff-bimodule. -/
def actLeftRingHom (M : Bimod (structureMon k R) (structureMon k R)) :
    R →+* Module.End k M.X where
  toFun a := M.actLeft.hom ∘ₗ TensorProduct.mk k R M.X a
  map_one' := LinearMap.ext fun m => by
    have h := ConcreteCategory.congr_hom M.one_actLeft ((1 : k) ⊗ₜ[k] m)
    change M.actLeft.hom (algebraMap k R 1 ⊗ₜ[k] m) = (1 : k) • m at h
    rw [map_one, one_smul] at h
    exact h
  map_mul' a b := LinearMap.ext fun m =>
    ConcreteCategory.congr_hom M.left_assoc ((a ⊗ₜ[k] b) ⊗ₜ[k] m)
  map_zero' := LinearMap.ext fun m =>
    (congrArg M.actLeft.hom (LinearMap.congr_fun (map_zero (TensorProduct.mk k R M.X)) m)).trans
      (map_zero _)
  map_add' a b := LinearMap.ext fun m =>
    (congrArg M.actLeft.hom (LinearMap.congr_fun (map_add (TensorProduct.mk k R M.X) a b) m)).trans
      (map_add M.actLeft.hom (TensorProduct.mk k R M.X a m) (TensorProduct.mk k R M.X b m))

/-- The flat Diff-bimodules on `X = Spec R`: the objects of `Mdi(X, O) = DiffBimod k R` flat as
left `O_X`-modules, `R` acting through `actLeft`.
See more: beilinson-drinfeld-hitchin, §7.11.9, Remark (ii).
Catalogue: rt-def-flat-diff-bimodule. -/
def flatDiffBimodule : ObjectProperty (DiffBimod k R) := fun M =>
  letI := Module.compHom M.obj.X (actLeftRingHom k R M.obj)
  Module.Flat R M.obj.X

end AlgebraicGeometry

namespace Algebra

variable (k A M : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M]

/-- A twisted D-module on `Spec A` (Frenkel): a module with a connection `∇` (`O`-linear in
`ξ`, Leibniz) whose curvature `[∇_ξ, ∇_η] - ∇_{[ξ,η]}` is a scalar `ω(ξ, η) ∈ A`. The
`k`-structure of `M` is the one through `A` (`IsScalarTower k A M`), so `k`-linearity of `∇_ξ`
is the source's. `ω` is recorded as data: it is determined by `∇` only on faithful modules.
See more: frenkel-lectures-langlands-cft, §7.2, p. 77, prose and footnote 57.
Catalogue: rt-def-twisted-d-module-3. -/
structure ProjectivelyFlatConnection [Module A M] [Module k M] [IsScalarTower k A M] where
  /-- The connection `ξ ↦ ∇_ξ`. -/
  conn : Derivation k A A → M →ₗ[k] M
  conn_add (ξ η : Derivation k A A) : conn (ξ + η) = conn ξ + conn η
  conn_smul (a : A) (ξ : Derivation k A A) (m : M) : conn (a • ξ) m = a • conn ξ m
  leibniz (ξ : Derivation k A A) (a : A) (m : M) : conn ξ (a • m) = ξ a • m + a • conn ξ m
  /-- The scalar curvature `ω`. -/
  twist : Derivation k A A → Derivation k A A → A
  curvature (ξ η : Derivation k A A) (m : M) :
    conn ξ (conn η m) - conn η (conn ξ m) - conn ⁅ξ, η⁆ m = twist ξ η • m

end Algebra
