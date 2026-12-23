import Canon.Algebra.Homology.DerivedCategory.SheafCohomology
import Canon.AlgebraicGeometry.DModule.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.CategoryTheory.Sites.LeftExact

  noncomputable section
universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Limits

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤))
include ι

/-- The `k`-algebra structure `k → Γ(X, ⊤) → Γ(X, W)` on `Γ(X, W)`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
Proposition 7.11.8.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
abbrev sectionsAlgebra (W : X.Opens) : Algebra k Γ(X, W) :=
  ((X.presheaf.map (homOfLE le_top).op).hom.comp ι).toAlgebra

/-- Sections of `D_X` over `U` before sheafification: families over the affine `W ⊆ U` of
Grothendieck operators `P_W ∈ D(Γ(X, W))` over `k` with `(P_W f)|_{W'} = P_{W'}(f|_{W'})`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Proposition 7.11.8.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
def diffOpFamilies (U : X.Opens) :
    Subring (∀ W : {W : X.affineOpens // W.1 ≤ U}, AddMonoid.End Γ(X, W.1.1)) where
  carrier := {P | (∀ W, letI := sectionsAlgebra X ι W.1.1
      ∃ Q : Module.End k Γ(X, W.1.1),
        Q ∈ Algebra.diffOp k Γ(X, W.1.1) ∧ ∀ f, Q f = P W f) ∧
    ∀ W W' (h : W'.1.1 ≤ W.1.1) f,
      (X.presheaf.map (homOfLE h).op).hom (P W f) = P W' ((X.presheaf.map (homOfLE h).op).hom f)}
  one_mem' := ⟨fun W => letI := sectionsAlgebra X ι W.1.1; ⟨1, one_mem _, fun _ => rfl⟩,
    fun _ _ _ _ => rfl⟩
  zero_mem' := ⟨fun W => letI := sectionsAlgebra X ι W.1.1; ⟨0, zero_mem _, fun _ => rfl⟩,
    fun _ _ _ _ => map_zero _⟩
  mul_mem' {P P'} hP hP' := ⟨fun W => by
      let := sectionsAlgebra X ι W.1.1
      obtain ⟨Q, hQ, eQ⟩ := hP.1 W; obtain ⟨Q', hQ', eQ'⟩ := hP'.1 W
      exact ⟨Q * Q', mul_mem hQ hQ', fun f => by
        rw [Module.End.mul_apply, eQ', eQ]; rfl⟩,
    fun W W' h f => (hP.2 W W' h _).trans (congrArg (P W') (hP'.2 W W' h f))⟩
  add_mem' {P P'} hP hP' := ⟨fun W => by
      let := sectionsAlgebra X ι W.1.1
      obtain ⟨Q, hQ, eQ⟩ := hP.1 W; obtain ⟨Q', hQ', eQ'⟩ := hP'.1 W
      exact ⟨Q + Q', add_mem hQ hQ', fun f => by rw [LinearMap.add_apply, eQ, eQ']; rfl⟩,
    fun W W' h f => by
      rw [show (P + P') W f = P W f + P' W f from rfl, map_add, hP.2, hP'.2]; rfl⟩
  neg_mem' {P} hP := ⟨fun W => by
      let := sectionsAlgebra X ι W.1.1
      obtain ⟨Q, hQ, eQ⟩ := hP.1 W
      exact ⟨-Q, neg_mem hQ, fun f => by rw [LinearMap.neg_apply, eQ]; rfl⟩,
    fun W W' h f => by rw [show (-P) W f = -P W f from rfl, map_neg, hP.2]; rfl⟩

/-- The presheaf of rings `U ↦ diffOpFamilies X ι U` (restriction drops the affine opens).
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Proposition 7.11.8.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
def diffOpPresheaf : X.Opensᵒᵖ ⥤ RingCat.{u} where
  obj U := RingCat.of (diffOpFamilies X ι U.unop)
  map {_ _} i := RingCat.ofHom
    { toFun := fun P => ⟨fun W => P.1 ⟨W.1, W.2.trans i.unop.le⟩,
        fun W => P.2.1 ⟨W.1, W.2.trans i.unop.le⟩,
        fun W W' h => P.2.2 ⟨W.1, W.2.trans i.unop.le⟩ ⟨W'.1, W'.2.trans i.unop.le⟩ h⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf `D_X` of differential operators: `diffOpPresheaf` sheafified
(`D_X(W) = D(Γ(X, W))`).
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Proposition 7.11.8.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
def diffOpSheaf : Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj (diffOpPresheaf X ι)

/-- `O_X → D_X` before sheafification: `s ∈ Γ(X, U)` goes to the family of left multiplications
by `s|_W` on the affine `W ⊆ U` (operators of order `0`), so `O(U) ⊆ D(U)`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Proposition 7.11.8.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
def toDiffOpPresheaf : X.ringCatSheaf.obj ⟶ diffOpPresheaf X ι where
  app U := RingCat.ofHom (show Γ(X, U.unop) →+* diffOpFamilies X ι U.unop from
    { toFun s := ⟨fun W => AddMonoidHom.mulLeft ((X.presheaf.map (homOfLE W.2).op).hom s),
        fun W => by
          let := sectionsAlgebra X ι W.1.1
          refine ⟨LinearMap.mulLeft k ((X.presheaf.map (homOfLE W.2).op).hom s), ?_,
            fun _ => rfl⟩
          show _ ∈ Algebra.diffOpAlong (AlgHom.id k _)
          refine Submodule.mem_iSup_of_mem 1
            ((Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_)
          rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
          refine LinearMap.ext fun x => ?_
          simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq,
            LinearMap.zero_apply]
          ring,
        fun W W' h f => by
          change (X.presheaf.map (homOfLE h).op).hom
              ((X.presheaf.map (homOfLE W.2).op).hom s * f) =
            (X.presheaf.map (homOfLE W'.2).op).hom s * (X.presheaf.map (homOfLE h).op).hom f
          rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]
          rfl⟩
      map_one' := Subtype.ext <| funext fun W => AddMonoidHom.ext fun x => by
        change (X.presheaf.map (homOfLE W.2).op).hom 1 * x = x
        rw [map_one, one_mul]
      map_mul' s t := Subtype.ext <| funext fun W => AddMonoidHom.ext fun x => by
        change (X.presheaf.map (homOfLE W.2).op).hom (s * t) * x =
          (X.presheaf.map (homOfLE W.2).op).hom s * ((X.presheaf.map (homOfLE W.2).op).hom t * x)
        rw [map_mul, mul_assoc]
      map_zero' := Subtype.ext <| funext fun W => AddMonoidHom.ext fun x => by
        change (X.presheaf.map (homOfLE W.2).op).hom 0 * x = 0
        rw [map_zero, zero_mul]
      map_add' s t := Subtype.ext <| funext fun W => AddMonoidHom.ext fun x => by
        change (X.presheaf.map (homOfLE W.2).op).hom (s + t) * x =
          (X.presheaf.map (homOfLE W.2).op).hom s * x +
            (X.presheaf.map (homOfLE W.2).op).hom t * x
        rw [map_add, add_mul] })
  naturality U V i := by
    ext s : 2
    refine Subtype.ext <| funext fun W => AddMonoidHom.ext fun x => ?_
    exact congrArg (· * x) (congrArg (fun φ : Γ(X, U.unop) ⟶ Γ(X, W.1.1) => φ.hom s)
      (X.presheaf.map_comp i (homOfLE W.2).op)).symm

/-- The morphism of sheaves of rings `O_X → D_X` (`O_X ⊆ D_X`): `toDiffOpPresheaf` followed by
the sheafification unit; it makes `D_X` an `O_X`-module.
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Proposition 7.11.8.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
def toDiffOpSheaf : X.ringCatSheaf ⟶ diffOpSheaf X ι :=
  ⟨toDiffOpPresheaf X ι ≫ toSheafify (Opens.grothendieckTopology X) (diffOpPresheaf X ι)⟩

/-- The ring of global differential operators `D_X = Γ(X, D_X)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §5, unnumbered, p. 93.
Catalogue: rt-not-ring-global-differential-operators-x. -/
abbrev globalDiffOp : RingCat.{u} := (diffOpSheaf X ι).obj.obj (op ⊤)

end AlgebraicGeometry.Scheme

namespace SheafOfModules

variable {X : TopCat.{u}} (𝒜 : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The ring `Γ(X, 𝒜)` as a presheaf of rings on the point, through `⊤ : Opens X`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, p. 77.
Catalogue: rt-con-localization-functor. -/
abbrev pointRing : (Discrete PUnit.{u + 1})ᵒᵖ ⥤ RingCat.{u} :=
  (Functor.fromPUnit.{u} (⊤ : Opens X)).op ⋙ 𝒜.obj

/-- A `Γ(X, 𝒜)`-module as a presheaf of modules on the point.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, p. 77.
Catalogue: rt-con-localization-functor. -/
def pointFunctor :
    ModuleCat.{u} (𝒜.obj.obj (op ⊤)) ⥤ PresheafOfModules.{u} (pointRing 𝒜) where
  obj V :=
    { obj _ := V
      map _ := (ModuleCat.restrictScalarsId' _
        (congrArg RingCat.Hom.hom (𝒜.obj.map_id _))).inv.app V
      map_id _ := rfl
      map_comp _ _ := by ext; rfl }
  map g := { app _ := g, naturality _ := by ext; rfl }

/-- `pointFunctor` is left adjoint to evaluation at the unique object `op ⟨PUnit.unit⟩`
(it is an equivalence).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, p. 77.
Catalogue: rt-con-localization-functor. -/
def pointAdjunction :
    pointFunctor 𝒜 ⊣ PresheafOfModules.evaluation (pointRing 𝒜) (op ⟨PUnit.unit⟩) :=
  Adjunction.mkOfHomEquiv
    { homEquiv V M :=
        { toFun f := f.app _
          invFun g :=
            { app _ := g
              naturality {X Y} f := by
                obtain ⟨⟨⟨⟩⟩⟩ := X; obtain ⟨⟨⟨⟩⟩⟩ := Y
                obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
                ext x
                exact (congrArg (fun φ => φ.hom (g x)) (M.map_id _)).symm }
          left_inv f := by ext ⟨⟨⟨⟩⟩⟩ : 2; rfl
          right_inv _ := rfl } }

/-- The localization functor `Δ(V) = 𝒜 ⊗_A V`, `A = Γ(X, 𝒜)`: `V` on the point, pulled back
along `⊤` (the presheaf `U ↦ 𝒜(U) ⊗_A V`), then sheafified; right exact.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, p. 77.
Catalogue: rt-con-localization-functor. -/
def localization : ModuleCat.{u} (𝒜.obj.obj (op ⊤)) ⥤ SheafOfModules.{u} 𝒜 :=
  pointFunctor 𝒜 ⋙ PresheafOfModules.pullback (𝟙 (pointRing 𝒜)) ⋙
    PresheafOfModules.sheafification (𝟙 𝒜.obj)

/-- `Δ ⊣ Γ(X, -)`: `pointAdjunction`, the pullback/pushforward adjunction along `⊤` and the
sheafification adjunction, composed (`Γ(X, -)` is forget, pushforward to `⊤`, evaluation).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, p. 77.
Catalogue: rt-con-localization-functor. -/
def localizationAdjunction : localization 𝒜 ⊣ evaluation.{u} 𝒜 (op ⊤) :=
  Adjunction.ofNatIsoRight (((pointAdjunction 𝒜).comp
    (PresheafOfModules.pullbackPushforwardAdjunction (𝟙 (pointRing 𝒜)))).comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 𝒜.obj)))
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

/-- The unit `λ_V : V → Γ(X, Δ(V))` of `localizationAdjunction` (`Δ = localization 𝒜`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §5, unnumbered, p. 93.
Catalogue: rt-con-unit-map-d-x-module-global-sections-induced-quasicoherent-mo. -/
def localizationUnit : 𝟭 _ ⟶ localization 𝒜 ⋙ evaluation.{u} 𝒜 (op ⊤) :=
  (localizationAdjunction 𝒜).unit

/-- The counit `μ_V : Δ(Γ(X, V)) → V` of `localizationAdjunction` (`Δ = localization 𝒜`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §5, unnumbered, p. 94.
Catalogue: rt-con-counit-map-induced-module-global-sections-back-quasicoherent. -/
def localizationCounit : evaluation.{u} 𝒜 (op ⊤) ⋙ localization 𝒜 ⟶ 𝟭 _ :=
  (localizationAdjunction 𝒜).counit

end SheafOfModules

/-- The induction functor `Δ(V) = D_X ⊗_{D_X} V` from `D_X`-modules to `D_X`-modules.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §5, unnumbered, p. 93.
Catalogue: rt-con-induction-functor-d-x-modules-quasicoherent-d-x-modules-proj. -/
abbrev AlgebraicGeometry.Scheme.diffOpLocalization {k : Type u} [CommRing k] (X : Scheme.{u})
    (ι : k →+* Γ(X, ⊤)) :
    ModuleCat.{u} ((X.diffOpSheaf ι).obj.obj (op ⊤)) ⥤ SheafOfModules.{u} (X.diffOpSheaf ι) :=
  SheafOfModules.localization (X.diffOpSheaf ι)

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Abelian C] [Category D] (Γ : C ⥤ D)

variable [Γ.kernel.IsSerreClass]

/-- The quotient functor `Q : C ⥤ QMqc` onto the quotient of `C` (for `Mqc(D_λ)`) by the Serre
subcategory `Γ.kernel` of the `M` with `Γ(M) = 0` (Mathlib's localization at `isoModSerre`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §1,
unnumbered, prose definition before Theorem 1.2.
Catalogue: rt-con-quotient-category-qmqc. -/
abbrev serreQuotientFunctor : C ⥤ Γ.kernel.isoModSerre.Localization :=
  Γ.kernel.isoModSerre.Q

end CategoryTheory.Functor
