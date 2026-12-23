import Canon.AlgebraicGeometry.DModule.Crystal.Stratification
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Algebra.Polynomial.Basic

noncomputable section

universe w v u' v' u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry

/-- The crystal of prestacks `X_dR → X_dR` (identity); its D-prestack is `X`. -/
def DPrestack.trivial (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : DPrestack X where
  horizontal := (Prestack.deRham (Type u)).obj X
  toDeRham := 𝟙 _
  isDisjointUnionLocal := ⟨⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩,
    fun _ _ z _ _ h₁ h₂ => ⟨z, ⟨rfl, h₁, h₂⟩, fun _ hy => hy.1⟩⟩

/-- Degenerate case: for `Y∇ = X_dR` the D-prestack `X ×_{X_dR} X_dR → X` is an isomorphism. -/
theorem DPrestack.isIso_proj_trivial (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    IsIso (DPrestack.trivial X).proj := by
  have : IsIso (DPrestack.trivial X).toDeRham := inferInstanceAs (IsIso (𝟙 _))
  unfold DPrestack.proj DPrestack.total
  infer_instance

/-- The D-prestack square `Y → X → X_dR`, `Y → Y∇ → X_dR` commutes. -/
theorem DPrestack.proj_comp_toDeRham {X : AffineScheme.{u}ᵒᵖ ⥤ Type u} (D : DPrestack X) :
    D.proj ≫ (Prestack.toDeRham (Type u)).app X = pullback.snd _ _ ≫ D.toDeRham :=
  pullback.condition

/-- Non-instance: over the point, no crystal of prestacks has `Y∇(∅) = ∅` (disjoint-union-local
forces `Y∇(∅) = X_dR(∅) = pt`). -/
theorem DPrestack.nonempty_horizontal_empty (D : DPrestack ((Functor.const _).obj PUnit.{u + 1})) :
    Nonempty (D.horizontal.obj (op (AffineScheme.Spec.obj (op (CommRingCat.of PUnit.{u + 1}))))) :=
  ⟨(D.isDisjointUnionLocal.1.2 PUnit.unit).choose⟩

namespace Scheme

namespace CrystalModel

variable {X S Y : Scheme.{u}}

/-- The functor of points of `Y ×_S V` over `V`,
`(W → V) ↦ {y : W → Y | q ∘ y = t ∘ (W → V)}`, for `t : V → S`. -/
def pointsOver (q : Y ⟶ S) {V : Scheme.{u}} (t : V ⟶ S) : (Over V)ᵒᵖ ⥤ Type u where
  obj W := {y : W.unop.left ⟶ Y // y ≫ q = W.unop.hom ≫ t}
  map g := ↾fun y => ⟨g.unop.left ≫ y.1,
    by rw [Category.assoc, y.2, ← Category.assoc, Over.w g.unop]⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- `eqToHom` in `Type` is `cast`. -/
theorem types_eqToHom_apply {A B : Type u} (e : A = B) (y : A) :
    ConcreteCategory.hom (eqToHom e) y = cast e y := by
  subst e; rfl

/-- `cast` between subtypes along equal predicates keeps the value. -/
theorem subtype_cast_val {M : Type u} {P P' : M → Prop} (hP : P = P')
    (e : Subtype P = Subtype P') (y : Subtype P) : (cast e y).1 = y.1 := by
  subst hP; rfl

/-- The composition constraint of `relativeFunctors` is an `eqToIso`. -/
theorem relativeFunctors_mapComp' {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) :
    ∃ e, relativeFunctors.mapComp' f g fg h = eqToIso e := by
  obtain ⟨e, he⟩ : ∃ e, relativeFunctors.mapComp f g = eqToIso e :=
    ⟨_, Functor.toPseudofunctor'_mapComp _ _ _⟩
  exact ⟨_, by rw [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso, he, eqToIso_trans]⟩

/-- Components of an `eqToIso` of functors into presheaves on `Sch/V` are casts. -/
theorem toNatIso_eqToIso_apply {V : Scheme.{u}} {C : Cat.{u + 1, u + 1}}
    {F G : C ⟶ Cat.of ((Over V)ᵒᵖ ⥤ Type u)} (φ : F ≅ G) (e : F = G) (hφ : φ = eqToIso e)
    (P : C) (W : (Over V)ᵒᵖ) (y : (F.toFunctor.obj P).obj W) :
    ConcreteCategory.hom (((Cat.Hom.toNatIso φ).app P).hom.app W) y = cast (by rw [e]) y := by
  subst hφ; subst e; rfl

/-- The composition constraint of `relativeFunctors` does not move a point of
`Y ×_S V`. -/
theorem mapComp'_pointsOver_val {V₀ V₁ V₂ : Scheme.{u}} (q : Y ⟶ S) (t : V₂ ⟶ S)
    (a : V₀ ⟶ V₁) (b : V₁ ⟶ V₂) (W : (Over V₀)ᵒᵖ) (y) :
    ((((Cat.Hom.toNatIso (relativeFunctors.mapComp' b.op.toLoc a.op.toLoc (a ≫ b).op.toLoc
      rfl)).app (pointsOver q t)).hom.app W) y).1 = (y.1 : W.unop.left ⟶ Y) := by
  obtain ⟨e, he⟩ := relativeFunctors_mapComp' b.op.toLoc a.op.toLoc (a ≫ b).op.toLoc rfl
  exact (congrArg Subtype.val (toNatIso_eqToIso_apply _ e he _ W y)).trans
    (subtype_cast_val (funext fun x => by simp) _ _)

/-- The same, at a composable pair of `Inf(X/S)`. -/
theorem mapComp'_pointsOver_val' {p : X ⟶ S} (q : Y ⟶ S) {c c' c'' : InfinitesimalThickening p}
    (f : c ⟶ c') (g : c' ⟶ c'') (W : (Over c.ambient)ᵒᵖ) (y) :
    ((((Cat.Hom.toNatIso (relativeFunctors.mapComp'
      ((InfinitesimalThickening.ambientFunctor p).map g).op.toLoc
      ((InfinitesimalThickening.ambientFunctor p).map f).op.toLoc
      ((InfinitesimalThickening.ambientFunctor p).map (f ≫ g)).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← Functor.map_comp]))).app
        (pointsOver q c''.toS)).hom.app W) y).1 = (y.1 : W.unop.left ⟶ Y) :=
  mapComp'_pointsOver_val q c''.toS f.hom g.hom W y

/-- The crystal of functors of the `S`-scheme `q : Y → S` on `X/S`,
`(U ⊂ V) ↦ Y ×_S V`. -/
def pointsCrystal (p : X ⟶ S) (q : Y ⟶ S) : Crystal relativeFunctors.{u} p where
  obj T := pointsOver q T.toS
  iso f := NatIso.ofComponents
    (fun W => Equiv.toIso
      { toFun := fun y => ⟨y.1, y.2.trans
          ((congrArg (_ ≫ ·) f.comm).symm.trans (Category.assoc _ _ _).symm)⟩
        invFun := fun y => ⟨y.1, y.2.trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) f.comm))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ => rfl)
  iso_comp f g fg h := by
    subst h
    refine Iso.ext (NatTrans.ext (funext fun W => ?_))
    ext y
    exact Subtype.ext (mapComp'_pointsOver_val' q f g W _)

/-- The structure map `𝔸¹_ℤ = Spec ℤ[t] → Spec ℤ`. -/
def affineLineToSpecInt : Spec (CommRingCat.of (Polynomial ℤ)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ))

/-- Model: the crystal of functors of `𝔸¹_ℤ` on `𝔸¹_ℤ / Spec ℤ` (structure map not the
identity, `X = 𝔸¹_ℤ ≠ S = Spec ℤ`): `(U ⊂ V) ↦ 𝔸¹_V`, i.e.
`(W → V) ↦ Hom_{Spec ℤ}(W, 𝔸¹_ℤ) = Γ(W)`. -/
def affineLineRelCrystal :
    CrystalAlong relativeFunctors.{0}
      (InfinitesimalThickening.ambientFunctor affineLineToSpecInt) :=
  pointsCrystal affineLineToSpecInt affineLineToSpecInt

end CrystalModel

/-- The constant prestack with fibre `D` (all pullbacks the identity). -/
abbrev constPrestack (D : Type u') [Category.{v'} D] :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v', u'} :=
  ((Functor.const Scheme.{u}ᵒᵖ).obj (Cat.of D)).toPseudofunctor'

variable {D : Type u'} [Category.{v'} D] {C : Type u} [Category.{v} C] {V : C ⥤ Scheme.{u}}

/-- Degenerate case (constant prestack): the cocycle forces `φ(id) = id`. -/
theorem CrystalAlong.iso_id_hom_const (F : CrystalAlong (constPrestack D) V) (c : C) :
    (F.iso (𝟙 c)).hom = 𝟙 (F.obj c) := by
  have h := congrArg Iso.hom (F.iso_comp (𝟙 c) (𝟙 c) (𝟙 c) (Category.id_comp _))
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Pseudofunctor.mapComp',
    PrelaxFunctor.map₂Iso_eqToIso, Functor.toPseudofunctor'_mapComp, Functor.const_obj_obj,
    Functor.const_obj_map, eqToIso_refl, Iso.trans_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Functor.mapIso_hom, Iso.cancel_iso_hom_left] at h
  exact h.symm.trans (Category.comp_id _)

/-- For the constant prestack the values of a crystal along any `f : c → c'` are isomorphic. -/
theorem CrystalAlong.nonempty_iso_const (F : CrystalAlong (constPrestack D) V) {c c' : C}
    (f : c ⟶ c') : Nonempty (F.obj c ≅ F.obj c') :=
  ⟨F.iso f⟩

variable {X S : Scheme.{u}} {p : X ⟶ S}
  {𝒢 : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w}}

/-- Characterisation, smooth case `X = S`: every thickening of `S/S` retracts onto `S`, so every
stratification on `S/S` is the stratification of a crystal. -/
theorem Stratification.exists_crystal_id (F : Stratification 𝒢 (𝟙 S)) :
    ∃ G : Crystal 𝒢 (𝟙 S), G.toStratification = F :=
  ⟨F.comap (ObjectProperty.lift _ (𝟭 _) fun T => ⟨T.toS, T.comm.trans (Category.comp_id _),
    Category.comp_id _⟩), rfl⟩

/-- `j^*` keeps the thickening `V`: `Inf(Z/S) → Inf(X/S) → Sch` is `(U ⊂ V) ↦ V`. -/
theorem InfinitesimalThickening.map_comp_ambientFunctor {Z : Scheme.{u}} {pZ : Z ⟶ S}
    (j : Z ⟶ X) (hj : j ≫ p = pZ) :
    InfinitesimalThickening.map j hj ⋙ InfinitesimalThickening.ambientFunctor p =
      InfinitesimalThickening.ambientFunctor pZ :=
  rfl

/-- `j^*` exhibits `Inf(Z/S)` as a subcategory of `Inf(X/S)`: it is faithful. -/
theorem InfinitesimalThickening.faithful_map {Z : Scheme.{u}} {pZ : Z ⟶ S} (j : Z ⟶ X)
    (hj : j ≫ p = pZ) : (InfinitesimalThickening.map j hj).Faithful :=
  ⟨fun h => by
    have h' := congrArg InfinitesimalThickening.Hom.hom h
    exact InfinitesimalThickening.Hom.ext h'⟩

/-- `j^*` sends `Inf_Z(Z/S)` into `Inf_X(X/S)` (retractions compose with `j`). -/
theorem InfinitesimalThickening.admitsRetraction_map {Z : Scheme.{u}} {pZ : Z ⟶ S}
    (j : Z ⟶ X) (hj : j ≫ p = pZ) (T : InfinitesimalThickening pZ)
    (hT : InfinitesimalThickening.admitsRetraction pZ T) :
    InfinitesimalThickening.admitsRetraction p ((InfinitesimalThickening.map j hj).obj T) := by
  obtain ⟨r, h₁, h₂⟩ := hT
  refine ⟨r ≫ j, ?_, ?_⟩
  · show T.ι ≫ r ≫ j = T.toX ≫ j
    rw [← Category.assoc, h₁]
  · show (r ≫ j) ≫ p = T.toS
    rw [Category.assoc, hj, h₂]

/-- Restriction along `j` commutes with passing to the stratification (Simpson, remark after
Cor. 8.3): `(j^* F)|_{Inf_Z(Z/S)} = j^*(F|_{Inf_X(X/S)})`. -/
theorem Crystal.toStratification_restrict {Z : Scheme.{u}} {pZ : Z ⟶ S} (j : Z ⟶ X)
    (hj : j ≫ p = pZ) (F : Crystal 𝒢 p) :
    (F.restrict j hj).toStratification = F.toStratification.restrict j hj :=
  rfl

/-- Restriction along the structure map `p : X → S` (not an immersion) of a crystal on `S/S`:
`(p^* F)(U ⊂ V) = F(U ⊂ V)`. -/
theorem Crystal.restrict_obj_structureMap (F : Crystal 𝒢 (𝟙 S)) (T : InfinitesimalThickening p) :
    (F.restrict p (Category.comp_id p)).obj T =
      F.obj ((InfinitesimalThickening.map p (Category.comp_id p)).obj T) :=
  rfl

/-- Crystals of functors: pulling back `P` along `g : V' → V` evaluates `P` at `W → V' → V`. -/
theorem relativeFunctors_map_obj {V' V W : Scheme.{u}} (g : V' ⟶ V) (h : W ⟶ V')
    (P : (Over V)ᵒᵖ ⥤ Type u) :
    ((relativeFunctors.map g.op.toLoc).toFunctor.obj P).obj (op (Over.mk h)) =
      P.obj (op (Over.mk (h ≫ g))) :=
  rfl

/-- Degenerate instance: the terminal crystal of functors (`F(U ⊂ V) = pt`) exists. -/
theorem Crystal.nonempty_relativeFunctors : Nonempty (Crystal relativeFunctors.{u} p) :=
  ⟨{ obj _ := (Functor.const _).obj PUnit.{u + 1}
     iso _ := Iso.refl _
     iso_comp _ _ _ _ := Iso.ext rfl }⟩

end Scheme

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- `id^† = id`. -/
theorem AffineQCoh.dModulePullback_id (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    Q.dModulePullback (𝟙 Y) = 𝟙 _ := by
  rw [AffineQCoh.dModulePullback, CategoryTheory.Functor.map_id]
  exact Q.qcohFunctor.map_id (op _)

/-- `f^† ∘ g^† = (g ∘ f)^†`. -/
theorem AffineQCoh.dModulePullback_comp {Y₁ Y₂ Y₃ : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₂)
    (g : Y₂ ⟶ Y₃) : Q.dModulePullback g ≫ Q.dModulePullback f = Q.dModulePullback (f ≫ g) := by
  rw [AffineQCoh.dModulePullback, AffineQCoh.dModulePullback, AffineQCoh.dModulePullback,
    CategoryTheory.Functor.map_comp]
  exact (Q.qcohFunctor.map_comp ((Prestack.deRham (Type u)).map g).op
    ((Prestack.deRham (Type u)).map f).op).symm

/-- Nilpotents of `Γ(Spec A)` vanish for reduced `A`. -/
theorem AffineScheme.eq_zero_of_isNilpotent (A : CommRingCat.{u}) [_root_.IsReduced A]
    (x : AffineScheme.Γ.obj (op (AffineScheme.equivCommRingCat.inverse.obj (op A))))
    (hx : IsNilpotent x) : x = 0 := by
  let e : AffineScheme.Γ.obj (op (AffineScheme.equivCommRingCat.inverse.obj (op A))) ≅ A :=
    (AffineScheme.equivCommRingCat.counitIso.app (op A)).unop.symm
  have h0 : e.hom x = 0 := _root_.IsReduced.eq_zero _ (hx.map e.hom.hom)
  calc x = e.inv (e.hom x) := (e.hom_inv_id_apply x).symm
    _ = 0 := by rw [h0, map_zero]

/-- `R ↦ {r ∈ R | r nilpotent}`. -/
def nilpotentFunctor : CommRingCat.{u} ⥤ Type u where
  obj R := {x : R // IsNilpotent x}
  map f := ↾fun x => ⟨f x.1, x.2.map f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The prestack `S ↦ {r ∈ Γ(S) | r nilpotent}` (formal neighbourhood of `0 ∈ 𝔸¹`). -/
def nilpotentPrestack : AffineScheme.{u}ᵒᵖ ⥤ Type u := AffineScheme.Γ ⋙ nilpotentFunctor

/-- The zero endomorphism `r ↦ 0` of `nilpotentPrestack`. -/
def nilpotentZero : nilpotentPrestack.{u} ⟶ nilpotentPrestack where
  app S := ↾fun _ => ⟨0, IsNilpotent.zero⟩
  naturality S S' g := by ext x; exact Subtype.ext (map_zero (AffineScheme.Γ.map g).hom).symm

/-- `f^†` sees only `f_dR`: the zero map of the formal neighbourhood of `0` is the identity after
de Rham, so its pullback is the identity. -/
theorem AffineQCoh.dModulePullback_nilpotentZero :
    Q.dModulePullback nilpotentZero = Q.dModulePullback (𝟙 nilpotentPrestack) := by
  have key : (Prestack.deRham (Type u)).map nilpotentZero =
      (Prestack.deRham (Type u)).map (𝟙 nilpotentPrestack) := by
    rw [CategoryTheory.Functor.map_id]
    ext S x
    have : _root_.IsReduced (CommRingCat.reduction.obj
        (AffineScheme.equivCommRingCat.functor.obj S.unop).unop) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
    exact Subtype.ext (AffineScheme.eq_zero_of_isNilpotent _ x.1 x.2).symm
  unfold AffineQCoh.dModulePullback
  rw [key]

end AlgebraicGeometry
