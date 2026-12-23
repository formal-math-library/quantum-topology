import Canon.AlgebraicGeometry.DModule.Crystal
import Canon.AlgebraicGeometry.DModule.DeRhamStack
import Canon.AlgebraicGeometry.DModule.DirectImage

noncomputable section

universe w v u' v' u'' v'' u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry

namespace Prestack

/-- A map `q : Y → Z` of prestacks is disjoint-union-local: `Y(∅) → Z(∅)` is bijective, and for
`S₁ ⊔ S₂ = Spec (R₁ × R₂)` a point of `Z(S₁ ⊔ S₂)` with lifts `y_i ∈ Y(S_i)` of its restrictions
lifts uniquely to `Y(S₁ ⊔ S₂)` restricting to `y₁`, `y₂`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.4.1, unnumbered.
Catalogue: rt-def-crystal-prestacks. -/
def IsDisjointUnionLocal {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (q : Y ⟶ Z) : Prop :=
  Function.Bijective (q.app (op (AffineScheme.Spec.obj (op (CommRingCat.of PUnit.{u + 1}))))) ∧
  ∀ (R₁ R₂ : CommRingCat.{u}) (z : Z.obj (op (AffineScheme.Spec.obj (op (.of (R₁ × R₂))))))
    (y₁ : Y.obj (op (AffineScheme.Spec.obj (op R₁))))
    (y₂ : Y.obj (op (AffineScheme.Spec.obj (op R₂)))),
    Z.map (AffineScheme.Spec.map (CommRingCat.ofHom (RingHom.fst R₁ R₂)).op).op z = q.app _ y₁ →
    Z.map (AffineScheme.Spec.map (CommRingCat.ofHom (RingHom.snd R₁ R₂)).op).op z = q.app _ y₂ →
    ∃! y, q.app _ y = z ∧
      Y.map (AffineScheme.Spec.map (CommRingCat.ofHom (RingHom.fst R₁ R₂)).op).op y = y₁ ∧
      Y.map (AffineScheme.Spec.map (CommRingCat.ofHom (RingHom.snd R₁ R₂)).op).op y = y₂

end Prestack

/-- A crystal of prestacks over `X`: a disjoint-union-local prestack `Y∇ → X_dR`; the D-prestack
it defines is `DPrestack.total`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.4.1, unnumbered.
Catalogue: rt-def-crystal-prestacks. -/
structure DPrestack (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) where
  /-- The prestack `Y∇`. -/
  horizontal : AffineScheme.{u}ᵒᵖ ⥤ Type u
  /-- The map `Y∇ → X_dR`. -/
  toDeRham : horizontal ⟶ (Prestack.deRham (Type u)).obj X
  isDisjointUnionLocal : Prestack.IsDisjointUnionLocal toDeRham

namespace DPrestack

variable {X : AffineScheme.{u}ᵒᵖ ⥤ Type u} (D : DPrestack X)

/-- The D-prestack `Y = X ×_{X_dR} Y∇` over `X`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.4.1, unnumbered.
Catalogue: rt-def-crystal-prestacks. -/
def total : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  pullback ((Prestack.toDeRham (Type u)).app X) D.toDeRham

/-- The structure map `Y → X` of the D-prestack.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.4.1, unnumbered.
Catalogue: rt-def-crystal-prestacks. -/
def proj : D.total ⟶ X := pullback.fst _ _

end DPrestack

namespace Scheme

/-- A crystal of `𝒢`-objects along `V : C ⥤ Sch`: `F(c) ∈ 𝒢(V c)` and `φ(f) : F(c) ≅ f^* F(c')`
for `f : c → c'`, with `φ(g ∘ f) = f^* φ(g) ∘ φ(f)` up to the constraint `(g f)^* ≅ f^* g^*`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered (subsection 'Representability').
Catalogue: rt-def-crystal-functors-stratification-functors-stack. -/
structure CrystalAlong (𝒢 : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w})
    {C : Type u'} [Category.{v'} C] (V : C ⥤ Scheme.{u}) where
  /-- The object `F(c)` over `V c`. -/
  obj (c : C) : 𝒢.obj (.mk (op (V.obj c)))
  /-- The isomorphism `φ(f) : F(c) ≅ f^* F(c')`. -/
  iso {c c' : C} (f : c ⟶ c') : obj c ≅ (𝒢.map (V.map f).op.toLoc).toFunctor.obj (obj c')
  iso_comp {c c' c'' : C} (f : c ⟶ c') (g : c' ⟶ c'') (fg : c ⟶ c'') (h : f ≫ g = fg) :
    iso fg ≪≫ (Cat.Hom.toNatIso (𝒢.mapComp' (V.map g).op.toLoc (V.map f).op.toLoc
      (V.map fg).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← V.map_comp, h]))).app
        (obj c'') = iso f ≪≫ (𝒢.map (V.map f).op.toLoc).toFunctor.mapIso (iso g)

variable {𝒢 : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w}}
  {C : Type u'} [Category.{v'} C] {V : C ⥤ Scheme.{u}}

/-- The restriction `Φ^* F` of a crystal along `Φ : C' ⥤ C`: `(Φ^* F)(c) = F(Φ c)`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered remark after Corollary 8.3.
Catalogue: rt-con-restriction-crystal-along-morphism-s-schemes. -/
def CrystalAlong.comap {C' : Type u''} [Category.{v''} C'] (Φ : C' ⥤ C) (F : CrystalAlong 𝒢 V) :
    CrystalAlong 𝒢 (Φ ⋙ V) where
  obj c := F.obj (Φ.obj c)
  iso f := F.iso (Φ.map f)
  iso_comp f g fg h := F.iso_comp (Φ.map f) (Φ.map g) (Φ.map fg) (by rw [← h, Φ.map_comp])

variable {X S Z : Scheme.{u}} {p : X ⟶ S} {pZ : Z ⟶ S}

variable (p) in
/-- `(U ⊂ V) ↦ V` on `Inf(X/S)`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered (subsection 'Representability').
Catalogue: rt-def-crystal-functors-stratification-functors-stack. -/
def InfinitesimalThickening.ambientFunctor : InfinitesimalThickening p ⥤ Scheme.{u} where
  obj T := T.ambient
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `Inf(Z/S) → Inf(X/S)` along an `S`-morphism `j : Z → X`: `(U ⊂ V)` with `U → Z`
goes to `(U ⊂ V)` with `U → Z → X`; `j` is arbitrary (no smoothness, no immersion).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered remark after Corollary 8.3.
Catalogue: rt-con-restriction-crystal-along-morphism-s-schemes. -/
def InfinitesimalThickening.map (j : Z ⟶ X) (hj : j ≫ p = pZ) :
    InfinitesimalThickening pZ ⥤ InfinitesimalThickening p where
  obj T := ⟨T.sub, T.ambient, T.toX ≫ j, T.toS, T.ι, T.isClosedImmersion,
    by rw [T.comm, Category.assoc, hj], T.nilpotent⟩
  map f := ⟨f.hom, f.comm, by
    obtain ⟨g, hg, hg'⟩ := f.restrict
    exact ⟨g, hg, (Category.assoc g _ j).symm.trans (congrArg (· ≫ j) hg')⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `Inf_Z(Z/S) → Inf_X(X/S)` along an `S`-morphism `j : Z → X`:
`InfinitesimalThickening.map j` on thickenings admitting an `S`-retraction, a retraction
`r : V → Z` giving `r ≫ j : V → X`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered remark after Corollary 8.3.
Catalogue: rt-con-restriction-crystal-along-morphism-s-schemes. -/
def InfinitesimalThickening.mapAdmitsRetraction (j : Z ⟶ X) (hj : j ≫ p = pZ) :
    (InfinitesimalThickening.admitsRetraction pZ).FullSubcategory ⥤
      (InfinitesimalThickening.admitsRetraction p).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ InfinitesimalThickening.map j hj) fun T => by
    obtain ⟨r, h₁, h₂⟩ := T.2
    exact ⟨r ≫ j, by
      show T.1.ι ≫ r ≫ j = T.1.toX ≫ j
      rw [← Category.assoc, h₁], by
      show (r ≫ j) ≫ p = T.1.toS
      rw [Category.assoc, hj, h₂]⟩

variable (𝒢 p) in
/-- A crystal of `𝒢`-objects on `X/S`: a crystal along `(U ⊂ V) ↦ V` on `Inf(X/S)`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered (subsection 'Representability').
Catalogue: rt-def-crystal-functors-stratification-functors-stack. -/
abbrev Crystal : Type _ := CrystalAlong 𝒢 (InfinitesimalThickening.ambientFunctor p)

variable (𝒢 p) in
/-- A stratification of `𝒢`-objects on `X/S`: a crystal along `(U ⊂ V) ↦ V` on `Inf_X(X/S)`,
the thickenings admitting an `S`-retraction `V → X`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered (subsection 'Representability').
Catalogue: rt-def-crystal-functors-stratification-functors-stack. -/
abbrev Stratification : Type _ :=
  CrystalAlong 𝒢 ((InfinitesimalThickening.admitsRetraction p).ι ⋙
    InfinitesimalThickening.ambientFunctor p)

/-- The stratification of a crystal: its restriction from `Inf(X/S)` to `Inf_X(X/S)`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered (subsection 'Representability').
Catalogue: rt-def-crystal-functors-stratification-functors-stack. -/
def Crystal.toStratification (F : Crystal 𝒢 p) : Stratification 𝒢 p := F.comap (ObjectProperty.ι _)

/-- The restriction `j^* F` of a crystal on `X/S` along an `S`-morphism `j : Z → X`, a crystal on
`Z/S` (`map j ⋙ ambientFunctor p` is `ambientFunctor pZ`).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered remark after Corollary 8.3.
Catalogue: rt-con-restriction-crystal-along-morphism-s-schemes. -/
def Crystal.restrict (j : Z ⟶ X) (hj : j ≫ p = pZ) (F : Crystal 𝒢 p) : Crystal 𝒢 pZ :=
  F.comap (InfinitesimalThickening.map j hj)

/-- The restriction `j^* F` of a stratification on `X/S` along an `S`-morphism `j : Z → X`, a
stratification on `Z/S`: `(j^* F)(U ⊂ V) = F(U ⊂ V)` along `mapAdmitsRetraction j`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered remark after Corollary 8.3.
Catalogue: rt-con-restriction-crystal-along-morphism-s-schemes. -/
def Stratification.restrict (j : Z ⟶ X) (hj : j ≫ p = pZ) (F : Stratification 𝒢 p) :
    Stratification 𝒢 pZ :=
  F.comap (InfinitesimalThickening.mapAdmitsRetraction j hj)

/-- `V ↦ ` presheaves on `Sch/V`, pulled back along `g : V' → V` by precomposition with
`Sch/V' → Sch/V`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered (subsection 'Representability').
Catalogue: rt-def-crystal-functors-stratification-functors-stack. -/
def relativeFunctorsFunctor : Scheme.{u}ᵒᵖ ⥤ Cat.{u + 1, u + 1} where
  obj V := Cat.of ((Over V.unop)ᵒᵖ ⥤ Type u)
  map g := ((Functor.whiskeringLeft _ _ (Type u)).obj (Over.map g.unop).op).toCatHom
  map_id V := by simp only [unop_id, Over.mapId_eq]; rfl
  map_comp f g := by simp only [unop_comp, Over.mapComp_eq]; rfl

/-- The prestack of functors `Sch/V → Set` over schemes, whose crystals (`Crystal`) and
stratifications (`Stratification`) are Simpson's crystals and stratifications of functors.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §8, unnumbered (subsection 'Representability').
Catalogue: rt-def-crystal-functors-stratification-functors-stack. -/
def relativeFunctors : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1} :=
  relativeFunctorsFunctor.toPseudofunctor'

end Scheme

/-- The pullback `f^† = (f_dR)^* : D-mod(Y₂) → D-mod(Y₁)` along a map `f : Y₁ → Y₂` of prestacks,
`D-mod(Y) = QCoh(Y_dR)`.
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §3.1.2, unnumbered.
Catalogue: rt-con-pullback-f-d-modules. -/
def AffineQCoh.dModulePullback {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
    {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₂) :
    Q.qcoh ((Prestack.deRham (Type u)).obj Y₂) ⟶ Q.qcoh ((Prestack.deRham (Type u)).obj Y₁) :=
  Q.pullbackPrestack ((Prestack.deRham (Type u)).map f)

end AlgebraicGeometry
