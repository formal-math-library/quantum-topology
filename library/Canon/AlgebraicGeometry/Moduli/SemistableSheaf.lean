import Canon.AlgebraicGeometry.GIT.Quotient
import Canon.AlgebraicGeometry.DModule.LambdaModule
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Flat.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.Scheme

variable {X S T : Scheme.{u}} (f : X ⟶ S)

/-- Base change `X_{T'} = X ×_S T' ⟶ X ×_S T = X_T` along `h : T' ⟶ T` over `S`.
See more: simpson-moduli-i, p. 63, prose (§ Hilbert schemes).
Catalogue: rt-con-hilbert-scheme. -/
noncomputable def baseChangeMap {T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T)
    (w : h ≫ g = g') : pullback f g' ⟶ pullback f g :=
  pullback.lift (pullback.fst f g') (pullback.snd f g' ≫ h) (by
    rw [Category.assoc, w, pullback.condition])

/-- `X_{T'} ⟶ X_T ⟶ X` is the projection `X_{T'} ⟶ X`. -/
@[reassoc (attr := simp)]
lemma baseChangeMap_fst {T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T)
    (w : h ≫ g = g') : baseChangeMap f h w ≫ pullback.fst f g = pullback.fst f g' :=
  pullback.lift_fst _ _ _

/-- `X_{T'} ⟶ X_T ⟶ T` is `X_{T'} ⟶ T' ⟶ T`. -/
@[reassoc (attr := simp)]
lemma baseChangeMap_snd {T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T)
    (w : h ≫ g = g') : baseChangeMap f h w ≫ pullback.snd f g = pullback.snd f g' ≫ h :=
  pullback.lift_snd _ _ _

/-- `E` on `Y` is flat over `T` along `p : Y ⟶ T`: every stalk `E_y` is a flat `𝒪_{T,p(y)}`-module.
See more: simpson-moduli-i, p. 58-59, prose (§ The relative case).
Catalogue: rt-def-relative-semistability-2. -/
def Modules.IsStalkwiseFlatOver {Y : Scheme.{u}} (p : Y ⟶ T) (E : Y.Modules) : Prop :=
  ∀ y : Y,
    let M : _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) := E.val
    letI := Module.compHom (TopCat.Presheaf.stalk (C := Ab.{u}) (X := Y) M.presheaf y)
      (p.stalkMap y).hom
    Module.Flat (T.presheaf.stalk (p y))
      (TopCat.Presheaf.stalk (C := Ab.{u}) (X := Y) M.presheaf y)

/-- A relatively very ample `𝒪_X(1)` on `f : X ⟶ S`, with the Hilbert-polynomial data of every fibre
`X_s`, `s : Spec K ⟶ S`: over the base field `K`, with twist `⊗ 𝒪_X(1)|_{X_s}`. Only local freeness
of `𝒪_X(1)` is imposed (not rank one, nor very ampleness).
See more: simpson-moduli-i, p. 63, prose (§ Hilbert schemes).
Catalogue: rt-con-hilbert-scheme. -/
structure RelativePolarisation where
  /-- The sheaf `𝒪_X(1)`. -/
  twistingSheaf : X.Modules
  isLocallyFree : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) twistingSheaf
  /-- The Hilbert-polynomial data of the fibre `X_s`. -/
  fibre : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S), (pullback f s).HilbertPolynomialData
  baseField_fibre : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S),
    ∃ e : (fibre K s).baseField ≃+* K, (fibre K s).structureMorphism ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) = pullback.snd f s
  twist_fibre : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S), (fibre K s).twist =
    Modules.tensorRight ((Modules.pullback (pullback.fst f s)).obj twistingSheaf)

variable {f}

/-- A coherent `E` on `X_T` (`g : T ⟶ S`) flat over `T` whose fibres all have Hilbert polynomial
`P`.
See more: simpson-moduli-i, p. 63, prose (§ Hilbert schemes).
Catalogue: rt-con-hilbert-scheme. -/
def RelativePolarisation.IsFlatFamily (Pol : RelativePolarisation f) (g : T ⟶ S)
    (P : Polynomial ℚ) (E : (pullback f g).Modules) : Prop :=
  SheafOfModules.IsFinitePresentation (R := (pullback f g).ringCatSheaf) E ∧
    E.IsStalkwiseFlatOver (pullback.snd f g) ∧ ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ T),
      (Pol.fibre K (t ≫ g)).hilbertPoly ((Modules.pullback (baseChangeMap f t rfl)).obj E) = P

/-- `q : F_{T'} ↠ G` is the pullback of `π : F_T ↠ E` along `h : T' ⟶ T` over `S`: an isomorphism
`G ≅ h^* E` under `F_{T'} ≅ h^* F_T`.
See more: simpson-moduli-i, p. 63, prose (§ Hilbert schemes).
Catalogue: rt-con-hilbert-scheme. -/
def IsPullbackQuotient {F : X.Modules} {T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T)
    (w : h ≫ g = g') {E : (pullback f g).Modules}
    (π : (Modules.pullback (pullback.fst f g)).obj F ⟶ E)
    {G : (pullback f g').Modules} (q : (Modules.pullback (pullback.fst f g')).obj F ⟶ G) : Prop :=
  ∃ e : G ≅ (Modules.pullback (baseChangeMap f h w)).obj E, q ≫ e.hom =
    ((Modules.pullbackComp (baseChangeMap f h w) (pullback.fst f g)).app F ≪≫
      (Modules.pullbackCongr (baseChangeMap_fst f h w)).app F).inv ≫
        (Modules.pullback (baseChangeMap f h w)).map π

/-- The Quot (Hilbert) scheme `Hilb(F, P) ⟶ S` of a sheaf `F` on `X`: a universal quotient
`F_Q ↠ E` flat over `Q` with Hilbert polynomial `P`, of which every such quotient on `X_T` is the
pullback along a unique `T ⟶ Q` over `S`.
See more: simpson-moduli-i, p. 63, prose (§ Hilbert schemes).
See more: simpson-moduli-i, p. 50, prose.
Catalogue: rt-con-hilbert-scheme. -/
structure QuotScheme (Pol : RelativePolarisation f) (F : X.Modules) (P : Polynomial ℚ) where
  /-- The scheme `Hilb(F, P)`. -/
  scheme : Scheme.{u}
  /-- Its structure morphism to `S`. -/
  toBase : scheme ⟶ S
  /-- The universal quotient `E`. -/
  quotient : (pullback f toBase).Modules
  /-- The universal quotient map `F_Q ↠ E`. -/
  π : (Modules.pullback (pullback.fst f toBase)).obj F ⟶ quotient
  epi_π : Epi π
  isFlatFamily : Pol.IsFlatFamily toBase P quotient
  universal : ∀ {T : Scheme.{u}} (g : T ⟶ S) (G : (pullback f g).Modules)
    (q : (Modules.pullback (pullback.fst f g)).obj F ⟶ G), Epi q → Pol.IsFlatFamily g P G →
      ∃! h : T ⟶ scheme, ∃ w : h ≫ toBase = g, IsPullbackQuotient h w π q

namespace QuotScheme

variable {Pol : RelativePolarisation f} {F : X.Modules} {P : Polynomial ℚ} (Q : QuotScheme Pol F P)

/-- The fibre `E_x` of the universal quotient over `X_{κ(x)}`, `x ∈ Hilb(F, P)`.
See more: simpson-moduli-i, §1, unnumbered (p. 66, prose).
Catalogue: rt-def-closed-subscheme-hilb-pure-dimension-d-quotients. -/
noncomputable def fibre (x : Q.scheme) :
    (pullback f (Q.scheme.fromSpecResidueField x ≫ Q.toBase)).Modules :=
  (Modules.pullback (baseChangeMap f (Q.scheme.fromSpecResidueField x) rfl)).obj Q.quotient

/-- The polarisation data of the fibre `X_{κ(x)}`, `x ∈ Hilb(F, P)`.
See more: simpson-moduli-i, §1, unnumbered (p. 66, prose).
Catalogue: rt-con-git-construction-moduli-space-semistable-sheaves. -/
noncomputable abbrev fibrePolarisation (x : Q.scheme) :=
  Pol.fibre (Q.scheme.residueField x) (Q.scheme.fromSpecResidueField x ≫ Q.toBase)

/-- The points `x` at which the quotient `E_x` is of pure dimension `d`.
See more: simpson-moduli-i, §1, unnumbered (p. 66, prose).
Catalogue: rt-def-closed-subscheme-hilb-pure-dimension-d-quotients. -/
def pureLocus (d : WithBot ℕ∞) : Set Q.scheme :=
  {x | (Q.fibre x).IsPure ∧ (Q.fibre x).dimension = d}

/-- `Hilb(F, P, d)`: the scheme-theoretic closure of the open subscheme on the interior of (by
openness, all of) the pure-dimension-`d` locus.
See more: simpson-moduli-i, §1, unnumbered (p. 66, prose).
Catalogue: rt-def-closed-subscheme-hilb-pure-dimension-d-quotients. -/
noncomputable abbrev pureClosureι (d : WithBot ℕ∞) :
    (Scheme.Opens.ι (TopologicalSpace.Opens.interior (Q.pureLocus d))).image ⟶ Q.scheme :=
  (Scheme.Opens.ι (TopologicalSpace.Opens.interior (Q.pureLocus d))).imageι

/-- The section `ξ_Q : Q ⟶ X_Q` induced by a section `ξ : S ⟶ X` of `f`.
See more: simpson-moduli-i, p. 124, prose (definition of the frame bundle Hilb_fr(W,ξ,P)).
Catalogue: rt-def-frame-bundle-hilbert-scheme. -/
noncomputable def sectionOver (ξ : S ⟶ X) (hξ : ξ ≫ f = 𝟙 S) : Q.scheme ⟶ pullback f Q.toBase :=
  pullback.lift (Q.toBase ≫ ξ) (𝟙 _) (by
    rw [Category.assoc, hξ, Category.comp_id, Category.id_comp])

/-- The frame bundle `Hilb_fr(W, ξ, P) ⟶ Hilb(W, P)`: pairs of a quotient `E` and a frame
`β : ξ^* E ≅ 𝒪^n`, i.e. the frame bundle of `ξ_Q^* E` for the universal quotient `E`.
See more: simpson-moduli-i, p. 124, prose (definition of the frame bundle Hilb_fr(W,ξ,P)).
Catalogue: rt-def-frame-bundle-hilbert-scheme. -/
abbrev FrameBundle (ξ : S ⟶ X) (hξ : ξ ≫ f = 𝟙 S) (n : ℕ) :=
  Scheme.FrameBundle ((Modules.pullback (Q.sectionOver ξ hξ)).obj Q.quotient) n

end QuotScheme

/-- `E` on `X_T` is relatively `φ`-(semi)stable with Hilbert polynomial `P` (`φ` = μ- or p-,
semistable or stable): coherent, flat over `T`, each fibre with polynomial `P`, and `φ` (which
includes purity) on every geometric fibre.
See more: simpson-moduli-i, p. 58-59, prose (§ The relative case).
Catalogue: rt-def-relative-semistability-2. -/
def RelativePolarisation.IsRelativelySemistable (Pol : RelativePolarisation f)
    (φ : ∀ {Y : Scheme.{u}}, Y.HilbertPolynomialData → Y.Modules → Prop) (g : T ⟶ S)
    (P : Polynomial ℚ) (E : (pullback f g).Modules) : Prop :=
  Pol.IsFlatFamily g P E ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
    φ (Pol.fibre K (t ≫ g)) ((Modules.pullback (baseChangeMap f t rfl)).obj E)

/-- The pushforward `p_* R` of a sheaf of rings `R` on `Y` along `p : Y ⟶ Z`.
See more: simpson-moduli-i, p. 92, prose (⸢The relative case⸣).
Catalogue: rt-def-relative-semistability. -/
noncomputable abbrev ringPushforward {Y Z : Scheme.{u}} (p : Y ⟶ Z)
    (R : Sheaf (_root_.Opens.grothendieckTopology Y) RingCat.{u}) :
    Sheaf (_root_.Opens.grothendieckTopology Z) RingCat.{u} :=
  ((TopologicalSpace.Opens.map p.base).sheafPushforwardContinuous RingCat.{u} _ _).obj R

set_option backward.isDefEq.respectTransparency.types false in
/-- A sheaf of rings `Λ` under `𝒪_X` with its base changes `Λ_T` under `𝒪_{X_T}` (`g : T ⟶ S`): ring
maps `Λ ⟶ (X_T ⟶ X)_* Λ_T` and `Λ_T ⟶ (X_{T'} ⟶ X_T)_* Λ_{T'}` under the structure sheaves, which
exhibit `Λ_T = 𝒪_{X_T} ⊗ p^{-1} Λ`: extension of scalars along them lifts the pullback of underlying
sheaves, and the two extensions of scalars `Λ ⟶ Λ_T ⟶ Λ_{T'}` and `Λ ⟶ Λ_{T'}` agree.
See more: simpson-moduli-i, p. 92, prose (⸢The relative case⸣).
Catalogue: rt-def-relative-semistability. -/
structure RelativeLambda (f : X ⟶ S) where
  /-- The sheaf of rings `Λ` on `X`. -/
  sheaf : Sheaf (_root_.Opens.grothendieckTopology X) RingCat.{u}
  /-- `𝒪_X ⟶ Λ`. -/
  unitX : X.ringCatSheaf ⟶ sheaf
  /-- The base change `Λ_T` on `X_T`. -/
  ring : ∀ {T : Scheme.{u}} (g : T ⟶ S), Sheaf (_root_.Opens.grothendieckTopology
    (pullback f g : Scheme.{u}))
    RingCat.{u}
  /-- `𝒪_{X_T} ⟶ Λ_T`. -/
  unit : ∀ {T : Scheme.{u}} (g : T ⟶ S), (pullback f g).ringCatSheaf ⟶ ring g
  /-- `Λ ⟶ (X_T ⟶ X)_* Λ_T`. -/
  toRing : ∀ {T : Scheme.{u}} (g : T ⟶ S), sheaf ⟶ ringPushforward (pullback.fst f g) (ring g)
  unitX_toRing : ∀ {T : Scheme.{u}} (g : T ⟶ S), unitX ≫ toRing g =
    (pullback.fst f g).toRingCatSheafHom ≫ ((TopologicalSpace.Opens.map
      (pullback.fst f g).base).sheafPushforwardContinuous RingCat.{u} _ _).map (unit g)
  /-- `Λ_T ⟶ (X_{T'} ⟶ X_T)_* Λ_{T'}` along `h : T' ⟶ T` over `S`. -/
  transition : ∀ {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T) (w : h ≫ g = g'),
    ring g ⟶ ringPushforward (baseChangeMap f h w) (ring g')
  unit_transition : ∀ {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T)
    (w : h ≫ g = g'), unit g ≫ transition h w = (baseChangeMap f h w).toRingCatSheafHom ≫
      ((TopologicalSpace.Opens.map (baseChangeMap f h w).base).sheafPushforwardContinuous
        RingCat.{u} _ _).map (unit g')
  toRing_underlying : ∀ {T : Scheme.{u}} (g : T ⟶ S),
    Nonempty (SheafOfModules.pullback.{u} (toRing g) ⋙ underlyingModule (unit g) ≅
      underlyingModule unitX ⋙ Modules.pullback (pullback.fst f g))
  transition_underlying : ∀ {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T)
    (w : h ≫ g = g'), Nonempty (SheafOfModules.pullback.{u} (transition h w) ⋙
      underlyingModule (unit g') ≅
        underlyingModule (unit g) ⋙ Modules.pullback (baseChangeMap f h w))
  toRing_transition : ∀ {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T)
    (w : h ≫ g = g'), Nonempty (SheafOfModules.pullback.{u} (toRing g) ⋙
      SheafOfModules.pullback.{u} (transition h w) ≅ SheafOfModules.pullback.{u} (toRing g'))

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change `Λ_T-Mod ⥤ Λ_{T'}-Mod` along `h : T' ⟶ T` over `S`: extension of scalars
`E ↦ Λ_{T'} ⊗ h^{-1} E` along `Λ_T ⟶ (X_{T'} ⟶ X_T)_* Λ_{T'}`.
See more: simpson-moduli-i, p. 92, prose (⸢The relative case⸣).
Catalogue: rt-def-relative-semistability. -/
noncomputable def RelativeLambda.baseChange (L : RelativeLambda f) {T T' : Scheme.{u}}
    {g : T ⟶ S} {g' : T' ⟶ S} (h : T' ⟶ T) (w : h ≫ g = g') :
    SheafOfModules.{u} (L.ring g) ⥤ SheafOfModules.{u} (L.ring g') :=
  SheafOfModules.pullback.{u} (L.transition h w)

set_option backward.isDefEq.respectTransparency.types false in
/-- `Λ = 𝒪_X`, Simpson's first example: `Λ_T = 𝒪_{X_T}` with `𝟙` as the structure maps, the maps of
structure sheaves as ring maps, and base change of modules the pullback `(X_{T'} ⟶ X_T)^*`.
See more: simpson-moduli-i, p. 92, prose (⸢The relative case⸣).
Catalogue: rt-def-relative-semistability. -/
noncomputable def RelativeLambda.structureSheaf (f : X ⟶ S) : RelativeLambda f where
  sheaf := X.ringCatSheaf
  unitX := 𝟙 _
  ring g := (pullback f g).ringCatSheaf
  unit _ := 𝟙 _
  toRing g := (pullback.fst f g).toRingCatSheafHom
  unitX_toRing _ := by erw [Category.id_comp]
  transition h w := (baseChangeMap f h w).toRingCatSheafHom
  unit_transition _ _ := by
    erw [Category.id_comp]
  toRing_underlying g := ⟨(Modules.pullback (pullback.fst f g)).rightUnitor ≪≫
    (Modules.pullback (pullback.fst f g)).leftUnitor.symm⟩
  transition_underlying h w := ⟨(Modules.pullback (baseChangeMap f h w)).rightUnitor ≪≫
    (Modules.pullback (baseChangeMap f h w)).leftUnitor.symm⟩
  toRing_transition h w := ⟨Modules.pullbackComp (baseChangeMap f h w) (pullback.fst f _) ≪≫
    Modules.pullbackCongr (baseChangeMap_fst f h w)⟩

/-- A `Λ_T`-module `E` is relatively `φ`-(semi)stable with Hilbert polynomial `P`: its underlying
sheaf is coherent, flat over `T` with fibre polynomial `P`, and `φ` holds on every geometric fibre.
See more: simpson-moduli-i, p. 92, prose (⸢The relative case⸣).
Catalogue: rt-def-relative-semistability. -/
def RelativeLambda.IsRelativelySemistable (L : RelativeLambda f) (Pol : RelativePolarisation f)
    (φ : ∀ {Y : Scheme.{u}} {Λ : Sheaf (_root_.Opens.grothendieckTopology Y) RingCat.{u}},
      (Y.ringCatSheaf ⟶ Λ) → Y.HilbertPolynomialData → SheafOfModules.{u} Λ → Prop)
    (g : T ⟶ S) (P : Polynomial ℚ) (E : SheafOfModules.{u} (L.ring g)) : Prop :=
  Pol.IsFlatFamily g P ((underlyingModule (L.unit g)).obj E) ∧ ∀ (K : Type u) [Field K]
    [IsAlgClosed K] (t : Spec (.of K) ⟶ T), φ (L.unit (t ≫ g)) (Pol.fibre K (t ≫ g))
      ((L.baseChange t rfl).obj E)

namespace HilbertPolynomialData

variable {Y : Scheme.{u}} {Λ : Sheaf (_root_.Opens.grothendieckTopology Y) RingCat.{u}}
  (H : Y.HilbertPolynomialData) (ι : Y.ringCatSheaf ⟶ Λ)

/-- `G ≅ gr(E)`: `E` has a Jordan–Hölder filtration with p-stable quotients of the normalized
Hilbert polynomial of `E` whose direct sum is `G`.
See more: simpson-moduli-i, p. 90, prose (⸢Jordan equivalence⸣).
Catalogue: rt-def-s-equivalence-semistable-sheaves-lambda-modules. -/
def IsJordanHolderGraded (E G : SheafOfModules.{u} Λ) : Prop :=
  ∃ (k : ℕ) (F : Fin (k + 1) → Subobject E) (hF : Monotone F),
    IsZero (F 0 : SheafOfModules.{u} Λ) ∧ F (Fin.last k) = ⊤ ∧ (∀ i : Fin k,
      H.IsLambdaGiesekerStable ι (cokernel (Subobject.ofLE _ _ (hF i.castSucc_le_succ))) ∧
      H.normalizedHilbertPoly ((underlyingModule ι).obj
        (cokernel (Subobject.ofLE _ _ (hF i.castSucc_le_succ)))) =
          H.normalizedHilbertPoly ((underlyingModule ι).obj E)) ∧
    Nonempty (G ≅ ∐ fun i : Fin k => cokernel (Subobject.ofLE _ _ (hF i.castSucc_le_succ)))

/-- p-semistable `Λ`-modules `E₁, E₂` are Jordan (S-)equivalent: `gr(E₁) ≅ gr(E₂)`.
See more: simpson-moduli-i, p. 90, prose (⸢Jordan equivalence⸣).
See more: simpson-moduli-i, Theorem 4.7(2), p. 104, prose within the theorem statement.
See more: simpson-moduli-i, Theorem 1.21(3), p. 70, prose within the theorem statement.
Catalogue: rt-def-s-equivalence-semistable-sheaves-lambda-modules. -/
def AreSEquivalent (E₁ E₂ : SheafOfModules.{u} Λ) : Prop :=
  H.IsLambdaGiesekerSemistable ι E₁ ∧ H.IsLambdaGiesekerSemistable ι E₂ ∧
    ∃ G, H.IsJordanHolderGraded ι E₁ G ∧ H.IsJordanHolderGraded ι E₂ G

end HilbertPolynomialData

/-- A moduli functor `(Over S)ᵒᵖ ⥤ Type`: `T ↦` isomorphism classes of admissible families in
`C T`, and `h : T' ⟶ T` acts by the base change `pb h` (which preserves admissibility).
See more: simpson-moduli-i, p. 65, prose (§ Moduli of semistable sheaves).
Catalogue: rt-def-moduli-functor-semistable-sheaves. -/
structure ModuliFunctor {C : Over S → Type (u + 1)} [∀ T, Category.{u} (C T)]
    (pb : ∀ {T T' : Over S}, (T' ⟶ T) → C T ⥤ C T') (Adm : ∀ T, C T → Prop) where
  /-- The functor. -/
  functor : (Over S)ᵒᵖ ⥤ Type (u + 1)
  /-- Its value at `T`: isomorphism classes of admissible families. -/
  equiv : ∀ T, functor.obj (.op T) ≃ Quot fun E E' : {E : C T // Adm T E} => Nonempty (E.1 ≅ E'.1)
  map_mk : ∀ {T T' : Over S} (h : T' ⟶ T) (E : {E : C T // Adm T E}),
    ∃ hE : Adm T' ((pb h).obj E.1),
      equiv T' (functor.map h.op ((equiv T).symm (Quot.mk _ E))) = Quot.mk _ ⟨_, hE⟩

/-- `M^ss_{X/S}(P)`: `S' ↦` semistable (`φ`) sheaves on `X'/S'` with Hilbert polynomial `P`.
See more: simpson-moduli-i, p. 65, prose (§ Moduli of semistable sheaves).
Catalogue: rt-def-moduli-functor-semistable-sheaves. -/
abbrev SemistableModuliFunctor (Pol : RelativePolarisation f)
    (φ : ∀ {Y : Scheme.{u}}, Y.HilbertPolynomialData → Y.Modules → Prop) (P : Polynomial ℚ) :=
  ModuliFunctor (C := fun T : Over S => (pullback f T.hom).Modules)
    (fun h => Modules.pullback (baseChangeMap f h.left (Over.w h)))
    (fun T E => Pol.IsRelativelySemistable φ T.hom P E)

/-- `M^Λ(Λ, P)`: `S' ↦` p-semistable `Λ'`-modules on `X'/S'` with Hilbert polynomial `P`.
See more: simpson-moduli-i, p. 104, prose (immediately before Theorem 4.7).
Catalogue: rt-def-moduli-functor-m-p-semistable-modules. -/
abbrev LambdaModuliFunctor (L : RelativeLambda f) (Pol : RelativePolarisation f)
    (P : Polynomial ℚ) :=
  ModuliFunctor (C := fun T : Over S => SheafOfModules.{u} (L.ring T.hom))
    (fun h => L.baseChange h.left (Over.w h))
    (fun T E => L.IsRelativelySemistable Pol (fun ι H => H.IsLambdaGiesekerSemistable ι) T.hom P E)

/-- `M(Λ, P) = Q/SL(V)`, `dim V = m`: a parameter scheme `Q` with a p-semistable family containing
every geometric point; `SL(V)` by its functor of points `T ↦ SL_m(Γ(T, 𝒪_T))` (natural in `T`),
acting on `Q` (unit and associativity on `T`-points) with isomorphic fibres exactly along orbits; a
good quotient `Q ⟶ M`; and `M` corepresents `M^Λ(Λ, P)` (over `S`; no base change `S' ⟶ S`), the
family mapping to `Q ⟶ M`.
See more: simpson-moduli-i, Theorem 4.7, opening sentence of the statement.
Catalogue: rt-def-moduli-space-semistable-modules. -/
structure RelativeLambda.ModuliSpace (L : RelativeLambda f) (Pol : RelativePolarisation f)
    (P : Polynomial ℚ) (m : ℕ) where
  /-- The parameter scheme `Q`. -/
  parameter : Over S
  /-- The family on `X_Q`. -/
  family : SheafOfModules.{u} (L.ring parameter.hom)
  isSemistable : L.IsRelativelySemistable Pol (fun ι H => H.IsLambdaGiesekerSemistable ι)
    parameter.hom P family
  complete : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (E : SheafOfModules.{u} (L.ring s)), L.IsRelativelySemistable Pol
      (fun ι H => H.IsLambdaGiesekerSemistable ι) s P E →
        ∃ (t : Spec (.of K) ⟶ parameter.left) (w : t ≫ parameter.hom = s),
          Nonempty ((L.baseChange t w).obj family ≅ E)
  /-- The group scheme `SL(V)_S`. -/
  group : Over S
  groupPoints : ∀ T : Over S, (T ⟶ group) ≃ Matrix.SpecialLinearGroup (Fin m) Γ(T.left, ⊤)
  groupPoints_natural : ∀ {T T' : Over S} (h : T' ⟶ T) (γ : T ⟶ group),
    groupPoints T' (h ≫ γ) = Matrix.SpecialLinearGroup.map h.left.appTop.hom (groupPoints T γ)
  /-- The action `σ`. -/
  action : group ⊗ parameter ⟶ parameter
  action_one : ∀ {T : Over S} (x : T ⟶ parameter), lift ((groupPoints T).symm 1) x ≫ action = x
  action_mul : ∀ {T : Over S} (γ₁ γ₂ : T ⟶ group) (x : T ⟶ parameter),
    lift ((groupPoints T).symm (groupPoints T γ₁ * groupPoints T γ₂)) x ≫ action =
      lift γ₁ (lift γ₂ x ≫ action) ≫ action
  orbits : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (t₁ t₂ : Spec (.of K) ⟶ parameter.left) (w₁ : t₁ ≫ parameter.hom = s)
    (w₂ : t₂ ≫ parameter.hom = s), Nonempty ((L.baseChange t₁ w₁).obj family ≅
      (L.baseChange t₂ w₂).obj family) ↔ ∃ γ : Over.mk s ⟶ group,
        lift γ (Over.homMk t₁ w₁) ≫ action = Over.homMk t₂ w₂
  /-- The moduli space `M(Λ, P)`. -/
  obj : Over S
  /-- The quotient map `Q ⟶ M(Λ, P)`. -/
  π : parameter ⟶ obj
  isGoodQuotient : IsGoodQuotient action π
  /-- The moduli functor `M^Λ(Λ, P)`. -/
  moduliFunctor : LambdaModuliFunctor L Pol P
  /-- The natural map `M^Λ(Λ, P) ⟶ Hom(-, M(Λ, P))`. -/
  toPoints : moduliFunctor.functor ⟶ yoneda.obj obj ⋙ uliftFunctor.{u + 1}
  toPoints_family : toPoints.app (.op parameter)
    ((moduliFunctor.equiv parameter).symm (Quot.mk _ ⟨family, isSemistable⟩)) = ULift.up π
  corepresents : ∀ (Z : Over S) (ψ : moduliFunctor.functor ⟶ yoneda.obj Z ⋙ uliftFunctor.{u + 1}),
    ∃! φ : obj ⟶ Z, toPoints ≫ Functor.whiskerRight (yoneda.map φ) uliftFunctor.{u + 1} = ψ

/-- Simpson's GIT construction for `F = V ⊗ 𝒪_X(-N) = L^{⊕m}`, `L = 𝒪_X(-N)` (`L(N) ≅ 𝒪_X`),
`dim V = m = P(N)`: opens `Q₃ ⊆ Q₂ ⊆ Q₁` of `Hilb(F, P)` (μ-stable on geometric points;
`α : V ⊗ κ(x) = κ(x)^m → H⁰(E_x(N))` bijective; μ-semistable), every μ-semistable sheaf of a
geometric fibre occurring in `Q₂` (`N` is chosen with `E(N)` globally generated and
`h⁰(E(N)) = P(N)` for all such `E`); the open `Q₂^{ss} ⊆ Q₂` of points with `E_x` p-semistable (the
GIT-semistable points, Theorem 1.19); `SL(V)` by its natural functor of points acting on `Q₂^{ss}`
(unit, associativity) with isomorphic fibres exactly along orbits; `M(𝒪_X, P) = Q₂^{ss} // SL(V)`,
which corepresents `M^ss_{X/S}(P)` (over `S`, the family on `Q₂^{ss}` mapping to `Q₂^{ss} ⟶ M`;
Theorem 1.21), so `M` is pinned up to unique isomorphism. `α` sends the `i`-th basis vector to the
image in `Γ(E_x(N))` of the section `φ(1)` of the `i`-th copy of `L_x(N)`, for a trivialisation
`φ : 𝒪_{X_x} ≅ L_x(N)` (the pullback of `L(N) ≅ 𝒪_X`; two trivialisations differ by a unit of
`Γ(𝒪_{X_x})`, which does not change bijectivity). Semistability is tested over the residue field
`κ(x)`, stability over algebraically closed fields: a sheaf that is stable over `κ(x)` may split
over a larger field, and the points where it is stable over `κ(x)` need not form an open set.
See more: simpson-moduli-i, §1, unnumbered (p. 66, prose), construction preceding Theorem 1.19/1.21.
See more: simpson-moduli-i, Theorem 1.21, p. 70, prose within the theorem statement.
Catalogue: rt-con-git-construction-moduli-space-semistable-sheaves. -/
structure GITConstruction (Pol : RelativePolarisation f) (P : Polynomial ℚ) (m : ℕ) where
  /-- The twist `N`. -/
  twistDegree : ℕ
  eval_twistDegree : P.eval (twistDegree : ℚ) = m
  /-- The sheaf `L = 𝒪_X(-N)`, of which `V ⊗ 𝒪_X(-N)` is `m` copies. -/
  line : X.Modules
  line_twist : Nonempty (((fun G => G ⋙ Modules.tensorRight Pol.twistingSheaf)^[twistDegree]
    (𝟭 _)).obj line ≅ SheafOfModules.unit X.ringCatSheaf)
  /-- `Hilb(V ⊗ 𝒪_X(-N), P)`. -/
  hilb : QuotScheme Pol (∐ fun _ : Fin m => line) P
  /-- The opens `Q₁`, `Q₂`, `Q₃`. -/
  Q₁ : hilb.scheme.Opens
  Q₂ : hilb.scheme.Opens
  Q₃ : hilb.scheme.Opens
  mem_Q₁ : ∀ x, x ∈ Q₁ ↔ (hilb.fibrePolarisation x).IsSlopeSemistable (hilb.fibre x)
  mem_Q₂ : ∀ x, x ∈ Q₂ ↔ x ∈ Q₁ ∧ ∃ φ : SheafOfModules.unit _ ≅ ((fun G => G ⋙
    (hilb.fibrePolarisation x).twist)^[twistDegree] (𝟭 _)).obj ((Modules.pullback
      (baseChangeMap f (hilb.scheme.fromSpecResidueField x) rfl)).obj
        ((Modules.pullback (pullback.fst f hilb.toBase)).obj line)),
    Function.Bijective fun c : Fin m → hilb.scheme.residueField x => ∑ i,
      ((Scheme.ΓSpecIso (hilb.scheme.residueField x)).inv ≫ (pullback.snd f
        (hilb.scheme.fromSpecResidueField x ≫ hilb.toBase)).appTop).hom (c i) •
      (((fun G => G ⋙ (hilb.fibrePolarisation x).twist)^[twistDegree] (𝟭 _)).map
        ((Modules.pullback (baseChangeMap f (hilb.scheme.fromSpecResidueField x) rfl)).map
          ((Modules.pullback (pullback.fst f hilb.toBase)).map
            (Sigma.ι (fun _ : Fin m => line) i) ≫ hilb.π))).app ⊤
        ((SheafOfModules.unitHomEquiv _ φ.hom).1 (.op ⊤))
  /-- Stability is tested on geometric points: over the residue field itself it is not open. -/
  mem_Q₃ : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ hilb.scheme) (p),
    t p ∈ Q₃ ↔ t p ∈ Q₂ ∧ (Pol.fibre K (t ≫ hilb.toBase)).IsSlopeStable
      ((Modules.pullback (baseChangeMap f t rfl)).obj hilb.quotient)
  /-- The open `Q₂^{ss}` of GIT-semistable points of `Q₂`. -/
  Q₂ss : hilb.scheme.Opens
  mem_Q₂ss : ∀ x, x ∈ Q₂ss ↔ x ∈ Q₂ ∧ (hilb.fibrePolarisation x).IsGiesekerSemistable (hilb.fibre x)
  complete : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (E : (pullback f s).Modules), Pol.IsRelativelySemistable (fun H => H.IsSlopeSemistable) s P E →
      ∃ (t : Spec (.of K) ⟶ hilb.scheme) (w : t ≫ hilb.toBase = s), (∀ p, t p ∈ Q₂) ∧
        Nonempty ((Modules.pullback (baseChangeMap f t w)).obj hilb.quotient ≅ E)
  /-- The group scheme `SL(V)_S`. -/
  group : Over S
  groupPoints : ∀ T : Over S, (T ⟶ group) ≃ Matrix.SpecialLinearGroup (Fin m) Γ(T.left, ⊤)
  groupPoints_natural : ∀ {T T' : Over S} (h : T' ⟶ T) (γ : T ⟶ group),
    groupPoints T' (h ≫ γ) = Matrix.SpecialLinearGroup.map h.left.appTop.hom (groupPoints T γ)
  /-- The action of `SL(V)` on `Q₂^{ss}`. -/
  action : group ⊗ Over.mk (Q₂ss.ι ≫ hilb.toBase) ⟶ Over.mk (Q₂ss.ι ≫ hilb.toBase)
  action_one : ∀ {T : Over S} (x : T ⟶ Over.mk (Q₂ss.ι ≫ hilb.toBase)),
    lift ((groupPoints T).symm 1) x ≫ action = x
  action_mul : ∀ {T : Over S} (γ₁ γ₂ : T ⟶ group) (x : T ⟶ Over.mk (Q₂ss.ι ≫ hilb.toBase)),
    lift ((groupPoints T).symm (groupPoints T γ₁ * groupPoints T γ₂)) x ≫ action =
      lift γ₁ (lift γ₂ x ≫ action) ≫ action
  orbits : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (t₁ t₂ : Spec (.of K) ⟶ (Q₂ss : Scheme.{u})) (w₁ : t₁ ≫ Q₂ss.ι ≫ hilb.toBase = s)
    (w₂ : t₂ ≫ Q₂ss.ι ≫ hilb.toBase = s),
    Nonempty ((Modules.pullback (baseChangeMap f (t₁ ≫ Q₂ss.ι)
      ((Category.assoc _ _ _).trans w₁))).obj hilb.quotient ≅
        (Modules.pullback (baseChangeMap f (t₂ ≫ Q₂ss.ι)
          ((Category.assoc _ _ _).trans w₂))).obj hilb.quotient) ↔
      ∃ γ : Over.mk s ⟶ group,
        lift γ (Over.homMk t₁ w₁ : Over.mk s ⟶ Over.mk (Q₂ss.ι ≫ hilb.toBase)) ≫ action =
          Over.homMk t₂ w₂
  /-- The moduli space `M(𝒪_X, P)`. -/
  obj : Over S
  /-- The quotient map `Q₂^{ss} ⟶ M(𝒪_X, P)`. -/
  π : Over.mk (Q₂ss.ι ≫ hilb.toBase) ⟶ obj
  isGoodQuotient : IsGoodQuotient action π
  /-- The moduli functor `M^ss_{X/S}(P)` of p-semistable sheaves. -/
  moduliFunctor : SemistableModuliFunctor Pol (fun H => H.IsGiesekerSemistable) P
  /-- The universal quotient restricted to `Q₂^{ss}` is a p-semistable family. -/
  isSemistable : Pol.IsRelativelySemistable (fun H => H.IsGiesekerSemistable)
    (Q₂ss.ι ≫ hilb.toBase) P ((Modules.pullback (baseChangeMap f Q₂ss.ι rfl)).obj hilb.quotient)
  /-- The natural map `M^ss_{X/S}(P) ⟶ Hom(-, M(𝒪_X, P))`. -/
  toPoints : moduliFunctor.functor ⟶ yoneda.obj obj ⋙ uliftFunctor.{u + 1}
  toPoints_family : toPoints.app (.op (Over.mk (Q₂ss.ι ≫ hilb.toBase)))
    ((moduliFunctor.equiv _).symm (Quot.mk _ ⟨_, isSemistable⟩)) = ULift.up π
  corepresents : ∀ (Z : Over S) (ψ : moduliFunctor.functor ⟶ yoneda.obj Z ⋙ uliftFunctor.{u + 1}),
    ∃! φ : obj ⟶ Z, toPoints ≫ Functor.whiskerRight (yoneda.map φ) uliftFunctor.{u + 1} = ψ

end AlgebraicGeometry.Scheme
