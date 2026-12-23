import Canon.AlgebraicGeometry.Perverse.Weight.Basic
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Isogeny
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Stalk

universe u

open CategoryTheory Limits Polynomial

noncomputable section

namespace ComplementaryLemmas

/-- Maps `F (f x) → F x` are composed to maps `F (fⁿ x) → ⋯ → F (f x) → F x`. -/
def iterateMap {α C : Type*} [Category* C] {f : α → α} {F : α → C} (t : ∀ x, F (f x) ⟶ F x) :
    ∀ (n : ℕ) (x : α), F (f^[n] x) ⟶ F x
  | 0, _ => 𝟙 _
  | n + 1, x => iterateMap t n (f x) ≫ t x

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (E : Type u) [Field E] [CharZero E]
  [Algebra R E]

/-- The stalk `(lim_n (F_n)_x) ⊗_R E` of a projective system of presheaves at a geometric
point.
See more: Deligne, *La conjecture de Weil. II*, §1.1.1 c). -/
def levelStalk (x : X.GeometricPoint) :
    (ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} E :=
  (Functor.whiskeringRight _ _ _).obj (pointSmallEtale x.hom).presheafFiber ⋙ lim ⋙
    ModuleCat.extendScalars (algebraMap R E)

instance (x : X.GeometricPoint) : (levelStalk (R := R) E x).Additive := by
  have : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      ((pointSmallEtale x.hom).presheafFiber (A := ModuleCat.{u} R))).Additive :=
    ⟨by intro _ _ _ _; ext : 2; simp [Functor.map_add]⟩
  exact inferInstanceAs (_ ⋙ _).Additive

variable (ℓ : ℕ) (φ : X ⟶ X) (x : X.GeometricPoint)

/-- The map `(φ_* F)_{φ(x)} → F_x` of stalks of projective systems.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(i), p. 151. -/
def levelFrobenius : (Functor.whiskeringRight ℕᵒᵖ _ _).obj (φ.etaleDirectImage (ModuleCat.{u} R)) ⋙
    levelStalk E (x.map φ) ⟶ levelStalk E x where
  app F := (lim ⋙ ModuleCat.extendScalars (algebraMap R E)).map
    { app n := φ.directImageStalkMap _ x (F.obj n)
      naturality _ _ f := AdicSheaves.directImageStalkMap_naturality φ x (F.map f) }
  naturality F G f := by
    refine ((lim ⋙ ModuleCat.extendScalars (algebraMap R E)).map_comp _ _).symm.trans
      (Eq.trans ?_ ((lim ⋙ ModuleCat.extendScalars (algebraMap R E)).map_comp _ _))
    exact congrArg (lim ⋙ ModuleCat.extendScalars (algebraMap R E)).map (NatTrans.ext
      (funext fun n => AdicSheaves.directImageStalkMap_naturality φ x (f.app n)))

/-- The functor up to isogeny on maps before isogeny. -/
theorem mapIsogenies_map {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {ℓ : ℕ} {A B : C} (f : A ⟶ B) :
    (mapIsogenies F ℓ).map ((MorphismProperty.isogenies C ℓ).Q.map f) =
      (MorphismProperty.isogenies D ℓ).Q.map (F.map f) := by
  have h := Functor.congr_hom (Localization.Construction.fac (W := MorphismProperty.isogenies C ℓ)
    (F ⋙ (MorphismProperty.isogenies D ℓ).Q) fun _ _ _ ⟨g, k, h₁, h₂⟩ =>
      Localization.inverts (MorphismProperty.Q _) (MorphismProperty.isogenies _ ℓ) _
        ⟨F.map g, k, by rw [← F.map_comp, h₁, F.map_nsmul, F.map_id],
          by rw [← F.map_comp, h₂, F.map_nsmul, F.map_id]⟩) f
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The direct image up to isogeny on maps before isogeny. -/
theorem systemDirectImage_map {S T : ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R} (f : S ⟶ T) :
    (systemDirectImage φ R ℓ).map ((MorphismProperty.isogenies _ ℓ).Q.map f) =
      (MorphismProperty.isogenies _ ℓ).Q.map (((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (φ.etaleDirectImage (ModuleCat.{u} R))).map f) :=
  have : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
    (φ.etaleDirectImage (ModuleCat.{u} R))).Additive := ⟨rfl⟩
  mapIsogenies_map _ f

variable [NeZero ℓ]

/-- The stalk of a projective system up to `ℓ`-isogeny.
See more: Deligne, *La conjecture de Weil. II*, §1.1.1 c). -/
def systemStalk : EtaleSystem X R ℓ ⥤ ModuleCat.{u} E :=
  Localization.Construction.lift (levelStalk E x)
    (AdicSheaves.isInvertedBy_isogenies (isUnit_iff_ne_zero.2 (NeZero.ne _)) _)

/-- This stalk on maps before isogeny. -/
theorem systemStalk_map {S T : ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R} (f : S ⟶ T) :
    (systemStalk E ℓ x).map ((MorphismProperty.isogenies _ ℓ).Q.map f) =
      (levelStalk E x).map f := by
  have h := Functor.congr_hom (Localization.Construction.fac
    (W := MorphismProperty.isogenies (ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) ℓ) (levelStalk E x)
    (AdicSheaves.isInvertedBy_isogenies (isUnit_iff_ne_zero.2 (NeZero.ne _)) _)) f
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The map `(φ_* F)_{φ(x)} → F_x` of stalks up to `ℓ`-isogeny.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(i), p. 151. -/
def systemFrobenius :
    systemDirectImage φ R ℓ ⋙ systemStalk E ℓ (x.map φ) ⟶ systemStalk E ℓ x :=
  Localization.Construction.natTransExtension
    { app S := (levelFrobenius E φ x).app S
      naturality _ _ f := (congrArg (· ≫ _)
        ((congrArg (systemStalk E ℓ (x.map φ)).map (systemDirectImage_map ℓ φ f)).trans
          (systemStalk_map E ℓ _ _))).trans
        (((levelFrobenius E φ x).naturality f).trans
          (congrArg (_ ≫ ·) (systemStalk_map E ℓ x f).symm)) }

end ComplementaryLemmas

namespace AlgebraicGeometry.Scheme.StrictWeilSheaf

open ComplementaryLemmas

variable {X : Scheme.{u}} {φ : X ⟶ X} {R : Type u} [CommRing R] {I : Ideal R} {ℓ : ℕ} [NeZero ℓ]
  (E : Type u) [Field E] [CharZero E] [Algebra R E] (W : StrictWeilSheaf φ I ℓ)

/-- The stalk `F_x` of an `ℓ`-adic Weil sheaf at a geometric point, as a vector space over a field
`E` of characteristic `0` that contains the coefficients: the limit of the stalks of the system,
tensored with `E`.
See more: Deligne, *La conjecture de Weil. II*, §1.1.1 c).
Catalogue: rt-def-punctually-pure-sheaf. -/
def stalk (x : X.GeometricPoint) : ModuleCat.{u} E :=
  (systemStalk E ℓ x).obj ((toEtaleSystem I ℓ).obj W.sheaf)

/-- The Frobenius `F_{φ(x)} → (φ_* F)_{φ(x)} → F_x` between stalks.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.2.
Catalogue: rt-def-punctually-pure-sheaf. -/
def frobeniusStalkMap (x : X.GeometricPoint) : W.stalk E (x.map φ) ⟶ W.stalk E x :=
  (systemStalk E ℓ (x.map φ)).map W.frob.hom ≫ (systemFrobenius E ℓ φ x).app _

/-- The `n`-th iterate `Fr^n` of the Frobenius on the stalk at a point of `X₀(F_{q^n})`, i.e. at a
geometric point `x` of `X` with `φⁿ(x) = x`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.2.
Catalogue: rt-def-punctually-pure-sheaf. -/
def frobeniusPow (n : ℕ) (x : X.GeometricPoint) (hx : (GeometricPoint.map φ)^[n] x = x) :
    Module.End E (W.stalk E x) :=
  (eqToHom (by rw [hx]) ≫ iterateMap (W.frobeniusStalkMap E) n x).hom

/-- The map of stalks of a morphism of Weil sheaves.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.3.
Catalogue: rt-def-mixed-sheaf. -/
def stalkMap {F G : StrictWeilSheaf φ I ℓ} (f : F ⟶ G) (x : X.GeometricPoint) :
    F.stalk E x ⟶ G.stalk E x :=
  (systemStalk E ℓ x).map ((toEtaleSystem I ℓ).map f.hom)

/-- `F` is punctually pure of weight `w ∈ ℤ`: for every `n ≥ 1` and every point of `X₀(F_{q^n})`
the stalk is finite-dimensional and each eigenvalue of `Fr^n` on it is pure of weight `w` relative
to `q^n`. Here `F` is an `ℓ`-adic sheaf and `E` is the field of its coefficients, or contains it.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.2.
Catalogue: rt-def-punctually-pure-sheaf. -/
def IsPunctuallyPure (q : ℕ) (w : ℤ) : Prop :=
  ∀ (n : ℕ) (x : X.GeometricPoint) (hx : (GeometricPoint.map φ)^[n] x = x), 0 < n →
    ∃ _ : Module.Finite E (W.stalk E x),
      ∀ α ∈ (W.frobeniusPow E n x hx).charpoly.aroots (AlgebraicClosure E),
        IsWeilNumber (q ^ n) w α

/-- `F` is mixed: it is built from punctually pure sheaves by finitely many extensions
`0 → A → F → B → 0` with `B` punctually pure. The maps respect the Frobenius, and exactness is that
of the stalks at all geometric points.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.3.
See more: Deligne, *La conjecture de Weil. II*, (1.2.6), p. 154.
See more: Deligne, *La conjecture de Weil. II*, §6.1.12, unnumbered.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.2.2)(ii), p. 153.
See more: Deligne, *La conjecture de Weil. II*, Introduction, p. 138, unnumbered.
Catalogue: rt-def-mixed-sheaf. -/
inductive IsMixed (q : ℕ) : StrictWeilSheaf φ I ℓ → Prop
  /-- a punctually pure sheaf is mixed -/
  | of_isPunctuallyPure {F : StrictWeilSheaf φ I ℓ} (w : ℤ) :
      F.IsPunctuallyPure E q w → IsMixed q F
  /-- an extension of a punctually pure sheaf by a mixed sheaf is mixed -/
  | extension {A F B : StrictWeilSheaf φ I ℓ} (f : A ⟶ F) (g : F ⟶ B)
      (injective : ∀ x, Function.Injective (stalkMap E f x))
      (exact : ∀ x, Function.Exact (stalkMap E f x) (stalkMap E g x))
      (surjective : ∀ x, Function.Surjective (stalkMap E g x))
      (w : ℤ) : IsMixed q A → B.IsPunctuallyPure E q w → IsMixed q F

/-- The weights of `F`: the `w` such that some eigenvalue of some `Fr^n` at a point of
`X₀(F_{q^n})` is pure of weight `w`; for `F` mixed, the weights of the nonzero pure quotients.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.3.
See more: Deligne, *La conjecture de Weil. II*, (1.2.6), p. 154.
See more: Deligne, *La conjecture de Weil. II*, §6.1.12, unnumbered.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.2.2)(ii), p. 153.
See more: Deligne, *La conjecture de Weil. II*, Introduction, p. 138, unnumbered.
Catalogue: rt-def-mixed-sheaf. -/
def weights (q : ℕ) : Set ℤ :=
  {w | ∃ (n : ℕ) (x : X.GeometricPoint) (hx : (GeometricPoint.map φ)^[n] x = x) (_ : 0 < n)
    (_ : Module.Finite E (W.stalk E x)),
    ∃ α ∈ (W.frobeniusPow E n x hx).charpoly.aroots (AlgebraicClosure E),
      IsWeilNumber (q ^ n) w α}

/-- `F` is `ι`-real: at every point of `X₀(F_{q^n})`, `n ≥ 1`, the characteristic polynomial of
`Fr^n` (equivalently `det(1 - t Fr^n)`) has real coefficients under `ι : E → ℂ`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil (Publ. Math. IHÉS 65, 1987), Definition (4.2.1.1).
See more: Deligne, *La conjecture de Weil. II*, Variante (1.2.13).
Catalogue: rt-def-iota-real-lisse-sheaf. -/
def IsIotaReal (ι : E →+* ℂ) : Prop :=
  ∀ (n : ℕ) (x : X.GeometricPoint) (hx : (GeometricPoint.map φ)^[n] x = x), 0 < n →
    ∃ _ : Module.Finite E (W.stalk E x),
      ∀ i, (ι ((W.frobeniusPow E n x hx).charpoly.coeff i)).im = 0

/-- `F` is totally real: at every point of `X₀(F_{q^n})`, `n ≥ 1`, the coefficients of the
characteristic polynomial of `Fr^n` are totally real algebraic numbers (algebraic over `ℚ`, every
complex conjugate real).
See more: Deligne, *La conjecture de Weil. II*, Définition (1.2.12).
Catalogue: rt-def-totally-real-sheaf. -/
def IsTotallyReal : Prop :=
  ∀ (n : ℕ) (x : X.GeometricPoint) (hx : (GeometricPoint.map φ)^[n] x = x), 0 < n →
    ∃ _ : Module.Finite E (W.stalk E x),
      ∀ i, IsAlgebraic ℚ ((W.frobeniusPow E n x hx).charpoly.coeff i) ∧
        ∀ β : ℂ, aeval β (minpoly ℚ ((W.frobeniusPow E n x hx).charpoly.coeff i)) = 0 →
          β.im = 0

/-- `F` is integral (faisceau entier): at every point of `X₀(F_{q^n})`, `n ≥ 1`, every eigenvalue
of `Fr^n` is an algebraic integer.
See more: Deligne, *La conjecture de Weil. II*, §3.3.2, unnumbered.
Catalogue: rt-def-integral-sheaf. -/
def IsIntegral : Prop :=
  ∀ (n : ℕ) (x : X.GeometricPoint) (hx : (GeometricPoint.map φ)^[n] x = x), 0 < n →
    ∃ _ : Module.Finite E (W.stalk E x),
      ∀ α ∈ (W.frobeniusPow E n x hx).charpoly.aroots (AlgebraicClosure E),
        _root_.IsIntegral ℤ α

end AlgebraicGeometry.Scheme.StrictWeilSheaf
