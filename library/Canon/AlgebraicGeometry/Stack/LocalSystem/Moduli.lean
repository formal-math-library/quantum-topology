import Canon.CharacterStack.Basic
import Canon.RepresentationTheory.GeometricLanglands.LocSys.QuasiLisse
import Canon.NumberTheory.Automorphic.LGroup.Geometric
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.RingHom.FaithfullyFlat

universe u

open CategoryTheory HopfAlgebra
noncomputable section

namespace AlgebraicGeometry
variable {k : Type u} [CommRing k]

/-- The reduction `S ↦ S_red = S ⧸ nil(S)` of commutative `k`-algebras.
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def reductionFunctor : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj S := CommAlgCat.of k (S ⧸ nilradical S)
  map {_ T} f := CommAlgCat.ofHom (Ideal.quotientMapₐ (nilradical T) f.hom fun _ hx =>
    mem_nilradical.2 ((mem_nilradical.1 hx).map f.hom))
  map_id _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl))
  map_comp _ _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl))

/-- The quotient maps `S → S_red`.
See more: frenkel-lectures-langlands-cft, §4.4, p. 52, prose.
Catalogue: rt-con-moduli-space-local-systems. -/
def toReduction : 𝟭 (CommAlgCat.{u} k) ⟶ reductionFunctor where
  app S := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical S))
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- `R ↦ (S ↦ X(F S) × Hom_k(R, S))`, contravariant in `R`: `X × Spec R` (`F = 𝟭`),
`(X × Spec R)_dR/R` (`F = red`).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def relativePrestackFunctor (F : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k)
    (X : CommAlgCat.{u} k ⥤ Type u) : (CommAlgCat.{u} k)ᵒᵖ ⥤ CommAlgCat.{u} k ⥤ Type u where
  obj R := FunctorToTypes.prod (F ⋙ X) (coyoneda.obj R)
  map u := FunctorToTypes.prod.lift FunctorToTypes.prod.fst
    (FunctorToTypes.prod.snd ≫ coyoneda.map u)
  map_id _ := by ext S p <;> rfl
  map_comp _ _ := by ext S p <;> rfl

/-- `S ↦ X(F S) × Hom_k(R, S)`: `X × Spec R` (`F = 𝟭`), `(X × Spec R)_dR/R` (`F = red`).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
abbrev relativePrestack (F : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) (X : CommAlgCat.{u} k ⥤ Type u)
    (R : CommAlgCat.{u} k) : CommAlgCat.{u} k ⥤ Type u :=
  (relativePrestackFunctor F X).obj (Opposite.op R)

/-- The map `X × Spec R' → X × Spec R` (or of de Rham prestacks) induced by `u : R ⟶ R'`.
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
abbrev relativePrestackMap (F : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k)
    (X : CommAlgCat.{u} k ⥤ Type u) {R R' : CommAlgCat.{u} k} (u : R ⟶ R') :
    relativePrestack F X R' ⟶ relativePrestack F X R :=
  (relativePrestackFunctor F X).map u.op

/-- The map `X × Spec R → (X × Spec R)_dR/R`, `x ↦ x|_{S_red}` on `S`-points.
See more: frenkel-lectures-langlands-cft, §4.4, p. 52, prose.
Catalogue: rt-con-moduli-space-local-systems. -/
def toDeRham (X : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k) :
    relativePrestack (𝟭 _) X R ⟶ relativePrestack reductionFunctor X R :=
  FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ Functor.whiskerRight toReduction X)
    FunctorToTypes.prod.snd

/-- A `G`-torsor over a prestack `Y`: `P → Y` with a natural `G`-action, simply transitive on the
fibres of `P(S) → Y(S)`, fpqc-locally trivial (`y ∈ Y(S)` lifts after a faithfully flat `S → T`),
whose fibre functors `(S → T) ↦ {p ∈ P(T) | p ↦ y|_T}` are fpqc sheaves (relative descent along
faithfully flat maps, `Spec 0 = ∅` and `Spec (S₁ × S₂) = Spec S₁ ⊔ Spec S₂`).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
structure PrestackTorsor (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Y : CommAlgCat.{u} k ⥤ Type u) where
  /-- The total space `P`. -/
  total : CommAlgCat.{u} k ⥤ Type u
  /-- The projection `P → Y`. -/
  proj : total ⟶ Y
  /-- The action `G(S) × P(S) → P(S)`. -/
  act (S : CommAlgCat.{u} k) : G.obj S → total.obj S → total.obj S
  act_one (S) (p : total.obj S) : act S 1 p = p
  act_mul (S) (g h : G.obj S) (p : total.obj S) : act S (g * h) p = act S g (act S h p)
  map_act {S T : CommAlgCat.{u} k} (f : S ⟶ T) (g : G.obj S) (p : total.obj S) :
    total.map f (act S g p) = act T ((G.map f).hom g) (total.map f p)
  proj_act (S) (g : G.obj S) (p : total.obj S) : proj.app S (act S g p) = proj.app S p
  /-- The fibres are simply transitive. -/
  existsUnique_act (S) (p p' : total.obj S) :
    proj.app S p = proj.app S p' → ∃! g : G.obj S, act S g p = p'
  /-- fpqc-local triviality. -/
  locallyTrivial (S) (y : Y.obj S) : ∃ (T : CommAlgCat.{u} k) (f : S ⟶ T),
    (f.hom : S →+* T).FaithfullyFlat ∧ ∃ p : total.obj T, proj.app T p = Y.map f y
  /-- Relative descent along a faithfully flat `f : S → T`: a point of `P(T)` over `y|_T` whose
  two pull-backs to `T ⊗_S T` agree (tested on all `g₁, g₂ : T ⟶ T'` with `f ≫ g₁ = f ≫ g₂`)
  comes from a unique point of `P(S)` over `y`. -/
  descent {S T : CommAlgCat.{u} k} (f : S ⟶ T) (hf : (f.hom : S →+* T).FaithfullyFlat)
    (y : Y.obj S) (p : total.obj T) (hp : proj.app T p = Y.map f y)
    (hc : ∀ (T' : CommAlgCat.{u} k) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      total.map g₁ p = total.map g₂ p) :
    ∃! p₀ : total.obj S, proj.app S p₀ = y ∧ total.map f p₀ = p
  /-- Relative descent for the empty cover of `Spec 0`: the fibre over `y` is a point. -/
  descent_zero (S : CommAlgCat.{u} k) [Subsingleton S] (y : Y.obj S) :
    ∃! p : total.obj S, proj.app S p = y
  /-- Relative descent for the cover `Spec S₁ ⊔ Spec S₂ = Spec (S₁ × S₂)`. -/
  descent_prod (S₁ S₂ : CommAlgCat.{u} k) (y : Y.obj (CommAlgCat.of k (S₁ × S₂)))
    (p₁ : total.obj S₁) (p₂ : total.obj S₂)
    (h₁ : proj.app S₁ p₁ = Y.map (CommAlgCat.ofHom (AlgHom.fst k S₁ S₂)) y)
    (h₂ : proj.app S₂ p₂ = Y.map (CommAlgCat.ofHom (AlgHom.snd k S₁ S₂)) y) :
    ∃! p : total.obj (CommAlgCat.of k (S₁ × S₂)), proj.app _ p = y ∧
      total.map (CommAlgCat.ofHom (AlgHom.fst k S₁ S₂)) p = p₁ ∧
      total.map (CommAlgCat.ofHom (AlgHom.snd k S₁ S₂)) p = p₂

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- A morphism of `G`-torsors over `Y` (an equivariant map over `Y`; the morphisms of `LS_G(R)`).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
@[ext]
structure PrestackTorsor.Hom {Y : CommAlgCat.{u} k ⥤ Type u} (P Q : PrestackTorsor G Y) where
  /-- The map of total spaces. -/
  app : P.total ⟶ Q.total
  app_proj : app ≫ Q.proj = P.proj
  app_act (S) (g : G.obj S) (p : P.total.obj S) : app.app S (P.act S g p) = Q.act S g (app.app S p)

/-- The category `LS_G(R)` of `G`-torsors over `Y` (identities and composites of total maps).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
instance PrestackTorsor.instCategory {Y : CommAlgCat.{u} k ⥤ Type u} :
    Category (PrestackTorsor G Y) where
  Hom := PrestackTorsor.Hom
  id P := { app := 𝟙 _, app_proj := Category.id_comp _, app_act _ _ _ := rfl }
  comp φ ψ :=
    { app := φ.app ≫ ψ.app
      app_proj := by rw [Category.assoc, ψ.app_proj, φ.app_proj]
      app_act S g p := by
        change ψ.app.app S (φ.app.app S _) = _
        rw [φ.app_act, ψ.app_act]
        rfl }
  id_comp _ := PrestackTorsor.Hom.ext (Category.id_comp _)
  comp_id _ := PrestackTorsor.Hom.ext (Category.comp_id _)
  assoc _ _ _ := PrestackTorsor.Hom.ext (Category.assoc _ _ _)

/-- The fibre product `S ↦ Y'(S) ×_{Y(S)} P(S)` of `φ : Y' ⟶ Y` and `P → Y`.
See more: frenkel-lectures-langlands-cft, §4.4, p. 52, prose.
Catalogue: rt-con-moduli-space-local-systems. -/
abbrev PrestackTorsor.pullbackTotal {Y Y' : CommAlgCat.{u} k ⥤ Type u} (P : PrestackTorsor G Y)
    (φ : Y' ⟶ Y) : CommAlgCat.{u} k ⥤ Type u where
  obj S := {q : Y'.obj S × P.total.obj S // φ.app S q.1 = P.proj.app S q.2}
  map f := TypeCat.ofHom fun q => ⟨(Y'.map f q.1.1, P.total.map f q.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, q.2]⟩
  map_id _ := by ext q <;> simp only [Functor.map_id_apply] <;> rfl
  map_comp _ _ := by ext q <;> simp only [Functor.map_comp_apply] <;> rfl

/-- The pull-back `φ*P` of a torsor along `φ : Y' ⟶ Y`, on `Y'(S) ×_{Y(S)} P(S)`.
See more: frenkel-lectures-langlands-cft, §4.4, p. 52, prose.
Catalogue: rt-con-moduli-space-local-systems. -/
def PrestackTorsor.pullback {Y Y' : CommAlgCat.{u} k ⥤ Type u} (P : PrestackTorsor G Y)
    (φ : Y' ⟶ Y) : PrestackTorsor G Y' where
  total := P.pullbackTotal φ
  proj := { app S := TypeCat.ofHom fun q => q.1.1, naturality _ _ _ := rfl }
  act S g q := ⟨(q.1.1, P.act S g q.1.2), q.2.trans (P.proj_act S g q.1.2).symm⟩
  act_one S q := Subtype.ext (Prod.ext rfl (P.act_one S _))
  act_mul S g h q := Subtype.ext (Prod.ext rfl (P.act_mul S g h _))
  map_act f g q := Subtype.ext (Prod.ext rfl (P.map_act f g _))
  proj_act _ _ _ := rfl
  existsUnique_act S q q' h := by
    have h' : q.1.1 = q'.1.1 := h
    obtain ⟨g, hg, hu⟩ := P.existsUnique_act S q.1.2 q'.1.2
      (q.2.symm.trans ((congrArg (fun y => φ.app S y) h').trans q'.2))
    exact ⟨g, Subtype.ext (Prod.ext h' hg), fun g' hg' => hu g' (congrArg (fun r => r.1.2) hg')⟩
  locallyTrivial S y := by
    obtain ⟨T, f, hf, p, hp⟩ := P.locallyTrivial S (φ.app S y)
    exact ⟨T, f, hf, ⟨(Y'.map f y, p), (NatTrans.naturality_apply φ f y).trans hp.symm⟩, rfl⟩
  descent {S T} f hf y q hq hc := by
    have hq1 : q.1.1 = Y'.map f y := hq
    obtain ⟨p₀, ⟨hp₀, hfp₀⟩, hu⟩ := P.descent f hf (φ.app S y) q.1.2
      (q.2.symm.trans ((congrArg (φ.app T) hq1).trans (NatTrans.naturality_apply φ f y)))
      fun T' g₁ g₂ h => congrArg (fun r => r.1.2) (hc T' g₁ g₂ h)
    refine ⟨⟨(y, p₀), hp₀.symm⟩, ⟨rfl, Subtype.ext (Prod.ext hq1.symm hfp₀)⟩, ?_⟩
    rintro q₀ ⟨hq₀, hfq₀⟩
    have e1 : q₀.1.1 = y := hq₀
    exact Subtype.ext (Prod.ext e1 (hu q₀.1.2 ⟨q₀.2.symm.trans (congrArg (φ.app S) e1),
      congrArg (fun r => r.1.2) hfq₀⟩))
  descent_zero S _ y := by
    obtain ⟨p, hp, hu⟩ := P.descent_zero S (φ.app S y)
    refine ⟨⟨(y, p), hp.symm⟩, rfl, fun q (hq : q.1.1 = y) => Subtype.ext (Prod.ext hq ?_)⟩
    exact hu q.1.2 (q.2.symm.trans (congrArg (φ.app S) hq))
  descent_prod S₁ S₂ y q₁ q₂ h₁ h₂ := by
    have e₁ : q₁.1.1 = _ := h₁
    have e₂ : q₂.1.1 = _ := h₂
    obtain ⟨p, ⟨hp, hp₁, hp₂⟩, hu⟩ := P.descent_prod S₁ S₂ (φ.app _ y) q₁.1.2 q₂.1.2
      (q₁.2.symm.trans ((congrArg (φ.app S₁) e₁).trans (NatTrans.naturality_apply φ _ y)))
      (q₂.2.symm.trans ((congrArg (φ.app S₂) e₂).trans (NatTrans.naturality_apply φ _ y)))
    refine ⟨⟨(y, p), hp.symm⟩, ⟨rfl, Subtype.ext (Prod.ext e₁.symm hp₁),
      Subtype.ext (Prod.ext e₂.symm hp₂)⟩, ?_⟩
    rintro q ⟨hq, hq₁, hq₂⟩
    have e : q.1.1 = y := hq
    exact Subtype.ext (Prod.ext e (hu q.1.2 ⟨q.2.symm.trans (congrArg (φ.app _) e),
      congrArg (fun r => r.1.2) hq₁, congrArg (fun r => r.1.2) hq₂⟩))

/-- Pull-back along `φ : Y' ⟶ Y` as a functor `Tors_G(Y) ⥤ Tors_G(Y')`, `ψ ↦ id ×_Y ψ`.
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def PrestackTorsor.pullbackFunctor {Y Y' : CommAlgCat.{u} k ⥤ Type u} (φ : Y' ⟶ Y) :
    PrestackTorsor G Y ⥤ PrestackTorsor G Y' where
  obj P := P.pullback φ
  map {P Q} ψ :=
    { app :=
        { app S := TypeCat.ofHom fun q => ⟨(q.1.1, ψ.app.app S q.1.2), q.2.trans
            (congrArg (fun t : P.total ⟶ Y => t.app S q.1.2) ψ.app_proj).symm⟩
          naturality S T f := by
            ext q
            refine Subtype.ext (Prod.ext rfl ?_)
            exact NatTrans.naturality_apply ψ.app f (q : (P.pullback φ).total.obj S).1.2 }
      app_proj := rfl
      app_act S g q := Subtype.ext (Prod.ext rfl (ψ.app_act S g q.1.2)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `LS_G(R) = Conn_G(X)(R)`: `G`-bundles with flat connection, the `G`-torsors on
`(X × Spec R)_dR/R`.
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-moduli-stack-g-local-systems.
Catalogue: rt-def-moduli-stack-flat-connections. -/
abbrev DeRhamLocalSystem (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u)
    (R : CommAlgCat.{u} k) : Type (u + 1) :=
  PrestackTorsor G (relativePrestack reductionFunctor X R)

/-- The transition functor `LS_G(R) ⥤ LS_G(R')` of `LS_G` along `u : R ⟶ R'`: pull-back along
`(X × Spec R')_dR/R' → (X × Spec R)_dR/R`.
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def DeRhamLocalSystem.baseChange {X : CommAlgCat.{u} k ⥤ Type u} {R R' : CommAlgCat.{u} k}
    (u : R ⟶ R') : DeRhamLocalSystem G X R ⥤ DeRhamLocalSystem G X R' :=
  PrestackTorsor.pullbackFunctor (relativePrestackMap reductionFunctor X u)

/-- The underlying `G`-bundle `F` of a local system `(F, ∇)`: its pull-back to `X × Spec R`.
See more: frenkel-lectures-langlands-cft, §4.4, p. 52, prose.
Catalogue: rt-con-moduli-space-local-systems. -/
def DeRhamLocalSystem.toBundle {X : CommAlgCat.{u} k ⥤ Type u} {R : CommAlgCat.{u} k}
    (L : DeRhamLocalSystem G X R) : PrestackTorsor G (relativePrestack (𝟭 _) X R) :=
  L.pullback (toDeRham X R)

/-- `Loc_1(R)`: rank one (de Rham `𝔾_m`-) local systems; `p : Loc_1 → Pic` is `toBundle`.
See more: frenkel-lectures-langlands-cft, §4.4, p. 52, prose.
Catalogue: rt-con-moduli-space-local-systems. -/
abbrev RankOneLocalSystem (X : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k) :
    Type (u + 1) :=
  DeRhamLocalSystem (convPointsFunctor k (AddMonoidAlgebra k ℤ)) X R

/-- The character stack (Betti space) `Loc_G(X)`, the moduli stack of `G`-local systems on `X(ℂ)`
with its analytic topology, for `G = Spec H`. Over `R` and for connected `X(ℂ)` its points are the
`G`-torsors `P → Spec R` with an equivariant map from `P` to `Hom(π₁X(ℂ), G)`. It is the classical
stack, without derived structure.
See more: ben-zvi-nadler-betti, §1.1, unnumbered.
Catalogue: rt-def-character-stack-moduli-stack-local-systems. -/
abbrev characterStack (H : Type) [CommRing H] [HopfAlgebra ℂ H] {X : Scheme.{0}}
    (s : X ⟶ Spec (.of ℂ)) : BasedCategory.{0, 1} (CommAlgCat.{0} ℂ) :=
  CharacterStack ℂ H (X.ComplexPoints s)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*} [AddCommGroup X]
/-- The dynamic parabolic `P(λ)(S) = {g | lim_{t→0} λ(t) g λ(t)⁻¹ exists}`, `λ = c` a cocharacter
of the split torus `T ↪ G`: `λ(t) g λ(t)⁻¹ ∈ G(S[t^±])` comes from `G(S[t])`.
See more: glc-i-construction-functor, §6.1.1, p. 40, prose.
Catalogue: rt-def-irreducible-local-system-3. -/
def dynamicParabolic (torus : H →ₐ[k] AddMonoidAlgebra k X) (c : X →ₗ[ℤ] ℤ)
    (S : CommAlgCat.{u} k) : Subgroup (Points k H S) :=
  (pointsMap k H ((Polynomial.toLaurentAlg (R := S)).restrictScalars k)).range.comap
    ((MulAut.conj (torusPoint torus (cocharacterPoint c (LaurentPolynomial.isUnit_T 1).unit))
      : Points k H (LaurentPolynomial S) ≃* _).toMonoidHom.comp
      (pointsMap k H (IsScalarTower.toAlgHom k S (LaurentPolynomial S))))

/-- `σ` reduces to `K(S) ≤ G(S)`: a `K`-stable `Q ⊆ P`, `K`-transitive on fibres, fpqc-locally
meeting every fibre (a `K`-torsor `Q` with `Q ×^K G ≅ P`).
See more: glc-i-construction-functor, §6.1.1, p. 40, prose.
Catalogue: rt-def-irreducible-local-system-3. -/
def PrestackTorsor.ReducesTo {Y : CommAlgCat.{u} k ⥤ Type u} (σ : PrestackTorsor G Y)
    (K : ∀ S, Subgroup (G.obj S)) : Prop :=
  ∃ Q : ∀ S, Set (σ.total.obj S), (∀ {S T} (f : S ⟶ T) p, p ∈ Q S → σ.total.map f p ∈ Q T) ∧
    (∀ S g p, g ∈ K S → p ∈ Q S → σ.act S g p ∈ Q S) ∧
    (∀ S p p', p ∈ Q S → p' ∈ Q S → σ.proj.app S p = σ.proj.app S p' →
      ∃ g ∈ K S, σ.act S g p = p') ∧
    ∀ S y, ∃ (T : CommAlgCat.{u} k) (f : S ⟶ T), (f.hom : S →+* T).FaithfullyFlat ∧
      ∃ p ∈ Q T, σ.proj.app T p = Y.map f y

/-- An irreducible `Ǧ`-local system, `Ǧ` split reductive: no reduction to a proper parabolic
`P(λ) ⊊ Ǧ`, `λ` a cocharacter of the split maximal torus.
See more: glc-i-construction-functor, §6.1.1, p. 40, prose.
Catalogue: rt-def-irreducible-local-system-3. -/
def PrestackTorsor.IsIrreducible {ι Y' : Type*} [Finite ι] [AddCommGroup Y'] [Module.Finite ℤ X]
    [Module.Finite ℤ Y'] (Gv : SplitReductiveGroup k H ι X Y') {Y : CommAlgCat.{u} k ⥤ Type u}
    (σ : PrestackTorsor (convPointsFunctor k H) Y) : Prop :=
  ∀ c : X →ₗ[ℤ] ℤ, (∃ S, dynamicParabolic (Gv.torus : H →ₐ[k] _) c S ≠ ⊤) →
    ¬ σ.ReducesTo (dynamicParabolic (Gv.torus : H →ₐ[k] _) c)

end AlgebraicGeometry

/-- The monodromy `ρ` of `π₁(X)` (`X` over `𝔽_q`) is geometrically irreducible: its restriction to
`N = π₁(X ⊗ 𝔽̄_q)` is irreducible (Mathlib's `Representation.IsIrreducible`).
See more: fgv-whittaker-patterns, §0.3, unnumbered.
Catalogue: rt-def-geometrically-irreducible-local-system. -/
def Representation.IsGeometricallyIrreducible {k Γ V : Type*} [Field k] [Group Γ] [AddCommGroup V]
    [Module k V] (ρ : Representation k Γ V) (N : Subgroup Γ) : Prop :=
  Representation.IsIrreducible (ρ.comp N.subtype)
