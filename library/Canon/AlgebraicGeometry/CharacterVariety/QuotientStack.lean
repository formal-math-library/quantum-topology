import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Canon.AlgebraicGeometry.Group.Torsor.Associated
import Canon.AlgebraicGeometry.Spectral.FpqcSheaf
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

variable {k : CommRingCat.{u}} (Γ : Type u) [Group Γ] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The conjugation action `g · ρ = g ρ g⁻¹` of `G(A)` on `R_G(Γ)(A) = Hom(Γ, G(A))`, as a
`MulAction` (the `A`-component of `conjAction`); not a global instance, made one only locally.
See more: Ben-Zvi, Brochier, Jordan, Quantum character varieties and braided module categories,
§1, unnumbered, pdf p. 2.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev conjMulAction (A : CommAlgCat.{u} k) :
    MulAction (G.obj A) ((representations Γ G).obj A) where
  smul := (conjAction Γ G).smul A
  one_smul := (conjAction Γ G).one_smul A
  mul_smul := (conjAction Γ G).mul_smul A

attribute [local instance] conjMulAction

/-- The sheaf clause on the total space of a point of a quotient stack over `Spec R`:
`π : E → Spec R` satisfies the fpqc sheaf condition relative to `Spec R`. For every
`s : Spec S → Spec R` and every covering family `P` of `Spec S` in the fpqc precoverage
`CommAlgCat.fpqcPrecoverage` (flat arrows, finitely many of them jointly surjective), a compatible
family of points of `E` over the restrictions of `s` glues to exactly one point of `E(S)` over `s`.
When `Spec R` is itself an fpqc sheaf (faithfully flat descent for algebra maps) this is the sheaf
condition on `E` for those families; stated relative to the base it passes to every base change
without that fact.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10 (the definition there of a quotient stack, whose points are torsors that are fpqc
sheaves).

Catalogue: qt-def-g-character-stack-ch-g-x. -/
def IsFpqcSheafOver {E : CommAlgCat.{u} k ⥤ Type u} {R : CommAlgCat.{u} k}
    (π : E ⟶ coyoneda.obj (op R)) : Prop :=
  ∀ (S : CommAlgCat.{u} k) (s : R ⟶ S) (P : Presieve (op S)),
    P ∈ (CommAlgCat.fpqcPrecoverage k).coverings (op S) →
    ∀ x : Presieve.FamilyOfElements (unopUnop _ ⋙ E) P, x.Compatible →
      (∀ ⦃Y : (CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ op S) (hf : P f),
        π.app Y.unop (x f hf) = s ≫ f.unop) →
      ∃! e : E.obj S, π.app S e = s ∧ x.IsAmalgamation e

/-- The sheaf clause passes to base change: if the total space of an `R`-point `a` of `[X/G]`
satisfies `IsFpqcSheafOver`, so does that of its pull-back `a ×_{Spec R} Spec R'` along
`φ : R ⟶ R'`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isFpqcSheafOver_pullback {X : CommAlgCat.{u} k ⥤ Type u}
    [∀ R, MulAction (G.obj R) (X.obj R)] {R R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (a : Prestack.QuotientStack G X R) (ha : IsFpqcSheafOver a.proj) :
    IsFpqcSheafOver ((Prestack.QuotientStack.pullback φ).obj a).proj := by
  intro S s P hP x hx hxs
  let y : Presieve.FamilyOfElements (unopUnop _ ⋙ a.tot) P := fun Y f hf => (x f hf).1.1
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hg
    exact congrArg (fun p => p.1.1) (hx g₁ g₂ h₁ h₂ hg)
  have hys : ∀ ⦃Y : (CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ op S) (hf : P f),
      a.proj.app Y.unop (y f hf) = (φ ≫ s) ≫ f.unop := by
    intro Y f hf
    refine (x f hf).2.trans ?_
    rw [Category.assoc]
    exact congrArg (φ ≫ ·) (hxs f hf)
  obtain ⟨e, ⟨he, hea⟩, heu⟩ := ha S (φ ≫ s) P hP y hy hys
  refine ⟨⟨(e, s), he⟩, ⟨rfl, fun Y f hf => ?_⟩, fun t ⟨ht, hta⟩ => ?_⟩
  · refine Subtype.ext (Prod.ext (hea f hf) ?_)
    exact (hxs f hf).symm
  · have h1 : t.1.1 = e := heu t.1.1 ⟨t.2.trans (congrArg (φ ≫ ·) ht), fun Y f hf =>
      congrArg (fun p => p.1.1) (hta f hf)⟩
    exact Subtype.ext (Prod.ext h1 ht)

/-- The `G`-character stack `Ch_G(Γ) = [R_G(Γ)/G]` (for `Γ = π₁(X, p)`, `X` path-connected:
`Ch_G(X)`, written `characterQuotientStackOfSpace`), the quotient stack of the representation
functor `A ↦ Hom(Γ, G(A))` by conjugation, as a pseudofunctor on `k`-algebras: `A ↦` the
`G`-torsors `E` over `Spec A` whose total space satisfies the sheaf clause `IsFpqcSheafOver`, with
an equivariant map to `R_G(Γ)`; the morphisms are those of the quotient prestack
`Prestack.quotientStack` (a full sub-pseudofunctor of it, base change the pull-back of torsors).
Wider than the print in `Γ`, `G` and `k`; descent, for `G` an fpqc sheaf, is expected and not proved; for other `G` it is not claimed (see the module docstring). The quotient prestack of
representations and conjugating elements is `AlgebraicGeometry.Space.CharacterStack`; its
groupoid of points at one group is the root-level `CharacterStack`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
See more: Ben-Zvi, Brochier, Jordan, Quantum character varieties and braided module categories,
§1, unnumbered, pdf p. 2.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
def characterQuotientStack :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat.{u + 1, u + 1} :=
  pseudofunctorOfIsLocallyDiscrete
    (fun R : LocallyDiscrete (CommAlgCat.{u} k) => Cat.of (ObjectProperty.FullSubcategory
      (fun a : Prestack.QuotientStack G (representations Γ G) R.as => IsFpqcSheafOver a.proj)))
    (fun {R S : LocallyDiscrete (CommAlgCat.{u} k)} (φ : R ⟶ S) =>
      (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Prestack.QuotientStack.pullback φ.as)
        (fun a => isFpqcSheafOver_pullback G φ.as a.obj a.property)).toCatHom)
    (fun R => Cat.Hom.isoMk (NatIso.ofComponents (fun a => ObjectProperty.isoMk _
      ((Cat.Hom.toNatIso ((Prestack.quotientStack G (representations Γ G)).mapId R)).app a.obj))
      (fun f => ObjectProperty.hom_ext _ ((Cat.Hom.toNatIso
        ((Prestack.quotientStack G (representations Γ G)).mapId R)).hom.naturality f.hom))))
    (fun {R R' R''} φ ψ => Cat.Hom.isoMk (NatIso.ofComponents (fun a => ObjectProperty.isoMk _
      ((Cat.Hom.toNatIso
        ((Prestack.quotientStack G (representations Γ G)).mapComp φ ψ)).app a.obj))
      (fun f => ObjectProperty.hom_ext _ ((Cat.Hom.toNatIso
        ((Prestack.quotientStack G (representations Γ G)).mapComp φ ψ)).hom.naturality f.hom))))
    (fun f g h => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun a => ?_))
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ a).symm
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine ObjectProperty.hom_ext _ (Prestack.QuotientStack.Hom.ext
        (NatTrans.ext (funext fun S => ?_)))
      ext p
      rfl)
    (fun {b₀ b₁} f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun a => ?_))
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ a).symm
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine ObjectProperty.hom_ext _ (Prestack.QuotientStack.Hom.ext
        (NatTrans.ext (funext fun S => ?_)))
      ext p
      rfl)
    (fun {b₀ b₁} f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun a => ?_))
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ a).symm
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine ObjectProperty.hom_ext _ (Prestack.QuotientStack.Hom.ext
        (NatTrans.ext (funext fun S => ?_)))
      ext p
      rfl)

/-- The `G`-character stack `Ch_G(X)` of a path-connected topological space `X`, read at a
basepoint `p`: `characterQuotientStack` at `Γ = π₁(X, p)` in the field's order of multiplication
(`FundamentalGroup.Concat`, first loop first). The binder `[PathConnectedSpace X]` is the regime in
which `π₁(X, p)` sees all of `X`: off it (e.g. `X = S¹ ⊔ S¹`) the print's `Ch_G(X)` is the product
over the path components, which this object would not be, so it is not formed there. Wider than the
print in `G` and `k`; descent, for `G` an fpqc sheaf, is not yet proved (see the module docstring).
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.
See more: Ben-Zvi, Brochier, Jordan, Quantum character varieties and braided module categories,
§1, unnumbered, pdf p. 2.
Catalogue: qt-def-g-character-stack-ch-g-x. -/
noncomputable abbrev characterQuotientStackOfSpace (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] (p : X) :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat.{u + 1, u + 1} :=
  characterQuotientStack (FundamentalGroup.Concat X p) G

/-- The total space `G × Y` of the trivial `G`-torsor over a functor `Y` on `k`-algebras.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10 (a representation is a local system with a trivialization).

Catalogue: qt-def-g-character-stack-ch-g-x. -/
def trivialTorsor (Y : CommAlgCat.{u} k ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u where
  obj S := G.obj S × Y.obj S
  map f := TypeCat.ofHom fun p => ((G.map f).hom p.1, Y.map f p.2)
  map_id S := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- `G` acts on the trivial torsor `G × Y` by left multiplication on the first factor.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
abbrev trivialTorsorAct (Y : CommAlgCat.{u} k ⥤ Type u) (S : CommAlgCat.{u} k) :
    MulAction (G.obj S) ((trivialTorsor G Y).obj S) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

attribute [local instance] trivialTorsorAct

/-- The projection `G × Y → Y` of the trivial torsor.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
def trivialTorsorProj (Y : CommAlgCat.{u} k ⥤ Type u) : trivialTorsor G Y ⟶ Y where
  app R := TypeCat.ofHom Prod.snd
  naturality R S f := by ext; rfl

/-- The trivial torsor `G × Y → Y` is a `G`-torsor: the point `(1, y)` trivializes it over `y`
without base change.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isTorsor_trivialTorsorProj (Y : CommAlgCat.{u} k ⥤ Type u) :
    Prestack.IsTorsor G (trivialTorsorProj G Y) where
  map_smul f g e := Prod.ext (map_mul (G.map f).hom g e.1) rfl
  app_smul g e := rfl
  locallyTrivial R x := by
    refine ⟨R, 𝟙 R, ?_, (1, x), ?_, fun S ψ e he => ⟨e.1, ?_, fun g hg => ?_⟩⟩
    · show (algebraMap R R).FaithfullyFlat
      exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
    · show x = Y.map (𝟙 R) x
      simp
    · have he' : e.2 = Y.map ψ x := by rw [Category.id_comp] at he; exact he
      exact Prod.ext (show e.1 * (G.map ψ).hom 1 = e.1 by simp) he'.symm
    · have h1 := congrArg Prod.fst hg
      change g * (G.map ψ).hom 1 = e.1 at h1
      simpa using h1

/-- The trivial torsor `G × Spec A → Spec A` satisfies the sheaf clause `IsFpqcSheafOver` when `G`
(as a functor to sets) is an fpqc sheaf, `CommAlgCat.IsFpqcSheaf`: a compatible family over the
restrictions of `s` is a compatible family of `G`, glued in `G` alone.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isFpqcSheafOver_trivialTorsorProj (hG : CommAlgCat.IsFpqcSheaf (G ⋙ forget GrpCat))
    (A : CommAlgCat.{u} k) :
    IsFpqcSheafOver (trivialTorsorProj G (coyoneda.obj (op A))) := by
  intro S s P hP x hx hxs
  have hsh := ((isSheaf_iff_isSheaf_of_type _ _).1 hG).isSheafFor_of_mem_precoverage hP
  let y : Presieve.FamilyOfElements (unopUnop _ ⋙ G ⋙ forget GrpCat) P :=
    fun Y f hf => (x f hf).1
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hg
    exact congrArg Prod.fst (hx g₁ g₂ h₁ h₂ hg)
  obtain ⟨g, hg, hgu⟩ := hsh y hy
  refine ⟨(g, s), ⟨rfl, fun Y f hf => Prod.ext (hg f hf) (hxs f hf).symm⟩, fun t ⟨ht, hta⟩ => ?_⟩
  exact Prod.ext (hgu t.1 fun Y f hf => congrArg Prod.fst (hta f hf)) ht

variable {Γ G}

/-- The `A`-point of `Ch_G(Γ)` given by a representation `ρ : Γ → G(A)`: the trivial torsor
`G × Spec A` with the equivariant map `(g, x) ↦ g · x_*(ρ)` to `R_G(Γ)`. It is a point of the
quotient prestack; of `characterQuotientStack` when `G` is an fpqc sheaf
(`isFpqcSheafOver_ofRep`).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
def ofRep {A : CommAlgCat.{u} k} (ρ : (representations Γ G).obj A) :
    Prestack.QuotientStack G (representations Γ G) A where
  tot := trivialTorsor G (coyoneda.obj (op A))
  proj := trivialTorsorProj G _
  isTorsor := isTorsor_trivialTorsorProj G _
  map :=
    { app S := TypeCat.ofHom fun p => p.1 • (representations Γ G).map p.2 ρ
      naturality S S' f := by
        ext p
        refine MonoidHom.ext fun γ => ?_
        let r : Γ →* G.obj A := ρ
        change (G.map f).hom p.1 * (G.map (p.2 ≫ f)).hom (r γ) * ((G.map f).hom p.1)⁻¹ =
          (G.map f).hom (p.1 * (G.map p.2).hom (r γ) * p.1⁻¹)
        simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply,
          map_mul, map_inv] }
  map_smul S g e := mul_smul g e.1 _

/-- The point `ofRep ρ` satisfies the sheaf clause when `G` is an fpqc sheaf, so it is an object of
`characterQuotientStack Γ G` at `A`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
theorem isFpqcSheafOver_ofRep (hG : CommAlgCat.IsFpqcSheaf (G ⋙ forget GrpCat))
    {A : CommAlgCat.{u} k} (ρ : (representations Γ G).obj A) :
    IsFpqcSheafOver (ofRep ρ).proj :=
  isFpqcSheafOver_trivialTorsorProj G hG A

/-- A conjugating element `g` with `g · ρ = σ` gives a morphism `ofRep ρ ⟶ ofRep σ`: the map
`(h, x) ↦ (h x_*(g)⁻¹, x)` of trivial torsors.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
def ofRepHom {A : CommAlgCat.{u} k} {ρ σ : (representations Γ G).obj A} (g : G.obj A)
    (h : g • ρ = σ) : Prestack.QuotientStack.Hom (ofRep ρ) (ofRep σ) where
  hom :=
    { app S := TypeCat.ofHom fun p => (p.1 * ((G.map p.2).hom g)⁻¹, p.2)
      naturality S S' f := by
        ext p
        change ((G.map f).hom p.1 * ((G.map (p.2 ≫ f)).hom g)⁻¹, p.2 ≫ f) =
          ((G.map f).hom (p.1 * ((G.map p.2).hom g)⁻¹), p.2 ≫ f)
        simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply,
          map_mul, map_inv] }
  hom_proj := by ext; rfl
  hom_map := by
    subst h
    ext S p
    refine MonoidHom.ext fun γ => ?_
    let r : Γ →* G.obj A := ρ
    change (p.1 * ((G.map p.2).hom g)⁻¹) * (G.map p.2).hom (g * r γ * g⁻¹) *
        (p.1 * ((G.map p.2).hom g)⁻¹)⁻¹ = p.1 * (G.map p.2).hom (r γ) * p.1⁻¹
    simp only [map_mul, map_inv]
    group
  app_smul S g' e := Prod.ext (mul_assoc _ _ _) rfl

/-- Conjugate representations give isomorphic points: `g · ρ = σ` gives `ofRep ρ ≅ ofRep σ`,
with inverse the morphism of `g⁻¹`.
See more: Brochier, Jordan, Snyder, On dualizability of braided tensor categories, §1.5.2,
unnumbered, pdf p. 15.

Catalogue: qt-def-g-character-stack-ch-g-x. -/
def ofRepIso {A : CommAlgCat.{u} k} {ρ σ : (representations Γ G).obj A} (g : G.obj A)
    (h : g • ρ = σ) : ofRep ρ ≅ ofRep σ where
  hom := ofRepHom g h
  inv := ofRepHom g⁻¹ (by rw [← h, smul_smul, inv_mul_cancel, one_smul])
  hom_inv_id := Prestack.QuotientStack.Hom.ext (by
    ext S p
    change ((p.1 * ((G.map p.2).hom g)⁻¹) * ((G.map p.2).hom g⁻¹)⁻¹, p.2) = (p.1, p.2)
    simp only [map_inv, inv_inv, inv_mul_cancel_right])
  inv_hom_id := Prestack.QuotientStack.Hom.ext (by
    ext S p
    change ((p.1 * ((G.map p.2).hom g⁻¹)⁻¹) * ((G.map p.2).hom g)⁻¹, p.2) = (p.1, p.2)
    simp only [map_inv, inv_inv, mul_inv_cancel_right])

end AlgebraicGeometry.Space
