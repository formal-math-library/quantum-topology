import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.AlgebraicGeometry.Group.Reductive.RootDatum
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace HopfAlgebra

/-- The group functor `R ↦ G(R)` of `G = Spec H` on `k`-algebras, `G(R)` the convolution group
`Points k H R` of `k`-algebra maps `H → R`. It is isomorphic to the library's
`HopfAlgebra.pointsFunctor k H` (`Canon.RingTheory.FormalGroup.CartierDuality`), naturally in `R`:
`AlgebraicGroup.Sanity.nonempty_convPointsFunctor_iso_pointsFunctor`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def convPointsFunctor (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Points k H R)
  map f := GrpCat.ofHom (pointsMap k H f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

namespace SplitReductiveGroup

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y}

/-- `a ∈ Aut G` is a pinned automorphism of `(G, T, B, {u_α})` acting on characters by `φ`: `a`
maps `T` to itself, `a(t) = t ∘ φ` for `t ∈ T(R) = Hom(X, Rˣ)` (`φ` is `χ ↦ χ ∘ a` on
`X = X^*(T)`), and permutes the simple root homomorphisms of the pinning, `a ∘ u_α = u_{π α}`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def Pinning.IsPinnedAut (p : G.Pinning) (a : Aut (convPointsFunctor k H)) (φ : X ≃+ X) : Prop :=
  (∀ (R : CommAlgCat.{u} k) (t : Multiplicative X →* R),
    (a.hom.app R).hom (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t) =
      torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X)
        (t.comp (AddEquiv.toMultiplicative φ).toMonoidHom)) ∧
  ∃ π : Equiv.Perm p.base.support, ∀ i (R : CommAlgCat.{u} k) (x : R),
    (a.hom.app R).hom (rootPoint (p.rootHom i) x) = rootPoint (p.rootHom (π i)) x

/-- The group `Aut(G, T, B, {u_α}) ≅ Out(G)` of pinned automorphisms of a pinned split reductive
group: the automorphisms of `G` mapping `T` to itself and permuting the simple root homomorphisms.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def Pinning.pinnedAut (p : G.Pinning) : Subgroup (Aut (convPointsFunctor k H)) where
  carrier := {a | ∃ φ, p.IsPinnedAut a φ}
  one_mem' := ⟨AddEquiv.refl X, fun _ _ => rfl, Equiv.refl _, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨φa, ha, πa, hπa⟩ ⟨φb, hb, πb, hπb⟩
    refine ⟨φa.trans φb, fun R t => ?_, πa * πb, fun i R x => ?_⟩
    · change (a.hom.app R).hom ((b.hom.app R).hom _) = _
      rw [hb, ha]
      rfl
    · change (a.hom.app R).hom ((b.hom.app R).hom _) = _
      rw [hπb, hπa]
      rfl
  inv_mem' := by
    rintro a ⟨φ, ha, π, hπ⟩
    have hinv (R : CommAlgCat.{u} k) (g : (convPointsFunctor k H).obj R) :
        (a.inv.app R).hom ((a.hom.app R).hom g) = g :=
      congrArg (fun f => f.hom g) (a.hom_inv_id_app R)
    refine ⟨φ.symm, fun R t => ?_, π⁻¹, fun i R x => ?_⟩
    · change (a.inv.app R).hom _ = _
      conv_lhs => rw [show t = (t.comp (AddEquiv.toMultiplicative φ.symm).toMonoidHom).comp
        (AddEquiv.toMultiplicative φ).toMonoidHom from
          MonoidHom.ext fun x => congrArg t (φ.symm_apply_apply x).symm, ← ha]
      exact hinv R _
    · change (a.inv.app R).hom _ = _
      conv_lhs => rw [show i = π (π⁻¹ i) from (π.apply_symm_apply i).symm, ← hπ]
      exact hinv R _

end SplitReductiveGroup

end HopfAlgebra

open HopfAlgebra

namespace AlgebraicGroup

variable {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E] {Out : Type*} [Group Out]

section Twist

variable {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- The twisted Galois action of `σ ∈ Gal(E/F)` on `G_E = (R ↦ G(E ⊗_F R))`:
`g ↦ act(ρ σ) (G(σ ⊗ 1) g)`, natural in `R` because `act(ρ σ)` is defined over `F`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def galoisTwist (ρ : (E ≃ₐ[F] E) →* Out) (act : Out →* Aut G) (σ : E ≃ₐ[F] E) :
    tensorLeft (CommAlgCat.of F E) ⋙ G ⟶ tensorLeft (CommAlgCat.of F E) ⋙ G where
  app R := G.map (CommAlgCat.ofHom σ.toAlgHom ▷ R) ≫ (act (ρ σ)).hom.app _
  naturality R S f := by
    change G.map (CommAlgCat.of F E ◁ f) ≫ G.map (CommAlgCat.ofHom σ.toAlgHom ▷ S) ≫ _ =
      (G.map (CommAlgCat.ofHom σ.toAlgHom ▷ R) ≫ _) ≫ G.map (CommAlgCat.of F E ◁ f)
    rw [← G.map_comp_assoc, whisker_exchange, G.map_comp_assoc, NatTrans.naturality,
      Category.assoc]

/-- The points `G^ρ(R) ⊆ G(E ⊗_F R)` of the Galois twist of `G` by `act ∘ ρ`: the `g` fixed by the
twisted Galois action of every `σ ∈ Gal(E/F)`. Any `G` and any action; the quasi-split form is
`quasiSplitFormPoints`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def galoisTwistFormPoints (ρ : (E ≃ₐ[F] E) →* Out) (act : Out →* Aut G)
    (R : CommAlgCat.{u} F) : Subgroup ((tensorLeft (CommAlgCat.of F E) ⋙ G).obj R) :=
  ⨅ σ, ((galoisTwist E ρ act σ).app R).hom.eqLocus (MonoidHom.id _)

/-- The Galois twist `G^ρ` of `G` by `act ∘ ρ`, `ρ : Aut_F(E) →* Out`, `act : Out →* Aut G`
(Galois descent): the group functor `R ↦ {g ∈ G(E ⊗_F R) | act(ρ σ) (G(σ ⊗ 1) g) = g ∀ σ}`.
Any `G` and any action; the quasi-split form is `quasiSplitForm`. Defined for every `E/F`, which
is NOT assumed finite Galois: only when it is, is the value a form of `G` trivialised by `E`
(statements must assume `[FiniteDimensional F E] [IsGalois F E]`); when `Aut_F(E) = 1` the value
is `R ↦ G(E ⊗_F R)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def galoisTwistForm (ρ : (E ≃ₐ[F] E) →* Out) (act : Out →* Aut G) :
    CommAlgCat.{u} F ⥤ GrpCat.{u} where
  obj R := GrpCat.of (galoisTwistFormPoints E ρ act R)
  map {R S} f := GrpCat.ofHom <| (((tensorLeft (CommAlgCat.of F E) ⋙ G).map f).hom.comp
    (Subgroup.subtype _)).codRestrict _ fun g => Subgroup.mem_iInf.mpr fun σ => by
      have hg : ((galoisTwist E ρ act σ).app R).hom g.1 = g.1 := Subgroup.mem_iInf.mp g.2 σ
      have h := congrArg (fun φ => φ.hom g.1) ((galoisTwist E ρ act σ).naturality f)
      simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply, hg] at h
      exact h
  map_id R := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (congrArg (fun φ => φ.hom g.1) ((tensorLeft (CommAlgCat.of F E) ⋙ G).map_id R)))
  map_comp f f' := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (congrArg (fun φ => φ.hom g.1) ((tensorLeft (CommAlgCat.of F E) ⋙ G).map_comp f f')))

end Twist

section Pinned

variable {H : Type u} [CommRing H] [HopfAlgebra F H] {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup F H ι X Y}

/-- The points `G^ρ(R) ⊆ G(E ⊗_F R)` of the quasi-split form of the pinned split reductive group
`(G, T, B, {u_α})`: the `g` fixed by `act(ρ σ) ∘ G(σ ⊗ 1)` for every `σ ∈ Aut_F(E)`, where `act`
takes values in the pinned automorphisms. `E/F` is NOT assumed finite Galois: only when it is, are
these the points of a form of `G` trivialised by `E`; when `Aut_F(E) = 1` they are all of
`G(E ⊗_F R)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def quasiSplitFormPoints (p : G.Pinning) (ρ : (E ≃ₐ[F] E) →* Out) (act : Out →* p.pinnedAut)
    (R : CommAlgCat.{u} F) :
    Subgroup ((tensorLeft (CommAlgCat.of F E) ⋙ convPointsFunctor F H).obj R) :=
  galoisTwistFormPoints E ρ (p.pinnedAut.subtype.comp act) R

/-- The quasi-split form `G^ρ` of the pinned split reductive group `(G, T, B, {u_α})` attached to
the `Out`-torsor `ρ : Aut_F(E) →* Out`, `Out` acting by pinned automorphisms
`act : Out →* Aut(G, T, B, {u_α})`: the group functor
`R ↦ {g ∈ G(E ⊗_F R) | act(ρ σ) (G(σ ⊗ 1) g) = g ∀ σ}`. Defined for every `E/F`, which is NOT
assumed finite Galois: only when it is (`Aut_F(E) = Gal(E/F)`), is the value a form of `G`
trivialised by `E` (statements must assume `[FiniteDimensional F E] [IsGalois F E]`); when
`Aut_F(E) = 1` the value is `R ↦ G(E ⊗_F R)` (for `E = ℚ(∛2)` over `ℚ`, `Res_{E/ℚ} G_E`).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3, unnumbered (introductory
notations), p. 38.
Catalogue: nt-con-quasi-split-form-of-a-reductive-group. -/
def quasiSplitForm (p : G.Pinning) (ρ : (E ≃ₐ[F] E) →* Out) (act : Out →* p.pinnedAut) :
    CommAlgCat.{u} F ⥤ GrpCat.{u} :=
  galoisTwistForm E ρ (p.pinnedAut.subtype.comp act)

end Pinned

variable {E}

open TensorProduct in
/-- Matched (appariés) quasi-split forms: for pinned split reductive groups `G₁, G₂` whose based
root data are isogenous through `ψ`, with `Out_{1,2}` acting on them by pinned automorphisms
`act₁, act₂` that induce its actions on characters (`θ` on `X^*(T₁) ⊗ ℚ`, and
`ψ^*⁻¹ ∘ θ ∘ ψ^*` on `X^*(T₂) ⊗ ℚ`; `act θ` acts on characters by `χ ↦ χ ∘ (act θ)⁻¹`), `H₁, H₂`
are, up to isomorphism, the quasi-split forms `G₁^ρ, G₂^ρ` for one and the same
`Out_{1,2}`-torsor `ρ : Gal(E/F) →* Out_{1,2}`, `E/F` finite Galois.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.5, unnumbered, p. 24.
Catalogue: nt-def-matched-appari-s-quasi-split-forms. -/
def AreMatched {ι₁ ι₂ X₁ Y₁ X₂ Y₂ : Type*} [Finite ι₁] [Finite ι₂] [AddCommGroup X₁]
    [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂] [Module.Finite ℤ X₁]
    [Module.Finite ℤ Y₁] [Module.Finite ℤ X₂] [Module.Finite ℤ Y₂] {A₁ A₂ : Type u} [CommRing A₁]
    [HopfAlgebra F A₁] [CommRing A₂] [HopfAlgebra F A₂] {G₁ : SplitReductiveGroup F A₁ ι₁ X₁ Y₁}
    {G₂ : SplitReductiveGroup F A₂ ι₂ X₂ Y₂} {p₁ : G₁.Pinning} {p₂ : G₂.Pinning}
    (ψ : RootPairing.Isogeny G₁.rootDatum p₁.base G₂.rootDatum p₂.base)
    (act₁ : ψ.outGroup →* p₁.pinnedAut) (act₂ : ψ.outGroup →* p₂.pinnedAut)
    (H₁ H₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}) : Prop :=
  (∀ θ : ψ.outGroup, ∃ φ : X₁ ≃+ X₁, p₁.IsPinnedAut (act₁ θ) φ ∧
    ∀ x, (θ : (ℚ ⊗[ℤ] X₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] X₁) × (ℚ ⊗[ℤ] Y₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] Y₁)).1
      ((1 : ℚ) ⊗ₜ[ℤ] φ x) = (1 : ℚ) ⊗ₜ[ℤ] x) ∧
  (∀ θ : ψ.outGroup, ∃ φ : X₂ ≃+ X₂, p₂.IsPinnedAut (act₂ θ) φ ∧
    ∀ x, (θ : (ℚ ⊗[ℤ] X₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] X₁) × (ℚ ⊗[ℤ] Y₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] Y₁)).1
      (ψ.weightEquiv ((1 : ℚ) ⊗ₜ[ℤ] φ x)) = ψ.weightEquiv ((1 : ℚ) ⊗ₜ[ℤ] x)) ∧
  ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E) (_ : IsGalois F E)
    (ρ : (E ≃ₐ[F] E) →* ψ.outGroup),
    Nonempty (H₁ ≅ quasiSplitForm E p₁ ρ act₁) ∧ Nonempty (H₂ ≅ quasiSplitForm E p₂ ρ act₂)

end AlgebraicGroup

namespace AlgebraicGeometry.Scheme

open MonObj in
/-- The neutral component `J⁰` of a group scheme `J → S`: the points `x` lying in the connected
component of the unit `e(s)` of their fibre `J_s`, `s = p(x)`; so `(J⁰)_s = (J_s)°`. For `J = J¹`
over `c` this is Ngô's open subgroup scheme `J⁰ ⊆ J¹` of neutral components.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered (just before
Définition 2.4.5), p. 35.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
def fiberwiseIdentityComponent {S : Scheme.{u}} (J : Over S) [GrpObj J] : Set J.left :=
  {x | x ∈ connectedComponentIn (J.hom ⁻¹' {J.hom x}) (η[J].left (J.hom x))}

end AlgebraicGeometry.Scheme
