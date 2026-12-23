/-
Tests for topological quantum field theories in the form of Atiyah's axioms.
-/
import Canon.Bordism.AtiyahTQFT
import Canon.Bordism.TQFT.Sanity
import Canon.Lemmas.Bordism.ComparisonData

/-!
# Tests for `BordismB.AtiyahTQFT`

* The conditions of the source: the comparison isomorphisms of a theory are natural, and they
  satisfy the associativity, the unit and the symmetry condition; conversely a functor with
  comparison isomorphisms which are natural and satisfy the three conditions is a theory, and a
  theory is determined by its functor and its comparison isomorphisms.
* The link with `BordismB.TQFT`: taking the functor of a symmetric monoidal functor with its
  comparison isomorphisms is a bijection from the theories `BordismB.TQFT n D` to the theories
  `BordismB.AtiyahTQFT n D`.
* Examples: the trivial theory, and the colouring theory, whose value on a manifold is the
  module of functions on its colourings, whose isomorphisms `Φ` multiply the functions on the
  colourings of the two pieces, and whose value on the sphere is the number of colours.
* Values: the cylinder goes to the identity, a gluing to a composite, equivalent cobordisms to
  the same map and a diffeomorphism to an isomorphism; with values in vector spaces the value
  on the empty manifold has dimension one, the dimensions multiply under disjoint unions, every
  value has finite dimension and a closed manifold of dimension `n + 1` goes to a scalar.
* What is not a theory: the constant functor at the unit object of the rational vector spaces
  with the unit isomorphisms as `Φ` and with `-1` as `Φ₀`; a constant functor at an object
  which is not isomorphic to the unit object, with any comparison isomorphisms.
-/

namespace BordismB.AtiyahTQFTSanity

open CategoryTheory MonoidalCategory
open ClosedOrientedManifold

universe v u

variable {n : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-! ### The conditions of the source -/

/-- The isomorphisms `Φ` are natural in the two manifolds: for classes of cobordisms
`f : M → N` and `g : M' → N'`, whose disjoint union is `f ⊗ₘ g`,
`Φ_{N,N'} ∘ (Z(f) ⊗ Z(g)) = Z(f ⊔ g) ∘ Φ_{M,M'}`. -/
theorem naturality (A : AtiyahTQFT n D) {M N M' N' : ClosedOrientedManifold n} (f : M ⟶ N)
    (g : M' ⟶ N') :
    (A.Z.map f ⊗ₘ A.Z.map g) ≫ (A.Φ N N').hom = (A.Φ M M').hom ≫ A.Z.map (f ⊗ₘ g) := by
  obtain ⟨_, hμ, -⟩ := A.isSymmetricMonoidal
  rw [← hμ, ← hμ]
  exact Functor.LaxMonoidal.μ_natural A.Z f g

/-- Naturality for two cobordisms `W` and `W'` and their disjoint union. -/
theorem naturality_mk (A : AtiyahTQFT n D) {M N M' N' : ClosedOrientedManifold n}
    (W : BordismB M N) (W' : BordismB M' N') :
    (A.Z.map (Hom.mk W : M ⟶ N) ⊗ₘ A.Z.map (Hom.mk W' : M' ⟶ N')) ≫ (A.Φ N N').hom =
      (A.Φ M M').hom ≫ A.Z.map (Hom.mk (W.sum W') : M.sum M' ⟶ N.sum N') :=
  naturality A (Hom.mk W) (Hom.mk W')

/-- Condition (1), associativity: `Φ_{M⊔N,P} ∘ (Φ_{M,N} ⊗ id)`, followed by the value of `Z` on
the class of the canonical diffeomorphism `(M ⊔ N) ⊔ P ≃ M ⊔ (N ⊔ P)`, is the associator of the
target followed by `Φ_{M,N⊔P} ∘ (id ⊗ Φ_{N,P})`. -/
theorem associativity_condition (A : AtiyahTQFT n D) (M N P : ClosedOrientedManifold n) :
    (A.Φ M N).hom ▷ A.Z.obj P ≫ (A.Φ (M.sum N) P).hom ≫
        A.Z.map (Hom.ofDiffeo (sumAssoc M N P) (preserves_sumAssoc M N P) :
          (M.sum N).sum P ⟶ M.sum (N.sum P)) =
      (α_ (A.Z.obj M) (A.Z.obj N) (A.Z.obj P)).hom ≫ A.Z.obj M ◁ (A.Φ N P).hom ≫
        (A.Φ M (N.sum P)).hom := by
  obtain ⟨_, hμ, -⟩ := A.isSymmetricMonoidal
  rw [← hμ, ← hμ, ← hμ, ← hμ]
  exact Functor.LaxMonoidal.associativity A.Z M N P

/-- Condition (2), unit: `Φ_{M,∅} ∘ (id ⊗ Φ₀)`, followed by the value of `Z` on the class of
the canonical diffeomorphism `M ⊔ ∅ ≃ M`, is the unit isomorphism `Z(M) ⊗ 𝟙 ≅ Z(M)` of the
target. -/
theorem unit_condition (A : AtiyahTQFT n D) (M : ClosedOrientedManifold n) :
    A.Z.obj M ◁ A.Φ₀.hom ≫ (A.Φ M (empty n)).hom ≫
        A.Z.map (Hom.ofDiffeo (sumEmpty M) (preserves_sumEmpty M) : M.sum (empty n) ⟶ M) =
      (ρ_ (A.Z.obj M)).hom := by
  obtain ⟨_, hμ, hε⟩ := A.isSymmetricMonoidal
  rw [← hμ, ← hε]
  exact (Functor.LaxMonoidal.right_unitality A.Z M).symm

/-- Condition (3), symmetry: `Z(c_s) ∘ Φ_{M,M'} = Φ_{M',M} ∘ r` for the exchange
`s : M ⊔ M' ≃ M' ⊔ M` and the symmetry `r` of the target. -/
theorem symmetry_condition (A : AtiyahTQFT n D) (M M' : ClosedOrientedManifold n) :
    (A.Φ M M').hom ≫ A.Z.map (Hom.ofDiffeo (sumComm M M') (preserves_sumComm M M') :
        M.sum M' ⟶ M'.sum M) =
      (β_ (A.Z.obj M) (A.Z.obj M')).hom ≫ (A.Φ M' M).hom := by
  obtain ⟨_, hμ, -⟩ := A.isSymmetricMonoidal
  rw [← hμ, ← hμ]
  exact Functor.LaxBraided.braided (F := A.Z) M M'

/-- The unit condition on the other side: `Φ_{∅,M} ∘ (Φ₀ ⊗ id)`, followed by the value of `Z`
on the class of the canonical diffeomorphism `∅ ⊔ M ≃ M`, is the unit isomorphism
`𝟙 ⊗ Z(M) ≅ Z(M)` of the target. -/
theorem left_unit_condition (A : AtiyahTQFT n D) (M : ClosedOrientedManifold n) :
    A.Φ₀.hom ▷ A.Z.obj M ≫ (A.Φ (empty n) M).hom ≫
        A.Z.map (Hom.ofDiffeo (emptySum M) (preserves_emptySum M) : (empty n).sum M ⟶ M) =
      (λ_ (A.Z.obj M)).hom := by
  obtain ⟨_, hμ, hε⟩ := A.isSymmetricMonoidal
  rw [← hμ, ← hε]
  exact (Functor.LaxMonoidal.left_unitality A.Z M).symm

/-- The data of a theory: its functor with its comparison isomorphisms. -/
def data (A : AtiyahTQFT n D) :
    (Z : ClosedOrientedManifold n ⥤ D) ×'
      (∀ M M' : ClosedOrientedManifold n, Z.obj M ⊗ Z.obj M' ≅ Z.obj (M.sum M')) ×'
        (𝟙_ D ≅ Z.obj (empty n)) :=
  ⟨A.Z, A.Φ, A.Φ₀⟩

/-- A theory is determined by its functor and its comparison isomorphisms. -/
theorem data_injective : Function.Injective (data : AtiyahTQFT n D → _) := by
  rintro ⟨Z, Φ, Φ₀, h⟩ ⟨Z', Φ', Φ₀', h'⟩ hd
  cases hd
  rfl

/-- A functor from the cobordism category with isomorphisms `Φ_{M,M'}` and `Φ₀` is the data of
a theory exactly when the `Φ_{M,M'}` are natural and the associativity, the unit and the
symmetry condition of the source hold. -/
theorem exists_data_eq_iff (Z : ClosedOrientedManifold n ⥤ D)
    (Φ : ∀ M M' : ClosedOrientedManifold n, Z.obj M ⊗ Z.obj M' ≅ Z.obj (M.sum M'))
    (Φ₀ : 𝟙_ D ≅ Z.obj (empty n)) :
    (∃ A : AtiyahTQFT n D, data A = ⟨Z, Φ, Φ₀⟩) ↔
      (∀ (M N M' N' : ClosedOrientedManifold n) (f : M ⟶ N) (g : M' ⟶ N'),
        (Z.map f ⊗ₘ Z.map g) ≫ (Φ N N').hom = (Φ M M').hom ≫ Z.map (f ⊗ₘ g)) ∧
      (∀ M N P : ClosedOrientedManifold n,
        (Φ M N).hom ▷ Z.obj P ≫ (Φ (M.sum N) P).hom ≫
            Z.map (Hom.ofDiffeo (sumAssoc M N P) (preserves_sumAssoc M N P) :
              (M.sum N).sum P ⟶ M.sum (N.sum P)) =
          (α_ (Z.obj M) (Z.obj N) (Z.obj P)).hom ≫ Z.obj M ◁ (Φ N P).hom ≫
            (Φ M (N.sum P)).hom) ∧
      (∀ M : ClosedOrientedManifold n,
        Z.obj M ◁ Φ₀.hom ≫ (Φ M (empty n)).hom ≫
            Z.map (Hom.ofDiffeo (sumEmpty M) (preserves_sumEmpty M) : M.sum (empty n) ⟶ M) =
          (ρ_ (Z.obj M)).hom) ∧
      ∀ M M' : ClosedOrientedManifold n,
        (Φ M M').hom ≫ Z.map (Hom.ofDiffeo (sumComm M M') (preserves_sumComm M M') :
            M.sum M' ⟶ M'.sum M) =
          (β_ (Z.obj M) (Z.obj M')).hom ≫ (Φ M' M).hom := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨Z', Φ', Φ₀', h'⟩ := A
    cases hA
    exact ⟨fun M N M' N' f g => naturality ⟨_, _, _, h'⟩ f g,
      associativity_condition ⟨_, _, _, h'⟩, unit_condition ⟨_, _, _, h'⟩,
      symmetry_condition ⟨_, _, _, h'⟩⟩
  · rintro ⟨hnat, hassoc, hunit, hsymm⟩
    exact ⟨⟨Z, Φ, Φ₀, exists_braided_of_comparison Z Φ Φ₀ (fun f g => hnat _ _ _ _ f g) hassoc
      hunit hsymm⟩, rfl⟩

/-- Two theories with the same functor are equal as soon as the maps of their comparison
isomorphisms agree. -/
theorem mk_eq_mk_of_hom {Z : ClosedOrientedManifold n ⥤ D}
    {Φ Φ' : ∀ M M' : ClosedOrientedManifold n, Z.obj M ⊗ Z.obj M' ≅ Z.obj (M.sum M')}
    {Φ₀ Φ₀' : 𝟙_ D ≅ Z.obj (empty n)}
    (h : ∃ _ : Z.Braided, (∀ M M', Functor.Monoidal.μIso Z M M' = Φ M M') ∧
      Functor.Monoidal.εIso Z = Φ₀)
    (h' : ∃ _ : Z.Braided, (∀ M M', Functor.Monoidal.μIso Z M M' = Φ' M M') ∧
      Functor.Monoidal.εIso Z = Φ₀')
    (hΦ : ∀ M M', (Φ M M').hom = (Φ' M M').hom) (hΦ₀ : Φ₀.hom = Φ₀'.hom) :
    (⟨Z, Φ, Φ₀, h⟩ : AtiyahTQFT n D) = ⟨Z, Φ', Φ₀', h'⟩ := by
  obtain rfl : Φ = Φ' := funext fun M => funext fun M' => Iso.ext (hΦ M M')
  obtain rfl : Φ₀ = Φ₀' := Iso.ext hΦ₀
  rfl

/-! ### The link with symmetric monoidal functors -/

/-- The data of a theory that is given as a symmetric monoidal functor: its functor with its
tensor and unit comparison isomorphisms. -/
noncomputable def ofTQFT (T : TQFT n D) : AtiyahTQFT n D where
  Z := T.toFunctor
  Φ M M' := Functor.Monoidal.μIso T.toFunctor M M'
  Φ₀ := Functor.Monoidal.εIso T.toFunctor
  isSymmetricMonoidal := ⟨T.toFunctorBraided, fun _ _ => rfl, rfl⟩

theorem ofTQFT_Z (T : TQFT n D) : (ofTQFT T).Z = T.toFunctor :=
  rfl

theorem ofTQFT_Φ (T : TQFT n D) (M M' : ClosedOrientedManifold n) :
    (ofTQFT T).Φ M M' = Functor.Monoidal.μIso T.toFunctor M M' :=
  rfl

theorem ofTQFT_Φ₀ (T : TQFT n D) : (ofTQFT T).Φ₀ = Functor.Monoidal.εIso T.toFunctor :=
  rfl

/-- The theories in the form of Atiyah's data are the symmetric monoidal functors from the
cobordism category: every theory is the data of exactly one symmetric monoidal functor. -/
theorem bijective_ofTQFT : Function.Bijective (ofTQFT : TQFT n D → AtiyahTQFT n D) := by
  constructor
  · rintro @⟨F, b, _, _⟩ @⟨F', b', _, _⟩ h
    obtain rfl : F = F' := congrArg AtiyahTQFT.Z h
    unfold ofTQFT at h
    injection h with _ hΦ hΦ₀
    have hε : b.toLaxMonoidal.ε = b'.toLaxMonoidal.ε :=
      congrArg Iso.hom hΦ₀
    have hμ : ∀ M M', b.toLaxMonoidal.μ M M' = b'.toLaxMonoidal.μ M M' := fun M M' =>
      congrArg Iso.hom (congrFun (congrFun hΦ M) M')
    have hlax : b.toLaxMonoidal = b'.toLaxMonoidal :=
      Functor.LaxMonoidal.ext hε (funext fun M => funext fun M' => hμ M M')
    obtain rfl : b = b' := by
      cases b
      cases b'
      cases hlax
      rfl
    rfl
  · rintro ⟨Z, Φ, Φ₀, b, hΦ, hΦ₀⟩
    refine ⟨.ofBraided Z b, ?_⟩
    obtain rfl : (fun M M' => Functor.Monoidal.μIso Z M M') = Φ :=
      funext fun M => funext fun M' => hΦ M M'
    subst hΦ₀
    exact mk_eq_mk_of_hom _ _ (fun _ _ => rfl) rfl

/-! ### Examples -/

/-- The trivial theory: every manifold goes to the unit object and every class of cobordisms to
the identity; the isomorphisms `Φ` are the unit isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙` and `Φ₀` is the
identity. -/
noncomputable def trivialTheory (n : ℕ) (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] : AtiyahTQFT n D where
  Z := (Functor.const (ClosedOrientedManifold n)).obj (𝟙_ D)
  Φ _ _ := λ_ (𝟙_ D)
  Φ₀ := Iso.refl _
  isSymmetricMonoidal := ⟨Functor.constUnitBraided (ClosedOrientedManifold n), fun _ _ => rfl, rfl⟩

theorem trivialTheory_Z_obj (M : ClosedOrientedManifold n) :
    (trivialTheory n D).Z.obj M = 𝟙_ D :=
  rfl

theorem trivialTheory_Z_map {M N : ClosedOrientedManifold n} (f : M ⟶ N) :
    (trivialTheory n D).Z.map f = 𝟙 (𝟙_ D) :=
  rfl

/-- The trivial theory is the data of the trivial symmetric monoidal functor. -/
theorem trivialTheory_eq_ofTQFT : trivialTheory n D = ofTQFT (TQFTSanity.trivial n D) :=
  mk_eq_mk_of_hom _ _ (fun _ _ => rfl) rfl

section Colouring

variable (k : Type u) [CommRing k] (κ : Type) [Finite κ]

/-- The colouring theory with the finite set `κ` of colours, over `k`: a theory which is not
trivial, in every dimension. -/
noncomputable def colouringTheory (n : ℕ) : AtiyahTQFT n (ModuleCat.{u} k) :=
  ofTQFT (colouringTQFT k κ n)

/-- The colouring theory takes a manifold to the module of functions on the set of its
colourings, the locally constant maps to the set of colours. -/
theorem colouringTheory_Z_obj (M : ClosedOrientedManifold n) :
    ((colouringTheory k κ n).Z.obj M : Type u) = (LocallyConstant M.carrier κ → k) :=
  rfl

/-- The isomorphisms `Φ` of the colouring theory: the tensor `f ⊗ g` of a function on the
colourings of `M` and a function on the colourings of `M'` goes to the function
`c ↦ f (c|M) * g (c|M')` on the colourings of `M ⊔ M'`. -/
theorem colouringTheory_Φ_hom_tmul (M M' : ClosedOrientedManifold n)
    (f : LocallyConstant M.carrier κ → k) (g : LocallyConstant M'.carrier κ → k)
    (c : LocallyConstant (M.sum M').carrier κ) :
    ((colouringTheory k κ n).Φ M M').hom.hom (f ⊗ₜ[k] g) c =
      f (c.comap ⟨Sum.inl, continuous_inl⟩) * g (c.comap ⟨Sum.inr, continuous_inr⟩) :=
  rfl

/-- The isomorphism `Φ₀` of the colouring theory: a scalar goes to the constant function on
the colourings of the empty manifold. -/
theorem colouringTheory_Φ₀_hom_apply (r : k) (c : LocallyConstant (empty n).carrier κ) :
    ((colouringTheory k κ n).Φ₀.hom.hom r : LocallyConstant (empty n).carrier κ → k) c = r :=
  rfl

/-- The colouring theory takes the sphere of dimension `n + 1`, a cobordism from the empty
manifold to itself, to the multiplication by the number of colours. -/
theorem colouringTheory_Z_map_mk_sphere (f : LocallyConstant (empty n).carrier κ → k) :
    ((colouringTheory k κ n).Z.map (Hom.mk (sphere n) : empty n ⟶ empty n)).hom f =
      (Nat.card κ : k) • f :=
  TQFTSanity.colouringTQFT_map_mk_sphere k κ f

/-- The colouring theory with two colours over the rationals is not the trivial theory. -/
theorem colouringTheory_ne_trivialTheory :
    colouringTheory ℚ (Fin 2) n ≠ trivialTheory n (ModuleCat.{0} ℚ) := by
  intro h
  have h1 : ((colouringTheory ℚ (Fin 2) n).Z.map (Hom.mk (sphere n) : empty n ⟶ empty n)).hom
      (fun _ => 1) = ((Nat.card (Fin 2) : ℚ) • fun _ => (1 : ℚ)) :=
    colouringTheory_Z_map_mk_sphere ℚ (Fin 2) _
  have h2 : ∀ (A : AtiyahTQFT n (ModuleCat.{0} ℚ)), A = trivialTheory n (ModuleCat.{0} ℚ) →
      ∀ v : A.Z.obj (empty n), (A.Z.map (Hom.mk (sphere n) : empty n ⟶ empty n)).hom v = v := by
    rintro A rfl v
    rfl
  have h3 := congrFun ((h2 _ h _).symm.trans h1) (LocallyConstant.const _ 0)
  rw [Nat.card_fin] at h3
  norm_num at h3

end Colouring

/-! ### Values -/

/-- A theory takes the class of the cylinder over `M` to the identity of its value on `M`. -/
theorem Z_map_mk_cylinder (A : AtiyahTQFT n D) (M : ClosedOrientedManifold n) :
    A.Z.map (Hom.mk (cylinder M) : M ⟶ M) = 𝟙 (A.Z.obj M) :=
  A.Z.map_id M

/-- Equivalent cobordisms have the same value under a theory. -/
theorem Z_map_mk_eq_of_equiv (A : AtiyahTQFT n D) {M N : ClosedOrientedManifold n}
    {W W' : BordismB M N} (h : W.Equiv W') :
    A.Z.map (Hom.mk W : M ⟶ N) = A.Z.map (Hom.mk W' : M ⟶ N) :=
  congrArg A.Z.map (Hom.mk_eq_mk h)

/-- A theory takes a gluing of two cobordisms to the composite of their values. -/
theorem Z_map_mk_eq_of_isGluing (A : AtiyahTQFT n D) {M N P : ClosedOrientedManifold n}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    A.Z.map (Hom.mk X : M ⟶ P) = A.Z.map (Hom.mk W₁ : M ⟶ N) ≫ A.Z.map (Hom.mk W₂ : N ⟶ P) := by
  rw [← A.Z.map_comp]
  exact congrArg A.Z.map (Hom.mk_comp_mk_eq_of_isGluing h).symm

section OfDiffeo

open scoped Manifold ContDiff

/-- A theory takes the class `c_h` of an orientation-preserving diffeomorphism `h` to an
isomorphism. -/
theorem isIso_Z_map_ofDiffeo (A : AtiyahTQFT n D) {M N : ClosedOrientedManifold n}
    (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N.carrier) (hh : M.orientation.Preserves N.orientation h) :
    IsIso (A.Z.map (Hom.ofDiffeo h hh : M ⟶ N)) := by
  obtain ⟨T, rfl⟩ := bijective_ofTQFT.2 A
  exact TQFTSanity.isIso_map_ofDiffeo T h hh

end OfDiffeo

section VectorSpaces

variable {k : Type u}

/-- The value of a theory with values in vector spaces on the empty manifold has dimension
one. -/
theorem finrank_Z_obj_empty [Field k] (A : AtiyahTQFT n (ModuleCat.{u} k)) :
    Module.finrank k (A.Z.obj (empty n)) = 1 :=
  A.Φ₀.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

/-- The values of a theory with values in vector spaces have finite dimension. -/
theorem finite_Z_obj [Field k] (A : AtiyahTQFT n (ModuleCat.{u} k))
    (M : ClosedOrientedManifold n) : Module.Finite k (A.Z.obj M) := by
  obtain ⟨T, rfl⟩ := bijective_ofTQFT.2 A
  exact TQFTSanity.finite_obj T M

/-- The dimension of the value of a theory with values in vector spaces on a disjoint union is
the product of the dimensions of its values on the two pieces. -/
theorem finrank_Z_obj_sum [Field k] (A : AtiyahTQFT n (ModuleCat.{u} k))
    (M M' : ClosedOrientedManifold n) :
    Module.finrank k (A.Z.obj (M.sum M')) =
      Module.finrank k (A.Z.obj M) * Module.finrank k (A.Z.obj M') := by
  have := finite_Z_obj A M
  have := finite_Z_obj A M'
  exact (A.Φ M M').symm.toLinearEquiv.finrank_eq.trans (Module.finrank_tensorProduct ..)

/-- The value of a theory with values in vector spaces on a closed manifold of dimension
`n + 1`, a cobordism from the empty manifold to itself, is the multiplication by a scalar. -/
theorem existsUnique_Z_map_mk_closed [Field k] (A : AtiyahTQFT n (ModuleCat.{u} k))
    (X : BordismB (empty n) (empty n)) :
    ∃! c : k, ∀ v : A.Z.obj (empty n),
      (A.Z.map (Hom.mk X : empty n ⟶ empty n)).hom v = c • v := by
  obtain ⟨T, rfl⟩ := bijective_ofTQFT.2 A
  exact TQFTSanity.existsUnique_map_mk_closed T X

end VectorSpaces

/-! ### What is not a theory -/

/-- The constant functor at the unit object `ℚ` of the rational vector spaces, with the unit
isomorphisms `ℚ ⊗ ℚ ≅ ℚ` as `Φ` and with the multiplication by `-1` as `Φ₀`, is not the data of
a theory: the unit condition fails. -/
theorem not_exists_data_eq_const_neg (n : ℕ) :
    ¬ ∃ A : AtiyahTQFT n (ModuleCat.{0} ℚ),
      data A = ⟨(Functor.const (ClosedOrientedManifold n)).obj (𝟙_ (ModuleCat.{0} ℚ)),
        fun _ _ => λ_ (𝟙_ (ModuleCat.{0} ℚ)), ModuleCat.negUnitIso⟩ := by
  rintro ⟨A, hA⟩
  obtain ⟨Z', Φ', Φ₀', h'⟩ := A
  cases hA
  exact ModuleCat.negUnitIso_hom_ne_id (eq_id_of_whiskerLeft_comp_leftUnitor _
    (unit_condition ⟨_, _, _, h'⟩ (empty n)))

/-- A constant functor at an object which is not isomorphic to the unit object is not the
functor of a theory. -/
theorem Z_ne_const (A : AtiyahTQFT n D) (X : D) (hX : IsEmpty (X ≅ 𝟙_ D)) :
    A.Z ≠ (Functor.const (ClosedOrientedManifold n)).obj X := by
  intro h
  exact hX.false ((eqToIso (by rw [h]; rfl)).trans A.Φ₀.symm)

end BordismB.AtiyahTQFTSanity
