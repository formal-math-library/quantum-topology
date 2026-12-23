/-
Tests for character stacks: local systems on trivial torsors, their morphisms, the empty
space, and path-connected spaces.
-/
import Canon.CharacterStack.Basic
import Canon.CharacterStack.Torsor.Sanity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for character stacks

* a homomorphism `ρ` from a group `Γ` to the points `G(R)` gives a point of the quotient stack
  `[Hom(Γ, G) / G]` over `R`, on the trivial torsor (`HomQuotientPoint.ofRep`), and the
  translation by a point `a` of `G(R)` is a morphism from the point of `ρ₀` to that of `ρ₁`
  exactly when `a * ρ₁ γ * a⁻¹ = ρ₀ γ` for all `γ` (`HomQuotientPoint.isHom_translate_iff`);
* for any point of the quotient stack, the map from the torsor to the space of homomorphisms
  sends the translate `p g` of a point to the conjugate by `g` of its value at `p`
  (`HomQuotientPoint.map_act_rep`);
* a family of homomorphisms from the fundamental groups of the path components of `X` to
  `G(R)` gives an object of the character stack over `R` (`CharacterStack.ofRep`); the
  morphisms between two such objects over the identity of `R` are the families of points of
  `G(R)` that conjugate one family of homomorphisms into the other
  (`CharacterStack.conjHom`, `CharacterStack.existsUnique_conjHom`): the groupoid of the
  conjugation action of `G(R)` on the homomorphisms embeds fully faithfully;
* the character stack of the empty space is a point: its functor to the commutative
  `k`-algebras is an equivalence (`CharacterStack.isEquivalence_p_of_isEmpty`);
* for a path-connected space `X` and any base point `x`, the character stack is equivalent,
  over the commutative `k`-algebras, to the quotient stack `[Hom(π₁(X, x), G) / G]`
  (`CharacterStack.isEquivalence_toHomQuotientStack`), so it does not depend on the base point
  chosen in its definition;
* for any space `X` and any choice of a point `b c` in every path component `c`, the character
  stack is equivalent, over the commutative `k`-algebras, to the product over the path
  components of the quotient stacks `[Hom(π₁(X, b c), G) / G]`
  (`CharacterStack.isEquivalence_toProdHomQuotientStack`);
* the character stack of a simply connected space is the classifying stack `BG` of `G`-torsors
  (`CharacterStack.isEquivalence_toClassifyingStack`), for instance that of a point or of the
  plane;
* the character stack has objects on torsors without a section: for the group `μ₂` over the
  real numbers, the object with the torsor `Spec ℂ` on every path component
  (`CharacterStack.complexObj`) is not isomorphic to the object of any family of homomorphisms
  to `μ₂(ℝ)` (`CharacterStack.not_nonempty_iso_complexObj_ofRep`), and over the map `ℝ → ℂ` it
  maps to the object of the trivial homomorphisms (`CharacterStack.complexObjHom`).
-/

namespace CharacterStack

open AffineGroup

open scoped TensorProduct

open CategoryTheory

section Rep

universe u w

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {Γ : Type w} [Group Γ]

/-- The equivariant map of the point of `[Hom(Γ, G) / G]` given by a homomorphism
`ρ : Γ → G(R)`: on the trivial torsor `Spec R × G` it is `(t, g) ↦ g⁻¹ * ρ t * g`. -/
noncomputable def HomQuotientPoint.trivialRep (ρ : Γ →* Points k H R) :
    Γ →* Points k H (R ⊗[k] H) :=
  (MulAut.conj (Torsor.universalPoint k H R)⁻¹).toMonoidHom.comp
    ((Points.map (Torsor.trivialStr k H R)).comp ρ)

theorem HomQuotientPoint.trivialRep_apply (ρ : Γ →* Points k H R) (γ : Γ) :
    HomQuotientPoint.trivialRep ρ γ = (Torsor.universalPoint k H R)⁻¹ *
      Points.map (Torsor.trivialStr k H R) (ρ γ) * Torsor.universalPoint k H R := by
  simp [HomQuotientPoint.trivialRep]

/-- The point of the quotient stack `[Hom(Γ, G) / G]` over `R` given by a homomorphism
`ρ : Γ → G(R)`: the trivial torsor `Spec R × G` with the equivariant map
`(t, g) ↦ g⁻¹ * ρ t * g`. -/
noncomputable def HomQuotientPoint.ofRep (ρ : Γ →* Points k H R) : HomQuotientPoint k H Γ R :=
  ⟨⟨Torsor.trivial k H R, HomQuotientPoint.trivialRep ρ⟩, fun γ => by
    change Points.map (Torsor.trivialCoact k H R) (HomQuotientPoint.trivialRep ρ γ) =
      (Torsor.pointOuter R)⁻¹ * Points.map Algebra.TensorProduct.includeLeft
        (HomQuotientPoint.trivialRep ρ γ) * Torsor.pointOuter R
    rw [HomQuotientPoint.trivialRep_apply, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
      Torsor.map_trivialCoact_universalPoint, Torsor.map_includeLeft_universalPoint,
      Torsor.map_trivialCoact_map_trivialStr]
    group⟩

/-- The translation by a point `a` of the group is a morphism of `[Hom(Γ, G) / G]` from the
point of `ρ₀` to the point of `ρ₁` exactly when `a` conjugates `ρ₁` into `ρ₀`. -/
theorem HomQuotientPoint.isHom_translate_iff (ρ₀ ρ₁ : Γ →* Points k H R) (a : Points k H R) :
    HomQuotientPoint.IsHom (AlgHom.id k R) (HomQuotientPoint.ofRep ρ₀)
      (HomQuotientPoint.ofRep ρ₁) (Torsor.translate a) ↔ ∀ γ : Γ, a * ρ₁ γ * a⁻¹ = ρ₀ γ := by
  have key : ∀ γ : Γ, Points.map (Torsor.translate a) (HomQuotientPoint.trivialRep ρ₀ γ) =
      (Torsor.universalPoint k H R)⁻¹ * Points.map (Torsor.trivialStr k H R) (a⁻¹ * ρ₀ γ * a) *
        Torsor.universalPoint k H R := by
    intro γ
    rw [HomQuotientPoint.trivialRep_apply, map_mul, map_mul, map_inv,
      Torsor.map_translate_universalPoint, ← Points.map_comp, Torsor.translate_comp_trivialStr,
      map_mul, map_mul, map_inv]
    group
  constructor
  · rintro ⟨-, h⟩ γ
    have h1 : (Torsor.universalPoint k H R)⁻¹ *
        Points.map (Torsor.trivialStr k H R) (a⁻¹ * ρ₀ γ * a) * Torsor.universalPoint k H R =
          (Torsor.universalPoint k H R)⁻¹ * Points.map (Torsor.trivialStr k H R) (ρ₁ γ) *
            Torsor.universalPoint k H R :=
      (key γ).symm.trans ((h γ).trans (HomQuotientPoint.trivialRep_apply ρ₁ γ))
    have h2 := Torsor.map_trivialStr_injective _ _ (mul_left_cancel (mul_right_cancel h1))
    rw [← h2]
    group
  · intro h
    refine ⟨Torsor.isHom_translate a, fun γ => (key γ).trans ?_⟩
    rw [← h γ]
    refine Eq.trans ?_ (HomQuotientPoint.trivialRep_apply ρ₁ γ).symm
    congr 3
    group

/-- Equivariance on points: for a point of the quotient stack `[Hom(Γ, G) / G]`, the map from
the torsor to the space of homomorphisms sends the translate `p g` of a point `p` of the
torsor by a point `g` of the group to the conjugate `γ ↦ g⁻¹ * ρ_p γ * g` of its value `ρ_p`
at `p`. -/
theorem HomQuotientPoint.map_act_rep (x : HomQuotientPoint k H Γ R) {T : Type u} [CommRing T]
    [Algebra k T] (p : x.torsor.carrier →ₐ[k] T) (g : Points k H T) (γ : Γ) :
    Points.map (Torsor.act x.torsor p g) (x.rep γ) = g⁻¹ * Points.map p (x.rep γ) * g := by
  have h1 : Points.map (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _)
      (Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] x.torsor.carrier ⊗[k] H)) = g :=
    Points.ext fun h => by simp
  have h2 : Points.map (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _)
      (Points.map Algebra.TensorProduct.includeLeft (x.rep γ)) = Points.map p (x.rep γ) :=
    Points.ext fun h => by simp
  have h3 : Points.map x.torsor.coact (x.rep γ) =
      (Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] x.torsor.carrier ⊗[k] H))⁻¹ *
        Points.map Algebra.TensorProduct.includeLeft (x.rep γ) *
          Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] x.torsor.carrier ⊗[k] H) :=
    x.2 γ
  have h4 : Points.map (Torsor.act x.torsor p g) (x.rep γ) =
      Points.map (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _)
        (Points.map x.torsor.coact (x.rep γ)) :=
    rfl
  rw [h4, h3, map_mul, map_mul, map_inv, h1, h2]

/-- On the trivial torsor `Spec R × G`, translating the point `(t, 1)` by the universal point
of the group gives the universal point `(t, g)` of the torsor. -/
theorem act_unitSection_universalPoint :
    Torsor.act (Torsor.trivial k H R) ((Torsor.trivialStr k H R).comp Torsor.unitSection)
      (Torsor.universalPoint k H R) = AlgHom.id k (R ⊗[k] H) := by
  have h : (Algebra.TensorProduct.lift ((Torsor.trivialStr k H R).comp Torsor.unitSection)
      (Torsor.universalPoint k H R).hom fun _ _ => Commute.all _ _) =
      Algebra.TensorProduct.map (Torsor.unitSection (k := k) (H := H) (R := R))
        (AlgHom.id k H) := by
    refine Algebra.TensorProduct.ext' fun b x => ?_
    simp [Torsor.universalPoint, Torsor.trivialStr_apply]
  change (Algebra.TensorProduct.lift ((Torsor.trivialStr k H R).comp Torsor.unitSection)
    (Torsor.universalPoint k H R).hom fun _ _ => Commute.all _ _).comp
      (Torsor.trivialCoact k H R) = _
  rw [h, Torsor.unitSection_tensor_comp_trivialCoact]

/-- The points of `[Hom(Γ, G) / G]` on the trivial torsor are the homomorphisms `Γ → G(R)`:
a homomorphism `ρ'` from `Γ` to the points of `G` with values in the functions on
`Spec R × G` is equivariant for the conjugation action exactly when it is the map
`(t, g) ↦ g⁻¹ * ρ t * g` of a homomorphism `ρ : Γ → G(R)`, and then of one only, its value
`ρ` on the points `(t, 1)`. -/
theorem isConjEquivariant_trivial_iff (ρ' : Γ →* Points k H (R ⊗[k] H)) :
    IsConjEquivariant (Torsor.trivial k H R) ρ' ↔
      ∃! ρ : Γ →* Points k H R, ρ' = HomQuotientPoint.trivialRep ρ := by
  have hu : ∀ ρ : Γ →* Points k H R, ∀ γ,
      Points.map Torsor.unitSection (HomQuotientPoint.trivialRep ρ γ) = ρ γ := by
    intro ρ γ
    rw [HomQuotientPoint.trivialRep_apply, map_mul, map_mul, map_inv,
      Torsor.map_unitSection_universalPoint, ← Points.map_comp,
      Torsor.unitSection_comp_trivialStr, Points.map_id, inv_one, one_mul, mul_one]
  constructor
  · intro h
    refine ⟨(Points.map Torsor.unitSection).comp ρ', ?_, ?_⟩
    · refine MonoidHom.ext fun γ => ?_
      have h1 : Points.map (Torsor.act (Torsor.trivial k H R)
          ((Torsor.trivialStr k H R).comp Torsor.unitSection) (Torsor.universalPoint k H R))
          (ρ' γ) = (Torsor.universalPoint k H R)⁻¹ *
            Points.map ((Torsor.trivialStr k H R).comp Torsor.unitSection) (ρ' γ) *
              Torsor.universalPoint k H R :=
        HomQuotientPoint.map_act_rep (⟨⟨Torsor.trivial k H R, ρ'⟩, h⟩ : HomQuotientPoint k H Γ R)
          ((Torsor.trivialStr k H R).comp Torsor.unitSection) (Torsor.universalPoint k H R) γ
      have h2 : Points.map (Torsor.act (Torsor.trivial k H R)
          ((Torsor.trivialStr k H R).comp Torsor.unitSection) (Torsor.universalPoint k H R))
          (ρ' γ) = ρ' γ :=
        Points.ext fun y => AlgHom.congr_fun act_unitSection_universalPoint ((ρ' γ).hom y)
      rw [HomQuotientPoint.trivialRep_apply, MonoidHom.comp_apply, ← Points.map_comp]
      exact h2.symm.trans h1
    · intro ρ hρ
      refine MonoidHom.ext fun γ => ?_
      rw [MonoidHom.comp_apply, hρ, hu]
  · rintro ⟨ρ, rfl, -⟩
    exact (HomQuotientPoint.ofRep ρ).2

end Rep

section Congr

universe u w

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {Γ Γ' : Type w} [Group Γ] [Group Γ']

/-- An isomorphism of groups `Γ ≃* Γ'` carries the points of `[Hom(Γ, G) / G]` to the points
of `[Hom(Γ', G) / G]`: the torsor is kept, and the equivariant map is composed with the
isomorphism. -/
noncomputable def HomQuotientPoint.congr (e : Γ ≃* Γ') (y : HomQuotientPoint k H Γ R) :
    HomQuotientPoint k H Γ' R :=
  ⟨⟨y.torsor, y.rep.comp e.symm.toMonoidHom⟩, fun γ' => y.2 (e.symm γ')⟩

theorem HomQuotientPoint.congr_symm_congr (e : Γ ≃* Γ') (y : HomQuotientPoint k H Γ' R) :
    (y.congr e.symm).congr e = y := by
  apply Subtype.ext
  change (⟨y.torsor, (y.rep.comp e.symm.symm.toMonoidHom).comp e.symm.toMonoidHom⟩ :
    (P : Torsor k H R) × (Γ' →* Points k H P.carrier)) = ⟨y.torsor, y.rep⟩
  congr 1
  ext γ : 1
  simp

/-- Transport along an isomorphism of groups does not change the maps of points. -/
theorem HomQuotientPoint.isHom_congr_iff (e : Γ ≃* Γ') (f : R →ₐ[k] S)
    (x : HomQuotientPoint k H Γ R) (y : HomQuotientPoint k H Γ S)
    (φ : x.torsor.carrier →ₐ[k] y.torsor.carrier) :
    HomQuotientPoint.IsHom f (x.congr e) (y.congr e) φ ↔ HomQuotientPoint.IsHom f x y φ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun γ => ?_⟩
    have h3 := h2 (e γ)
    change Points.map φ (x.rep (e.symm (e γ))) = y.rep (e.symm (e γ)) at h3
    rwa [e.symm_apply_apply] at h3
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun γ' => h2 (e.symm γ')⟩

end Congr

end CharacterStack

namespace CharacterStack

open CategoryTheory

section Objects

universe u w

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (R : CommAlgCat.{u} k) {X : Type w} [TopologicalSpace X]

/-- The object of the character stack of `X` over `R` given by a family of homomorphisms from
the fundamental groups of the path components of `X` to the points `G(R)`: the local system on
trivial torsors with these monodromies. -/
noncomputable def ofRep
    (ρ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →* AffineGroup.Points k H R) :
    (CharacterStack k H X).obj :=
  ⟨R, fun c => HomQuotientPoint.ofRep (ρ c)⟩

/-- The object of a family of homomorphisms to `G(R)` lies over `R`. -/
theorem p_obj_ofRep
    (ρ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →* AffineGroup.Points k H R) :
    (CharacterStack k H X).p.obj (ofRep R ρ) = R :=
  rfl

/-- A family `a` of points of `G(R)` that conjugates the family of homomorphisms `ρ₁` into
`ρ₀` gives a morphism of the character stack from the object of `ρ₀` to the object of `ρ₁`,
over the identity of `R`. -/
noncomputable def conjHom
    {ρ₀ ρ₁ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →* AffineGroup.Points k H R}
    (a : ZerothHomotopy X → AffineGroup.Points k H R)
    (h : ∀ c γ, a c * ρ₁ c γ * (a c)⁻¹ = ρ₀ c γ) : ofRep R ρ₀ ⟶ ofRep R ρ₁ :=
  ⟨(𝟙 R, fun c => AffineGroup.Torsor.translate (a c)), fun c =>
    (HomQuotientPoint.isHom_translate_iff (ρ₀ c) (ρ₁ c) (a c)).2 (h c)⟩

theorem p_map_conjHom
    {ρ₀ ρ₁ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →* AffineGroup.Points k H R}
    (a : ZerothHomotopy X → AffineGroup.Points k H R)
    (h : ∀ c γ, a c * ρ₁ c γ * (a c)⁻¹ = ρ₀ c γ) :
    (CharacterStack k H X).p.map (conjHom R a h) = 𝟙 R :=
  rfl

/-- The groupoid of the conjugation action of `G(R)` on the families of homomorphisms embeds
fully faithfully into the character stack: every morphism between the objects of two
families `ρ₀` and `ρ₁`, over the identity of `R`, comes from a unique family of points of
`G(R)`, which conjugates `ρ₁` into `ρ₀`. -/
theorem existsUnique_conjHom
    {ρ₀ ρ₁ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →* AffineGroup.Points k H R}
    (φ : ofRep R ρ₀ ⟶ ofRep R ρ₁) (hφ : (CharacterStack k H X).p.map φ = 𝟙 R) :
    ∃! a : ZerothHomotopy X → AffineGroup.Points k H R,
      ∃ h : ∀ c γ, a c * ρ₁ c γ * (a c)⁻¹ = ρ₀ c γ, φ = conjHom R a h := by
  obtain ⟨⟨b, m⟩, hm⟩ := φ
  change b = 𝟙 R at hφ
  subst hφ
  have h1 : ∀ c, ∃! a : AffineGroup.Points k H R, m c = AffineGroup.Torsor.translate a :=
    fun c => AffineGroup.Torsor.existsUnique_eq_translate (m c) (hm c).1
  choose a ha ha' using h1
  have hm' : m = fun c => AffineGroup.Torsor.translate (a c) := funext ha
  subst hm'
  refine ⟨a, ⟨fun c => (HomQuotientPoint.isHom_translate_iff (ρ₀ c) (ρ₁ c) (a c)).1
    (hm c), rfl⟩, ?_⟩
  rintro a' ⟨_, h2⟩
  funext c
  have h3 := congrArg (fun ψ : ofRep R ρ₀ ⟶ ofRep R ρ₁ => ψ.1.2 c) h2
  exact (AffineGroup.Torsor.translate_injective h3).symm

end Objects

section Empty

universe u w

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (X : Type w) [TopologicalSpace X] [IsEmpty X]

theorem isEmpty_zerothHomotopy : IsEmpty (ZerothHomotopy X) :=
  ⟨fun c => ZerothHomotopy.rec (motive := fun _ => False) (fun x => isEmptyElim x) c⟩

/-- The character stack of the empty space is a point: over every algebra there is an
object. -/
theorem essSurj_p_of_isEmpty : (CharacterStack k H X).p.EssSurj :=
  haveI := isEmpty_zerothHomotopy X
  ⟨fun R => ⟨(⟨R, fun c => isEmptyElim c⟩ : CharacterStack.Obj k H X), ⟨Iso.refl _⟩⟩⟩

/-- The character stack of the empty space is a point: the morphisms between two objects
are the maps of the algebras below them. -/
theorem faithful_p_of_isEmpty : (CharacterStack k H X).p.Faithful :=
  haveI := isEmpty_zerothHomotopy X
  ⟨fun {x y} (_ _ : CharacterStack.Hom x y) h =>
    Subtype.ext (Prod.ext h (funext fun c => isEmptyElim c))⟩

theorem full_p_of_isEmpty : (CharacterStack k H X).p.Full :=
  haveI := isEmpty_zerothHomotopy X
  ⟨fun {x y} f => ⟨(⟨(f, fun c => isEmptyElim c), fun c => isEmptyElim c⟩ :
    CharacterStack.Hom x y), rfl⟩⟩

/-- The character stack of the empty space is a point: its functor to commutative
`k`-algebras, the points of `Spec k`, is an equivalence of categories. -/
theorem isEquivalence_p_of_isEmpty : (CharacterStack k H X).p.IsEquivalence :=
  ⟨faithful_p_of_isEmpty k H X, full_p_of_isEmpty k H X, essSurj_p_of_isEmpty k H X⟩

end Empty

section PathConnected

universe u w

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The category of points of the quotient stack `[Hom(Γ, G) / G]`: an object is an algebra
with a point of the quotient stack with values in it, a morphism is a map of algebras and
over it a map of points. -/
@[instance_reducible]
noncomputable def homQuotientCategory (Γ : Type w) [Group Γ] :
    Category.{u} ((R : CommAlgCat.{u} k) × HomQuotientPoint k H Γ R) where
  Hom x y := { p : (x.1 ⟶ y.1) × (x.2.torsor.carrier →ₐ[k] y.2.torsor.carrier) //
    HomQuotientPoint.IsHom p.1.hom x.2 y.2 p.2 }
  id x := ⟨(𝟙 x.1, AlgHom.id k _), HomQuotientPoint.IsHom.id _⟩
  comp φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, ψ.1.2.comp φ.1.2), φ.2.comp ψ.2⟩

/-- The quotient stack `[Hom(Γ, G) / G]` of the space of homomorphisms from a group `Γ` to
`G` by conjugation, as a category over the commutative `k`-algebras. -/
noncomputable def homQuotientStack (Γ : Type w) [Group Γ] :
    BasedCategory.{u, max (u + 1) w} (CommAlgCat.{u} k) :=
  letI := homQuotientCategory k H Γ
  { obj := (R : CommAlgCat.{u} k) × HomQuotientPoint k H Γ R
    p :=
      { obj := fun x => x.1
        map := fun {x y} (φ : { p : (x.1 ⟶ y.1) ×
            (x.2.torsor.carrier →ₐ[k] y.2.torsor.carrier) //
          HomQuotientPoint.IsHom p.1.hom x.2 y.2 p.2 }) => φ.1.1
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl } }

variable {X : Type w} [TopologicalSpace X] [PathConnectedSpace X] (x : X)

/-- For a path-connected space `X` with a base point `x`, the functor from the character stack
of `X` to the quotient stack `[Hom(π₁(X, x), G) / G]`: the fundamental group at the base point
chosen in the definition is identified with the one at `x` along a path. -/
noncomputable def toHomQuotientStack :
    (CharacterStack k H X).obj ⥤ (homQuotientStack k H (FundamentalGroup X x)).obj where
  obj o := ⟨o.1, (o.2 (ZerothHomotopy.mk x)).congr
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x)⟩
  map {o o'} (φ : CharacterStack.Hom o o') :=
    ⟨(φ.1.1, φ.1.2 (ZerothHomotopy.mk x)),
      (HomQuotientPoint.isHom_congr_iff _ _ _ _ _).2 (φ.2 (ZerothHomotopy.mk x))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor to the quotient stack is a functor over the commutative `k`-algebras. -/
theorem toHomQuotientStack_comp_p :
    toHomQuotientStack k H x ⋙ (homQuotientStack k H (FundamentalGroup X x)).p =
      (CharacterStack k H X).p :=
  rfl

theorem faithful_toHomQuotientStack : (toHomQuotientStack k H x).Faithful :=
  ⟨fun {o o'} (φ ψ : CharacterStack.Hom o o') h => by
    have h1 : φ.1.1 = ψ.1.1 := congrArg (fun χ => χ.1.1) h
    have h2 : φ.1.2 (ZerothHomotopy.mk x) = ψ.1.2 (ZerothHomotopy.mk x) :=
      congrArg (fun χ => χ.1.2) h
    refine Subtype.ext (Prod.ext h1 (funext fun c => ?_))
    obtain rfl := Subsingleton.elim (ZerothHomotopy.mk x) c
    exact h2⟩

theorem full_toHomQuotientStack : (toHomQuotientStack k H x).Full :=
  ⟨fun {o o'} ψ => by
    obtain ⟨⟨f, φ₀⟩, h⟩ := ψ
    have h' := (HomQuotientPoint.isHom_congr_iff _ _ _ _ _).1 h
    have key : ∀ c : ZerothHomotopy X, ∃ φ : (o.2 c).torsor.carrier →ₐ[k] (o'.2 c).torsor.carrier,
        HomQuotientPoint.IsHom f.hom (o.2 c) (o'.2 c) φ ∧
          (∀ e : ZerothHomotopy.mk x = c, φ = e ▸ φ₀) := by
      intro c
      obtain rfl := Subsingleton.elim (ZerothHomotopy.mk x) c
      exact ⟨φ₀, h', fun _ => rfl⟩
    choose φ hφ hφ' using key
    refine ⟨(⟨(f, φ), hφ⟩ : CharacterStack.Hom o o'), ?_⟩
    exact Subtype.ext (Prod.ext rfl (hφ' _ rfl))⟩

theorem essSurj_toHomQuotientStack : (toHomQuotientStack k H x).EssSurj :=
  ⟨fun y => by
    refine ⟨(⟨y.1, fun c => y.2.congr
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected c.out x).symm⟩ :
        CharacterStack.Obj k H X), ⟨eqToIso ?_⟩⟩
    exact Sigma.ext rfl (heq_of_eq (HomQuotientPoint.congr_symm_congr _ _))⟩

/-- For a path-connected space `X` and any base point `x`, the character stack of `X` is the
quotient stack `[Hom(π₁(X, x), G) / G]`: the functor between them is an equivalence of
categories over the commutative `k`-algebras.  In particular the character stack does not
depend on the base point chosen in its definition. -/
theorem isEquivalence_toHomQuotientStack : (toHomQuotientStack k H x).IsEquivalence :=
  ⟨faithful_toHomQuotientStack k H x, full_toHomQuotientStack k H x,
    essSurj_toHomQuotientStack k H x⟩

end PathConnected

section BasePoints

universe u w

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The category of points of the product of the quotient stacks `[Hom(Γ i, G) / G]` over a
family of groups `Γ`: an object is an algebra with a point of every quotient stack with values
in it, a morphism is a map of algebras and over it a family of maps of points. -/
@[instance_reducible]
noncomputable def prodHomQuotientCategory {ι : Type w} (Γ : ι → Type w) [∀ i, Group (Γ i)] :
    Category.{max u w} ((R : CommAlgCat.{u} k) × ∀ i, HomQuotientPoint k H (Γ i) R) where
  Hom x y := { p : (x.1 ⟶ y.1) × ∀ i, (x.2 i).torsor.carrier →ₐ[k] (y.2 i).torsor.carrier //
    ∀ i, HomQuotientPoint.IsHom p.1.hom (x.2 i) (y.2 i) (p.2 i) }
  id x := ⟨(𝟙 x.1, fun _ => AlgHom.id k _), fun _ => HomQuotientPoint.IsHom.id _⟩
  comp φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, fun i => (ψ.1.2 i).comp (φ.1.2 i)),
    fun i => (φ.2 i).comp (ψ.2 i)⟩

/-- The product of the quotient stacks `[Hom(Γ i, G) / G]` over a family of groups `Γ`, as a
category over the commutative `k`-algebras. -/
noncomputable def prodHomQuotientStack {ι : Type w} (Γ : ι → Type w) [∀ i, Group (Γ i)] :
    BasedCategory.{max u w, max (u + 1) w} (CommAlgCat.{u} k) :=
  letI := prodHomQuotientCategory k H Γ
  { obj := (R : CommAlgCat.{u} k) × ∀ i, HomQuotientPoint k H (Γ i) R
    p :=
      { obj := fun x => x.1
        map := fun {x y} (φ : { p : (x.1 ⟶ y.1) ×
            ∀ i, (x.2 i).torsor.carrier →ₐ[k] (y.2 i).torsor.carrier //
          ∀ i, HomQuotientPoint.IsHom p.1.hom (x.2 i) (y.2 i) (p.2 i) }) => φ.1.1
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl } }

variable {X : Type w} [TopologicalSpace X] (b : ZerothHomotopy X → X)
  (hb : ∀ c, ZerothHomotopy.mk (b c) = c)

/-- For a point `b c` chosen in every path component `c` of `X`, the fundamental group at the
base point of `c` used in the definition of the character stack is identified with the one at
`b c` along a path. -/
noncomputable def basePointMulEquiv (c : ZerothHomotopy X) :
    FundamentalGroup X c.out ≃* FundamentalGroup X (b c) :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath
    (Joined.somePath (Quotient.exact ((Quotient.out_eq c).trans (hb c).symm)))

/-- For a point `b c` chosen in every path component `c` of `X`, the functor from the character
stack of `X` to the product over the path components of the quotient stacks
`[Hom(π₁(X, b c), G) / G]`. -/
noncomputable def toProdHomQuotientStack :
    (CharacterStack k H X).obj ⥤
      (prodHomQuotientStack k H fun c : ZerothHomotopy X => FundamentalGroup X (b c)).obj where
  obj o := ⟨o.1, fun c => (o.2 c).congr (basePointMulEquiv b hb c)⟩
  map {o o'} (φ : CharacterStack.Hom o o') :=
    ⟨(φ.1.1, φ.1.2), fun c => (HomQuotientPoint.isHom_congr_iff _ _ _ _ _).2 (φ.2 c)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor to the product of the quotient stacks is a functor over the commutative
`k`-algebras. -/
theorem toProdHomQuotientStack_comp_p :
    toProdHomQuotientStack k H b hb ⋙
        (prodHomQuotientStack k H fun c : ZerothHomotopy X => FundamentalGroup X (b c)).p =
      (CharacterStack k H X).p :=
  rfl

theorem faithful_toProdHomQuotientStack : (toProdHomQuotientStack k H b hb).Faithful :=
  ⟨fun {o o'} (φ ψ : CharacterStack.Hom o o') h => by
    have h1 : φ.1.1 = ψ.1.1 := congrArg (fun χ => χ.1.1) h
    have h2 : φ.1.2 = ψ.1.2 := congrArg (fun χ => χ.1.2) h
    exact Subtype.ext (Prod.ext h1 h2)⟩

theorem full_toProdHomQuotientStack : (toProdHomQuotientStack k H b hb).Full :=
  ⟨fun {o o'} ψ => by
    obtain ⟨⟨f, φ⟩, h⟩ := ψ
    exact ⟨(⟨(f, φ), fun c => (HomQuotientPoint.isHom_congr_iff _ _ _ _ _).1 (h c)⟩ :
      CharacterStack.Hom o o'), rfl⟩⟩

theorem essSurj_toProdHomQuotientStack : (toProdHomQuotientStack k H b hb).EssSurj :=
  ⟨fun y => by
    refine ⟨(⟨y.1, fun c => (y.2 c).congr (basePointMulEquiv b hb c).symm⟩ :
        CharacterStack.Obj k H X), ⟨eqToIso ?_⟩⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun c => HomQuotientPoint.congr_symm_congr _ _))⟩

/-- The character stack does not depend on the base points: for every choice of a point
`b c` in every path component `c` of `X`, the character stack of `X` is the product over the
path components of the quotient stacks `[Hom(π₁(X, b c), G) / G]`, by an equivalence of
categories over the commutative `k`-algebras. -/
theorem isEquivalence_toProdHomQuotientStack :
    (toProdHomQuotientStack k H b hb).IsEquivalence :=
  ⟨faithful_toProdHomQuotientStack k H b hb, full_toProdHomQuotientStack k H b hb,
    essSurj_toProdHomQuotientStack k H b hb⟩

end BasePoints

section SimplyConnected

universe u w

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The category of `G`-torsors over the spectra of commutative `k`-algebras: an object is an
algebra with a torsor over it, a morphism is a map of algebras and over it a map of
torsors. -/
@[instance_reducible]
noncomputable def torsorCategory :
    Category.{u} ((R : CommAlgCat.{u} k) × AffineGroup.Torsor k H R) where
  Hom x y := { p : (x.1 ⟶ y.1) × (x.2.carrier →ₐ[k] y.2.carrier) //
    AffineGroup.Torsor.IsHom p.1.hom x.2 y.2 p.2 }
  id x := ⟨(𝟙 x.1, AlgHom.id k _), AffineGroup.Torsor.IsHom.id _⟩
  comp φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, ψ.1.2.comp φ.1.2), φ.2.comp ψ.2⟩

/-- The classifying stack `BG` of the group `G = Spec H`, as a category over the commutative
`k`-algebras: its points with values in `R` are the `G`-torsors over `Spec R`. -/
noncomputable def classifyingStack : BasedCategory.{u, u + 1} (CommAlgCat.{u} k) :=
  letI := torsorCategory k H
  { obj := (R : CommAlgCat.{u} k) × AffineGroup.Torsor k H R
    p :=
      { obj := fun x => x.1
        map := fun {x y} (φ : { p : (x.1 ⟶ y.1) × (x.2.carrier →ₐ[k] y.2.carrier) //
          AffineGroup.Torsor.IsHom p.1.hom x.2 y.2 p.2 }) => φ.1.1
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl } }

variable {X : Type w} [TopologicalSpace X] (x : X)

/-- For a point `x` of `X`, the functor from the character stack of `X` to the classifying
stack that keeps the torsor on the path component of `x`. -/
noncomputable def toClassifyingStack :
    (CharacterStack k H X).obj ⥤ (classifyingStack k H).obj where
  obj o := ⟨o.1, (o.2 (ZerothHomotopy.mk x)).torsor⟩
  map {o o'} (φ : CharacterStack.Hom o o') :=
    ⟨(φ.1.1, φ.1.2 (ZerothHomotopy.mk x)), (φ.2 (ZerothHomotopy.mk x)).1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor to the classifying stack is a functor over the commutative `k`-algebras. -/
theorem toClassifyingStack_comp_p :
    toClassifyingStack k H x ⋙ (classifyingStack k H).p = (CharacterStack k H X).p :=
  rfl

/-- Every torsor is the torsor of an object of the character stack: the one with this torsor
and the trivial homomorphism on every path component. -/
theorem essSurj_toClassifyingStack : (toClassifyingStack k H x).EssSurj :=
  ⟨fun y => ⟨(⟨y.1, fun _ => ⟨⟨y.2, 1⟩, fun γ => by
    rw [MonoidHom.one_apply, map_one, map_one, mul_one, inv_mul_cancel]⟩⟩ :
      CharacterStack.Obj k H X), ⟨Iso.refl _⟩⟩⟩

variable [SimplyConnectedSpace X]

theorem faithful_toClassifyingStack : (toClassifyingStack k H x).Faithful :=
  ⟨fun {o o'} (φ ψ : CharacterStack.Hom o o') h => by
    have h1 : φ.1.1 = ψ.1.1 := congrArg (fun χ => χ.1.1) h
    have h2 : φ.1.2 (ZerothHomotopy.mk x) = ψ.1.2 (ZerothHomotopy.mk x) :=
      congrArg (fun χ => χ.1.2) h
    refine Subtype.ext (Prod.ext h1 (funext fun c => ?_))
    obtain rfl := Subsingleton.elim (ZerothHomotopy.mk x) c
    exact h2⟩

theorem full_toClassifyingStack : (toClassifyingStack k H x).Full :=
  ⟨fun {o o'} ψ => by
    obtain ⟨⟨f, φ₀⟩, h⟩ := ψ
    have key : ∀ c : ZerothHomotopy X, ∃ φ : (o.2 c).torsor.carrier →ₐ[k] (o'.2 c).torsor.carrier,
        HomQuotientPoint.IsHom f.hom (o.2 c) (o'.2 c) φ ∧
          (∀ e : ZerothHomotopy.mk x = c, φ = e ▸ φ₀) := by
      intro c
      obtain rfl := Subsingleton.elim (ZerothHomotopy.mk x) c
      refine ⟨φ₀, ⟨h, fun γ => ?_⟩, fun _ => rfl⟩
      obtain rfl := Subsingleton.elim 1 γ
      rw [map_one, map_one, map_one]
    choose φ hφ hφ' using key
    refine ⟨(⟨(f, φ), hφ⟩ : CharacterStack.Hom o o'), ?_⟩
    exact Subtype.ext (Prod.ext rfl (hφ' _ rfl))⟩

/-- The character stack of a simply connected space, for instance of a point or of the plane,
is the classifying stack `BG`: the functor between them is an equivalence of categories over
the commutative `k`-algebras. -/
theorem isEquivalence_toClassifyingStack : (toClassifyingStack k H x).IsEquivalence :=
  ⟨faithful_toClassifyingStack k H x, full_toClassifyingStack k H x,
    essSurj_toClassifyingStack k H x⟩

/-- The character stack of a point is the classifying stack. -/
theorem isEquivalence_toClassifyingStack_unit :
    (toClassifyingStack k H (X := Unit) ()).IsEquivalence :=
  isEquivalence_toClassifyingStack k H ()

/-- The character stack of the plane is the classifying stack. -/
theorem isEquivalence_toClassifyingStack_plane :
    (toClassifyingStack k H (0 : EuclideanSpace ℝ (Fin 2))).IsEquivalence :=
  isEquivalence_toClassifyingStack k H 0

end SimplyConnected

section Complex

universe w

variable (X : Type w) [TopologicalSpace X]

/-- The point with values in `ℝ` of the quotient stack `[Hom(Γ, μ₂) / μ₂]` given by the torsor
`Spec ℂ` over the real point and the trivial homomorphism. -/
noncomputable def complexPoint (Γ : Type w) [Group Γ] :
    HomQuotientPoint ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) Γ ℝ :=
  ⟨⟨AffineGroup.Torsor.complexTorsor, 1⟩, fun γ => by
    rw [MonoidHom.one_apply, map_one, map_one, mul_one, inv_mul_cancel]⟩

/-- The object of the character stack of `X` for the group `μ₂`, over the real numbers, whose
torsor on every path component is `Spec ℂ` over the real point, with trivial monodromy. -/
noncomputable def complexObj :
    (CharacterStack ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) X).obj :=
  ⟨CommAlgCat.of ℝ ℝ, fun _ => complexPoint _⟩

/-- The character stack has objects that do not come from homomorphisms to the points of the
group: for a nonempty space `X`, no morphism goes from the object with torsor `Spec ℂ` to the
object of a family of homomorphisms to `μ₂(ℝ)`, and the two are not isomorphic. -/
theorem isEmpty_hom_complexObj_ofRep [Nonempty X]
    (ρ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →*
      AffineGroup.Points ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) ℝ) :
    IsEmpty (complexObj X ⟶ ofRep (CommAlgCat.of ℝ ℝ) ρ) :=
  ⟨fun φ => by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact AffineGroup.Torsor.isEmpty_algHom_complexTorsor.false
      ((Algebra.TensorProduct.lift (AlgHom.id ℝ ℝ)
        (Bialgebra.counitAlgHom ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))))
          fun _ _ => Commute.all _ _).comp (φ.1.2 (ZerothHomotopy.mk x)))⟩

theorem not_nonempty_iso_complexObj_ofRep [Nonempty X]
    (ρ : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out →*
      AffineGroup.Points ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) ℝ) :
    ¬ Nonempty (complexObj X ≅ ofRep (CommAlgCat.of ℝ ℝ) ρ) :=
  fun ⟨e⟩ => (isEmpty_hom_complexObj_ofRep X ρ).false e.hom

/-- Base change: over the map `ℝ → ℂ`, the object with torsor `Spec ℂ` maps to the object of
the trivial homomorphisms to `μ₂(ℂ)`, on trivial torsors.  On every path component the map is
the coaction of the torsor. -/
noncomputable def complexObjHom :
    complexObj X ⟶ ofRep (CommAlgCat.of ℝ ℂ) fun _ => 1 :=
  ⟨(CommAlgCat.ofHom (Algebra.ofId ℝ ℂ), fun _ => AffineGroup.Torsor.complexCoact), fun _ =>
    ⟨AffineGroup.Torsor.isHom_complexCoact, fun γ => by
      change AffineGroup.Points.map AffineGroup.Torsor.complexCoact 1 =
        HomQuotientPoint.trivialRep 1 γ
      rw [map_one, HomQuotientPoint.trivialRep_apply, MonoidHom.one_apply, map_one,
        mul_one, inv_mul_cancel]⟩⟩

theorem p_map_complexObjHom :
    (CharacterStack ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) X).p.map (complexObjHom X) =
      CommAlgCat.ofHom (Algebra.ofId ℝ ℂ) :=
  rfl

end Complex

end CharacterStack
