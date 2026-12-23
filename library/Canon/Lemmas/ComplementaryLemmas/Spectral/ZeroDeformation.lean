import Canon.Lemmas.ComplementaryLemmas.Spectral.FamilyPointsMap
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroPDivisible

/-!
# Deformations of the zero group

The functions on the torsion of the zero group over an `E∞`-ring `A` are `A` itself. So a map
`A → A'` takes the zero group over `A` to the one over `A'`. A class of taggings of the zero group
over an adic ring `A` by the zero group over `R₀` is a map `R₀ → π₀A/I`.

## Main results

* `ComplementaryLemmas.ZeroDeformation.isPDivisibleGroup_torsion`: the zero group over `A` is p-divisible.
* `ComplementaryLemmas.ZeroDeformation.isIso_familyPointsMap`: extension of scalars for the zero group.
* `ComplementaryLemmas.ZeroDeformation.carriesTaggings`: extension of scalars for its taggings.
-/

universe w u

open CategoryTheory EInfinityRingSpace Opposite TensorProduct

noncomputable section

namespace ComplementaryLemmas.ZeroDeformation

open Spectral (pi0Hom homotopyModule)

section Presheaves

variable {C : Type*} [Category* C] {J : Type*} [Category* J] {F F' : C ⥤ J ⥤ Type w}

/-- Presheaves of one-point sets are isomorphic. -/
def isoOfUnique (h : ∀ X j, Unique ((F.obj X).obj j)) (h' : ∀ X j, Unique ((F'.obj X).obj j)) :
    F ≅ F' :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun j => (@Equiv.ofUnique _ _ (h X j) (h' X j)).toIso)
      fun _ => by ext; exact (h' X _).instSubsingleton.elim _ _)
        fun _ => by ext; exact (h' _ _).instSubsingleton.elim _ _

/-- Maps to a presheaf of one-point sets are equal. -/
theorem eq_of_unique (h : ∀ X j, Unique ((F'.obj X).obj j)) (α β : F ⟶ F') : α = β := by
  ext X j x
  exact (h X j).instSubsingleton.elim _ _

/-- Maps between presheaves of one-point sets are isomorphisms. -/
theorem isIso_of_unique (h : ∀ X j, Unique ((F.obj X).obj j))
    (h' : ∀ X j, Unique ((F'.obj X).obj j)) (α : F ⟶ F') : IsIso α :=
  eq_of_unique h' α (isoOfUnique h h').hom ▸ inferInstance

end Presheaves

/-- There is one map from an algebra to a zero ring. -/
abbrev uniqueTo {S : Type u} [CommRing S] (B C : CommAlgCat.{u} S) [h : Subsingleton C] :
    Unique (B ⟶ C) where
  default := CommAlgCat.ofHom
    { toFun := fun _ => 0
      map_one' := h.elim _ _
      map_mul' := fun _ _ => h.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => h.elim _ _
      commutes' := fun _ => h.elim _ _ }
  uniq _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => h.elim _ _)

/-- The map from a commutative ring to a zero ring. -/
def ringToZero {R₀ : Type u} [CommRing R₀] (S : Type u) [CommRing S] [Subsingleton S] :
    R₀ →+* S where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

variable {P : Operad.EInfinityPair.{u}}

section Group

variable {A : EInfinityRingSpace P} (A₀ : A.Pi0Ring)

include A₀ in
/-- A ring space is flat over itself. -/
theorem isFlat_id : Hom.IsFlat (𝟙 A) :=
  ⟨{  R := A₀
      S := A₀
      φ := 𝟙 _
      φ_mk := fun _ => A₀.equiv.apply_symm_apply _
      flat := inferInstanceAs (Module.Flat A₀.ring A₀.ring)
      M := homotopyModule A₀
      N := homotopyModule A₀
      tensorMap := fun n =>
        (TensorProduct.rid A₀.ring (homotopyModule A₀ n).mod).toLinearMap.toAddMonoidHom
      tensorMap_tmul := fun n _ _ s h => (TensorProduct.rid_tmul _ _).trans
        (congrArg (fun c => (show A₀.ring from s) • (homotopyModule A₀ n).equiv.symm
          (GenLoop.homotopyClass c)) (GenLoop.ext _ _ fun t => (h t).symm))
      bijective := fun _ => (TensorProduct.rid A₀.ring _).bijective }⟩

/-- The ring `π₀A` is the ring of path components of the algebra `A` over itself. -/
def selfEquiv : A₀.ring ≃ₐ[A₀.ring] PathComponents A₀ (Under.mk (𝟙 A)) :=
  have h x : algebraMap A₀.ring (PathComponents A₀ (Under.mk (𝟙 A))) x = A₀.equiv x :=
    componentsMap_id _
  AlgEquiv.ofBijective (Algebra.ofId _ _)
    ⟨fun x y e => A₀.equiv.injective ((h x).symm.trans (Eq.trans e (h y))),
      fun z => ⟨A₀.equiv.symm z, (h _).trans (A₀.equiv.apply_symm_apply z)⟩⟩

/-- There is one map from the ring `π₀A` to a commutative algebra over it. -/
abbrev uniqueHom (B : CommAlgCat.{u} A₀.ring) :
    Unique ((pathComponentsFunctor A₀).obj (Under.mk (𝟙 A)) ⟶ B) where
  default := CommAlgCat.ofHom ((Algebra.ofId A₀.ring B).comp (selfEquiv A₀).symm.toAlgHom)
  uniq f := CommAlgCat.hom_ext (AlgHom.ext fun z => by
    obtain ⟨x, rfl⟩ := (selfEquiv A₀).surjective z
    exact (f.hom.commutes x).trans (AlgHom.commutes _ x).symm)

variable (p : ℕ) [Fact p.Prime]

variable (A) in
/-- The functions on the torsion of the zero group over `A` are the ring `A` itself. -/
def torsion : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under A :=
  (Functor.const _).obj (Under.mk (𝟙 A))

/-- The zero group over an ordinary ring has one point over every algebra. -/
abbrev uniqueZero (B : CommAlgCat.{u} A₀.ring) (M) :
    Unique (((torsionPresheaf (R₀ := A₀) p ((Functor.const _).obj
      (AddCommGrpCat.of PUnit.{u + 1}))).obj B).obj M) where
  default := (0 : M.unop.obj ⟶ AddCommGrpCat.of PUnit.{u + 1})
  uniq _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)

/-- The zero group over `A` is p-divisible. -/
theorem isPDivisibleGroup_torsion : IsPDivisibleGroup A₀ p (torsion A p) where
  isFlat _ := isFlat_id A₀
  exists_iso := ⟨⟨_, isClassicalPDivisibleGroup_zero A₀ p⟩,
    ⟨isoOfUnique (uniqueZero A₀ p) fun B _ => uniqueHom A₀ B⟩⟩

variable {p} {B : EInfinityRingSpace P} (B₀ : B.Pi0Ring) (f : A ⟶ B)

/-- A map `A → B` as a map of algebras of functions on the torsion of the zero group. -/
def torsionMap : torsion A p ⟶ torsion B p ⋙ Under.map f where
  app _ := Under.homMk f
  naturality _ _ _ := rfl

/-- The zero group over `B` is the extension of scalars of the one over `A`. -/
theorem isIso_familyPointsMap : IsIso (familyPointsMap f A₀ B₀ (torsionMap (p := p) f)) :=
  isIso_of_unique (fun X _ => uniqueHom B₀ X) (fun _ _ => uniqueHom A₀ _) _

end Group

variable {p : ℕ} [Fact p.Prime] {R₀ : Type u} [CommRing R₀] {A A' : AdicEInfinityRing P}
  {I : Ideal A.pi0.ring} (hI : IsIdealOfDefinition I) (μ : R₀ →+* A.pi0.ring ⧸ I)
  {I' : Ideal A'.pi0.ring} (hI' : IsIdealOfDefinition I') (μ' : R₀ →+* A'.pi0.ring ⧸ I')

variable (P p R₀) in
/-- The zero group over `R₀`. -/
abbrev zeroGroup : PDivisibleGroupCat (discretePi0 P R₀) p :=
  ⟨_, isClassicalPDivisibleGroup_zero (discretePi0 P R₀) p⟩

/-- The tagging of the zero group over `A` that a map `R₀ → π₀A/I` gives. -/
def tagging : AdicEInfinityRing.Tagging A (torsionPresheaf p (zeroGroup P p R₀).obj)
    ((familyPoints A.pi0 p).obj (op (torsion A.ring p))) where
  I := I
  isIdealOfDefinition := hI
  μ := μ
  α := isoOfUnique (fun _ => uniqueZero _ p _) fun _ _ => uniqueHom A.pi0 _

variable {hI μ hI' μ'}

/-- A map `A → A'` that is compatible with the maps from `R₀` modulo an ideal of definition carries
the taggings to each other. -/
theorem carriesTaggings (f : A.Hom A') {J : Ideal A'.pi0.ring} (hJ : IsIdealOfDefinition J)
    (h : I.map (pi0Hom f.1 A.pi0 A'.pi0) ≤ J) (h' : I' ≤ J)
    (hμ : ∀ r, Ideal.Quotient.factor h' (μ' r) =
      Ideal.quotientMap J (pi0Hom f.1 A.pi0 A'.pi0) (Ideal.map_le_iff_le_comap.1 h) (μ r)) :
    CarriesTaggings (pi0Hom f.1 A.pi0 A'.pi0)
      (familyPointsMap f.1 A.pi0 A'.pi0 (torsionMap (p := p) f.1)) (Quot.mk _ (tagging hI μ))
        (Quot.mk _ (tagging hI' μ')) :=
  ⟨tagging hI μ, tagging hI' μ', J, hJ, h, rfl, rfl, J, hJ, h', le_rfl,
    (Ideal.Quotient.factor h').comp μ', fun _ => rfl, fun r => by
      refine Eq.trans ?_ (hμ r).symm
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
        (Ideal.quotientMap J (pi0Hom f.1 A.pi0 A'.pi0) (Ideal.map_le_iff_le_comap.1 h) (μ r))
      exact (congrArg (Ideal.Quotient.factor le_rfl) ha.symm).trans ha,
    eq_of_unique (fun _ _ => uniqueHom A.pi0 _) _ _⟩

end ComplementaryLemmas.ZeroDeformation
