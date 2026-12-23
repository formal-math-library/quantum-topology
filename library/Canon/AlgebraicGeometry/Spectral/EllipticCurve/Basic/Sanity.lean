import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Basic
import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Sanity
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.ConstantGroup

/-!
# Tests for derived schemes and their underlying schemes
-/

namespace AlgebraicGeometry.Spectral.ClassicalShadow

open CategoryTheory Limits Opposite TopologicalSpace FurtherNotions FurtherTheory ComplementaryLemmas
  SpectralScheme

/-- The scheme underlying the spectrum of a ring spectrum `A` is `Spec π₀A`, and no other scheme. -/
theorem nonempty_iso_spec {A : CommutativeRingSpectrum}
    (S : ClassicalShadow ⟨.of PUnit, (Functor.const _).obj A⟩) :
    Nonempty (S.scheme ≅ Spec (FurtherNotions.homotopyRing.obj A)) := by
  obtain ⟨W, hW, ht, -⟩ := Opens.isBasis_iff_nbhd.1 S.isBasis (U := ⊤) (x := PUnit.unit) trivial
  obtain rfl : W = ⊤ := top_le_iff.1 fun _ _ => ht
  have : IsAffine (⊤ : S.scheme.Opens) := hW.2
  have : IsAffine S.scheme := .of_isIso S.scheme.topIso.inv
  exact ⟨S.scheme.isoSpec ≪≫ Scheme.Spec.mapIso (@asIso _ _ _ _ _ (S.isIso_app ⊤ hW)).op⟩

/-- The spectrum of the sphere has `Spec ℤ` as underlying scheme. -/
theorem nonempty_iso_spec_int :
    Nonempty ((spec sphereRing).shadow.scheme ≅ Spec (.of ℤ)) :=
  HomotopyRing.nonempty_sphere_ringEquiv_int.map fun e =>
    Scheme.Spec.mapIso e.toCommRingCatIso.symm.op

/-- On two separate points with the constant presheaf `S` there is no underlying scheme: it would
have the ring of functions `ℤ` and be the disjoint union of two copies of `Spec ℤ`. -/
theorem isEmpty_of_two_points :
    IsEmpty (ClassicalShadow ⟨.of Bool, (Functor.const _).obj sphereRing⟩) := by
  refine ⟨fun S => ?_⟩
  let P (b : Bool) : Opens (TopCat.of Bool) := ⟨{b}, isOpen_discrete (α := Bool) _⟩
  let U (b : Bool) : S.scheme.Opens := (Opens.map S.comparison.base).obj (P b)
  have key (b : Bool) : IsAffineFor S.comparison (P b) := by
    obtain ⟨W, h, ht, hW⟩ := Opens.isBasis_iff_nbhd.1 S.isBasis (U := P b) (x := b) rfl
    obtain rfl : W = P b := le_antisymm hW fun _ h => h ▸ ht
    exact h
  have hd : Disjoint (U true) (U false) := Opens.coe_disjoint.1
    (Set.disjoint_left.2 fun x h h' => Bool.noConfusion (Eq.trans (Eq.symm h) h'))
  have hs : U true ⊔ U false = ⊤ := top_le_iff.1 fun x _ => by
    rcases h : S.comparison.base x with _ | _
    · exact Or.inr h
    · exact Or.inl h
  have ht : IsAffineFor S.comparison ⊤ :=
    ⟨⟨true, trivial⟩, (congrArg IsAffineOpen hs).mp ((key true).2.sup_of_disjoint (key false).2 hd)⟩
  have hi (W : Opens (TopCat.of Bool)) (hW : IsAffineFor S.comparison W) :
      Function.Injective (S.comparison.c.app (op W)).hom := by
    have := S.isIso_app W hW
    exact (ConcreteCategory.bijective_of_isIso (S.comparison.c.app (op W))).1
  have hn (b : Bool) (x : FurtherNotions.homotopyRing.obj sphereRing) :
      (S.scheme.presheaf.map (homOfLE (le_top (a := U b))).op).hom
        ((S.comparison.c.app (op ⊤)).hom x) = (S.comparison.c.app (op (P b))).hom x := by
    have h := congrArg (fun f => f.hom x)
      (S.comparison.c.naturality (homOfLE (le_top (a := P b))).op)
    refine h.symm.trans (congrArg (S.comparison.c.app (op (P b))).hom ?_)
    exact congrArg (fun f => f.hom x) (FurtherNotions.homotopyRing.map_id sphereRing)
  obtain ⟨s, h, -⟩ := S.scheme.sheaf.existsUnique_gluing' U ⊤ (fun b => homOfLE le_top)
    (hs.ge.trans (sup_le (le_iSup U true) (le_iSup U false))) (fun b => if b then 1 else 0) (by
      intro i j
      by_cases hij : i = j
      · subst hij
        rfl
      · have : U i ⊓ U j = ⊥ := by
          rcases i with _ | _ <;> rcases j with _ | _
          · exact absurd rfl hij
          · exact hd.symm.eq_bot
          · exact hd.eq_bot
          · exact absurd rfl hij
        have : Subsingleton Γ(S.scheme, U i ⊓ U j) := by
          rw [this]
          infer_instance
        exact Subsingleton.elim (α := Γ(S.scheme, U i ⊓ U j)) _ _)
  have := S.isIso_app _ ht
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (S.comparison.c.app (op ⊤))).2 s
  have h0 : x = 0 := hi _ (key false) (((hn false x).symm.trans (h false)).trans (map_zero _).symm)
  have h1 : x = 1 := hi _ (key true) (((hn true x).symm.trans (h true)).trans (map_one _).symm)
  obtain ⟨e⟩ := HomotopyRing.nonempty_sphere_ringEquiv_int
  exact zero_ne_one ((map_zero e).symm.trans ((congrArg e (h0.symm.trans h1)).trans (map_one e)))

variable (A : CommutativeRingSpectrum)

/-- Example: every ring spectrum is the base of a commutative group scheme. -/
theorem exists_commGroups : ∃ X, commGroups X ∧ functions.obj (X.obj (lattice 0)) = op A :=
  ⟨_, commGroups_const A, rfl⟩

/-- Example: the trivial group is an abelian scheme. -/
theorem isAbelianScheme_const : IsAbelianScheme ((Functor.const _).obj (spec A)) :=
  SpectralScheme.isAbelianScheme_const A

/-- The dimension of the trivial group is zero. -/
theorem strictAbelianVarietiesOfDim_const :
    strictAbelianVarietiesOfDim 0 ((Functor.const _).obj (spec A)) :=
  ⟨isAbelianScheme_const A, inferInstance⟩

/-- The trivial group is not an elliptic curve. -/
theorem not_strictEllipticCurves_const [Nontrivial (FurtherNotions.homotopyRing.obj A)] :
    ¬ strictEllipticCurves ((Functor.const _).obj (spec A)) := fun h => by
  have : Nonempty ((overBase isTerminalLattice
      ((Functor.const _).obj (spec A))).obj (lattice 1)).left :=
    inferInstanceAs (Nonempty (Spec (FurtherNotions.homotopyRing.obj A)))
  exact not_smoothOfRelativeDimension_one _ h.2

/-- The trivial group as a functor on finite based sets is an abelian variety of dimension zero. -/
theorem abelianVarietiesOfDim_const : abelianVarietiesOfDim 0 ((Functor.const _).obj (spec A)) :=
  ⟨isFlatOverBase_const _ _, fun _ => ⟨{
    lift _ := (isTerminalOverBase isTerminalSkel A _).from _
    fac _ _ := (isTerminalOverBase isTerminalSkel A _).hom_ext _ _
    uniq _ _ _ := (isTerminalOverBase isTerminalSkel A _).hom_ext _ _ }⟩,
    inferInstance, inferInstance, geometricallyConnected_of_isIso _⟩

/-- It is not an elliptic curve. -/
theorem not_ellipticCurves_const [Nontrivial (FurtherNotions.homotopyRing.obj A)] :
    ¬ ellipticCurves ((Functor.const _).obj (spec A)) := fun h => by
  have : Nonempty ((overBase isTerminalSkel
      ((Functor.const _).obj (spec A))).obj (show FinBasedSet.Skel from (1 : ℕ))).left :=
    inferInstanceAs (Nonempty (Spec (FurtherNotions.homotopyRing.obj A)))
  exact not_smoothOfRelativeDimension_one _ h.2.2.2.1

end AlgebraicGeometry.Spectral.ClassicalShadow
