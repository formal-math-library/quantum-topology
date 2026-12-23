import Canon.LanglandsSatake.ConvolutionPairing
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.LanglandsSatake.Fibre.AssociatedEquation
import Canon.Lemmas.LanglandsSatake.TrivialGroupPairing
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.LanglandsStatement.TrivialGroupSystem
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Tests of convolution pairings

Convolution pairings pin the product: for two products with convolution pairings the members of
`A ⊗ B` at separated levels are isomorphic by exactly one map compatible with the pairings, and a
map into a member is known by its class.  For a connected reductive group these members are the
direct images of the twisted exterior products along the convolution map.  So the zero classes form
no convolution pairing on the Satake category of the trivial group.  Naturality and associativity
are conditions of their own: classes that are zero for one of two isomorphic objects alone are not
natural, and split epimorphisms for one bracketing and zero for the other are not associative; and
associativity fixes the associator up to the maps that the composite class of the second bracketing
kills.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake.ConvolutionPairingTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod smooth_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  (M M' : MonoidalCategory (ρ.SatakeCategory P))

/-- Preceding a family of classes by a composite is preceding it twice. -/
theorem gradedPre_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {A B D E : C}
    (f : A ⟶ B) (g : B ⟶ D) (x : ∀ n, Abelian.Ext D E n) :
    gradedPre (f ≫ g) x = gradedPre f (gradedPre g x) :=
  funext fun _ => (Abelian.Ext.mk₀_comp_mk₀_assoc f g _).symm

/-- Two products with convolution pairings agree: at separated levels the members of `A ⊗ B` are
isomorphic by exactly one map that carries one pairing to the other. -/
theorem existsUnique_member_hom
    (ψ : letI := M; ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)
    (ψ' : letI := M'; ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)
    (hψ : letI := M; IsConvolutionPairing ρ P ψ)
    (hψ' : letI := M'; IsConvolutionPairing ρ P ψ') (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c, a + n₀ ≤ b → b + n₀ ≤ c →
      ∀ (Z Z' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))),
        StableSystem.obj (letI := M; A ⊗ B).obj c = Z →
        StableSystem.obj (letI := M'; A ⊗ B).obj c = Z' →
        ρ.IsSatakeModule P c Z → VanishesOffLevel ρ P (c - a) c Z →
        ρ.IsSatakeModule P c Z' → VanishesOffLevel ρ P (c - a) c Z' →
        (∃! f : StableSystem.obj (letI := M; A ⊗ B).obj c ⟶
            StableSystem.obj (letI := M'; A ⊗ B).obj c,
          gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
            (ψ' A B a b c) = ψ A B a b c) ∧ Nonempty (Z ≅ Z') := by
  obtain ⟨n₁, h₁⟩ := hψ.2.1 A B
  obtain ⟨n₂, h₂⟩ := hψ'.2.1 A B
  refine ⟨max n₁ n₂, fun a b c hab hbc Z Z' hZ hZ' s₁ v₁ s₂ v₂ => ?_⟩
  subst hZ hZ'
  have u₁ := fun Y hY hv => h₁ a b c (by omega) (by omega) Y hY hv
  have u₂ := fun Y hY hv => h₂ a b c (by omega) (by omega) Y hY hv
  have m₁ := (u₁ _ s₁ v₁).mapsTo (Set.mem_univ (𝟙 _))
  have m₂ := (u₂ _ s₂ v₂).mapsTo (Set.mem_univ (𝟙 _))
  have key : ∀ {Y W : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
      (_ : W = Y) (x : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj Y)) (liftPair ρ P A B a b c) n),
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (𝟙 Y))) x = x :=
    fun _ x => by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact funext fun n => Abelian.Ext.mk₀_id_comp (x n)
  simp only [key rfl] at m₁ m₂
  obtain ⟨f, -, hf⟩ := (u₂ _ s₁ v₁).surjOn m₁
  obtain ⟨g, -, hg⟩ := (u₁ _ s₂ v₂).surjOn m₂
  refine ⟨⟨f, hf, fun f' hf' => (u₂ _ s₁ v₁).injOn (Set.mem_univ _) (Set.mem_univ _)
    (hf'.trans hf.symm)⟩, ⟨⟨f, g, ?_, ?_⟩⟩⟩
  · refine (u₁ _ s₁ v₁).injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    rw [Functor.map_comp, Functor.map_comp, gradedPre_comp]
    exact ((congrArg _ hg).trans hf).trans (key rfl _).symm
  · refine (u₂ _ s₂ v₂).injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    rw [Functor.map_comp, Functor.map_comp, gradedPre_comp]
    exact ((congrArg _ hf).trans hg).trans (key rfl _).symm

/-- A map from a module of the level into a member of a product is known by its class. -/
theorem hom_eq_of_class_eq [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (hψ : IsConvolutionPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c, a + n₀ ≤ b → b + n₀ ≤ c →
      ∀ Y, ρ.IsSatakeModule P c Y → VanishesOffLevel ρ P (c - a) c Y →
        ∀ f f' : Y ⟶ StableSystem.obj (A ⊗ B).obj c,
          gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
              (ψ A B a b c) =
            gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f'))
              (ψ A B a b c) → f = f' :=
  let ⟨n₀, h⟩ := hψ.2.1 A B
  ⟨n₀, fun a b c hab hbc Y hY hv _ _ e =>
    (h a b c hab hbc Y hY hv).injOn (Set.mem_univ _) (Set.mem_univ _) e⟩

/-- For a connected reductive group a product with a convolution pairing is `m_* (A ⊠~ B)`: at
separated levels its member, in degree zero, is the direct image along the convolution map of the
twisted exterior product of the members. -/
theorem exists_member_iso_convolution [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (hψ : IsConvolutionPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b →
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
      Nonempty ((DerivedCategory.singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ≅
        ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)) := by
  choose e hiso he using exists_maps_of_isUniversalFromZero hG ψ
  obtain ⟨n₁, h₁⟩ := hψ.2.1.exists_bijOn A B
  exact ⟨n₁ + satakeLevel ρ P A + satakeLevel ρ P B + satakeLevel ρ P (A ⊗ B), fun a b ha hb =>
    ⟨@asIso _ _ _ _ (e a b A B) (hiso a b A B
      ⟨by omega, by omega, by omega, by omega, fun Y hY =>
        h₁ 0 a b (by omega) (by omega) Y hY (vanishesOffLevel_self ρ P hY)⟩)⟩⟩

/-- The product of two maps is pinned by the classes: at separated levels its member is the only
map that carries the classes of the targets to those of the sources followed by the two maps. -/
theorem tensor_map_pinned [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (hψ : IsConvolutionPairing ρ P ψ) {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B')
    (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
    (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
    (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj)
    (hf : StableSystem.Hom.mk fs = f.hom) (hg : StableSystem.Hom.mk gs = g.hom)
    (hh : StableSystem.Hom.mk hs = (f ⊗ₘ g).hom) :
    ∃ n₀, ∀ a b c, a + n₀ ≤ b → b + n₀ ≤ c →
      ρ.IsSatakeModule P c (StableSystem.obj (A ⊗ B).obj c) →
        VanishesOffLevel ρ P (c - a) c (StableSystem.obj (A ⊗ B).obj c) →
          ∀ h : StableSystem.obj (A ⊗ B).obj c ⟶ StableSystem.obj (A' ⊗ B').obj c,
            gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map h))
                (ψ A' B' a b c) =
              gradedPost (ψ A B a b c)
                (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map
                    ((graphLift ρ b c).map (fs.1 c))).app _ ≫
                  ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
                    ((graphLift ρ a b).map (gs.1 b))) → h = hs.1 c :=
  let ⟨n₁, h₁⟩ := hψ.1 A A' B B' f g fs gs hs hf hg hh
  let ⟨n₂, h₂⟩ := hom_eq_of_class_eq ρ P hψ A' B'
  ⟨max n₁ n₂, fun a b c hab hbc hS hv h e =>
    h₂ a b c (by omega) (by omega) _ hS hv h (hs.1 c)
      (e.trans (h₁ a b c (by omega) (by omega)).symm)⟩

section Difference

variable {C D E : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Category* D] [Abelian D]
  [HasExt.{u} D] [Category* E] [Abelian E] [HasExt.{u} E]

/-- Composites of the zero family, moved, with any family are zero. -/
theorem gradedComp_map_zero (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {A B : C} {Z B' T : D} (p : Z ⟶ G.obj A) (q : G.obj B ⟶ B')
    (w : ∀ i, Abelian.Ext B' T i) :
    gradedComp (gradedPre p (gradedPost (gradedMap G fun n => (0 : Abelian.Ext A B n)) q)) w =
      fun _ => 0 :=
  funext fun n => by simp [gradedComp, gradedPre, gradedPost, gradedMap]

omit [HasExt.{u} C] in
/-- A family preceded by two composites to equal values vanishes along their difference. -/
theorem gradedPre_map_sub (G : C ⥤ D) [G.Additive] {A B : C} {Z T : D} (f f' : A ⟶ B)
    (g : G.obj B ⟶ Z) (w : ∀ i, Abelian.Ext Z T i)
    (h : gradedPre (G.map f ≫ g) w = gradedPre (G.map f' ≫ g) w) :
    gradedPre (G.map (f - f') ≫ g) w = fun _ => 0 := by
  funext n
  have := congrFun h n
  simp only [gradedPre, sub_eq_add_neg, Functor.map_add, Functor.map_neg, Preadditive.add_comp,
    Preadditive.neg_comp, Abelian.Ext.mk₀_add, Abelian.Ext.mk₀_neg, Abelian.Ext.add_comp,
    Abelian.Ext.neg_comp] at this ⊢
  rw [this, add_neg_cancel]

end Difference

omit [IsAlgClosed k] in
/-- Pairs associated along two maps are associated, with zero on the first bracketing, along their
difference. -/
theorem isAssociatedPairings_sub
    {ext : ∀ A B : Over (Spec (CommRingCat.of k)),
      SheafOfModules.{u} (differentialOperatorSheaf A) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf B) ⥤
          SheafOfModules.{u} (differentialOperatorSheaf (A ⨯ B))}
    [∀ A B (M : SheafOfModules.{u} (differentialOperatorSheaf A)), ((ext A B).obj M).Additive]
    [∀ A B (N : SheafOfModules.{u} (differentialOperatorSheaf B)), ((ext A B).flip.obj N).Additive]
    {pair : ∀ (A B : Over (Spec (CommRingCat.of k))) [Smooth A.hom] [Smooth B.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf A))
      (N : SheafOfModules.{u} (differentialOperatorSheaf B)),
      DModulePairing (prod.fst : A ⨯ B ⟶ A) prod.snd M N (((ext A B).obj M).obj N)}
    (hgen : ∀ (A B : Over (Spec (CommRingCat.of k))) [Smooth A.hom] [Smooth B.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf A))
      (N : SheafOfModules.{u} (differentialOperatorSheaf B)),
      IsGeneratedBy (((ext A B).obj M).obj N) (pairingSections (pair A B M N) Set.univ Set.univ))
    {P Q R U V W : Over (Spec (CommRingCat.of k))}
    [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom]
    [Smooth W.hom] [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom] [Smooth (U ⨯ R).hom]
    [Smooth (P ⨯ V).hom] [Smooth (P ⨯ (Q ⨯ R)).hom]
    {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
    {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
      prod.map μPQ (𝟙 R) ≫ μUR}
    {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
    {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
    {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
    {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
    {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
    {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
    {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
    {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i}
    {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
    {α α' : MW ⟶ MW'}
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α)
    (h' : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α') :
    IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ
      x (fun _ => (0 : Abelian.Ext ((modulePullback μUR).obj MW)
        (((ext U R).obj MU).obj MR) _)) x' y' (α - α') := by
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, θ, θ', γ, γ', γT, a, hθ, hθ', hγ, hγ', hT, ha,
    e⟩ := h
  have e' := h'.equation (hgen U R MU MR) (hgen P V MP MV) (hgen Q R MQ MR)
    (hgen P (Q ⨯ R) MP _) hθ hθ' hγ hγ' hT ha
  exact ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, θ, θ', γ, γ', γT, a, hθ, hθ', hγ, hγ', hT, ha,
    (gradedComp_map_zero _ γ θ _).trans (gradedPre_map_sub _ α α' γT _ (e.symm.trans e')).symm⟩

/-- The pairing fixes the associator: another map along which its classes are associated differs
from the associator by a map that the composite class of the second bracketing kills. -/
theorem associator_pinned [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (hψ : IsConvolutionPairing ρ P ψ) (A B C : ρ.SatakeCategory P)
    (αs : StableSystem.compatibleFamilies k ((A ⊗ B) ⊗ C).obj (A ⊗ (B ⊗ C)).obj)
    (hα : StableSystem.Hom.mk αs = (α_ A B C).hom.hom) :
    ∃ n₀, ∀ a b c e, a + n₀ ≤ b → b + n₀ ≤ c → c + n₀ ≤ e →
      ∀ f, IsAssociatedPairings externalProduct (fun U V => externalPairing U V)
          (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
          (graphComp_assoc ρ a b c e).symm (ψ A B b c e) (ψ (A ⊗ B) C a b e) (ψ B C a b c)
          (ψ A (B ⊗ C) a c e) f →
        IsAssociatedPairings externalProduct (fun U V => externalPairing U V)
          (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
          (graphComp_assoc ρ a b c e).symm (ψ A B b c e) (fun _ => 0) (ψ B C a b c)
          (ψ A (B ⊗ C) a c e) ((graphLift ρ a e).map (αs.1 e) - f) :=
  let ⟨n₀, h⟩ := hψ.2.2 A B C αs hα
  ⟨n₀, fun a b c e hab hbc hce _ hf =>
    isAssociatedPairings_sub (fun A B _ _ => isGeneratedBy_externalPairing A B)
      (h a b c e (by omega) (by omega) (by omega)) hf⟩

open TrivialGroup

attribute [local instance] TrivialGroup.isIso_pointAmbient_hom

/-- For the trivial group the functions at every level have every level. -/
theorem vanishesOffLevel_functions (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (N c : ℕ) :
    VanishesOffLevel (pointRealisation K) (TrivialGroup.borelTorus K) N c
      (StableSystem.obj (unitObject K).obj c) := by
  refine ⟨{0}, fun l _ _ i => i.elim0, fun V hV => ?_⟩
  have := RationalPoint.subsingleton ((pointRealisation K).latticeAmbient c K)
  obtain rfl : V = ⊥ := by
    by_contra hne
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty V).1 hne
    refine Set.disjoint_left.1 hV hx
      (Set.mem_iUnion₂.2 ⟨0, Finset.mem_singleton_self _, ?_⟩)
    rw [Subsingleton.elim x ((pointRealisation K).loopClosedPoint c 1)]
    exact subset_closure ⟨1, ⟨fun _ a => a.elim0, ⟨1, congrArg _
      (Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _)))⟩⟩, rfl⟩
  intro W hW
  obtain rfl := le_bot_iff.1 hW
  exact inferInstanceAs
    (Subsingleton Γ(((pointRealisation K).latticeAmbient c K).left, ⊥))

/-- For the products of the Satake category of the trivial group the zero classes are neither
universal nor a convolution pairing. -/
theorem not_isConvolutionPairing_zero :
    ¬ ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K),
      haveI := (pointRealisation K).hasFiniteBiproducts_satakeCategory (TrivialGroup.borelTorus K)
      letI := CartesianMonoidalCategory.ofHasFiniteProducts
        (C := (pointRealisation K).SatakeCategory (TrivialGroup.borelTorus K))
      IsUniversalPairing (pointRealisation K) (TrivialGroup.borelTorus K)
          (fun _ _ _ _ _ _ => 0) ∨
        IsConvolutionPairing (pointRealisation K) (TrivialGroup.borelTorus K)
          (fun _ _ _ _ _ _ => 0) := by
  rintro ⟨K, _, _, _, hψ⟩
  have := (pointRealisation K).hasFiniteBiproducts_satakeCategory (TrivialGroup.borelTorus K)
  let := CartesianMonoidalCategory.ofHasFiniteProducts
    (C := (pointRealisation K).SatakeCategory (TrivialGroup.borelTorus K))
  let U : (pointRealisation K).SatakeCategory (TrivialGroup.borelTorus K) := unitObject K
  obtain ⟨n₀, h⟩ := (hψ.elim id fun h => h.2.1) U (𝟙_ _)
  obtain ⟨l, hl⟩ := functionsSystem_mem K
  obtain ⟨f, hf⟩ := StableSystem.Hom.mk_surjective (ρ_ U).inv.hom
  obtain ⟨g, hg⟩ := StableSystem.Hom.mk_surjective (ρ_ U).hom.hom
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1
    (show StableSystem.Hom.mk (StableSystem.compFamily f g) = StableSystem.Hom.id K U.obj from
      (StableSystem.Hom.comp_mk f g).symm.trans ((congrArg₂ StableSystem.Hom.comp hf hg).trans
        (congrArg InducedCategory.Hom.hom (ρ_ U).inv_hom_id)))
  let c := n₀ + n₀ + l + m
  have hc : f.1 c = 0 := (h 0 n₀ c (by omega) (by omega) _ (hl c (by omega))
    (vanishesOffLevel_functions K _ c)).injOn (Set.mem_univ _) (Set.mem_univ _)
      (funext fun n => by simp [gradedPre])
  have hz : IsZero (StableSystem.obj U.obj c) :=
    (IsZero.iff_id_eq_zero _).2 ((hm c (by omega)).symm.trans
      ((congrArg (· ≫ g.1 c) hc).trans zero_comp))
  have : Nonempty ((pointRealisation K).latticeAmbient c K).left :=
    ⟨(pointRealisation K).loopClosedPoint c 1⟩
  have : Nonempty (⊤ : ((pointRealisation K).latticeAmbient c K).left.Opens) :=
    ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero (α := Γ(((pointRealisation K).latticeAmbient c K).left, ⊤))
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun t : structureModule ((pointRealisation K).latticeAmbient c K) ⟶
          structureModule ((pointRealisation K).latticeAmbient c K) =>
        t.val.app (Opposite.op ⊤)) (hz.eq_of_src (𝟙 _) 0))) _)

/-- A map with a section has members with a section from some level on. -/
theorem exists_member_isSplitEpi {A B : ρ.SatakeCategory P} (p : A ⟶ B) (s : B ⟶ A)
    (h : s ≫ p = 𝟙 B) :
    ∃ m, ∀ n, m ≤ n →
      ∃ f : StableSystem.obj A.obj n ⟶ StableSystem.obj B.obj n, IsSplitEpi f := by
  obtain ⟨f, hf⟩ := StableSystem.Hom.mk_surjective p.hom
  obtain ⟨g, hg⟩ := StableSystem.Hom.mk_surjective s.hom
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1
    (show StableSystem.Hom.mk (StableSystem.compFamily g f) = StableSystem.Hom.id k B.obj from
      (StableSystem.Hom.comp_mk g f).symm.trans ((congrArg₂ StableSystem.Hom.comp hg hf).trans
        (congrArg InducedCategory.Hom.hom h)))
  exact ⟨m, fun n hn => ⟨f.1 n, IsSplitEpi.mk' ⟨g.1 n, hm n hn⟩⟩⟩

open CartesianMonoidalCategory in
/-- On the Satake category of the trivial group some classes are not associative: split
epimorphisms at the even top levels, zero at the odd ones.  So they are no convolution pairing. -/
theorem exists_not_isAssociativePairing :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K],
      haveI := (pointRealisation K).hasFiniteBiproducts_satakeCategory (TrivialGroup.borelTorus K)
      letI := CartesianMonoidalCategory.ofHasFiniteProducts
        (C := (pointRealisation K).SatakeCategory (TrivialGroup.borelTorus K))
      ∃ ψ, ¬ IsAssociativePairing (pointRealisation K) (TrivialGroup.borelTorus K) ψ ∧
        ¬ IsConvolutionPairing (pointRealisation K) (TrivialGroup.borelTorus K) ψ := by
  intro K _ _ _
  let ρ := pointRealisation K
  let P := TrivialGroup.borelTorus K
  have := ρ.hasFiniteBiproducts_satakeCategory P
  let := CartesianMonoidalCategory.ofHasFiniteProducts (C := ρ.SatakeCategory P)
  classical
  let ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n :=
    fun A B a b c =>
      if Even c then
        if h : ∃ f : (modulePullback (graphComp ρ a b c)).obj
            ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c)) ⟶ liftPair ρ P A B a b c,
            IsSplitEpi f then gradedOf h.choose else fun _ => 0
      else fun _ => 0
  suffices hψ : ¬ IsAssociativePairing ρ P ψ from ⟨ψ, hψ, fun h => hψ h.2.2⟩
  intro h
  let U : ρ.SatakeCategory P := unitObject K
  obtain ⟨αs, hαs⟩ := StableSystem.Hom.mk_surjective (α_ U U U).hom.hom
  obtain ⟨n₀, hn₀⟩ := h U U U αs hαs
  obtain ⟨m₁, h₁⟩ := exists_member_isSplitEpi ρ P (fst U U) (lift (𝟙 U) (𝟙 U)) (lift_fst _ _)
  obtain ⟨m₂, h₂⟩ := exists_member_isSplitEpi ρ P (fst (U ⊗ U) U)
    (lift (𝟙 (U ⊗ U)) (fst U U)) (lift_fst _ _)
  let c := 2 * n₀ + 1
  let e := 2 * (c + n₀ + m₁ + m₂)
  have hc : ¬ Even c := Nat.not_even_iff_odd.2 ⟨n₀, rfl⟩
  have he : Even e := ⟨c + n₀ + m₁ + m₂, two_mul _⟩
  have hassoc := hn₀ 0 n₀ c e (by omega) (by omega) (by omega)
  obtain ⟨f₁, _⟩ := h₁ e (by omega)
  obtain ⟨f₂, _⟩ := h₂ e (by omega)
  obtain ⟨i₁⟩ := LanglandsSatake.TrivialGroup.nonempty_iso_lift_pair (k := K) (a := n₀) (b := c)
    (c := e) (by omega) (by omega) (StableSystem.obj U.obj e)
  obtain ⟨i₂⟩ := LanglandsSatake.TrivialGroup.nonempty_iso_lift_pair (k := K) (a := 0) (b := n₀)
    (c := e) (by omega) (by omega) (StableSystem.obj (U ⊗ U).obj e)
  have hx : ∃ f : (modulePullback (graphComp ρ n₀ c e)).obj
      ((graphLift ρ n₀ e).obj (StableSystem.obj (U ⊗ U).obj e)) ⟶ liftPair ρ P U U n₀ c e,
      IsSplitEpi f :=
    ⟨(modulePullback _).map ((graphLift ρ n₀ e).map f₁) ≫ i₁.hom, inferInstance⟩
  have hy : ∃ f : (modulePullback (graphComp ρ 0 n₀ e)).obj
      ((graphLift ρ 0 e).obj (StableSystem.obj ((U ⊗ U) ⊗ U).obj e)) ⟶
        liftPair ρ P (U ⊗ U) U 0 n₀ e,
      IsSplitEpi f :=
    ⟨(modulePullback _).map ((graphLift ρ 0 e).map f₂) ≫ i₂.hom, inferInstance⟩
  have ex : ψ U U n₀ c e = gradedOf hx.choose := by simp only [ψ, if_pos he, dif_pos hx]
  have ey : ψ (U ⊗ U) U 0 n₀ e = gradedOf hy.choose := by simp only [ψ, if_pos he, dif_pos hy]
  have ez : ψ U U 0 n₀ c = fun _ => 0 := by simp only [ψ, if_neg hc]
  rw [ex, ey, ez] at hassoc
  have := hx.choose_spec
  have := hy.choose_spec
  exact not_isAssociatedPairings_of_isSplitEpi hx.choose hy.choose
    (LanglandsSatake.TrivialGroup.not_isZero_triple (by omega) (by omega) (by omega)) _ _ hassoc

/-- The functions of all levels, counted from level one. -/
def unitObjectFromOne (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    (pointRealisation K).SatakeCategory (TrivialGroup.borelTorus K) :=
  ⟨⟨fun n => structureModule ((pointRealisation K).latticeAmbient n K), 1,
    fun n _ => functionsIso K n⟩, functionsSystem_mem K⟩

/-- On the Satake category of the trivial group some classes are not natural: zero for the functions
counted from level one, a split epimorphism for the same counted from zero. -/
theorem exists_not_isNaturalPairing :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K],
      haveI := (pointRealisation K).hasFiniteBiproducts_satakeCategory (TrivialGroup.borelTorus K)
      letI := CartesianMonoidalCategory.ofHasFiniteProducts
        (C := (pointRealisation K).SatakeCategory (TrivialGroup.borelTorus K))
      ∃ ψ, ¬ IsNaturalPairing (pointRealisation K) (TrivialGroup.borelTorus K) ψ ∧
        ¬ IsConvolutionPairing (pointRealisation K) (TrivialGroup.borelTorus K) ψ := by
  intro K _ _ _
  let ρ := pointRealisation K
  let P := TrivialGroup.borelTorus K
  have := ρ.hasFiniteBiproducts_satakeCategory P
  let := CartesianMonoidalCategory.ofHasFiniteProducts (C := ρ.SatakeCategory P)
  classical
  let U : ρ.SatakeCategory P := unitObject K
  let U' : ρ.SatakeCategory P := unitObjectFromOne K
  have hne : U ≠ U' := fun h =>
    Nat.zero_ne_one (congrArg (fun A : ρ.SatakeCategory P => StableSystem.start A.obj) h)
  let ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n :=
    fun A B a b c =>
      if A = U' then fun _ => 0
      else if h : ∃ f : (modulePullback (graphComp ρ a b c)).obj
          ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c)) ⟶ liftPair ρ P A B a b c,
          IsSplitEpi f then gradedOf h.choose else fun _ => 0
  suffices hψ : ¬ IsNaturalPairing ρ P ψ from ⟨ψ, hψ, fun h => hψ h.1⟩
  intro h
  let fs : StableSystem.compatibleFamilies K U.obj U'.obj :=
    ⟨fun n => 𝟙 (structureModule (ρ.latticeAmbient n K)), 0, fun n _ _ _ => by
      erw [CategoryTheory.Functor.map_id, Category.id_comp]⟩
  let f : U ⟶ U' := ObjectProperty.homMk (StableSystem.Hom.mk fs)
  let gs : StableSystem.compatibleFamilies K U.obj U.obj :=
    ⟨fun n => 𝟙 (StableSystem.obj U.obj n), 0, fun n _ _ _ => by simp⟩
  obtain ⟨hs, hhs⟩ := StableSystem.Hom.mk_surjective (f ⊗ₘ 𝟙 U).hom
  obtain ⟨n₀, hn₀⟩ := h U U' U U f (𝟙 U) fs gs hs rfl rfl hhs
  obtain ⟨m, hm⟩ := exists_member_isSplitEpi ρ P (CartesianMonoidalCategory.fst U U)
    (CartesianMonoidalCategory.lift (𝟙 U) (𝟙 U)) (CartesianMonoidalCategory.lift_fst _ _)
  let c := n₀ + n₀ + m
  obtain ⟨p, _⟩ := hm c (by omega)
  obtain ⟨i⟩ := LanglandsSatake.TrivialGroup.nonempty_iso_lift_pair (k := K) (a := 0) (b := n₀)
    (c := c) (by omega) (by omega) (StableSystem.obj U.obj c)
  have hx : ∃ f : (modulePullback (graphComp ρ 0 n₀ c)).obj
      ((graphLift ρ 0 c).obj (StableSystem.obj (U ⊗ U).obj c)) ⟶ liftPair ρ P U U 0 n₀ c,
      IsSplitEpi f :=
    ⟨(modulePullback _).map ((graphLift ρ 0 c).map p) ≫ i.hom, inferInstance⟩
  have ex : ψ U U 0 n₀ c = gradedOf hx.choose := by simp only [ψ, if_neg hne, dif_pos hx]
  have ez : ψ U' U 0 n₀ c = fun _ => 0 := by simp only [ψ, if_true]
  have e := hn₀ 0 n₀ c (by omega) (by omega)
  rw [ex, ez] at e
  have := hx.choose_spec
  have h0 := congrFun e 0
  simp only [gradedPre, gradedPost, gradedOf, Abelian.Ext.comp_zero,
    Abelian.Ext.mk₀_comp_mk₀] at h0
  have h1 := (Abelian.Ext.mk₀_bijective _ _).1 (h0.symm.trans (Abelian.Ext.mk₀_zero _ _).symm)
  have h2 : IsZero (liftPair ρ P U U 0 n₀ c) := by
    refine (IsZero.iff_id_eq_zero _).2 ((cancel_epi hx.choose).1 ?_)
    simp only [fs, gs, CategoryTheory.Functor.map_id] at h1
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.comp_id] at h1
    exact (Category.comp_id _).trans (h1.trans comp_zero.symm)
  exact LanglandsSatake.TrivialGroup.not_isZero_pair (by omega) (by omega) h2

end LanglandsSatake.ConvolutionPairingTests

end
