import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.LanglandsStatement.BunUnipotent.TrivialPoint
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase
import Canon.Lemmas.FurtherNotions.BorelBundle.InducedFamilies
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Faithful
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Separation
import Canon.Lemmas.FurtherNotions.TrivialBundleMap

/-!
# Tests of the stack of Borel bundles with fixed torus bundle

* For a connected reductive group every torus bundle `F` gives a point over every algebra, the
  extension of `F` to `B`, which goes to the extension to `G`. The automorphisms of the trivial
  bundles are the functions with values in the unipotent radical `N`.
* For `F = ρ(ω)` on a curve the character of `Bun_{N,F}` exists, and for `GL₂` the points over `k`
  are classified by `H¹(C, ω) = k` and have the automorphisms `H⁰(C, ω)`; the character takes each
  value on exactly one class of them.
* For a torus `Bun_{N,F}` is a point, whatever `F`, and for every group its map to the stack of
  `G`-bundles is faithful.
* For the multiplicative group the trivial bundles give a point over every algebra, and
  multiplication by a non-trivial point of the torus is no automorphism of it.
* Forgetting the induced group bundle gives the points of the fibre of `Bun_B → Bun_T` over test
  schemes, every morphism between these coming from exactly one morphism of points.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands
open scoped MonObj

namespace LanglandsStatement.BunUnipotentSanity

section Reductive

universe u

open HopfAlgebra FurtherNotions.BorelBundle LanglandsTheory.BunPicard AlgebraicGeometry.SchemeTorsor
open Scheme.Modules (tensorObj)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hG : IsReductive k H) (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{u} k)

include hG in
/-- For a connected reductive group the extension of `F` from `T` to `B` is a point over every
algebra, and it goes to the extension of `F` from `T` to `G`. -/
theorem exists_splitPoint (F : SchemeTorsor P.torusGroup C) :
    ∃ A : BunUnipotentPoint P C F,
      A.borel = ⟨R, inducedAlong P.torusInclusion (F.pullback (fst C _))⟩ ∧
      (bunUnipotentToBunGroup P C F).obj A =
        (⟨R, inducedAlong (P.torusInclusion ≫ P.borelInclusion) (F.pullback (fst C _))⟩ :
          BunPoint C P.ambientGroup) := by
  let E := F.pullback (fst C ((algSpec (CommRingCat.of k)).obj (op R)))
  obtain ⟨θ, ⟨-, h⟩, -⟩ := existsUnique_toTorus hG P (MapOver.ofPullback F (fst C _))
  obtain ⟨-, h'⟩ := toGroup_spec P E
  exact ⟨⟨⟨R, inducedAlong P.torusInclusion E⟩, θ, (inducesTorusTorsor_iff hG).2 h,
    inducedAlong (P.torusInclusion ≫ P.borelInclusion) E, toGroup P E, ⟨h'.1, h'.2⟩⟩, rfl, rfl⟩

/-- The trivial bundles over an algebra. -/
def trivialBundles : BunUnipotentPoint P C (SchemeTorsor.trivial P.torusGroup C) where
  borel := ⟨R, SchemeTorsor.trivial P.borelGroup _⟩
  toFixed := lift (fst _ P.borelGroup ≫ fst C _) (snd _ P.borelGroup ≫ torusProjection P hG)
  fixed := (inducesTorusTorsor_iff hG).2 ⟨lift_fst _ _, trivial_act_lift _ _⟩
  group := SchemeTorsor.trivial P.ambientGroup _
  toGroup := lift (fst _ P.borelGroup ≫ 𝟙 _) (snd _ P.borelGroup ≫ P.borelInclusion)
  inducesGroup := ⟨lift_fst _ _, trivial_act_lift _ _⟩

/-- The functions with values in the unipotent radical `N` act on the trivial bundles by left
multiplication, also on the group bundle. -/
theorem exists_automorphism (n : C ⊗ (algSpec (CommRingCat.of k)).obj (op R) ⟶ P.radicalGroup) :
    ∃ m : trivialBundles hG P C R ⟶ trivialBundles hG P C R,
      (bunUnipotentStack P C _).p.map m = 𝟙 R ∧
      m.borel.torsor.hom = (trivialLeftMul (n ≫ P.radicalInclusion)).hom ∧
      ((bunUnipotentToBunGroup P C _).map m).torsor.hom =
        (trivialLeftMul (n ≫ P.radicalInclusion ≫ P.borelInclusion)).hom := by
  let Y := C ⊗ (algSpec (CommRingCat.of k)).obj (op R)
  have h : C ◁ (algSpec (CommRingCat.of k)).map (𝟙 R).op = 𝟙 Y := by simp [Y]
  have h₁ : lift (fst Y P.borelGroup) ((fst Y _ ≫ n ≫ P.radicalInclusion) * snd Y _) ≫
      lift (fst Y P.borelGroup ≫ fst C _) (snd Y P.borelGroup ≫ torusProjection P hG) =
      lift (fst Y P.borelGroup ≫ fst C _) (snd Y P.borelGroup ≫ torusProjection P hG) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_comp, radicalInclusion_torusProjection, MonObj.comp_one]
  have h₂ : lift (fst Y P.borelGroup) ((fst Y _ ≫ n ≫ P.radicalInclusion) * snd Y _) ≫
      lift (fst Y P.borelGroup ≫ 𝟙 _) (snd Y P.borelGroup ≫ P.borelInclusion) =
      lift (fst Y P.borelGroup ≫ 𝟙 _) (snd Y P.borelGroup ≫ P.borelInclusion) ≫
        lift (fst Y P.ambientGroup)
          ((fst Y _ ≫ n ≫ P.radicalInclusion ≫ P.borelInclusion) * snd Y _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_comp, MonObj.comp_mul]
  exact ⟨{ borel := ⟨𝟙 R, leftMulOver (n ≫ P.radicalInclusion) h⟩
           group := ⟨𝟙 R, leftMulOver (n ≫ P.radicalInclusion ≫ P.borelInclusion) h⟩
           group_map := rfl
           hom_toFixed := h₁
           hom_toGroup := h₂ }, rfl, rfl, rfl⟩

/-- Every automorphism of the trivial bundles over the identity comes from exactly one function with
values in `N`. -/
theorem existsUnique_radical_function (m : trivialBundles hG P C R ⟶ trivialBundles hG P C R)
    (hm : (bunUnipotentStack P C _).p.map m = 𝟙 R) :
    ∃! n : C ⊗ (algSpec (CommRingCat.of k)).obj (op R) ⟶ P.radicalGroup,
      m.borel.torsor.hom = (trivialLeftMul (n ≫ P.radicalInclusion)).hom := by
  let Y := C ⊗ (algSpec (CommRingCat.of k)).obj (op R)
  let φ : Y ⊗ P.borelGroup ⟶ Y ⊗ P.borelGroup := m.borel.torsor.hom
  have hφ : φ ≫ fst Y P.borelGroup = fst Y P.borelGroup := by
    refine m.borel.torsor.isPullback.w.trans ?_
    rw [show m.borel.map = 𝟙 R from hm]
    change fst Y P.borelGroup ≫ C ◁ (algSpec (CommRingCat.of k)).map (𝟙 R).op = _
    simp [Y]
  have ha : lift (fst (Y ⊗ P.borelGroup) P.borelGroup ≫ fst _ _)
        ((fst _ _ ≫ snd _ _) * snd _ _) ≫ φ =
      lift (fst (Y ⊗ P.borelGroup) P.borelGroup ≫ φ) (snd _ _) ≫
        lift (fst (Y ⊗ P.borelGroup) P.borelGroup ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) :=
    m.borel.torsor.act_hom
  have hf : φ ≫ lift (fst Y P.borelGroup ≫ fst C _) (snd Y P.borelGroup ≫ torusProjection P hG) =
      lift (fst Y P.borelGroup ≫ fst C _) (snd Y P.borelGroup ≫ torusProjection P hG) :=
    m.hom_toFixed
  let b : Y ⟶ P.borelGroup := lift (𝟙 Y) 1 ≫ φ ≫ snd Y P.borelGroup
  have hb : φ = lift (fst Y P.borelGroup) ((fst Y _ ≫ b) * snd Y _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (hφ.trans (lift_fst _ _).symm) ?_
    have := lift (lift (fst Y P.borelGroup) 1) (snd Y P.borelGroup) ≫= ha =≫ snd _ _
    simpa [b, MonObj.comp_mul, comp_lift_assoc, MonObj.comp_one] using this
  have hb₁ : b ≫ torusProjection P hG = 1 := by
    have := lift (𝟙 Y) (1 : Y ⟶ P.borelGroup) ≫= hf =≫ snd _ _
    simpa [b, MonObj.one_comp] using this
  obtain ⟨hinj, r, hr⟩ := exists_retraction hG P
  rw [torusProjection_eq hG hr] at hb₁
  obtain ⟨n, hn, hu⟩ := BorelTorus.existsUnique_radical_point hinj hr b hb₁
  refine ⟨n, ?_, fun n' hn' => hu n' ?_⟩
  · change φ = lift (fst Y P.borelGroup) ((fst Y _ ≫ n ≫ P.radicalInclusion) * snd Y _)
    rw [hn, hb]
  · have hn' : φ = lift (fst Y P.borelGroup) ((fst Y _ ≫ n' ≫ P.radicalInclusion) * snd Y _) := hn'
    simp [b, hn', MonObj.comp_mul]

include hG in
variable {C} in
/-- For a square root `θ` of the canonical bundle of a curve, the source's case `F = ρ(ω)` exists
and `Bun_{N,ρ(ω)}` has its character to the affine line. -/
theorem exists_character [IsSmoothProjectiveCurve C.hom] (Q : Pinning k H X) {θ : C.left.Modules}
    (hθ : θ.IsLocallyFreeOfRank 1) (e : tensorObj θ θ ≅ Scheme.canonicalBundle C.hom) :
    ∃ F : SchemeTorsor Q.torusGroup C, IsRhoTorsor Q.toBorelTorus θ F ∧
      ∃ χ : (bunUnipotentStack Q.toBorelTorus C F).toBasedCategory ⥤ᵇ
        (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory,
        IsExtensionCharacter Q F χ := by
  obtain ⟨F, hF⟩ := exists_isRhoTorsor Q.toBorelTorus hθ
  exact ⟨F, hF, exists_isExtensionCharacter hG Q θ ⟨e⟩ F hF⟩

/-- For `GL₂` and `F = ρ(ω)` on a curve the points over `k` are classified by `H¹(C, ω) = k`, and
each has the automorphisms `H⁰(C, ω)`. -/
theorem exists_glTwo_points {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] {θ : C.left.Modules}
    (hθ : Nonempty (tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    {F : SchemeTorsor (GLTwoBorelTorus.glTwo k).torusGroup C}
    (hF : IsRhoTorsor (GLTwoBorelTorus.glTwo k) θ F) :
    ∃ E : k → BunUnipotentPoint (GLTwoBorelTorus.glTwo k) C F,
      (∀ s, (bunUnipotentStack _ C F).p.obj (E s) = CommAlgCat.of k k) ∧
      (∀ A : BunUnipotentPoint (GLTwoBorelTorus.glTwo k) C F,
        (bunUnipotentStack _ C F).p.obj A = CommAlgCat.of k k → ∃! s, Nonempty (A ≅ E s)) ∧
      ∀ s, ∃ a : Γ(Scheme.canonicalBundle C.hom, ⊤) → (E s ⟶ E s), Function.Bijective a ∧
        ∀ x y, a (x + y) = a x ≫ a y :=
  FurtherNotions.BunUnipotent.exists_points hθ hF

open GLTwoBorelTorus in
/-- For `GL₂` a character of `Bun_{N,F}` takes each value on exactly one class of points
over `k`. -/
theorem exists_iso_iff_character_eq {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
    {F : SchemeTorsor (rootPinning k).toBorelTorus.torusGroup C}
    {χ : (bunUnipotentStack (rootPinning k).toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsExtensionCharacter (rootPinning k) F χ) (s : k) :
    ∃ A, (bunUnipotentStack (rootPinning k).toBorelTorus C F).p.obj A = CommAlgCat.of k k ∧
      ∀ A', (bunUnipotentStack (rootPinning k).toBorelTorus C F).p.obj A' = CommAlgCat.of k k →
        (Nonempty (A ≅ A') ↔ lineValue χ A' = algebraMap k A'.borel.algebra s) :=
  FurtherNotions.BunUnipotent.exists_iso_iff_lineValue hχ.isRootCharacter s

end Reductive

section General

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} (C : Over (Spec (CommRingCat.of k)))
  (F : SchemeTorsor P.torusGroup C)

/-- If the group is its maximal torus, so that `N` is trivial, then `Bun_{N,F}` is a point for every
`F`: there is one bundle over each algebra, with one morphism over each map of algebras. -/
theorem isEquivalence_of_torus (hT : Function.Injective P.torus) :
    (bunUnipotentStack P C F).p.IsEquivalence :=
  isEquivalence_bunUnipotentStack hT

/-- The map to the stack of bundles of the group is faithful, as `B → G` is injective. -/
theorem hom_eq_of_toBunGroup_map_eq {A A' : BunUnipotentPoint P C F} (m n : A ⟶ A')
    (h : (bunUnipotentToBunGroup P C F).map m = (bunUnipotentToBunGroup P C F).map n) :
    m = n :=
  FurtherNotions.BunUnipotent.hom_ext_group h

end General

open MultiplicativeGroup

variable (k : Type) [Field k] [IsAlgClosed k] (C : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{0} k)

/-- The trivial point over an algebra. -/
def trivialPoint : BunUnipotentPoint (borelTorus k) C
    (SchemeTorsor.trivial (borelTorus k).torusGroup C) :=
  ⟨⟨R, SchemeTorsor.trivial (borelTorus k).borelGroup _⟩, trivialToTrivial k (fst C _),
    inducesTorusTorsor k _, SchemeTorsor.trivial (borelTorus k).ambientGroup _,
    trivialToGroup k (𝟙 _), inducesGroupTorsor k _⟩

/-- The trivial point lies over its algebra and goes to the trivial bundle. -/
theorem trivialPoint_toBunGroup :
    (bunUnipotentStack (borelTorus k) C (SchemeTorsor.trivial (borelTorus k).torusGroup C)).p.obj
        (trivialPoint k C R) = R ∧
      (bunUnipotentToBunGroup (borelTorus k) C
          (SchemeTorsor.trivial (borelTorus k).torusGroup C)).obj (trivialPoint k C R) =
        (⟨R, SchemeTorsor.trivial (borelTorus k).ambientGroup _⟩ :
          BunPoint C (borelTorus k).ambientGroup) :=
  ⟨rfl, rfl⟩

/-- Multiplication by the point `2` of the torus is no automorphism of the trivial point over
`k`. -/
theorem not_isAutomorphism_two [CharZero k] :
    ∀ m : trivialPoint k ((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k)))
        (CommAlgCat.of k k) ⟶ trivialPoint k _ _,
      m.borel.torsor.hom ≠ (SchemeTorsor.trivialLeftMul
        (fst _ _ ≫ two k ≫ (borelTorus k).torusInclusion)).hom := by
  intro m hm
  have h := m.hom_toFixed
  rw [hm, SchemeTorsor.trivialLeftMul_hom] at h
  have h1 : lift (fst _ (borelTorus k).borelGroup)
        ((fst _ (borelTorus k).borelGroup ≫ fst _ _ ≫ two k ≫ (borelTorus k).torusInclusion) *
          snd _ (borelTorus k).borelGroup) ≫
      lift (fst (((Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k))) ⊗
          (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) (borelTorus k).borelGroup ≫
        fst _ _) (snd _ _ ≫ borelToTorus k) =
      lift (fst _ (borelTorus k).borelGroup ≫ fst _ _) (snd _ _ ≫ borelToTorus k) := h
  have : IsMonHom (borelToTorus k) := isMonHom_borelInclusion k
  have h2 := lift (𝟙 _) (1 : _ ⟶ (borelTorus k).borelGroup) ≫= h1 =≫ snd _ _
  simp [MonObj.comp_mul, MonObj.mul_comp, MonObj.one_comp, torusInclusion_borelToTorus] at h2
  let s : (Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k)) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) := Over.homMk (𝟙 _)
  have h3 := lift (𝟙 _) s ≫= h2
  simp [MonObj.comp_one] at h3
  exact two_ne_one k h3

variable {k}

/-- Forgetting the induced group bundle gives a point of the fibre of `Bun_B → Bun_T`. -/
def toBunFixedTorus {H X : Type} [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
    {F : SchemeTorsor P.torusGroup C} (A : BunUnipotentPoint P C F) : P.BunFixedTorus C F :=
  ⟨⟨_, A.borel.torsor⟩, A.toFixed, A.fixed⟩

/-- The test scheme of that point is the spectrum of the algebra of the point. -/
theorem toBase_toBunFixedTorus {H X : Type} [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
    {F : SchemeTorsor P.torusGroup C} (A : BunUnipotentPoint P C F) :
    HopfAlgebra.BorelTorus.BunFixedTorus.toBase.obj (toBunFixedTorus C A) =
      (algSpec (CommRingCat.of k)).obj (op ((bunUnipotentStack P C F).p.obj A)) :=
  rfl

/-- A morphism of points gives a morphism of the fibre of `Bun_B → Bun_T` in the other direction,
over the spectrum of its map of algebras, with the same map of Borel bundles. -/
theorem exists_hom_toBunFixedTorus {H X : Type} [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
    {F : SchemeTorsor P.torusGroup C} {A A' : BunUnipotentPoint P C F} (m : A ⟶ A') :
    ∃ g : toBunFixedTorus C A' ⟶ toBunFixedTorus C A,
      HopfAlgebra.BorelTorus.BunFixedTorus.toBase.map g =
          (algSpec (CommRingCat.of k)).map ((bunUnipotentStack P C F).p.map m).op ∧
        g.bundle.map.hom = m.borel.torsor.hom :=
  ⟨⟨⟨_, m.borel.torsor⟩, m.hom_toFixed⟩, rfl, rfl⟩

/-- A morphism in the fibre of `Bun_B → Bun_T` between two points comes from exactly one morphism
of points, so over affine test schemes the two presentations of `Bun_{N,F}` have the same
morphisms. -/
theorem existsUnique_hom_of_toBunFixedTorus {H X : Type} [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
    {F : SchemeTorsor P.torusGroup C} {A A' : BunUnipotentPoint P C F}
    (g : toBunFixedTorus C A' ⟶ toBunFixedTorus C A) :
    ∃! m : A ⟶ A', (algSpec (CommRingCat.of k)).map ((bunUnipotentStack P C F).p.map m).op =
        HopfAlgebra.BorelTorus.BunFixedTorus.toBase.map g ∧
      m.borel.torsor.hom = g.bundle.map.hom := by
  obtain ⟨⟨φ, ψ⟩, hfix⟩ := g
  obtain ⟨f, hf⟩ : ∃ f : A.borel.algebra ⟶ A'.borel.algebra,
      (algSpec (CommRingCat.of k)).map f.op = φ :=
    ⟨(algSpec.fullyFaithful.preimage φ).unop, algSpec.fullyFaithful.map_preimage φ⟩
  subst hf
  let q := C ◁ (algSpec (CommRingCat.of k)).map f.op
  let ψ₀ : SchemeTorsor.MapOver q A'.borel.torsor A.borel.torsor := ψ
  have hA := A.inducesGroup.comp_proj
  have hA' := A'.inducesGroup.comp_proj
  rw [Category.comp_id] at hA hA'
  have hh : A'.borel.torsor.act ≫ ψ₀.hom ≫ A.toGroup =
      lift (fst _ _ ≫ ψ₀.hom ≫ A.toGroup) (snd _ _ ≫ P.borelInclusion) ≫ A.group.act := by
    rw [reassoc_of% ψ₀.act_hom]
    refine (lift (fst _ _ ≫ ψ₀.hom) (snd _ _) ≫= A.inducesGroup.equivariant).trans ?_
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  obtain ⟨θ, ⟨hθ₁, hθ₂, hθ₃⟩, huniq⟩ := SchemeTorsor.existsUnique_induced_desc
    (F := A.group) P.borelInclusion A'.toGroup hA' A'.inducesGroup.equivariant (q := q)
    (ψ₀.hom ≫ A.toGroup) (by rw [Category.assoc, hA, ψ₀.isPullback.w]) hh
  refine ⟨⟨⟨f, ψ₀⟩, ⟨f, ⟨θ, SchemeTorsor.isPullback_of_equivariant θ hθ₂ hθ₃, hθ₃⟩⟩, rfl, hfix,
    hθ₁.symm⟩, ⟨rfl, rfl⟩, fun m hm => ?_⟩
  have hmf : m.borel.map = f := Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective hm.1)
  refine BunUnipotentPoint.Hom.ext (BunPoint.Hom.ext hmf hm.2)
    (BunPoint.Hom.ext (m.group_map.trans hmf) (huniq _ ⟨?_, ?_, m.group.torsor.act_hom⟩))
  · exact m.hom_toGroup.symm.trans (congrArg (· ≫ A.toGroup) hm.2)
  · refine m.group.torsor.isPullback.w.trans ?_
    rw [m.group_map, hmf]

/-- A morphism of points is determined by its map of Borel bundles: the map of induced group
bundles follows. -/
theorem hom_eq_of_borel_eq {H X : Type} [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
    {F : SchemeTorsor P.torusGroup C} {A A' : BunUnipotentPoint P C F} (m n : A ⟶ A')
    (h : m.borel = n.borel) : m = n := by
  obtain ⟨u, -, hu⟩ := existsUnique_hom_of_toBunFixedTorus C
    (⟨⟨_, m.borel.torsor⟩, m.hom_toFixed⟩ : toBunFixedTorus C A' ⟶ toBunFixedTorus C A)
  refine (hu m ⟨rfl, rfl⟩).trans (hu n ⟨?_, ?_⟩).symm
  · exact congrArg (fun b : A.borel ⟶ A'.borel => (algSpec (CommRingCat.of k)).map b.map.op) h.symm
  · exact congrArg (fun b : A.borel ⟶ A'.borel => b.torsor.hom) h.symm

/-- An arbitrary point goes to a bundle over the same algebra, induced from its Borel bundle. -/
theorem inducesGroupTorsor_toBunGroup {H X : Type} [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
    {F : SchemeTorsor P.torusGroup C} (A : BunUnipotentPoint P C F) :
    ∃ h, P.InducesGroupTorsor (𝟙 _) A.borel.torsor
      ((bunUnipotentToBunGroup P C F).obj A).torsor h :=
  ⟨A.toGroup, A.inducesGroup⟩

end LanglandsStatement.BunUnipotentSanity

end
