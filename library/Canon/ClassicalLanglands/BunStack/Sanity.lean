import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Canon.Lemmas.ClassicalLanglands.BunStack.Families
import Canon.Lemmas.ClassicalLanglands.Torsor.SquareRootTwo
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine
import Canon.Lemmas.FurtherNotions.TorsorModification

/-!
# Tests of the stack of bundles on algebras

* For the multiplicative group the points over `R` are the line bundles on `X_R`, and a map of
  algebras lifts to a morphism when the second line bundle is the inverse image of the first.
* On a smooth projective curve a split torus has, for each cocharacter, a bundle that is trivial off
  a given point, and no two of these are isomorphic.
* The automorphisms of the trivial bundle over `R` are the maps from `X_R` to the group.
* The points are the families of torsors over affine schemes, which for an affine group are the
  affine part of a stack for the étale topology, and torsors descend along fppf coverings of
  algebras.
* Bundles need not be trivial locally for the Zariski topology. If `X_R` is empty, there is exactly
  one bundle over `R`; if not, the total space of a bundle is not empty.
-/

noncomputable section

universe u

namespace ClassicalLanglands.BunStackSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

section Field

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **Line bundles.** Every line bundle on `X_R` is that of an `R`-point for the multiplicative
group. -/
theorem exists_lineBundle {R : CommAlgCat.{u} (CommRingCat.of k)}
    {N : (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.Modules} (hN : N.IsInvertible) :
    ∃ P, Nonempty ((⟨R, P⟩ : BunPoint X (multiplicativeGroup k)).torsor.characterLine ≅ N) :=
  SchemeTorsor.exists_characterLine_iso hN

/-- There is a morphism between two points for the multiplicative group over a map of algebras if
and only if the line bundle of the second is the inverse image of that of the first. -/
theorem exists_hom_iff_lineBundle (A C : BunPoint X (multiplicativeGroup k))
    (f : A.algebra ⟶ C.algebra) :
    (∃ m : BunPoint.Hom A C, m.map = f) ↔ Nonempty
      ((Scheme.Modules.pullback (X ◁ (algSpec _).map f.op).left).obj A.torsor.characterLine ≅
        C.torsor.characterLine) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨@asIso _ _ _ _ _ (SchemeTorsor.isIso_adjoint_bundleComparison m.torsor)⟩
  · rintro ⟨e⟩
    let φ := (Scheme.Modules.pullbackPushforwardAdjunction
      (X ◁ (algSpec _).map f.op).left).homEquiv _ _ e.hom
    have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction
        (X ◁ (algSpec _).map f.op).left).homEquiv
        A.torsor.characterLine C.torsor.characterLine).symm φ) := by
      rw [Equiv.symm_apply_apply]
      infer_instance
    obtain ⟨m, -⟩ := SchemeTorsor.existsUnique_mapOver_of_lineHom φ
    exact ⟨⟨f, m⟩, rfl⟩

/-- **Modifications at a point.** On a smooth projective curve a split torus with characters `M` has
for every cocharacter `D` a bundle over `k` that is trivial off the closed point `x`. No two of
these bundles are isomorphic. -/
theorem exists_modifications [IsAlgClosed k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [IsSmoothProjectiveCurve X.hom] {x : X.left}
    (hx : IsClosed ({x} : Set X.left)) {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)
    [IsOpenImmersion j.left] (hj : Set.range j.left = {x}ᶜ) :
    ∃ a : (M →+ ℤ) → BunPoint X (SplitTorus.scheme k M), (∀ D, (a D).algebra = .of _ k) ∧
      (∀ D, ∃ s : U ⊗ (algSpec _).obj (op (a D).algebra) ⟶ (a D).torsor.tot,
        s ≫ (a D).torsor.proj = j ▷ _) ∧
      ∀ D D', Nonempty (a D ≅ a D') → D = D' := by
  obtain ⟨P, h₁, -, h₃⟩ := FurtherNotions.TorsorModification.exists_torsors M hx
    (U := j.left.opensRange) fun y => by
      rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, hj, Set.mem_compl_singleton_iff]
  let R : CommAlgCat.{u} (CommRingCat.of k) := .of _ k
  let T := (algSpec (CommRingCat.of k)).obj (op R)
  let r : X ⊗ T ⟶ X := fst X T
  let t : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ T := Functor.LaxMonoidal.ε (algSpec _)
  let i : X ⟶ X ⊗ T := lift (𝟙 X) (toUnit X ≫ t)
  refine ⟨fun D => ⟨R, (P D).pullback r⟩, fun _ => rfl, fun D => ?_, fun D D' ⟨e⟩ => h₃ D D' ?_⟩
  · obtain ⟨s, hs⟩ := h₁ D
    obtain ⟨q, hq, -⟩ := openOver_lift j.left.opensRange j subset_rfl
    exact ⟨((P D).isPullback_pullbackFst r).lift (fst U _ ≫ q ≫ s) (j ▷ _)
      (by rw [Category.assoc, Category.assoc, hs, hq]; exact (whiskerRight_fst j _).symm),
      IsPullback.lift_snd _ _ _ _⟩
  · have hb : BunPoint.Hom.map e.inv = 𝟙 R := CommAlgCat.hom_ext (Subsingleton.elim _ _)
    let m := (SchemeTorsor.MapOver.ofPullback (P D) r).lift
      (SchemeTorsor.MapOver.idMap (P D) rfl) i (lift_fst _ _)
    exact ⟨((m.comp (BunPoint.Hom.torsor e.inv)).comp (.ofPullback (P D') r)).toIso
      (by simp [hb, i, r, T])⟩

end Field

/-- **Bundles need not be locally trivial for the Zariski topology:** on a scheme over `ℚ` the
square roots of `2` have no section over a neighbourhood of a rational point. -/
theorem exists_not_zariski_trivial (X : Over (Spec (CommRingCat.of ℚ)))
    (R : CommAlgCat.{0} (CommRingCat.of ℚ)) :
    ∃ A : BunPoint X (SchemeTorsor.Kernel SchemeTorsor.squaring), A.algebra = R ∧
      ∀ {U : Over (Spec (CommRingCat.of ℚ))} (j : U ⟶ X ⊗ (algSpec _).obj (op A.algebra)),
        (∃ s : U ⟶ A.torsor.tot, s ≫ A.torsor.proj = j) → IsEmpty (𝟙_ _ ⟶ U) :=
  ⟨⟨R, SchemeTorsor.rootsOfTwo.pullback (toUnit _)⟩, rfl, fun _ ⟨s, _⟩ => ⟨fun p =>
    SchemeTorsor.isEmpty_rootsOfTwo.false
      (p ≫ s ≫ SchemeTorsor.rootsOfTwo.pullbackFst (toUnit _))⟩⟩

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G]

/-- **Descent.** The points are the families of torsors over affine test schemes. For an affine
group the families over all test schemes form a stack for the étale topology. -/
theorem exists_stack [IsAffineHom G.hom] :
    ∃ F : (bunStack X G).objᵒᵖ ⥤ Bun X G, F.Full ∧ F.Faithful ∧
      F ⋙ Bun.toBase = (bunStack X G).p.op ⋙ algSpec k ∧
      (∀ a, F.essImage a ↔ IsAffine a.base.left) ∧
      (Bun.toBase (C := X) (G := G)).IsStackInGroupoids (Scheme.etaleTopology.over (Spec k)) :=
  ⟨BunPoint.toBun X G, inferInstanceAs (BunPoint.toBun X G).Full,
    inferInstanceAs (BunPoint.toBun X G).Faithful, rfl, BunPoint.essImage_toBun,
    Bun.isStackInGroupoids⟩

/-- For an affine group the stack of bundles is a stack in groupoids for the fppf topology on
algebras. -/
theorem isStackInGroupoids [IsAffineHom G.hom] :
    (bunStack X G).p.op.IsStackInGroupoids (affineFppfTopology k) :=
  BunPoint.isStackInGroupoids

/-- **Empty schemes.** Over an algebra `S` with `X_S` empty all bundles are uniquely isomorphic. -/
theorem existsUnique_hom_of_isEmpty {A B : (bunStack X G).obj}
    (f : (bunStack X G).p.obj A ⟶ (bunStack X G).p.obj B)
    (h : IsEmpty ↥(X ⊗ (algSpec k).obj (op ((bunStack X G).p.obj B))).left) :
    ∃! m : A ⟶ B, (bunStack X G).p.map m = f := by
  let A' : BunPoint X G := A
  let B' : BunPoint X G := B
  have hB : IsEmpty ↥B'.torsor.tot.left := @Function.isEmpty _ _ h B'.torsor.proj.left
  have hG : IsEmpty ↥(B'.torsor.tot ⊗ G).left := Function.isEmpty (fst B'.torsor.tot G).left
  have e {Z W : Over (Spec k)} (_ : IsEmpty ↥Z.left) (a b : Z ⟶ W) : a = b :=
    Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  let u : B'.torsor.tot ⟶ A'.torsor.tot :=
    Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
  let m : BunPoint.Hom A' B' :=
    ⟨f, u, SchemeTorsor.isPullback_of_equivariant u (e hB _ _) (e hG _ _), e hG _ _⟩
  exact ⟨m, rfl, fun n hn => BunPoint.Hom.ext hn (e hB _ _)⟩

variable {X G} in
/-- The total space of a bundle is not empty if `X_R` is not: an empty scheme with an action is no
bundle. -/
theorem nonempty_tot (A : BunPoint X G)
    [Nonempty ↥(X ⊗ (algSpec k).obj (op A.algebra)).left] : Nonempty ↥A.torsor.tot.left :=
  have := A.torsor.surjective
  ⟨(A.torsor.proj.left.surjective (Classical.arbitrary _)).choose⟩

/-- There is a bundle over every algebra: the trivial one. -/
theorem exists_point [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (R : CommAlgCat.{u} k) : ∃ A : (bunStack X G).obj, (bunStack X G).p.obj A = R :=
  ⟨⟨R, SchemeTorsor.trivial G _⟩, rfl⟩

/-- **Automorphisms.** The automorphisms of the trivial bundle over the identity of `R` are the maps
from `X_R` to the group. -/
theorem nonempty_mulEquiv_automorphisms [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (R : CommAlgCat.{u} k) :
    Nonempty ((X ⊗ (algSpec k).obj (op R) ⟶ G) ≃*
      ((BunPoint.toAlgebra X G).mapAut ⟨R, .trivial G _⟩).ker) :=
  BunPoint.nonempty_mulEquiv_automorphisms X G R

/-- Over one algebra two points are isomorphic exactly when the bundles are. -/
theorem iso_over_id_iff (R : CommAlgCat.{u} k)
    (P Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))) :
    (∃ m : BunPoint.Hom (⟨R, P⟩ : BunPoint X G) ⟨R, Q⟩, m.map = 𝟙 R) ↔ Nonempty (P ≅ Q) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨(m.torsor.toIso (by rw [hm]; simp)).symm⟩
  · rintro ⟨e⟩
    exact ⟨⟨𝟙 R, (SchemeTorsor.MapOver.ofIso e.symm).compOver (.idMap P (f := 𝟙 _) rfl)
      (by simp)⟩, rfl⟩

end ClassicalLanglands.BunStackSanity

end
