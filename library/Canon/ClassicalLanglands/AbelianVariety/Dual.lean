import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.ClassicalLanglands.Picard.Rigidified

/-!
# The dual abelian variety

For an abelian variety `A` over a field, a line bundle on `A` lies in `Pic⁰(A)` when its inverse
image under addition is the exterior product with itself. The dual abelian variety is the pair of
an abelian variety `B` and a rigidified line bundle on `A × B` (the Poincaré bundle) through which
every rigidified family of line bundles in `Pic⁰(A)` is induced exactly once.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe u

namespace AlgebraicGeometry

section

variable {B : Scheme.{u}} (A : Over B) [GrpObj A]

/-- For a module `L` on `A ×_B T`, read as a family over `T` of modules on `A`: `L` is a line
bundle with an isomorphism `m^*L ≅ p^*L ⊗ q^*L` over `A × A × T`, where `m` is addition and `p`,
`q` are the projections. When `T` is the spectrum of a field `K` it says that `L` lies in
`Pic⁰(A_K)`.

Original citation: Milne (2008), Abelian Varieties, p.42.
See more: Bhatt, Abelian varieties, Lemma 5.1.3 and Theorem 5.2.1 -/
def IsPicZero {T : Over B} (L : (A ⊗ T).left.Modules) : Prop :=
  L.IsInvertible ∧ Nonempty ((Scheme.Modules.pullback (μ[A] ▷ T).left).obj L ≅
    Scheme.Modules.tensorObj ((Scheme.Modules.pullback (fst A A ▷ T).left).obj L)
      ((Scheme.Modules.pullback (snd A A ▷ T).left).obj L))

variable {A}

lemma IsPicZero.of_iso {T : Over B} {L L' : (A ⊗ T).left.Modules} (h : IsPicZero A L)
    (e : L ≅ L') : IsPicZero A L' := by
  obtain ⟨hL, ⟨φ⟩⟩ := h
  exact ⟨hL.of_iso e, ⟨((Scheme.Modules.pullback _).mapIso e).symm ≪≫ φ ≪≫
    Scheme.Modules.tensorMapIso ((Scheme.Modules.pullback _).mapIso e)
      ((Scheme.Modules.pullback _).mapIso e)⟩⟩

/-- A family `L` of line bundles on `A` parametrised by `S` has its fibres in `Pic⁰`: for every
point of `S` with values in a field, the inverse image of `L` along it lies in `Pic⁰`.

Original citation: Milne (2008), Abelian Varieties, p.43.
See more: Bhatt, Abelian varieties, Theorem 5.2.1; Snowden, Course on Mazur's theorem, Lecture 4 -/
def HasPicZeroFibres {S : Over B} (L : (A ⊗ S).left.Modules) : Prop :=
  ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ B) (s : Over.mk b ⟶ S),
    IsPicZero A ((Scheme.Modules.pullback (A ◁ s).left).obj L)

lemma HasPicZeroFibres.pullback {S T : Over B} {L : (A ⊗ S).left.Modules}
    (h : HasPicZeroFibres L) (f : T ⟶ S) :
    HasPicZeroFibres ((Scheme.Modules.pullback (A ◁ f).left).obj L) := fun K _ b s => by
  have e : (A ◁ s).left ≫ (A ◁ f).left = (A ◁ (s ≫ f)).left := by
    rw [← Over.comp_left, MonoidalCategory.whiskerLeft_comp]
  exact (h K b (s ≫ f)).of_iso ((Scheme.Modules.pullbackCongr e).app L).symm |>.of_iso
    ((Scheme.Modules.pullbackComp _ _).app L).symm

end

variable {k : Type u} [Field k]

/-- `(B, P)` is the dual abelian variety of `A` with its Poincaré bundle: `P` is a line bundle on
`A × B` trivialised along `0 × B` with fibres in `Pic⁰`, and for each `k`-scheme `T` every such
bundle on `A × T` is the inverse image of `P` along exactly one morphism `T ⟶ B`.

Original citation: Milne (2008), Abelian Varieties, p.42.
See more: Bhatt, Abelian varieties, Lemma 5.1.3 and Theorem 5.2.1
Original citation: Milne (2008), Abelian Varieties, p.43.
See more: Bhatt, Abelian varieties, Theorem 5.2.1; Snowden, Course on Mazur's theorem, Lecture 4
Convention: B and the parameter schemes T range over all k-schemes rather than varieties; that B is then a variety follows from the universal property by a theorem. -/
structure IsDualAbelianVariety (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A]
    (B : Over (Spec (CommRingCat.of k))) (P : RigidifiedLineBundle η[A] B) : Prop where
  /-- The fibres of the Poincaré bundle lie in `Pic⁰`. -/
  hasPicZeroFibres : HasPicZeroFibres P.bundle.1
  /-- The universal property. -/
  universal : ∀ (T : Over (Spec (CommRingCat.of k))) (L : RigidifiedLineBundle η[A] T),
    HasPicZeroFibres L.bundle.1 → ∃! f : T ⟶ B, (P.pullback f).Isomorphic L

/-- The group law of the parameter scheme `S` of a family `P` of line bundles is the tensor
product: for any two morphisms to `S` the inverse image along their sum is the tensor product of
their inverse images.

Original citation: Milne (2008), Abelian Varieties, p.42.
See more: Bhatt, Abelian varieties, Lemma 5.1.3 and Theorem 5.2.1 -/
def RigidifiedLineBundle.IsTensorLaw {B : Scheme.{u}} {X : Over B} {x : 𝟙_ (Over B) ⟶ X}
    {S : Over B} [GrpObj S] (P : RigidifiedLineBundle x S) : Prop :=
  ∀ (T : Over B) (f g : T ⟶ S), Nonempty ((P.pullback (f * g)).bundle.1 ≅
    Scheme.Modules.tensorObj (P.pullback f).bundle.1 (P.pullback g).bundle.1)

end AlgebraicGeometry
