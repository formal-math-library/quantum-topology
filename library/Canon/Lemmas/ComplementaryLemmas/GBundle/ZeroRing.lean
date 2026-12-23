import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle

/-!
# Bundles over the zero ring

The ring of functions on the curve over an empty space is the zero ring. Over it there is exactly
one isomorphism between any two `G`-bundles.
-/

open CategoryTheory FarguesFontaine Published2.GroupFunctor WittVector

noncomputable section

namespace ComplementaryLemmas.ZeroBundle

theorem subsingleton_hom {E : Type*} [CommRing E] {R : Type*} [CommRing R] [Algebra E R]
    [Subsingleton R] {σ : R ≃ₐ[E] R} (M N : PhiBundle σ) : Subsingleton (M ⟶ N) :=
  have := Module.subsingleton R N.carrier
  ⟨fun _ _ => PhiBundle.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} (FractionRing.frobeniusFixedField p k) ⥤ GrpCat.{0}} {R : Type} [CommRing R]
  [Algebra (FractionRing.frobeniusFixedField p k) R] [Subsingleton R]
  {σ : R ≃ₐ[FractionRing.frobeniusFixedField p k] R}

/-- The morphism between two `G`-bundles over the zero ring. -/
def hom (B B' : GBundle p k G R σ) : B ⟶ B' :=
  have := subsingleton_hom (σ := σ)
  { toNatTrans :=
      { app := fun V => ⟨0, fun x => by
          have := Module.subsingleton R (B'.obj V).carrier
          exact Subsingleton.elim _ _⟩
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
    isMonoidal :=
      { unit := Subsingleton.elim _ _
        tensor := fun _ _ => Subsingleton.elim _ _ } }

/-- Over the zero ring there is exactly one isomorphism between any two `G`-bundles. -/
theorem nonempty_unique_iso (B B' : GBundle p k G R σ) : Nonempty (Unique (B ≅ B')) :=
  have h : ∀ B B' : GBundle p k G R σ, Subsingleton (B ⟶ B') := fun _ _ => ⟨fun _ _ =>
    GBundle.hom_ext (NatTrans.ext (funext fun _ => (subsingleton_hom _ _).elim _ _))⟩
  ⟨{ default := ⟨hom B B', hom B' B, (h _ _).elim _ _, (h _ _).elim _ _⟩
     uniq := fun _ => Iso.ext ((h _ _).elim _ _) }⟩

end ComplementaryLemmas.ZeroBundle
