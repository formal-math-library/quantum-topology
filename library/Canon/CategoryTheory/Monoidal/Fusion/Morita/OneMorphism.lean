import Canon.CategoryTheory.Monoidal.Fusion.Morita

universe w v u

namespace CategoryTheory

/-- A 1-morphism `A → B` of `Fus` in the printed direction: a `(B, A)`-bimodule category, `B`
acting on the left and `A` on the right, that is `Fus.Hom B A`. Regime: the source has `ℂ`; here
any field `k`. The unit objects need not be simple; the same as `MultiFus.OneMorphism` on the
underlying categories (`Fus.Hom.toBimodule`).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition 1.7(iii).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition 1.10(iii).
Catalogue: qt-def-fus. -/
abbrev Fus.OneMorphism {k : Type w} [Field k] (A B : Fus.{w, v, u} k) :=
  B.Hom A

/-- A 1-morphism `A → B` of `Fus` (Definition 1.10(iii)) in the printed direction: a finite
semisimple abelian `(B, A)`-bimodule category, `B` acting on the left and `A` on the right, that is
`MultiFus.Bimodule B A`. Regime: the source has `ℂ`; here any field `k`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition 1.7(iii).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition 1.10(iii).
Catalogue: qt-def-fus. -/
abbrev MultiFus.OneMorphism {k : Type w} [Field k] (A B : MultiFus.{w, v, u} k) :=
  B.Bimodule A

end CategoryTheory
