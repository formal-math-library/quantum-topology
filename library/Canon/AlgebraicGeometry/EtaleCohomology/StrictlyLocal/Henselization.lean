import Canon.AlgebraicGeometry.EtaleCohomology.StrictlyLocal

universe u v u' v'

open CategoryTheory Limits Opposite TopologicalSpace

/-- A local `A`-algebra `B` is *the Henselization* of the local ring `A` if `A → B` is a local
homomorphism, `B` is a Henselian local ring, and every local homomorphism `A → C` into a Henselian
local ring factors uniquely as `A → B → C` with `B → C` local.
Original citation: Milne, Lectures on Étale Cohomology, Definition 4.12.
See more: Stacks Project, Commutative Algebra, Definition 10.155.3 and Lemma 10.155.6; Anschütz,
Lecture notes on étale cohomology, Definition 10.15; Gille, Introduction to reductive group schemes
over rings, 21.4.4.
Original citation: Poonen, Rational Points on Varieties, p. 297.
See more: Stacks Project, Commutative Algebra, Definition 10.155.3, Lemma 10.155.6; Bhatnagar,
Projective varieties covered by isotrivial families, arXiv:1110.5661, Definition 2.3; Anschütz,
Lecture notes on étale cohomology, Definition 10.14.
Catalogue: nt-def-henselization-of-a-local-ring. -/
class IsHenselization (A : Type u) (B : Type v) [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] : Prop where
  /-- The structure map `A → B` is a local homomorphism. -/
  isLocalHom_algebraMap : IsLocalHom (algebraMap A B)
  /-- `B` is a Henselian local ring. -/
  henselianLocalRing : HenselianLocalRing B
  /-- Every local map `A → C` to a Henselian local ring factors uniquely through `B`. -/
  existsUnique_lift : ∀ (C : Type v) [CommRing C] [HenselianLocalRing C] (g : A →+* C),
    IsLocalHom g → ∃! h : B →+* C, IsLocalHom h ∧ h.comp (algebraMap A B) = g
