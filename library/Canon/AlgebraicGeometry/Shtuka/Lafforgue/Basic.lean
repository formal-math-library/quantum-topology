import Canon.AlgebraicGeometry.Stack.BunG.Level
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry

variable {X S₀ : Scheme.{u}} (p : X ⟶ S₀) {𝒢 : Over X} [GrpObj 𝒢]

/-- An isomorphism `P|_{Y ∖ Z} ≅ P'|_{Y ∖ Z}` of `𝒢`-torsors over `Y` away from `Z ⊆ Y`, on
points: for every `T`-point `y` of `Y` avoiding `Z`, a bijection between the lifts of `y` to `P`
and to `P'`, natural in `T` and `𝒢`-equivariant.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure Scheme.Torsor.IsoOff {Y : Over X} (P P' : Scheme.Torsor 𝒢 Y) (Z : Set Y.left) where
  /-- The bijection on lifts of a point `y` avoiding `Z`. -/
  app {T : Over X} (y : T ⟶ Y) : Set.range y.left ⊆ Zᶜ →
    {z : T ⟶ P.tot // z ≫ P.proj = y} ≃ {z : T ⟶ P'.tot // z ≫ P'.proj = y}
  natural {T T' : Over X} (s : T' ⟶ T) (y : T ⟶ Y) (hy : Set.range y.left ⊆ Zᶜ)
    (hsy : Set.range (s ≫ y).left ⊆ Zᶜ) (z : {z : T ⟶ P.tot // z ≫ P.proj = y})
    (z' : {z : T' ⟶ P.tot // z ≫ P.proj = s ≫ y}) :
    z'.1 = s ≫ z.1 → (app (s ≫ y) hsy z').1 = s ≫ (app y hy z).1
  equivariant {T : Over X} (y : T ⟶ Y) (hy : Set.range y.left ⊆ Zᶜ) (g : T ⟶ 𝒢)
    (z z' : {z : T ⟶ P.tot // z ≫ P.proj = y}) :
    z'.1 = g • z.1 → (app y hy z').1 = g • (app y hy z).1

namespace Scheme.Torsor.IsoOff

variable {Y : Over X} {P P' P'' : Scheme.Torsor 𝒢 Y}

/-- The identity modification of `P`, off any `Z`.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def refl (P : Scheme.Torsor 𝒢 Y) (Z : Set Y.left) : P.IsoOff P Z where
  app _ _ := Equiv.refl _
  natural _ _ _ _ _ _ h := h
  equivariant _ _ _ _ _ h := h

/-- The inverse `P' ⇢ P` of a modification `P ⇢ P'` off `Z`.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def symm {Z : Set Y.left} (φ : P.IsoOff P' Z) : P'.IsoOff P Z where
  app y hy := (φ.app y hy).symm
  natural s y hy hsy z z' hz := by
    set w := (φ.app y hy).symm z
    have hw : (s ≫ w.1) ≫ P.proj = s ≫ y := by rw [Category.assoc, w.2]
    have h := φ.natural s y hy hsy w ⟨s ≫ w.1, hw⟩ rfl
    rw [show φ.app y hy w = z from (φ.app y hy).apply_symm_apply z] at h
    have h2 : φ.app (s ≫ y) hsy ⟨s ≫ w.1, hw⟩ = z' := Subtype.ext (h.trans hz.symm)
    rw [← h2, Equiv.symm_apply_apply]
  equivariant y hy g z z' hz := by
    set w := (φ.app y hy).symm z
    have hw : (g • w.1) ≫ P.proj = y := by
      rw [Hom.smul_def, Category.assoc, P.smul_proj, lift_snd_assoc, w.2]
    have h := φ.equivariant y hy g w ⟨g • w.1, hw⟩ rfl
    rw [show φ.app y hy w = z from (φ.app y hy).apply_symm_apply z] at h
    have h2 : φ.app y hy ⟨g • w.1, hw⟩ = z' := Subtype.ext (h.trans hz.symm)
    rw [← h2, Equiv.symm_apply_apply]

/-- The composite `P ⇢ P' ⇢ P''` of modifications off `Z` and `Z'`, a modification off `Z ∪ Z'`.
See more: lafforgue-v-chtoucas, Construction 2.7.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
def trans {Z Z' : Set Y.left} (φ : P.IsoOff P' Z) (φ' : P'.IsoOff P'' Z') :
    P.IsoOff P'' (Z ∪ Z') where
  app y hy := (φ.app y (hy.trans (Set.compl_subset_compl.mpr Set.subset_union_left))).trans
    (φ'.app y (hy.trans (Set.compl_subset_compl.mpr Set.subset_union_right)))
  natural s y _ _ z z' h := φ'.natural s y _ _ _ _ (φ.natural s y _ _ z z' h)
  equivariant y _ g z z' h := φ'.equivariant y _ g _ _ (φ.equivariant y _ g z z' h)

/-- A modification off `Z`, as a modification off any `Z' ⊇ Z`.
See more: lafforgue-v-chtoucas, Construction 2.7.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
def ofSubset {Z Z' : Set Y.left} (hZ : Z ⊆ Z') (φ : P.IsoOff P' Z) : P.IsoOff P' Z' where
  app y hy := φ.app y (hy.trans (Set.compl_subset_compl.mpr hZ))
  natural s y _ _ z z' h := φ.natural s y _ _ z z' h
  equivariant y _ g z z' h := φ.equivariant y _ g z z' h

/-- The morphism `P ⟶ P'` over `Y` of a modification off `∅` (Yoneda: the image of `𝟙 P`).
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def hom (φ : P.IsoOff P' ∅) : P.tot ⟶ P'.tot :=
  (φ.app P.proj (fun x _ => Set.notMem_empty x) ⟨𝟙 _, Category.id_comp _⟩).1

end Scheme.Torsor.IsoOff

variable (𝒢) (N : X.IdealSheafData) {I : Type u} {k : ℕ} (part : I → Fin k)
  (S : Over S₀)

/-- The locus `⋃_{i ∈ I_j} Γ_{x_i} ⊆ X ×_{𝔽_q} S` where the modification `φ_j` may be undefined:
the union of the graphs of the legs in the block `I_j = part⁻¹ j`.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def legGraphLocus {T Y : Scheme.{u}} (leg : I → (T ⟶ Y)) (j : Fin k) : Set Y :=
  ⋃ (i : I) (_ : part i = j), Set.range (leg i)

/-- An `S`-point of the Hecke stack `Hecke_{N,I}^{(I₁,…,I_k)}`: legs `x_i ∈ (X ∖ N)(S)` (their
graphs, sections of `X ×_{𝔽_q} S → S`), `𝒢`-torsors `G₀, …, G_k` on `X ×_{𝔽_q} S` with level
structures `ψ_j` (sections over `N ×_{𝔽_q} S`), and modifications `φ_j : G_{j-1} ⇢ G_j`,
isomorphisms off the graphs of the `x_i`, `i ∈ I_j`, carrying `ψ_{j-1}` to `ψ_j`.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure HeckeChain where
  /-- The graph `Γ_{x_i} : S → X ×_{𝔽_q} S` of the leg `x_i`. -/
  leg : I → (S.left ⟶ ((Over.pullback p).obj S).left)
  leg_fst : ∀ i, leg i ≫ pullback.fst S.hom p = 𝟙 S.left
  leg_mem : ∀ i s, (leg i ≫ pullback.snd S.hom p) s ∈ N.support.compl
  /-- The torsors `G₀, …, G_k`. -/
  G : Fin (k + 1) → Scheme.Torsor 𝒢 ((Over.pullback p).obj S)
  /-- The level structures `ψ_j`, as sections of `G_j` over `N ×_{𝔽_q} S`. -/
  triv : ∀ j, Over.mk N.subschemeι ⊗ (Over.pullback p).obj S ⟶ (G j).tot
  triv_proj : ∀ j, triv j ≫ (G j).proj = snd _ _
  /-- The modifications `φ_j : G_{j-1} ⇢ G_j`, here indexed by `j : Fin k`. -/
  φ : ∀ j : Fin k, (G j.castSucc).IsoOff (G j.succ) (legGraphLocus part leg j)
  φ_triv : ∀ j h, ((φ j).app (snd _ _) h ⟨triv j.castSucc, triv_proj _⟩).1 = triv j.succ

variable (frob : S ⟶ S)

/-- An `S`-point of the stack of `G`-chtoucas `Cht_{N,I}^{(I₁,…,I_k)}` over `(X ∖ N)^I`: a point
of `Hecke_{N,I}^{(I₁,…,I_k)}` with `σ : τG₀ ≅ G_k`, `ψ_k ∘ σ = τψ₀`, recorded as a morphism
`G_k ⟶ G₀` of `Bun_𝒢` over the Frobenius `frob` of `S` carrying `ψ_k` to `τψ₀`. The morphism
`γ_{N,(I)}` forgetting `σ` is `Chtouca.toHeckeChain`.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure Chtouca extends HeckeChain p 𝒢 N part S where
  /-- `σ`, as a morphism `G_k ⟶ G₀` of `Bun_𝒢`. -/
  σ : Bun.Hom (⟨S, G (Fin.last k)⟩ : Bun p 𝒢) ⟨S, G 0⟩
  σ_base : σ.base = frob
  σ_triv : triv (Fin.last k) ≫ σ.tot = (_ ◁ (Over.pullback p).map frob) ≫ triv 0

/-- An `S`-point of `Cht_{N,I,ω}^{(I₁,…,I_k)}` for `ω = 0`: a chtouca together with, for every
`j`, an isomorphism `G_{j-1} ≅ G_j` everywhere (a modification off `∅`) restricting to `φ_j` off
the legs. (The extension is unique, the complement of the legs being schematically dense; it is
recorded as data.)
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure Chtouca.BoundZero extends Chtouca p 𝒢 N part S frob where
  /-- The extension of `φ_j` across the legs. -/
  ext : ∀ j : Fin k, (G j.castSucc).IsoOff (G j.succ) ∅
  ext_app : ∀ j {T : Over X} (y : T ⟶ (Over.pullback p).obj S) hy hy' z,
    (ext j).app y hy' z = (φ j).app y hy z

/-- A point of `Bun_{𝒢,N}(S)` fixed by Frobenius: `(G, ψ)` with `σ : τG ≅ G` respecting `ψ`,
recorded as a morphism `G ⟶ G` of `Bun_𝒢` over `frob` (so for `S = Spec 𝔽̄_q`, a point of
`Bun_{𝒢,N}(𝔽_q)` by descent).
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure Bun.WithLevel.FrobeniusFixed where
  /-- The torsor `G`. -/
  G : Scheme.Torsor 𝒢 ((Over.pullback p).obj S)
  /-- The level structure `ψ`. -/
  triv : Over.mk N.subschemeι ⊗ (Over.pullback p).obj S ⟶ G.tot
  triv_proj : triv ≫ G.proj = snd _ _
  /-- `σ`, as a morphism `G ⟶ G` of `Bun_𝒢` over `frob`. -/
  σ : Bun.Hom (⟨S, G⟩ : Bun p 𝒢) ⟨S, G⟩
  σ_base : σ.base = frob
  σ_triv : triv ≫ σ.tot = (_ ◁ (Over.pullback p).map frob) ≫ triv

/-- `(X ∖ N)^I(S)`: families of `S₀`-morphisms `S → X ∖ N` indexed by `I`.
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
abbrev LegsOffLevel (I : Type u) : Type u :=
  {x : I → (S.left ⟶ Scheme.Opens.toScheme N.support.compl) //
    ∀ i, x i ≫ Scheme.Opens.ι N.support.compl ≫ p = S.hom}

variable {p 𝒢 N part S frob}

/-- The open substack `Cht_{N,I}^{(I₁,…,I_k),≤µ}`: the chtoucas whose `G₀` lies in the truncation
`Z ⊆ Bun_𝒢` (for `Z = Bun.adjointTruncation p ad ρ Z_µ`, the source's `Bun_G^{≤µ}`). The data
`p, 𝒢, N, part, S, frob` are implicit: they are read off the type of the chtoucas.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def Chtouca.truncation (Z : Set (Bun p 𝒢)) : Set (Chtouca p 𝒢 N part S frob) :=
  {c | (⟨S, c.G 0⟩ : Bun p 𝒢) ∈ Z}

/-- An isomorphism `c ≅ c'` of `S`-points of `Hecke_{N,I}^{(I₁,…,I_k)}` (over the identity of
`S`): the legs agree, and morphisms `G_j ⟶ G'_j` of `Bun_𝒢` over `𝟙 S` (cartesian over an
isomorphism, hence isomorphisms) carry `ψ_j` to `ψ'_j` and commute with the `φ_j` on points.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure HeckeChain.Iso (c c' : HeckeChain p 𝒢 N part S) where
  leg_eq : c.leg = c'.leg
  /-- The isomorphisms `G_j ≅ G'_j`. -/
  hom : ∀ j, (⟨S, c.G j⟩ : Bun p 𝒢) ⟶ ⟨S, c'.G j⟩
  base_eq : ∀ j, Bun.Hom.base (hom j) = 𝟙 S
  hom_triv : ∀ j, c.triv j ≫ Bun.Hom.tot (hom j) = c'.triv j
  hom_φ : ∀ j {T : Over X} (y : T ⟶ (Over.pullback p).obj S) hy hy'
    (z : {z : T ⟶ (c.G j.castSucc).tot // z ≫ (c.G j.castSucc).proj = y})
    (z' : {z : T ⟶ (c'.G j.castSucc).tot // z ≫ (c'.G j.castSucc).proj = y}),
    z'.1 = z.1 ≫ Bun.Hom.tot (hom j.castSucc) →
      ((c'.φ j).app y hy' z').1 = ((c.φ j).app y hy z).1 ≫ Bun.Hom.tot (hom j.succ)

/-- An isomorphism of `S`-points of `Cht_{N,I}^{(I₁,…,I_k)}`: an isomorphism of the underlying
Hecke points commuting with `σ`.
See more: lafforgue-v-chtoucas, Définition 2.1.
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure Chtouca.Iso (c c' : Chtouca p 𝒢 N part S frob) extends
    HeckeChain.Iso c.toHeckeChain c'.toHeckeChain where
  hom_σ : c.σ.tot ≫ Bun.Hom.tot (hom 0) = Bun.Hom.tot (hom (Fin.last k)) ≫ c'.σ.tot

/-- The bound `ω = 0`: every modification `φ_j` is the restriction of an isomorphism
`G_{j-1} ≅ G_j` everywhere (relative position `0` at every leg).
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def HeckeChain.IsBoundZero (c : HeckeChain p 𝒢 N part S) : Prop :=
  ∀ j, ∃ φ' : (c.G j.castSucc).IsoOff (c.G j.succ) ∅,
    ∀ {T : Over X} (y : T ⟶ (Over.pullback p).obj S) hy hy' z, φ'.app y hy' z = (c.φ j).app y hy z

/-- Isomorphisms of `S`-points of `Cht_{N,I,ω}^{(I₁,…,I_k)}`, `ω = 0`: isomorphisms of chtoucas
commuting with the extended modifications everywhere.
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure Chtouca.BoundZero.Iso (c c' : Chtouca.BoundZero p 𝒢 N part S frob) extends
    toChtoucaIso : Chtouca.Iso c.toChtouca c'.toChtouca where
  hom_ext : ∀ j {T : Over X} (y : T ⟶ (Over.pullback p).obj S) hy
    (z : {z : T ⟶ (c.G j.castSucc).tot // z ≫ (c.G j.castSucc).proj = y})
    (z' : {z : T ⟶ (c'.G j.castSucc).tot // z ≫ (c'.G j.castSucc).proj = y}),
    z'.1 = z.1 ≫ Bun.Hom.tot (hom j.castSucc) →
      ((c'.ext j).app y hy z').1 = ((c.ext j).app y hy z).1 ≫ Bun.Hom.tot (hom j.succ)

/-- Isomorphisms of Frobenius-fixed points of `Bun_{𝒢,N}(S)`: isomorphisms of `Bun_𝒢` over `𝟙 S`
carrying `ψ` to `ψ'` and commuting with `σ`.
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
structure Bun.WithLevel.FrobeniusFixed.Iso (a b : Bun.WithLevel.FrobeniusFixed p 𝒢 N S frob) where
  /-- The isomorphism `G ≅ G'`. -/
  hom : (⟨S, a.G⟩ : Bun p 𝒢) ⟶ ⟨S, b.G⟩
  base_eq : Bun.Hom.base hom = 𝟙 S
  hom_triv : a.triv ≫ Bun.Hom.tot hom = b.triv
  hom_σ : a.σ.tot ≫ Bun.Hom.tot hom = Bun.Hom.tot hom ≫ b.σ.tot

/-- The isomorphism `(⟨S, P⟩) ≅ (⟨S, P'⟩)` of `Bun_𝒢` over `𝟙 S` given by a modification off `∅`.
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def Scheme.Torsor.IsoOff.toBunHom {P P' : Scheme.Torsor 𝒢 ((Over.pullback p).obj S)}
    (φ : P.IsoOff P' ∅) : (⟨S, P⟩ : Bun p 𝒢) ⟶ ⟨S, P'⟩ := by
  have h0 {T : Over X} (y : T ⟶ (Over.pullback p).obj S) :
      Set.range y.left ⊆ (∅ : Set ((Over.pullback p).obj S).left)ᶜ :=
    fun x _ => Set.notMem_empty x
  have happ {Q Q' : Scheme.Torsor 𝒢 ((Over.pullback p).obj S)} (ψ : Q.IsoOff Q' ∅) {T : Over X}
      (y : T ⟶ (Over.pullback p).obj S) (hy) (z : {z : T ⟶ Q.tot // z ≫ Q.proj = y}) :
      (ψ.app y hy z).1 = z.1 ≫ ψ.hom := by
    obtain ⟨z, rfl⟩ := z
    exact ψ.natural z Q.proj (h0 _) hy ⟨𝟙 _, Category.id_comp _⟩ ⟨z, rfl⟩ (Category.comp_id _).symm
  have hinv {Q Q' : Scheme.Torsor 𝒢 ((Over.pullback p).obj S)} (ψ : Q.IsoOff Q' ∅) :
      ψ.hom ≫ ψ.symm.hom = 𝟙 _ := by
    rw [← happ ψ.symm Q.proj (h0 _) ⟨ψ.hom, (ψ.app Q.proj (h0 _) ⟨𝟙 _, Category.id_comp _⟩).2⟩]
    exact congrArg Subtype.val ((ψ.app Q.proj (h0 _)).symm_apply_apply _)
  haveI : IsModHom 𝒢 φ.hom := ⟨by
    have hγ : ModObj.smul (M := 𝒢) (X := P.tot) = fst 𝒢 P.tot • snd 𝒢 P.tot := by
      rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
    have e := φ.equivariant (ModObj.smul (M := 𝒢) (X := P.tot) ≫ P.proj) (h0 _) (fst _ _)
      ⟨snd _ _, P.smul_proj.symm⟩ ⟨_, rfl⟩ hγ
    rw [happ, happ] at e
    rw [e, Hom.smul_def, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp]
    rfl⟩
  refine Bun.Hom.mk (𝟙 S) φ.hom ?_
  rw [CategoryTheory.Functor.map_id]
  have : IsIso φ.hom := ⟨φ.symm.hom, hinv φ, by
    have h := hinv φ.symm
    exact h⟩
  exact IsPullback.of_horiz_isIso
    ⟨(φ.app P.proj (h0 _) ⟨𝟙 _, Category.id_comp _⟩).2.trans (Category.comp_id _).symm⟩

/-- The legs of a Hecke point as a point of `(X ∖ N)^I(S)`, `i ↦ x_i` (see `charMorphism`).
See more: lafforgue-v-chtoucas, Notation 2.3.
Catalogue: nt-not-legs-and-characteristic-morphism-of-a-chtouca. -/
def HeckeChain.charMorphism (c : HeckeChain p 𝒢 N part S) (i : I) :
    S.left ⟶ Scheme.Opens.toScheme N.support.compl :=
  IsOpenImmersion.lift (Scheme.Opens.ι N.support.compl) (c.leg i ≫ pullback.snd S.hom p) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨s, rfl⟩; exact c.leg_mem i s)

/-- The legs of a Hecke point, as a point of `(X ∖ N)^I(S)`.
See more: lafforgue-v-chtoucas, Notation 2.3.
Catalogue: nt-not-legs-and-characteristic-morphism-of-a-chtouca. -/
def HeckeChain.legs (c : HeckeChain p 𝒢 N part S) : LegsOffLevel p N S I :=
  ⟨c.charMorphism, fun i => by
    rw [← Category.assoc, HeckeChain.charMorphism, IsOpenImmersion.lift_fac, Category.assoc,
      ← pullback.condition, ← Category.assoc, c.leg_fst i, Category.id_comp]⟩

namespace Chtouca.BoundZero

variable (c : Chtouca.BoundZero p 𝒢 N part S frob)

/-- `G₀ ≅ G_j`, the composite of the extended modifications `φ_1, …, φ_j`.
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def chainHom : ∀ j : Fin (k + 1), (⟨S, c.G 0⟩ : Bun p 𝒢) ⟶ ⟨S, c.G j⟩ :=
  Fin.induction (motive := fun j => (⟨S, c.G 0⟩ : Bun p 𝒢) ⟶ ⟨S, c.G j⟩) (𝟙 _)
    fun j f => f ≫ (c.ext j).toBunHom

/-- The forward functor of Proposition 2.6 d) on objects: an `ω = 0` chtouca gives the
Frobenius-fixed point `(G₀, ψ₀)` of `Bun_{𝒢,N}(S)` with `σ ∘ (φ_k ∘ ⋯ ∘ φ_1) : τG₀ ≅ G₀` (its
legs are `HeckeChain.legs`).
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def toFrobeniusFixed : Bun.WithLevel.FrobeniusFixed p 𝒢 N S frob where
  G := c.G 0
  triv := c.triv 0
  triv_proj := c.triv_proj 0
  σ := c.chainHom (Fin.last k) ≫ c.σ
  σ_base := by
    have h : ∀ j, Bun.Hom.base (c.chainHom j) = 𝟙 S := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        change Bun.Hom.base (c.chainHom j.castSucc) ≫ 𝟙 S = 𝟙 S
        rw [ih, Category.comp_id]
    change Bun.Hom.base (c.chainHom (Fin.last k)) ≫ c.σ.base = frob
    rw [h, c.σ_base, Category.id_comp]
  σ_triv := by
    have hN : ∀ j, Set.range (snd (Over.mk N.subschemeι) ((Over.pullback p).obj S)).left ⊆
        (legGraphLocus part c.leg j)ᶜ := by
      rintro j _ ⟨w, rfl⟩ hw
      obtain ⟨i, -, s, hs⟩ := Set.mem_iUnion₂.mp hw
      apply c.leg_mem i s
      have h1 := congrArg (fun f => f w)
        (Over.w (snd (Over.mk N.subschemeι) ((Over.pullback p).obj S)))
      have h2 := congrArg (fun f => f w)
        (Over.w (fst (Over.mk N.subschemeι) ((Over.pullback p).obj S)))
      simp only [Scheme.Hom.comp_apply, Over.pullback_obj_hom, Over.mk_hom] at h1 h2
      rw [Scheme.Hom.comp_apply, hs, h1, ← h2, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨_, rfl⟩
    have happ {Q Q' : Scheme.Torsor 𝒢 ((Over.pullback p).obj S)} (ψ : Q.IsoOff Q' ∅)
        {T : Over X} (y : T ⟶ (Over.pullback p).obj S) (hy)
        (z : {z : T ⟶ Q.tot // z ≫ Q.proj = y}) : (ψ.app y hy z).1 = z.1 ≫ ψ.hom := by
      obtain ⟨z, rfl⟩ := z
      exact ψ.natural z Q.proj (fun x _ => Set.notMem_empty x) hy ⟨𝟙 _, Category.id_comp _⟩
        ⟨z, rfl⟩ (Category.comp_id _).symm
    have h : ∀ j, c.triv 0 ≫ Bun.Hom.tot (c.chainHom j) = c.triv j := by
      intro j
      induction j using Fin.induction with
      | zero => exact Category.comp_id _
      | succ j ih =>
        change c.triv 0 ≫ Bun.Hom.tot (c.chainHom j.castSucc) ≫ (c.ext j).hom = _
        rw [← Category.assoc, ih, ← happ (c.ext j) _ (fun x _ => Set.notMem_empty x)
          ⟨_, c.triv_proj _⟩]
        exact (congrArg Subtype.val (c.ext_app j _ (hN j) _ _)).trans (c.φ_triv j _)
    change c.triv 0 ≫ Bun.Hom.tot (c.chainHom (Fin.last k)) ≫ c.σ.tot = _
    rw [← Category.assoc, h, c.σ_triv]

/-- The forward functor of Proposition 2.6 d) on isomorphisms.
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def Iso.toFrobeniusFixed {c c' : Chtouca.BoundZero p 𝒢 N part S frob} (f : c.Iso c') :
    c.toFrobeniusFixed.Iso c'.toFrobeniusFixed where
  hom := f.hom 0
  base_eq := f.base_eq 0
  hom_triv := f.hom_triv 0
  hom_σ := by
    have happ {Q Q' : Scheme.Torsor 𝒢 ((Over.pullback p).obj S)} (ψ : Q.IsoOff Q' ∅)
        {T : Over X} (y : T ⟶ (Over.pullback p).obj S) (hy)
        (z : {z : T ⟶ Q.tot // z ≫ Q.proj = y}) : (ψ.app y hy z).1 = z.1 ≫ ψ.hom := by
      obtain ⟨z, rfl⟩ := z
      exact ψ.natural z Q.proj (fun x _ => Set.notMem_empty x) hy ⟨𝟙 _, Category.id_comp _⟩
        ⟨z, rfl⟩ (Category.comp_id _).symm
    have hc : ∀ j, Bun.Hom.tot (c.chainHom j) ≫ Bun.Hom.tot (f.hom j) =
        Bun.Hom.tot (f.hom 0) ≫ Bun.Hom.tot (c'.chainHom j) := by
      intro j
      induction j using Fin.induction with
      | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
      | succ j ih =>
        change (Bun.Hom.tot (c.chainHom j.castSucc) ≫ (c.ext j).hom) ≫ _ =
          _ ≫ Bun.Hom.tot (c'.chainHom j.castSucc) ≫ (c'.ext j).hom
        have hw : Bun.Hom.tot (f.hom j.castSucc) ≫ (c'.G j.castSucc).proj =
            (c.G j.castSucc).proj := by
          rw [(Bun.Hom.isPullback (f.hom j.castSucc)).w, f.base_eq,
            CategoryTheory.Functor.map_id, Category.comp_id]
        have e := f.hom_ext j (c.G j.castSucc).proj (fun x _ => Set.notMem_empty x)
          ⟨𝟙 _, Category.id_comp _⟩ ⟨_, hw⟩ (Category.id_comp _).symm
        have e' := (happ (c'.ext j) _ (fun x _ => Set.notMem_empty x) ⟨_, hw⟩).symm.trans e
        rw [← Category.assoc (Bun.Hom.tot (f.hom 0)), ← ih, Category.assoc]
        exact congrArg _ e'.symm
    change (Bun.Hom.tot (c.chainHom (Fin.last k)) ≫ c.σ.tot) ≫ Bun.Hom.tot (f.hom 0) =
      Bun.Hom.tot (f.hom 0) ≫ Bun.Hom.tot (c'.chainHom (Fin.last k)) ≫ c'.σ.tot
    rw [Category.assoc, f.hom_σ, ← Category.assoc, hc, Category.assoc]

end Chtouca.BoundZero

/-- The inverse functor of Proposition 2.6 d) on objects: legs `x ∈ (X ∖ N)^I(S)` and a
Frobenius-fixed point `(G, ψ, σ)` give the `ω = 0` chtouca with `G_j = G`, `φ_j = id`.
See more: lafforgue-v-chtoucas, Proposition 2.6 d).
Catalogue: nt-def-moduli-stack-of-g-shtukas. -/
def Bun.WithLevel.FrobeniusFixed.toChtouca (P : Bun.WithLevel.FrobeniusFixed p 𝒢 N S frob)
    (x : LegsOffLevel p N S I) : Chtouca.BoundZero p 𝒢 N part S frob where
  leg i := pullback.lift (𝟙 _) (x.1 i ≫ Scheme.Opens.ι _) (by
    rw [Category.id_comp, Category.assoc, x.2 i])
  leg_fst _ := pullback.lift_fst _ _ _
  leg_mem i s := by
    rw [pullback.lift_snd, Scheme.Hom.comp_apply]; exact (x.1 i s).2
  G _ := P.G
  triv _ := P.triv
  triv_proj _ := P.triv_proj
  φ _ := Scheme.Torsor.IsoOff.refl P.G _
  φ_triv _ _ := rfl
  σ := P.σ
  σ_base := P.σ_base
  σ_triv := P.σ_triv
  ext _ := Scheme.Torsor.IsoOff.refl P.G ∅
  ext_app _ _ _ _ _ _ := rfl

/-- `G(𝒪_N) = 𝒢(N)` acts on `Cht_{N,I}^{(I₁,…,I_k)}` by `ψ_j ↦ g ∘ ψ_j` for every `j`: each level
structure (a section over `N ×_{𝔽_q} S`) is translated by `g`; legs, torsors, `φ_j`, `σ` are kept.
See more: lafforgue-v-chtoucas, Remarque 2.2 a).
Catalogue: nt-con-g-o-n-action-on-the-chtouca-stack. -/
instance Chtouca.instSMul : SMul (Over.mk N.subschemeι ⟶ 𝒢) (Chtouca p 𝒢 N part S frob) where
  smul g c :=
    { c with
      triv := fun j => (fst _ _ ≫ g) • c.triv j
      triv_proj := fun j => by
        rw [Hom.smul_def, Category.assoc, (c.G j).smul_proj, lift_snd_assoc, c.triv_proj j]
      φ_triv := fun j h => by
        rw [(c.φ j).equivariant _ h (fst _ _ ≫ g) ⟨_, c.triv_proj _⟩ _ rfl, c.φ_triv j h]
      σ_triv := by
        rw [IsModHom.map_smul, c.σ_triv, ModObj.comp_smul, whiskerLeft_fst_assoc] }

/-- The block `j` of a Hecke point: the single-block Hecke point `((x_i)_{i ∈ I_j}, G_{j-1} ⇢ G_j)`
of `Hecke_{N,I_j}^{(I_j)}`.
See more: lafforgue-v-chtoucas, p. 55, prose (before Proposition 2.9).
Catalogue: nt-con-the-morphism-from-a-chtouca-stack-to-a-product-of-single-leg. -/
def HeckeChain.block (c : HeckeChain p 𝒢 N part S) (j : Fin k) :
    HeckeChain p 𝒢 N (fun _ : part ⁻¹' {j} => (0 : Fin 1)) S where
  leg i := c.leg i.1
  leg_fst i := c.leg_fst i.1
  leg_mem i := c.leg_mem i.1
  G := Fin.cases (c.G j.castSucc) fun _ => c.G j.succ
  triv := Fin.cases (c.triv j.castSucc) fun _ => c.triv j.succ
  triv_proj := Fin.cases (c.triv_proj _) fun _ => c.triv_proj _
  φ := Fin.cases ((c.φ j).ofSubset fun _ hy => by
      obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.mp hy
      exact Set.mem_iUnion₂.mpr ⟨⟨i, hi⟩, rfl, hy⟩) fun i => i.elim0
  φ_triv := Fin.cases (fun _ => c.φ_triv j _) fun i => i.elim0

/-- `γ_{(I₁,…,I_k)} : Cht_{N,I}^{(I₁,…,I_k)} → ∏_j Hecke_{N,I_j}^{(I_j)}`: a chtouca gives the
family over `j` of its single-block Hecke points `((x_i)_{i ∈ I_j}, G_{j-1} ⇢ G_j)`.
See more: lafforgue-v-chtoucas, p. 55, prose (before Proposition 2.9).
Catalogue: nt-con-the-morphism-from-a-chtouca-stack-to-a-product-of-single-leg. -/
def Chtouca.toBlocks (c : Chtouca p 𝒢 N part S frob) :
    ∀ j : Fin k, HeckeChain p 𝒢 N (fun _ : part ⁻¹' {j} => (0 : Fin 1)) S :=
  c.toHeckeChain.block

/-- `j_{j'} = #{j | e j < j'}`: the number of fine blocks before the coarse block `j'`.
See more: lafforgue-v-chtoucas, Construction 2.7.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
def coarseStart {k' : ℕ} (e : Fin k → Fin k') (m : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin k => (e j : ℕ) < m).card

/-- `φ_b ∘ ⋯ ∘ φ_{a+1} : G_a ⇢ G_b`, a modification off the legs of the blocks `a ≤ j < b`.
See more: lafforgue-v-chtoucas, Construction 2.7.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
def HeckeChain.φBetween (c : HeckeChain p 𝒢 N part S) (a : ℕ) {b : ℕ} (hab : a ≤ b)
    (hb : b ≤ k) : (c.G ⟨a, by omega⟩).IsoOff (c.G ⟨b, by omega⟩)
      (⋃ (j : Fin k) (_ : a ≤ (j : ℕ) ∧ (j : ℕ) < b), legGraphLocus part c.leg j) :=
  Nat.leRec (motive := fun m ham => (hm : m ≤ k) → (c.G ⟨a, by omega⟩).IsoOff (c.G ⟨m, by omega⟩)
      (⋃ (j : Fin k) (_ : a ≤ (j : ℕ) ∧ (j : ℕ) < m), legGraphLocus part c.leg j))
    (fun _ => Scheme.Torsor.IsoOff.refl _ _)
    (fun m ham ih hm => ((ih (by omega)).trans (c.φ ⟨m, by omega⟩)).ofSubset
      (Set.union_subset
        (Set.iUnion₂_subset fun j hj => Set.subset_iUnion₂_of_subset j ⟨hj.1, by omega⟩ le_rfl)
        (Set.subset_iUnion₂_of_subset ⟨m, by omega⟩ ⟨ham, Nat.lt_succ_self m⟩ le_rfl)))
    hab hb

/-- `π_{(I'₁,…,I'_{k'})}` on Hecke points: for a monotone `e : Fin k → Fin k'` (the coarsening
`I'_{j'} = ⋃_{e j = j'} I_j`), keep the legs, the `(G_{j_{j'}}, ψ_{j_{j'}})` and the composite
modifications `G_{j_{j'}} ⇢ G_{j_{j'+1}}`.
See more: lafforgue-v-chtoucas, Construction 2.7.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
def HeckeChain.coarsen {k' : ℕ} (c : HeckeChain p 𝒢 N part S) (e : Fin k → Fin k')
    (he : Monotone e) : HeckeChain p 𝒢 N (e ∘ part) S where
  leg := c.leg
  leg_fst := c.leg_fst
  leg_mem := c.leg_mem
  G j' := c.G ⟨coarseStart e j',
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin k).le)⟩
  triv _ := c.triv _
  triv_proj _ := c.triv_proj _
  φ j' := (c.φBetween (coarseStart e j')
    (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => Nat.lt_succ_of_lt h'))
    ((Finset.card_filter_le _ _).trans (Finset.card_fin k).le)).ofSubset
    (Set.iUnion₂_subset fun j hj y hy => by
      obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.mp hy
      refine Set.mem_iUnion₂.mpr ⟨i, Fin.ext ?_, hy⟩
      rw [Function.comp_apply, hi]
      obtain ⟨h1, h2⟩ := hj
      have hcard : ∀ m, m ≤ k → (Finset.univ.filter fun i : Fin k => (i : ℕ) < m).card = m :=
        fun m hm => by rw [Fin.card_filter_val_lt]; omega
      rcases lt_trichotomy (e j : ℕ) j' with h | h | h
      · have := Finset.card_le_card (s := Finset.univ.filter fun i : Fin k => (i : ℕ) < j + 1)
          (t := Finset.univ.filter fun i : Fin k => (e i : ℕ) < j') fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact lt_of_le_of_lt (he (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hi))) h
        rw [hcard _ j.2] at this
        exact absurd (this.trans h1) (by omega)
      · exact h
      · have := Finset.card_le_card (s := Finset.univ.filter fun i : Fin k => (e i : ℕ) < j' + 1)
          (t := Finset.univ.filter fun i : Fin k => (i : ℕ) < j) fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact he.reflect_lt (Fin.lt_def.mpr (by omega))
        rw [hcard _ j.2.le] at this
        exact absurd (h2.trans_le this) (lt_irrefl _))
  φ_triv j' h := by
    have key : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) (h), ((c.φBetween a hab hb).app (snd _ _) h
        ⟨c.triv ⟨a, by omega⟩, c.triv_proj _⟩).1 = c.triv ⟨b, by omega⟩ := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro hb h; rw [HeckeChain.φBetween, Nat.leRec_self]; rfl
      | succ m ham ih =>
        intro hb h
        rw [HeckeChain.φBetween, Nat.leRec_succ _ _ ham]
        change ((c.φ ⟨m, by omega⟩).app _ _ ((c.φBetween a ham (by omega)).app _ _ _)).1 = _
        rw [show (c.φBetween a ham (by omega)).app _ _ ⟨c.triv ⟨a, by omega⟩, c.triv_proj _⟩ =
          ⟨c.triv ⟨m, by omega⟩, c.triv_proj _⟩ from Subtype.ext (ih (by omega) _)]
        exact c.φ_triv ⟨m, by omega⟩ _
    exact key _ _ _ _ _

/-- `σ` read between indices equal to `k` and `0`.
See more: lafforgue-v-chtoucas, Construction 2.7.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
def Chtouca.σAt (c : Chtouca p 𝒢 N part S frob) (a b : Fin (k + 1)) (ha : a = Fin.last k)
    (hb : b = 0) : {σ : Bun.Hom (⟨S, c.G a⟩ : Bun p 𝒢) ⟨S, c.G b⟩ // σ.base = frob ∧
      c.triv a ≫ σ.tot = (_ ◁ (Over.pullback p).map frob) ≫ c.triv b} := by
  subst ha hb; exact ⟨c.σ, c.σ_base, c.σ_triv⟩

/-- `π_{(I'₁,…,I'_{k'})} : Cht_{N,I}^{(I₁,…,I_k)} → Cht_{N,I}^{(I'₁,…,I'_{k'})}` for a monotone
`e : Fin k → Fin k'`: the coarsened Hecke point with the same `σ : τG₀ ≅ G_k`.
See more: lafforgue-v-chtoucas, Construction 2.7.
Catalogue: nt-con-partition-coarsening-forgetful-morphism-and-the-morphism-i-n. -/
def Chtouca.coarsen {k' : ℕ} (c : Chtouca p 𝒢 N part S frob) (e : Fin k → Fin k')
    (he : Monotone e) : Chtouca p 𝒢 N (e ∘ part) S frob :=
  let s := c.σAt ⟨coarseStart e (Fin.last k'),
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin k).le)⟩
    ⟨coarseStart e (0 : Fin (k' + 1)),
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin k).le)⟩
    (Fin.ext (by
      simp only [Fin.val_last, coarseStart]
      rw [Finset.filter_true_of_mem fun j _ => (e j).2, Finset.card_univ, Fintype.card_fin]))
    (Fin.ext (by
      simp only [coarseStart, Fin.val_zero, Nat.not_lt_zero, Finset.filter_false,
        Finset.card_empty]))
  { c.toHeckeChain.coarsen e he with
    σ := s.1
    σ_base := s.2.1
    σ_triv := s.2.2 }

/-- Non-split `G` (§12.3.2): for a parahoric model `M` of `G` over `X`, reductive over `U`, the
chtoucas for the group scheme `M.grp.X` whose legs lie in `U ∖ N` (the source's `X ∖ N̂`).
See more: lafforgue-v-chtoucas, §12.3.2, unnumbered, p. 159, prose.
Catalogue: nt-def-moduli-stack-of-g-shtukas-2. -/
def ParahoricModel.Chtouca [IrreducibleSpace X] {G : Over (Spec (X.residueField (genericPoint X)))}
    [GrpObj G] {IsParahoric : ∀ (x : X) (H : Over (Spec (X.presheaf.stalk x))) [GrpObj H], Prop}
    (M : ParahoricModel X G IsParahoric) (p : X ⟶ S₀) (N : X.IdealSheafData) (part : I → Fin k)
    (S : Over S₀) (frob : S ⟶ S) :=
  {c : AlgebraicGeometry.Chtouca p M.grp.X N part S frob //
    ∀ i, Set.range (c.leg i ≫ pullback.snd S.hom p) ⊆ M.reductiveLocus}

/-- The base morphism `Frob_{I₁} : (X ∖ N)^I → (X ∖ N)^I` of the partial Frobenius, on `S`-points:
`x'_i = Frob(x_i) = x_i ∘ Frob_S` for `i ∈ I₁` and `x'_i = x_i` otherwise (formula (3.1)).
See more: lafforgue-v-chtoucas, p. 62, prose (preceding Lemme 3.1).
Catalogue: nt-con-partial-frobenius-morphism. -/
def partialFrobeniusLegs (frob : S ⟶ S) (I₁ : Set I) [DecidablePred (· ∈ I₁)]
    (x : I → (S.left ⟶ X)) : I → (S.left ⟶ X) :=
  fun i => if i ∈ I₁ then frob.left ≫ x i else x i

end AlgebraicGeometry
