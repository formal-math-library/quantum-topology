import Canon.AlgebraicGeometry.Spectral.AffineLine
import Canon.AlgebraicTopology.Quasicategory.LeftFibration

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial TypeCat

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)" => nerve (AsSmall.{u} FinBasedSet.Skel)

namespace FinBasedSet

/-- The smash `⟨m⟩ ∧ ⟨n⟩ = ⟨mn⟩` of finite pointed sets on the skeleton of `Fin∗`. The pair
`(i, j)` is `finProdFinEquiv (i, j)`. On maps, `(f ∧ g)(i, j) = (f i, g j)`, or `∗` if either
is `∗`.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def smashSkel : Skel × Skel ⥤ Skel where
  obj P := Nat.mul P.1 P.2
  map {P P'} f := InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => Option.bind x fun k =>
    (f.1.hom.hom.toFun (some (finProdFinEquiv.symm k).1)).bind fun a =>
      (f.2.hom.hom.toFun (some (finProdFinEquiv.symm k).2)).map fun b =>
        (finProdFinEquiv (m := P'.1) (n := P'.2) (a, b) : Fin (Nat.mul P'.1 P'.2)), rfl⟩)
  map_id _ := InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => by
    rcases x with _ | k
    · rfl
    · exact congrArg some (finProdFinEquiv.apply_symm_apply k))))
  map_comp {P P' P''} f g := InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext
    (funext fun x => by
      have h1 : g.1.hom.hom.toFun none = none := g.1.hom.hom.map_point
      have h2 : g.2.hom.hom.toFun none = none := g.2.hom.hom.map_point
      rcases x with _ | k
      · rfl
      · obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := P.1) (n := P.2)).surjective k
        change Option.bind (g.1.hom.hom.toFun (f.1.hom.hom.toFun _)) (fun a => Option.map _
          (g.2.hom.hom.toFun (f.2.hom.hom.toFun _))) =
            Option.bind (Option.bind (f.1.hom.hom.toFun _) _) _
        simp only [Equiv.symm_apply_apply]
        rcases f.1.hom.hom.toFun (some i) with _ | a
        · show Option.bind (g.1.hom.hom.toFun none) _ = none
          rw [h1]; rfl
        · rcases f.2.hom.hom.toFun (some j) with _ | b
          · show Option.bind _ (fun _ => Option.map _ (g.2.hom.hom.toFun none)) = none
            rw [h2]; cases g.1.hom.hom.toFun (some a) <;> rfl
          · show Option.bind (g.1.hom.hom.toFun (some a)) _ = Option.bind
              (g.1.hom.hom.toFun (some (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1)) _
            rw [Equiv.symm_apply_apply])))

/-- The Segal cone of `⟨n⟩`: the inert maps `ρⁱ : ⟨n⟩ → ⟨1⟩`, `i < n`, as a functor from the
category with an initial object `⋆ ↦ ⟨n⟩` under `n` objects `i ↦ ⟨1⟩`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def segalCone (n : ℕ) : WithInitial (Discrete (Fin n)) ⥤ Skel :=
  WithInitial.lift (Discrete.functor fun _ => (show Skel from (1 : ℕ))) (fun i => rho n i.as)
    (by rintro ⟨x⟩ ⟨y⟩ ⟨⟨⟨⟩⟩⟩
        simp only [Discrete.functor_obj_eq_as, Discrete.id_def', Discrete.functor_map_id,
          Category.comp_id])

end FinBasedSet

namespace SSet

/-- `N(∧) : N(Fin∗) × N(Fin∗) ⟶ N(Fin∗)`, the nerve of the smash product of finite pointed sets.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def finPointedSmash : N(Fin∗) ⊗ N(Fin∗) ⟶ N(Fin∗) where
  app _ := ↾fun x => x.1.prod' x.2 ⋙ (AsSmall.down.prod AsSmall.down) ⋙ FinBasedSet.smashSkel ⋙
    AsSmall.up
  naturality _ _ _ := rfl

/-- The Segal cone `N(⋆ ◁ n) ⟶ N(Fin∗)` of `⟨n⟩`, the nerve of `FinBasedSet.segalCone n`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def segalConeNerve (n : ℕ) : nerve (AsSmall.{u} (WithInitial (Discrete (Fin n)))) ⟶ N(Fin∗) :=
  nerveMap (AsSmall.down ⋙ FinBasedSet.segalCone n ⋙ AsSmall.up)

/-- The `n` legs `N(n) ⟶ N(⋆ ◁ n)` of the Segal cone (its vertices other than `⋆`).
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def segalLegs (n : ℕ) : nerve (AsSmall.{u} (Discrete (Fin n))) ⟶
    nerve (AsSmall.{u} (WithInitial (Discrete (Fin n)))) :=
  nerveMap (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up)

variable {Q Q' T T' T'' S : SSet.{u}}

/-- The space of sections of `X : T ⟶ Q × N(Fin∗)` over `c : K ⟶ N(Fin∗)`, fibred over `Q`: over
`q`, the maps `K ⟶ T` lying over `(q, c)`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
abbrev sectionSpace (X : T ⟶ Q ⊗ N(Fin∗)) {K : SSet.{u}} (c : K ⟶ N(Fin∗)) : SSet.{u} :=
  pullback ((ihom K).map X) (curry (lift (snd K Q) (fst K Q ≫ c)))

/-- The projection of `sectionSpace X c` to `Q`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def sectionSpaceProj (X : T ⟶ Q ⊗ N(Fin∗)) {K : SSet.{u}} (c : K ⟶ N(Fin∗)) :
    sectionSpace X c ⟶ Q :=
  pullback.snd _ _

/-- Restriction of sections along `i : K' ⟶ K`, over `Q`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def sectionRestrict (X : T ⟶ Q ⊗ N(Fin∗)) {K K' : SSet.{u}} (i : K' ⟶ K) (c : K ⟶ N(Fin∗)) :
    sectionSpace X c ⟶ sectionSpace X (i ≫ c) :=
  pullback.lift (pullback.fst _ _ ≫ (pre i).app T) (pullback.snd _ _) (by
    rw [Category.assoc, ← (pre i).naturality, ← Category.assoc, pullback.condition,
      Category.assoc]
    congr 1
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_pre, uncurry_curry, ← Category.assoc,
      whisker_exchange, Category.assoc, whiskerLeft_curry_ihom_ev_app, comp_lift,
      whiskerRight_snd, whiskerRight_fst_assoc])

/-- `X : T ⟶ Q × N(Fin∗)` is a *`CMon`-valued functor* `Q → CMon` in unstraightened form: a left
fibration (a functor `Q × Fin∗ → S`) whose fibres over each `q` satisfy the Segal condition. For
every `n`, restricting sections over the Segal cone `ρⁱ : ⟨n⟩ → ⟨1⟩` to its `n` legs is an
equivalence over `Q`, i.e. `X(q)⟨n⟩ ≃ X(q)⟨1⟩ⁿ` through the `ρⁱ` (for `n = 0`, `X(q)⟨0⟩ ≃ ∗`).
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def IsCMonValued (X : T ⟶ Q ⊗ N(Fin∗)) : Prop :=
  leftFibrations X ∧ ∀ n : ℕ, IsFiberHomotopyEquiv (sectionSpaceProj X (segalConeNerve n))
    (sectionSpaceProj X (segalLegs n ≫ segalConeNerve n))
    (sectionRestrict X (segalLegs n) (segalConeNerve n))

/-- The total space `T ×_Q T'` over which a pairing of `X, Y : Q → CMon` is defined.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
abbrev pairingSource (X : T ⟶ Q ⊗ N(Fin∗)) (Y : T' ⟶ Q ⊗ N(Fin∗)) : SSet.{u} :=
  pullback (X ≫ fst _ _) (Y ≫ fst _ _)

/-- The base of a pairing: `X(A)⟨m⟩ × Y(A)⟨n⟩` lies over `(A, ⟨m⟩ ∧ ⟨n⟩)`.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
def pairingBase (X : T ⟶ Q ⊗ N(Fin∗)) (Y : T' ⟶ Q ⊗ N(Fin∗)) :
    pairingSource X Y ⟶ Q ⊗ N(Fin∗) :=
  lift (pullback.fst _ _ ≫ X ≫ fst _ _)
    (lift (pullback.fst _ _ ≫ X ≫ snd _ _) (pullback.snd _ _ ≫ Y ≫ snd _ _) ≫ finPointedSmash)

/-- A *pairing* `X ^ Y → Z` of `CMon`-valued functors on `Q`: maps
`X(A)⟨m⟩ × Y(A)⟨n⟩ → Z(A)⟨m ∧ n⟩`, natural in `(A, m, n)`.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
structure CMonPairing (X : T ⟶ Q ⊗ N(Fin∗)) (Y : T' ⟶ Q ⊗ N(Fin∗)) (Z : T'' ⟶ Q ⊗ N(Fin∗)) where
  /-- The map of total spaces. -/
  map : pairingSource X Y ⟶ T''
  /-- `map` lies over `(A, m ∧ n)`: it carries `X(A)⟨m⟩ × Y(A)⟨n⟩` into `Z(A)⟨m ∧ n⟩`. -/
  map_proj : map ≫ Z = pairingBase X Y

/-- `f ≃ g` by a homotopy `S × Δ¹ → T` lying over `π` (constant in the base).
See more: Lurie, Elliptic Cohomology I, Construction 3.7.1 (Cartier Duality).
Catalogue: ht-con-cartier-duality-4. -/
def HomotopicOver {B : SSet.{u}} (π : T ⟶ B) (f g : S ⟶ T) : Prop :=
  ∃ H : Homotopy f g, H.h ≫ π = fst _ _ ≫ f ≫ π

/-- The smash product `X ^ Y` in `Fun(Q, CMon)`: a `CMon`-valued functor with a pairing
`X ^ Y → X ^ Y` through which every pairing `X ^ Y → Z` into a `CMon`-valued `Z` factors,
uniquely up to homotopy over `Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
structure CMonSmashProduct (X : T ⟶ Q ⊗ N(Fin∗)) (Y : T' ⟶ Q ⊗ N(Fin∗)) where
  /-- The total space of `X ^ Y`. -/
  total : SSet.{u}
  /-- The projection `X ^ Y : total ⟶ Q × N(Fin∗)`. -/
  proj : total ⟶ Q ⊗ N(Fin∗)
  /-- `X ^ Y` is `CMon`-valued. -/
  proj_isCMonValued : IsCMonValued proj
  /-- The universal pairing `X ^ Y → X ^ Y`. -/
  pairing : CMonPairing X Y proj
  /-- Every pairing `ν : X ^ Y → Z` into a `CMon`-valued `Z` is, up to homotopy over `Z`, the
  universal pairing followed by a map `f : X ^ Y ⟶ Z` over `Q × N(Fin∗)`. -/
  exists_factor {T'' : SSet.{u}} (Z : T'' ⟶ Q ⊗ N(Fin∗)) (hZ : IsCMonValued Z)
    (ν : CMonPairing X Y Z) :
    ∃ f : total ⟶ T'', f ≫ Z = proj ∧ HomotopicOver Z (pairing.map ≫ f) ν.map
  /-- Two maps `X ^ Y ⟶ Z` over `Q × N(Fin∗)` that agree, up to homotopy over `Z`, after the
  universal pairing are homotopic over `Z`. -/
  unique {T'' : SSet.{u}} (Z : T'' ⟶ Q ⊗ N(Fin∗)) (hZ : IsCMonValued Z) (f g : total ⟶ T'')
    (hf : f ≫ Z = proj) (hg : g ≫ Z = proj)
    (h : HomotopicOver Z (pairing.map ≫ f) (pairing.map ≫ g)) : HomotopicOver Z f g

variable {X : T ⟶ Q ⊗ N(Fin∗)} {Y : T' ⟶ Q ⊗ N(Fin∗)} {Z : T'' ⟶ Q ⊗ N(Fin∗)}

/-- `X ^ f : X ×_Q W ⟶ X ×_Q Y` for `f : W ⟶ Y` over `Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, §3.8, unnumbered, p. 53-54 (before Proposition 3.8.5).
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
def pairingMapRight (X : T ⟶ Q ⊗ N(Fin∗)) {W : S ⟶ Q ⊗ N(Fin∗)} (f : S ⟶ T') (hf : f ≫ Y = W) :
    pairingSource X W ⟶ pairingSource X Y :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f)
    (by rw [pullback.condition, Category.assoc, reassoc_of% hf])

/-- `f ^ Y : W ×_Q Y ⟶ X ×_Q Y` for `f : W ⟶ X` over `Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, §3.8, unnumbered, p. 53-54 (before Proposition 3.8.5).
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
def pairingMapLeft (Y : T' ⟶ Q ⊗ N(Fin∗)) {W : S ⟶ Q ⊗ N(Fin∗)} (f : S ⟶ T) (hf : f ≫ X = W) :
    pairingSource W Y ⟶ pairingSource X Y :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, reassoc_of% hf, pullback.condition])

/-- The pairing `μ ∘ (X ^ f) : X ^ W → Z` for `f : W ⟶ Y` over `Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, §3.8, unnumbered, p. 53-54 (before Proposition 3.8.5).
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
def CMonPairing.precompRight (μ : CMonPairing X Y Z) {W : S ⟶ Q ⊗ N(Fin∗)} (f : S ⟶ T')
    (hf : f ≫ Y = W) : CMonPairing X W Z where
  map := pairingMapRight X f hf ≫ μ.map
  map_proj := by
    subst hf
    rw [Category.assoc, μ.map_proj]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [pairingBase, pairingMapRight, Category.assoc, lift_fst]
      erw [pullback.lift_fst_assoc]
    · simp only [pairingBase, pairingMapRight, Category.assoc, lift_snd, comp_lift_assoc]
      erw [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      simp only [Category.assoc]

/-- `μ : X ^ Y → Z` exhibits `Y` as the `Z`-dual of `X` (the *Cartier dual* for `Z = A¹`): every
pairing `X ^ W → Z` with `W` `CMon`-valued is `μ ∘ (X ^ f)` for an `f : W → Y`, unique up to
homotopy.
See more: Lurie, Elliptic Cohomology I, §3.8, unnumbered, p. 53-54 (before Proposition 3.8.5).
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
def CMonPairing.ExhibitsRightDual (μ : CMonPairing X Y Z) : Prop :=
  ∀ {S : SSet.{u}} (W : S ⟶ Q ⊗ N(Fin∗)), IsCMonValued W →
    (∀ ν : CMonPairing X W Z, ∃ (f : S ⟶ T') (hf : f ≫ Y = W),
      HomotopicOver Z (pairingMapRight X f hf ≫ μ.map) ν.map) ∧
    ∀ (f g : S ⟶ T') (hf : f ≫ Y = W) (hg : g ≫ Y = W),
      HomotopicOver Z (pairingMapRight X f hf ≫ μ.map) (pairingMapRight X g hg ≫ μ.map) →
        HomotopicOver Y f g

/-- `μ : X ^ Y → Z` exhibits `X` as the `Z`-dual of `Y` (the Cartier dual for `Z = A¹`): every
pairing `W ^ Y → Z` with `W` `CMon`-valued is `μ ∘ (f ^ Y)` for an `f : W → X`, unique up to
homotopy.
See more: Lurie, Elliptic Cohomology I, §3.8, unnumbered, p. 53-54 (before Proposition 3.8.5).
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
def CMonPairing.ExhibitsLeftDual (μ : CMonPairing X Y Z) : Prop :=
  ∀ {S : SSet.{u}} (W : S ⟶ Q ⊗ N(Fin∗)), IsCMonValued W →
    (∀ ν : CMonPairing W Y Z, ∃ (f : S ⟶ T) (hf : f ≫ X = W),
      HomotopicOver Z (pairingMapLeft Y f hf ≫ μ.map) ν.map) ∧
    ∀ (f g : S ⟶ T) (hf : f ≫ X = W) (hg : g ≫ X = W),
      HomotopicOver Z (pairingMapLeft Y f hf ≫ μ.map) (pairingMapLeft Y g hg ≫ μ.map) →
        HomotopicOver X f g

/-- `G^* X = X ∘ G : Q' → CMon`, the pullback of `X` along `G × id : Q' × N(Fin∗) ⟶ Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, Notation 3.7.4.
Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
def restrictCMon (G : Q' ⟶ Q) (X : T ⟶ Q ⊗ N(Fin∗)) : pullback X (G ▷ N(Fin∗)) ⟶ Q' ⊗ N(Fin∗) :=
  pullback.snd _ _

/-- `G^* ψ : G^* X ⟶ G^* X'` for a map `ψ : X ⟶ X'` over `Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, Notation 3.7.4.
Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
def restrictCMonMap (G : Q' ⟶ Q) {X : T ⟶ Q ⊗ N(Fin∗)} {X' : T' ⟶ Q ⊗ N(Fin∗)} (ψ : T ⟶ T')
    (hψ : ψ ≫ X' = X) : pullback X (G ▷ N(Fin∗)) ⟶ pullback X' (G ▷ N(Fin∗)) :=
  pullback.lift (pullback.fst _ _ ≫ ψ) (pullback.snd _ _)
    (by rw [Category.assoc, hψ, pullback.condition])

/-- `G_! Y`, the left Kan extension in `CMon` of `Y : Q' → CMon` along `G : Q' ⟶ Q`: a
`CMon`-valued functor with a unit `Y → G^* G_! Y` through which every `Y → G^* X` with `X`
`CMon`-valued factors, uniquely up to homotopy over `Q × N(Fin∗)` (`G_! ⊣ G^*`).
See more: Lurie, Elliptic Cohomology I, Notation 3.7.4.
Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
structure CMonLeftKanExtension (G : Q' ⟶ Q) (Y : T ⟶ Q' ⊗ N(Fin∗)) where
  /-- The total space of `G_! Y`. -/
  total : SSet.{u}
  /-- The projection `G_! Y : total ⟶ Q × N(Fin∗)`. -/
  proj : total ⟶ Q ⊗ N(Fin∗)
  /-- `G_! Y` is `CMon`-valued. -/
  proj_isCMonValued : IsCMonValued proj
  /-- The unit `Y → G^* G_! Y` of total spaces. -/
  unit : T ⟶ pullback proj (G ▷ N(Fin∗))
  /-- The unit lies over `Q' × N(Fin∗)`. -/
  unit_proj : unit ≫ restrictCMon G proj = Y
  /-- Every `φ : Y → G^* X` over `Q' × N(Fin∗)` with `X` `CMon`-valued is, up to homotopy over
  `G^* X`, the unit followed by `G^* ψ` for a map `ψ : G_! Y ⟶ X` over `Q × N(Fin∗)`. -/
  exists_factor {S : SSet.{u}} (X : S ⟶ Q ⊗ N(Fin∗)) (hX : IsCMonValued X)
    (φ : T ⟶ pullback X (G ▷ N(Fin∗))) (hφ : φ ≫ restrictCMon G X = Y) :
    ∃ (ψ : total ⟶ S) (hψ : ψ ≫ X = proj),
      HomotopicOver (restrictCMon G X) (unit ≫ restrictCMonMap G ψ hψ) φ
  /-- Two maps `G_! Y ⟶ X` over `Q × N(Fin∗)` that agree, up to homotopy over `G^* X`, after the
  unit are homotopic over `X`. -/
  unique {S : SSet.{u}} (X : S ⟶ Q ⊗ N(Fin∗)) (hX : IsCMonValued X) (ψ ψ' : total ⟶ S)
    (hψ : ψ ≫ X = proj) (hψ' : ψ' ≫ X = proj)
    (h : HomotopicOver (restrictCMon G X) (unit ≫ restrictCMonMap G ψ hψ)
      (unit ≫ restrictCMonMap G ψ' hψ')) : HomotopicOver X ψ ψ'

/-- `G^*X ^ G^*Y ⟶ X ^ Y`: the pairing source of the restrictions maps to that of `X` and `Y`.
See more: Lurie, Elliptic Cohomology I, Notation 3.7.4.
Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
def pairingSourceRestrict (G : Q' ⟶ Q) (X : T ⟶ Q ⊗ N(Fin∗)) (Y : T' ⟶ Q ⊗ N(Fin∗)) :
    pairingSource (restrictCMon G X) (restrictCMon G Y) ⟶ pairingSource X Y :=
  pullback.map _ _ _ _ (pullback.fst _ _) (pullback.fst _ _) G
    (by simp only [restrictCMon, Category.assoc, pullback.condition_assoc, whiskerRight_fst])
    (by simp only [restrictCMon, Category.assoc, pullback.condition_assoc, whiskerRight_fst])

/-- `G^* μ : G^*X ^ G^*Y → G^*Z` for a pairing `μ : X ^ Y → Z` (`G^*` is symmetric monoidal).
See more: Lurie, Elliptic Cohomology I, Notation 3.7.4.
Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
def CMonPairing.restrict (G : Q' ⟶ Q) (μ : CMonPairing X Y Z) :
    CMonPairing (restrictCMon G X) (restrictCMon G Y) (restrictCMon G Z) where
  map := pullback.lift (pairingSourceRestrict G X Y ≫ μ.map) (pairingBase _ _) (by
    rw [Category.assoc, μ.map_proj]
    dsimp only [pairingSourceRestrict, pullback.map]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [pairingBase, restrictCMon, Category.assoc, lift_fst, whiskerRight_fst,
        lift_fst_assoc]
      erw [pullback.lift_fst_assoc]
      simp only [Category.assoc, pullback.condition_assoc, whiskerRight_fst]
    · simp only [pairingBase, restrictCMon, Category.assoc, lift_snd, whiskerRight_snd,
        comp_lift_assoc]
      erw [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      simp only [Category.assoc, pullback.condition_assoc, whiskerRight_snd])
  map_proj := pullback.lift_snd _ _ _

/-- `β : G_!(G^*X ^ Y) → X ^ G_!Y` is the *projection comparison* of Notation 3.7.4: it lies over
`Q × N(Fin∗)`, and its adjoint `G^*X ^ Y → G^*(X ^ G_!Y)` (through the unit of `G_!`) is, up to
homotopy, `G^*X ^ Y → G^*X ^ G^*G_!Y → G^*(X ^ G_!Y)` (unit of `G_! Y`, then `G^*` of the
pairing of `X ^ G_!Y`). Here `P = G^*X ^ Y`, `L = G_!P`, `L' = G_!Y` and `P' = X ^ L'`.
See more: Lurie, Elliptic Cohomology I, Notation 3.7.4.
Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
def IsProjectionComparison {G : Q' ⟶ Q} {X : T ⟶ Q ⊗ N(Fin∗)} {Y : T' ⟶ Q' ⊗ N(Fin∗)}
    (P : CMonSmashProduct (restrictCMon G X) Y) (L : CMonLeftKanExtension G P.proj)
    (L' : CMonLeftKanExtension G Y) (P' : CMonSmashProduct X L'.proj) (β : L.total ⟶ P'.total) :
    Prop :=
  ∃ hβ : β ≫ P'.proj = L.proj, HomotopicOver (restrictCMon G P'.proj)
    (P.pairing.map ≫ L.unit ≫ restrictCMonMap G β hβ)
    ((P'.pairing.restrict G).precompRight L'.unit L'.unit_proj).map

/-- The *base change* `X_A : CAlg(C)_{A/} → CMon` of `X`: `X` restricted along the forgetful
`Q_{A/} ⟶ Q` (target of the edge), so `X_A(A → B) = X(B)`.
See more: Lurie, Elliptic Cohomology I, Example 3.7.7.
Catalogue: ht-con-base-change-of-a-cmon-valued-functor-along-a-commutative-alg. -/
def baseChangeCMon (X : T ⟶ Q ⊗ N(Fin∗)) (A : Q _⦋0⦌) :
    pullback X (corepresented Q A ▷ N(Fin∗)) ⟶ underSpace Q A ⊗ N(Fin∗) :=
  restrictCMon (corepresented Q A) X

variable {E : SSet.{u}} (r : E ⟶ N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)
  (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a})

/-- The *Cartier dual* `D(X)` of `X : CAlg(C) → CMon`, a `CMon`-valued functor with
`α : X ^ D(X) → A¹` such that `Map(W, D(X)) → Map(X ^ W, A¹)`, `f ↦ α ∘ (X ^ f)`, is an
equivalence for every `CMon`-valued `W`.
See more: Lurie, Elliptic Cohomology I, Construction 3.7.1 (Cartier Duality).
Catalogue: ht-con-cartier-duality-4. -/
structure CartierDual (X : T ⟶ commAlgebras r ⊗ N(Fin∗)) where
  /-- The total space of `D(X)`. -/
  total : SSet.{u}
  /-- The projection `D(X) : total ⟶ CAlg(C) × N(Fin∗)`. -/
  proj : total ⟶ commAlgebras r ⊗ N(Fin∗)
  /-- `D(X)` is `CMon`-valued. -/
  proj_isCMonValued : IsCMonValued proj
  /-- The pairing `α : X ^ D(X) → A¹`. -/
  pairing : CMonPairing X proj (affineLine r u)
  /-- `α` exhibits `D(X)` as the `A¹`-dual of `X`: every pairing `X ^ W → A¹` with `W`
  `CMon`-valued is `α ∘ (X ^ f)` up to homotopy, for an `f : W → D(X)` unique up to homotopy. -/
  isDual : pairing.ExhibitsRightDual

end SSet
