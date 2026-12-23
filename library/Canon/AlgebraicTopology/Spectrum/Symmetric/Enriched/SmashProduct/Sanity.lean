import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Induction
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

omit [HasZeroMorphisms C] in
/-- Post-whiskering a family of `j`-simplices of `C(x, y)` by `f : y ⟶ z` is composition
with `f` in `C_j`.
Catalogue: ht-def-bimorphism-3. -/
theorem level_comp_whisker {S : SSet.{v}} {x y z : C} (g : S ⟶ (x ⟶[SSet.{v}] y)) (f : y ⟶ z)
    (j : SimplexCategoryᵒᵖ) (a : S.obj j) :
    levelHom (C := C) ((g ≫ eHomWhiskerLeft SSet.{v} x f).app j a) =
      levelHom (C := C) (g.app j a) ≫ (toLevel C j).map f := rfl

/-- The zero vertex of `C(x, y)` whiskered by `f` is the zero vertex of `C(x, z)`.
Catalogue: ht-def-bimorphism-3. -/
theorem zero_whisker (x : C) {y z : C} (f : y ⟶ z) :
    eHomEquiv SSet.{v} (0 : x ⟶ y) ≫ eHomWhiskerLeft SSet.{v} x f = eHomEquiv SSet.{v} 0 := by
  rw [← zero_comp (X := x) (f := f)]
  ext j u
  exact ((toLevel C j).map_comp 0 f).symm

/-- The structure-map square of a morphism of spectra in `C`, read in `C_j`.
Catalogue: ht-def-bimorphism-3. -/
theorem hom_σ_level {Y Z : SymmetricSpectrum C} (F : Y ⟶ Z) (n : ℕ) (j : SimplexCategoryᵒᵖ)
    (t : (Δ[1] : SSet.{v}).obj j) :
    levelHom (C := C) ((Y.σ n).app j t) ≫ (toLevel C j).map (Hom.app F (n + 1)) =
      (toLevel C j).map (Hom.app F n) ≫ levelHom (C := C) ((Z.σ n).app j t) :=
  congrArg (fun g => g.app j t) (Hom.σ F n)

/-- The `Σ`-action square of a morphism of spectra in `C`, read in `C_j`.
Catalogue: ht-def-bimorphism-3. -/
theorem act_level {Z Z' : SymmetricSpectrum C} (F : Z ⟶ Z') (n : ℕ) (π : Equiv.Perm (Fin n))
    (j : SimplexCategoryᵒᵖ) :
    (toLevel C j).map (Z.act n π).hom ≫ (toLevel C j).map (Hom.app F n) =
      (toLevel C j).map (Hom.app F n) ≫ (toLevel C j).map (Z'.act n π).hom := by
  rw [← Functor.map_comp, Hom.act F, Functor.map_comp]

/-- An equivariance square in `C_j` pushed forward along `F : Z ⟶ Z'`.
Catalogue: ht-def-bimorphism-3. -/
theorem push_equiv {x y : C} {Z Z' : SymmetricSpectrum C} (F : Z ⟶ Z') {k : ℕ}
    {π : Equiv.Perm (Fin k)} {j : SimplexCategoryᵒᵖ} {U : Quiver.Hom (V := EnrichedLevel C j) x y}
    {e' : Quiver.Hom (V := EnrichedLevel C j) y (Z.X k)}
    {e : Quiver.Hom (V := EnrichedLevel C j) x (Z.X k)}
    (h : U ≫ e' = e ≫ (toLevel C j).map (Z.act k π).hom) :
    U ≫ e' ≫ (toLevel C j).map (Hom.app F k) =
      (e ≫ (toLevel C j).map (Hom.app F k)) ≫ (toLevel C j).map (Z'.act k π).hom :=
  (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans <|
    (congrArg (· ≫ (toLevel C j).map (Hom.app F k)) h).trans <|
    (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans <|
    (congrArg (e ≫ ·) (act_level F k π j)).trans
    (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm

/-- A structure-map square `e₁ = e ≫ σ` in `C_j` pushed forward along `F : Z ⟶ Z'`.
Catalogue: ht-def-bimorphism-3. -/
theorem push_σ {x : C} {Z Z' : SymmetricSpectrum C} (F : Z ⟶ Z') (n : ℕ) (j : SimplexCategoryᵒᵖ)
    (t : (Δ[1] : SSet.{v}).obj j) {e : Quiver.Hom (V := EnrichedLevel C j) x (Z.X n)}
    {e₁ : Quiver.Hom (V := EnrichedLevel C j) x (Z.X (n + 1))}
    (h : e₁ = e ≫ levelHom (C := C) ((Z.σ n).app j t)) :
    e₁ ≫ (toLevel C j).map (Hom.app F (n + 1)) =
      (e ≫ (toLevel C j).map (Hom.app F n)) ≫ levelHom (C := C) ((Z'.σ n).app j t) :=
  (congrArg (· ≫ (toLevel C j).map (Hom.app F (n + 1))) h).trans <|
    (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans <|
    (congrArg (e ≫ ·) (hom_σ_level F n j t)).trans
    (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm

/-- A square `e ≫ σ = u ≫ e₁ ≫ π` in `C_j` pushed forward along `F : Z ⟶ Z'`.
Catalogue: ht-def-bimorphism-3. -/
theorem push_σ_left {x w : C} {Z Z' : SymmetricSpectrum C} (F : Z ⟶ Z') (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (j : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj j)
    {e : Quiver.Hom (V := EnrichedLevel C j) x (Z.X n)}
    {u : Quiver.Hom (V := EnrichedLevel C j) x w}
    {e₁ : Quiver.Hom (V := EnrichedLevel C j) w (Z.X (n + 1))}
    (h : e ≫ levelHom (C := C) ((Z.σ n).app j t) =
      u ≫ e₁ ≫ (toLevel C j).map (Z.act (n + 1) π).hom) :
    (e ≫ (toLevel C j).map (Hom.app F n)) ≫ levelHom (C := C) ((Z'.σ n).app j t) =
      u ≫ (e₁ ≫ (toLevel C j).map (Hom.app F (n + 1))) ≫
        (toLevel C j).map (Z'.act (n + 1) π).hom :=
  (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans <|
    (congrArg (e ≫ ·) (hom_σ_level F n j t).symm).trans <|
    (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans <|
    (congrArg (· ≫ (toLevel C j).map (Hom.app F (n + 1))) h).trans <|
    (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans <|
    congrArg (u ≫ ·) ((Category.assoc (obj := EnrichedLevel C j) _ _ _).trans <|
      (congrArg (e₁ ≫ ·) (act_level F (n + 1) π j)).trans
      (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm)

/-- A bimorphism pushed forward along `F : Z ⟶ Z'`, `b ↦ F ∘ b`.
Catalogue: ht-def-bimorphism-3. -/
def bimComp {X Z Z' : SymmetricSpectrum C} {A : SSet.SymmetricSpectrum.{v}}
    (β : Bimorphism X A Z) (F : Z ⟶ Z') : Bimorphism X A Z' where
  b p q k h := β.b p q k h ≫ eHomWhiskerLeft SSet.{v} (X.X p) (Hom.app F k)
  base p q k h := by
    rw [← Category.assoc, β.base]
    exact zero_whisker _ _
  equivariant p q k h γ τ j a := by
    have := push_equiv F (β.equivariant p q k h γ τ j a)
    exact this
  σ_right p q j a t := by
    have := push_σ F (p + q) j t (β.σ_right p q j a t)
    exact this
  σ_left p q j a t := by
    have := push_σ_left F (p + q) _ j t (β.σ_left p q j a t)
    exact this

/-- A left twisted pairing pushed forward along `F : Z ⟶ Z'`.
Catalogue: ht-con-twisted-smash-product. -/
def leftComp {m : ℕ} {L : Action C (Equiv.Perm (Fin m))} {A : SSet.SymmetricSpectrum.{v}}
    {Z Z' : SymmetricSpectrum C} (β : LeftTwistedPairing m L A Z) (F : Z ⟶ Z') :
    LeftTwistedPairing m L A Z' where
  f n := β.f n ≫ eHomWhiskerLeft SSet.{v} L.V (Hom.app F (m + n))
  base n := by
    rw [← Category.assoc, β.base]
    exact zero_whisker _ _
  equivariant n γ τ j a := by
    have := push_equiv F (β.equivariant n γ τ j a)
    exact this
  σ n j a t := by
    have := push_σ F (m + n) j t (β.σ n j a t)
    exact this

/-- A right twisted pairing pushed forward along `F : Z ⟶ Z'`.
Catalogue: ht-con-twisted-smash-product. -/
def rightComp {m : ℕ} {X Z Z' : SymmetricSpectrum C}
    {L : Action PointedSSet.{v} (Equiv.Perm (Fin m))} (β : RightTwistedPairing m X L Z)
    (F : Z ⟶ Z') : RightTwistedPairing m X L Z' where
  f n k h := β.f n k h ≫ eHomWhiskerLeft SSet.{v} (X.X n) (Hom.app F k)
  base n k h := by
    rw [← Category.assoc, β.base]
    exact zero_whisker _ _
  equivariant n k h γ τ j l := by
    have := push_equiv F (β.equivariant n k h γ τ j l)
    exact this
  σ n j l t := by
    have := push_σ_left F (n + m) _ j t (β.σ n j l t)
    exact this

/-- Degenerate case: a bimorphism `(X, ∗) → Z` out of the trivial spectrum of simplicial sets is
unique (every `b_{p,q} : Xₚ ∧ ∗ → Z_{p+q}` is the zero map).
Catalogue: ht-def-bimorphism-3. -/
theorem bimorphism_trivial_subsingleton (X Z : SymmetricSpectrum C) :
    Subsingleton (Bimorphism X SSet.SymmetricSpectrum.trivial.{v} Z) := by
  refine ⟨fun β β' => ?_⟩
  obtain ⟨b, hb, -, -, -⟩ := β
  obtain ⟨b', hb', -, -, -⟩ := β'
  have e : b = b' := funext fun p => funext fun q => funext fun k => funext fun h =>
    ((Category.id_comp _).symm.trans (hb p q k h)).trans
      ((Category.id_comp _).symm.trans (hb' p q k h)).symm
  subst e
  rfl

/-- Characterisation (functoriality of `Bimor((X, A), −)`): a bimorphism followed levelwise by a
morphism of spectra `F : Z ⟶ Z'` is a bimorphism `(X, A) → Z'`.
Catalogue: ht-def-bimorphism-3. -/
theorem exists_bimorphism_comp {X Z Z' : SymmetricSpectrum C} {A : SSet.SymmetricSpectrum.{v}}
    (β : Bimorphism X A Z) (F : Z ⟶ Z') : ∃ β' : Bimorphism X A Z',
      ∀ p q k h, β'.b p q k h = β.b p q k h ≫ eHomWhiskerLeft SSet.{v} (X.X p) (Hom.app F k) :=
  ⟨bimComp β F, fun _ _ _ _ => rfl⟩

/-- Characterisation (uniqueness half of the universal property): two maps out of a smash product
`X ∧ A` agreeing on the universal bimorphism are equal.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem smashProduct_hom_ext {X Z : SymmetricSpectrum C} {A : SSet.SymmetricSpectrum.{v}}
    (P : SmashProduct X A) {f g : P.pt ⟶ Z}
    (h : ∀ p q k hk j (a : (A.X q).obj j),
      levelHom (C := C) ((P.ι.b p q k hk).app j a) ≫ (toLevel C j).map (Hom.app f k) =
        levelHom (C := C) ((P.ι.b p q k hk).app j a) ≫ (toLevel C j).map (Hom.app g k)) :
    f = g :=
  (P.universal Z (bimComp P.ι f)).unique (fun _ _ _ _ _ _ => rfl)
    (fun p q k hk j a => (h p q k hk j a).symm)

/-- Degenerate case: `X ∧ ∗` is initial (there is at most one map out of it), as `Bimor((X, ∗), Z)`
is a point.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem smashProduct_trivial_subsingleton {X Z : SymmetricSpectrum C}
    (P : SmashProduct X SSet.SymmetricSpectrum.trivial.{v}) : Subsingleton (P.pt ⟶ Z) := by
  refine ⟨fun f g => smashProduct_hom_ext P fun p q k hk j a => ?_⟩
  have := (bimorphism_trivial_subsingleton X Z).elim (bimComp P.ι f) (bimComp P.ι g)
  exact congrArg (fun β : Bimorphism X _ Z => levelHom (C := C) ((β.b p q k hk).app j a)) this

/-- Degenerate case: `L ⊳ₘ ∗ = ∗`, a left twisted pairing of `L` with the trivial spectrum is
unique.
Catalogue: ht-con-twisted-smash-product. -/
theorem leftTwistedPairing_trivial_subsingleton (m : ℕ) (L : Action C (Equiv.Perm (Fin m)))
    (Z : SymmetricSpectrum C) :
    Subsingleton (LeftTwistedPairing m L SSet.SymmetricSpectrum.trivial.{v} Z) := by
  refine ⟨fun β β' => ?_⟩
  obtain ⟨f, hf, -, -⟩ := β
  obtain ⟨f', hf', -, -⟩ := β'
  have e : f = f' := funext fun n =>
    ((Category.id_comp _).symm.trans (hf n)).trans ((Category.id_comp _).symm.trans (hf' n)).symm
  subst e
  rfl

/-- Characterisation: two maps out of `L ⊳ₘ A` agreeing on the universal pairing are equal.
Catalogue: ht-con-twisted-smash-product. -/
theorem leftTwistedSmash_hom_ext {m : ℕ} {L : Action C (Equiv.Perm (Fin m))}
    {A : SSet.SymmetricSpectrum.{v}} {Z : SymmetricSpectrum C} (P : LeftTwistedSmash m L A)
    {f g : P.pt ⟶ Z}
    (h : ∀ n j (a : (A.X n).obj j),
      levelHom (C := C) ((P.ι.f n).app j a) ≫ (toLevel C j).map (Hom.app f (m + n)) =
        levelHom (C := C) ((P.ι.f n).app j a) ≫ (toLevel C j).map (Hom.app g (m + n))) :
    f = g :=
  (P.universal Z (leftComp P.ι f)).unique (fun _ _ _ => rfl) (fun n j a => (h n j a).symm)

/-- The based one-point simplicial set `∗`.
Catalogue: ht-con-twisted-smash-product. -/
abbrev pointSSet : PointedSSet.{v} := Under.mk (𝟙 (𝟙_ SSet.{v}))

/-- Degenerate case: `X ⊲ₘ ∗ = ∗`, a right twisted pairing with the one-point `Σₘ`-simplicial set is
unique.
Catalogue: ht-con-twisted-smash-product. -/
theorem rightTwistedPairing_point_subsingleton (m : ℕ) (X Z : SymmetricSpectrum C) :
    Subsingleton
      (RightTwistedPairing m X (Action.trivial (Equiv.Perm (Fin m)) pointSSet.{v}) Z) := by
  refine ⟨fun β β' => ?_⟩
  obtain ⟨f, hf, -, -⟩ := β
  obtain ⟨f', hf', -, -⟩ := β'
  have e : f = f' := funext fun n => funext fun k => funext fun h =>
    ((Category.id_comp _).symm.trans (hf n k h)).trans
      ((Category.id_comp _).symm.trans (hf' n k h)).symm
  subst e
  rfl

/-- Characterisation: two maps out of `X ⊲ₘ L` agreeing on the universal pairing are equal.
Catalogue: ht-con-twisted-smash-product. -/
theorem rightTwistedSmash_hom_ext {m : ℕ} {X Z : SymmetricSpectrum C}
    {L : Action PointedSSet.{v} (Equiv.Perm (Fin m))} (P : RightTwistedSmash m X L)
    {f g : P.pt ⟶ Z}
    (h : ∀ n k hk j (l : L.V.right.obj j),
      levelHom (C := C) ((P.ι.f n k hk).app j l) ≫ (toLevel C j).map (Hom.app f k) =
        levelHom (C := C) ((P.ι.f n k hk).app j l) ≫ (toLevel C j).map (Hom.app g k)) :
    f = g :=
  (P.universal Z (rightComp P.ι f)).unique (fun _ _ _ _ _ => rfl)
    (fun n k hk j l => (h n k hk j l).symm)

/-- The shuffle permutation `χ_{2,1} ∈ Σ₃` is a `(2, 1)`-shuffle.
Catalogue: ht-con-shuffle-indexed-sequential-subspectra-of-a-twisted-smash-pro. -/
theorem blockShuffle_two_one_isShuffle : (Equiv.Perm.blockShuffle 2 1).IsShuffle 2 1 := by
  unfold Equiv.Perm.IsShuffle StrictMono
  decide

/-- Non-instance: the transposition `(1 2) ∈ Σ₃` is not a `(1, 2)`-shuffle (it reverses the second
block).
Catalogue: ht-con-shuffle-indexed-sequential-subspectra-of-a-twisted-smash-pro. -/
theorem swap_not_isShuffle : ¬ (Equiv.swap (1 : Fin (1 + 2)) 2).IsShuffle 1 2 := by
  unfold Equiv.Perm.IsShuffle StrictMono
  decide

/-- Degenerate case: when `Im f ⊄ {0, …, m + n - 1}` the level-`(m + n)` summand of `L ⊳ₘᶠ A` is the
point (no inclusion).
Catalogue: ht-con-shuffle-indexed-sequential-subspectra-of-a-twisted-smash-pro. -/
theorem shuffleSummand_eq_empty {m : ℕ} {L : Action C (Equiv.Perm (Fin m))}
    {A : SSet.SymmetricSpectrum.{v}} (P : LeftTwistedSmash m L A) (f : Fin m ↪o ℕ) (n : ℕ)
    (hf : ∃ r, m + n ≤ f r) : shuffleSummand P f n = ∅ := by
  obtain ⟨r, hr⟩ := hf
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨γ, -, hγ, -⟩
  have h1 := (γ (Fin.castAdd n r)).isLt
  have h2 := hγ r
  omega

/-- The order-preserving injection `1 → ω`, `0 ↦ 1`.
Catalogue: ht-con-shuffle-indexed-sequential-subspectra-of-a-twisted-smash-pro. -/
def pickOne : Fin 1 ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun _ => 1) fun a b h => by
    exact absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl b)

/-- Test (`m = n = 1`, `f(0) = 1`): the level-`2` summand of `L ⊳₁ᶠ A` is the universal pairing
moved by the transposition `χ(f) = (0 1) = χ_{1,1}`, the unique `(1, 1)`-shuffle with `0 ↦ 1`.
Catalogue: ht-con-shuffle-indexed-sequential-subspectra-of-a-twisted-smash-pro. -/
theorem shuffleSummand_one_one {L : Action C (Equiv.Perm (Fin 1))} {A : SSet.SymmetricSpectrum.{v}}
    (P : LeftTwistedSmash 1 L A) :
    shuffleSummand P pickOne 1 = {P.ι.f 1 ≫ eHomWhiskerLeft SSet.{v} L.V
      (P.pt.act (1 + 1) (Equiv.swap 0 1)).hom} := by
  have uniq : ∀ γ : Equiv.Perm (Fin (1 + 1)), γ 0 = 1 → γ = Equiv.swap 0 1 := by decide
  ext i
  constructor
  · rintro ⟨γ, -, hγ, rfl⟩
    rw [uniq γ (Fin.ext (hγ 0))]
    rfl
  · rintro rfl
    exact ⟨Equiv.swap 0 1, by unfold Equiv.Perm.IsShuffle StrictMono; decide,
      fun r => by rw [Subsingleton.elim r 0]; rfl, rfl⟩

/-- Level `p` of `X ∈ SpC` with its `Σₚ`-action, as a `Σₚ`-object of `C`.
Catalogue: ht-con-twisted-smash-product. -/
abbrev levelAction (X : SymmetricSpectrum C) (p : ℕ) : Action C (Equiv.Perm (Fin p)) :=
  Action.mk (X.X p) ((Units.coeHom _).comp
    ((Aut.unitsEndEquivAut (X.X p)).symm.toMonoidHom.comp (X.act p)))

/-- Level `q` of `A ∈ Sp_sS` with its based `Σ_q`-action, as a based `Σ_q`-simplicial set.
Catalogue: ht-con-twisted-smash-product. -/
def levelActionSSet (A : SSet.SymmetricSpectrum.{v}) (q : ℕ) :
    Action PointedSSet.{v} (Equiv.Perm (Fin q)) where
  V := Under.mk (A.base q)
  ρ :=
    { toFun := fun τ => Under.homMk (A.act q τ).hom (A.act_base q τ)
      map_one' := Under.UnderMorphism.ext (by
        change (A.act q 1).hom = 𝟙 _
        rw [map_one]
        rfl)
      map_mul' := fun γ δ => Under.UnderMorphism.ext (by
        change (A.act q (γ * δ)).hom = (A.act q δ).hom ≫ (A.act q γ).hom
        rw [map_mul]
        rfl) }

/-- The transport of a permutation along `k = k` is itself.
Catalogue: ht-def-bimorphism-3. -/
theorem permCongr_rfl {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (finCongr (rfl : k = k)).permCongr π = π :=
  Equiv.ext fun _ => rfl

/-- The row `b_{p,−}` of a bimorphism `(X, A) → Z` is a left twisted pairing
`Xₚ ⊳ₚ A → Z` (its `σ_right` square is the pairing's structure-map condition).
Catalogue: ht-con-twisted-smash-product. -/
def leftPairingOfBimorphism {X Z : SymmetricSpectrum C} {A : SSet.SymmetricSpectrum.{v}}
    (β : Bimorphism X A Z) (p : ℕ) : LeftTwistedPairing p (levelAction X p) A Z where
  f n := β.b p n (p + n) rfl
  base n := β.base p n (p + n) rfl
  equivariant n γ τ j a := by
    have := β.equivariant p n (p + n) rfl γ τ j a
    rw [permCongr_rfl] at this
    exact this
  σ n j a t := β.σ_right p n j a t

/-- The column `b_{−,q}` of a bimorphism `(X, A) → Z` is a right twisted pairing
`X ⊲_q A_q → Z` (its `σ_left` square, with the shuffle `1 × χ_{1,q}`, is the pairing's
structure-map condition).
Catalogue: ht-con-twisted-smash-product. -/
def rightPairingOfBimorphism {X Z : SymmetricSpectrum C} {A : SSet.SymmetricSpectrum.{v}}
    (β : Bimorphism X A Z) (q : ℕ) : RightTwistedPairing q X (levelActionSSet A q) Z where
  f n k h := β.b n q k h
  base n k h := β.base n q k h
  equivariant n k h γ τ j l := β.equivariant n q k h γ τ j l
  σ n j l t := β.σ_left n q j l t

/-- Degenerate case: `L ⊳ₘ ∗ = ∗`, there is at most one map out of a left twisted smash product of
`L` with the trivial spectrum (every pairing `L ⊳ₘ ∗ → Z` is zero).
Catalogue: ht-con-twisted-smash-product. -/
theorem leftTwistedSmash_trivial_subsingleton {m : ℕ} {L : Action C (Equiv.Perm (Fin m))}
    {Z : SymmetricSpectrum C} (P : LeftTwistedSmash m L SSet.SymmetricSpectrum.trivial.{v}) :
    Subsingleton (P.pt ⟶ Z) := by
  refine ⟨fun f g => leftTwistedSmash_hom_ext P fun n j a => ?_⟩
  have := (leftTwistedPairing_trivial_subsingleton m L Z).elim (leftComp P.ι f) (leftComp P.ι g)
  exact congrArg (fun β : LeftTwistedPairing m L _ Z => levelHom (C := C) ((β.f n).app j a)) this

/-- Degenerate case: `X ⊲ₘ ∗ = ∗`, there is at most one map out of a right twisted smash product of
`X` with the one-point `Σₘ`-simplicial set.
Catalogue: ht-con-twisted-smash-product. -/
theorem rightTwistedSmash_point_subsingleton {m : ℕ} {X Z : SymmetricSpectrum C}
    (P : RightTwistedSmash m X (Action.trivial (Equiv.Perm (Fin m)) pointSSet.{v})) :
    Subsingleton (P.pt ⟶ Z) := by
  refine ⟨fun f g => rightTwistedSmash_hom_ext P fun n k hk j l => ?_⟩
  have := (rightTwistedPairing_point_subsingleton m X Z).elim (rightComp P.ι f) (rightComp P.ι g)
  exact congrArg
    (fun β : RightTwistedPairing m X _ Z => levelHom (C := C) ((β.f n k hk).app j l)) this

/-- Statement (unproved): the strict right unit `X ∧ 𝕊 = X` of Schwede, Symmetric spectra,
§1 — for every simplicial category `C` with zero morphisms and every `X ∈ SpC`, `X` itself carries a
smash product of `X` with the simplicial sphere spectrum `𝕊`. Proved at `X = 𝕊_C` in `C = sS` below
(`concatBimorphism_universal`); the general proof is the levelwise construction of `sphereSmash`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
def smashProduct_sphere_unit_statement : Prop :=
  ∀ (D : Type u) [Category.{0} D] [SimplicialCategory D] [HasZeroMorphisms D]
    (X : SymmetricSpectrum D), ∃ P : SmashProduct X SSet.SymmetricSpectrum.sphereSpectrum.{0},
      P.pt = X

end CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity

noncomputable section

open Opposite

section Vertex

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The unique map `[0] ⟶ j` in `Δᵒᵖ`.
Catalogue: ht-def-bimorphism-3. -/
def toZero (j : SimplexCategoryᵒᵖ) : op (SimplexCategory.mk 0) ⟶ j :=
  (SimplexCategory.isTerminalZero.from j.unop).op

/-- Maps `[0] ⟶ j` in `Δᵒᵖ` are unique.
Catalogue: ht-def-bimorphism-3. -/
theorem toZero_unique {j : SimplexCategoryᵒᵖ} (θ : op (SimplexCategory.mk 0) ⟶ j) :
    θ = toZero j :=
  Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The constant map `𝟙 ⟶ K` at a vertex `w ∈ K₀`.
Catalogue: ht-def-bimorphism-3. -/
def vertexMap {K : SSet.{v}} (w : K.obj (op (SimplexCategory.mk 0))) : 𝟙_ SSet.{v} ⟶ K where
  app j := ↾fun _ => K.map (toZero j) w
  naturality j j' θ := by
    ext
    change K.map (toZero j') w = K.map θ (K.map (toZero j) w)
    rw [← Functor.map_comp_apply, toZero_unique (toZero j ≫ θ)]

/-- The morphism of `C` with a given vertex `w ∈ C(x, y)₀`.
Catalogue: ht-def-bimorphism-3. -/
def ofVertex {x y : C} (w : (x ⟶[SSet.{v}] y).obj (op (SimplexCategory.mk 0))) : x ⟶ y :=
  (eHomEquiv SSet.{v}).symm (vertexMap w)

/-- The degenerate `j`-simplex of `ofVertex w` is the degeneracy of `w`.
Catalogue: ht-def-bimorphism-3. -/
theorem toLevel_ofVertex {x y : C} (w : (x ⟶[SSet.{v}] y).obj (op (SimplexCategory.mk 0)))
    (j : SimplexCategoryᵒᵖ) :
    (toLevel C j).map (ofVertex w) = (x ⟶[SSet.{v}] y).map (toZero j) w := by
  change (eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm (vertexMap w))).app j PUnit.unit = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The degenerate simplices of `g` are the degeneracies of its vertex.
Catalogue: ht-def-bimorphism-3. -/
theorem toLevel_map {x y : C} (g : x ⟶ y) {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') :
    (x ⟶[SSet.{v}] y).map θ ((toLevel C j).map g) = (toLevel C j').map g :=
  (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm

/-- A morphism is recovered from its vertex.
Catalogue: ht-def-bimorphism-3. -/
theorem ofVertex_toLevel {x y : C} (g : x ⟶ y) :
    ofVertex ((toLevel C (op (SimplexCategory.mk 0))).map g) = g := by
  refine ((eHomEquiv SSet.{v}).symm_apply_eq).2 ?_
  ext j u
  exact toLevel_map g (toZero j)

/-- `toLevel C [0]` is faithful.
Catalogue: ht-def-bimorphism-3. -/
theorem toLevel_zero_injective {x y : C} {f g : x ⟶ y}
    (h : (toLevel C (op (SimplexCategory.mk 0))).map f =
      (toLevel C (op (SimplexCategory.mk 0))).map g) : f = g := by
  rw [← ofVertex_toLevel f, h, ofVertex_toLevel]

end Vertex

/-- Based simplicial sets `sS`, as simplicial objects in pointed sets.
Catalogue: ht-def-bimorphism-3. -/
abbrev SPt : Type 1 := SimplicialObject Pointed.{0}

/-- Zero morphisms of pointed sets, the constant maps at the basepoint.
Catalogue: ht-def-bimorphism-3. -/
local instance : HasZeroMorphisms Pointed.{0} where
  zero _ Y := ⟨⟨fun _ => Y.point, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := Pointed.Hom.ext (funext fun _ => f.map_point)

local instance : HasZeroMorphisms SPt := inferInstanceAs (HasZeroMorphisms (SimplexCategoryᵒᵖ ⥤ _))

/-- Composing with a zero simplex of `sS` gives the zero simplex.
Catalogue: ht-def-bimorphism-3. -/
theorem level_comp_zero {X Y W : SPt} {j : SimplexCategoryᵒᵖ}
    (u : Quiver.Hom (V := EnrichedLevel SPt j) X Y) :
    u ≫ (toLevel SPt j).map (0 : Y ⟶ W) = (toLevel SPt j).map (0 : X ⟶ W) :=
  Functor.functorHom_ext fun _ _ => rfl

/-- Precomposing with a zero simplex of `sS` gives the zero simplex.
Catalogue: ht-def-bimorphism-3. -/
theorem level_zero_comp {X Y W : SPt} {j : SimplexCategoryᵒᵖ}
    (u : Quiver.Hom (V := EnrichedLevel SPt j) Y W) :
    (toLevel SPt j).map (0 : X ⟶ Y) ≫ u = (toLevel SPt j).map (0 : X ⟶ W) :=
  Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun _ => (u.app d f).map_point)

/-- An interior tuple normalizes to itself.
Catalogue: ht-def-bimorphism-3. -/
theorem normalize_of {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n k) :
    SSet.OpenCube.normalize v.1 = Option.some v :=
  dif_pos v.2

/-- A tuple with a boundary coordinate normalizes to the basepoint.
Catalogue: ht-def-bimorphism-3. -/
theorem normalize_of_not {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (h : ¬∀ i, SSet.CubeInterior k (v i)) : SSet.OpenCube.normalize v = none :=
  dif_neg h

/-- Lifting the identity operation is the identity.
Catalogue: ht-def-bimorphism-3. -/
theorem lift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} n k)) :
    SSet.OpenCube.lift id x = x := by
  cases x with
  | none => rfl
  | some v => exact normalize_of v

/-- Lifts compose when the outer operation reflects interiority.
Catalogue: ht-def-bimorphism-3. -/
theorem lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{0}).obj k') → Fin n'' → (Δ[1] : SSet.{0}).obj k'')
    (hG : ∀ v, (∀ j, SSet.CubeInterior k'' (G v j)) → ∀ i, SSet.CubeInterior k' (v i))
    (x : Option (SSet.OpenCube.{0} n k)) :
    SSet.OpenCube.lift G (SSet.OpenCube.lift F x) = SSet.OpenCube.lift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    show (SSet.OpenCube.normalize (F v.1)).bind _ = SSet.OpenCube.normalize (G (F v.1))
    by_cases h : ∀ i, SSet.CubeInterior k' (F v.1 i)
    · rw [normalize_of ⟨F v.1, h⟩]
      rfl
    · rw [normalize_of_not _ h, normalize_of_not _ fun h' => h (hG _ h')]
      rfl

/-- `∂Δ[1]` is a subcomplex, so interiority is reflected by simplicial operators.
Catalogue: ht-def-bimorphism-3. -/
theorem interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (Δ[1] : SSet.{0}).obj k)
    (h : SSet.CubeInterior k' ((Δ[1] : SSet.{0}).map θ t)) : SSet.CubeInterior k t :=
  fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map θ ht)

/-- Permuting coordinates reflects interiority.
Catalogue: ht-def-bimorphism-3. -/
theorem interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, SSet.CubeInterior k (v (γ.symm j)))
    (i : Fin n) : SSet.CubeInterior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

/-- Appending a coordinate reflects interiority.
Catalogue: ht-def-bimorphism-3. -/
theorem interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (t : (Δ[1] : SSet.{0}).obj k)
    (h : ∀ j, SSet.CubeInterior k (Fin.snoc (α := fun _ => _) v t j))
    (i : Fin n) : SSet.CubeInterior k (v i) := by
  simpa only [Fin.snoc_castSucc] using h i.castSucc

/-- Concatenation reflects interiority of the first block.
Catalogue: ht-def-bimorphism-3. -/
theorem interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (h : ∀ j, SSet.CubeInterior k (Fin.append v w j)) (i : Fin n) :
    SSet.CubeInterior k (v i) := by
  simpa only [Fin.append_left] using h (Fin.castAdd m i)

/-- The inverse of a block sum on the first block.
Catalogue: ht-def-bimorphism-3. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
      Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

/-- The inverse of a block sum on the second block.
Catalogue: ht-def-bimorphism-3. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
      Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

/-- The based simplicial sphere `Sⁿ = Δ[1]ⁿ/∂` of `SSet.sphereLevel n`, based at `none`.
Catalogue: ht-def-bimorphism-3. -/
def sph (n : ℕ) : SPt where
  obj k := ⟨(SSet.sphereLevel.{0} n).obj k, none⟩
  map θ := ⟨fun x => (SSet.sphereLevel.{0} n).map θ x, rfl⟩
  map_id k := Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevel.{0} n).map (𝟙 k) x = x
    rw [CategoryTheory.Functor.map_id]
    rfl)
  map_comp f g := Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevel.{0} n).map (f ≫ g) x =
      (SSet.sphereLevel.{0} n).map g ((SSet.sphereLevel.{0} n).map f x)
    rw [CategoryTheory.Functor.map_comp]
    rfl)

/-- A based map of simplicial spheres as a map in `sS`.
Catalogue: ht-def-bimorphism-3. -/
def sphHom {n m : ℕ} (φ : SSet.sphereLevel.{0} n ⟶ SSet.sphereLevel.{0} m)
    (hφ : ∀ k, φ.app k none = none) : sph n ⟶ sph m where
  app k := ⟨fun x => φ.app k x, hφ k⟩
  naturality k k' θ := Pointed.Hom.ext (funext fun x => by
    change φ.app k' ((SSet.sphereLevel.{0} n).map θ x) = (SSet.sphereLevel.{0} m).map θ (φ.app k x)
    exact NatTrans.naturality_apply φ θ x)

/-- The `Σₙ`-action on `Sⁿ` in `sS`, from `SSet.sphereLevelAction`.
Catalogue: ht-def-bimorphism-3. -/
def sphAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sph n) where
  toFun γ :=
    { hom := sphHom (SSet.sphereLevelAction.{0} n γ).hom fun _ => rfl
      inv := sphHom (SSet.sphereLevelAction.{0} n γ).inv fun _ => rfl
      hom_inv_id := NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x =>
        ConcreteCategory.congr_hom ((SSet.sphereLevelAction.{0} n γ).hom_inv_id_app k) x))
      inv_hom_id := NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x =>
        ConcreteCategory.congr_hom ((SSet.sphereLevelAction.{0} n γ).inv_hom_id_app k) x)) }
  map_one' := Iso.ext (NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevelAction.{0} n 1).hom.app k x = x
    rw [map_one]
    rfl)))
  map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevelAction.{0} n (γ * δ)).hom.app k x =
      (SSet.sphereLevelAction.{0} n γ).hom.app k ((SSet.sphereLevelAction.{0} n δ).hom.app k x)
    rw [map_mul]
    rfl)))

/-- `σₙ(t) : Sⁿ → Sⁿ⁺¹`, appending the coordinate `t`, as a map `Δ[1] ⟶ Map(Sⁿ, Sⁿ⁺¹)`.
Catalogue: ht-def-bimorphism-3. -/
def sphσ (n : ℕ) : (Δ[1] : SSet.{0}) ⟶ (sph n ⟶[SSet.{0}] sph (n + 1)) :=
  (Functor.functorHomEquiv (sph n) (sph (n + 1)) Δ[1]).symm
    { app := fun d t => ⟨fun x => SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x,
        rfl⟩
      naturality := fun {d e} g t => Pointed.Hom.ext (funext fun x => by
        change SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v
            ((Δ[1] : SSet.{0}).map g t))
            (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) =
          SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
            (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x)
        have e1 := lift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
          (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map g t))
          (interior_of_snoc (t := (Δ[1] : SSet.{0}).map g t)) x
        have e2 := lift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
          (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v h i => interior_of_map g _ (h i)) x
        exact e1.trans (Eq.trans (congrArg (SSet.OpenCube.lift · x) (funext fun v =>
          (Fin.comp_snoc _ v t).symm)) e2.symm)) }

/-- The iterated structure map of the sphere spectrum is concatenation.
Catalogue: ht-def-bimorphism-3. -/
theorem iter_sphσ (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (d : SimplexCategoryᵒᵖ) (f : k ⟶ d) (x : (sph n).obj d),
    ((iterStructureMap sphσ n k m w : (sph n ⟶[SSet.{0}] sph (n + m)).obj k).app d f).toFun x =
      SSet.OpenCube.lift (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (w i)) x := by
  intro m
  induction m with
  | zero =>
    intro w d f x
    exact ((congrArg (SSet.OpenCube.lift · x)
      (funext fun v => funext fun i => Fin.append_left v _ i)).trans (lift_id x)).symm
  | succ m ih =>
    intro w d f x
    change SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v
      ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
        (((iterStructureMap sphσ n k m (Fin.init w) : (sph n ⟶[SSet.{0}] sph (n + m)).obj k).app
          d f).toFun x) = _
    rw [ih]
    have e2 := lift_lift
      (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (Fin.init w i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
      (interior_of_snoc (t := (Δ[1] : SSet.{0}).map f (w (Fin.last m)))) x
    exact e2.trans (congrArg (SSet.OpenCube.lift · x) (funext fun v =>
      (Fin.append_snoc v _ _).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self (α := fun _ => _)
          fun i => (Δ[1] : SSet.{0}).map f (w i)))))

/-- The sphere spectrum `𝕊_C` in `C = sS`: `Sⁿ = Δ[1]ⁿ/∂ = (S¹)^∧n` with `Σₙ` permuting
coordinates and `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` appending a coordinate (Schwede, Symmetric spectra, §1,
the sphere spectrum of Example 1.8 read in `C = sS`).
Catalogue: ht-def-bimorphism-3. -/
def sphereSpectrumSPt : SymmetricSpectrum SPt where
  X := sph
  act := sphAction
  σ := sphσ
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => ?_)
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    cases x with
    | none => rfl
    | some v =>
      refine normalize_of_not _ fun h => ?_
      have h' := h (Fin.last n)
      simp only [Fin.snoc_last] at h'
      exact h' ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map f ht)
  equivariant n m γ τ k w := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    refine (iter_sphσ n k m (fun i => w (τ.symm i)) d f
      (SSet.OpenCube.lift (fun v i => v (γ.symm i)) x)).trans (Eq.trans ?_ (congrArg
        (SSet.OpenCube.lift fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
        (iter_sphσ n k m w d f x)).symm)
    have e1 := lift_lift (fun v i => v (γ.symm i))
      (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))
      (interior_of_append (w := fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))) x
    have e2 := lift_lift (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w j))
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (SSet.OpenCube.lift · x)
      (funext fun v => funext fun i => ?_)) e2.symm)
    let w' : Fin m → (Δ[1] : SSet.{0}).obj d := fun j => (Δ[1] : SSet.{0}).map f (w j)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w')
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w' _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w')
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w' _)).symm

/-- The unique `0`-cube.
Catalogue: ht-con-twisted-smash-product. -/
def cube0 (k : SimplexCategoryᵒᵖ) : SSet.OpenCube.{0} 0 k := ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- Every `0`-cube is `cube0`.
Catalogue: ht-con-twisted-smash-product. -/
theorem cube0_eq {k : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 k) : c = cube0 k :=
  Subtype.ext (funext fun i => i.elim0)

/-- Simplicial operators fix the non-base vertex of `S⁰`.
Catalogue: ht-con-twisted-smash-product. -/
theorem sphere0_map_some {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : SSet.OpenCube.{0} 0 k) :
    (SSet.sphereLevel.{0} 0).map θ (some c) = some (cube0 k') := by
  change SSet.OpenCube.normalize (fun i => (Δ[1] : SSet.{0}).map θ (c.1 i)) = _
  exact (normalize_of ⟨_, fun i => i.elim0⟩).trans (congrArg some (cube0_eq _))

/-- The based simplicial set `S⁰`, as `Δ[1]⁰/∂` (two vertices, based at `none`).
Catalogue: ht-con-twisted-smash-product. -/
abbrev sphere0 : PointedSSet.{0} := Under.mk (SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 0)

/-- `S⁰` with the trivial `Σ₀`-action.
Catalogue: ht-con-twisted-smash-product. -/
abbrev S0 : Action PointedSSet.{0} (Equiv.Perm (Fin 0)) := Action.trivial _ sphere0

/-- The non-base simplex of `S⁰` given by a `0`-cube.
Catalogue: ht-con-twisted-smash-product. -/
abbrev someS {j : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 j) : (Under.right S0.V).obj j :=
  (some c : Option (SSet.OpenCube.{0} 0 j))

/-- The map `S⁰ ⟶ sS(x, y)` sending the basepoint to `g₀` and the other vertex to `g₁`.
Catalogue: ht-con-twisted-smash-product. -/
def pick {x y : SPt} (g₀ g₁ : x ⟶ y) : SSet.sphereLevel.{0} 0 ⟶ (x ⟶[SSet.{0}] y) where
  app j := ↾fun l => match l with
    | none => (toLevel SPt j).map g₀
    | some _ => (toLevel SPt j).map g₁
  naturality j j' θ := by
    ext l
    cases l with
    | none => exact (toLevel_map g₀ θ).symm
    | some c =>
      change (match (SSet.sphereLevel.{0} 0).map θ (some c) with
        | none => (toLevel SPt j').map g₀
        | some _ => (toLevel SPt j').map g₁) = _
      rw [sphere0_map_some]
      exact (toLevel_map g₁ θ).symm

/-- The block sum with the trivial group `Σ₀` on the right is the identity.
Catalogue: ht-con-twisted-smash-product. -/
theorem blockSum_zero_right {n : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 0)) :
    (finCongr (rfl : n + 0 = n)).permCongr (Equiv.Perm.blockSum n 0 (γ, τ)) = γ := by
  refine Equiv.ext fun i => ?_
  have h := blockSum_symm_castAdd γ⁻¹ τ⁻¹ i
  rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_symm] at h
  rw [show (Equiv.Perm.blockSum n 0 (γ.symm, τ.symm)) = (Equiv.Perm.blockSum n 0 (γ, τ))⁻¹ by
    rw [← map_inv]; rfl, Equiv.Perm.inv_def, Equiv.symm_symm] at h
  exact h

/-- The permutation `1 × χ_{1,0}` of `Σₙ₊₁` is the identity.
Catalogue: ht-con-twisted-smash-product. -/
theorem blockSum_one_shuffle (n : ℕ) :
    Equiv.Perm.blockSum n (0 + 1) (1, Equiv.Perm.blockShuffleTo 1 0 (0 + 1) (Nat.add_comm 1 0)) =
      1 := by
  have h1 : ∀ e : Equiv.Perm (Fin (0 + 1)), e = 1 := fun e => Equiv.ext fun i => Fin.ext (by
    have h2 := (e i).isLt
    have h3 := ((1 : Equiv.Perm (Fin (0 + 1))) i).isLt
    omega)
  rw [h1 (Equiv.Perm.blockShuffleTo 1 0 (0 + 1) (Nat.add_comm 1 0)), Prod.mk_one_one, map_one]

/-- The identity permutation acts by the identity in every `C_j`.
Catalogue: ht-con-twisted-smash-product. -/
theorem toLevel_act_one {X : SymmetricSpectrum SPt} (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    (toLevel SPt j).map (X.act n 1).hom = 𝟙 _ := by
  rw [map_one]
  exact (toLevel SPt j).map_id _

/-- Morphisms of symmetric spectra agree when their levels do.
Catalogue: ht-con-twisted-smash-product. -/
theorem hom_ext_of_app {A B : SymmetricSpectrum SPt} {F G : A ⟶ B}
    (h : ∀ n, Hom.app F n = Hom.app G n) : F = G := by
  obtain ⟨a, _, _⟩ := F
  obtain ⟨b, _, _⟩ := G
  obtain rfl : a = b := funext h
  rfl

section RightTwisted

variable (X : SymmetricSpectrum SPt)

/-- The universal right twisted pairing `X ⊲₀ S⁰ → X`: `fₙ : Xₙ ∧ S⁰ → Xₙ₊₀` is the unit
isomorphism (the non-base vertex goes to the identity).
Catalogue: ht-con-twisted-smash-product. -/
def rightUnitPairing : RightTwistedPairing 0 X S0 X where
  f n k h := pick 0 (eqToHom (congrArg X.X h))
  base n k h := by
    ext j u
    rfl
  equivariant n k h γ τ j l := by
    subst h
    change (toLevel SPt j).map (X.act n γ).hom ≫ (pick 0 (𝟙 _)).app j l =
      (pick 0 (𝟙 _)).app j l ≫ (toLevel SPt j).map (X.act n _).hom
    rw [blockSum_zero_right]
    cases l with
    | none => exact (level_comp_zero _).trans (level_zero_comp _).symm
    | some c =>
      exact Functor.functorHom_ext fun d f => rfl
  σ n j l t := by
    rw [blockSum_one_shuffle, toLevel_act_one]
    cases l with
    | none =>
      exact (level_zero_comp _).trans
        (Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl))
    | some c => exact Functor.functorHom_ext fun d f => rfl

variable {X}

/-- The vertex `fₙ(1) ∈ sS(Xₙ, Zₙ)₀` of a right twisted pairing at the non-base vertex.
Catalogue: ht-con-twisted-smash-product. -/
abbrev rVertex {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 0 X S0 Z) (n : ℕ) :
    (X.X n ⟶[SSet.{0}] Z.X n).obj (op (SimplexCategory.mk 0)) :=
  (β.f n n rfl).app (op (SimplexCategory.mk 0)) (someS (cube0 _))

/-- A right twisted pairing `X ⊲₀ S⁰ → Z` is its vertex `fₙ(1)` in every degree.
Catalogue: ht-con-twisted-smash-product. -/
theorem rKey {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 0 X S0 Z) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) (c : SSet.OpenCube.{0} 0 j) :
    (toLevel SPt j).map (ofVertex (rVertex β n)) = (β.f n n rfl).app j (someS c) := by
  rw [toLevel_ofVertex]
  exact (NatTrans.naturality_apply (β.f n n rfl) (toZero j) (someS (cube0 _))).symm.trans
    (congrArg _ ((sphere0_map_some _ _).trans (congrArg some (cube0_eq c).symm)))

/-- The morphism of spectra `X ⟶ Z` of a right twisted pairing `X ⊲₀ S⁰ → Z`.
Catalogue: ht-con-twisted-smash-product. -/
def rightLift {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 0 X S0 Z) : X ⟶ Z where
  app n := ofVertex (rVertex β n)
  act n γ := toLevel_zero_injective (by
    rw [Functor.map_comp, Functor.map_comp, rKey β n _ (cube0 _)]
    have := β.equivariant n n rfl γ 1 (op (SimplexCategory.mk 0)) (someS (cube0 _))
    rw [blockSum_zero_right] at this
    exact this)
  σ n := by
    ext j t
    have := β.σ n j (someS (cube0 j)) t
    rw [blockSum_one_shuffle, toLevel_act_one] at this
    change levelHom ((X.σ n).app j t) ≫ (toLevel SPt j).map (ofVertex (rVertex β (n + 1))) =
      (toLevel SPt j).map (ofVertex (rVertex β n)) ≫ levelHom ((Z.σ n).app j t)
    rw [rKey β n j (cube0 j), rKey β (n + 1) j (cube0 j)]
    exact (congrArg (levelHom ((X.σ n).app j t) ≫ ·)
      (Category.comp_id (obj := EnrichedLevel SPt j) _)).symm.trans this.symm

variable (X)

/-- The right twisted smash product `X ⊲₀ S⁰ = X` of Schwede, Symmetric spectra, Example 1.5, at
`m = 0` and `L = S⁰`: the unit pairing is universal.
Catalogue: ht-con-twisted-smash-product. -/
def rightUnitSmash : RightTwistedSmash 0 X S0 where
  pt := X
  ι := rightUnitPairing X
  universal Z β := by
    refine ⟨rightLift β, fun n k h j l => ?_, fun g hg => hom_ext_of_app fun n => ?_⟩
    · subst h
      cases l with
      | none =>
        exact (level_zero_comp _).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base n n rfl) j) PUnit.unit).symm
      | some c =>
        exact (Functor.functorHom_ext fun d f => rfl).trans (rKey β n j c)
    · have e := hg n n rfl (op (SimplexCategory.mk 0)) (someS (cube0 _))
      have e' : (toLevel SPt (op (SimplexCategory.mk 0))).map (Hom.app g n) = rVertex β n :=
        (Functor.functorHom_ext fun d f => rfl).trans e
      exact (ofVertex_toLevel _).symm.trans (congrArg ofVertex e')

end RightTwisted

/-- Applying a map to the coordinates of a cast concatenation.
Catalogue: ht-def-bimorphism-3. -/
theorem append_cast {p q k : ℕ} (h : p + q = k) {α β : Type} (v : Fin p → α) (w : Fin q → α)
    (F : α → β) (i : Fin k) :
    F (Fin.append v w (Fin.cast h.symm i)) = Fin.append (fun j => F (v j)) (fun j => F (w j))
      (Fin.cast h.symm i) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast h.symm i)
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

/-- Concatenation `Sᵖ ∧ S^q → Sᵏ` commutes with simplicial operators.
Catalogue: ht-def-bimorphism-3. -/
theorem mul_map {p q k : ℕ} (h : p + q = k) {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (x : Option (SSet.OpenCube.{0} p d)) (a : Option (SSet.OpenCube.{0} q d)) :
    SSet.OpenCube.mul h (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x)
      (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) a) =
      SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (SSet.OpenCube.mul h x a) := by
  cases x with
  | none => rfl
  | some v =>
    cases a with
    | none =>
      generalize SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (some v) = y
      cases y <;> rfl
    | some w =>
      change Option.bind (SSet.OpenCube.normalize _) (fun v' => Option.map _
        (SSet.OpenCube.normalize _)) = SSet.OpenCube.normalize _
      by_cases hv : ∀ i, SSet.CubeInterior e ((Δ[1] : SSet.{0}).map g (v.1 i))
      · by_cases hw : ∀ i, SSet.CubeInterior e ((Δ[1] : SSet.{0}).map g (w.1 i))
        · rw [normalize_of ⟨_, hv⟩, normalize_of ⟨_, hw⟩]
          refine Eq.trans ?_ (normalize_of ⟨_, fun i => ?_⟩).symm
          · exact congrArg some (Subtype.ext (funext fun i =>
              (append_cast h v.1 w.1 (fun t => (Δ[1] : SSet.{0}).map g t) i).symm))
          · exact (congrArg (SSet.CubeInterior e) (append_cast h v.1 w.1
              (fun t => (Δ[1] : SSet.{0}).map g t) i)).mpr
                ((SSet.OpenCube.append h ⟨_, hv⟩ ⟨_, hw⟩).2 i)
        · rw [normalize_of ⟨_, hv⟩, normalize_of_not _ hw]
          refine (normalize_of_not _ fun hh => hw fun i => ?_).symm
          have := hh (Fin.cast h (Fin.natAdd p i))
          simpa only [SSet.OpenCube.append, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
            using this
      · rw [normalize_of_not _ hv]
        refine (normalize_of_not _ fun hh => hv fun i => ?_).symm
        have := hh (Fin.cast h (Fin.castAdd q i))
        simpa only [SSet.OpenCube.append, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
          using this

/-- Every coordinate of `(v₁, …, vₙ, t)` is interior when `v` and `t` are.
Catalogue: ht-def-bimorphism-3. -/
theorem interior_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n k)
    {t : (Δ[1] : SSet.{0}).obj k} (ht : SSet.CubeInterior k t) :
    ∀ i, SSet.CubeInterior k (Fin.snoc (α := fun _ => _) v.1 t i) :=
  fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using ht)
    (fun i => by simpa only [Fin.snoc_castSucc] using v.2 i) i

/-- Appending a coordinate on the right commutes with concatenation on the left.
Catalogue: ht-def-bimorphism-3. -/
theorem mul_snoc {p q : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} p d))
    (b : Option (SSet.OpenCube.{0} q d)) (t : (Δ[1] : SSet.{0}).obj d) :
    SSet.OpenCube.mul (rfl : p + (q + 1) = p + (q + 1)) x
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) b) =
      SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t)
        (SSet.OpenCube.mul (rfl : p + q = p + q) x b) := by
  cases x with
  | none => rfl
  | some v =>
    cases b with
    | none => rfl
    | some w =>
      change Option.map _ (SSet.OpenCube.normalize _) = SSet.OpenCube.normalize _
      by_cases ht : SSet.CubeInterior d t
      · rw [normalize_of ⟨_, interior_snoc w ht⟩]
        refine Eq.trans ?_ (normalize_of ⟨_, interior_snoc (SSet.OpenCube.append rfl v w) ht⟩).symm
        refine congrArg some (Subtype.ext (funext fun i => ?_))
        change Fin.append v.1 (Fin.snoc (α := fun _ => _) w.1 t) (Fin.cast rfl i) =
          Fin.snoc (α := fun _ => _) (fun i => Fin.append v.1 w.1 (Fin.cast rfl i)) t i
        simp only [Fin.cast_eq_self]
        exact congrFun (Fin.append_snoc v.1 w.1 t) i
      · rw [normalize_of_not _ fun hh => ht (by simpa only [Fin.snoc_last] using hh (Fin.last q))]
        exact (normalize_of_not _ fun hh => ht (by
          simpa only [Fin.snoc_last] using hh (Fin.last (p + q)))).symm

/-- Simplicial operators commute with appending a coordinate.
Catalogue: ht-def-bimorphism-3. -/
theorem snoc_map {n : ℕ} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) (t : (Δ[1] : SSet.{0}).obj d)
    (x : Option (SSet.OpenCube.{0} n d)) :
    SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map g t))
        (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) =
      SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x) := by
  have e1 := lift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
    (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map g t))
    (interior_of_snoc (t := (Δ[1] : SSet.{0}).map g t)) x
  have e2 := lift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
    (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v h i => interior_of_map g _ (h i)) x
  exact e1.trans (Eq.trans (congrArg (SSet.OpenCube.lift · x) (funext fun v =>
    (Fin.comp_snoc _ v t).symm)) e2.symm)

/-- Simplicial operators commute with permuting coordinates.
Catalogue: ht-def-bimorphism-3. -/
theorem perm_map {n : ℕ} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) (τ : Equiv.Perm (Fin n))
    (x : Option (SSet.OpenCube.{0} n d)) :
    SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (SSet.OpenCube.lift (fun v i => v (τ.symm i)) x) =
      SSet.OpenCube.lift (fun v i => v (τ.symm i))
        (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) :=
  (lift_lift _ _ (fun _ h i => interior_of_map g _ (h i)) x).trans
    (lift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v i => v (τ.symm i))
      (interior_of_perm τ) x).symm

/-- Concatenation `Sᵖ ∧ S^q → Sᵏ` read as a map `S^q ⟶ sS(Sᵖ, Sᵏ)`.
Catalogue: ht-def-bimorphism-3. -/
def concat (p q k : ℕ) (h : p + q = k) : SSet.sphereLevel.{0} q ⟶ (sph p ⟶[SSet.{0}] sph k) :=
  (Functor.functorHomEquiv (sph p) (sph k) (SSet.sphereLevel.{0} q)).symm
    { app := fun _ a => ⟨fun x => SSet.OpenCube.mul h x a, rfl⟩
      naturality := fun g a => Pointed.Hom.ext (funext fun x => mul_map h g x a) }

/-- A block sum on the first block.
Catalogue: ht-def-bimorphism-3. -/
theorem blockSum_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : Equiv.Perm.blockSum n m (γ, τ) (Fin.castAdd m j) = Fin.castAdd m (γ j) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

/-- A block sum on the second block.
Catalogue: ht-def-bimorphism-3. -/
theorem blockSum_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : Equiv.Perm.blockSum n m (γ, τ) (Fin.natAdd n j) = Fin.natAdd n (τ j) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

/-- The values of the transported shuffle `χ_{a,b}`.
Catalogue: ht-def-bimorphism-3. -/
theorem blockShuffleTo_val (a b k : ℕ) (h : a + b = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
    Fin.val_cast, Equiv.Perm.blockShuffle, Equiv.trans_apply, Fin.cast_mk]
  split_ifs with h'
  · rw [finAddFlip_apply_mk_left h']; exact Nat.add_comm b i
  · rw [finAddFlip_apply_mk_right (not_lt.1 h') (by omega)]

/-- The slot `p + 1 + b` read in `Fin (p + 1 + q)`.
Catalogue: ht-def-bimorphism-3. -/
theorem cast_natAdd_succ (p q : ℕ) (b : Fin q) :
    Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.natAdd p b.succ) = Fin.natAdd (p + 1) b := by
  refine Fin.ext ?_
  rw [Fin.val_cast, Fin.val_natAdd, Fin.val_natAdd, Fin.val_succ]
  omega

/-- The shuffle permutation `1 × χ_{1,q}` of the bilinearity square (1.6).
Catalogue: ht-def-bimorphism-3. -/
abbrev shufπ (p q : ℕ) : Equiv.Perm (Fin (p + (q + 1))) :=
  Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))

/-- `1 × χ_{1,q}` moves the slot `p` to the end.
Catalogue: ht-def-bimorphism-3. -/
theorem shufπ_natAdd_zero (p q : ℕ) : shufπ p q (Fin.natAdd p 0) = Fin.last (p + q) := by
  rw [blockSum_natAdd]
  exact Fin.ext (by simp only [Fin.val_natAdd, blockShuffleTo_val, Fin.val_zero, Nat.lt_one_iff,
    if_true, zero_add, Fin.val_last])

/-- `1 × χ_{1,q}` moves the slots after `p` down by one.
Catalogue: ht-def-bimorphism-3. -/
theorem shufπ_natAdd_succ (p q : ℕ) (b : Fin q) :
    shufπ p q (Fin.natAdd p b.succ) = (Fin.natAdd p b).castSucc := by
  rw [blockSum_natAdd]
  refine Fin.ext ?_
  simp only [Fin.val_natAdd, blockShuffleTo_val, Fin.val_succ, Fin.val_castSucc]
  rw [if_neg (by omega)]
  omega

/-- `1 × χ_{1,q}` fixes the first `p` slots.
Catalogue: ht-def-bimorphism-3. -/
theorem shufπ_castAdd (p q : ℕ) (a : Fin p) :
    shufπ p q (Fin.castAdd (q + 1) a) = Fin.castAdd (q + 1) a :=
  (blockSum_castAdd _ _ a).trans rfl

/-- The bilinearity square (1.6) on cubes: appending `t` after concatenating is moving `t`
past the second block after concatenating `(v, t)` with it.
Catalogue: ht-def-bimorphism-3. -/
theorem shuffle_mul {p q : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} p d))
    (a : Option (SSet.OpenCube.{0} q d)) (t : (Δ[1] : SSet.{0}).obj d) :
    SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t)
        (SSet.OpenCube.mul (rfl : p + q = p + q) x a) =
      SSet.OpenCube.lift (fun v i => v ((shufπ p q).symm i))
        (SSet.OpenCube.mul (Nat.add_right_comm p 1 q)
          (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x) a) := by
  cases x with
  | none => rfl
  | some v =>
    cases a with
    | none =>
      change none = SSet.OpenCube.lift _ (SSet.OpenCube.mul _ (SSet.OpenCube.normalize _) none)
      generalize SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 t) = y
      cases y <;> rfl
    | some w =>
      change SSet.OpenCube.normalize _ = SSet.OpenCube.lift _
        (SSet.OpenCube.mul _ (SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 t)) _)
      by_cases ht : SSet.CubeInterior d t
      · rw [normalize_of ⟨_, interior_snoc v ht⟩]
        refine congrArg SSet.OpenCube.normalize (funext fun i => ?_)
        beta_reduce
        refine Fin.lastCases ?_ (fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i) i
        · rw [Fin.snoc_last, (Equiv.symm_apply_eq _).2 (shufπ_natAdd_zero p q).symm]
          change t = Fin.append (Fin.snoc (α := fun _ => _) v.1 t) w.1
            (Fin.cast (Nat.add_right_comm p 1 q).symm
              (Fin.natAdd p (0 : Fin (q + 1)) : Fin (p + q + 1)))
          rw [show Fin.cast (Nat.add_right_comm p 1 q).symm
            (Fin.natAdd p (0 : Fin (q + 1)) : Fin (p + q + 1)) = Fin.castAdd q (Fin.last p) from
            Fin.ext rfl, Fin.append_left, Fin.snoc_last]
        · have e : (shufπ p q).symm (Fin.castAdd q a).castSucc = Fin.castAdd (q + 1) a :=
            (Equiv.symm_apply_eq _).2 ((shufπ_castAdd p q a).trans (Fin.ext rfl)).symm
          rw [Fin.snoc_castSucc, e]
          change Fin.append v.1 w.1 (Fin.castAdd q a) = Fin.append
            (Fin.snoc (α := fun _ => _) v.1 t) w.1
            (Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.castAdd (q + 1) a))
          rw [show Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.castAdd (q + 1) a) =
            Fin.castAdd q a.castSucc from Fin.ext rfl, Fin.append_left, Fin.append_left,
            Fin.snoc_castSucc]
        · rw [Fin.snoc_castSucc, (Equiv.symm_apply_eq _).2 (shufπ_natAdd_succ p q b).symm]
          change Fin.append v.1 w.1 (Fin.natAdd p b) = Fin.append
            (Fin.snoc (α := fun _ => _) v.1 t) w.1
            (Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.natAdd p b.succ))
          rw [cast_natAdd_succ, Fin.append_right, Fin.append_right]
      · rw [normalize_of_not (Fin.snoc (α := fun _ => _) v.1 t) fun hh => ht (by
          simpa only [Fin.snoc_last] using hh (Fin.last p))]
        exact normalize_of_not (Fin.snoc (α := fun _ => _) (SSet.OpenCube.append rfl v w).1 t)
          fun hh => ht (by simpa only [Fin.snoc_last] using hh (Fin.last (p + q)))

/-- Permuting both blocks of a concatenation is permuting it by the block sum.
Catalogue: ht-def-bimorphism-3. -/
theorem perm_mul {p q : ℕ} {d : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin p))
    (τ : Equiv.Perm (Fin q)) (x : Option (SSet.OpenCube.{0} p d))
    (b : Option (SSet.OpenCube.{0} q d)) :
    SSet.OpenCube.mul (rfl : p + q = p + q) (SSet.OpenCube.lift (fun v i => v (γ.symm i)) x)
        (SSet.OpenCube.lift (fun v i => v (τ.symm i)) b) =
      SSet.OpenCube.lift (fun v i => v ((Equiv.Perm.blockSum p q (γ, τ)).symm i))
        (SSet.OpenCube.mul (rfl : p + q = p + q) x b) := by
  cases x with
  | none => rfl
  | some v =>
    change SSet.OpenCube.mul rfl (SSet.OpenCube.normalize _) _ = _
    rw [normalize_of ⟨_, fun i => v.2 (γ.symm i)⟩]
    cases b with
    | none => rfl
    | some w =>
      change Option.map _ (SSet.OpenCube.normalize _) = SSet.OpenCube.normalize _
      rw [normalize_of ⟨_, fun i => w.2 (τ.symm i)⟩]
      refine Eq.trans ?_ (normalize_of ⟨_, fun i =>
        (SSet.OpenCube.append rfl v w).2 ((Equiv.Perm.blockSum p q (γ, τ)).symm i)⟩).symm
      refine congrArg some (Subtype.ext (funext fun i => ?_))
      change Fin.append (fun i => v.1 (γ.symm i)) (fun i => w.1 (τ.symm i)) i =
        Fin.append v.1 w.1 ((Equiv.Perm.blockSum p q (γ, τ)).symm i)
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [blockSum_symm_castAdd, Fin.append_left, Fin.append_left]
      · rw [blockSum_symm_natAdd, Fin.append_right, Fin.append_right]

/-- The bimorphism `(𝕊_C, 𝕊) → 𝕊_C` of Schwede, Symmetric spectra, §1 (equation (1.6)): `𝕊_C`
the sphere spectrum of `sS`, `𝕊` the simplicial sphere spectrum, and
`b_{p,q} : Sᵖ ∧ S^q → S^{p+q}` the concatenation of cube coordinates (the multiplication of the
sphere spectrum), `Σₚ × Σ_q`-equivariant and bilinear.
Catalogue: ht-def-bimorphism-3. -/
def concatBimorphism :
    Bimorphism sphereSpectrumSPt SSet.SymmetricSpectrum.sphereSpectrum.{0} sphereSpectrumSPt where
  b p q k h := concat p q k h
  base p q k h := by
    ext j u
    apply Functor.functorHom_ext
    intro d f
    exact Pointed.Hom.ext (funext fun x => by cases x <;> rfl)
  equivariant p q k h γ τ j a := by
    subst h
    rw [permCongr_rfl]
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.mul rfl (SSet.OpenCube.lift (fun v i => v (γ.symm i)) x)
        (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i))
          (SSet.OpenCube.lift (fun v i => v (τ.symm i)) a)) =
      SSet.OpenCube.lift (fun v i => v ((Equiv.Perm.blockSum p q (γ, τ)).symm i))
        (SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    rw [perm_map f τ a]
    exact perm_mul γ τ x _
  σ_right p q j a t := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i))
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) a)) =
      SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
        (SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    exact (congrArg (SSet.OpenCube.mul rfl x) (snoc_map f t a).symm).trans (mul_snoc x _ _)
  σ_left p q j a t := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
        (SSet.OpenCube.mul rfl x
          (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a)) =
      SSet.OpenCube.lift (fun v i => v ((shufπ p q).symm i))
        (SSet.OpenCube.mul (Nat.add_right_comm p 1 q)
          (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t)) x)
          (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    exact shuffle_mul x _ _

/-- The simplicial sphere spectrum `𝕊`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
abbrev sphA : SSet.SymmetricSpectrum.{0} := SSet.SymmetricSpectrum.sphereSpectrum.{0}

/-- The non-base simplex of `S⁰ = 𝕊₀` given by a `0`-cube.
Catalogue: ht-def-smash-product-of-spectra-3. -/
abbrev someA {j : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 j) : (sphA.X 0).obj j :=
  (some c : Option (SSet.OpenCube.{0} 0 j))

/-- Concatenating with a `0`-cube is the identity.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem mul_cube0 {p : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} p d))
    (c : SSet.OpenCube.{0} 0 d) : SSet.OpenCube.mul (rfl : p + 0 = p) x (some c) = x := by
  cases x with
  | none => rfl
  | some v => exact congrArg some (Subtype.ext (funext fun i => Fin.append_left v.1 c.1 i))

/-- `b_{p,0}` at the non-base vertex of `S⁰` is the identity of `Sᵖ`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem concat_zero_comp {p : ℕ} {W : SPt} {j : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 j)
    (e : Quiver.Hom (V := EnrichedLevel SPt j) (sph p) W) :
    levelHom (C := SPt) ((concat p 0 p rfl).app j (someA c)) ≫ e = e :=
  Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x =>
    congrArg (e.app d f).toFun (mul_cube0 x _))

/-- Concatenation with the basepoint is the zero map.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem concat_none_comp {p q k : ℕ} (h : p + q = k) {W : SPt} {j : SimplexCategoryᵒᵖ}
    (e : Quiver.Hom (V := EnrichedLevel SPt j) (sph k) W) :
    levelHom (C := SPt) ((concat p q k h).app j none) ≫ e = (toLevel SPt j).map 0 :=
  Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => by
    cases x <;> exact (e.app d f).map_point)

/-- `Σ₀` acts trivially on `S⁰ = 𝕊₀`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem actA_zero {j : SimplexCategoryᵒᵖ} (τ : Equiv.Perm (Fin 0)) (c : SSet.OpenCube.{0} 0 j) :
    (sphA.act 0 τ).hom.app j (someA c) = someA (cube0 j) :=
  (normalize_of ⟨_, fun i => i.elim0⟩).trans (congrArg some (cube0_eq _))

/-- The non-base simplices of `S^{q+1}` are `σ_q(u, t)`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem sphA_σ_decomp {q : ℕ} {j : SimplexCategoryᵒᵖ} (u : SSet.OpenCube.{0} (q + 1) j) :
    (sphA.σ q).app j ⟨(some ⟨Fin.init u.1, fun _ => u.2 _⟩ : Option (SSet.OpenCube.{0} q j)),
      u.1 (Fin.last q)⟩ = (some u : Option (SSet.OpenCube.{0} (q + 1) j)) := by
  change SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) (Fin.init u.1) (u.1 (Fin.last q))) =
    some u
  rw [Fin.snoc_init_self]
  exact normalize_of u

section Smash

variable {Z : SymmetricSpectrum SPt} (β : Bimorphism sphereSpectrumSPt sphA Z)

/-- The vertex `b_{n,0}(1) ∈ sS(Sⁿ, Zₙ)₀` of a bimorphism `(𝕊_C, 𝕊) → Z`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
abbrev bVertex (n : ℕ) : (sph n ⟶[SSet.{0}] Z.X n).obj (op (SimplexCategory.mk 0)) :=
  (β.b n 0 n rfl).app (op (SimplexCategory.mk 0)) (someA (cube0 _))

/-- `b_{n,0}` at the non-base vertex of `S⁰` is its vertex in every degree.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem bKey (n : ℕ) (j : SimplexCategoryᵒᵖ) (c : SSet.OpenCube.{0} 0 j) :
    (toLevel SPt j).map (ofVertex (bVertex β n)) = (β.b n 0 n rfl).app j (someA c) := by
  rw [toLevel_ofVertex]
  exact (NatTrans.naturality_apply (β.b n 0 n rfl) (toZero j) (someA (cube0 _))).symm.trans
    (congrArg _ ((sphere0_map_some _ _).trans (congrArg some (cube0_eq c).symm)))

/-- The morphism of spectra `𝕊_C ⟶ Z` of a bimorphism `(𝕊_C, 𝕊) → Z`,
`fₙ = b_{n,0}(−, 1)`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
def smashLift : sphereSpectrumSPt ⟶ Z where
  app n := ofVertex (bVertex β n)
  act n γ := toLevel_zero_injective (by
    rw [Functor.map_comp, Functor.map_comp]
    erw [bKey β n (op (SimplexCategory.mk 0)) (cube0 _)]
    have := β.equivariant n 0 n rfl γ 1 (op (SimplexCategory.mk 0)) (someA (cube0 _))
    rw [blockSum_zero_right, actA_zero] at this
    exact this)
  σ n := by
    ext j t
    have := β.σ_left n 0 j (someA (cube0 j)) t
    rw [blockSum_one_shuffle, toLevel_act_one] at this
    change levelHom ((sphereSpectrumSPt.σ n).app j t) ≫
        (toLevel SPt j).map (ofVertex (bVertex β (n + 1))) =
      (toLevel SPt j).map (ofVertex (bVertex β n)) ≫ levelHom ((Z.σ n).app j t)
    rw [bKey β n j (cube0 j), bKey β (n + 1) j (cube0 j)]
    exact (congrArg (levelHom ((sphereSpectrumSPt.σ n).app j t) ≫ ·)
      (Category.comp_id (obj := EnrichedLevel SPt j) _)).symm.trans this.symm

/-- A bimorphism `(𝕊_C, 𝕊) → Z` factors through concatenation and `smashLift`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem smash_fac : ∀ q p j (a : (sphA.X q).obj j),
    levelHom (C := SPt) ((concat p q (p + q) rfl).app j a) ≫
        (toLevel SPt j).map (Hom.app (smashLift β) (p + q)) =
      levelHom (C := SPt) ((β.b p q (p + q) rfl).app j a) := by
  intro q
  induction q with
  | zero =>
    intro p j a
    cases a with
    | none =>
      exact (concat_none_comp rfl _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base p 0 p rfl) j) PUnit.unit).symm
    | some c => exact (concat_zero_comp c _).trans (bKey β p j c)
  | succ q ih =>
    intro p j a
    cases a with
    | none =>
      exact (concat_none_comp rfl _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base p (q + 1) _ rfl) j)
          PUnit.unit).symm
    | some u =>
      rw [← sphA_σ_decomp u]
      have h1 := SmashProductSanity.push_σ (smashLift β) (p + q) j (u.1 (Fin.last q))
        (concatBimorphism.σ_right p q j (some ⟨Fin.init u.1, fun i => u.2 _⟩) (u.1 (Fin.last q)))
      have h2 : levelHom (C := SPt) ((concatBimorphism.b p q (p + q) rfl).app j
          (some ⟨Fin.init u.1, fun i => u.2 _⟩)) ≫
            (toLevel SPt j).map (Hom.app (smashLift β) (p + q)) =
          levelHom (C := SPt) ((β.b p q (p + q) rfl).app j
            (some ⟨Fin.init u.1, fun i => u.2 _⟩)) := ih p j _
      erw [h2] at h1
      exact h1.trans (β.σ_right p q j (some ⟨Fin.init u.1, fun i => u.2 _⟩)
        (u.1 (Fin.last q))).symm

end Smash

/-- The smash product `𝕊_C ∧ 𝕊 = 𝕊_C` of Schwede, Symmetric spectra, §1 (equation (1.7)), `𝕊` the
unit: the concatenation bimorphism `(𝕊_C, 𝕊) → 𝕊_C` is universal (a bimorphism `b` into `Z` is
`f ∘ concat` for exactly one `f : 𝕊_C ⟶ Z`, `fₙ = b_{n,0}(−, 1)`).
Catalogue: ht-def-smash-product-of-spectra-3. -/
def sphereSmashProduct : SmashProduct sphereSpectrumSPt sphA where
  pt := sphereSpectrumSPt
  ι := concatBimorphism
  universal Z β := by
    refine ⟨smashLift β, fun p q k h j a => ?_, fun g hg => hom_ext_of_app fun n => ?_⟩
    · subst h
      exact smash_fac β q p j a
    · have e := hg n 0 n rfl (op (SimplexCategory.mk 0)) (someA (cube0 _))
      have e' : (toLevel SPt (op (SimplexCategory.mk 0))).map (Hom.app g n) = bVertex β n :=
        (concat_zero_comp _ _).symm.trans e
      exact (ofVertex_toLevel _).symm.trans (congrArg ofVertex e')

/-- Characterisation (Schwede, Symmetric spectra, (1.6)): the concatenation `Sᵖ ∧ S^q → S^{p+q}`
of cube coordinates is a bimorphism `(𝕊_C, 𝕊) → 𝕊_C`. Its `σ_left` square holds with exactly the
shuffle `1 × χ_{1,q}` moving the new coordinate past the `q` coordinates of `S^q`, so a wrong
shuffle or a wrong equivariance in `Bimorphism` makes this false.
Catalogue: ht-def-bimorphism-3. -/
theorem exists_bimorphism_concat :
    ∃ β : Bimorphism sphereSpectrumSPt sphA sphereSpectrumSPt,
      ∀ p q k h, β.b p q k h = concat p q k h :=
  ⟨concatBimorphism, fun _ _ _ _ => rfl⟩

/-- Test (`X ∧ 𝕊 = X` at `X = 𝕊_C`, Schwede, Symmetric spectra, §1): the concatenation
bimorphism `(𝕊_C, 𝕊) → 𝕊_C` is universal, every bimorphism `(𝕊_C, 𝕊) → Z` factors through it by
exactly one map `𝕊_C ⟶ Z` (`fₙ = b_{n,0}(−, 1)`).
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem concatBimorphism_universal (Z : SymmetricSpectrum SPt)
    (β : Bimorphism sphereSpectrumSPt sphA Z) :
    ∃! f : sphereSpectrumSPt ⟶ Z, ∀ p q k h j (a : (sphA.X q).obj j),
      levelHom (C := SPt) ((concatBimorphism.b p q k h).app j a) ≫
          (toLevel SPt j).map (Hom.app f k) = levelHom (C := SPt) ((β.b p q k h).app j a) :=
  sphereSmashProduct.universal Z β

/-- Test (`X ∧ 𝕊 = X` at `X = 𝕊_C`): `𝕊_C` is a smash product of `𝕊_C` and `𝕊`, the instance of
`smashProduct_sphere_unit_statement` at `C = sS`, `X = 𝕊_C`.
Catalogue: ht-def-smash-product-of-spectra-3. -/
theorem smashProduct_sphere_unit_sphere :
    ∃ P : SmashProduct sphereSpectrumSPt sphA, P.pt = sphereSpectrumSPt :=
  ⟨sphereSmashProduct, rfl⟩

/-- Characterisation (`X ⊲₀ S⁰ = X`, Schwede, Symmetric spectra, Example 1.5 at `m = 0`): for every
`X` in `sS` the unit pairing `Xₙ ∧ S⁰ ≅ Xₙ` is universal, every right twisted pairing
`X ⊲₀ S⁰ → Z` factors through it by exactly one map `X ⟶ Z`.
Catalogue: ht-con-twisted-smash-product. -/
theorem rightUnitPairing_universal (X Z : SymmetricSpectrum SPt)
    (β : RightTwistedPairing 0 X S0 Z) :
    ∃! g : X ⟶ Z, ∀ n k h j (l : S0.V.right.obj j),
      levelHom (C := SPt) (((rightUnitPairing X).f n k h).app j l) ≫
          (toLevel SPt j).map (Hom.app g k) = levelHom (C := SPt) ((β.f n k h).app j l) :=
  (rightUnitSmash X).universal Z β

/-- The `Σ₂`-object `S²` of `sS`, `Σ₂` swapping the two cube coordinates.
Catalogue: ht-con-twisted-smash-product. -/
abbrev S2C : Action SPt (Equiv.Perm (Fin 2)) := levelAction sphereSpectrumSPt 2

/-- The based `Σ₁`-simplicial set `S¹ = 𝕊₁`.
Catalogue: ht-con-twisted-smash-product. -/
abbrev S1 : Action PointedSSet.{0} (Equiv.Perm (Fin 1)) := levelActionSSet sphA 1

/-- The based `Σ₂`-simplicial set `S² = 𝕊₂`, `Σ₂` swapping the two coordinates.
Catalogue: ht-con-twisted-smash-product. -/
abbrev S2 : Action PointedSSet.{0} (Equiv.Perm (Fin 2)) := levelActionSSet sphA 2

/-- Model (`m = 2`, Schwede, Symmetric spectra, Example 1.5): the left twisted pairing
`S² ⊳₂ 𝕊 → 𝕊_C`, `fₙ : S² ∧ Sⁿ → S^{2+n}` the concatenation, `Σ₂ × Σₙ`-equivariant through the
block sum with `Σ₂` permuting the `S²` coordinates (the row `p = 2` of the concatenation
bimorphism).
Catalogue: ht-con-twisted-smash-product. -/
def leftPairingSphereTwo : LeftTwistedPairing 2 S2C sphA sphereSpectrumSPt :=
  leftPairingOfBimorphism concatBimorphism 2

/-- Model (`m = 1`, Schwede, Symmetric spectra, Example 1.5): the right twisted pairing
`𝕊_C ⊲₁ S¹ → 𝕊_C`, `fₙ : Sⁿ ∧ S¹ → S^{n+1}` the concatenation; its structure-map square holds with
the non-trivial shuffle `1ₙ × χ_{1,1}` (the column `q = 1` of the concatenation bimorphism).
Catalogue: ht-con-twisted-smash-product. -/
def rightPairingSphereOne : RightTwistedPairing 1 sphereSpectrumSPt S1 sphereSpectrumSPt :=
  rightPairingOfBimorphism concatBimorphism 1

/-- Model (`m = 2`): the right twisted pairing `𝕊_C ⊲₂ S² → 𝕊_C` by concatenation, with `Σ₂`
swapping the `S²` coordinates and the shuffle `1ₙ × χ_{1,2}` (the column `q = 2`).
Catalogue: ht-con-twisted-smash-product. -/
def rightPairingSphereTwo : RightTwistedPairing 2 sphereSpectrumSPt S2 sphereSpectrumSPt :=
  rightPairingOfBimorphism concatBimorphism 2

/-- Statement (unproved; Schwede, Symmetric spectra, Example 1.5, `C = sS`): for some
comparison of the two encodings of based simplicial sets (`Ψ : PointedSSet ⥤ sS`, `ψ` a
simplexwise bijection natural in the simplex and in `K`, basepoint to basepoint) and of symmetric
spectra of simplicial sets (`Φ : Sp(sS) → Sp_sS`, `φ` a simplexwise bijection of levels natural in
the simplex and compatible with basepoints, `Σₙ`-actions and `σ`), every left twisted smash product
`L ⊳ₘ X` is isomorphic to every right twisted smash product `X ⊲ₘ L`, and `X ⊲₁ S⁰` is the induced
spectrum `⊳X` of Example I.3.17.
Catalogue: ht-con-twisted-smash-product. -/
def twistedSmash_test_sS_statement : Prop :=
  ∃ (Φ : SymmetricSpectrum SPt → SSet.SymmetricSpectrum.{0}) (Ψ : PointedSSet.{0} ⥤ SPt)
    (φ : ∀ X n j, ((Φ X).X n).obj j ≃ (X.X n).obj j)
    (ψ : ∀ (K : PointedSSet.{0}) j, K.right.obj j ≃ (Ψ.obj K).obj j),
    (∀ K j j' (θ : j ⟶ j') x, ψ K j' (K.right.map θ x) = ((Ψ.obj K).map θ).toFun (ψ K j x)) ∧
    (∀ K j u, ψ K j (K.hom.app j u) = ((Ψ.obj K).obj j).point) ∧
    (∀ (K K' : PointedSSet.{0}) (f : K ⟶ K') j x,
      ψ K' j (f.right.app j x) = ((Ψ.map f).app j).toFun (ψ K j x)) ∧
    (∀ X n j j' (θ : j ⟶ j') a,
      φ X n j' (((Φ X).X n).map θ a) = ((X.X n).map θ).toFun (φ X n j a)) ∧
    (∀ X n j u, φ X n j (((Φ X).base n).app j u) = ((X.X n).obj j).point) ∧
    (∀ X n γ j a,
      φ X n j (((Φ X).act n γ).hom.app j a) = ((X.act n γ).hom.app j).toFun (φ X n j a)) ∧
    (∀ X n j a t, φ X (n + 1) j (((Φ X).σ n).app j ⟨a, t⟩) =
      ((levelHom (C := SPt) ((X.σ n).app j t)).app j (𝟙 j)).toFun (φ X n j a)) ∧
    (∀ m X (L : Action PointedSSet.{0} (Equiv.Perm (Fin m)))
      (P : LeftTwistedSmash m ((Ψ.mapAction (Equiv.Perm (Fin m))).obj L) (Φ X))
      (Q : RightTwistedSmash m X L), Nonempty (P.pt ≅ Q.pt)) ∧
    ∀ X (Q : RightTwistedSmash 1 X (Action.trivial (Equiv.Perm (Fin 1)) sphere0)),
      Nonempty (Φ Q.pt ≅ SSet.SymmetricSpectrum.inducedSpectrum (Φ X))

/-- Statement (unproved; Schwede, Symmetric spectra, §1, after (1.7), `C = sS`): for some
comparison of the two encodings of based simplicial sets and of symmetric spectra of simplicial
sets (`Φ`, `Ψ`, `φ`, `ψ` with the clauses of `twistedSmash_test_sS_statement`), the mixed smash
product `X ∧ A` of `X ∈ Sp(sS)` and `A ∈ Sp_sS` is, under `Φ`, the internal smash product
`Φ X ∧ A` of Section I.5, whenever the latter exists.
Catalogue: ht-def-smash-product-of-spectra-3. -/
def smashProduct_test_sS_statement : Prop :=
  ∃ (Φ : SymmetricSpectrum SPt → SSet.SymmetricSpectrum.{0}) (Ψ : PointedSSet.{0} ⥤ SPt)
    (φ : ∀ X n j, ((Φ X).X n).obj j ≃ (X.X n).obj j)
    (ψ : ∀ (K : PointedSSet.{0}) j, K.right.obj j ≃ (Ψ.obj K).obj j),
    (∀ K j j' (θ : j ⟶ j') x, ψ K j' (K.right.map θ x) = ((Ψ.obj K).map θ).toFun (ψ K j x)) ∧
    (∀ K j u, ψ K j (K.hom.app j u) = ((Ψ.obj K).obj j).point) ∧
    (∀ (K K' : PointedSSet.{0}) (f : K ⟶ K') j x,
      ψ K' j (f.right.app j x) = ((Ψ.map f).app j).toFun (ψ K j x)) ∧
    (∀ X n j j' (θ : j ⟶ j') a,
      φ X n j' (((Φ X).X n).map θ a) = ((X.X n).map θ).toFun (φ X n j a)) ∧
    (∀ X n j u, φ X n j (((Φ X).base n).app j u) = ((X.X n).obj j).point) ∧
    (∀ X n γ j a,
      φ X n j (((Φ X).act n γ).hom.app j a) = ((X.act n γ).hom.app j).toFun (φ X n j a)) ∧
    (∀ X n j a t, φ X (n + 1) j (((Φ X).σ n).app j ⟨a, t⟩) =
      ((levelHom (C := SPt) ((X.σ n).app j t)).app j (𝟙 j)).toFun (φ X n j a)) ∧
    ∀ (X : SymmetricSpectrum SPt) (A : SSet.SymmetricSpectrum.{0})
      [(SSet.SymmetricSpectrum.bimorphisms (Φ X) A).IsCorepresentable] (P : SmashProduct X A),
      Nonempty (Φ P.pt ≅ SSet.SymmetricSpectrum.smash (Φ X) A)

end

end CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity.IndModel

noncomputable section

open Opposite

attribute [local instance] instHasZeroMorphismsSPt

/-- `(P × K)₊` as a simplicial set. -/
def plusSSet (K : SSet.{0}) (P : Type) : SSet.{0} where
  obj d := Option (P × K.obj d)
  map θ := ↾Option.map fun p => (p.1, K.map θ p.2)
  map_id d := ConcreteCategory.hom_ext _ _ fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_id d) p.2)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_comp f g) p.2)

/-- `S⁰ = ∗₊` as a based simplicial set. -/
abbrev sphere0' : PointedSSet.{0} :=
  Under.mk ({ app := fun _ => ↾fun _ => none } : 𝟙_ SSet.{0} ⟶ plusSSet (𝟙_ SSet.{0}) Unit)

/-- `S⁰ = ∗₊` with the trivial `Σ₁`-action. -/
abbrev S01 : Action PointedSSet.{0} (Equiv.Perm (Fin 1)) := Action.trivial _ sphere0'

/-- The non-base simplex of `S⁰ = ∗₊`, as a based simplicial set. -/
abbrev oneR (d : SimplexCategoryᵒᵖ) : S01.V.right.obj d :=
  (some ((), PUnit.unit) : Option (Unit × (𝟙_ SSet.{0}).obj d))

/-- The constant `d`-simplex of `Δ[1]` at the vertex `0` (the marker of a summand). -/
def c0 (d : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{0}).obj d :=
  (Δ[1] : SSet.{0}).map (toZero d) (SSet.stdSimplex.const 1 0 (op (SimplexCategory.mk 0)))

/-- Simplicial operators fix the marker. -/
theorem c0_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    (Δ[1] : SSet.{0}).map θ (c0 d) = c0 d' := by
  unfold c0
  rw [← Functor.map_comp_apply, toZero_unique (toZero d ≫ θ)]

/-- `(i, v)` is a simplex of the summand `i`: marker at `i`, interior elsewhere. -/
def IValid {k : ℕ} {d : SimplexCategoryᵒᵖ} (i : Fin k) (v : Fin k → (Δ[1] : SSet.{0}).obj d) :
    Prop :=
  v i = c0 d ∧ ∀ j, j ≠ i → SSet.CubeInterior d (v j)

/-- The non-base `d`-simplices of `(⊳𝕊_C)ₖ`. -/
abbrev ICell (k : ℕ) (d : SimplexCategoryᵒᵖ) : Type :=
  {p : Fin k × (Fin k → (Δ[1] : SSet.{0}).obj d) // IValid p.1 p.2}

open Classical in
/-- `(i, v)` as a simplex of `(⊳𝕊_C)ₖ`, the basepoint if it is not valid. -/
def inorm {k : ℕ} {d : SimplexCategoryᵒᵖ} (i : Fin k) (v : Fin k → (Δ[1] : SSet.{0}).obj d) :
    Option (ICell k d) :=
  if h : IValid i v then some ⟨(i, v), h⟩ else none

/-- A valid pair normalizes to itself. -/
theorem inorm_of {k : ℕ} {d : SimplexCategoryᵒᵖ} (p : ICell k d) : inorm p.1.1 p.1.2 = some p :=
  dif_pos p.2

/-- An invalid pair normalizes to the basepoint. -/
theorem inorm_of_not {k : ℕ} {d : SimplexCategoryᵒᵖ} (i : Fin k)
    (v : Fin k → (Δ[1] : SSet.{0}).obj d) (h : ¬IValid i v) : inorm i v = none :=
  dif_neg h

/-- An operation on marked tuples applied to `(⊳𝕊_C)ₖ`, the basepoint going to the
basepoint. -/
def ilift {k k' : ℕ} {d d' : SimplexCategoryᵒᵖ} (F : Fin k → Fin k')
    (G : (Fin k → (Δ[1] : SSet.{0}).obj d) → Fin k' → (Δ[1] : SSet.{0}).obj d')
    (x : Option (ICell k d)) : Option (ICell k' d') :=
  x.bind fun p => inorm (F p.1.1) (G p.1.2)

/-- Lifting the identity is the identity. -/
theorem ilift_id {k : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (ICell k d)) :
    ilift id id x = x := by
  cases x with
  | none => rfl
  | some p => exact inorm_of p

/-- Lifts compose when the outer operation reflects validity. -/
theorem ilift_ilift {k k' k'' : ℕ} {d d' d'' : SimplexCategoryᵒᵖ} (F : Fin k → Fin k')
    (G : (Fin k → (Δ[1] : SSet.{0}).obj d) → Fin k' → (Δ[1] : SSet.{0}).obj d')
    (F' : Fin k' → Fin k'')
    (G' : (Fin k' → (Δ[1] : SSet.{0}).obj d') → Fin k'' → (Δ[1] : SSet.{0}).obj d'')
    (hG : ∀ p : ICell k d, IValid (F' (F p.1.1)) (G' (G p.1.2)) → IValid (F p.1.1) (G p.1.2))
    (x : Option (ICell k d)) : ilift F' G' (ilift F G x) = ilift (F' ∘ F) (G' ∘ G) x := by
  cases x with
  | none => rfl
  | some p =>
    show (inorm (F p.1.1) (G p.1.2)).bind _ = inorm (F' (F p.1.1)) (G' (G p.1.2))
    by_cases h : IValid (F p.1.1) (G p.1.2)
    · rw [inorm_of ⟨(F p.1.1, G p.1.2), h⟩]
      rfl
    · rw [inorm_of_not _ _ h, inorm_of_not _ _ fun h' => h (hG p h')]
      rfl

/-- Lifts of pointwise equal operations agree. -/
theorem ilift_congr {k k' : ℕ} {d d' : SimplexCategoryᵒᵖ} {F F' : Fin k → Fin k'}
    {G G' : (Fin k → (Δ[1] : SSet.{0}).obj d) → Fin k' → (Δ[1] : SSet.{0}).obj d'}
    (hF : ∀ i, F i = F' i) (hG : ∀ v i, G v i = G' v i) (x : Option (ICell k d)) :
    ilift F G x = ilift F' G' x := by
  obtain rfl : F = F' := funext hF
  obtain rfl : G = G' := funext fun v => funext (hG v)
  rfl

/-- Faces of a valid pair with interior faces off the marker are valid. -/
theorem valid_face {k : ℕ} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (p : ICell k d)
    (h : ∀ j, j ≠ p.1.1 → SSet.CubeInterior d' ((Δ[1] : SSet.{0}).map θ (p.1.2 j))) :
    IValid p.1.1 (fun j => (Δ[1] : SSet.{0}).map θ (p.1.2 j)) :=
  ⟨by simp only [p.2.1, c0_map], h⟩

/-- Permuting a valid pair gives a valid pair. -/
theorem valid_perm {k : ℕ} {d : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin k)) (p : ICell k d) :
    IValid (γ p.1.1) (fun j => p.1.2 (γ.symm j)) :=
  ⟨by simp only [Equiv.symm_apply_apply, p.2.1], fun j hj => p.2.2 _ fun h => hj (by
    rw [← h, Equiv.apply_symm_apply])⟩

/-- The level `(⊳𝕊_C)ₖ` in `sS`. -/
def ind (k : ℕ) : SPt where
  obj d := ⟨Option (ICell k d), none⟩
  map θ := ⟨ilift id fun v j => (Δ[1] : SSet.{0}).map θ (v j), rfl⟩
  map_id d := Pointed.Hom.ext (funext fun x => by
    change ilift id (fun v j => (Δ[1] : SSet.{0}).map (𝟙 d) (v j)) x = x
    simp only [Functor.map_id_apply]
    exact ilift_id x)
  map_comp f g := Pointed.Hom.ext (funext fun x => by
    change ilift id (fun v j => (Δ[1] : SSet.{0}).map (f ≫ g) (v j)) x =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map g (v j))
        (ilift id (fun v j => (Δ[1] : SSet.{0}).map f (v j)) x)
    refine Eq.trans ?_ (ilift_ilift _ _ _ _ (fun p h => valid_face f p fun j hj =>
      interior_of_map g _ (h.2 j hj)) x).symm
    simp only [Functor.map_comp_apply]
    rfl)

/-- `γ ∈ Σₖ` acting on `(⊳𝕊_C)ₖ`, `(i, v) ↦ (γ i, v ∘ γ⁻¹)`. -/
def indPerm {k : ℕ} (γ : Equiv.Perm (Fin k)) : ind k ⟶ ind k where
  app d := ⟨ilift γ fun v j => v (γ.symm j), rfl⟩
  naturality d d' θ := Pointed.Hom.ext (funext fun x => by
    change ilift γ (fun v j => v (γ.symm j))
        (ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) x) =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (ilift γ (fun v j => v (γ.symm j)) x)
    refine (ilift_ilift _ _ _ _ (fun p h => valid_face θ p fun j hj => by
        simpa only [Equiv.symm_apply_apply] using h.2 (γ j) fun e => hj (γ.injective e)) x).trans
      (Eq.trans ?_ (ilift_ilift γ (fun v j => v (γ.symm j)) id
        (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (fun p _ => valid_perm γ p) x).symm)
    rfl)

/-- Composition of the permutation actions. -/
theorem indPerm_comp {k : ℕ} (γ δ : Equiv.Perm (Fin k)) :
    indPerm δ ≫ indPerm γ = indPerm (γ * δ) :=
  NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => by
    change ilift γ (fun v j => v (γ.symm j)) (ilift δ (fun v j => v (δ.symm j)) x) =
      ilift (γ * δ) (fun v j => v ((γ * δ).symm j)) x
    exact ilift_ilift _ _ _ _ (fun p _ => valid_perm δ p) x))

/-- The identity permutation acts trivially. -/
theorem indPerm_one {k : ℕ} : indPerm (1 : Equiv.Perm (Fin k)) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => ilift_id x))

/-- The `Σₖ`-action on `(⊳𝕊_C)ₖ`. -/
def indAction (k : ℕ) : Equiv.Perm (Fin k) →* Aut (ind k) where
  toFun γ :=
    { hom := indPerm γ
      inv := indPerm γ⁻¹
      hom_inv_id := by rw [indPerm_comp, inv_mul_cancel, indPerm_one]
      inv_hom_id := by rw [indPerm_comp, mul_inv_cancel, indPerm_one] }
  map_one' := Iso.ext indPerm_one
  map_mul' γ δ := Iso.ext (indPerm_comp γ δ).symm

/-- `σₖ(t) : (⊳𝕊_C)ₖ → (⊳𝕊_C)ₖ₊₁`, appending the coordinate `t` (the summand `i` going to
the summand `i`). -/
def indσ (k : ℕ) : (Δ[1] : SSet.{0}) ⟶ (ind k ⟶[SSet.{0}] ind (k + 1)) :=
  (Functor.functorHomEquiv (ind k) (ind (k + 1)) Δ[1]).symm
    { app := fun d t => ⟨fun x => ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v t) x,
        rfl⟩
      naturality := fun {d e} g t => Pointed.Hom.ext (funext fun x => by
        change ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v
            ((Δ[1] : SSet.{0}).map g t))
            (ilift id (fun v j => (Δ[1] : SSet.{0}).map g (v j)) x) =
          ilift id (fun v j => (Δ[1] : SSet.{0}).map g (v j))
            (ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v t) x)
        refine (ilift_ilift _ _ _ _ (fun p h => valid_face g p fun j hj => by
            simpa only [Fin.snoc_castSucc] using
              h.2 j.castSucc fun e => hj (Fin.castSucc_injective _ e)) x).trans
          (Eq.trans ?_ (ilift_ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v t) id
            (fun v j => (Δ[1] : SSet.{0}).map g (v j)) (fun p h =>
              ⟨by simpa only [Fin.snoc_castSucc] using p.2.1,
                fun j hj => interior_of_map g _ (h.2 j hj)⟩) x).symm)
        exact ilift_congr (fun _ => rfl) (fun v j => congrFun (Fin.comp_snoc
          (fun s => (Δ[1] : SSet.{0}).map g s) v t).symm j) x) }

/-- The iterated structure map of `⊳𝕊_C` is concatenation (the summand `i` going to the
summand `i`). -/
theorem iter_indσ (k : ℕ) (e : SimplexCategoryᵒᵖ) : ∀ m (w : Fin m → (Δ[1] : SSet.{0}).obj e)
    (d : SimplexCategoryᵒᵖ) (f : e ⟶ d) (x : (ind k).obj d),
    ((iterStructureMap indσ k e m w : (ind k ⟶[SSet.{0}] ind (k + m)).obj e).app d f).toFun x =
      ilift (Fin.castAdd m) (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (w i)) x := by
  intro m
  induction m with
  | zero =>
    intro w d f x
    exact ((ilift_congr (fun _ => rfl) (fun v i => Fin.append_left v _ i) x).trans
      (ilift_id x)).symm
  | succ m ih =>
    intro w d f x
    change ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v
      ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
        (((iterStructureMap indσ k e m (Fin.init w) : (ind k ⟶[SSet.{0}] ind (k + m)).obj e).app
          d f).toFun x) = _
    refine (congrArg _ (ih (Fin.init w) d f x)).trans ?_
    have hv : ∀ p : ICell k d, IValid (Fin.castSucc (Fin.castAdd m p.1.1))
        (Fin.snoc (α := fun _ => _) (Fin.append p.1.2 fun i => (Δ[1] : SSet.{0}).map f
          (Fin.init w i)) ((Δ[1] : SSet.{0}).map f (w (Fin.last m)))) →
        IValid (Fin.castAdd m p.1.1)
          (Fin.append p.1.2 fun i => (Δ[1] : SSet.{0}).map f (Fin.init w i)) :=
      fun p h => ⟨by rw [Fin.append_left]; exact p.2.1, fun j hj => by
        simpa only [Fin.snoc_castSucc] using
          h.2 j.castSucc fun e => hj (Fin.castSucc_injective _ e)⟩
    refine (ilift_ilift _ _ _ _ hv x).trans (ilift_congr (fun _ => Fin.ext rfl) (fun v i => ?_) x)
    exact congrFun ((Fin.append_snoc v _ _).symm.trans (congrArg (Fin.append v)
      (Fin.snoc_init_self (α := fun _ => _) fun i => (Δ[1] : SSet.{0}).map f (w i)))) i

/-- The induction `⊳𝕊_C` of the sphere spectrum of `sS` (Schwede, Symmetric spectra, Example 1.5,
`⊳X = X ⊲₁ S⁰`): level `k` the wedge over `i ∈ k` of copies of `Sᵏ⁻¹`, `Σₖ` permuting the summands
and the coordinates, `σ` appending a coordinate inside each summand.
Catalogue: ht-con-twisted-smash-product. -/
def indSpec : SymmetricSpectrum SPt where
  X := ind
  act := indAction
  σ := indσ
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => ?_)
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    cases x with
    | none => rfl
    | some p =>
      refine inorm_of_not _ _ fun h => ?_
      have h' := h.2 (Fin.last n) (Fin.castSucc_ne_last _).symm
      simp only [Fin.snoc_last] at h'
      exact h' ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map f ht)
  equivariant n m γ τ k w := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    let B := Equiv.Perm.blockSum n m (γ, τ)
    let w' : Fin m → (Δ[1] : SSet.{0}).obj d := fun j => (Δ[1] : SSet.{0}).map f (w j)
    refine (iter_indσ n k m (fun i => w (τ.symm i)) d f
      (ilift γ (fun v j => v (γ.symm j)) x)).trans (Eq.trans ?_ (congrArg
        (ilift B fun v j => v (B.symm j)) (iter_indσ n k m w d f x)).symm)
    have hv : ∀ p : ICell n d, IValid (B (Fin.castAdd m p.1.1))
        (fun j => Fin.append p.1.2 w' (B.symm j)) → IValid (Fin.castAdd m p.1.1)
          (Fin.append p.1.2 w') :=
      fun p h => ⟨by rw [Fin.append_left]; exact p.2.1, fun j hj => by
        simpa only [Equiv.symm_apply_apply] using h.2 (B j) fun e => hj (B.injective e)⟩
    refine (ilift_ilift _ _ _ _ (fun p _ => valid_perm γ p) x).trans (Eq.trans
      (ilift_congr (fun i => (blockSum_castAdd γ τ i).symm) (fun v i => ?_) x)
      (ilift_ilift _ _ _ _ hv x).symm)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w')
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w' _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w')
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w' _)).symm

/-- A permuted tuple agrees with `G` when it does so before permuting. -/
theorem perm_fun_eq {k : ℕ} {α : Type} (π : Equiv.Perm (Fin k)) (F G : Fin k → α)
    (h : ∀ j, F j = G (π j)) : (fun j => F (π.symm j)) = G :=
  funext fun j => (h _).trans (congrArg G (π.apply_symm_apply j))

/-- The summand `last` of `(⊳𝕊_C)ₙ₊₁`, `v ↦ (last, (v, c0))`. -/
def insC {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n d) : ICell (n + 1) d :=
  ⟨(Fin.last n, Fin.snoc (α := fun _ => _) v.1 (c0 d)), by
    refine ⟨by simp only [Fin.snoc_last], fun j hj => ?_⟩
    obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    simpa only [Fin.snoc_castSucc] using v.2 m⟩

/-- The inclusion `Sⁿ → (⊳𝕊_C)ₖ` of the summand `last`, for `n + 1 = k`. -/
def insO {n k : ℕ} (h : n + 1 = k) {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} n d)) :
    Option (ICell k d) :=
  match k, h with
  | _, rfl => x.map insC

/-- The inclusion of the summand `last` commutes with faces. -/
theorem insC_map {n : ℕ} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : Option (SSet.OpenCube.{0} n d)) :
    (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x).map insC =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (x.map insC) := by
  cases x with
  | none => rfl
  | some v =>
    change Option.map insC (SSet.OpenCube.normalize _) = inorm (Fin.last n) _
    have e : (fun j => (Δ[1] : SSet.{0}).map θ (Fin.snoc (α := fun _ => _) v.1 (c0 d) j)) =
        Fin.snoc (α := fun _ => _) (fun i => (Δ[1] : SSet.{0}).map θ (v.1 i)) (c0 d') :=
      (Fin.comp_snoc (fun s => (Δ[1] : SSet.{0}).map θ s) v.1 (c0 d)).trans
        (congrArg (Fin.snoc (α := fun _ => _) (fun i => (Δ[1] : SSet.{0}).map θ (v.1 i)))
          (c0_map θ))
    by_cases hv : ∀ i, SSet.CubeInterior d' ((Δ[1] : SSet.{0}).map θ (v.1 i))
    · rw [normalize_of ⟨_, hv⟩]
      exact (inorm_of (insC ⟨_, hv⟩)).symm.trans (congrArg (inorm (Fin.last n)) e).symm
    · rw [normalize_of_not _ hv, inorm_of_not]
      · rfl
      · exact fun h => hv fun i => by
          have h' : SSet.CubeInterior d' ((Δ[1] : SSet.{0}).map θ
              (Fin.snoc (α := fun _ => _) v.1 (c0 d) i.castSucc)) :=
            h.2 i.castSucc (Fin.castSucc_ne_last i)
          simpa only [Fin.snoc_castSucc] using h'

/-- `σ` on the summand `last` is `1 × χ_{1,1}` after the summand `last` of `σ`. -/
theorem insC_σ {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n d)
    (t : (Δ[1] : SSet.{0}).obj d) :
    inorm (Fin.castSucc (Fin.last n))
        (Fin.snoc (α := fun _ => _) (Fin.snoc (α := fun _ => _) v.1 (c0 d)) t) =
      ilift (shufπ n 1) (fun u j => u ((shufπ n 1).symm j))
        ((SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 t)).map insC) := by
  by_cases ht : SSet.CubeInterior d t
  · have hw : ∀ i, SSet.CubeInterior d (Fin.snoc (α := fun _ => _) v.1 t i) := fun i => by
      refine Fin.lastCases ?_ (fun m => ?_) i
      · simpa only [Fin.snoc_last] using ht
      · simpa only [Fin.snoc_castSucc] using v.2 m
    rw [normalize_of ⟨_, hw⟩]
    have h1 : shufπ n 1 (Fin.last (n + 1)) = Fin.castSucc (Fin.last n) :=
      (congrArg (shufπ n 1) (Fin.ext (by simp) :
        Fin.last (n + 1) = Fin.natAdd n (0 : Fin 1).succ)).trans
        ((shufπ_natAdd_succ n 1 0).trans (Fin.ext (by simp)))
    have h2 : shufπ n 1 (Fin.castSucc (Fin.last n)) = Fin.last (n + 1) :=
      (congrArg (shufπ n 1) (Fin.ext (by simp) :
        Fin.castSucc (Fin.last n) = Fin.natAdd n (0 : Fin (1 + 1)))).trans
        (shufπ_natAdd_zero n 1)
    have h3 : ∀ m : Fin n, shufπ n 1 (Fin.castSucc (Fin.castSucc m)) =
        Fin.castSucc (Fin.castSucc m) := fun m =>
      (congrArg (shufπ n 1) (Fin.ext rfl :
        Fin.castSucc (Fin.castSucc m) = Fin.castAdd (1 + 1) m)).trans
        ((shufπ_castAdd n 1 m).trans (Fin.ext rfl))
    have e := perm_fun_eq (shufπ n 1)
      (Fin.snoc (α := fun _ => _) (Fin.snoc (α := fun _ => _) v.1 t) (c0 d))
      (Fin.snoc (α := fun _ => _) (Fin.snoc (α := fun _ => _) v.1 (c0 d)) t) fun j => by
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [h1, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
        · refine Fin.lastCases ?_ (fun m => ?_) j
          · rw [h2, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
          · rw [h3, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    change _ = inorm (shufπ n 1 (Fin.last (n + 1))) _
    rw [h1]
    exact congrArg _ e.symm
  · rw [normalize_of_not _ fun h => ht (by simpa only [Fin.snoc_last] using h (Fin.last n))]
    refine inorm_of_not _ _ fun h => ht ?_
    simpa only [Fin.snoc_last] using h.2 (Fin.last (n + 1)) (Fin.castSucc_ne_last _).symm

/-- Permuting the summand `last` by `γ × 1` is the summand `last` of the permuted cube. -/
theorem insC_perm {n : ℕ} {d : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 1))
    (v : SSet.OpenCube.{0} n d) :
    inorm (Equiv.Perm.blockSum n 1 (γ, τ) (Fin.last n))
        (fun j => Fin.snoc (α := fun _ => _) v.1 (c0 d) ((Equiv.Perm.blockSum n 1 (γ, τ)).symm j)) =
      some (insC ⟨fun i => v.1 (γ.symm i), fun _ => v.2 _⟩) := by
  have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
  have h1 : Equiv.Perm.blockSum n 1 (γ, τ) (Fin.last n) = Fin.last n := by
    rw [hl, blockSum_natAdd, Subsingleton.elim (τ 0) 0]
  have e := perm_fun_eq (Equiv.Perm.blockSum n 1 (γ, τ)) (Fin.snoc (α := fun _ => _) v.1 (c0 d))
    (Fin.snoc (α := fun _ => _) (fun i => v.1 (γ.symm i)) (c0 d)) fun j => by
      refine Fin.lastCases ?_ (fun m => ?_) j
      · rw [h1, Fin.snoc_last, Fin.snoc_last]
      · have h2 : Equiv.Perm.blockSum n 1 (γ, τ) (Fin.castSucc m) = Fin.castSucc (γ m) :=
          blockSum_castAdd γ τ m
        rw [h2, Fin.snoc_castSucc, Fin.snoc_castSucc, Equiv.symm_apply_apply]
  rw [h1, e]
  exact inorm_of (insC ⟨fun i => v.1 (γ.symm i), fun _ => v.2 _⟩)

/-- The inclusion `Xₙ ∧ S⁰ → (X ⊲₁ S⁰)ₖ` of the summand `last` for `X = 𝕊_C`. -/
def indIncl (n k : ℕ) (h : n + 1 = k) : S01.V.right ⟶ (sph n ⟶[SSet.{0}] ind k) :=
  (Functor.functorHomEquiv (sph n) (ind k) S01.V.right).symm
    { app := fun d (l : Option (Unit × (𝟙_ SSet.{0}).obj d)) =>
        ⟨fun x => l.bind fun _ => insO h x, by cases l <;> subst h <;> rfl⟩
      naturality := fun θ l => Pointed.Hom.ext (funext fun x => by
        subst h
        cases l with
        | none => rfl
        | some q => exact insC_map θ x) }

/-- The right twisted pairing `𝕊_C ⊲₁ S⁰ → ⊳𝕊_C` (Schwede, Symmetric spectra, Example 1.5, `m = 1`):
`fₙ : Sⁿ ∧ S⁰ → (⊳𝕊_C)ₙ₊₁` the inclusion of the summand `last`, `v ↦ (v, ∗)`.
Catalogue: ht-con-twisted-smash-product. -/
def indPairing : RightTwistedPairing 1 sphereSpectrumSPt S01 indSpec where
  f := indIncl
  base n k h := by
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl)
  equivariant n k h γ τ j l := by
    subst h
    rw [permCongr_rfl]
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · rfl
    rcases x with _ | v
    · rfl
    exact (congrArg (Option.map insC)
      (normalize_of ⟨fun i => v.1 (γ.symm i), fun _ => v.2 _⟩)).trans
      (insC_perm γ τ v).symm
  σ n j l t := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · rfl
    rcases x with _ | v
    · rfl
    exact insC_σ v ((Δ[1] : SSet.{0}).map f t)

/-- The summand `α last` of `(⊳𝕊_C)ₙ₊₁`, the translate by `α` of the summand `last`. -/
def ecell {n : ℕ} {d : SimplexCategoryᵒᵖ} (α : Equiv.Perm (Fin (n + 1)))
    (w : SSet.OpenCube.{0} n d) : ICell (n + 1) d :=
  ⟨(α (Fin.last n), fun j => Fin.snoc (α := fun _ => _) w.1 (c0 d) (α.symm j)),
    valid_perm α (insC w)⟩

/-- The cube of a simplex of the summand `i`, read off after the transposition
`(i last)`. -/
def cut {n : ℕ} {d : SimplexCategoryᵒᵖ} (p : ICell (n + 1) d) : SSet.OpenCube.{0} n d :=
  ⟨fun m => p.1.2 (Equiv.swap p.1.1 (Fin.last n) (Fin.castSucc m)), fun m => p.2.2 _ fun h =>
    Fin.castSucc_ne_last m (by rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h)⟩

/-- Every simplex of `(⊳𝕊_C)ₙ₊₁` is a translate of the summand `last`. -/
theorem cell_eq {n : ℕ} {d : SimplexCategoryᵒᵖ} (p : ICell (n + 1) d) :
    p = ecell (Equiv.swap p.1.1 (Fin.last n)) (cut p) := by
  have key : ∀ y, Fin.snoc (α := fun _ => _) (cut p).1 (c0 d) y =
      p.1.2 (Equiv.swap p.1.1 (Fin.last n) y) := fun y => by
    refine Fin.lastCases ?_ (fun m => ?_) y
    · rw [Fin.snoc_last, Equiv.swap_apply_right, p.2.1]
    · rw [Fin.snoc_castSucc]
      rfl
  refine Subtype.ext (Prod.ext (Equiv.swap_apply_right _ _).symm (funext fun j => ?_))
  change p.1.2 j = Fin.snoc (α := fun _ => _) (cut p).1 (c0 d)
    ((Equiv.swap p.1.1 (Fin.last n)).symm j)
  rw [Equiv.symm_swap, key, Equiv.swap_apply_self]

/-- A permutation of `n + 1` fixing `last` is a block sum `ρ × 1`. -/
theorem exists_blockSum {n : ℕ} (μ : Equiv.Perm (Fin (n + 1))) (hμ : μ (Fin.last n) = Fin.last n) :
    ∃ ρ : Equiv.Perm (Fin n), Equiv.Perm.blockSum n 1 (ρ, 1) = μ := by
  let e : Option (Fin n) ≃ Option (Fin n) := finSuccEquivLast.symm.trans (μ.trans finSuccEquivLast)
  have key : ∀ m, Fin.castSucc (Equiv.removeNone e m) = μ (Fin.castSucc m) := fun m => by
    have hs : ∃ x', e (some m) = some x' := by
      rcases hx : e (some m) with _ | x'
      · exfalso
        have h1 : finSuccEquivLast (μ (Fin.castSucc m)) = finSuccEquivLast (μ (Fin.last n)) := by
          rw [hμ, finSuccEquivLast_last, ← finSuccEquivLast_symm_some]
          exact hx
        exact Fin.castSucc_ne_last m (μ.injective (finSuccEquivLast.injective h1))
      · exact ⟨x', rfl⟩
    have h2 := Equiv.removeNone_some e hs
    apply finSuccEquivLast.injective
    rw [finSuccEquivLast_castSucc, h2]
    change finSuccEquivLast (μ (finSuccEquivLast.symm (some m))) = _
    rw [finSuccEquivLast_symm_some]
  refine ⟨Equiv.removeNone e, Equiv.ext fun i => ?_⟩
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
    rw [hμ, hl, blockSum_natAdd]
    rfl
  · exact (blockSum_castAdd _ _ m).trans (key m)

/-- The action of a product on a level of a spectrum. -/
theorem act_mul_apply (Z : SymmetricSpectrum SPt) (k : ℕ) (a b : Equiv.Perm (Fin k))
    (d : SimplexCategoryᵒᵖ) (y : (Z.X k).obj d) :
    ((Z.act k (a * b)).hom.app d).toFun y =
      ((Z.act k a).hom.app d).toFun (((Z.act k b).hom.app d).toFun y) :=
  congrArg (fun e : Aut (Z.X k) => (e.hom.app d).toFun y) (map_mul (Z.act k) a b)

section IndUniversal

variable {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 1 sphereSpectrumSPt S01 Z)

/-- The map `Sⁿ → Zₙ₊₁` of a pairing `𝕊_C ⊲₁ S⁰ → Z` at the non-base point of `S⁰`. -/
def rv (n : ℕ) (d : SimplexCategoryᵒᵖ) (x : (sph n).obj d) : (Z.X (n + 1)).obj d :=
  ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).app d (𝟙 d)).toFun x

/-- A `j`-simplex of a pairing at a `d`-face is the map at level `d`. -/
theorem rv_face (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (x : (sph n).obj d) :
    ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app j (oneR j))).app d f).toFun x = rv β n d x := by
  have h1 := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
    (e.app d (𝟙 d)).toFun x) (NatTrans.naturality_apply (β.f n (n + 1) rfl) f (oneR j))
  refine Eq.trans ?_ h1.symm
  change _ = ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app j (oneR j))).app d (f ≫ 𝟙 d)).toFun x
  rw [Category.comp_id]

/-- The map of a pairing is natural. -/
theorem rv_nat (n : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : (sph n).obj d) :
    rv β n d' (((sph n).map θ).toFun x) = ((Z.X (n + 1)).map θ).toFun (rv β n d x) := by
  have h4 := congrArg (fun e => Pointed.Hom.toFun e x)
    ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).naturality θ (𝟙 d))
  refine (rv_face β n θ _).symm.trans (Eq.trans ?_ h4)
  change _ = ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).app d' (𝟙 d ≫ θ)).toFun
    (((sph n).map θ).toFun x)
  rw [Category.id_comp]

/-- The map of a pairing is `Σₙ × Σ₁`-equivariant. -/
theorem rv_act (n : ℕ) (d : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin n)) (x : (sph n).obj d) :
    rv β n d (((sphAction n γ).hom.app d).toFun x) =
      ((Z.act (n + 1) (Equiv.Perm.blockSum n 1 (γ, 1))).hom.app d).toFun (rv β n d x) := by
  have h := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
    (e.app d (𝟙 d)).toFun x) (β.equivariant n (n + 1) rfl γ 1 d (oneR d))
  rw [permCongr_rfl] at h
  exact h

/-- The map of a pairing commutes with the structure maps up to `1 × χ_{1,1}`. -/
theorem rv_σ (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (x : (sph n).obj d) :
    ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun (rv β n d x) =
      ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).toFun (rv β (n + 1) d
        (((levelHom (C := SPt) ((sphereSpectrumSPt.σ n).app j t)).app d f).toFun x)) := by
  have h := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (sph n) (Z.X (n + 1 + 1)) =>
    (e.app d f).toFun x) (β.σ n j (oneR j) t)
  refine (congrArg ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun
    (rv_face β n f x).symm).trans (h.trans ?_)
  exact congrArg ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).toFun (rv_face β (n + 1) f _)

/-- The level maps `(⊳𝕊_C)ₖ → Zₖ` of a pairing, `(i, v) ↦ (i last) · f(cut v)`. -/
def gI (k : ℕ) (d : SimplexCategoryᵒᵖ) (x : Option (ICell k d)) : (Z.X k).obj d :=
  match k, x with
  | 0, _ => ((Z.X 0).obj d).point
  | n + 1, none => ((Z.X (n + 1)).obj d).point
  | n + 1, some p => ((Z.act (n + 1) (Equiv.swap p.1.1 (Fin.last n))).hom.app d).toFun
      (rv β n d (some (cut p)))

/-- `gI` on a translate of the summand `last` is the translate of the pairing. -/
theorem gI_ecell {n : ℕ} {d : SimplexCategoryᵒᵖ} (α : Equiv.Perm (Fin (n + 1)))
    (w : SSet.OpenCube.{0} n d) :
    gI β (n + 1) d (some (ecell α w)) =
      ((Z.act (n + 1) α).hom.app d).toFun (rv β n d (some w)) := by
  let s := Equiv.swap (α (Fin.last n)) (Fin.last n)
  obtain ⟨ρ, hρ⟩ := exists_blockSum (s * α) (by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left])
  have hc : (some (cut (ecell α w)) : (sph n).obj d) =
      ((sphAction n ρ).hom.app d).toFun (some w) := by
    change _ = SSet.OpenCube.normalize fun i => w.1 (ρ.symm i)
    rw [normalize_of ⟨fun i => w.1 (ρ.symm i), fun _ => w.2 _⟩]
    refine congrArg some (Subtype.ext (funext fun m => ?_))
    have e1 : α.symm (s (Fin.castSucc m)) = Fin.castSucc (ρ.symm m) := by
      rw [Equiv.symm_apply_eq]
      have e2 := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π (Fin.castSucc (ρ.symm m))) hρ
      simp only [Equiv.Perm.mul_apply] at e2
      have e3 : Equiv.Perm.blockSum n 1 (ρ, 1) (Fin.castSucc (ρ.symm m)) = Fin.castSucc m :=
        (blockSum_castAdd _ _ _).trans (congrArg Fin.castSucc (ρ.apply_symm_apply m))
      rw [e3] at e2
      rw [e2, Equiv.swap_apply_self]
    change Fin.snoc (α := fun _ => _) w.1 (c0 d) (α.symm (s (Fin.castSucc m))) = w.1 (ρ.symm m)
    rw [e1, Fin.snoc_castSucc]
  change ((Z.act (n + 1) s).hom.app d).toFun (rv β n d (some (cut (ecell α w)))) = _
  rw [hc]
  refine (congrArg ((Z.act (n + 1) s).hom.app d).toFun (rv_act β n d ρ (some w))).trans
    ((act_mul_apply Z (n + 1) s _ d _).symm.trans ?_)
  have e : s * Equiv.Perm.blockSum n 1 (ρ, 1) = α := by rw [hρ, Equiv.swap_mul_self_mul]
  exact congrArg (fun π => ((Z.act (n + 1) π).hom.app d).toFun (rv β n d (some w))) e

/-- `gI` on translates of the summand `last`, the basepoint included. -/
theorem gI_perm {n : ℕ} {d : SimplexCategoryᵒᵖ} (α : Equiv.Perm (Fin (n + 1)))
    (y : Option (SSet.OpenCube.{0} n d)) :
    gI β (n + 1) d (((indPerm α).app d).toFun (y.map insC)) =
      ((Z.act (n + 1) α).hom.app d).toFun (rv β n d y) := by
  cases y with
  | none =>
    exact (((Z.act (n + 1) α).hom.app d).map_point.symm.trans (congrArg _
      (((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).app d (𝟙 d)).map_point.symm)))
  | some w =>
    exact (congrArg (gI β (n + 1) d) (inorm_of (ecell α w))).trans (gI_ecell β α w)

/-- `gI` is `Σₖ`-equivariant. -/
theorem gI_act (k : ℕ) (d : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin k)) (x : Option (ICell k d)) :
    gI β k d (((indPerm γ).app d).toFun x) = ((Z.act k γ).hom.app d).toFun (gI β k d x) := by
  rcases x with _ | p
  · cases k <;> exact ((Z.act _ γ).hom.app d).map_point.symm
  cases k with
  | zero => exact p.1.1.elim0
  | succ n =>
    rw [cell_eq p]
    have h := congrArg (fun e : ind (n + 1) ⟶ ind (n + 1) => (e.app d).toFun
      ((some (cut p) : Option (SSet.OpenCube.{0} n d)).map insC))
      (indPerm_comp γ (Equiv.swap p.1.1 (Fin.last n)))
    refine (congrArg (gI β (n + 1) d)
      (congrArg ((indPerm γ).app d).toFun (inorm_of (ecell _ (cut p))).symm)).trans ?_
    refine (congrArg (gI β (n + 1) d) h).trans ((gI_perm β _ _).trans ?_)
    exact (act_mul_apply Z (n + 1) γ _ d _).trans (congrArg ((Z.act (n + 1) γ).hom.app d).toFun
      (gI_ecell β _ (cut p)).symm)

/-- `gI` is natural. -/
theorem gI_nat (k : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : Option (ICell k d)) :
    gI β k d' (((ind k).map θ).toFun x) = ((Z.X k).map θ).toFun (gI β k d x) := by
  rcases x with _ | p
  · cases k <;> exact ((Z.X _).map θ).map_point.symm
  cases k with
  | zero => exact p.1.1.elim0
  | succ n =>
    rw [cell_eq p]
    set α := Equiv.swap p.1.1 (Fin.last n)
    have h1 := congrArg (fun e => Pointed.Hom.toFun e
      (some (insC (cut p)) : Option (ICell (n + 1) d))) ((indPerm α).naturality θ)
    have h2 : (((ind (n + 1)).map θ).toFun (some (insC (cut p)))) =
        (((sph n).map θ).toFun (some (cut p))).map insC :=
      (insC_map θ (some (cut p))).symm
    have h3 := congrArg (fun e => Pointed.Hom.toFun e (rv β n d (some (cut p))))
      ((Z.act (n + 1) α).hom.naturality θ)
    refine (congrArg (gI β (n + 1) d') (congrArg ((ind (n + 1)).map θ).toFun
      (inorm_of (ecell α (cut p))).symm)).trans ?_
    refine (congrArg (gI β (n + 1) d') h1.symm).trans ?_
    refine (congrArg (fun y => gI β (n + 1) d' (((indPerm α).app d').toFun y)) h2).trans ?_
    refine (gI_perm β α _).trans ?_
    refine (congrArg ((Z.act (n + 1) α).hom.app d').toFun (rv_nat β n θ (some (cut p)))).trans ?_
    exact h3.trans (congrArg ((Z.X (n + 1)).map θ).toFun (gI_ecell β α (cut p)).symm)

/-- `gI` commutes with the structure maps. -/
theorem gI_σ (k : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (x : Option (ICell k d)) :
    gI β (k + 1) d (((levelHom (C := SPt) ((indSpec.σ k).app j t)).app d f).toFun x) =
      ((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun (gI β k d x) := by
  rcases x with _ | p
  · cases k <;> exact (((levelHom (C := SPt) ((Z.σ _).app j t)).app d f).map_point).symm
  cases k with
  | zero => exact p.1.1.elim0
  | succ n =>
    rw [cell_eq p]
    set α := Equiv.swap p.1.1 (Fin.last n)
    set w := cut p
    let B := Equiv.Perm.blockSum (n + 1) 1 (α, 1)
    have he := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (ind (n + 1))
      (ind (n + 1 + 1)) => (e.app d f).toFun (some (insC w)))
      (indSpec.equivariant (n + 1) 1 α 1 j fun _ => t)
    have hz := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (Z.X (n + 1))
      (Z.X (n + 1 + 1)) => (e.app d f).toFun (rv β n d (some w)))
      (Z.equivariant (n + 1) 1 α 1 j fun _ => t)
    have hs := insC_σ w ((Δ[1] : SSet.{0}).map f t)
    have hc := congrArg (fun e : ind (n + 1 + 1) ⟶ ind (n + 1 + 1) => (e.app d).toFun
      ((SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) w.1
        ((Δ[1] : SSet.{0}).map f t))).map insC)) (indPerm_comp B (shufπ n 1))
    refine (congrArg (fun y => gI β (n + 1 + 1) d (((levelHom (C := SPt)
      ((indSpec.σ (n + 1)).app j t)).app d f).toFun y)) (inorm_of (ecell α w)).symm).trans ?_
    refine (congrArg (gI β (n + 1 + 1) d) he).trans ?_
    refine (congrArg (fun y => gI β (n + 1 + 1) d (((indPerm B).app d).toFun y)) hs).trans ?_
    refine (congrArg (gI β (n + 1 + 1) d) hc).trans ((gI_perm β (B * shufπ n 1) _).trans ?_)
    refine Eq.trans ?_ (congrArg ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun
      (gI_ecell β α w)).symm
    refine Eq.trans ?_ hz.symm
    refine (act_mul_apply Z _ B _ d _).trans ?_
    exact congrArg ((Z.act (n + 1 + 1) B).hom.app d).toFun (rv_σ β n f t (some w)).symm

/-- The level maps `(⊳𝕊_C)ₖ → Zₖ` of a pairing, as maps in `sS`. -/
def gH (k : ℕ) : ind k ⟶ Z.X k where
  app d := ⟨gI β k d, by cases k <;> rfl⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun x => gI_nat β k θ x)

/-- The morphism of spectra `⊳𝕊_C ⟶ Z` of a pairing `𝕊_C ⊲₁ S⁰ → Z`. -/
def indLift : indSpec ⟶ Z where
  app := gH β
  act k γ := NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => gI_act β k d γ x))
  σ k := by
    ext j t
    change levelHom ((indSpec.σ k).app j t) ≫ (toLevel SPt j).map (gH β (k + 1)) =
      (toLevel SPt j).map (gH β k) ≫ levelHom ((Z.σ k).app j t)
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => gI_σ β k f t x)

/-- A pairing `𝕊_C ⊲₁ S⁰ → Z` factors through `indPairing` and `indLift`. -/
theorem ind_fac (n k : ℕ) (h : n + 1 = k) (j : SimplexCategoryᵒᵖ) (l : S01.V.right.obj j) :
    levelHom (C := SPt) ((indPairing.f n k h).app j l) ≫
        (toLevel SPt j).map (Hom.app (indLift β) k) =
      levelHom (C := SPt) ((β.f n k h).app j l) := by
  subst h
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  rcases l with _ | q
  · exact (congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (sph n) (Z.X (n + 1)) =>
      (e.app d f).toFun x) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (β.base n (n + 1) rfl) j) PUnit.unit)).symm
  rcases x with _ | w
  · exact ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app j (some q))).app d f).map_point.symm
  have h1 : ((Z.act (n + 1) 1).hom.app d).toFun (rv β n d (some w)) = rv β n d (some w) := by
    rw [map_one]
    rfl
  exact ((gI_ecell β 1 w).trans h1).trans (rv_face β n f (some w)).symm

end IndUniversal

/-- The right twisted smash product `𝕊_C ⊲₁ S⁰ = ⊳𝕊_C` of Schwede, Symmetric spectra, Example 1.5,
at `m = 1`, `X = 𝕊_C` the sphere spectrum of `sS` and `L = S⁰`: the induction of the sphere
spectrum, `(⊳𝕊_C)ₙ₊₁ = Σ⁺ₙ₊₁ ∧_{Σₙ×Σ₁} (Sⁿ ∧ S⁰)`, the wedge of `n + 1` copies of `Sⁿ` permuted by
`Σₙ₊₁`, with the inclusion of the summand `last` as universal pairing (a pairing `f` into `Z` is
`g ∘ ι` for exactly one `g`, `gₙ₊₁(i, v) = (i last) · fₙ(cut v)`).
Catalogue: ht-con-twisted-smash-product. -/
def indSmash_prepWitness : RightTwistedSmash 1 sphereSpectrumSPt S01 where
  pt := indSpec
  ι := indPairing
  universal Z β := by
    refine ⟨indLift β, fun n k h j l => ind_fac β n k h j l, fun g' hg => hom_ext_of_app fun k =>
      NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => ?_))⟩
    rcases x with _ | p
    · exact ((Hom.app g' k).app d).map_point.trans ((Hom.app (indLift β) k).app d).map_point.symm
    cases k with
    | zero => exact p.1.1.elim0
    | succ n =>
      rw [cell_eq p]
      set α := Equiv.swap p.1.1 (Fin.last n)
      set w := cut p
      have h3 := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
        (e.app d (𝟙 d)).toFun (some w)) (hg n (n + 1) rfl d (oneR d))
      have ha := congrArg (fun e => Pointed.Hom.toFun (e.app d) (some (insC w)))
        (Hom.act g' (n + 1) α)
      refine (congrArg ((Hom.app g' (n + 1)).app d).toFun (inorm_of (ecell α w)).symm).trans ?_
      refine ha.trans ?_
      refine (congrArg ((Z.act (n + 1) α).hom.app d).toFun h3).trans ?_
      exact (gI_ecell β α w).symm

end

end CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity.IndModel

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity.IndModel

noncomputable section

open Opposite

attribute [local instance] instHasZeroMorphismsSPt

/-- `(P × K)₊` in `sS`, `P` disjoint copies of `K` with a disjoint basepoint. -/
def plusSPt (K : SSet.{0}) (P : Type) : SPt where
  obj d := ⟨Option (P × K.obj d), none⟩
  map θ := ⟨Option.map fun p => (p.1, K.map θ p.2), rfl⟩
  map_id d := Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_id d) p.2))
  map_comp f g := Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_comp f g) p.2))

/-- `S⁰ = ∗₊` in `sS`. -/
abbrev sph0 : SPt := plusSPt (𝟙_ SSet.{0}) Unit

/-- `S⁰ = ∗₊` in `sS` with the trivial `Σ₁`-action. -/
abbrev S0C1 : Action SPt (Equiv.Perm (Fin 1)) := Action.trivial _ sph0

/-- The non-base simplex of `S⁰ = ∗₊`. -/
abbrev one0 (d : SimplexCategoryᵒᵖ) : sph0.obj d :=
  (some ((), PUnit.unit) : Option (Unit × (𝟙_ SSet.{0}).obj d))

/-- `(0, (c0, v))` is valid exactly when `v` is interior. -/
theorem fst_valid_iff {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj d) :
    IValid (Fin.castAdd n (0 : Fin 1)) (Fin.append (fun _ : Fin 1 => c0 d) v) ↔
      ∀ i, SSet.CubeInterior d (v i) := by
  constructor
  · intro h i
    have h' := h.2 (Fin.natAdd 1 i) fun e => absurd (congrArg Fin.val e) (by simp)
    rwa [Fin.append_right] at h'
  · intro h
    refine ⟨Fin.append_left _ _ 0, fun j hj => ?_⟩
    refine Fin.addCases (motive := fun j => j ≠ Fin.castAdd n (0 : Fin 1) →
      SSet.CubeInterior d (Fin.append (fun _ : Fin 1 => c0 d) v j)) (fun a ha => ?_)
      (fun b _ => ?_) j hj
    · exact absurd (congrArg (Fin.castAdd n) (Subsingleton.elim a 0)) ha
    · rw [Fin.append_right]
      exact h b

/-- The summand `0` of `(⊳𝕊_C)₁₊ₙ`, `v ↦ (0, (c0, v))`. -/
def fstC {n : ℕ} {d : SimplexCategoryᵒᵖ} (w : SSet.OpenCube.{0} n d) : ICell (1 + n) d :=
  ⟨(Fin.castAdd n 0, Fin.append (fun _ : Fin 1 => c0 d) w.1), (fst_valid_iff w.1).2 w.2⟩

/-- Normalizing on the summand `0`. -/
theorem fst_inorm {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj d) :
    inorm (Fin.castAdd n (0 : Fin 1)) (Fin.append (fun _ : Fin 1 => c0 d) v) =
      (SSet.OpenCube.normalize v).map fstC := by
  by_cases hv : ∀ i, SSet.CubeInterior d (v i)
  · rw [normalize_of ⟨v, hv⟩]
    exact inorm_of (fstC ⟨v, hv⟩)
  · rw [normalize_of_not _ hv]
    exact inorm_of_not _ _ fun h => hv ((fst_valid_iff v).1 h)

/-- The inclusion of the summand `0` commutes with faces. -/
theorem fstC_map {n : ℕ} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : Option (SSet.OpenCube.{0} n d)) :
    (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x).map fstC =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (x.map fstC) := by
  cases x with
  | none => rfl
  | some w =>
    change _ = inorm (Fin.castAdd n 0) fun j =>
      (Δ[1] : SSet.{0}).map θ (Fin.append (fun _ : Fin 1 => c0 d) w.1 j)
    have e : (fun j => (Δ[1] : SSet.{0}).map θ (Fin.append (fun _ : Fin 1 => c0 d) w.1 j)) =
        Fin.append (fun _ : Fin 1 => c0 d') fun i => (Δ[1] : SSet.{0}).map θ (w.1 i) := by
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [Fin.append_left, Fin.append_left, c0_map]
      · rw [Fin.append_right, Fin.append_right]
    rw [e, fst_inorm]
    rfl

/-- The inclusion `S⁰ ∧ Sⁿ → (⊳𝕊_C)₁₊ₙ` of the summand `0`. -/
def fstIncl (n : ℕ) : sphA.X n ⟶ (sph0 ⟶[SSet.{0}] ind (1 + n)) :=
  (Functor.functorHomEquiv sph0 (ind (1 + n)) (sphA.X n)).symm
    { app := fun d (a : Option (SSet.OpenCube.{0} n d)) =>
        ⟨fun (x : Option (Unit × (𝟙_ SSet.{0}).obj d)) => x.bind fun _ => a.map fstC, rfl⟩
      naturality := fun {d d'} θ a => Pointed.Hom.ext (funext fun x => by
        cases x with
        | none => rfl
        | some c => exact fstC_map θ a) }

/-- The left twisted pairing `S⁰ ⊳₁ 𝕊 → ⊳𝕊_C` (Schwede, Symmetric spectra, Example 1.5, `m = 1`,
`L = S⁰`, `A = 𝕊`): `fₙ : S⁰ ∧ Sⁿ → (⊳𝕊_C)₁₊ₙ` the inclusion of the summand `0`.
Catalogue: ht-con-twisted-smash-product. -/
def leftIndPairing : LeftTwistedPairing 1 S0C1 sphA indSpec where
  f := fstIncl
  base n := by
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => by cases x <;> rfl)
  equivariant n γ τ j a := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases x with _ | q
    · rfl
    let B := Equiv.Perm.blockSum 1 n (γ, τ)
    change ((sphA.X n).map f ((sphA.act n τ).hom.app j a)).map fstC =
      ilift B (fun v j => v (B.symm j)) (((sphA.X n).map f a).map fstC)
    rw [← NatTrans.naturality_apply (sphA.act n τ).hom f a]
    generalize (sphA.X n).map f a = b
    rcases b with _ | w
    · rfl
    change (SSet.OpenCube.normalize fun i => w.1 (τ.symm i)).map fstC =
      inorm (B (Fin.castAdd n 0)) fun j => Fin.append (fun _ : Fin 1 => c0 d) w.1 (B.symm j)
    have h1 : B (Fin.castAdd n 0) = Fin.castAdd n 0 := by
      rw [blockSum_castAdd, Subsingleton.elim (γ 0) 0]
    have e : (fun j => Fin.append (fun _ : Fin 1 => c0 d) w.1 (B.symm j)) =
        Fin.append (fun _ : Fin 1 => c0 d) fun i => w.1 (τ.symm i) := by
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [blockSum_symm_castAdd, Fin.append_left, Fin.append_left]
      · rw [blockSum_symm_natAdd, Fin.append_right, Fin.append_right]
    rw [h1, e, fst_inorm]
  σ n j a t := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases x with _ | q
    · rfl
    change ((sphA.X (n + 1)).map f ((sphA.σ n).app j ⟨a, t⟩)).map fstC =
      ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
        (((sphA.X n).map f a).map fstC)
    rw [← NatTrans.naturality_apply (sphA.σ n) f ⟨a, t⟩]
    change ((sphA.σ n).app d ⟨(sphA.X n).map f a, (Δ[1] : SSet.{0}).map f t⟩).map fstC = _
    generalize (sphA.X n).map f a = b
    generalize (Δ[1] : SSet.{0}).map f t = s
    rcases b with _ | w
    · rfl
    change (SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) w.1 s)).map fstC =
      inorm (Fin.castSucc (Fin.castAdd n 0))
        (Fin.snoc (α := fun _ => _) (Fin.append (fun _ : Fin 1 => c0 d) w.1) s)
    rw [← Fin.append_snoc, show (Fin.castSucc (Fin.castAdd n (0 : Fin 1)) : Fin (1 + n + 1)) =
      Fin.castAdd (n + 1) 0 from Fin.ext rfl, fst_inorm]

/-- The cycle `(finRotate (n + 1))⁻¹`, sending `0` to `last`. -/
abbrev cyc (n : ℕ) : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm

/-- `cyc` sends `0` to `last`. -/
theorem cyc_zero (n : ℕ) : cyc n 0 = Fin.last n := by
  rw [Equiv.symm_apply_eq, finRotate_last]

/-- `cyc` shifts down. -/
theorem cyc_succ {n : ℕ} (i : Fin n) : cyc n i.succ = i.castSucc := by
  rw [Equiv.symm_apply_eq]
  refine Fin.ext ?_
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
  simp

/-- `1 × χ_{1,1}` at `last`. -/
theorem shufπ_last (n : ℕ) : shufπ n 1 (Fin.last (n + 1)) = Fin.castSucc (Fin.last n) :=
  (congrArg (shufπ n 1) (Fin.ext (by simp) :
    Fin.last (n + 1) = Fin.natAdd n (0 : Fin 1).succ)).trans
    ((shufπ_natAdd_succ n 1 0).trans (Fin.ext (by simp)))

/-- `1 × χ_{1,1}` at the second-to-last point. -/
theorem shufπ_castSucc_last (n : ℕ) :
    shufπ n 1 (Fin.castSucc (Fin.last n)) = Fin.last (n + 1) :=
  (congrArg (shufπ n 1) (Fin.ext (by simp) :
    Fin.castSucc (Fin.last n) = Fin.natAdd n (0 : Fin (1 + 1)))).trans
    (shufπ_natAdd_zero n 1)

/-- `1 × χ_{1,1}` fixes the first `n` points. -/
theorem shufπ_castSucc_castSucc {n : ℕ} (m : Fin n) :
    shufπ n 1 (Fin.castSucc (Fin.castSucc m)) = Fin.castSucc (Fin.castSucc m) :=
  (congrArg (shufπ n 1) (Fin.ext rfl :
    Fin.castSucc (Fin.castSucc m) = Fin.castAdd (1 + 1) m)).trans
    ((shufπ_castAdd n 1 m).trans (Fin.ext rfl))

/-- `cyc` conjugates `1 × γ` into `γ × 1`. -/
theorem cyc_mul_blockSum {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    cyc n * (finCongr (Nat.add_comm 1 n)).permCongr (Equiv.Perm.blockSum 1 n (1, γ)) =
      Equiv.Perm.blockSum n 1 (γ, 1) * cyc n := by
  refine Equiv.ext fun i => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · have h0 : Fin.cast (Nat.add_comm 1 n).symm (0 : Fin (n + 1)) = Fin.castAdd n 0 := Fin.ext rfl
    have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
    rw [h0, blockSum_castAdd, cyc_zero, hl, blockSum_natAdd]
    exact congrArg (cyc n) (Fin.ext rfl) |>.trans (cyc_zero n) |>.trans (Fin.ext (by simp))
  · have h1 : Fin.cast (Nat.add_comm 1 n).symm k.succ = Fin.natAdd 1 k :=
      Fin.ext (by simp [Nat.add_comm])
    have h2 : Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 (γ k)) = (γ k).succ :=
      Fin.ext (by simp [Nat.add_comm])
    rw [h1, blockSum_natAdd, h2, cyc_succ, cyc_succ]
    exact (blockSum_castAdd γ 1 k).symm

/-- `cyc × 1 = (1 × χ_{1,1}) ∘ cyc`. -/
theorem blockSum_cyc (n : ℕ) :
    Equiv.Perm.blockSum (n + 1) 1 (cyc n, 1) = shufπ n 1 * cyc (n + 1) := by
  refine Equiv.ext fun i => ?_
  rw [Equiv.Perm.mul_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · have h0 : (0 : Fin (n + 1 + 1)) = Fin.castAdd 1 (0 : Fin (n + 1)) := Fin.ext rfl
    rw [h0, blockSum_castAdd, cyc_zero, ← h0, cyc_zero, shufπ_last]
    rfl
  · rw [cyc_succ]
    refine Fin.lastCases ?_ (fun m => ?_) k
    · have hl : (Fin.last n).succ = Fin.natAdd (n + 1) (0 : Fin 1) := Fin.ext (by simp)
      rw [hl, blockSum_natAdd, shufπ_castSucc_last]
      exact Fin.ext (by simp)
    · have hs : (Fin.castSucc m).succ = Fin.castAdd 1 m.succ := Fin.ext rfl
      rw [hs, blockSum_castAdd, cyc_succ, shufπ_castSucc_castSucc]
      rfl

/-- The transport `Z₁₊ₙ = Zₙ₊₁`. -/
abbrev trZ (Z : SymmetricSpectrum SPt) (n : ℕ) : Z.X (1 + n) ⟶ Z.X (n + 1) :=
  eqToHom (congrArg Z.X (Nat.add_comm 1 n))

/-- Transport is equivariant, pointwise. -/
theorem tr_act_apply (Z : SymmetricSpectrum SPt) {a b : ℕ} (e : a = b) (π : Equiv.Perm (Fin a))
    (d : SimplexCategoryᵒᵖ) (y : (Z.X a).obj d) :
    ((eqToHom (congrArg Z.X e)).app d).toFun (((Z.act a π).hom.app d).toFun y) =
      ((Z.act b ((finCongr e).permCongr π)).hom.app d).toFun
        (((eqToHom (congrArg Z.X e)).app d).toFun y) := by
  subst e
  rw [permCongr_rfl]
  rfl

/-- Transport commutes with the structure maps, pointwise. -/
theorem tr_σ_apply (Z : SymmetricSpectrum SPt) {a b : ℕ} (e : a = b) {j d : SimplexCategoryᵒᵖ}
    (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j) (y : (Z.X a).obj d) :
    ((levelHom (C := SPt) ((Z.σ b).app j t)).app d f).toFun
        (((eqToHom (congrArg Z.X e)).app d).toFun y) =
      ((eqToHom (congrArg Z.X (congrArg (· + 1) e))).app d).toFun
        (((levelHom (C := SPt) ((Z.σ a).app j t)).app d f).toFun y) := by
  subst e
  rfl

/-- Morphisms of spectra commute with transport, pointwise. -/
theorem hom_tr_apply {A B : SymmetricSpectrum SPt} (g : A ⟶ B) {a b : ℕ} (e : a = b)
    (d : SimplexCategoryᵒᵖ) (y : (A.X a).obj d) :
    ((Hom.app g b).app d).toFun (((eqToHom (congrArg A.X e)).app d).toFun y) =
      ((eqToHom (congrArg B.X e)).app d).toFun (((Hom.app g a).app d).toFun y) := by
  subst e
  rfl

/-- A `j`-simplex of a structure map at a `d`-face is the structure map at level `d`. -/
theorem σ_face (Z : SymmetricSpectrum SPt) (k : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d)
    (t : (Δ[1] : SSet.{0}).obj j) (y : (Z.X k).obj d) :
    ((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun y =
      ((levelHom (C := SPt) ((Z.σ k).app d ((Δ[1] : SSet.{0}).map f t))).app d (𝟙 d)).toFun y := by
  rw [NatTrans.naturality_apply (Z.σ k) f t]
  change _ = ((levelHom (C := SPt) ((Z.σ k).app j t)).app d (f ≫ 𝟙 d)).toFun _
  rw [Category.comp_id]

/-- The structure map is `Σₖ × 1`-equivariant, pointwise. -/
theorem σ_act_apply (Z : SymmetricSpectrum SPt) (k : ℕ) (α : Equiv.Perm (Fin k))
    {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j) (y : (Z.X k).obj d) :
    ((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun (((Z.act k α).hom.app d).toFun y) =
      ((Z.act (k + 1) (Equiv.Perm.blockSum k 1 (α, 1))).hom.app d).toFun
        (((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun y) :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (Z.X k) (Z.X (k + 1)) =>
    (e.app d f).toFun y) (Z.equivariant k 1 α 1 j fun _ => t)

section LeftUniversalInd

variable {Z : SymmetricSpectrum SPt} (β : LeftTwistedPairing 1 S0C1 sphA Z)

/-- The map `Sⁿ → Z₁₊ₙ` of a left pairing at the non-base point of `S⁰`. -/
def lv (n : ℕ) (d : SimplexCategoryᵒᵖ) (a : (sphA.X n).obj d) : (Z.X (1 + n)).obj d :=
  ((levelHom (C := SPt) ((β.f n).app d a)).app d (𝟙 d)).toFun (one0 d)

/-- A `j`-simplex of a left pairing at a `d`-face is the map at level `d`. -/
theorem lv_face (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (a : (sphA.X n).obj j) :
    ((levelHom (C := SPt) ((β.f n).app j a)).app d f).toFun (one0 d) =
      lv β n d ((sphA.X n).map f a) := by
  have h1 := NatTrans.naturality_apply (β.f n) f a
  unfold lv
  rw [h1]
  change _ = ((levelHom (C := SPt) ((β.f n).app j a)).app d (f ≫ 𝟙 d)).toFun _
  rw [Category.comp_id]

/-- `lv` is natural. -/
theorem lv_nat (n : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : (sphA.X n).obj d) :
    lv β n d' ((sphA.X n).map θ a) = ((Z.X (1 + n)).map θ).toFun (lv β n d a) := by
  have h4 := congrArg (fun e => Pointed.Hom.toFun e (one0 d))
    ((levelHom (C := SPt) ((β.f n).app d a)).naturality θ (𝟙 d))
  refine (lv_face β n θ a).symm.trans (Eq.trans ?_ h4)
  change _ = ((levelHom (C := SPt) ((β.f n).app d a)).app d' (𝟙 d ≫ θ)).toFun (one0 d')
  rw [Category.id_comp]

/-- `lv` is based. -/
theorem lv_none (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    lv β n d (none : Option (SSet.OpenCube.{0} n d)) = ((Z.X (1 + n)).obj d).point :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n)) =>
    (e.app d (𝟙 d)).toFun (one0 d))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base n) d) PUnit.unit)

/-- `lv` is `1 × Σₙ`-equivariant. -/
theorem lv_act (n : ℕ) (d : SimplexCategoryᵒᵖ) (τ : Equiv.Perm (Fin n)) (a : (sphA.X n).obj d) :
    lv β n d ((sphA.act n τ).hom.app d a) =
      ((Z.act (1 + n) (Equiv.Perm.blockSum 1 n (1, τ))).hom.app d).toFun (lv β n d a) :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n)) =>
    (e.app d (𝟙 d)).toFun (one0 d)) (β.equivariant n 1 τ d a)

/-- `lv` commutes with the structure maps. -/
theorem lv_σ (n : ℕ) (d : SimplexCategoryᵒᵖ) (a : (sphA.X n).obj d)
    (t : (Δ[1] : SSet.{0}).obj d) :
    lv β (n + 1) d ((sphA.σ n).app d ⟨a, t⟩) =
      ((levelHom (C := SPt) ((Z.σ (1 + n)).app d t)).app d (𝟙 d)).toFun (lv β n d a) :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n + 1)) =>
    (e.app d (𝟙 d)).toFun (one0 d)) (β.σ n d a t)

/-- `lv` transported to `Zₙ₊₁` and rotated by `cyc`. -/
def rAt (n : ℕ) (d : SimplexCategoryᵒᵖ) (x : (sph n).obj d) : (Z.X (n + 1)).obj d :=
  ((Z.act (n + 1) (cyc n)).hom.app d).toFun (((trZ Z n).app d).toFun (lv β n d x))

/-- `rAt` is based. -/
theorem rAt_none (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    rAt β n d (none : Option (SSet.OpenCube.{0} n d)) = ((Z.X (n + 1)).obj d).point := by
  unfold rAt
  rw [lv_none, ((trZ Z n).app d).map_point, ((Z.act (n + 1) (cyc n)).hom.app d).map_point]

/-- `rAt` is natural. -/
theorem rAt_nat (n : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : (sph n).obj d) :
    rAt β n d' (((sph n).map θ).toFun x) = ((Z.X (n + 1)).map θ).toFun (rAt β n d x) := by
  have h1 := congrArg (fun e => Pointed.Hom.toFun e (lv β n d x)) ((trZ Z n).naturality θ)
  have h2 := congrArg (fun e => Pointed.Hom.toFun e (((trZ Z n).app d).toFun (lv β n d x)))
    ((Z.act (n + 1) (cyc n)).hom.naturality θ)
  unfold rAt
  refine (congrArg (fun y => ((Z.act (n + 1) (cyc n)).hom.app d').toFun
    (((trZ Z n).app d').toFun y)) (lv_nat β n θ x)).trans ?_
  exact (congrArg ((Z.act (n + 1) (cyc n)).hom.app d').toFun h1).trans h2

/-- `rAt` is `Σₙ × 1`-equivariant. -/
theorem rAt_act (n : ℕ) (d : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin n)) (x : (sph n).obj d) :
    rAt β n d (((sphAction n γ).hom.app d).toFun x) =
      ((Z.act (n + 1) (Equiv.Perm.blockSum n 1 (γ, 1))).hom.app d).toFun (rAt β n d x) := by
  unfold rAt
  refine (congrArg (fun y => ((Z.act (n + 1) (cyc n)).hom.app d).toFun
    (((trZ Z n).app d).toFun y)) (lv_act β n d γ x)).trans ?_
  rw [tr_act_apply Z (Nat.add_comm 1 n), ← act_mul_apply, ← act_mul_apply, cyc_mul_blockSum]

/-- `rAt` commutes with the structure maps up to `1 × χ_{1,1}`. -/
theorem rAt_σ (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (x : (sph n).obj d) :
    ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun (rAt β n d x) =
      ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).toFun (rAt β (n + 1) d
        (((levelHom (C := SPt) ((sphereSpectrumSPt.σ n).app j t)).app d f).toFun x)) := by
  let y := lv β (n + 1) d ((sphA.σ n).app d ⟨x, (Δ[1] : SSet.{0}).map f t⟩)
  refine (σ_act_apply Z (n + 1) (cyc n) f t _).trans ?_
  refine (congrArg ((Z.act (n + 1 + 1) (Equiv.Perm.blockSum (n + 1) 1 (cyc n, 1))).hom.app d).toFun
    ((tr_σ_apply Z (Nat.add_comm 1 n) f t _).trans (congrArg _
      ((σ_face Z (1 + n) f t _).trans (lv_σ β n d x _).symm)))).trans ?_
  refine Eq.trans ?_ (act_mul_apply Z _ _ _ d (((trZ Z (n + 1)).app d).toFun y))
  exact congrArg (fun π => ((Z.act (n + 1 + 1) π).hom.app d).toFun
    (((trZ Z (n + 1)).app d).toFun y)) (blockSum_cyc n)

/-- The right pairing of a left pairing, at level `n + 1`. -/
def rightOf' (n : ℕ) : S01.V.right ⟶ (sph n ⟶[SSet.{0}] Z.X (n + 1)) :=
  (Functor.functorHomEquiv (sph n) (Z.X (n + 1)) S01.V.right).symm
    { app := fun d (l : Option (Unit × (𝟙_ SSet.{0}).obj d)) =>
        ⟨fun x => Option.elim l ((Z.X (n + 1)).obj d).point fun _ => rAt β n d x, by
          cases l with
          | none => rfl
          | some _ => exact rAt_none β n d⟩
      naturality := fun θ l => Pointed.Hom.ext (funext fun x => by
        cases l with
        | none => exact ((Z.X (n + 1)).map θ).map_point.symm
        | some _ => exact rAt_nat β n θ x) }

/-- The right pairing of a left pairing, at level `k = n + 1`. -/
def rightOf (n k : ℕ) (h : n + 1 = k) : S01.V.right ⟶ (sph n ⟶[SSet.{0}] Z.X k) :=
  match k, h with
  | _, rfl => rightOf' β n

/-- The right pairing `𝕊_C ⊲₁ S⁰ → Z` of a left pairing `S⁰ ⊳₁ 𝕊 → Z`, rotated by
`cyc`. -/
def rightPairingOf : RightTwistedPairing 1 sphereSpectrumSPt S01 Z where
  f := rightOf β
  base n k h := by
    subst h
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl)
  equivariant n k h γ τ j l := by
    subst h
    rw [permCongr_rfl, Subsingleton.elim τ 1]
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · exact ((Z.act (n + 1) (Equiv.Perm.blockSum n 1 (γ, 1))).hom.app d).map_point.symm
    exact rAt_act β n d γ x
  σ n j l t := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · exact (((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).map_point).trans
        ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).map_point.symm
    exact rAt_σ β n f t x

end LeftUniversalInd

/-- Transport of a cell along `a = b`. -/
def castCell {a b : ℕ} (e : a = b) {d : SimplexCategoryᵒᵖ} (p : ICell a d) : ICell b d :=
  ⟨(Fin.cast e p.1.1, fun j => p.1.2 (Fin.cast e.symm j)), by subst e; exact p.2⟩

/-- Transport in `⊳𝕊_C` is `castCell`. -/
theorem indTr_apply {a b : ℕ} (e : a = b) (d : SimplexCategoryᵒᵖ) (x : Option (ICell a d)) :
    ((eqToHom (congrArg indSpec.X e)).app d).toFun x = x.map (castCell e) := by
  subst e
  cases x <;> rfl

/-- `cyc` carries the summand `0` of `(⊳𝕊_C)₁₊ₙ` to the summand `last` of
`(⊳𝕊_C)ₙ₊₁`. -/
theorem cyc_indTr {n : ℕ} (d : SimplexCategoryᵒᵖ) (y : Option (SSet.OpenCube.{0} n d)) :
    ((indPerm (cyc n)).app d).toFun
        (((eqToHom (congrArg indSpec.X (Nat.add_comm 1 n))).app d).toFun (y.map fstC)) =
      y.map insC := by
  rw [indTr_apply]
  rcases y with _ | w
  · rfl
  show ilift (cyc n) (fun v j => v ((cyc n).symm j))
    (some (castCell (Nat.add_comm 1 n) (fstC w))) = some (insC w)
  change inorm (cyc n (Fin.cast (Nat.add_comm 1 n) (Fin.castAdd n 0))) (fun j =>
    Fin.append (fun _ : Fin 1 => c0 d) w.1 (Fin.cast (Nat.add_comm 1 n).symm ((cyc n).symm j))) =
      some (insC w)
  have h0 : Fin.cast (Nat.add_comm 1 n) (Fin.castAdd n (0 : Fin 1)) = 0 := Fin.ext rfl
  have e : (fun j => Fin.append (fun _ : Fin 1 => c0 d) w.1
      (Fin.cast (Nat.add_comm 1 n).symm ((cyc n).symm j))) =
      Fin.snoc (α := fun _ => _) w.1 (c0 d) := by
    funext j
    rw [Equiv.symm_symm]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [finRotate_last, Fin.snoc_last]
      exact (congrArg (Fin.append (fun _ : Fin 1 => c0 d) w.1)
        (Fin.ext rfl : Fin.cast (Nat.add_comm 1 n).symm 0 = Fin.castAdd n 0)).trans
        (Fin.append_left _ _ 0)
    · have hi : Fin.cast (Nat.add_comm 1 n).symm (finRotate (n + 1) (Fin.castSucc i)) =
          Fin.natAdd 1 i := Fin.ext (by
        rw [Fin.val_cast, coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
        simp [Nat.add_comm])
      rw [hi, Fin.append_right, Fin.snoc_castSucc]
  rw [h0, cyc_zero, e]
  exact inorm_of (insC w)

/-- A map out of `⊳𝕊_C` on the summand `last` is determined by its values on the
summand `0`. -/
theorem hom_insC {Z : SymmetricSpectrum SPt} (g : indSpec ⟶ Z) (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (y : Option (SSet.OpenCube.{0} n d)) :
    ((Hom.app g (n + 1)).app d).toFun (y.map insC) =
      ((Z.act (n + 1) (cyc n)).hom.app d).toFun
        (((trZ Z n).app d).toFun (((Hom.app g (1 + n)).app d).toFun (y.map fstC))) := by
  let z := ((eqToHom (congrArg indSpec.X (Nat.add_comm 1 n))).app d).toFun (y.map fstC)
  have ha := congrArg (fun e => Pointed.Hom.toFun (e.app d) z) (Hom.act g (n + 1) (cyc n))
  refine (congrArg ((Hom.app g (n + 1)).app d).toFun (cyc_indTr d y).symm).trans (ha.trans ?_)
  exact congrArg ((Z.act (n + 1) (cyc n)).hom.app d).toFun
    (hom_tr_apply g (Nat.add_comm 1 n) d (y.map fstC))

/-- An isomorphism of `sS` is injective on simplices. -/
theorem iso_app_injective {A B : SPt} (e : A ≅ B) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (e.hom.app d).toFun := fun y y' h => by
  have k : ∀ z, (e.inv.app d).toFun ((e.hom.app d).toFun z) = z := fun z =>
    congrArg (fun φ : A ⟶ A => (φ.app d).toFun z) e.hom_inv_id
  rw [← k y, ← k y', h]

section LeftUniversalInd

variable {Z : SymmetricSpectrum SPt} (β : LeftTwistedPairing 1 S0C1 sphA Z)

/-- The lift of the rotated right pairing restricts to `lv` on the summand `0`. -/
theorem left_eval_lift (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : Option (SSet.OpenCube.{0} n d)) :
    ((Hom.app (indLift (rightPairingOf β)) (1 + n)).app d).toFun (y.map fstC) = lv β n d y := by
  have h1 : ((Hom.app (indLift (rightPairingOf β)) (n + 1)).app d).toFun (y.map insC) =
      rAt β n d y :=
    congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
      (e.app d (𝟙 d)).toFun y) (ind_fac (rightPairingOf β) n (n + 1) rfl d (oneR d))
  have h2 := (hom_insC (indLift (rightPairingOf β)) n d y).symm.trans h1
  exact iso_app_injective (eqToIso (congrArg Z.X (Nat.add_comm 1 n))) d
    (iso_app_injective (Z.act (n + 1) (cyc n) : Z.X (n + 1) ≅ Z.X (n + 1)) d h2)

/-- A map factoring the left pairing on the summand `0` factors the rotated right
pairing on the summand `last`. -/
theorem right_fac_of_left (g : indSpec ⟶ Z)
    (hg : ∀ n j (a : (sphA.X n).obj j), levelHom (C := SPt) ((leftIndPairing.f n).app j a) ≫
      (toLevel SPt j).map (Hom.app g (1 + n)) = levelHom (C := SPt) ((β.f n).app j a))
    (n k : ℕ) (h : n + 1 = k) (j : SimplexCategoryᵒᵖ) (l : S01.V.right.obj j) :
    levelHom (C := SPt) ((indPairing.f n k h).app j l) ≫ (toLevel SPt j).map (Hom.app g k) =
      levelHom (C := SPt) (((rightPairingOf β).f n k h).app j l) := by
  subst h
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  rcases l with _ | q
  · exact ((Hom.app g (n + 1)).app d).map_point
  have h3 : ((Hom.app g (1 + n)).app d).toFun (((sphA.X n).map (𝟙 d) x).map fstC) = lv β n d x :=
    congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n)) =>
      (e.app d (𝟙 d)).toFun (one0 d)) (hg n d x)
  rw [show (sphA.X n).map (𝟙 d) x = x from ConcreteCategory.congr_hom ((sphA.X n).map_id d) x]
    at h3
  exact (hom_insC g n d x).trans (congrArg (fun y => ((Z.act (n + 1) (cyc n)).hom.app d).toFun
    (((trZ Z n).app d).toFun y)) h3)

end LeftUniversalInd

/-- The left twisted smash product `S⁰ ⊳₁ 𝕊` of Schwede, Symmetric spectra, Example 1.5, at
`m = 1`, `L = S⁰` (trivial `Σ₁`-action) and `A = 𝕊` the simplicial sphere spectrum: the spectrum
`⊳𝕊_C`, `(S⁰ ⊳₁ 𝕊)₁₊ₙ = Σ⁺₁₊ₙ ∧_{Σ₁×Σₙ} (S⁰ ∧ Sⁿ)` the wedge of `1 + n` copies of `Sⁿ` permuted
by `Σ₁₊ₙ`, with the inclusion of the summand `0` as universal pairing (a pairing `f` into `Z` is
`g ∘ ι` for exactly one `g`).
Catalogue: ht-con-twisted-smash-product. -/
def leftIndSmash_prepWitness : LeftTwistedSmash 1 S0C1 sphA where
  pt := indSpec
  ι := leftIndPairing
  universal Z β := by
    refine ⟨indLift (rightPairingOf β), fun n j a => ?_, fun g' hg => ?_⟩
    · refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
      rcases x with _ | ⟨⟨⟩, ⟨⟩⟩
      · exact ((Hom.app (indLift (rightPairingOf β)) (1 + n)).app d).map_point.trans
          ((levelHom (C := SPt) ((β.f n).app j a)).app d f).map_point.symm
      exact (left_eval_lift β n d _).trans (lv_face β n f a).symm
    · obtain ⟨g0, -, hu⟩ := indSmash_prepWitness.universal Z (rightPairingOf β)
      exact (hu g' (right_fac_of_left β g' hg)).trans
        (hu _ fun n k h j l => ind_fac (rightPairingOf β) n k h j l).symm

end

end CategoryTheory.SimplicialCategory.SymmetricSpectrum.SmashProductSanity.IndModel

