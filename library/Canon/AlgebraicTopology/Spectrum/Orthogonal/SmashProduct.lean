import Canon.AlgebraicTopology.Spectrum.Orthogonal.Flat
import Canon.FurtherNotions.OrthogonalRing
import Canon.Topology.Category.CompactlyGenerated.Pointed

open CategoryTheory Limits OnePoint Topology
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace ComplementaryLemmas

/-- The levels of an orthogonal spectrum are compactly generated and weak Hausdorff. These are the
orthogonal spectra of the source, whose spaces all have the two properties.
See more: Schwede, Global homotopy theory, Appendix A. -/
def HasConvenientLevels (Z : OrthogonalSpectrum.{u}) : Prop :=
  ∀ n, UCompactlyGeneratedSpace.{u} (Z.X n) ∧ WeakHausdorffSpace.{u} (Z.X n)

/-- The category of the orthogonal spectra with compactly generated weak Hausdorff levels.
See more: Schwede, Global homotopy theory, Appendix A. -/
abbrev ConvenientSpectrum : Type (u + 1) :=
  ObjectProperty.FullSubcategory HasConvenientLevels.{u}

end ComplementaryLemmas

open ComplementaryLemmas

namespace OrthogonalSpectrum

/-- An `O ∧ O`-space in coordinatized form (the shape of `X ∧̄ Y`): based spaces `X n m` (at
`(ℝⁿ, ℝᵐ)`) with jointly continuous based `O(n) × O(m)`-actions and based continuous structure maps
in each variable, `σ₁ : X n m ∧ Sᵖ → X q m` (`n + p = q`) and `σ₂ : X n m ∧ Sᵖ → X n q`
(`m + p = q`), unital, associative, equivariant (block sums, as in `OrthogonalSpectrum`) and
commuting with each other.
See more: Schwede, Global homotopy theory, p. 333, unnumbered.
Catalogue: ht-con-external-smash-product-of-orthogonal-spectra. -/
structure Bispectrum where
  X : ℕ → ℕ → Type u
  [top : ∀ n m, TopologicalSpace (X n m)]
  base : ∀ n m, X n m
  act : ∀ n m, O(n) × O(m) → X n m → X n m
  σ₁ : ∀ n m p q, n + p = q → X n m → 𝕊 p → X q m
  σ₂ : ∀ n m p q, m + p = q → X n m → 𝕊 p → X n q
  act_one : ∀ n m x, act n m 1 x = x
  act_mul : ∀ n m (A B : O(n) × O(m)) x, act n m (A * B) x = act n m A (act n m B x)
  act_base : ∀ n m A, act n m A (base n m) = base n m
  continuous_act : ∀ n m, Continuous fun p : (O(n) × O(m)) × X n m => act n m p.1 p.2
  continuous_σ₁ : ∀ n m p q (h : n + p = q),
    Continuous fun r : X n m × 𝕊 p => σ₁ n m p q h r.1 r.2
  continuous_σ₂ : ∀ n m p q (h : m + p = q),
    Continuous fun r : X n m × 𝕊 p => σ₂ n m p q h r.1 r.2
  σ₁_base : ∀ n m p q h v, σ₁ n m p q h (base n m) v = base q m
  σ₁_infty : ∀ n m p q h x, σ₁ n m p q h x ∞ = base q m
  σ₂_base : ∀ n m p q h v, σ₂ n m p q h (base n m) v = base n q
  σ₂_infty : ∀ n m p q h x, σ₂ n m p q h x ∞ = base n q
  σ₁_zero : ∀ n m (x : X n m), σ₁ n m 0 n rfl x ((0 : Fin 0 → ℝ) : 𝕊 0) = x
  σ₂_zero : ∀ n m (x : X n m), σ₂ n m 0 m rfl x ((0 : Fin 0 → ℝ) : 𝕊 0) = x
  σ₁_assoc : ∀ n m p q r l (h₁ : n + p = q) (h₂ : q + r = l) x (a : Fin p → ℝ) (b : Fin r → ℝ),
    σ₁ q m r l h₂ (σ₁ n m p q h₁ x a) b = σ₁ n m (p + r) l (by omega) x (Fin.append a b : Fin _ → ℝ)
  σ₂_assoc : ∀ n m p q r l (h₁ : m + p = q) (h₂ : q + r = l) x (a : Fin p → ℝ) (b : Fin r → ℝ),
    σ₂ n q r l h₂ (σ₂ n m p q h₁ x a) b = σ₂ n m (p + r) l (by omega) x (Fin.append a b : Fin _ → ℝ)
  σ₁_equivariant : ∀ n m p q (h : n + p = q) (A : O(n)) (B : O(m)) (D : O(p)) (C : O(q)),
    (C : Matrix (Fin q) (Fin q) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 D.1) → ∀ x v,
    σ₁ n m p q h (act n m (A, B) x) (OnePoint.map (D : Matrix (Fin p) (Fin p) ℝ).mulVec v) =
      act q m (C, B) (σ₁ n m p q h x v)
  σ₂_equivariant : ∀ n m p q (h : m + p = q) (A : O(n)) (B : O(m)) (D : O(p)) (C : O(q)),
    (C : Matrix (Fin q) (Fin q) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks B.1 0 0 D.1) → ∀ x v,
    σ₂ n m p q h (act n m (A, B) x) (OnePoint.map (D : Matrix (Fin p) (Fin p) ℝ).mulVec v) =
      act n q (A, C) (σ₂ n m p q h x v)
  σ₁_σ₂ : ∀ n m p q r l (h₁ : n + p = q) (h₂ : m + r = l) x u v,
    σ₂ q m r l h₂ (σ₁ n m p q h₁ x u) v = σ₁ n l p q h₁ (σ₂ n m r l h₂ x v) u

attribute [instance] Bispectrum.top

/-- The external smash product `X ∧̄ Y`: `(X ∧̄ Y)(ℝⁿ, ℝᵐ) = X(ℝⁿ) ∧ Y(ℝᵐ)`, `(A, B)` acting by
`X(A) ∧ Y(B)`, structure maps `(x ∧ y, u) ↦ σ(x, u) ∧ y` and `(x ∧ y, u) ↦ x ∧ σ(y, u)`.
`∧` is `_root_.SmashProduct`, the quotient of the product of `Top`: it agrees with the smash
product of `T∗` (compactly generated spaces) where `X(ℝⁿ) × Y(ℝᵐ)` is already compactly generated,
for example when one factor is locally compact Hausdorff and the other is compactly generated;
otherwise it can be coarser. `act`, `σ₁`,
`σ₂` are the values on the generating morphisms `(0, A) ∧ (0, B)`, `(u, incl) ∧ Id`,
`Id ∧ (v, incl)` of `O ∧ O`. Not claimed: the coordinate-free functor on `O ∧ O`.
See more: Schwede, Global homotopy theory, p. 333, unnumbered.
Catalogue: ht-con-external-smash-product-of-orthogonal-spectra. -/
def externalSmash (X Y : OrthogonalSpectrum.{u}) : Bispectrum.{u} where
  X n m := _root_.SmashProduct (X.base n) (Y.base m)
  base n m := _root_.SmashProduct.base (X.base n) (Y.base m)
  act n m q := Quot.lift (fun p => _root_.SmashProduct.mk (X.base n) (Y.base m)
    (X.act n q.1 p.1) (Y.act m q.2 p.2)) fun p p' h => Quot.sound
      ⟨h.1.imp (fun e => by rw [e, X.act_base]) (fun e => by rw [e, Y.act_base]),
        h.2.imp (fun e => by rw [e, X.act_base]) (fun e => by rw [e, Y.act_base])⟩
  σ₁ n m p q h := Quot.lift (fun r u => _root_.SmashProduct.mk (X.base q) (Y.base m)
    (X.σ n p q h r.1 u) r.2) fun r r' e => funext fun u => Quot.sound
      ⟨e.1.imp (fun e => by rw [e, X.σ_base]) id, e.2.imp (fun e => by rw [e, X.σ_base]) id⟩
  σ₂ n m p q h := Quot.lift (fun r v => _root_.SmashProduct.mk (X.base n) (Y.base q)
    r.1 (Y.σ m p q h r.2 v)) fun r r' e => funext fun v => Quot.sound
      ⟨e.1.imp id (fun e => by rw [e, Y.σ_base]), e.2.imp id (fun e => by rw [e, Y.σ_base])⟩
  act_one n m x := Quot.inductionOn x fun p => by
    show Quot.mk _ (X.act n 1 p.1, Y.act m 1 p.2) = Quot.mk _ p
    rw [X.act_one, Y.act_one]
  act_mul n m q q' x := Quot.inductionOn x fun p => by
    show Quot.mk _ (X.act n (q.1 * q'.1) p.1, Y.act m (q.2 * q'.2) p.2) =
      Quot.mk _ (X.act n q.1 (X.act n q'.1 p.1), Y.act m q.2 (Y.act m q'.2 p.2))
    rw [X.act_mul, Y.act_mul]
  act_base n m q := by
    show Quot.mk _ (X.act n q.1 (X.base n), Y.act m q.2 (Y.base m)) = Quot.mk _ (X.base n, Y.base m)
    rw [X.act_base, Y.act_base]
  continuous_act n m := by
    have hO : ∀ k, LocallyCompactSpace O(k) := fun k => by
      have : LocallyCompactSpace (Matrix (Fin k) (Fin k) ℝ) :=
        inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → ℝ))
      have hc : IsClosed (O(k) : Set (Matrix (Fin k) (Fin k) ℝ)) := by
        have e : (O(k) : Set (Matrix (Fin k) (Fin k) ℝ)) =
            {A | star A * A = 1} ∩ {A | A * star A = 1} := Set.ext fun A => Unitary.mem_iff
        rw [e]
        exact (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
          continuous_const).inter
          (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
            continuous_const)
      exact hc.locallyCompactSpace
    exact isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      (((X.continuous_act n).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).prodMk
      ((Y.continuous_act m).comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))))
  continuous_σ₁ n m p q h := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (((X.continuous_σ n p q h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)))
  continuous_σ₂ n m p q h := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prodMk
      ((Y.continuous_σ m p q h).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  σ₁_base n m p q h v := Quot.sound ⟨Or.inl (X.σ_base n p q h v), Or.inl rfl⟩
  σ₁_infty n m p q h x := Quot.inductionOn x fun r =>
    Quot.sound ⟨Or.inl (X.σ_infty n p q h r.1), Or.inl rfl⟩
  σ₂_base n m p q h v := Quot.sound ⟨Or.inr (Y.σ_base m p q h v), Or.inl rfl⟩
  σ₂_infty n m p q h x := Quot.inductionOn x fun r =>
    Quot.sound ⟨Or.inr (Y.σ_infty m p q h r.2), Or.inl rfl⟩
  σ₁_zero n m x := Quot.inductionOn x fun r => by
    show Quot.mk _ (X.σ n 0 n rfl r.1 _, r.2) = Quot.mk _ r
    rw [X.σ_zero]
  σ₂_zero n m x := Quot.inductionOn x fun r => by
    show Quot.mk _ (r.1, Y.σ m 0 m rfl r.2 _) = Quot.mk _ r
    rw [Y.σ_zero]
  σ₁_assoc n m p q r l h₁ h₂ x a b := Quot.inductionOn x fun s => by
    show Quot.mk _ (X.σ q r l h₂ (X.σ n p q h₁ s.1 a) b, s.2) =
      Quot.mk _ (X.σ n (p + r) l _ s.1 _, s.2)
    rw [X.σ_assoc]
  σ₂_assoc n m p q r l h₁ h₂ x a b := Quot.inductionOn x fun s => by
    show Quot.mk _ (s.1, Y.σ q r l h₂ (Y.σ m p q h₁ s.2 a) b) =
      Quot.mk _ (s.1, Y.σ m (p + r) l _ s.2 _)
    rw [Y.σ_assoc]
  σ₁_equivariant n m p q h A B D C hC x v := Quot.inductionOn x fun s => by
    show Quot.mk _ (X.σ n p q h (X.act n A s.1) _, Y.act m B s.2) =
      Quot.mk _ (X.act q C (X.σ n p q h s.1 v), Y.act m B s.2)
    rw [X.σ_equivariant n p q h A D C hC]
  σ₂_equivariant n m p q h A B D C hC x v := Quot.inductionOn x fun s => by
    show Quot.mk _ (X.act n A s.1, Y.σ m p q h (Y.act m B s.2) _) =
      Quot.mk _ (X.act n A s.1, Y.act q C (Y.σ m p q h s.2 v))
    rw [Y.σ_equivariant m p q h B D C hC]
  σ₁_σ₂ n m p q r l h₁ h₂ x u v := Quot.inductionOn x fun _ => rfl

/-- A bimorphism `i : (X, Y) → Z`, based continuous `i : X(ℝⁿ) ∧ Y(ℝᵐ) → Z(ℝᵏ)`,
`O(n) × O(m)`-equivariant (block sum), `i(x, σ(y, u)) = σ(i(x, y), u)` and
`i(σ(x, u), y) = Z(ℝⁿ ⊕ τ)(σ(i(x, y), u))`, `τ` moving the block of `u` past that of `y`.
`X(ℝⁿ) × Y(ℝᵐ)` is the product of compactly generated spaces: `i` is continuous when its composites
with the continuous maps from compact Hausdorff spaces to the product set are.
See more: Schwede, Global homotopy theory, Definition 3.5.1.
Catalogue: ht-def-bimorphism.
Catalogue: ht-def-smash-product-of-spectra-2. -/
structure Bimorphism (X Y Z : OrthogonalSpectrum.{u}) where
  map : ∀ n m k, n + m = k → X.X n → Y.X m → Z.X k
  continuous_map : ∀ n m k (h : n + m = k),
    KContinuous.{u} fun p : X.X n × Y.X m => map n m k h p.1 p.2
  map_base : ∀ n m k h x y,
    map n m k h (X.base n) y = Z.base k ∧ map n m k h x (Y.base m) = Z.base k
  map_equivariant : ∀ n m k (h : n + m = k) (A : O(n)) (B : O(m)) (C : O(k)),
    (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1) → ∀ x y,
    map n m k h (X.act n A x) (Y.act m B y) = Z.act k C (map n m k h x y)
  map_σ_right : ∀ n m p q k l (h₁ : m + p = q) (h₂ : n + q = l) (h₃ : n + m = k)
    (h₄ : k + p = l) x y u, map n q l h₂ x (Y.σ m p q h₁ y u) = Z.σ k p l h₄ (map n m k h₃ x y) u
  map_σ_left : ∀ n m p q k l (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (C : O(l)), (∀ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ),
      (C : Matrix (Fin l) (Fin l) ℝ) *ᵥ (Fin.append (Fin.append a b ∘ Fin.cast h₃.symm) c ∘
        Fin.cast h₄.symm) = Fin.append (Fin.append a c ∘ Fin.cast h₁.symm) b ∘ Fin.cast h₂.symm) →
    ∀ x y u, map q m l h₂ (X.σ n p q h₁ x u) y = Z.act l C (Z.σ k p l h₄ (map n m k h₃ x y) u)

theorem Bimorphism.continuous_postcomp {X Y Z Z' : OrthogonalSpectrum.{u}} (i : Bimorphism X Y Z)
    (φ : Z ⟶ Z') (n m k : ℕ) (h : n + m = k) :
    KContinuous.{u} fun p : X.X n × Y.X m => φ.f k (i.map n m k h p.1 p.2) :=
  (φ.continuous_f k).continuousGeneratedBy.comp (i.continuous_map n m k h)

/-- The bimorphism `φ ∘ i = {φ(ℝᵏ) ∘ i}` for `φ : Z → Z'`.
See more: Schwede, Global homotopy theory, Definition 3.5.1.
Catalogue: ht-def-smash-product-of-spectra-2. -/
def Bimorphism.postcomp {X Y Z Z' : OrthogonalSpectrum.{u}} (i : Bimorphism X Y Z) (φ : Z ⟶ Z') :
    Bimorphism X Y Z' where
  map n m k h x y := φ.f k (i.map n m k h x y)
  continuous_map := i.continuous_postcomp φ
  map_base n m k h x y := ⟨by rw [(i.map_base n m k h x y).1, φ.f_base],
    by rw [(i.map_base n m k h x y).2, φ.f_base]⟩
  map_equivariant n m k h A B C hC x y := by rw [i.map_equivariant n m k h A B C hC, φ.f_act]
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y u := by rw [i.map_σ_right n m p q k l h₁ h₂ h₃ h₄, φ.f_σ]
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y u := by
    simp only [i.map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC, φ.f_act, φ.f_σ]

theorem Bimorphism.continuous_precomp {X X' Y Y' Z : OrthogonalSpectrum.{u}}
    (i : Bimorphism X Y Z) (f : X' ⟶ X) (g : Y' ⟶ Y) (n m k : ℕ) (h : n + m = k) :
    KContinuous.{u} fun p : X'.X n × Y'.X m => i.map n m k h (f.f n p.1) (g.f m p.2) :=
  (i.continuous_map n m k h).comp
    ((f.continuous_f n).prodMap (g.continuous_f m)).continuousGeneratedBy

/-- The bimorphism `i ∘ (f ∧ g)` for `f : X' → X`, `g : Y' → Y`.
See more: Schwede, Global homotopy theory, p. 401, prose (before Proposition 4.3.23).
Catalogue: ht-def-pushout-product-4. -/
def Bimorphism.precomp {X X' Y Y' Z : OrthogonalSpectrum.{u}} (i : Bimorphism X Y Z) (f : X' ⟶ X)
    (g : Y' ⟶ Y) : Bimorphism X' Y' Z where
  map n m k h x y := i.map n m k h (f.f n x) (g.f m y)
  continuous_map := i.continuous_precomp f g
  map_base n m k h x y := ⟨by rw [f.f_base]; exact (i.map_base n m k h (X.base n) (g.f m y)).1,
    by rw [g.f_base]; exact (i.map_base n m k h (f.f n x) (Y.base m)).2⟩
  map_equivariant n m k h A B C hC x y := by
    rw [f.f_act, g.f_act]; exact i.map_equivariant n m k h A B C hC _ _
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y u := by
    rw [g.f_σ]; exact i.map_σ_right n m p q k l h₁ h₂ h₃ h₄ _ _ _
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y u := by
    rw [f.f_σ]; exact i.map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC _ _ _

/-- A smash product `(X ∧ Y, i)`: a spectrum with a universal bimorphism `i : (X, Y) → X ∧ Y`,
`f ↦ f ∘ i` bijective from `Sp(X ∧ Y, Z)` to bimorphisms `(X, Y) → Z` for every `Z`.
As in the source, the levels of `X ∧ Y` and of all `Z` are compactly generated and weak Hausdorff.
Those of `X` and `Y` need not be.
See more: Schwede, Global homotopy theory, Definition 3.5.1.
Catalogue: ht-def-smash-product-of-spectra-2. -/
structure SmashProduct (X Y : OrthogonalSpectrum.{u}) where
  spectrum : OrthogonalSpectrum.{u}
  convenient : HasConvenientLevels spectrum
  ι : Bimorphism X Y spectrum
  universal : ∀ Z : OrthogonalSpectrum.{u}, HasConvenientLevels Z →
    Function.Bijective fun φ : spectrum ⟶ Z => ι.postcomp φ

/-- `f ∧ g : A ∧ X → B ∧ Y`, the morphism with `(f ∧ g) ∘ i = i ∘ (f ∧ g)`.
See more: Schwede, Global homotopy theory, p. 401, prose (before Proposition 4.3.23).
Catalogue: ht-def-pushout-product-4. -/
noncomputable def SmashProduct.map {A B X Y : OrthogonalSpectrum.{u}} (P : SmashProduct A X)
    (Q : SmashProduct B Y) (f : A ⟶ B) (g : X ⟶ Y) : P.spectrum ⟶ Q.spectrum :=
  (Equiv.ofBijective _ (P.universal Q.spectrum Q.convenient)).symm (Q.ι.precomp f g)

/-- The pushout-product `f □ g = (f ∧ Y) ∪ (B ∧ g) : A ∧ Y ∪_{A ∧ X} B ∧ X → B ∧ Y`, for chosen
smash products `S`. The pushout is the one of the spectra with compactly generated weak Hausdorff
levels.
See more: Schwede, Global homotopy theory, p. 401, prose (before Proposition 4.3.23).
Catalogue: ht-def-pushout-product-4. -/
noncomputable def pushoutProduct [HasPushouts ConvenientSpectrum.{u}]
    (S : ∀ X Y : OrthogonalSpectrum.{u}, SmashProduct X Y) {A B X Y : OrthogonalSpectrum.{u}}
    (f : A ⟶ B) (g : X ⟶ Y) :
    (pushout (C := ConvenientSpectrum.{u}) (X := ⟨_, (S A X).convenient⟩)
      (Y := ⟨_, (S A Y).convenient⟩) (Z := ⟨_, (S B X).convenient⟩)
      (ObjectProperty.homMk ((S A X).map (S A Y) (𝟙 A) g))
      (ObjectProperty.homMk ((S A X).map (S B X) f (𝟙 X)))).obj ⟶ (S B Y).spectrum :=
  (pushout.desc (W := ⟨_, (S B Y).convenient⟩)
    (ObjectProperty.homMk ((S A Y).map (S B Y) f (𝟙 Y)))
    (ObjectProperty.homMk ((S B X).map (S B Y) (𝟙 B) g)) (ObjectProperty.hom_ext _ (by
      have key : ∀ {A' B' X' Y' : OrthogonalSpectrum.{u}} (P : SmashProduct A' X')
          (Q : SmashProduct B' Y') (f' : A' ⟶ B') (g' : X' ⟶ Y'),
          P.ι.postcomp (P.map Q f' g') = Q.ι.precomp f' g' := fun P Q _ _ =>
        Equiv.apply_symm_apply (Equiv.ofBijective _ (P.universal Q.spectrum Q.convenient)) _
      refine ((S A X).universal _ (S B Y).convenient).1 ?_
      change ((S A X).ι.postcomp ((S A X).map (S A Y) (𝟙 A) g)).postcomp
          ((S A Y).map (S B Y) f (𝟙 Y)) =
        ((S A X).ι.postcomp ((S A X).map (S B X) f (𝟙 X))).postcomp
          ((S B X).map (S B Y) (𝟙 B) g)
      rw [key, key]
      change ((S A Y).ι.postcomp ((S A Y).map (S B Y) f (𝟙 Y))).precomp (𝟙 A) g =
        ((S B X).ι.postcomp ((S B X).map (S B Y) (𝟙 B) g)).precomp f (𝟙 X)
      rw [key, key]
      rfl))).hom

/-- `I ⊏ I'`: every morphism in `I` is isomorphic (in the arrow category) to one in `I'`.
See more: Schwede, Global homotopy theory, pp. 401-402, prose ('We introduce another piece…').
Catalogue: ht-not-notation-i-i-domination-up-to-isomorphism-and-i-i-set-of-pus. -/
def DominatedBy (I I' : MorphismProperty OrthogonalSpectrum.{u}) : Prop := I ≤ I'.isoClosure

/-- `I □ I'`: the class of all pushout-products `f □ g` with `f ∈ I`, `g ∈ I'`.
See more: Schwede, Global homotopy theory, pp. 401-402, prose ('We introduce another piece…').
Catalogue: ht-not-notation-i-i-domination-up-to-isomorphism-and-i-i-set-of-pus. -/
noncomputable def pushoutProducts [HasPushouts ConvenientSpectrum.{u}]
    (S : ∀ X Y : OrthogonalSpectrum.{u}, SmashProduct X Y)
    (I I' : MorphismProperty OrthogonalSpectrum.{u}) : MorphismProperty OrthogonalSpectrum.{u} :=
  MorphismProperty.ofHoms fun p : {f : Arrow OrthogonalSpectrum.{u} // I f.hom} ×
    {g : Arrow OrthogonalSpectrum.{u} // I' g.hom} => pushoutProduct S p.1.1.hom p.2.1.hom

/-- `w ↦ μ(f(w'), g(w''))` on `Sᵃ⁺ᵇ`, `w = (w', w'')` (first `a` coordinates, last `b`),
`∞ ↦ c₀`: the composite `Sᵃ⁺ᵇ ≅ Sᵃ ∧ Sᵇ → A ∧ B → C`.
See more: Schwede, Global homotopy theory, Construction 3.5.12.
Catalogue: ht-con-external-product-on-stable-homotopy-groups. -/
def smashPairing {A B C : Type*} {a b : ℕ} (μ : A → B → C) (c₀ : C) (f : 𝕊 a → A) (g : 𝕊 b → B) :
    𝕊 (a + b) → C := fun w => w.elim c₀ fun v =>
  μ (f ((fun j => v (Fin.castAdd b j) : Fin a → ℝ) : 𝕊 a))
    (g ((fun j => v (Fin.natAdd a j) : Fin b → ℝ) : 𝕊 b))

/-- Auxiliary: the middle arrows `f ∧ g`, then `i`, of Construction 3.5.12, before the shuffle and
the twist: `f : Sᵃ → X(ℝⁿ)`, `g : Sᵇ → Y(ℝᵐ)` give `i ∘ (f ∧ g) : Sᵃ⁺ᵇ → Z(ℝⁿ⁺ᵐ)` on concatenated
coordinates (first `a` to `f`, last `b` to `g`). Not the printed representative: for `a = n + k`,
`b = m + l` that is `externalProductShuffle`, which differs from this map by the block permutation
moving `ℝᵏ` past `ℝᵐ`; the two agree for `a = n`, `b = m`. `f`, `g` are any functions; the
composite is based, and continuous when `f`, `g` are continuous and based.
See more: Schwede, Global homotopy theory, Construction 3.5.12 (auxiliary; the printed notion is
`externalProductShuffle`).
Catalogue: ht-con-external-product-on-stable-homotopy-groups. -/
def externalProductRep {X Y Z : OrthogonalSpectrum.{u}} (i : Bimorphism X Y Z) {a b n m : ℕ}
    (f : 𝕊 a → X.X n) (g : 𝕊 b → Y.X m) : 𝕊 (a + b) → Z.X (n + m) :=
  smashPairing (i.map n m (n + m) rfl) (Z.base (n + m)) f g

/-- The representative of `[f] × [g]` of Construction 3.5.12, with `U = V = 0` and `G` suppressed:
for `f : Sⁿ⁺ᵏ → X(ℝⁿ)`, `g : Sᵐ⁺ˡ → Y(ℝᵐ)` (classes in `π_k`, `π_l`, `k, l ≥ 0`, loop coordinates
last), the composite `S^{(n+m)+(k+l)} ≅ Sⁿ⁺ᵏ ∧ Sᵐ⁺ˡ → X(ℝⁿ) ∧ Y(ℝᵐ) → Z(ℝⁿ⁺ᵐ)`, the first map
the shuffle `(x, y, u, w) ↦ ((x, u), (y, w))` (`x ∈ ℝⁿ`, `y ∈ ℝᵐ`, `u ∈ ℝᵏ`, `w ∈ ℝˡ`), `∞ ↦ ∗`;
`i` is any bimorphism `(X, Y) → Z`; the printed representative is the case `i = P.ι` for
`P : SmashProduct X Y`; with `V = 0` the twist `τ` is the identity. Stated for any bimorphism
`i : (X, Y) → Z`; the print's is `i = P.ι`, `Z = P.spectrum`, `P : SmashProduct X Y`. `f`, `g`
are any functions; the composite is based, and continuous when `f`, `g` are continuous and based.
At `k = l = 0` it is `externalProductRep` (the form of `omegaBulletPairing`). Not claimed: negative
degrees, the twist for general `U`, `V`, the `G`-equivariant case, the pairing on `π^G_*` and
independence of representatives.
See more: Schwede, Global homotopy theory, Construction 3.5.12.
Catalogue: ht-con-external-product-on-stable-homotopy-groups. -/
def externalProductShuffle {X Y Z : OrthogonalSpectrum.{u}} (i : Bimorphism X Y Z)
    {n m k l : ℕ} (f : 𝕊 (n + k) → X.X n) (g : 𝕊 (m + l) → Y.X m) :
    𝕊 (n + m + (k + l)) → Z.X (n + m) := fun w => w.elim (Z.base (n + m)) fun v =>
  i.map n m (n + m) rfl
    (f ((Fin.append (fun j => v (Fin.castAdd (k + l) (Fin.castAdd m j)))
      (fun j => v (Fin.natAdd (n + m) (Fin.castAdd l j))) : Fin (n + k) → ℝ) : 𝕊 (n + k)))
    (g ((Fin.append (fun j => v (Fin.castAdd (k + l) (Fin.natAdd n j)))
      (fun j => v (Fin.natAdd (n + m) (Fin.natAdd k j))) : Fin (m + l) → ℝ) : 𝕊 (m + l)))

/-- `(Ω•X)(ℝⁿ) = map_*(Sⁿ, X(ℝⁿ))`, `O(n)` acting by conjugation
`(A · f)(v) = A · f(A⁻¹ v)`.
See more: Schwede, Global homotopy theory, Construction 4.1.6.
Catalogue: ht-con-the-orthogonal-space-x-associated-to-an-orthogonal-spectrum. -/
def omegaBulletLevel (X : OrthogonalSpectrum.{u}) (n : ℕ) : Action TopCat.{u} O(n) where
  V := TopCat.of {f : C(𝕊 n, X.X n) // f ∞ = X.base n}
  ρ :=
    { toFun A :=
        let r : C(𝕊 n, 𝕊 n) := ⟨OnePoint.map ((A⁻¹ : O(n)) : Matrix (Fin n) (Fin n) ℝ).mulVec,
          (Homeomorph.onePointCongr (LinearEquiv.toContinuousLinearEquiv
            (Matrix.UnitaryGroup.toLinearEquiv A⁻¹)).toHomeomorph).continuous⟩
        let a : C(X.X n, X.X n) :=
          ⟨X.act n A, (X.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
        have hb : ∀ f : {f : C(𝕊 n, X.X n) // f ∞ = X.base n}, a.comp (f.1.comp r) ∞ = X.base n :=
          fun f => by
            show X.act n A (f.1 ∞) = X.base n
            rw [f.2, X.act_base]
        TopCat.ofHom ⟨fun f => ⟨a.comp (f.1.comp r), hb f⟩,
          (((ContinuousMap.continuous_postcomp a).comp (ContinuousMap.continuous_precomp r)).comp
            continuous_subtype_val).subtype_mk hb⟩
      map_one' := TopCat.ext fun f => Subtype.ext (ContinuousMap.ext fun v => by
        show X.act n 1 (f.1 (OnePoint.map ((1⁻¹ : O(n)) : Matrix (Fin n) (Fin n) ℝ).mulVec v)) =
          f.1 v
        rw [inv_one, X.act_one]
        induction v using OnePoint.rec <;>
          simp only [OneMemClass.coe_one, map_infty, map_some, Matrix.one_mulVec])
      map_mul' A B := TopCat.ext fun f => Subtype.ext (ContinuousMap.ext fun v => by
        show X.act n (A * B) (f.1 (OnePoint.map (((A * B)⁻¹ : O(n)) :
            Matrix (Fin n) (Fin n) ℝ).mulVec v)) = X.act n A (X.act n B (f.1 (OnePoint.map
            ((B⁻¹ : O(n)) : Matrix (Fin n) (Fin n) ℝ).mulVec
              (OnePoint.map ((A⁻¹ : O(n)) : Matrix (Fin n) (Fin n) ℝ).mulVec v))))
        rw [X.act_mul, mul_inv_rev]
        induction v using OnePoint.rec <;> simp only [Submonoid.coe_mul,
          Matrix.UnitaryGroup.inv_val, map_infty, map_some, Matrix.mulVec_mulVec]) }

/-- The `(ℝⁿ, ℝᵐ)`-component of the bimorphism `(Ω•X, Ω•Y) → Ω•(X ∧ Y)` of
(4.1.15): `(f, g) ↦ i ∘ (f ∧ g) : Sⁿ⁺ᵐ → Z(ℝⁿ⁺ᵐ)`.
See more: Schwede, Global homotopy theory, equation (4.1.15).
Catalogue: ht-con-lax-symmetric-monoidal-transformation-comparing-the-box-prod. -/
def omegaBulletPairing {X Y Z : OrthogonalSpectrum.{u}} (i : Bimorphism X Y Z) {n m : ℕ}
    (f : {f : C(𝕊 n, X.X n) // f ∞ = X.base n}) (g : {g : C(𝕊 m, Y.X m) // g ∞ = Y.base m}) :
    𝕊 (n + m) → Z.X (n + m) :=
  externalProductRep i f.1 g.1

/-- The multiplication of the orthogonal monoid space `Ω•R` at `(ℝⁿ, ℝᵐ)`:
`(f, g) ↦ μ ∘ (f ∧ g)`.
See more: Schwede, Global homotopy theory, Example 4.1.16.
Catalogue: ht-con-orthogonal-monoid-space-omega-bullet-r-associated-with-an-or. -/
def omegaBulletMul (R : OrthogonalRingSpectrum.{u}) {n m : ℕ}
    (f : {f : C(𝕊 n, R.X n) // f ∞ = R.base n}) (g : {g : C(𝕊 m, R.X m) // g ∞ = R.base m}) :
    𝕊 (n + m) → R.X (n + m) :=
  smashPairing (R.μ n m (n + m) rfl) (R.base (n + m)) f.1 g.1

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ` (`n + m = k`), `∞` if either argument is `∞`.
See more: Schwede, Global homotopy theory, equation (4.1.17).
Catalogue: ht-con-comparison-morphism-from-smash-product-of-suspension-spectra. -/
def sphereJoin {n m k : ℕ} (h : n + m = k) (v : 𝕊 n) (w : 𝕊 m) : 𝕊 k :=
  v.elim ∞ fun a => w.elim ∞ fun b => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k)

/-- The bimorphism `Σ^∞_+ X ∧ Σ^∞_+ Y → Σ^∞_+(X ⊠ Y)` on representatives `v ∧ x` of
`Sⁿ ∧ X(ℝⁿ)₊`: `(v ∧ x, w ∧ y) ↦ (v, w) ∧ μ(x, y)`, `μ` the box product's `i_{ℝⁿ,ℝᵐ}`.
See more: Schwede, Global homotopy theory, equation (4.1.17).
Catalogue: ht-con-comparison-morphism-from-smash-product-of-suspension-spectra. -/
def suspensionPairing {A B C : Type*} {n m : ℕ} (μ : A → B → C) (p : 𝕊 n × A) (q : 𝕊 m × B) :
    𝕊 (n + m) × C :=
  (sphereJoin rfl p.1 q.1, μ p.2 q.2)

/-- The monoid ring spectrum `S[M] = Σ^∞_+ M` of a topological monoid, pinned: level `n` is
`Sⁿ ∧ M₊` through `pt n v a = v ∧ a` (bijective, quotient topology), `A · (v ∧ a) = Av ∧ a`,
`σ(v ∧ a, w) = (v, w) ∧ a`, `μ(v ∧ a, w ∧ b) = (v, w) ∧ ab`, unit `0 ∧ 1 ∈ S⁰ ∧ M₊`. The
formula for `σ` with `w = ∞` says that `∞ ∧ a` is the basepoint.
`σ` is the library's right-handed structure map, the new sphere on the right and its coordinates
last: Schwede's `σ^op`; the printed `σ_{V,W} : S^V ∧ X(W) → X(V ⊕ W)` is `w ∧ x ↦ χ · σ(x, w)`,
`χ` the block swap `(v, w) ↦ (w, v)`. The source's monoids are compactly generated weak Hausdorff
spaces whose product `M × M → M` is continuous on the product of compactly generated spaces. Nothing
is asked of `M` here, since `μ` is continuous in this sense and determines the product of `M`.
See more: Schwede, Global homotopy theory, p. 359, prose (within Construction 4.1.19).
Catalogue: ht-def-spherical-group-ring-monoid-ring-spectrum. -/
structure MonoidRingSpectrum (M : Type) [Monoid M] [TopologicalSpace M] where
  ring : FurtherNotions.OrthogonalRing
  pt : ∀ n, 𝕊 n → M → ring.X n
  bijective : ∀ n, Function.Bijective fun q : Option ((Fin n → ℝ) × M) =>
    q.elim (ring.base n) fun r => pt n r.1 r.2
  isQuotientMap : ∀ n, Topology.IsQuotientMap fun q : 𝕊 n × (M ⊕ Unit) =>
    Sum.elim (pt n q.1) (fun _ => ring.base n) q.2
  act_pt : ∀ n (A : O(n)) v a,
    ring.act n A (pt n v a) = pt n (OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec v) a
  σ_pt : ∀ n m k (h : n + m = k) v w a, ring.σ n m k h (pt n v a) w = pt k (sphereJoin h v w) a
  μ_pt : ∀ n m k (h : n + m = k) v w a b,
    ring.μ n m k h (pt n v a) (pt m w b) = pt k (sphereJoin h v w) (a * b)
  ι_pt : ring.ι = pt 0 ((0 : Fin 0 → ℝ) : 𝕊 0) 1

end OrthogonalSpectrum
