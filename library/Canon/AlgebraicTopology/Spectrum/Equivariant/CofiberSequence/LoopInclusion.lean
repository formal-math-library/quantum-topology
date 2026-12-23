import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence

open CategoryTheory OnePoint ContAction ContAction.Based unitInterval
open CoordinateFree.GPrespectrum (circleQuot circleQuot_zero circleQuot_one)

noncomputable section

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]

variable (G) in
/-- The based `G`-space `S¹ = ℝ ∪ {∞}`, based at `∞`, with the trivial `G`-action: the
circle whose based maps into `Y(V)` make up `ΩY(V)`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 263–264.

Catalogue: ht-con-homotopy-fiber.
-/
def circleSphere : Based G :=
  Based.ofAct (OnePoint ℝ) ∞ (fun _ x => x) continuous_snd (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl)

/-- Level `n` of `i : ΩY → F(f)`: a based loop `ω : S¹ → Y n` goes to `(ω ∘ q, ∗)`, the
path `t ↦ ω(q(t))` (from `∗` to `∗ = f(∗)`) with the basepoint of `X n` as lift.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber.
-/
def homotopyFiberInclLevel {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (Ω : Cotensor (circleSphere G) Y) (n : ℕ) :
    C(Ω.obj.obj.V.X n, (homotopyFiberSpectrum f).obj.V.X n) :=
  ⟨fun ω => ⟨(⟨fun t => (Ω.e n ω).1 (circleQuot t), (Ω.e n ω).1.continuous.comp
        circleQuot.continuous⟩, X.obj.V.base n),
      (congrArg (Ω.e n ω).1 circleQuot_zero).trans (Ω.e n ω).2,
      ((congrArg (Ω.e n ω).1 circleQuot_one).trans (Ω.e n ω).2).trans
        (f.hom.hom.f_base n).symm⟩,
    ((ContinuousMap.continuous_of_continuous_uncurry _ (by
      have hev : Continuous fun p : C(OnePoint ℝ, Y.obj.V.X n) × OnePoint ℝ => p.1 p.2 :=
        continuous_eval
      exact hev.comp ((continuous_subtype_val.comp
        ((Ω.e n).continuous.comp continuous_fst)).prodMk
          (circleQuot.continuous.comp continuous_snd)))).prodMk continuous_const).subtype_mk _⟩

/-- The inclusion `i : ΩY → F(f)`, `i(ω) = (ω ∘ q, ∗)`, of the loop spectrum `ΩY` (a cotensor
of `Y` with `S¹`) into the homotopy fiber of a morphism `f : X → Y` of orthogonal `G`-spectra,
as a morphism of orthogonal `G`-spectra. `q = circleQuot : [0,1] → S¹` sends `0, 1` to `∞` and
passes to a homeomorphism `[0,1]/{0,1} ≅ S¹`, as the source's `t` of (3.1.32) does; it is
not that formula. Not proved here: `q(1 − x) = −q(x)`; the orientation of `q` against `t`
is not compared.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber.
-/
def homotopyFiberIncl {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (Ω : Cotensor (circleSphere G) Y) : Ω.obj ⟶ homotopyFiberSpectrum f :=
  ObjectProperty.homMk
    { hom :=
        { f := fun n => homotopyFiberInclLevel f Ω n
          continuous_f := fun n => (homotopyFiberInclLevel f Ω n).continuous
          f_base := fun n => Subtype.ext <| Prod.ext
            (ContinuousMap.ext fun _ => DFunLike.congr_fun (Ω.e_base n) _) rfl
          f_act := fun n A ω => Subtype.ext <| Prod.ext
            (ContinuousMap.ext fun _ => Ω.e_act n A ω _) (X.obj.V.act_base n A).symm
          f_σ := fun n m k h ω v => Subtype.ext <| Prod.ext
            (ContinuousMap.ext fun _ => Ω.e_σ n m k h ω v _) (X.obj.V.σ_base n m k h v).symm }
      comm := fun g => homotopyFiberHom_ext (funext fun n => funext fun ω => Subtype.ext <|
        Prod.ext (ContinuousMap.ext fun _ => Ω.e_ext n g ω _) ((X.obj.ρ g).f_base n).symm) }

variable (G) in
/-- The based `G`-space `[0,1]₊` (trivial action, disjoint basepoint): based maps
`[0,1]₊ → Y(V)` are the unbased paths `[0,1] → Y(V)`, so a cotensor of `Y` with `[0,1]₊` is the
path spectrum `Y^{[0,1]}` of the square.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def intervalPlus : Based G :=
  addBasepoint.obj (ContAction.trivial G (TopCat.of I))

/-- The path `t ↦ λ(t)` in `Y n` of a point `λ` of level `n` of `Y^{[0,1]}`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def pathOf {Y : OrthogonalGSpectrum.{0} G} (P : Cotensor (intervalPlus G) Y) (n : ℕ)
    (y : P.obj.obj.V.X n) : C(I, Y.obj.V.X n) :=
  (P.e n y).1.comp ⟨Sum.inl, continuous_inl⟩

/-- `y ↦ pathOf P n y` is continuous (compact-open topologies).
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
theorem continuous_pathOf {Y : OrthogonalGSpectrum.{0} G} (P : Cotensor (intervalPlus G) Y)
    (n : ℕ) : Continuous (pathOf P n) :=
  (ContinuousMap.continuous_precomp _).comp (continuous_subtype_val.comp (P.e n).continuous)

/-- The evaluation `ev_t : Y^{[0,1]} → Y`, `λ ↦ λ(t)`, a morphism of orthogonal
`G`-spectra; `(ev₀, ev₁)` is the lower map `λ ↦ (λ(0), λ(1))` of the square.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def pathEval {Y : OrthogonalGSpectrum.{0} G} (P : Cotensor (intervalPlus G) Y) (t : I) :
    P.obj ⟶ Y :=
  ObjectProperty.homMk
    { hom :=
        { f := fun n y => pathOf P n y t
          continuous_f := fun n => (continuous_eval_const t).comp
            (continuous_pathOf P n)
          f_base := fun n => DFunLike.congr_fun (P.e_base n) _
          f_act := fun n A y => P.e_act n A y _
          f_σ := fun n m k h y v => P.e_σ n m k h y v _ }
      comm := fun g => homotopyFiberHom_ext (funext fun n => funext fun y => P.e_ext n g y _) }

/-- Level `n` of the map `F(f) → Y^{[0,1]}`, `(λ, x) ↦ λ` (extended by `∗` on the
added basepoint of `[0,1]₊`).
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def homotopyFiberPathLevel {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (n : ℕ) :
    C((homotopyFiberSpectrum f).obj.V.X n, P.obj.obj.V.X n) :=
  ⟨fun p => (P.e n).symm ⟨⟨Sum.elim p.1.1 fun _ => Y.obj.V.base n,
      p.1.1.continuous.sumElim continuous_const⟩, rfl⟩,
    (P.e n).symm.continuous.comp (Continuous.subtype_mk
      (ContinuousMap.continuous_of_continuous_uncurry _ (by
        have hev : Continuous fun q : C(I, Y.obj.V.X n) × I => q.1 q.2 := continuous_eval
        have h := ((hev.comp ((continuous_subtype_val.comp continuous_fst).fst.prodMk
          continuous_snd)).sumElim (continuous_const (y := Y.obj.V.base n))).comp
            (Homeomorph.prodSumDistrib (X := (homotopyFiberSpectrum f).obj.V.X n)
              (Y := I) (Z := PUnit.{1})).continuous
        refine h.congr ?_
        rintro ⟨p, _ | _⟩ <;> rfl)) _)⟩

/-- Under the identification of level `n` of `Y^{[0,1]}` with based maps `[0,1]₊ → Y n`,
the image of `(λ, x)` is `λ` on `[0,1]` and `∗` on the added point.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
theorem e_homotopyFiberPathLevel {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (n : ℕ) (p : (homotopyFiberSpectrum f).obj.V.X n) :
    P.e n (homotopyFiberPathLevel f P n p) = ⟨⟨Sum.elim p.1.1 fun _ => Y.obj.V.base n,
      p.1.1.continuous.sumElim continuous_const⟩, rfl⟩ :=
  (P.e n).apply_symm_apply _

/-- The map `F(f) → Y^{[0,1]}`, `(λ, x) ↦ λ`, the left map of the square, a morphism of
orthogonal `G`-spectra.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def homotopyFiberPath {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) : homotopyFiberSpectrum f ⟶ P.obj :=
  ObjectProperty.homMk
    { hom :=
        { f := fun n => homotopyFiberPathLevel f P n
          continuous_f := fun n => (homotopyFiberPathLevel f P n).continuous
          f_base := fun n => (P.e n).injective <| Subtype.ext <| by
            rw [e_homotopyFiberPathLevel, P.e_base]
            ext (_ | _) <;> rfl
          f_act := fun n A p => (P.e n).injective <| Subtype.ext <| by
            ext s
            rw [e_homotopyFiberPathLevel, P.e_act, e_homotopyFiberPathLevel]
            rcases s with _ | _
            · rfl
            · exact (Y.obj.V.act_base n A).symm
          f_σ := fun n m k h p v => (P.e k).injective <| Subtype.ext <| by
            ext s
            rw [e_homotopyFiberPathLevel, P.e_σ, e_homotopyFiberPathLevel]
            rcases s with _ | _
            · rfl
            · exact (Y.obj.V.σ_base n m k h v).symm }
      comm := fun g => homotopyFiberHom_ext (funext fun n => funext fun p =>
        (P.e n).injective <| Subtype.ext <| by
          ext s
          change (P.e n (homotopyFiberPathLevel f P n
            (((homotopyFiberSpectrum f).obj.ρ g).f n p))).1 s =
            (P.e n ((P.obj.obj.ρ g).f n (homotopyFiberPathLevel f P n p))).1 s
          rw [P.e_ext, e_homotopyFiberPathLevel, e_homotopyFiberPathLevel]
          rcases s with _ | _
          · rfl
          · exact ((Y.obj.ρ g).f_base n).symm) }

/-- The square of the source commutes: `ev₁ ∘ path = f ∘ p`, and `ev₀ ∘ path` is the constant
map at the basepoint (the two components of `(∗, f) ∘ p = (ev₀, ev₁) ∘ path`).
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiber_square_comm {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) :
    homotopyFiberPath f P ≫ pathEval P 1 = homotopyFiberProj f ≫ f ∧
      ∀ n p, (pathEval P 0).hom.hom.f n ((homotopyFiberPath f P).hom.hom.f n p) =
        Y.obj.V.base n := by
  refine ⟨ObjectProperty.hom_ext _ (Action.hom_ext _ _ (homotopyFiberHom_ext
    (funext fun n => funext fun p => ?_))), fun n p => ?_⟩
  · change (P.e n (homotopyFiberPathLevel f P n p)).1 (Sum.inl (1 : I)) = _
    rw [e_homotopyFiberPathLevel]
    exact p.2.2
  · change (P.e n (homotopyFiberPathLevel f P n p)).1 (Sum.inl (0 : I)) = _
    rw [e_homotopyFiberPathLevel]
    exact p.2.1

/-- Level `n` of the map into `F(f)` induced by `a : W → X` and `Φ : W → Y^{[0,1]}` with
`ev₀ ∘ Φ = ∗` and `ev₁ ∘ Φ = f ∘ a`: `w ↦ (Φ(w), a(w))`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def homotopyFiberLiftLevel {W X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (a : W ⟶ X) (Φ : W ⟶ P.obj)
    (h₀ : ∀ n w, (pathEval P 0).hom.hom.f n (Φ.hom.hom.f n w) = Y.obj.V.base n)
    (h₁ : Φ ≫ pathEval P 1 = a ≫ f) (n : ℕ) :
    C(W.obj.V.X n, (homotopyFiberSpectrum f).obj.V.X n) :=
  ⟨fun w => ⟨(pathOf P n (Φ.hom.hom.f n w), a.hom.hom.f n w), h₀ n w,
      congrArg (fun φ : W ⟶ Y => φ.hom.hom.f n w) h₁⟩,
    (((continuous_pathOf P n).comp (Φ.hom.hom.continuous_f n)).prodMk
      (a.hom.hom.continuous_f n)).subtype_mk _⟩

/-- The universal property of the pullback square of the source: a morphism `a : W → X` and a
morphism `Φ : W → Y^{[0,1]}` with `(∗, f) ∘ a = (ev₀, ev₁) ∘ Φ` (that is, `ev₀ ∘ Φ = ∗` and
`ev₁ ∘ Φ = f ∘ a`) induce a morphism `W → F(f)` of orthogonal `G`-spectra through which both
factor (`homotopyFiberLift_proj`, `homotopyFiberLift_path`), uniquely (`homotopyFiberLift_unique`).
`Y × Y` is not built: the property is in components, no `IsPullback`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
def homotopyFiberLift {W X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (a : W ⟶ X) (Φ : W ⟶ P.obj)
    (h₀ : ∀ n w, (pathEval P 0).hom.hom.f n (Φ.hom.hom.f n w) = Y.obj.V.base n)
    (h₁ : Φ ≫ pathEval P 1 = a ≫ f) : W ⟶ homotopyFiberSpectrum f :=
  ObjectProperty.homMk
    { hom :=
        { f := fun n => homotopyFiberLiftLevel f P a Φ h₀ h₁ n
          continuous_f := fun n => (homotopyFiberLiftLevel f P a Φ h₀ h₁ n).continuous
          f_base := fun n => Subtype.ext <| Prod.ext (ContinuousMap.ext fun t => by
              change pathOf P n (Φ.hom.hom.f n _) t = _
              rw [Φ.hom.hom.f_base]
              exact DFunLike.congr_fun (P.e_base n) _) (a.hom.hom.f_base n)
          f_act := fun n A w => Subtype.ext <| Prod.ext (ContinuousMap.ext fun t => by
              change pathOf P n (Φ.hom.hom.f n _) t = _
              rw [Φ.hom.hom.f_act]
              exact P.e_act n A _ _) (a.hom.hom.f_act n A w)
          f_σ := fun n m k h w v => Subtype.ext <| Prod.ext (ContinuousMap.ext fun t => by
              change pathOf P k (Φ.hom.hom.f k _) t = _
              rw [Φ.hom.hom.f_σ]
              exact P.e_σ n m k h _ v _) (a.hom.hom.f_σ n m k h w v) }
      comm := fun g => homotopyFiberHom_ext (funext fun n => funext fun w => Subtype.ext <|
        Prod.ext (ContinuousMap.ext fun t => by
          have hΦ := congrArg (fun ψ : W.obj.V ⟶ P.obj.obj.V => ψ.f n w) (Φ.hom.comm g)
          change pathOf P n (Φ.hom.hom.f n ((W.obj.ρ g).f n w)) t = _
          change Φ.hom.hom.f n ((W.obj.ρ g).f n w) = (P.obj.obj.ρ g).f n (Φ.hom.hom.f n w)
            at hΦ
          rw [hΦ]
          exact P.e_ext n g _ _)
          (congrArg (fun ψ : W.obj.V ⟶ X.obj.V => ψ.f n w) (a.hom.comm g))) }

/-- Composing the lift `homotopyFiberLift f P a Φ h₀ h₁` with the projection
`homotopyFiberProj f` gives back `a`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberLift_proj {W X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (a : W ⟶ X) (Φ : W ⟶ P.obj)
    (h₀ : ∀ n w, (pathEval P 0).hom.hom.f n (Φ.hom.hom.f n w) = Y.obj.V.base n)
    (h₁ : Φ ≫ pathEval P 1 = a ≫ f) :
    homotopyFiberLift f P a Φ h₀ h₁ ≫ homotopyFiberProj f = a :=
  ObjectProperty.hom_ext _ (Action.hom_ext _ _ (homotopyFiberHom_ext rfl))

/-- Composing the lift `homotopyFiberLift f P a Φ h₀ h₁` with the path map
`homotopyFiberPath f P` gives back `Φ`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberLift_path {W X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (a : W ⟶ X) (Φ : W ⟶ P.obj)
    (h₀ : ∀ n w, (pathEval P 0).hom.hom.f n (Φ.hom.hom.f n w) = Y.obj.V.base n)
    (h₁ : Φ ≫ pathEval P 1 = a ≫ f) :
    homotopyFiberLift f P a Φ h₀ h₁ ≫ homotopyFiberPath f P = Φ := by
  refine ObjectProperty.hom_ext _ (Action.hom_ext _ _ (homotopyFiberHom_ext
    (funext fun n => funext fun w => ?_)))
  change (P.e n).symm _ = Φ.hom.hom.f n w
  refine (P.e n).symm_apply_eq.2 (Subtype.ext ?_)
  ext (t | u)
  · rfl
  · exact ((P.e n (Φ.hom.hom.f n w)).2).symm

/-- The lift is unique: a morphism `u : W → F(f)` with `p ∘ u = a` and `path ∘ u = Φ` is the lift.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberLift_unique {W X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (a : W ⟶ X) (Φ : W ⟶ P.obj)
    (h₀ : ∀ n w, (pathEval P 0).hom.hom.f n (Φ.hom.hom.f n w) = Y.obj.V.base n)
    (h₁ : Φ ≫ pathEval P 1 = a ≫ f) (u : W ⟶ homotopyFiberSpectrum f)
    (hp : u ≫ homotopyFiberProj f = a) (hq : u ≫ homotopyFiberPath f P = Φ) :
    u = homotopyFiberLift f P a Φ h₀ h₁ := by
  refine ObjectProperty.hom_ext _ (Action.hom_ext _ _ (homotopyFiberHom_ext
    (funext fun n => funext fun w => Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) ?_))))
  · have hw := congrArg (fun ψ : W ⟶ P.obj => pathOf P n (ψ.hom.hom.f n w) t) hq
    change (P.e n (homotopyFiberPathLevel f P n (u.hom.hom.f n w))).1 (Sum.inl t) = _ at hw
    rw [e_homotopyFiberPathLevel] at hw
    exact hw
  · exact congrArg (fun ψ : W ⟶ X => ψ.hom.hom.f n w) hp

/-- The levels `F(A, Y)(n)` = based maps `A → Y n` (compact-open), `O(n)` and `σ` acting
pointwise through `Y`, for a locally compact based space `A`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def cotensorLevels (A : Based G) [LocallyCompactSpace A.right.obj.V]
    (Y : OrthogonalSpectrum.{0}) : OrthogonalSpectrum.{0} where
  X n := {φ : C(A.right.obj.V, Y.X n) // φ (pt A) = Y.base n}
  base n := ⟨.const _ (Y.base n), rfl⟩
  act n B φ := ⟨⟨fun a => Y.act n B (φ.1 a),
      (Y.continuous_act n).comp (continuous_const.prodMk φ.1.continuous)⟩,
    (congrArg (Y.act n B) φ.2).trans (Y.act_base n B)⟩
  «σ» n m k h φ v := ⟨⟨fun a => Y.σ n m k h (φ.1 a) v,
      (Y.continuous_σ n m k h).comp (φ.1.continuous.prodMk continuous_const)⟩,
    (congrArg (fun y => Y.σ n m k h y v) φ.2).trans (Y.σ_base n m k h v)⟩
  act_one n φ := Subtype.ext (ContinuousMap.ext fun _ => Y.act_one n _)
  act_mul n B C φ := Subtype.ext (ContinuousMap.ext fun _ => Y.act_mul n B C _)
  act_base n B := Subtype.ext (ContinuousMap.ext fun _ => Y.act_base n B)
  continuous_act n := (ContinuousMap.continuous_of_continuous_uncurry _ (by
      have hev : Continuous fun q : C(A.right.obj.V, Y.X n) × A.right.obj.V => q.1 q.2 :=
        continuous_eval
      exact (Y.continuous_act n).comp (continuous_fst.fst.prodMk (hev.comp
        ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd))))).subtype_mk _
  continuous_σ n m k h := (ContinuousMap.continuous_of_continuous_uncurry _ (by
      have hev : Continuous fun q : C(A.right.obj.V, Y.X n) × A.right.obj.V => q.1 q.2 :=
        continuous_eval
      exact (Y.continuous_σ n m k h).comp ((hev.comp ((continuous_subtype_val.comp
        continuous_fst.fst).prodMk continuous_snd)).prodMk continuous_fst.snd))).subtype_mk _
  σ_base n m k h v := Subtype.ext (ContinuousMap.ext fun _ => Y.σ_base n m k h v)
  σ_infty n m k h φ := Subtype.ext (ContinuousMap.ext fun _ => Y.σ_infty n m k h _)
  σ_zero n φ := Subtype.ext (ContinuousMap.ext fun _ => Y.σ_zero n _)
  σ_assoc n m q k l h₁ h₂ φ a b := Subtype.ext (ContinuousMap.ext fun _ =>
    Y.σ_assoc n m q k l h₁ h₂ _ a b)
  σ_equivariant n m k h B C D hD φ v := Subtype.ext (ContinuousMap.ext fun _ =>
    Y.σ_equivariant n m k h B C D hD _ v)

/-- `g ∈ G` acts on `F(A, Y)(n)` by `φ ↦ g ∘ φ` (for `A` with the trivial action this is
conjugation), a map of orthogonal spectra.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def cotensorRho (A : Based G) [LocallyCompactSpace A.right.obj.V]
    (Y : OrthogonalGSpectrum.{0} G) (g : G) :
    cotensorLevels A Y.obj.V ⟶ cotensorLevels A Y.obj.V where
  f n φ := ⟨⟨fun a => (Y.obj.ρ g).f n (φ.1 a), ((Y.obj.ρ g).continuous_f n).comp φ.1.continuous⟩,
    (congrArg ((Y.obj.ρ g).f n) φ.2).trans ((Y.obj.ρ g).f_base n)⟩
  continuous_f n := (ContinuousMap.continuous_postcomp
      ⟨(Y.obj.ρ g).f n, (Y.obj.ρ g).continuous_f n⟩ |>.comp continuous_subtype_val).subtype_mk _
  f_base n := Subtype.ext (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_base n)
  f_act n B _ := Subtype.ext (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_act n B _)
  f_σ n m k h _ v := Subtype.ext (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_σ n m k h _ v)

/-- The cotensor `F(A, Y)` of an orthogonal `G`-spectrum `Y` with a locally compact based
`G`-space `A` on which `G` acts trivially (`hA`): `F(A, Y)(n)` is the based maps `A → Y n`, with
`O(n)`, `σ` and `G` acting pointwise through `Y`. For `A = S¹` this is the loop spectrum `ΩY`, for
`A = [0,1]₊` the path spectrum `Y^{[0,1]}`. Not claimed for `A` with a non-trivial action.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def trivialCotensor (A : Based G) [LocallyCompactSpace A.right.obj.V]
    (hA : ∀ g a, act A g a = a) (Y : OrthogonalGSpectrum.{0} G) : Cotensor A Y where
  obj := ⟨{ V := cotensorLevels A Y.obj.V
            ρ := { toFun := cotensorRho A Y
                   map_one' := homotopyFiberHom_ext (funext fun n => funext fun φ =>
                     Subtype.ext (ContinuousMap.ext fun a => by
                       change (Y.obj.ρ 1).f n (φ.1 a) = φ.1 a
                       rw [map_one]; rfl))
                   map_mul' := fun g h => homotopyFiberHom_ext (funext fun n => funext fun φ =>
                     Subtype.ext (ContinuousMap.ext fun a => by
                       change (Y.obj.ρ (g * h)).f n (φ.1 a) =
                         (Y.obj.ρ g).f n ((Y.obj.ρ h).f n (φ.1 a))
                       rw [map_mul]; rfl)) } },
    fun n => (ContinuousMap.continuous_of_continuous_uncurry _ (by
      have hev : Continuous fun q : C(A.right.obj.V, Y.obj.V.X n) × A.right.obj.V => q.1 q.2 :=
        continuous_eval
      exact (Y.property n).comp (continuous_fst.fst.prodMk (hev.comp
        ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd))))).subtype_mk _⟩
  e n := Homeomorph.refl _
  e_base _ := rfl
  e_act _ _ _ _ := rfl
  e_ext n g φ a := by
    change (Y.obj.ρ g).f n (φ.1 a) = (Y.obj.ρ g).f n (φ.1 (act A g⁻¹ a))
    rw [hA]
  e_σ _ _ _ _ _ _ _ := rfl

/-- `S¹ = ℝ ∪ {∞}` is locally compact (it is compact Hausdorff).
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
scoped instance instLocallyCompactCircleSphere :
    LocallyCompactSpace (circleSphere G).right.obj.V :=
  inferInstanceAs (LocallyCompactSpace (OnePoint ℝ))

/-- The loop spectrum `ΩY = F(S¹, Y)`: `ΩY(n)` is the based maps `S¹ → Y n`, `G` and `O(n)`
acting through `Y` (the trivial action on `S¹`).
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def loopCotensor (Y : OrthogonalGSpectrum.{0} G) : Cotensor (circleSphere G) Y :=
  trivialCotensor (circleSphere G) (fun _ _ => rfl) Y

/-- `[0,1]₊ = [0,1] ⊔ ∗` is locally compact.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
scoped instance instLocallyCompactIntervalPlus :
    LocallyCompactSpace (intervalPlus G).right.obj.V :=
  inferInstanceAs (LocallyCompactSpace (I ⊕ PUnit.{1}))

/-- The path spectrum `Y^{[0,1]} = F([0,1]₊, Y)`: level `n` is the based maps `[0,1]₊ → Y n`, that
is the paths `[0,1] → Y n`, `G` and `O(n)` acting through `Y`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
def pathCotensor (Y : OrthogonalGSpectrum.{0} G) : Cotensor (intervalPlus G) Y :=
  trivialCotensor (intervalPlus G) (fun _ a => by rcases a with _ | _ <;> rfl) Y

end OrthogonalGSpectrum
