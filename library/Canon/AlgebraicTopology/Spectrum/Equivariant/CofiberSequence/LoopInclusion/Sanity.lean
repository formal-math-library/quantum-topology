import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence.LoopInclusion

open CategoryTheory OnePoint unitInterval
open CoordinateFree.GPrespectrum (circleQuot circleQuot_surjective)

namespace OrthogonalGSpectrum.HomotopyFiberInclSanity

variable {G : Type} [Group G] [TopologicalSpace G]

/-- `i(V) : ΩY(V) → F(f(V))` is injective: `ω` is recovered from the path `ω ∘ q`, since `q` is
onto `S¹`. A reading with `i(ω)` forgetting `ω` (the constant path) fails this.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberIncl_injective {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (Ω : Cotensor (circleSphere G) Y) (n : ℕ) :
    Function.Injective ((homotopyFiberIncl f Ω).hom.hom.f n) := by
  intro ω ω' h
  have hpath := congrArg (fun q : (homotopyFiberSpectrum f).obj.V.X n => q.1.1) h
  refine (Ω.e n).injective (Subtype.ext (ContinuousMap.ext fun s => ?_))
  obtain ⟨t, rfl⟩ := circleQuot_surjective s
  exact DFunLike.congr_fun hpath t

/-- The path of `i(ω)` at `t` is `ω(q(t))`; at `t` with `q(t) = s` it is `ω(s)`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberIncl_path {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (Ω : Cotensor (circleSphere G) Y) (n : ℕ) (ω : Ω.obj.obj.V.X n) (t : I) (s : OnePoint ℝ)
    (hs : circleQuot t = s) :
    ((homotopyFiberIncl f Ω).hom.hom.f n ω).1.1 t = (Ω.e n ω).1 s := by
  subst hs
  rfl

/-- `p ∘ i : ΩY → X` is the constant morphism: `i` lands over the basepoint.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem proj_homotopyFiberIncl {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (Ω : Cotensor (circleSphere G) Y) (n : ℕ) (ω : Ω.obj.obj.V.X n) :
    (homotopyFiberIncl f Ω ≫ homotopyFiberProj f).hom.hom.f n ω = X.obj.V.base n :=
  rfl

/-- The map `F(f) → Y^{[0,1]}` followed by `ev_t` sends `(λ, x)` to `λ(t)`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem pathEval_homotopyFiberPath {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (t : I) (n : ℕ) (p : (homotopyFiberSpectrum f).obj.V.X n) :
    (homotopyFiberPath f P ≫ pathEval P t).hom.hom.f n p = p.1.1 t := by
  change (P.e n (homotopyFiberPathLevel f P n p)).1 (Sum.inl t) = _
  rw [e_homotopyFiberPathLevel]
  rfl

/-- The pullback property at the universal cone: the lift of `(p, path)` is the identity of
`F(f)`. A reading with a free starting point fails `(homotopyFiber_square_comm f P).2`,
used here.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberLift_self {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) :
    homotopyFiberLift f P (homotopyFiberProj f) (homotopyFiberPath f P)
      (homotopyFiber_square_comm f P).2 (homotopyFiber_square_comm f P).1 = 𝟙 _ :=
  (homotopyFiberLift_unique f P _ _ _ _ (𝟙 _) (Category.id_comp _) (Category.id_comp _)).symm

/-- Two morphisms into `F(f)` that agree after `p` and after the path map are equal (the
uniqueness half of the pullback property).
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiber_hom_ext {W X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (P : Cotensor (intervalPlus G) Y) (u u' : W ⟶ homotopyFiberSpectrum f)
    (hp : u ≫ homotopyFiberProj f = u' ≫ homotopyFiberProj f)
    (hq : u ≫ homotopyFiberPath f P = u' ≫ homotopyFiberPath f P) : u = u' := by
  have h₀ : ∀ n w, (pathEval P 0).hom.hom.f n
      ((u' ≫ homotopyFiberPath f P).hom.hom.f n w) = Y.obj.V.base n :=
    fun n w => (homotopyFiber_square_comm f P).2 n _
  have h₁ : (u' ≫ homotopyFiberPath f P) ≫ pathEval P 1 =
      (u' ≫ homotopyFiberProj f) ≫ f := by
    rw [Category.assoc, (homotopyFiber_square_comm f P).1, Category.assoc]
  exact (homotopyFiberLift_unique f P _ _ h₀ h₁ u hp hq).trans
    (homotopyFiberLift_unique f P _ _ h₀ h₁ u' rfl rfl).symm

/-- On the constructed loop spectrum `ΩY`, `i` is injective on every level.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberIncl_loopCotensor_injective {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (n : ℕ) : Function.Injective ((homotopyFiberIncl f (loopCotensor Y)).hom.hom.f n) :=
  homotopyFiberIncl_injective f (loopCotensor Y) n

/-- `G` acts on `ΩY(n)` through `Y` alone (trivially on the circle): a loop `ω` is `G`-fixed iff
each of its values is, `g(ω(s)) = ω(s)`. A reading with `G` acting on the circle coordinate as
well would change this.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem loopCotensor_fixed_iff (Y : OrthogonalGSpectrum.{0} G) (n : ℕ)
    (ω : (loopCotensor Y).obj.obj.V.X n) :
    (∀ g, ((loopCotensor Y).obj.obj.ρ g).f n ω = ω) ↔
      ∀ g s, (Y.obj.ρ g).f n (ω.1 s) = ω.1 s := by
  constructor
  · intro h g s
    exact DFunLike.congr_fun (congrArg Subtype.val (h g)) s
  · intro h g
    exact Subtype.ext (ContinuousMap.ext fun s => h g s)

/-- On the constructed path spectrum `Y^{[0,1]}`, `ev_t` composed with the path map of the
homotopy fiber of `f` is `λ(t)`: it sends a point `p` to its path component `λ = p.1.1`
evaluated at `t`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem pathEval_pathCotensor {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) (t : I) (n : ℕ)
    (p : (homotopyFiberSpectrum f).obj.V.X n) :
    (homotopyFiberPath f (pathCotensor Y) ≫ pathEval (pathCotensor Y) t).hom.hom.f n p =
      p.1.1 t :=
  pathEval_homotopyFiberPath f (pathCotensor Y) t n p

/-- The orthogonal spectrum with `S¹ = ℝ ∪ {∞}` (based at `∞`) at every level, `O(n)`
acting trivially, `σ` the identity on `X n ∧ S⁰` and constant at `∞` on `X n ∧ Sᵐ` for `m > 0`.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
noncomputable def circleLevels : OrthogonalSpectrum.{0} where
  X _ := OnePoint ℝ
  base _ := ∞
  act _ _ x := x
  «σ» _ m _ _ x v := if m = 0 then v.elim ∞ fun _ => x else ∞
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hm : m = 0
    · subst hm
      have : Finite (Fin 0 → ℝ) := Finite.of_subsingleton
      have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
      have : DiscreteTopology (OnePoint (Fin 0 → ℝ)) := Finite.instDiscreteTopology
      refine continuous_prod_of_discrete_right.2 fun v => ?_
      induction v using OnePoint.rec
      · simp only [↓reduceIte, OnePoint.elim_infty]; exact continuous_const
      · simp only [↓reduceIte, OnePoint.elim_some]; exact continuous_id
    · simp only [hm, ↓reduceIte]; exact continuous_const
  σ_base n m k h v := by
    by_cases hm : m = 0
    · induction v using OnePoint.rec <;>
        simp only [hm, ↓reduceIte, OnePoint.elim_infty, OnePoint.elim_some]
    · simp only [hm, ↓reduceIte]
  σ_infty n m k h x := by
    by_cases hm : m = 0 <;> simp only [hm, ↓reduceIte, OnePoint.elim_infty]
  σ_zero n x := by simp only [↓reduceIte, OnePoint.elim_some]
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0 <;> by_cases hp : p = 0 <;>
      simp only [hm, hp, ↓reduceIte, OnePoint.elim_some, add_zero, zero_add,
        Nat.add_eq_zero_iff, and_self]
  σ_equivariant n m k h A B C hC x v := by
    by_cases hm : m = 0
    · induction v using OnePoint.rec <;>
        simp only [hm, ↓reduceIte, OnePoint.map_infty, OnePoint.elim_infty,
          OnePoint.map_some, OnePoint.elim_some]
    · simp only [hm, ↓reduceIte]

/-- `circleLevels` as an orthogonal `G`-spectrum for the trivial group.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.

Catalogue: ht-con-homotopy-fiber. -/
noncomputable def circleSpectrum : OrthogonalGSpectrum.{0} Unit :=
  ⟨⟨circleLevels, 1⟩, fun _ => continuous_snd⟩

/-- At the identity of the circle spectrum, level 0, the identity loop `S¹ → S¹` is sent by `i`
off the basepoint of `F(id)(0)`: its path `q` leaves `∞` (at `t = 1/2`). A reading with `i`
constant, or with `t` not onto `S¹`, fails this.
See more: Schwede, Global homotopy theory, Construction 3.1.31, pdf p. 264.
Catalogue: ht-con-homotopy-fiber. -/
theorem homotopyFiberIncl_circle_ne_base :
    (homotopyFiberIncl (𝟙 circleSpectrum) (loopCotensor circleSpectrum)).hom.hom.f 0
      ⟨ContinuousMap.id (OnePoint ℝ), rfl⟩ ≠
      (homotopyFiberSpectrum (𝟙 circleSpectrum)).obj.V.base 0 := by
  intro h
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht := DFunLike.congr_fun (congrArg (fun q : (homotopyFiberSpectrum
    (𝟙 circleSpectrum)).obj.V.X 0 => q.1.1) h) t
  change circleQuot t = ∞ at ht
  rcases (CoordinateFree.GPrespectrum.circleQuot_eq_infty_iff t).1 ht with h0 | h1
  · norm_num [t] at h0
  · norm_num [t] at h1

end OrthogonalGSpectrum.HomotopyFiberInclSanity
